import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadSplit
import Theorems.Lem_QSampVerif_ProtocolCCZRootSchedule
import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryResource

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical Matrix

noncomputable section

private abbrev Roots (jobs : List PreparationTreeKind) := Fin (cczRootJobIndices jobs).length
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev CCZRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  {a : Rows v d jobs // ¬jobs[a.1.1] ≠ .ccz}
private abbrev Letter := ZMod 2 × ZMod 2

def originalCCZRosterJobIndex (jobs : List PreparationTreeKind) (i : Roots jobs) : Fin jobs.length :=
  ⟨(cczRootJobIndices jobs)[i],List.mem_range.mp ((List.mem_filter.mp (List.getElem_mem i.isLt)).1)⟩

theorem originalCCZRosterJobIndex_kind {jobs : List PreparationTreeKind} (i : Roots jobs) :
    jobs[originalCCZRosterJobIndex jobs i] = .ccz := by
  have h : decide (jobs.getD (originalCCZRosterJobIndex jobs i).val .ccz = .ccz) = true :=
    (List.mem_filter.mp (List.getElem_mem i.isLt)).2
  rw [List.getD_eq_getElem _ _ (originalCCZRosterJobIndex jobs i).isLt] at h
  exact of_decide_eq_true h

/-- The native CCZ root order selects exactly the corresponding original preparation jobs. -/
def originalCCZRosterJobEquiv (jobs : List PreparationTreeKind) :
    Roots jobs ≃ {j : Fin jobs.length // jobs[j] = .ccz} :=
  Equiv.ofBijective (fun i => ⟨originalCCZRosterJobIndex jobs i,originalCCZRosterJobIndex_kind i⟩) (by
    constructor
    · intro i j h
      have hIndex : (cczRootJobIndices jobs)[i] = (cczRootJobIndices jobs)[j] :=
        congrArg (fun a : {j : Fin jobs.length // jobs[j] = .ccz} => a.val.val) h
      have hNodup : (cczRootJobIndices jobs).Nodup := List.nodup_range.filter _
      exact List.nodup_iff_injective_getElem.mp hNodup hIndex
    · intro j
      have hm : j.val.val ∈ cczRootJobIndices jobs := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr j.val.isLt,?_⟩
        rw [List.getD_eq_getElem _ _ j.val.isLt]
        exact decide_eq_true j.property
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨i,hi⟩,Subtype.ext (Fin.ext he)⟩)

def originalCCZRosterLeafIndex {jobs : List PreparationTreeKind} (d : ℕ) (i : Roots jobs) :
    Fin (14^d) ≃ Fin (jobs[originalCCZRosterJobIndex jobs i].realCopies d) :=
  finCongr (by rw [originalCCZRosterJobIndex_kind]; rfl)

def originalCCZRosterLeafEquiv (jobs : List PreparationTreeKind) (d : ℕ) :
    (Σ _ : Roots jobs, Fin (14^d)) ≃ {a : PreparationRosterLeaf d jobs // ¬jobs[a.1] ≠ .ccz} :=
  Equiv.ofBijective (fun a => ⟨⟨originalCCZRosterJobIndex jobs a.1,originalCCZRosterLeafIndex d a.1 a.2⟩,
    not_not_intro (originalCCZRosterJobIndex_kind a.1)⟩) (by
    constructor
    · rintro ⟨i,l⟩ ⟨j,m⟩ h
      have he : originalCCZRosterJobIndex jobs i = originalCCZRosterJobIndex jobs j :=
        congrArg (fun a : {a : PreparationRosterLeaf d jobs // ¬jobs[a.1] ≠ .ccz} => a.val.1) h
      have hij : i = j := (originalCCZRosterJobEquiv jobs).injective (Subtype.ext he)
      subst j
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg
        (fun a : {a : PreparationRosterLeaf d jobs // ¬jobs[a.1] ≠ .ccz} => a.val.2.val) h))
    · rintro ⟨⟨j,l⟩,hKind⟩
      obtain ⟨i,hi⟩ := (originalCCZRosterJobEquiv jobs).surjective ⟨j,not_not.mp hKind⟩
      have hj : originalCCZRosterJobIndex jobs i = j := congrArg Subtype.val hi
      subst j
      refine ⟨⟨i,(originalCCZRosterLeafIndex d i).symm l⟩,Subtype.ext ?_⟩
      exact congrArg (Sigma.mk (originalCCZRosterJobIndex jobs i)) ((originalCCZRosterLeafIndex d i).apply_symm_apply l))

/-- Each original CCZ row retains its ledger root, leaf, packet and authenticated position. -/
def originalCCZRosterGraphRows (v d : ℕ) (jobs : List PreparationTreeKind) :
    (Σ _ : Roots jobs, Fin (14^d) × (Fin 3 × Positions v)) ≃ CCZRows v d jobs :=
  let W (a : PreparationRosterLeaf d jobs) := Fin (jobs[a.1].resourceRows v)
  let e := originalCCZRosterLeafEquiv jobs d
  let row (i : Roots jobs) : Fin 3 × Positions v ≃ Fin (jobs[originalCCZRosterJobIndex jobs i].resourceRows v) :=
    ((finCongr (by rw [originalCCZRosterJobIndex_kind]; rfl)).prodCongr (Equiv.refl _)).trans
      (jobs[originalCCZRosterJobIndex jobs i].flattenedResource v)
  let split := Equiv.sigmaCongrRight (fun i : Roots jobs =>
    (Equiv.prodCongr (Equiv.refl (Fin (14^d))) (row i)).trans (Equiv.sigmaEquivProd _ _).symm)
  let flat := (Equiv.sigmaAssoc (fun i : Roots jobs => fun _ : Fin (14^d) => Fin (jobs[originalCCZRosterJobIndex jobs i].resourceRows v))).symm
  let selected := Equiv.sigmaCongrLeft
    (β := fun a : {l : PreparationRosterLeaf d jobs // ¬jobs[l.1] ≠ .ccz} => W a.val) e
  let attach := (Equiv.subtypeSigmaEquiv W (fun a => ¬jobs[a.1] ≠ .ccz)).symm
  ((split.trans flat).trans selected).trans attach

@[simp] theorem originalCCZRosterGraphRows_apply {v d : ℕ} {jobs : List PreparationTreeKind}
    (i : Roots jobs) (l : Fin (14^d)) (r : Fin 3) (p : Positions v) :
    let j := originalCCZRosterJobIndex jobs i
    let packet : Fin jobs[j].logicalWires := Fin.cast (by
      change 3 = jobs[originalCCZRosterJobIndex jobs i].logicalWires
      rw [originalCCZRosterJobIndex_kind]; rfl) r
    (originalCCZRosterGraphRows v d jobs ⟨i,l,r,p⟩).val =
      ⟨⟨j,originalCCZRosterLeafIndex d i l⟩,jobs[j].flattenedResource v (packet,p)⟩ := rfl

/-- Independent original selected CCZ row pads are independent authenticated packet pads at every ledger leaf. -/
def originalCCZRosterGraphLeafKeys (v d : ℕ) (jobs : List PreparationTreeKind) :
    (CCZRows v d jobs → Letter) ≃ (Roots jobs → Fin (14^d) → RegisterKeys v 3) :=
  let f := Equiv.arrowCongr (originalCCZRosterGraphRows v d jobs).symm (Equiv.refl Letter)
  let letters := Equiv.arrowProdEquivProdArrow (Positions v) (fun _ => ZMod 2) (fun _ => ZMod 2)
  let packet := (Equiv.curry (Fin 3) (Positions v) Letter).trans
    (Equiv.piCongrRight (fun _ => letters.trans (padComponents (Positions v))))
  let job := (Equiv.curry (Fin (14^d)) (Fin 3 × Positions v) Letter).trans
    (Equiv.piCongrRight (fun _ => packet))
  f.trans ((Equiv.piCurry (fun _ : Roots jobs => fun _ : Fin (14^d) × (Fin 3 × Positions v) => Letter)).trans
    (Equiv.piCongrRight (fun _ => job)))

theorem originalCCZRosterGraphLeafKeys_apply {v d : ℕ} {jobs : List PreparationTreeKind}
    (f : CCZRows v d jobs → Letter) (i : Roots jobs) (l : Fin (14^d)) (r : Fin 3) (p : Positions v) :
    let k := originalCCZRosterGraphLeafKeys v d jobs f i l r
    (k.x p,k.z p) = f (originalCCZRosterGraphRows v d jobs ⟨i,l,r,p⟩) := rfl

end

end QSampVerif.TriorthogonalCCZ
