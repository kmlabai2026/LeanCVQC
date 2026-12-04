import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedAuxiliary
import Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedReplay

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace QSampVerif

open QAlgorithms.Complexity Distillation TriorthogonalCCZ TrapCode

/-- The original auxiliary job and its in-job physical packet row
uniquely identify the resource packet. -/
theorem TargetCCZAuxPacket.jobRow_injective :
    Function.Injective (fun p : TargetCCZAuxPacket => (p.jobOffset,p.row.val)) := by
  intro p q h
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  cases p <;> cases q
  all_goals simp only [TargetCCZAuxPacket.jobOffset,TargetCCZAuxPacket.row] at hf hs
  · rename_i g e g' e'
    have hg : g = g' := Fin.ext (Nat.add_left_cancel hf)
    exact congrArg₂ TargetCCZAuxPacket.hadamard hg (Fin.ext hs)
  · rename_i g e g' e'
    have := g.isLt
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have := g.isLt
    omega
  · rename_i g e g' e'
    have := g.isLt
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have hg : g = g' := Fin.ext (Nat.add_left_cancel hf)
    have he := PreparationTreeKind.cnotGadgetEndpoints.injective (Fin.ext hs)
    exact congrArg₂ TargetCCZAuxPacket.gadget hg he
  · rename_i g e g' e'
    have := g.isLt
    omega
  · rename_i g e g' e'
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have := g'.isLt
    omega
  · rename_i g e g' e'
    have := e.isLt
    have := e'.isLt
    exact congrArg₂ TargetCCZAuxPacket.lower (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every fresh target injection wire has an exact address in the
original preparation roster's first selected leaf of the appropriate job. -/
def targetCCZFreshPreparedAddress (v depth : ℕ) (before after : List PreparationTreeKind)
    (p : TargetCCZAuxPacket) (j : Fin (3*7^v)) : PreparedRosterAddress v depth (cczGlobalJobs depth before after) :=
  let job := targetCCZGlobalUseAuxJob depth before after p
  let h := targetCCZGlobalUseAuxJob_kind depth before after p
  ⟨job,⟨0,by
    rw [h]
    cases p <;> simp only [TargetCCZAuxPacket.kind,PreparationTreeKind.realCopies,PreparationTreeKind.arity] <;> positivity⟩,
    finProdFinEquiv (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) p.row,j)⟩

/-- No two fresh native target packets reuse the same physical wire. -/
theorem targetCCZFreshPreparedAddress_injective (v depth : ℕ) (before after : List PreparationTreeKind) :
    Function.Injective (fun q : TargetCCZAuxPacket × Fin (3*7^v) => targetCCZFreshPreparedAddress v depth before after q.1 q.2) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have hJob := congrArg (fun k : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => k.1.val) h
  have hRow := congrArg (fun k : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => k.2.2.val) h
  let n := 3*7^v
  have hn : 0 < n := by positivity
  change before.length+p.jobOffset = before.length+q.jobOffset at hJob
  change i.val+n*p.row.val = j.val+n*q.row.val at hRow
  have hOrd : p.row.val = q.row.val := by
    have he := congrArg (fun k => k/n) hRow
    simpa only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt (show i.val < n from i.isLt),
      Nat.div_eq_of_lt (show j.val < n from j.isLt),Nat.zero_add] using he
  have hp : p = q := TargetCCZAuxPacket.jobRow_injective (Prod.ext (Nat.add_left_cancel hJob) hOrd)
  have hi : i = j := Fin.ext (by rw [hOrd] at hRow; exact Nat.add_right_cancel hRow)
  exact Prod.ext hp hi

private theorem castLeafFirstPacket_apply {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k')
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (r : Fin k'.logicalWires) (j : Fin (3*7^v))
    (hOld : 0 < L.selected.length) (hNew : 0 < (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).selected.length) :
    preparationLeafPacket (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans) ⟨0,hNew⟩ r j =
      L.wire ⟨0,hOld⟩ (finProdFinEquiv (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r,j)) := by
  cases h
  rfl

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Translate the actual target auxiliary address through the global
accepted preparation geometry. -/
noncomputable def targetUseFreshPlacement : TargetCCZAuxPacket × Fin (3*7^v) ↪ Fin ambient :=
  (⟨fun q => targetCCZFreshPreparedAddress v depth before after q.1 q.2,
    targetCCZFreshPreparedAddress_injective v depth before after⟩ :
      TargetCCZAuxPacket × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after)).trans
    (preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit)

/-- The physical selector and the literal raw lookup identify exactly
the same ordered coordinates of the first selected leaf. -/
theorem targetUseFreshPlacement_eq (p : TargetCCZAuxPacket) (j : Fin (3*7^v))
    (hLeaf : 0 < (P.targetUseLeaf p).selected.length) :
    P.targetUseFreshPlacement (p,j) = preparationLeafPacket (P.targetUseLeaf p) ⟨0,hLeaf⟩ p.row j := by
  let jobs := cczGlobalJobs depth before after
  let job := targetCCZGlobalUseAuxJob depth before after p
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π jobs
    P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hCount : L.selected.length = jobs[job].realCopies depth :=
    preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hOld : 0 < L.selected.length := by
    rw [hCount]
    exact pow_pos (by cases jobs[job] <;> decide) _
  exact (castLeafFirstPacket_apply (targetCCZGlobalUseAuxJob_kind depth before after p) L p.row j hOld hLeaf).symm

/-- The exact accepted records of all target auxiliaries agree with the
independently injective global physical preparation map. -/
theorem targetAuxiliaryBank_physical (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    ∃ R : TargetCCZAuxiliaryBank v before.length depth P.roster,
      ∀ (p : TargetCCZAuxPacket) (_hLeaf : 0 < (P.targetUseLeaf p).selected.length),
        R.packet p = targetLivePacket (fun j => P.targetUseFreshPlacement (p,j))
          (nativePreparedPacketKeys p.kind v ((P.targetUseLeaf p).distillationBank P.keys) 0 depth p.row) := by
  obtain ⟨R,h⟩ := P.targetAuxiliaryBank_exists hDigits
  refine ⟨R,fun p hLeaf => ?_⟩
  rw [h p hLeaf]
  apply congrArg (fun place => targetLivePacket place _)
  funext j
  exact (P.targetUseFreshPlacement_eq p j hLeaf).symm

/-- Place the six already live CCZ inputs together with the fresh jobs.
The incoming packets may come from any earlier accepted roster jobs or
from the retained Section 10 root. Their jobs must be outside this
invocation's fresh auxiliary interval. -/
theorem targetInjectionGeometry_exists (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (incoming : Fin 6 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after))
    (hSeparate : ∀ q (p : TargetCCZAuxPacket), (incoming q).1.val ≠ before.length+p.jobOffset)
    (keys : RegisterKeys v 6) :
    let globalPlace := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let inRows (r : Fin 6) := targetLivePacket (fun j => globalPlace (incoming (r,j))) (keys r)
    ∃ (R : TargetCCZAuxiliaryBank v before.length depth P.roster) (G : TargetCCZInjectionGeometry R inRows ambient),
      (∀ r j, G.place (.inl r,j) = globalPlace (incoming (r,j))) ∧
        ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j) := by
  intro globalPlace inRows
  obtain ⟨R,hRows⟩ := P.targetAuxiliaryBank_physical hDigits
  let choose (p : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v)) :=
    match p.1 with
    | .inl r => incoming (r,p.2)
    | .inr r => targetCCZFreshPreparedAddress v depth before after r p.2
  have hUnique : Function.Injective choose := by
    rintro ⟨a,j⟩ ⟨b,k⟩ he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h := incoming.injective he
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst h))
          (congrArg (fun u : Fin 6 × Fin (3*7^v) => u.2) h)
      | inr b =>
        exact (hSeparate (a,j) b (congrArg (fun p => p.1.val) he)).elim
    | inr a =>
      cases b with
      | inl b =>
        exact (hSeparate (b,k) a (congrArg (fun p => p.1.val) he.symm)).elim
      | inr b =>
        have h := targetCCZFreshPreparedAddress_injective v depth before after (a₁ := (a,j)) (a₂ := (b,k)) he
        exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst h))
          (congrArg (fun u : TargetCCZAuxPacket × Fin (3*7^v) => u.2) h)
  let place := (⟨choose,hUnique⟩ :
    (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after)).trans globalPlace
  let mask (p : TargetCCZAuxPacket) := nativePreparedPacketKeys p.kind v
    ((P.targetUseLeaf p).distillationBank P.keys) 0 depth p.row
  let initialKey := Sum.elim (fun r => nativePacketKey (keys r)) (fun p => nativePacketKey (mask p))
  let G : TargetCCZInjectionGeometry R inRows ambient :=
    { place := place
      initialKey := initialKey
      recordAt := fun p => by
        cases p with
        | inl p => rfl
        | inr p => exact hRows p (P.targetUseLeaf_nonempty p) }
  exact ⟨R,G,fun _ _ => rfl,fun _ _ => rfl⟩

end TriorthogonalCCZ.CCZGlobalPreparationLayout

end QSampVerif
