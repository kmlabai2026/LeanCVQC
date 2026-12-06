import Theorems.Lem_QSampVerif_CCZNativeTreeOriginalForest
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePlacedInput

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → Word (jobs[j].resourceRows v) → ℂ

/-- Express an arbitrary clear selected CCZ column in the unpermuted
original three-packet register. -/
def originalCCZClearPacketColumn (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (column : Word (kind.resourceRows v) → ℂ) :
    RegisterBasis v 3 → ℂ :=
  fun a => column ((originalCCZLeafRegisterEquiv kind hk v).symm (fun j => a j ∘ π.symm))

/-- The recorded graph Pauli acts on any complex leaf column by the
actual authenticated packet X shift and Z phase. -/
theorem originalCCZClearPacketColumn_padded (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (column : Word (kind.resourceRows v) → ℂ)
    (p : Key (kind.resourceRows v)) (a : RegisterBasis v 3) :
    let pad (j : Fin 3) := kind.binaryResourcePads v p (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) j)
    (wordPadMatrix p *ᵥ column) ((originalCCZLeafRegisterEquiv kind hk v).symm a) =
      (∏ j : Fin 3, sign ((pad j).z ⬝ᵥ (a j + (pad j).x))) *
        originalCCZClearPacketColumn kind hk v π column (fun j => rawZIndex π (pad j) (a j)) := by
  subst kind
  intro pad
  let E := originalCCZLeafRegisterEquiv .ccz rfl v
  let x := E.symm a
  have hRead (w : Word (PreparationTreeKind.ccz.resourceRows v)) (j : Fin 3) (r : Positions v) :
      E w j r = w (PreparationTreeKind.ccz.flattenedResource v (j,r)) :=
    PreparationTreeKind.resourceReportEquiv_bits .ccz v w j r
  have hShift : E (x+p.1) = fun j => a j+(pad j).x := by
    funext j r
    rw [hRead]
    have hx := congrFun (congrFun (E.apply_symm_apply a) j) r
    change (E x) j r = a j r at hx
    rw [hRead] at hx
    change x (PreparationTreeKind.ccz.flattenedResource v (j,r)) +
      p.1 (PreparationTreeKind.ccz.flattenedResource v (j,r)) = _
    rw [hx]
    rfl
  have hPhase : p.2 ⬝ᵥ (x+p.1) = ∑ j : Fin 3, (pad j).z ⬝ᵥ (a j+(pad j).x) := by
    unfold dotProduct
    rw [← Equiv.sum_comp (PreparationTreeKind.ccz.flattenedResource v) (fun r => p.2 r * (x+p.1) r),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    rw [← hRead (x+p.1) j r,hShift]
    rfl
  have hClear :
      (fun j => rawZIndex π (pad j) (a j) ∘ π.symm) = E (x+p.1) := by
    rw [hShift]
    funext j r
    simp only [rawZIndex,Function.comp_apply,Equiv.apply_symm_apply]
  change (wordPadMatrix p *ᵥ column) x = _
  rw [wordPadMatrix_apply,hPhase,PauliBinary.sign_sum]
  unfold originalCCZClearPacketColumn
  change _ = _ * column (E.symm (fun j => rawZIndex π (pad j) (a j) ∘ π.symm))
  rw [hClear,E.symm_apply_apply]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The clear column on one actual original leaf address, expressed in
the unpermuted packet basis used by the node's coherent input. -/
def originalCCZLeafClearColumn (columns : Columns v depth (cczGlobalJobs depth before after))
    (leaf : Fin (14^depth)) : RegisterBasis v 3 → ℂ :=
  let j := originalCCZRosterLeaf (before := before) (after := after) leaf
  originalCCZClearPacketColumn _ (cczGlobalLeafJob_kind depth before after) v
    (PreparationTreeKind.reportPerm v P.π) (columns j.1 j.2)

private theorem binaryCCZLeafPad_eq_native (kind : PreparationTreeKind) (hk : kind = .ccz) (v : ℕ)
    (bank : List (Str × List Str)) (first : ℕ) :
    kind.binaryResourcePads v (terminalDistillationLeaves bank first) = nativePreparedPacketKeys kind v bank first 0 := by
  subst kind
  let pattern := PreparationTreeKind.ccz.distillationOrientation v
  change _ = distillationReplayPacketKey pattern bank first 0
  rw [← PreparationTreeKind.binaryResourcePads_replayed .ccz v bank first 0,distillationReplayKey_leaf]

/-- The binary word pads used on the graph leaf are the actual original
packet pads at the corresponding Section 10 leaf address. -/
theorem originalCCZLeaf_binaryResourcePads (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : Fin (14^depth)) (r : Fin 3) :
    let jobs := cczGlobalJobs depth before after
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let a := originalCCZRosterLeaf (before := before) (after := after) leaf
    let hk := cczGlobalLeafJob_kind depth before after
    jobs[a.1].binaryResourcePads v (F.originalLeafPads a.1 a.2.val)
      (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
      P.originalPacketPad (.inl (leaf,r)) hDigits := by
  intro jobs F a hk
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit a.1
  let bank := L.distillationBank P.keys
  change jobs[a.1].binaryResourcePads v (terminalDistillationLeaves bank leaf.val)
    (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
    nativePreparedPacketKeys jobs[a.1] v bank leaf.val 0 (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r)
  rw [binaryCCZLeafPad_eq_native jobs[a.1] hk v bank leaf.val]

/-- An arbitrary graph column acquires exactly the original selected
packet masks in the bottom-level input of the Section 10 tree. -/
theorem originalCCZLeafPacketColumn_padded
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns clear : Columns v depth (cczGlobalJobs depth before after))
    (leaf : Fin (14^depth)) (a : RegisterBasis v 3) :
    let _jobs := cczGlobalJobs depth before after
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let j := originalCCZRosterLeaf (before := before) (after := after) leaf
    let reportπ := PreparationTreeKind.reportPerm v P.π
    let pad (r : Fin 3) := P.originalPacketPad (.inl (leaf,r)) hDigits
    columns j.1 j.2 = wordPadMatrix (F.originalLeafPads j.1 j.2.val) *ᵥ clear j.1 j.2 →
    originalCCZLeafPacketColumn columns leaf a =
      (∏ r : Fin 3, sign ((pad r).z ⬝ᵥ (a r+(pad r).x))) *
        P.originalCCZLeafClearColumn clear leaf (fun r => rawZIndex reportπ (pad r) (a r)) := by
  intro jobs F j reportπ pad hCol
  let hk := cczGlobalLeafJob_kind depth before after
  have hPad (r : Fin 3) :
      jobs[j.1].binaryResourcePads v (F.originalLeafPads j.1 j.2.val)
        (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) = pad r :=
    P.originalCCZLeaf_binaryResourcePads gates reports hDigits hSlots leaf r
  unfold originalCCZLeafPacketColumn
  change columns j.1 j.2 ((originalCCZLeafRegisterEquiv jobs[j.1] hk v).symm a) = _
  rw [hCol]
  have h := originalCCZClearPacketColumn_padded jobs[j.1] hk v reportπ (clear j.1 j.2)
    (F.originalLeafPads j.1 j.2.val) a
  dsimp only at h
  change _ = (∏ r : Fin 3, sign ((pad r).z ⬝ᵥ (a r+(pad r).x))) *
    originalCCZClearPacketColumn jobs[j.1] hk v reportπ (clear j.1 j.2)
      (fun r => rawZIndex reportπ (pad r) (a r))
  simpa only [hPad] using h

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
