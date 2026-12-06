import Theorems.Lem_QSampVerif_ProtocolTargetOriginalGraphCCZInput
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalCCZLeafKeys
import Theorems.Lem_QSampVerif_CCZNativeOriginalGraphLeafNormalization

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ PauliBinary
open CCZGlobalPreparationLayout HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ
private abbrev Rows (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf depth jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Magic (v : ℕ) := authenticatedMagicColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩)

attribute [local irreducible] protocolPreparationJobs

private theorem originalCCZGraphLeaf_reindex {L M : List PreparationTreeKind} (h : L = M)
    {v depth : ℕ} (j : Fin L.length) (k : Fin M.length) (hIndex : j.val = k.val)
    (hj : L[j] = .ccz) (hk : M[k] = .ccz) (π : Equiv.Perm (Positions v))
    (columns : Columns v depth L) (leaf : Fin (14^depth)) :
    let castLeaf (m : PreparationTreeKind) (hm : m = .ccz) :=
      Fin.cast (congrArg (fun t => t.realCopies depth) hm.symm) leaf
    let shifted : Columns v depth M := h ▸ columns
    originalCCZClearPacketColumn M[k] hk v π (shifted k (castLeaf M[k] hk)) =
      originalCCZClearPacketColumn L[j] hj v π (columns j (castLeaf L[j] hj)) := by
  subst M
  have hjk : j = k := Fin.ext hIndex
  subst k
  rfl

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (B : TargetAcceptedLayout v depth ambient lam C)

/-- At a fixed original graph record, the unopened CCZ leaves enter
each original Section 10 root with the recorded physical packet
keys. Their normalized clear factors are ideal on the very same
unfaulted leaf addresses, with the discarded norms retained exactly. -/
theorem originalAfterFour_graphBlockLeafNormalized {before after : List PreparationTreeKind}
    (hJobs : Jobs lam C = cczGlobalJobs depth before after)
    (gates reports : ℕ)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : Fin (cczRootJobIndices (Jobs lam C)).length)
    (hRoot : (originalCCZRosterJobIndex (Jobs lam C) i).val = before.length)
    (p : Rows v depth (Jobs lam C) → ZMod 2 × ZMod 2) (clear : Columns v depth (Jobs lam C))
    (fault : Fin (14^depth) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let P := B.originalCCZBlock hJobs
    let split := FourRosterReplay.originalRosterSelectedGraphPadSplit v depth (Jobs lam C)
    let padded := FourRosterReplay.originalRosterGraphPaddedColumns p clear
    let cc := originalCCZBlockColumns hJobs (F.originalRosterAfterFourColumns padded)
    let j := originalCCZRosterJobIndex (Jobs lam C) i
    let column (leaf : Fin (14^depth)) := clear j (originalCCZRosterLeafIndex depth i leaf)
    let π := PreparationTreeKind.reportPerm v P.π
    (split p).2 = (split F.originalRosterSelectedGraphPadTable).2 →
    (∀ leaf, fault leaf = false → ∃ c : ℂ, column leaf = c • (Jobs lam C)[j].plainResourceColumn v (F.originalJobSecret j) B.perm) →
    ∃ (c : Fin (14^depth) → ℂ) (ψ : Fin (14^depth) → RegisterBasis v 3 → ℂ), ∀ leaf,
      bornWeight (ψ leaf) = 1 ∧ ‖c leaf‖^2 = bornWeight (column leaf) ∧
      (fault leaf = false → ψ leaf = Magic v) ∧
      ∀ a, originalCCZLeafPacketColumn cc leaf a = c leaf * originalPaddedChildColumn π
        (fun r => P.originalPacketPad (.inl (leaf,r)) B.keyDigits) (ψ leaf) a := by
  intro F P split padded cc j column π hSame hClean
  let cf := originalCCZBlockColumns hJobs clear
  let k := cczGlobalLeafJob depth before after
  let hj := originalCCZRosterJobIndex_kind i
  let hk := cczGlobalLeafJob_kind depth before after
  have hIndex : j.val = k.val := hRoot.trans (by change before.length = before.length+0; omega)
  have hChart (leaf : Fin (14^depth)) : P.originalCCZLeafClearColumn cf leaf =
      originalCCZClearPacketColumn _ hj v π (column leaf) :=
    originalCCZGraphLeaf_reindex hJobs j k hIndex hj hk π clear leaf
  have hIdeal (leaf : Fin (14^depth)) (hGood : fault leaf = false) :
      ∃ z : ℂ, P.originalCCZLeafClearColumn cf leaf = z • Magic v := by
    obtain ⟨z,hz⟩ := hClean leaf hGood
    refine ⟨z,(hChart leaf).trans ?_⟩
    rw [hz]
    change z • originalCCZClearPacketColumn _ hj v π ((Jobs lam C)[j].plainResourceColumn v (F.originalJobSecret j) B.perm) =
      z • Magic v
    exact congrArg (z • ·) (originalCCZClearPacketColumn_plain _ hj v (F.originalJobSecret j) B.perm)
  have hNormalized (leaf : Fin (14^depth)) := originalGraphCCZColumn_normalize
    (P.originalCCZLeafClearColumn cf leaf) (fault leaf) (hIdeal leaf)
  choose scalar unit hEq hUnit hWeight hUnitIdeal using hNormalized
  refine ⟨scalar,unit,fun leaf => ⟨hUnit leaf,?_,hUnitIdeal leaf,?_⟩⟩
  · exact (hWeight leaf).trans ((congrArg bornWeight (hChart leaf)).trans
      (originalCCZClearPacketColumn_bornWeight _ hj v π (column leaf)))
  · intro a
    have hPad := B.originalAfterFour_graphBlockLeafPads hJobs gates reports hSlots p clear hSame leaf a
    refine hPad.trans ?_
    rw [hEq leaf]
    unfold originalPaddedChildColumn
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

end

end QSampVerif.TargetAcceptedLayout
