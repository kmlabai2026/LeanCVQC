import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundarySuffix
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixState
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlQuotient

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeFixedTranscript

variable {v depth ambient : ℕ}

theorem NativeCCZKeyState.forgetPrivateBefore_members (cells : ℕ) (s : NativeCCZKeyState v) (first : ℕ) :
    cczStateMembers (depth := depth) first (s.forgetPrivateBefore cells).verifierState =
      cczStateMembers first s.verifierState :=
  funext fun n => funext fun i => funext fun g => s.forgetPrivateBefore_member cells (first+(cczTreeNodeOrdinal n).val) i g

namespace CCZGlobalPreparationLayout

/-- Each original feedback round commutes with forgetting decoded
controls of earlier nodes while preserving their entire physical placement. -/
theorem roundAdvance_forgetPrivateBefore {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first cells : ℕ) (π : Equiv.Perm (Positions v)) (order : List Bool)
    (digits : ∀ w ∈ P.keys,w.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v)
    (hCells : cells ≤ 42*(first+(cczTreeNodeOrdinal node).val)) :
    (P.roundAdvance split tracks node first π order digits k raw s).map (NativeCCZKeyState.forgetPrivateBefore cells) =
      P.roundAdvance split tracks node first π order digits k raw (s.forgetPrivateBefore cells) := by
  have hCell (i : Fin 14) (g : Fin 3) : cells ≤ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g :=
    hCells.trans (Nat.le_add_right ..)
  have hStatic {reads writes : ℕ} {roster : List Str} (A : NativeCCZPlacedUse v reads writes ambient roster)
      (key : Option (RegisterKeys v writes)) :
      (A.applyPatch s key).map (NativeCCZKeyState.forgetPrivateBefore cells) = A.applyPatch (s.forgetPrivateBefore cells) key := by
    cases key <;> rfl
  unfold roundAdvance
  dsimp only
  rw [s.forgetPrivateBefore_members cells first]
  cases he : cczDistillationRoundAt k with
  | use i stage =>
    dsimp only
    rw [s.forgetPrivateBefore_private cells _ i (cczUseControlGroup stage) (hCell i _)]
    exact nativeCCZUseAdvance_forgetPrivateBefore split tracks π s raw _ _ _ cells (hCell i _) stage _
  | outerEncoder | syndrome | outerDecoder | decoderH => exact hStatic _ _

end CCZGlobalPreparationLayout

namespace NativeCCZRun

private abbrev Rounds := cczDistillationNodeRounds

theorem originalClock_nodeRank (R : NativeCCZRun v depth ambient) (k : ℕ) (hk : k < R.horizon) :
    (cczDistillationRoundAddress depth k).1 * cczDistillationNodes depth + (cczTreeNodeOrdinal (R.nodeAt k hk)).val = k/Rounds := by
  rw [R.nodeAt_ordinal]
  unfold cczDistillationRoundAddress
  rw [Nat.mul_comm _ (cczDistillationNodes depth),Nat.add_comm]
  exact Nat.mod_add_div ..

theorem advance_forgetPrivateBefore (R : NativeCCZRun v depth ambient) (past k : ℕ)
    (hPast : past*Rounds ≤ k) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : Str) (s : NativeCCZKeyState v) :
    (R.advance split tracks k raw s).map (NativeCCZKeyState.forgetPrivateBefore (42*past)) =
      R.advance split tracks k raw (s.forgetPrivateBefore (42*past)) := by
  unfold advance
  split
  · rename_i hk
    apply CCZGlobalPreparationLayout.roundAdvance_forgetPrivateBefore
    rw [R.originalClock_nodeRank k hk]
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by decide : 0 < Rounds)).2 hPast)
  · rfl

theorem command_forgetPrivateBefore (R : NativeCCZRun v depth ambient) (cells : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k gates reports : ℕ)
    (h : k < R.horizon) (s : NativeCCZKeyState v) :
    R.command split tracks k gates reports h (s.forgetPrivateBefore cells) = R.command split tracks k gates reports h s := by
  let addr := cczDistillationRoundAddress depth k
  let root := R.rootAt ⟨addr.1,(R.address_bounds k h).1⟩
  let node := R.nodeAt k h
  let localRound := R.localRound k h
  let first := addr.1 * cczDistillationNodes depth
  let send (member : CCZPublicMembers depth) :=
    NativeProgramEncoding.evalProgram ambient gates reports (root.layout.roundEval split tracks node member localRound)
      (root.layout.roundEval_wires split tracks node member localRound).le
  exact congrArg send (s.forgetPrivateBefore_members cells first)

end NativeCCZRun
end QSampVerif.TriorthogonalCCZ
