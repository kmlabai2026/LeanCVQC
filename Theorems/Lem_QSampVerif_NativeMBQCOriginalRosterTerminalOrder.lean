import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterIntervals
import Theorems.Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

private theorem terminal_in_interval (plans : List MBQCCopyPlan) (j : Fin plans.length) (r : Fin plans[j].shape.rows) :
    ((mbqcOriginalTerminalSizes plans).take j.val).sum+r.val < (mbqcOriginalTerminalSizes plans).sum := by
  let sizes := mbqcOriginalTerminalSizes plans
  have hJ : j.val < sizes.length := by simp [sizes]
  have hEnd : (sizes.take (j.val+1)).sum ≤ sizes.sum := by
    have h := congrArg List.sum (List.take_append_drop (j.val+1) sizes)
    rw [List.sum_append] at h
    omega
  rw [List.take_succ_eq_append_getElem hJ,List.sum_append,List.sum_singleton] at hEnd
  have h := mbqcOriginalTerminalSizes_at plans j
  change sizes[j.val] = plans[j].shape.rows at h
  rw [h] at hEnd
  exact (Nat.add_lt_add_left r.isLt _).trans_le hEnd

private theorem terminal_slot_position (plans : List MBQCCopyPlan) (k : Fin (mbqcOriginalTerminalSizes plans).sum) :
    let p := mbqcOriginalTerminalSlot plans k.isLt
    ((mbqcOriginalTerminalSizes plans).take p.1.val).sum+p.2.val = k.val := by
  intro p
  let sizes := mbqcOriginalTerminalSizes plans
  have h := mbqcOriginalTerminalSlot_eq plans k.isLt
  have hJ := congrArg Prod.fst h
  have hR := congrArg Prod.snd h
  change p.1.val = (mbqcCopyAtRound sizes k.val).1 at hJ
  change p.2.val = (mbqcCopyAtRound sizes k.val).2 at hR
  change (sizes.take p.1.val).sum+p.2.val = k.val
  calc
    _ = (sizes.take (mbqcCopyAtRound sizes k.val).1).sum + (mbqcCopyAtRound sizes k.val).2 :=
      congrArg₂ (fun a b => (sizes.take a).sum+b) hJ hR
    _ = k.val := by
      rw [mbqcCopyAtRound_offset]
      have hStart := mbqcCopyAtRound_prefix_le sizes k.val
      omega

/-- The actual terminal conversion clock visits every original live
terminal row exactly once, in its disclosed copy and row order. -/
noncomputable def mbqcOriginalTerminalSlotEquiv (plans : List MBQCCopyPlan) :
    Fin (mbqcOriginalTerminalSizes plans).sum ≃ Rows plans where
  toFun k := mbqcOriginalTerminalSlot plans k.isLt
  invFun p := ⟨((mbqcOriginalTerminalSizes plans).take p.1.val).sum+p.2.val,terminal_in_interval plans p.1 p.2⟩
  left_inv k := Fin.ext (terminal_slot_position plans k)
  right_inv := by
    rintro ⟨j,r⟩
    let sizes := mbqcOriginalTerminalSizes plans
    have hJ : j.val < sizes.length := by simp [sizes]
    let j' : Fin sizes.length := ⟨j.val,hJ⟩
    have hR : r.val < sizes[j'] := by
      change r.val < (mbqcOriginalTerminalSizes plans)[j.val]
      rw [mbqcOriginalTerminalSizes_at]
      exact r.isLt
    let p := mbqcOriginalTerminalSlot plans (terminal_in_interval plans j r)
    have hLocate := mbqcCopyAtRound_in_interval sizes j' r.val hR
    have hp := (mbqcOriginalTerminalSlot_eq plans (terminal_in_interval plans j r)).trans hLocate
    have hCopy : p.1 = j := Fin.ext (congrArg Prod.fst hp)
    have hRow : p.2.val = r.val := congrArg Prod.snd hp
    change p = ⟨j,r⟩
    rcases p with ⟨i,s⟩
    change i = j at hCopy
    change s.val = r.val at hRow
    subst i
    exact congrArg (Sigma.mk j) (Fin.ext hRow)

/-- The selected output's physical row is converted at the exact
terminal pad index used by the original distillation verifier. -/
theorem PreparationLeafPlacement.terminalSlot_placement {kind : PreparationTreeKind}
    {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)
    (i : Fin L.selected.length) (a : Fin (kind.resourceRows v))
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    ((mbqcOriginalTerminalSlotEquiv plans).symm (L.terminalEmbedding (i,a))).val =
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex i).val a.val :=
  (L.terminalEmbedding_keyIndex i a hCols).symm

end QSampVerif
