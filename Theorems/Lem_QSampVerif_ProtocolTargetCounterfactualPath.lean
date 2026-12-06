import Theorems.Lem_QSampVerif_NativeAdaptiveCounterfactual
import Theorems.Lem_QSampVerif_ProtocolTargetNativePauliPath

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private theorem targetRoundNativeSelector_eq_of_reports (v cap : ℕ) (round : Option TargetReadRound)
    {l r : ℕ} (a : Qubits l) (b : Qubits r) (h : List.ofFn a = List.ofFn b) :
    targetRoundNativeSelector v cap round a = targetRoundNativeSelector v cap round b := by
  have e : l = r := by simpa only [List.length_ofFn] using congrArg List.length h
  cases e
  exact congrArg (targetRoundNativeSelector v cap round) (List.ofFn_injective h)

private theorem NativePacketReadPath.passes_of_selected {n : ℕ} {m : ℕ → ℕ}
    (left right : NativePacketReadPath n m) (k h : ℕ) (p : FutureUseMasks m k h)
    (hSelected : ∀ j, k ≤ j → j < k+h → left.select j (left.raw j) = right.select j (right.raw j))
    (hAccepted : ∀ j, k ≤ j → j < k+h → left.accept j = right.accept j) :
    left.passes k h p ↔ right.passes k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change (left.select k (left.raw k)+p.1.1 ∈ left.accept k ∧ left.passes (k+1) h p.2) ↔
      (right.select k (right.raw k)+p.1.1 ∈ right.accept k ∧ right.passes (k+1) h p.2)
    rw [hSelected k le_rfl (by omega),hAccepted k le_rfl (by omega)]
    exact and_congr Iff.rfl (ih (k+1) p.2 (fun j hj hk => hSelected j (by omega) (by omega))
      (fun j hj hk => hAccepted j (by omega) (by omega)))

/-- Fixing the actual native outcomes fixes every strict target pad
test, even when the earlier raw prefix and subsequent callbacks vary. -/
theorem targetNativePauliPath_adaptive_passes_prefix_congr {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past past' : Transcript)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past'
    L.passes 0 (targetReadRounds lam C).length p ↔ R.passes 0 (targetReadRounds lam C).length p := by
  intro L R
  let count := (targetReadRounds lam C).length
  have hRaw := adaptiveRecords_raw_eq P left right start count a past past'
  have hGet (old : Transcript) (rows : List (RoundRecord P.n)) (j : ℕ) :
      ((old++rows.map Prod.snd).getD (old.length+j) ([],[])).2 = (rows.map (Prod.snd ∘ Prod.snd)).getD j [] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_map]
    cases rows[j]? <;> rfl
  have hTable (j : ℕ) (hj : j < count) : List.ofFn (L.raw j) = List.ofFn (R.raw j) := by
    calc
      _ = ((past++(adaptiveRecords P left start count a past).map Prod.snd).getD (past.length+j) ([],[])).2 :=
        NativePacketPathFields.adaptive_raw_at P left start count a past j hj
      _ = ((adaptiveRecords P left start count a past).map (Prod.snd ∘ Prod.snd)).getD j [] := hGet _ _ _
      _ = ((adaptiveRecords P right start count a past').map (Prod.snd ∘ Prod.snd)).getD j [] :=
        congrArg (fun words : List Str => words.getD j []) hRaw
      _ = ((past'++(adaptiveRecords P right start count a past').map Prod.snd).getD (past'.length+j) ([],[])).2 :=
        (hGet _ _ _).symm
      _ = _ := (NativePacketPathFields.adaptive_raw_at P right start count a past' j hj).symm
  apply NativePacketReadPath.passes_of_selected L R
  · intro j _ hj
    have he := hTable j (by simpa only [Nat.zero_add] using hj)
    exact targetRoundNativeSelector_eq_of_reports v cap ((targetReadRounds lam C)[j]?) (L.raw j) (R.raw j) he
  · intro j _ _
    rfl

/-- Strict tests on the same raw path agree under a change of callback. -/
theorem targetNativePauliPath_adaptive_passes_replay {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past
    L.passes 0 (targetReadRounds lam C).length p ↔ R.passes 0 (targetReadRounds lam C).length p :=
  targetNativePauliPath_adaptive_passes_prefix_congr π cap b output P left right start a past past p

/-- Compatibility with the full-horizon target pad comparison. -/
theorem targetNativePauliPath_adaptive_passes_eq {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (_hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past
    L.passes 0 (targetReadRounds lam C).length p ↔ R.passes 0 (targetReadRounds lam C).length p :=
  targetNativePauliPath_adaptive_passes_replay π cap b output P left right start a past p

/-- On one native raw history, replace the actual private callback with
the same physical commands on strict support. Outside strict support
both original uniform-pad contributions vanish. -/
theorem targetNativePauliPath_adaptive_guardedBorn_eq {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (left right : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (p : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) (ψ : QState P.n) :
    let count := (targetReadRounds lam C).length
    let L := targetNativePauliPath_adaptive π cap b output P left start a past
    let R := targetNativePauliPath_adaptive π cap b output P right start a past
    let full := past ++ (adaptiveRecords P left start count a past).map Prod.snd
    (L.passes 0 count p → ∀ j < count, left (full.take (past.length+j)) = right (full.take (past.length+j))) →
    (if L.passes 0 count p then bornWeight (adaptivePath P left start count a past ψ).2 else 0) =
      (if R.passes 0 count p then bornWeight (adaptivePath P right start count a past ψ).2 else 0) := by
  intro count L R full hCommand
  have hGuard := targetNativePauliPath_adaptive_passes_eq π cap b output P left right start a past hLen p
  change L.passes 0 count p ↔ R.passes 0 count p at hGuard
  by_cases h : L.passes 0 count p
  · rw [if_pos h,if_pos (hGuard.mp h),adaptivePath_eq_of_prefixCommand P left right start count a past ψ (hCommand h)]
  · rw [if_neg h,if_neg (fun yes => h (hGuard.mpr yes))]

end QSampVerif
