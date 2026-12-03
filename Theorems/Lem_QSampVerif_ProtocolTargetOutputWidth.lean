import Theorems.Lem_QSampVerif_ProtocolTargetTerminalTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetViewCallbacks

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- A successful output has the exact public number of decoded bits. -/
def targetSizedOutput (n : ℕ) (w : Str) : Option Str :=
  if w.length = n+1 then targetVerifierOption w else none

theorem targetSizedOutput_length {n : ℕ} {w s : Str} (h : targetSizedOutput n w = some s) : s.length = n := by
  unfold targetSizedOutput targetVerifierOption at h
  split at h
  · rename_i hLength
    split at h
    · obtain rfl := Option.some.inj h
      rw [List.length_drop,hLength,Nat.add_sub_cancel]
    · contradiction
  · contradiction

theorem targetSizedOutput_terminal (answers : List (Option Bool)) :
    targetSizedOutput answers.length (encOpt (targetTerminalOutput answers)) = targetTerminalOutput answers := by
  unfold targetTerminalOutput
  split
  · unfold targetSizedOutput
    rw [if_pos (by simp [encOpt]),targetVerifierOption_encOpt]
  · unfold targetSizedOutput
    split
    · exact targetVerifierOption_encOpt _
    · rfl

/-- Reject a length-inconsistent terminal encoding while preserving
every correctly sized terminal sample and the rejection flag. -/
theorem targetSizedOutput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n w, f (tup [unary n,w]) = encOpt (targetSizedOutput n w) := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let a := add (argument (0 : Fin 2)) (constant 1)
  let b := argument (1 : Fin 2)
  obtain ⟨eq,hEq,he⟩ := ifLt a b (constant 0) (ifLt b a (constant 0) (constant 1))
  let size (w : Str) := eq (tup [pair 0 w,unary (pair 1 w).length])
  have hSize : PolyTimeComputable size := hEq.comp ((hPair 0).tup2 (unaryLength_polytime.comp (hPair 1)))
  let no := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hNo : PolyTimeComputable no := StringTransducers.rewriteBits_polytime ..
  let yes := (fun w => encOpt (targetVerifierOption w)) ∘ pair 1
  have hYes : PolyTimeComputable yes := targetVerifierOption_polytime.comp (hPair 1)
  refine ⟨fun w => lookup (tup [size w,tup [no w,yes w]]),hLookup.comp (hSize.tup2 (hNo.tup2 hYes)),?_⟩
  intro n raw
  let w := tup [unary n,raw]
  have hRaw : pair 1 w = raw := hP 1 ![unary n,raw]
  have hSize' : size w = unary (if raw.length = n+1 then 1 else 0) := by
    change eq (tup [pair 0 w,unary (pair 1 w).length]) = _
    rw [show pair 0 w = unary n from hP 0 ![unary n,raw],hRaw]
    have h := he ![n,raw.length]
    change eq (tup [unary n,unary raw.length]) =
      unary (if n+1 < raw.length then 0 else if raw.length < n+1 then 0 else 1) at h
    rw [h]
    rcases lt_trichotomy raw.length (n+1) with h | h | h
    · rw [if_neg (by omega),if_pos h,if_neg (Nat.ne_of_lt h)]
    · rw [h,if_neg (Nat.lt_irrefl _),if_neg (Nat.lt_irrefl _),if_pos rfl]
    · rw [if_pos h,if_neg (Nat.ne_of_gt h)]
  have hNo' : no w = [false] := by simp [no,StringTransducers.rewriteBits]
  have hYes' : yes w = encOpt (targetVerifierOption raw) := congrArg (fun s => encOpt (targetVerifierOption s)) hRaw
  change lookup (tup [size w,tup [no w,yes w]]) = _
  rw [hSize',hNo',hYes']
  by_cases h : raw.length = n+1
  · rw [if_pos h,hl _ 1 (by simp),targetSizedOutput,if_pos h]
    rfl
  · rw [if_neg h,hl _ 0 (by simp),targetSizedOutput,if_neg h]
    rfl

/-- Match the decoded result to the output count in the actual compiled
target, on every clipped transcript and every raw current table. -/
theorem targetSizedOutputFromView_polytime {output : Str → Str} (hOutput : PolyTimeComputable output) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) live,
      let view := V.view (commonInput lam C) tape tr
      let w := tup [view,live]
      f w = encOpt (targetSizedOutput (targetTerminalWires lam C).length (output w)) := by
  obtain ⟨check,hCheck,h⟩ := targetSizedOutput_polytime
  obtain ⟨count,hCount,hc⟩ := terminalOutputCount_polytime
  obtain ⟨viewOf,hViewOf,hv⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨common,hCommon,hx⟩ := tupField_polytime (0 : Fin 3)
  let width := count ∘ common ∘ viewOf
  have hWidth : PolyTimeComputable width := hCount.comp (hCommon.comp hViewOf)
  refine ⟨fun w => check (tup [width w,output w]),hCheck.comp (hWidth.tup2 hOutput),?_⟩
  intro V lam C tape tr live view w
  let x := commonInput lam C
  let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hWidth' : width w = unary (targetTerminalWires lam C).length := by
    change count (common (viewOf w)) = _
    rw [show viewOf w = view from hv ![view,live],show common view = x from hx ![x,tape,log]]
    exact hc lam C
  change check (tup [width w,output w]) = _
  rw [hWidth',h]

end QSampVerif
