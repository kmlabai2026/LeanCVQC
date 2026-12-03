import Theorems.Lem_QSampVerif_RSPNextRuntime
import Theorems.Lem_QSampVerif_RSPTagTableRuntime
import Theorems.Lem_QSampVerif_RSPTagTableAccept

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

private theorem outputGate_program : HasProgram (fun a : Fin 4 → ℕ =>
    if a 1 = 2*a 0+1 ∧ 0 < a 2 then a 3 else 0) := by
  have expected : HasProgram (fun a : Fin 4 → ℕ => 2*a 0+1) :=
    add (mul (constant 2) (argument 0)) (constant 1)
  have seen : HasProgram (fun a : Fin 4 → ℕ => a 1) := argument 1
  have hGate := ifLt seen expected (constant 0) (ifLt expected seen (constant 0)
    (ifLt (constant 0) (argument 2) (argument 3) (constant 0)))
  convert hGate using 1
  funext a
  by_cases hEarly : a 1 < 2*a 0+1
  · simp [hEarly, Nat.ne_of_lt hEarly]
  · by_cases hLate : 2*a 0+1 < a 1
    · simp [hEarly, hLate, Nat.ne_of_gt hLate]
    · have hh : a 1 = 2*a 0+1 := by omega
      simp [hh]

/-- The verifier's original final private source decision is uniformly
polynomial time on its clipped view and public square-grid parameters. -/
theorem rspVerifierAccepted_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits r : ℕ) [NeZero r] (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → modes.length = r*r →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        f (rspVerifierRuntimeInput C₀ d κ L bits r modes tape code (V.view input tape tr)) =
          unary (rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw).toNat := by
  obtain ⟨round, hRound, hr⟩ := verifierTranscriptLength_polytime
  obtain ⟨div, hDiv, hdv⟩ := UnaryVariableDivision.quotient_polytime
  obtain ⟨quota, hQuota, hN⟩ := rspAttemptCount_program
  obtain ⟨score, hScore, hs⟩ := rspVerifierCounterChecks_polytime hS
  obtain ⟨table, hTable, ht⟩ := rspVerifierTagTable_polytime hS
  obtain ⟨check, hCheck, hc⟩ := rspTagPrivateTableAccept_polytime
  obtain ⟨getReply, hGetReply, hR⟩ := rspVerifierIndexedReply_polytime
  obtain ⟨gate, hGate, hg⟩ := outputGate_program
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose getParam hGetParam hP using (fun j : Fin 7 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  let two := StringTransducers.rewriteBits [] (unary 2) (fun b => [b])
  let current := round ∘ field 4
  have hCurrent : PolyTimeComputable current := hRound.comp (hField 4)
  let n := div ∘ two ∘ frame ∘ current
  have hHalf : PolyTimeComputable n := hDiv.comp ((StringTransducers.rewriteBits_polytime ..).comp
    ((TicketWordAssembly.affineField_polytime _ _).comp hCurrent))
  let param (j : Fin 7) := getParam j ∘ field 0
  have hParam (j : Fin 7) : PolyTimeComputable (param j) := (hGetParam j).comp (hField 0)
  let args (w : Str) := tup [param 0 w,param 1 w,param 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [param 0, param 1, param 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals apply hParam
  let total := quota ∘ args
  have hTotal : PolyTimeComputable total := hQuota.comp hArgs
  let ctx (w : Str) := tup [field 0 w,field 2 w,field 3 w,field 4 w]
  have hCtx : PolyTimeComputable ctx := by
    apply tuple_polytime [field 0,field 2,field 3,field 4]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals apply hField
  let record (w : Str) := tup [ctx w, n w]
  have hRecord : PolyTimeComputable record := hCtx.tup2 hHalf
  let doubled := StringTransducers.rewriteBits [] [] (fun _ => [true,true])
  have hDoubled : PolyTimeComputable doubled := StringTransducers.rewriteBits_polytime ..
  let actualReport := getReply ∘ (fun w => tup [doubled (total w),field 4 w])
  have hActualReport : PolyTimeComputable actualReport := hGetReply.comp ((hDoubled.comp hTotal).tup2 (hField 4))
  let edgesArgs (w : Str) := tup [field 1 w,table (record w),actualReport w]
  have hEdgesArgs : PolyTimeComputable edgesArgs := by
    apply tuple_polytime [field 1,table ∘ record,actualReport]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hTable.comp hRecord
    · exact hActualReport
  let passed := score ∘ record
  let tags := (fun w : Str => unary w.length) ∘ check ∘ edgesArgs
  let gateArgs (w : Str) := tup [total w,current w,passed w,tags w]
  have hGateArgs : PolyTimeComputable gateArgs := by
    apply tuple_polytime [total,current,passed,tags]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hTotal
    · exact hCurrent
    · exact hScore.comp hRecord
    · exact unaryLength_polytime.comp (hCheck.comp hEdgesArgs)
  refine ⟨gate ∘ gateArgs, hGate.comp hGateArgs, ?_⟩
  intro V input tr C₀ d κ L bits r hz modes tape code cp dp dk grid
  let K := modes.length
  let N := rspAttemptCount C₀ K d
  let H := rspReplayHeader C₀ K d κ L bits tape
  let view := V.view input tape tr
  let w := rspVerifierRuntimeInput C₀ d κ L bits r modes tape code view
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  let scoreBit := rspAttemptChecks C₀ d K log
  let fargs : Fin 5 → Str := ![H,unary r,rspModeWord modes,code,view]
  have hGet (j : Fin 5) : field j w = fargs j := hF j fargs
  have hCur : current w = unary tr.length := by
    change round (field 4 w) = _
    rw [hGet]
    exact hr V input tape tr
  have hTotalEq : total w = unary N := by
    have hParamEq (j : Fin 7) : param j w = (![unary C₀,unary K,unary d,unary κ,unary L,unary bits,tape] : Fin 7 → Str) j := by
      dsimp only [param, Function.comp_apply]
      rw [hGet]
      exact hP j ![unary C₀,unary K,unary d,unary κ,unary L,unary bits,tape]
    dsimp only [total, args, Function.comp_apply]
    simp only [hParamEq]
    exact hN ![C₀,K,d]
  have hHalfEq : n w = unary (tr.length/2) := by
    dsimp only [n,Function.comp_apply,frame]
    rw [hCur,TicketWordAssembly.affineField_spec,Nat.one_mul,Nat.add_zero]
    have he : two (encNat tr.length) = encNat tr.length ++ unary 2 := by simp [two,StringTransducers.rewriteBits]
    rw [he]
    exact hdv _ _
  have hRecordEq : record w = rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code view := by
    simp only [record,ctx,hGet,hHalfEq]
    rfl
  have hPassedEq : passed w = unary scoreBit.toNat := by
    change score (record w) = _
    rw [hRecordEq]
    exact hs V input tr C₀ d κ L bits modes tape code cp dp dk
  have hRaw : raw.length = tr.length := by simp [raw]
  let weight := (check (edgesArgs w)).length
  change gate (gateArgs w) = _
  simp only [gateArgs,hTotalEq,hCur,hPassedEq,tags,Function.comp_apply]
  change gate (tup [unary N,unary tr.length,unary scoreBit.toNat,unary weight]) = _
  rw [show gate (tup [unary N,unary tr.length,unary scoreBit.toNat,unary weight]) = _ from
    hg ![N,tr.length,scoreBit.toNat,weight]]
  apply congrArg unary
  change (if tr.length = 2*N+1 ∧ 0 < scoreBit.toNat then weight else 0) =
    (rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw).toNat
  by_cases hDone : tr.length = 2*N+1
  · have hLen : raw.length = 2*N+1 := hRaw.trans hDone
    have hCrop : raw.take (2*N) = raw.take (2*(raw.length/2)) := by rw [hLen]; congr 1; omega
    have hLog : rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape (raw.take (2*N)) = log := by
      rw [hCrop]
      exact rspVerifierPrefixLog_take_even S κ L bits C₀ d modes _ tape raw
    have hAccept : rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw =
        (scoreBit && rspTagReplyAccepted r log (raw.getD (2*N) [])) := by
      unfold rspVerifierAccepted
      change (decide (raw.length = 2*N+1) && rspAttemptChecks C₀ d K
        (rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape (raw.take (2*N))) &&
        rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape
          (raw.take (2*N))) (raw.getD (2*N) [])) = _
      simp only [hLen, decide_true, Bool.true_and, hLog, scoreBit]
    rw [hAccept]
    cases hPass : scoreBit
    · simp [hDone]
    · have hAdeq : r*r ≤ log.retained.length := by
        have hAll : rspAttemptChecks C₀ d K log = true := hPass
        have hEnough : K ≤ log.retained.length := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hAll).1
        exact (show r*r = K from grid.symm).le.trans hEnough
      have hTableEq : table (record w) = rspTagPrivateTable r (rspTagPrivateLabel r log) := by
        rw [hRecordEq]
        exact ht V input tr C₀ d κ L bits r modes tape code cp dp dk grid hAdeq
      have hReportEq : actualReport w = raw.getD (2*N) [] := by
        dsimp only [actualReport, Function.comp_apply]
        rw [hTotalEq,show field 4 w = view from hGet 4]
        have he : doubled (unary N) = unary (2*N) := by
          simp only [doubled,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil,List.flatMap_replicate]
          change (List.replicate N (List.replicate 2 true)).flatten = List.replicate (2*N) true
          rw [List.flatten_replicate_replicate,Nat.mul_comm N 2]
        rw [he]
        have hi : 2*N < tr.length := by omega
        have hi' : 2*N < raw.length := hi.trans_eq hRaw.symm
        rw [hR V input tape tr (2*N) hi,List.getD_eq_getElem raw [] hi',List.getElem_map]
      have hWeight : weight = (rspTagReplyAccepted r log (raw.getD (2*N) [])).toNat := by
        dsimp only [weight,edgesArgs]
        rw [show field 1 w = unary r from hGet 1,hTableEq,hReportEq]
        rw [hc r (rspTagPrivateLabel r log) (raw.getD (2*N) []), ← rspTagReplyAccepted_eq_tableDecision]
        simp [unary]
      simp [hDone,hWeight]
  · have hm : raw.length ≠ 2*N+1 := fun h => hDone (hRaw.symm.trans h)
    have hFalse : rspVerifierAccepted S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw = false := by
      unfold rspVerifierAccepted
      change (decide (raw.length = 2*N+1) && _ && _) = false
      simp [hm]
    rw [hFalse, if_neg (fun h => hDone h.1)]
    rfl

end QSampVerif.HNTest
