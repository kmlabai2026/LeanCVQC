import Theorems.Lem_QSampVerif_RSPNextSelection
import Theorems.Lem_QSampVerif_RSPTagMessageRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Public source parameters and the ordinary verifier view. The inner tape
is copied from that view when this format is instantiated. -/
def rspVerifierRuntimeInput (C₀ d κ L bits r : ℕ) (modes : List RSPComputationMode) (tape code view : Str) : Str :=
  tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary r, rspModeWord modes, code, view]

/-- The entire source-stage next-message function, including the decision
to send a tag packet, is a uniform polynomial-time string program. -/
theorem rspVerifierNext_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits r : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        f (rspVerifierRuntimeInput C₀ d κ L bits r modes tape code (V.view input tape tr)) =
          rspVerifierNext S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw := by
  obtain ⟨round, hRound, hr⟩ := verifierTranscriptLength_polytime
  obtain ⟨div, hDiv, hdv⟩ := UnaryVariableDivision.quotient_polytime
  obtain ⟨quota, hQuota, hN⟩ := rspAttemptCount_program
  obtain ⟨packet, hPacket, hp⟩ := rspIndexedRequestPacket_polytime hS
  obtain ⟨tag, hTag, ht⟩ := rspVerifierTagMessage_polytime hS
  obtain ⟨score, hScore, hs⟩ := rspVerifierCounterChecks_polytime hS
  obtain ⟨dispatch, hDispatch, hD⟩ := rspNextCase_program
  obtain ⟨select, hSelect, hSel⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose headerField hHeaderField hH using (fun j : Fin 7 => tupField_polytime j)
  choose part hPart hP using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime ..
  let divis := StringTransducers.rewriteBits [] (unary 2) (fun b => [b])
  have hDivis : PolyTimeComputable divis := StringTransducers.rewriteBits_polytime ..
  let current := round ∘ field 4
  have hCurrent : PolyTimeComputable current := hRound.comp (hField 4)
  let half := div ∘ divis ∘ frame ∘ current
  have hHalf : PolyTimeComputable half := hDiv.comp (hDivis.comp (hFrame.comp hCurrent))
  let param (j : Fin 7) := headerField j ∘ field 0
  have hParam (j : Fin 7) : PolyTimeComputable (param j) := (hHeaderField j).comp (hField 0)
  let quotaInput (w : Str) := tup [param 0 w, param 1 w, param 2 w]
  have hQuotaInput : PolyTimeComputable quotaInput := by
    apply tuple_polytime [param 0, param 1, param 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals apply hParam
  let total := quota ∘ quotaInput
  let row (w : Str) := tup [field 0 w, half w]
  have hRow : PolyTimeComputable row := (hField 0).tup2 hHalf
  let request (w : Str) := tup [row w, field 2 w]
  let messages := packet ∘ request
  have hMessages : PolyTimeComputable messages := hPacket.comp (hRow.tup2 (hField 2))
  let first := part 1 ∘ part 0 ∘ messages
  let second := part 1 ∘ messages
  let askTag := tag ∘ (fun w => tup [field 1 w, row w])
  have hFirst : PolyTimeComputable first := (hPart 1).comp ((hPart 0).comp hMessages)
  have hSecond : PolyTimeComputable second := (hPart 1).comp hMessages
  have hAskTag : PolyTimeComputable askTag := hTag.comp ((hField 1).tup2 hRow)
  let scoreHeader (w : Str) := tup [field 0 w, field 2 w, field 3 w, field 4 w]
  have hScoreHeader : PolyTimeComputable scoreHeader := by
    apply tuple_polytime [field 0, field 2, field 3, field 4]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals apply hField
  let passed := score ∘ (fun w => tup [scoreHeader w, half w])
  have hPassed : PolyTimeComputable passed := hScore.comp (hScoreHeader.tup2 hHalf)
  let selection := dispatch ∘ (fun w => tup [total w, current w, passed w])
  have hSelection : PolyTimeComputable selection := by
    apply hDispatch.comp
    apply tuple_polytime [total, current, passed]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hQuota.comp hQuotaInput
    · exact hCurrent
    · exact hPassed
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let options (w : Str) := tup [first w, second w, askTag w, empty w]
  have hOptions : PolyTimeComputable options := by
    apply tuple_polytime [first, second, askTag, empty]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hFirst
    · exact hSecond
    · exact hAskTag
    · exact hEmpty
  refine ⟨fun w => select (frame (selection w) ++ options w), hSelect.comp ((hFrame.comp hSelection).append hOptions), ?_⟩
  intro V input tr C₀ d κ L bits r modes tape code hC hd hdK
  let K := modes.length
  let h := rspReplayHeader C₀ K d κ L bits tape
  let view := V.view input tape tr
  let w := rspVerifierRuntimeInput C₀ d κ L bits r modes tape code view
  let a : Fin 5 → Str := ![h, unary r, rspModeWord modes, code, view]
  let n := tr.length / 2
  let N := rspAttemptCount C₀ K d
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) n
  let coin := rspAttemptCoinsAt S κ L bits n tape
  let sk := (S.gen κ L (List.ofFn coin.keygen)).1
  let msg := rspAttemptFirstPacket A coin
  let prep := A.secondMessage
  let opt : Fin 4 → Str := ![msg, prep, rspVerifierTagMessage r log, []]
  let j := rspNextCase N tr.length (rspAttemptChecks C₀ d K log).toNat
  have hGet (k : Fin 5) : field k w = a k := hF k a
  have hRaw : raw.length = tr.length := by simp [raw]
  have hNatFrame (k : ℕ) : frame (unary k) = encNat k := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hCur : current w = unary tr.length := by
    change round (field 4 w) = _
    rw [hGet]
    exact hr V input tape tr
  have hHlf : half w = unary n := by
    dsimp only [half, Function.comp_apply]
    rw [hCur, hNatFrame]
    have hv : divis (encNat tr.length) = encNat tr.length ++ unary 2 := by simp [divis, StringTransducers.rewriteBits]
    rw [hv]
    exact hdv _ _
  have hRowEq : row w = tup [h, unary n] := by simp only [row, hGet, hHlf]; rfl
  have hParamEq (k : Fin 7) : param k w = (![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape] : Fin 7 → Str) k := by
    dsimp only [param, Function.comp_apply]
    rw [hGet]
    exact hH k ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  have hTotal : total w = unary N := by
    dsimp only [total, Function.comp_apply, quotaInput]
    rw [hParamEq, hParamEq, hParamEq]
    exact hN ![C₀,K,d]
  have hMessagesEq : messages w = tup [tup [sk,msg], prep] := by
    dsimp only [messages, Function.comp_apply, request]
    rw [hRowEq, hGet]
    exact hp C₀ d κ L bits n modes tape hC hd hdK
  have hFirstEq : first w = msg := by
    dsimp only [first, Function.comp_apply]
    rw [hMessagesEq, show part 0 (tup [tup [sk,msg],prep]) = tup [sk,msg] from hP 0 ![tup [sk,msg],prep]]
    exact hP 1 ![sk,msg]
  have hSecondEq : second w = prep := by
    dsimp only [second, Function.comp_apply]
    rw [hMessagesEq]
    exact hP 1 ![tup [sk,msg],prep]
  have hTagEq : askTag w = rspVerifierTagMessage r log := by
    dsimp only [askTag, Function.comp_apply]
    rw [hGet, hRowEq]
    have ht' := ht C₀ d κ L bits r modes (sourceFirstDecoder code) tape raw hC hd hdK
    rw [hRaw] at ht'
    exact ht'
  have hPassedEq : passed w = unary (rspAttemptChecks C₀ d K log).toNat := by
    dsimp only [passed, Function.comp_apply, scoreHeader]
    simp only [hGet, hHlf]
    exact hs V input tr C₀ d κ L bits modes tape code hC hd hdK
  have hChoice : selection w = unary j.val := by
    dsimp only [selection, Function.comp_apply]
    rw [hTotal, hCur, hPassedEq]
    exact hD ![N,tr.length,(rspAttemptChecks C₀ d K log).toNat]
  have hOptionEq : options w = tup (List.ofFn opt) := by
    have hz : List.flatMap (fun _ : Bool => ([] : Str)) w = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    have hEmptyValue : empty w = [] := by simp [empty, StringTransducers.rewriteBits, hz]
    simp only [options, hFirstEq, hSecondEq, hTagEq, hEmptyValue]
    rfl
  change select (frame (selection w) ++ options w) = _
  rw [hChoice, hNatFrame, hOptionEq]
  let replies := List.ofFn opt
  have hj : j.val < replies.length := by simp [replies]
  have hSplit : replies = replies.take j.val ++ replies[j.val] :: replies.drop (j.val+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hLen : (replies.take j.val).length = j.val := by simp [Nat.min_eq_left hj.le]
  have hOut : replies[j.val] = opt j := by
    change (List.ofFn opt)[j.val] = opt j
    rw [List.getElem_ofFn]
  have hf := hSel (replies.take j.val) (opt j) (tup (replies.drop (j.val+1)))
  rw [hLen] at hf
  have hSelectEq : select (encNat j.val ++ tup replies) = opt j := by
    conv_lhs => rw [hSplit]
    rw [hOut]
    simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using hf
  rw [hSelectEq, rspVerifierNext_select S κ L bits C₀ d r modes (sourceFirstDecoder code) tape raw]
  simp only [hRaw]
  rfl

end QSampVerif.HNTest
