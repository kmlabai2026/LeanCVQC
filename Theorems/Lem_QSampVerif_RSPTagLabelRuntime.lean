import Theorems.Lem_QSampVerif_RSPVoteRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- A private tag label consists of the original sampled basis and the
corresponding decoded outcome bit. -/
def rspTagLabelCode (label : Axis × Bool) : Str := tup [unary label.1.val, [label.2]]

/-- Read a tag basis and its own outcome from a kept attempt. This uses the
original tag tape segment and the original encrypted first-reply decoder. -/
theorem rspIndexedTagLabel_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str)
        (port : Fin 8), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
        f (tup [rspIndexedVoteInput C₀ d κ L bits i modes tape code reply, unary port.succ.val]) =
          rspTagLabelCode (record.axes port.succ, record.label port.succ) := by
  obtain ⟨decode, hDecode, hd⟩ := rspIndexedDecodedFirst_polytime hS
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨axes, hAxes, ha⟩ := rspTagAxesWord_polytime
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  obtain ⟨readBit, hReadBit, hb⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨getRequest, hGetRequest, hRequest⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨getTags, hGetTags, hTags⟩ := tupField_polytime (2 : Fin 6)
  let row := field 0 ∘ getRequest ∘ field 0
  have hRow : PolyTimeComputable row := (hField 0).comp (hGetRequest.comp (hField 0))
  let axisWord := axes ∘ getTags ∘ readCoins ∘ row
  have hAxisWord : PolyTimeComputable axisWord := hAxes.comp (hGetTags.comp (hCoins.comp hRow))
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime ..
  let idx := frame ∘ field 1
  have hIdx : PolyTimeComputable idx := hFrame.comp (hField 1)
  let axis (w : Str) := select (idx w ++ axisWord w)
  have hAxis : PolyTimeComputable axis := hSelect.comp (hIdx.append hAxisWord)
  let wrap := StringTransducers.rewriteBits (encNat 1) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let bit (w : Str) := readBit (idx w ++ wrap (decode (field 0 w)))
  have hBit : PolyTimeComputable bit := hReadBit.comp (hIdx.append (hWrap.comp (hDecode.comp (hField 0))))
  refine ⟨fun w => tup [axis w, bit w], hAxis.tup2 hBit, ?_⟩
  intro C₀ d κ L bits i modes tape code reply port hC hD hdK coins hKeep
  let seed := coins i
  let request := rspIndexedRequest C₀ d modes coins i
  let H := rspReplayHeader C₀ modes.length d κ L bits tape
  let req := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let input := rspIndexedVoteInput C₀ d κ L bits i modes tape code reply
  let w := tup [input, unary port.succ.val]
  let raw := rspAttemptDecode (sourceFirstDecoder code) request seed reply.1
  let words := [] :: List.ofFn (fun j => unary (sampleRSPTagAxes bits seed.tags j).val)
  let j := port.succ.val
  have hInput : field 0 w = input := hF 0 ![input, unary j]
  have hOrdinal : field 1 w = unary j := hF 1 ![input, unary j]
  have hRowSpec : row w = tup [H, unary i] := by
    dsimp only [row, Function.comp_apply]
    rw [hInput, show getRequest input = req from hRequest ![req,code,reply.1,reply.2]]
    exact hF 0 ![tup [H, unary i], rspModeWord modes]
  have hIdxSpec : idx w = encNat j := by
    dsimp only [idx, Function.comp_apply, frame]
    rw [hOrdinal, TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hWords : axisWord w = tup words := by
    dsimp only [axisWord, Function.comp_apply]
    rw [hRowSpec, hc, RSPAttemptCoins.encode_fields, hTags]
    exact ha bits seed.tags
  have hj : j < words.length := by
    have h := port.isLt
    simp only [words, List.length_cons, List.length_ofFn, j, Fin.val_succ]
    omega
  have hLen : (words.take j).length = j := by simp [min_eq_left hj.le]
  have hSplit : words = words.take j ++ words[j] :: words.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hValue : words[j] = unary (sampleRSPTagAxes bits seed.tags port).val := by
    change ([] :: List.ofFn (fun v => unary (sampleRSPTagAxes bits seed.tags v).val))[port.val + 1] = _
    rw [List.getElem_cons_succ, List.getElem_ofFn]
  have hAxisSpec : axis w = unary (sampleRSPTagAxes bits seed.tags port).val := by
    dsimp only [axis]
    rw [hIdxSpec, hWords]
    conv_lhs => rw [hSplit]
    rw [hValue]
    have h := hs (words.take j) (unary (sampleRSPTagAxes bits seed.tags port).val) (tup (words.drop (j+1)))
    rw [hLen] at h
    simpa only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc] using h
  have hBitSpec : bit w = [raw.getD j false] := by
    dsimp only [bit]
    rw [hIdxSpec, hInput, hd _ _ _ _ _ _ _ _ _ _ hC hD hdK]
    change readBit (encNat j ++ wrap raw) = _
    have hWrapped : wrap raw = encNat 1 ++ raw := by simp [wrap, StringTransducers.rewriteBits]
    rw [hWrapped, hb]
    simp only [List.ofFn_succ, Fin.val_zero, add_zero, List.ofFn_zero]
  change tup [axis w, bit w] = _
  rw [hAxisSpec, hBitSpec]
  have hPrep : rspChoosePreparation C₀ modes.length d seed.keep = true := hKeep
  have hAxisEq : (rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i).axes port.succ =
      sampleRSPTagAxes bits seed.tags port := by
    simp only [rspIndexedRetained, rspIndexedRequest, rspAttemptRequestAtCount, show
      rspChoosePreparation C₀ modes.length d (coins i).keep = true from hPrep, if_true, rspPreparationAxes_tag]
    rfl
  unfold rspTagLabelCode
  rw [hAxisEq]
  rfl

end QSampVerif.HNTest
