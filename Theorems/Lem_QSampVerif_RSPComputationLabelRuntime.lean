import Theorems.Lem_QSampVerif_RSPVoteRuntime
import Theorems.Lem_QSampVerif_RSPInitialPad
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- Private encoding used to carry a retained source description into the
MBQC key update. -/
def RSPComputationLabel.encode : RSPComputationLabel → Str
  | .computational b => [false,b]
  | .equatorial u => true :: unary u.val

private def ordinalComputationLabel (ordinal : Fin 9) (label : Bool) : RSPComputationLabel :=
  if h : 5 ≤ ordinal.val then
    .equatorial (rspEquatorPhase ⟨ordinal.val - 5, by have hm := ordinal.isLt; omega⟩ label)
  else .computational label

private theorem ordinalComputationLabel_index (mode : RSPComputationMode) (choice : Fin 4) (label : Bool) :
    ordinalComputationLabel (rspRequestCodeIndex true mode choice) label =
      match mode with
      | .computational => .computational label
      | .equatorial => .equatorial (rspEquatorPhase choice label) := by
  have hc := choice.isLt
  cases mode
  · have h : (rspRequestCodeIndex true .computational choice).val = 1 + choice.val := by
      simp [rspRequestCodeIndex_value,RSPComputationMode.codeBit]
    have hSmall : ¬5 ≤ (rspRequestCodeIndex true .computational choice).val := by rw [h]; omega
    unfold ordinalComputationLabel
    rw [dif_neg hSmall]
  · have h : (rspRequestCodeIndex true .equatorial choice).val = 5 + choice.val := by
      simp [rspRequestCodeIndex_value,RSPComputationMode.codeBit]
    have hLarge : 5 ≤ (rspRequestCodeIndex true .equatorial choice).val := by rw [h]; omega
    unfold ordinalComputationLabel
    rw [dif_pos hLarge]
    congr 2
    apply Fin.ext
    change (rspRequestCodeIndex true .equatorial choice).val - 5 = choice.val
    omega

private def decodeOrdinalLabel (word : Str) : Str :=
  let slot := (packetEvaluationKey word).length % 9
  let label := (packetCiphertext word).getD 0 false
  (ordinalComputationLabel ⟨slot,Nat.mod_lt _ (by decide)⟩ label).encode

/-- Decode the original computation bit and basis of a kept attempt into
the private description for Protocol 14.1. -/
theorem rspIndexedComputationLabel_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code : Str) (reply : Str × Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
        f (rspIndexedVoteInput C₀ d κ L bits i modes tape code reply) = (rspComputationLabel record).encode := by
  obtain ⟨index,hIndex,hi⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨decode,hDecode,hd⟩ := rspIndexedDecodedFirst_polytime hS
  obtain ⟨read,hRead,hr⟩ := takePrefix_polytime
  obtain ⟨get,hGet,hg⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨classify,hClassify,hc⟩ := FiniteStateReadout.bounded_polytime 20 decodeOrdinalLabel
  let frame := StringTransducers.rewriteBits (selfDelim (unary 1)) [] (fun b => [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  let label := read ∘ (fun raw => frame (selfDelim raw)) ∘ decode
  have hLabel : PolyTimeComputable label := hRead.comp
    ((hFrame.comp StringTransducers.selfDelim_polytime).comp hDecode)
  let packed (w : Str) := tup [index (get w),label w]
  have hPacked : PolyTimeComputable packed := (hIndex.comp hGet).tup2 hLabel
  refine ⟨classify ∘ packed,hClassify.comp hPacked,?_⟩
  intro C₀ d κ L bits i modes tape code reply hC hD hdK coins hKeep
  let r := coins i
  let A := rspIndexedRequest C₀ d modes coins i
  let record := rspIndexedRetained (sourceFirstDecoder code) C₀ d modes coins (fun _ => reply) i
  let j := rspIndexedCodeIndex C₀ d modes coins i
  let w := rspIndexedVoteInput C₀ d κ L bits i modes tape code reply
  let requestInput := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let first := rspAttemptDecode (sourceFirstDecoder code) A r reply.1
  let rawBit := first.getD 0 false
  let retained := (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length
  let chosenMode := modes.getD retained .computational
  let choice := bitsEquivFin 2 r.equatorial
  have hGetSpec : get w = requestInput := hg ![requestInput,code,reply.1,reply.2]
  have hIdx : index (get w) = unary j.val := by rw [hGetSpec]; exact hi C₀ d κ L bits i modes tape hC hD hdK
  have hFirst : decode w = first := hd C₀ d κ L bits i modes tape code reply hC hD hdK
  have hLabelSpec : label w = first.take 1 := by
    dsimp only [label,Function.comp_apply]
    rw [hFirst]
    have he : frame (selfDelim first) = tup [unary 1,first] := by simp [frame,StringTransducers.rewriteBits,tup]
    rw [he]
    exact hr 1 first
  have hPrep : j = rspRequestCodeIndex true chosenMode choice := by
    simp only [j,rspIndexedCodeIndex,hKeep,chosenMode,retained,choice,r]
  have hAxes : record.axes 0 = chosenMode.axis choice := by
    have h : rspChoosePreparation C₀ modes.length d (coins i).keep = true := hKeep
    simp only [record,rspIndexedRetained,rspIndexedRequest,rspAttemptRequestAtCount,h,if_true,rspPreparationAxes_computation,
      chosenMode,retained,choice,r]
  have hLab : record.label 0 = rawBit := rfl
  have hPackedSpec : packed w = tup [unary j.val,first.take 1] := by simp only [packed,hIdx,hLabelSpec]
  have hLen : (packed w).length ≤ 20 := by
    rw [hPackedSpec]
    simp only [tup,List.flatMap_cons,List.flatMap_nil,List.length_append,selfDelim_length,
      unary,List.length_replicate,List.length_take,List.length_nil]
    have hJ := j.isLt
    have hSmall := Nat.min_le_left 1 first.length
    omega
  change classify (packed w) = _
  rw [hc _ hLen,hPackedSpec]
  simp only [decodeOrdinalLabel,packetEvaluationKey_tup,packetCiphertext_tup,unary,List.length_replicate,
    Nat.mod_eq_of_lt j.isLt,reportPrefix_getD first 0 1 (by decide)]
  change (ordinalComputationLabel j rawBit).encode = _
  rw [hPrep, ordinalComputationLabel_index]
  cases hm : chosenMode
  · have hz : record.axes 0 = Z := by rw [hAxes,hm]; rfl
    rw [rspComputationLabel_computational record hz,hLab]
  · have he : record.axes 0 = RSPComputationMode.equatorial.axis choice := hAxes.trans (congrArg (fun x => x.axis choice) hm)
    rw [rspComputationLabel_equatorial record choice he,hLab]

end QSampVerif.HNTest
