import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_RSPVerifierChoices
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private def residueStep {m : ℕ} (hm : 0 < m) (state : Fin m) (bit : Bool) : Fin m :=
  ⟨(2 * state.val + bit.toNat) % m, Nat.mod_lt _ hm⟩

private theorem accumulateResidue {m : ℕ} (hm : 0 < m) (start : Fin m) (k : ℕ) (coin : Qubits k) :
    ((List.ofFn coin).foldl (residueStep hm) start).val = (start.val * 2^k + bitsToNat coin) % m := by
  induction k generalizing start with
  | zero => simp [bitsToNat, Nat.mod_eq_of_lt start.isLt]
  | succ k ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih, bitsToNat_cons, pow_succ]
    change ((((2 * start.val + (coin 0).toNat) % m) * 2^k) + bitsToNat (Fin.tail coin)) % m = _
    let leader := 2 * start.val + (coin 0).toNat
    let tail := bitsToNat (Fin.tail coin)
    have hReset : ((leader % m) * 2^k + tail) % m = (leader * 2^k + tail) % m := by
      rw [Nat.add_mod ((leader % m) * 2^k), Nat.add_mod (leader * 2^k),
        Nat.mul_mod (leader % m), Nat.mod_mod, ← Nat.mul_mod leader]
    rw [hReset]
    congr 1
    dsimp only [leader, tail]
    ring

private theorem finiteResidueReadout_polytime {m : ℕ} (hm : 0 < m) (code : Fin m → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (k : ℕ) (coin : Qubits k),
      letI : NeZero m := ⟨hm.ne'⟩
      f (List.ofFn coin) = code (residueTicket (bitsEquivFin k coin)) := by
  let start : Fin m := ⟨0, hm⟩
  refine ⟨fun raw => code (raw.foldl (residueStep hm) start),
    FiniteStateReadout.polytime (residueStep hm) code start, ?_⟩
  intro k coin
  apply congrArg code
  apply Fin.ext
  rw [accumulateResidue hm start]
  simp [start, residueTicket, bitsEquivFin_apply]

/-- Original test questions are emitted from the fair-coin field by a fixed
residue scan and the exact test decoder. -/
theorem rspTestQuestionCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : ℕ) (coin : Qubits k),
      let trial := sourceTrial (sampleSourceCoins k coin)
      f (List.ofFn coin) = tup [trial.first.fixedCode (Question.frameWidth 9), trial.second.code] := by
  let code (j : Fin sourceCoinCount) : Str :=
    let t := sourceTrial (sourceCoinEquiv.symm j)
    tup [t.first.fixedCode (Question.frameWidth 9), t.second.code]
  obtain ⟨f, hf, hSpec⟩ := finiteResidueReadout_polytime sourceCoinCount_pos code
  exact ⟨f, hf, fun k coin => hSpec k coin⟩

/-- A fixed readout of the sampled preparation axes is emitted by the same
exact residue scan as the original packet. -/
theorem rspPreparationReadout_polytime (mode : RSPComputationMode) (choice : Fin 4)
    (readout : (Fin 9 → Axis) → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      f (List.ofFn coin) = readout (rspPreparationAxes mode choice (sampleRSPTagAxes bits coin)) := by
  let code (j : Fin (5^8)) : Str := readout (rspPreparationAxes mode choice (finFunctionFinEquiv.symm j))
  obtain ⟨f, hf, hSpec⟩ := finiteResidueReadout_polytime (m := 5^8) (by decide) code
  exact ⟨f, hf, fun bits coin => hSpec (tagSampleBits bits) coin⟩

/-- A fixed rerouting of the plaintext can be compiled without changing
the original preparation-axis sampler. -/
theorem rspPreparationQuestionCode_map_polytime (mode : RSPComputationMode) (choice : Fin 4)
    (request : (Fin 9 → Axis) → Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      let q := request (rspPreparationAxes mode choice (sampleRSPTagAxes bits coin))
      f (List.ofFn coin) = q.fixedCode (Question.frameWidth 9) :=
  rspPreparationReadout_polytime mode choice (fun axes => (request axes).fixedCode (Question.frameWidth 9))

/-- Original preparation questions are emitted with the exact tag-axis
sampler, for each of the two computation modes and four equatorial choices. -/
theorem rspPreparationQuestionCode_polytime (mode : RSPComputationMode) (choice : Fin 4) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      let q := preparationQuestion 9 (rspPreparationAxes mode choice (sampleRSPTagAxes bits coin))
      f (List.ofFn coin) = q.fixedCode (Question.frameWidth 9) :=
  rspPreparationQuestionCode_map_polytime mode choice (preparationQuestion 9)

/-- Emit the tag-axis tuple with a leading empty field for the computation
coordinate, so a tag port is addressed by its full preparation-coordinate index. -/
theorem rspTagAxesWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      f (List.ofFn coin) = tup ([] :: List.ofFn (fun i => unary (sampleRSPTagAxes bits coin i).val)) := by
  let code (j : Fin (5^8)) : Str :=
    tup ([] :: List.ofFn fun i => unary ((finFunctionFinEquiv.symm j : Fin 8 → Axis) i).val)
  obtain ⟨f, hf, hSpec⟩ := finiteResidueReadout_polytime (m := 5^8) (by decide) code
  exact ⟨f, hf, fun bits coin => hSpec (tagSampleBits bits) coin⟩

private theorem questionAnswer_le (q : Question 9) (h : q.jointSize ≤ 3) : q.answerBits ≤ 9 := by
  cases q with
  | basis | small => simp [Question.answerBits]
  | joint qs => exact h.trans (by decide)
  | bell shifted => cases shifted <;> decide

private theorem sourceTrial_clip (c : SourceTestCoins) (first second : Str) :
    (sourceTrial c).acceptsReport (first.take 9) (second.take 9) = (sourceTrial c).acceptsReport first second := by
  have h : (sourceTrial c).WithinFrame := cliffordTrial_withinFrame c
  unfold Trial.acceptsReport
  rw [List.take_take, List.take_take, min_eq_left (questionAnswer_le _ h.1), min_eq_left (questionAnswer_le _ h.2)]

private def rankBits (j : Fin sourceCoinCount) : Qubits 120 :=
  (bitsEquivFin 120).symm ⟨j.val, j.isLt.trans_le sourceCoinCount_le⟩

private theorem decodeRankBits (j : Fin sourceCoinCount) :
    sampleSourceCoins 120 (fun i => (List.ofFn (rankBits j)).getD i.val false) = sourceCoinEquiv.symm j := by
  have hRead : (fun i : Fin 120 => (List.ofFn (rankBits j)).getD i.val false) = rankBits j := by
    funext i
    have hi : i.val < (List.ofFn (rankBits j)).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  rw [hRead]
  unfold sampleSourceCoins rankBits
  rw [Equiv.apply_symm_apply]
  apply congrArg sourceCoinEquiv.symm
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

open HonestSourceEval UnaryTupleArithmetic

private def voteOnPacked (w : Str) : Str :=
  let tag := packetEvaluationKey w
  let labels := packetCiphertext w
  let first := packetEvaluationKey labels
  let second := packetCiphertext labels
  let trial := sourceTrial (sampleSourceCoins 120 (fun j => tag.getD j.val false))
  [trial.acceptsReport first second]

/-- The exact private win bit for every raw pair of reports, including short
reports and reports with arbitrary suffixes. -/
theorem rspTestAcceptsReport_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : ℕ) (coin : Qubits k) (first second : Str),
      f (tup [List.ofFn coin, first, second]) =
        [(sourceTrial (sampleSourceCoins k coin)).acceptsReport first second] := by
  obtain ⟨rank, hRank, hr⟩ := finiteResidueReadout_polytime sourceCoinCount_pos (fun j => List.ofFn (rankBits j))
  obtain ⟨take, hTake, ht⟩ := takePrefix_polytime
  obtain ⟨vote, hVote, hv⟩ := FiniteStateReadout.bounded_polytime 320 voteOnPacked
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let size := StringTransducers.rewriteBits (unary 9) [] (fun _ => [])
  have hSize : PolyTimeComputable size := StringTransducers.rewriteBits_polytime ..
  have hSizeEq (w : Str) : size w = unary 9 := by simp [size, StringTransducers.rewriteBits]
  let limit (i : Fin 3) (w : Str) := take (tup [size w, field i w])
  have hLimit (i : Fin 3) : PolyTimeComputable (limit i) := hTake.comp (hSize.tup2 (hField i))
  let prepare (w : Str) := tup [rank (field 0 w), tup [limit 1 w, limit 2 w]]
  refine ⟨vote ∘ prepare, hVote.comp (((hRank.comp (hField 0)).tup2 ((hLimit 1).tup2 (hLimit 2)))), ?_⟩
  intro k coin first second
  let w := tup [List.ofFn coin, first, second]
  let _ : NeZero sourceCoinCount := ⟨sourceCoinCount_pos.ne'⟩
  let selected : Fin sourceCoinCount := residueTicket (bitsEquivFin k coin)
  have hW : w = tup (List.ofFn (![List.ofFn coin, first, second] : Fin 3 → Str)) := rfl
  have hLim₁ : limit 1 w = first.take 9 := by
    dsimp only [limit]
    rw [hSizeEq, hW, hF]
    exact ht _ _
  have hLim₂ : limit 2 w = second.take 9 := by
    dsimp only [limit]
    rw [hSizeEq, hW, hF]
    exact ht _ _
  have hRankEq : rank (field 0 w) = List.ofFn (rankBits selected) := by rw [hW, hF]; exact hr k coin
  have hPrep : prepare w = tup [List.ofFn (rankBits selected), tup [first.take 9, second.take 9]] := by
    simp only [prepare, hRankEq, hLim₁, hLim₂]
  have hLen : (prepare w).length ≤ 320 := by
    rw [hPrep]
    simp only [tup, List.flatMap_cons, List.flatMap_nil, List.length_append, selfDelim_length,
      List.length_ofFn, List.length_take, List.length_nil]
    have h₁ := Nat.min_le_left 9 first.length
    have h₂ := Nat.min_le_left 9 second.length
    omega
  change vote (prepare w) = _
  rw [hv _ hLen, hPrep]
  simp only [voteOnPacked, packetCiphertext_tup, packetEvaluationKey_tup, decodeRankBits]
  exact congrArg (fun x : Bool => [x]) (sourceTrial_clip (sourceCoinEquiv.symm selected) first second)

end QSampVerif.HNTest
