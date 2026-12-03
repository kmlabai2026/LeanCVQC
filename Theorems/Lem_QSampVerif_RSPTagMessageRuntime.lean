import Theorems.Lem_QSampVerif_RSPKeepSchedule

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

private theorem rspKeptIndices_filter (choose : ℕ → Bool) (K n : ℕ) :
    rspKeptIndices choose K n = (List.range n).filter fun i =>
      choose i && decide ((rspKeptIndices choose K i).length < K) := by
  induction n with
  | zero => simp [rspKeptIndices]
  | succ n ih =>
    rw [rspKeptIndices_succ, List.range_succ, List.filter_append, ← ih]
    by_cases h : (choose n && decide ((rspKeptIndices choose K n).length < K)) = true
    · simp only [h, if_true, List.filter_cons, List.filter_nil]
    · simp only [h, Bool.false_eq_true, if_false, List.filter_cons, List.filter_nil, List.append_nil]

/-- Emit the original retained attempt IDs as a framed unary tuple in
chronological order, stopping at the requested number of preparations. -/
theorem rspVerifierKeptIndicesWord_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits n : ℕ) (tape : Str), 1 ≤ C₀ → 0 < d → d ≤ K →
        let choose := rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary n]) =
          tup ((rspKeptIndices choose K n).map unary) := by
  obtain ⟨keep, hKeep, hk⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨count, hCount, hn⟩ := rspIndexedKeepCount_polytime hS
  obtain ⟨emit, hEmit, he⟩ := RepeatEmitter.repeatPayload_polytime
  obtain ⟨gate, hGate, hg⟩ := ifLt (argument (1 : Fin 3)) (argument 2) (argument 0) (constant 0)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨getK, hGetK, hK⟩ := tupField_polytime (1 : Fin 7)
  let toUnary := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hUnary : PolyTimeComputable toUnary := StringTransducers.rewriteBits_polytime ..
  let packed (w : Str) := tup [toUnary (keep w), count w, getK (field 0 w)]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [toUnary ∘ keep, count, getK ∘ field 0]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hUnary.comp hKeep
    · exact hCount
    · exact hGetK.comp (hField 0)
  let frame := TicketWordAssembly.affineField 1 0
  let body (w : Str) := emit (frame (gate (packed w)) ++ selfDelim (field 1 w))
  have hBody : PolyTimeComputable body := hEmit.comp
    (((TicketWordAssembly.affineField_polytime _ _).comp (hGate.comp hPacked)).append
      (StringTransducers.selfDelim_polytime.comp (hField 1)))
  obtain ⟨out, hOut, ho⟩ := NativeTemplateStream.indexedRows_polytime hBody
  refine ⟨out, hOut, ?_⟩
  intro C₀ K d κ L bits n tape hc hd hdK
  let header := rspReplayHeader C₀ K d κ L bits tape
  let word (i : ℕ) := tup [header, unary i]
  let choose := rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)
  let retained (i : ℕ) := (rspKeptIndices choose K i).length
  let keepIndex (i : ℕ) := choose i && decide (retained i < K)
  have hFrame (c : ℕ) : frame (unary c) = encNat c := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  have hOne (i : ℕ) : body (word i) = if keepIndex i then selfDelim (unary i) else [] := by
    have hChosen : toUnary (keep (word i)) = unary (choose i).toNat := by
      rw [hk C₀ K d κ L bits i tape hc hd hdK]
      change toUnary [choose i] = _
      cases choose i <;> rfl
    have hCountEq : count (word i) = unary (retained i) := hn C₀ K d κ L bits i tape hc hd hdK
    have hLimit : getK (field 0 (word i)) = unary K := by
      rw [show field 0 (word i) = header from hF 0 ![header, unary i]]
      exact hK ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
    have hFieldIndex : field 1 (word i) = unary i := hF 1 ![header, unary i]
    have hGateEq : gate (packed (word i)) = unary (if retained i < K then (choose i).toNat else 0) := by
      simp only [packed, hChosen, hCountEq, hLimit]
      exact hg ![(choose i).toNat, retained i, K]
    dsimp only [body]
    rw [hGateEq, hFrame, hFieldIndex, he]
    by_cases hl : retained i < K
    · cases hc' : choose i <;> simp [keepIndex, hl, hc', RepeatEmitter.repeatPayload]
    · simp [keepIndex, hl, RepeatEmitter.repeatPayload]
  rw [ho]
  change (List.range n).flatMap (fun i => body (word i)) = _
  simp_rw [hOne]
  rw [show rspKeptIndices choose K n = (List.range n).filter keepIndex from rspKeptIndices_filter choose K n]
  generalize List.range n = rows
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    cases h : keepIndex x <;> simp [h, ih, tup]

/-- Compute the literal tag packet from the original tape. The only data
sent are the grid size and chronological retained attempt IDs. -/
theorem rspVerifierTagMessage_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits r : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
        (tape : Str) (raw : List Str), 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary r, tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary (raw.length/2)]]) =
          rspVerifierTagMessage r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw) := by
  obtain ⟨indices, hIndices, hi⟩ := rspVerifierKeptIndicesWord_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => tup [field 0 w, indices (field 1 w)], (hField 0).tup2 (hIndices.comp (hField 1)), ?_⟩
  intro C₀ d κ L bits r modes decode tape raw hc hd hdK
  let indexInput := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary (raw.length/2)]
  let w := tup [unary r, indexInput]
  have hR : field 0 w = unary r := hF 0 ![unary r,indexInput]
  have hIndex : field 1 w = indexInput := hF 1 ![unary r,indexInput]
  change tup [field 0 w, indices (field 1 w)] = _
  rw [hR, hIndex, hi _ _ _ _ _ _ _ _ hc hd hdK, rspVerifierPrefixLog_eq_indexed]
  simp [rspVerifierTagMessage, rspIndexedLog, List.map_map, Function.comp_def, rspIndexedRetained]

end QSampVerif.HNTest
