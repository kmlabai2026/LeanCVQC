import Theorems.Lem_QSampVerif_NativeSourceHistoryFailureAverage
import Theorems.Lem_QSampVerif_NativeSourceHistoryMarkAverage

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 3300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped BigOperators Classical Matrix

/-- Fixing the earlier keep counter fixes the next retained mark rank.
The current mark and family can be integrated with the earlier stage
ket and counter held fixed. -/
theorem sourceHistory_keepFailure_nextMark {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (hdK : d ≤ modes.length)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (blocks : Fin rounds → Qubits (rspAttemptCoinWidth S κ L bits))
    (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) (c : SourceCounters i.val modes.length d)
    (hFit : c.keeps.val < modes.length) :
    let K := modes.length
    let μ := sourceTapeEntryWeight K bits d
    let j : Fin K := ⟨c.keeps.val,hFit⟩
    let x := fun z => sourceHistoryOfBlocks S κ L blocks z aux
    let score := sourceHistoryFailureValue S reference right P C₀ d κ L modes code clip anchor i c
    (∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ k, μ (z k)) * score (z j) (x z)) =
      ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ k, μ (z k)) * ∑ a, μ a * score a (x z) := by
  intro K μ j x score
  let decode := sourceFirstDecoder code
  let z₀ : Fin K → Bool × Option SourceDefectFamily := fun _ => (false,none)
  let rank := rspIndexedMarkedKept C₀ K d ((x z₀).coins S κ L) i.val
  let fresh := (x z₀).diagnostic i
  let count (z : Fin K → Bool × Option SourceDefectFamily) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    (x z).counters S right decode C₀ d κ L clip modes p
  let φ (z : Fin K → Bool × Option SourceDefectFamily) :=
    nativeArenaHistoryKet ((x z).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val
  let localScore (k : SourceCounters i.val K d) (v : QState (nativeSourceWidth P.n i.val)) (a : Bool × Option SourceDefectFamily) :=
    if k = c then sourceFailureAtEntry S P d κ L modes code anchor i c v fresh a else 0
  have hScore (z : Fin K → Bool × Option SourceDefectFamily) (a : Bool × Option SourceDefectFamily) :
      score a (x z) = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, localScore (count z p) (φ z p) a := rfl
  by_cases hRank : rank ≤ j.val
  · have hAvg (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
      sourceHistory_currentMark_average S reference right P C₀ d κ L modes decode code clip hdK anchor i blocks aux p j localScore
        (fun _ => hRank)
    dsimp only at hAvg
    calc
      _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ z, (∏ k, μ (z k)) * localScore (count z p) (φ z p) (z j) := by
        simp_rw [hScore,Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ z, (∏ k, μ (z k)) * ∑ a, μ a * localScore (count z p) (φ z p) a :=
        Finset.sum_congr rfl (fun p _ => hAvg p)
      _ = _ := by
        simp only [Finset.mul_sum,hScore]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_comm]
  · have hNever (z : Fin K → Bool × Option SourceDefectFamily) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) : count z p ≠ c := by
      intro h
      have hAt := ((x z).counters_rank S right decode C₀ d κ L clip modes p).1
      change rank = min K (count z p).keeps.val at hAt
      rw [h,min_eq_right hFit.le] at hAt
      exact hRank hAt.le
    simp only [hScore,localScore,hNever,if_false,Finset.sum_const_zero,mul_zero]

/-- The rounded mark probability separates from the independently sampled
family probability and the preparation axes. A non-active entry has zero
counted failure contribution. -/
theorem sourceFailureAtEntry_average {rounds bits t : ℕ} (S : QFHEScheme) (P : Prover) (d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters t modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) (fresh : Qubits (tagSampleBits bits)) :
    let K := modes.length
    let r := (d : ℝ)/(2*K)
    let mark := FiniteDyadicRounding.law (2^bits) (sourceMarkCoin r) false true
    let familyWeight := fun f : Option SourceDefectFamily => (sourceDefectFamilyTicketCount (2^bits) f : ℝ)/(2^bits : ℕ)
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let core := nativeSourceLiveCore P.n i.val
    (∑ a, sourceTapeEntryWeight K bits d a * sourceFailureAtEntry S P d κ L modes code anchor i c φ fresh a) =
      if c.keeps.val < K ∧ c.marks.val < d then mark * ∑ family : Option SourceDefectFamily, familyWeight family *
        (match family with
        | none => 0
        | some f => rspFairAverage fun tags => rspFairAverage fun equatorial =>
            sourceEffectValue (embedOp (physicalSourceBadEffect S κ L first second (sourceFirstDecoder code) (anchor i)
              (sourceFailureAxes modes c fresh tags equatorial f)) core) φ)
      else 0 := by
  intro K r mark familyWeight first second core
  by_cases h : c.keeps.val < K ∧ c.marks.val < d
  · rw [if_pos h,Fintype.sum_prod_type,Fintype.sum_bool]
    have hFit : c.keeps.val < modes.length := h.1
    simp [sourceFailureAtEntry,hFit,h.2]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro family _
    exact mul_assoc ..
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    have ha : ¬(c.keeps.val < modes.length ∧ c.marks.val < d ∧ a.1 = true) := fun ha => h ⟨ha.1,ha.2.1⟩
    simp [sourceFailureAtEntry,ha]

theorem weightedSum_swap {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f : A → B → ℝ) :
    (∑ a, u a * ∑ b, v b * f a b) = ∑ b, v b * ∑ a, u a * f a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))

/-- After forgetting the current original coin block and the fresh
retained entry, the physical failure share keeps both exact laws. -/
theorem sourceHistory_keepFailure_coinAndMark {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits))
    (c : SourceCounters i.val modes.length d)
    (hFit : ∀ (coin : RSPAttemptCoins S κ L bits) (axes : Fin 9 → Axis),
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) :
    let K := modes.length
    let W := rspAttemptCoinWidth S κ L bits
    let μ := sourceTapeEntryWeight K bits d
    let ζ (_ : Fin rounds → Qubits W) := ∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹
    let x := fun blocks z => sourceHistoryOfBlocks S κ L blocks z aux
    let decode := sourceFirstDecoder code
    let score := sourceHistoryFailureValue S reference right P C₀ d κ L modes code clip anchor i c
    (∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ k, μ (z k)) * ∑ blocks : Fin rounds → Qubits W, ζ blocks *
        (x blocks z).tagWeight S reference right P C₀ d κ L modes decode code clip anchor c .keepFailure) =
      ((rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits) * ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ k, μ (z k)) *
        ∑ blocks : Fin rounds → Qubits W, ζ blocks * ∑ a, μ a * score a (x blocks z) := by
  intro K W μ ζ x decode score
  let w (z : Fin K → Bool × Option SourceDefectFamily) := ∏ k, μ (z k)
  let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
  let get (z : Fin K → Bool × Option SourceDefectFamily) : Bool × Option SourceDefectFamily :=
    if he : c.keeps.val < K then z ⟨c.keeps.val,he⟩ else (false,none)
  calc
    _ = ∑ z, w z * (q * ∑ blocks, ζ blocks * score (get z) (x blocks z)) := by
      exact Finset.sum_congr rfl (fun z _ => congrArg (w z * ·)
        (sourceHistory_keepFailure_average S reference right P C₀ d κ L modes code clip hC hd hdK anchor i z aux c hFit))
    _ = q * ∑ blocks, ζ blocks * ∑ z, w z * score (get z) (x blocks z) := by
      rw [← weightedSum_swap w ζ]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))
    _ = q * ∑ blocks, ζ blocks * ∑ z, w z * ∑ a, μ a * score a (x blocks z) := by
      apply congrArg (q * ·)
      apply Finset.sum_congr rfl
      intro blocks _
      apply congrArg (ζ blocks * ·)
      by_cases h : c.keeps.val < K
      · simp only [get,dif_pos h]
        exact sourceHistory_keepFailure_nextMark S reference right P C₀ d κ L modes code clip hdK anchor i blocks aux c h
      · have h0 (a : Bool × Option SourceDefectFamily) (z : Fin K → Bool × Option SourceDefectFamily) : score a (x blocks z) = 0 := by
          unfold score sourceHistoryFailureValue sourceHistoryFailureValueAt sourceFailureAtEntry
          simp [show ¬c.keeps.val < modes.length from h]
        simp only [h0,mul_zero,Finset.sum_const_zero]
    _ = _ := congrArg (q * ·) (weightedSum_swap ζ w _)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
