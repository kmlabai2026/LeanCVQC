import Theorems.Lem_QSampVerif_NativeSourceHistoryCurrentAverage
import Theorems.Lem_QSampVerif_NativeSourceStoppedMarkLaw

set_option autoImplicit false
set_option maxRecDepth 9900
set_option maxHeartbeats 2600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity FiniteDyadicRounding
open scoped BigOperators Classical

theorem sourceTapeEntryWeight_sum (K bits d : ℕ) (hdK : d ≤ K) : ∑ a, sourceTapeEntryWeight K bits d a = 1 := by
  let r := (d : ℝ)/(2*K)
  have hr : r ∈ Set.Icc 0 1 := by
    refine ⟨by dsimp only [r]; positivity,?_⟩
    by_cases hK : K = 0
    · simp [r,hK]
    · dsimp only [r]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show d ≤ 2*K by omega))
  let m := 2^bits
  have hMark := law_sum m (by unfold m; positivity) (sourceMarkCoin r) false
    (sourceMarkCoin_nonneg r hr.1 hr.2) (sourceMarkCoin_sum r)
  have hFamily : ∑ f, (sourceDefectFamilyTicketCount m f : ℝ)/m = 1 := by
    simp_rw [sourceDefectFamilyTicketCount_eq]
    exact law_sum m (by unfold m; positivity) sourceDefectFamilyLaw none sourceDefectFamilyLaw_nonneg sourceDefectFamilyLaw_sum
  simp only [sourceTapeEntryWeight,Fintype.sum_prod_type,← Finset.mul_sum,hFamily,mul_one,hMark,r,m]

/-- On a fixed original schedule, the next retained mark and its family
are fresh for the entire strict-prefix quantum state and counter. -/
theorem sourceHistory_currentMark_average {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str) (clip : ℕ)
    (hK : d ≤ modes.length) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (blocks : Fin rounds → Qubits (rspAttemptCoinWidth S κ L bits))
    (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val)
    (j : Fin modes.length)
    (score : SourceCounters i.val modes.length d → QState (nativeSourceWidth P.n i.val) → Bool × Option SourceDefectFamily → ℝ) :
    let K := modes.length
    let μ := sourceTapeEntryWeight K bits d
    let x := fun z => sourceHistoryOfBlocks S κ L blocks z aux
    (∀ z, rspIndexedMarkedKept C₀ K d ((x z).coins S κ L) i.val ≤ j.val) →
    let count := fun z => (x z).counters S right decode C₀ d κ L clip modes p
    let state := fun z => nativeArenaHistoryKet ((x z).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val p
    (∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ k, μ (z k)) * score (count z) (state z) (z j)) =
      ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ k, μ (z k)) * ∑ a, μ a * score (count z) (state z) a := by
  intro K μ x hLimit count state
  let read (z : Fin K → Bool × Option SourceDefectFamily) := (count z,state z)
  have hRead (a b : Fin K → Bool × Option SourceDefectFamily) (h : ∀ k, k ≠ j → a k = b k) : read a = read b := by
    let coins := (x a).coins S κ L
    have hSame (idx : Fin K) (hj : idx.val < j.val) : a idx = b idx := h idx (Fin.ne_of_lt hj)
    have hRank : rspIndexedMarkedKept C₀ K d coins i.val < K := (hLimit a).trans_lt j.isLt
    have hAgree (idx : Fin K) (hi : idx.val < j.val) :
        (x a).tape.marks idx = (x b).tape.marks idx ∧ (x a).tape.families idx = (x b).tape.families idx :=
      ⟨congrArg Prod.fst (hSame idx hi),congrArg Prod.snd (hSame idx hi)⟩
    have hControl (k : Fin rounds) (hk : k.val < i.val) (hKeep : rspIndexedChoice C₀ K d coins k.val = true) :
        let rank := rspIndexedMarkedKept C₀ K d coins k.val
        (∀ idx : Fin K, idx.val ≤ rank → (x a).tape.marks idx = (x b).tape.marks idx) ∧
        (∀ idx : Fin K, idx.val = rank → (x a).tape.families idx = (x b).tape.families idx) := by
      intro rank
      have hOld := (rspIndexedMarkedKept_lt_future C₀ K d coins hk hKeep hRank).trans_le (hLimit a)
      exact ⟨fun idx hidx => (hAgree idx (hidx.trans_lt hOld)).1,
        fun idx hidx => (hAgree idx (hidx.trans_lt hOld)).2⟩
    have hState := NativeSourceHistoryInputs.prefix_congr S reference right P C₀ d κ L modes decode code clip anchor
      i.val i.isLt.le (x a) (x b) (fun _ _ => rfl) (fun _ _ => ⟨rfl,rfl,rfl⟩) hControl
      (fun idx hidx => hAgree idx (hidx.trans_le (hLimit a)))
    exact Prod.ext (hState.2 p) (congrFun hState.1 p)
  exact independentTapeCurrent_average j μ (sourceTapeEntryWeight_sum K bits d hK) read
    (fun s a => score s.1 s.2 a) hRead

/-- The current diagnosis and reconstruction coin block is uniform
conditional on any earlier logical state and observed counter. -/
theorem sourceHistory_currentAux_average {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (i : Fin rounds) (blocks : Fin rounds → Qubits (rspAttemptCoinWidth S κ L bits))
    (z : Fin modes.length → Bool × Option SourceDefectFamily) (p : NativeArenaHistory (ScheduledHistoryReport P) i.val)
    (score : SourceCounters i.val modes.length d → QState (nativeSourceWidth P.n i.val) → Qubits (sourceAuxBlockWidth bits) → ℝ) :
    let W := sourceAuxBlockWidth bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let x := fun aux => sourceHistoryOfBlocks S κ L blocks z aux
    let count := fun aux => (x aux).counters S right decode C₀ d κ L clip modes p
    let state := fun aux => nativeArenaHistoryKet ((x aux).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val p
    (∑ aux : Fin rounds → Qubits W, (∏ k, μ (aux k)) * score (count aux) (state aux) (aux i)) =
      ∑ aux : Fin rounds → Qubits W, (∏ k, μ (aux k)) * ∑ a, μ a * score (count aux) (state aux) a := by
  intro W μ x count state
  let read (aux : Fin rounds → Qubits W) := (count aux,state aux)
  have hNorm : ∑ a, μ a = 1 := by
    simpa only [μ,rspFairAverage,Finset.mul_sum,mul_one] using rspFairAverage_const W 1
  have hRead (a b : Fin rounds → Qubits W) (h : ∀ j, j ≠ i → a j = b j) : read a = read b := by
    have hAux (j : Fin rounds) (hj : j.val < i.val) :
        (x a).diagnostic j = (x b).diagnostic j ∧ (x a).twirl j = (x b).twirl j ∧ (x a).phase j = (x b).phase j := by
      have he := h j (Fin.ne_of_lt hj)
      exact ⟨congrArg (· ∘ NativePacket.coreWire (tagSampleBits bits) (19+1)) he,
        congrArg (· ∘ NativePacket.packetWire (tagSampleBits bits) (19+1) ∘ NativePacket.coreWire 19 1) he,
        congrArg (fun r => r (NativePacket.packetWire (tagSampleBits bits) (19+1) (NativePacket.packetWire 19 1 0))) he⟩
    have hOld := NativeSourceHistoryInputs.prefix_congr S reference right P C₀ d κ L modes decode code clip anchor i.val i.isLt.le
      (x a) (x b) (fun _ _ => rfl) hAux (fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => ⟨rfl,rfl⟩)
    exact Prod.ext (hOld.2 p) (congrFun hOld.1 p)
  exact independentTapeCurrent_average i μ hNorm read (fun y a => score y.1 y.2 a) hRead

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
