import Theorems.Lem_QSampVerif_RSPNativeMarkedCausality
import Theorems.Lem_QSampVerif_NativeMarkedCounterRates
import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit

set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The selected control after learning the original attempt type.
A test does not consult its next retained-position mark. -/
def rspIndexedMarkedPolicy (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (tape : RSPMarkedTape modes.length) (i : ℕ) : SourceSubstitution SourceDefectFamily :=
  if rspIndexedChoice C₀ modes.length d coins i then
    tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) else .real

/-- The protected slot record is available even once substitutions stop,
so the run can continue to count marks. -/
def rspIndexedMarkedSlot (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (tape : RSPMarkedTape modes.length) (i : ℕ) : Bool × Option SourceDefectFamily :=
  if rspIndexedChoice C₀ modes.length d coins i then
    let kept := rspIndexedMarkedKept C₀ modes.length d coins i
    (SourceCounters.nextTapeMark tape.marks kept, tape.familyAt kept)
  else (false, none)

/-- The compiled chronological prefix, with the history and live state
carried together. Each stage receives only the current decoded control,
request and original independent coin block. -/
def rspRunMarkedPrefix {X : Type*} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) : ℕ → X
  | 0 => initial
  | i+1 => stage i (rspIndexedRequest C₀ d modes coins i) (coins i)
      (rspIndexedMarkedSlot C₀ d modes coins tape i) (rspIndexedMarkedPolicy C₀ d modes coins tape i)
      (rspRunMarkedPrefix C₀ d modes coins tape stage initial i)

private theorem keptCongr (C₀ K d i : ℕ) (a b : ℕ → RSPAttemptCoins S κ L bits) (h : ∀ j < i, a j = b j) :
    rspIndexedMarkedKept C₀ K d a i = rspIndexedMarkedKept C₀ K d b i := by
  unfold rspIndexedMarkedKept rspKeptIndices
  congr 2
  apply List.filter_congr
  intro j hj
  simp only [rspIndexedChoice, h j (List.mem_range.mp hj)]

/-- A prefix over these actual attempt controls cannot depend on an unused
original coin block, even when each stage updates entangled quantum memory. -/
theorem rspRunMarkedPrefix_coins_congr {X : Type*} (C₀ d n : ℕ) (modes : List RSPComputationMode)
    (a b : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (hCoins : ∀ j < n, a j = b j) :
    rspRunMarkedPrefix C₀ d modes a tape stage initial n = rspRunMarkedPrefix C₀ d modes b tape stage initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hCurrent := hCoins n (Nat.lt_succ_self n)
    have hPrevious (k : ℕ) (hk : k < n) := hCoins k (hk.trans (Nat.lt_succ_self n))
    have hKept := keptCongr C₀ modes.length d n a b hPrevious
    have hRequest := rspIndexedRequest_prefix_congr C₀ d n modes a b (fun j hj => hCoins j (Nat.lt_succ_of_le hj))
    have hPolicy : rspIndexedMarkedPolicy C₀ d modes a tape n = rspIndexedMarkedPolicy C₀ d modes b tape n := by
      simp only [rspIndexedMarkedPolicy, hKept, rspIndexedChoice, hCurrent]
      rfl
    have hSlot : rspIndexedMarkedSlot C₀ d modes a tape n = rspIndexedMarkedSlot C₀ d modes b tape n := by
      simp only [rspIndexedMarkedSlot, hKept, rspIndexedChoice, hCurrent]
      rfl
    simp only [rspRunMarkedPrefix, hRequest, hCurrent, hPolicy, hSlot, ih hPrevious]

/-- If a retained slot has not yet been reached, changing its mark or
family cannot alter any preceding quantum or classical state. -/
theorem rspRunMarkedPrefix_unreached_slots {X : Type*} (C₀ d cut n : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (hMarks : ∀ j : Fin modes.length, j.val < cut → aux₀.marks j = aux₁.marks j)
    (hFamily : ∀ j : Fin modes.length, j.val < cut → aux₀.families j = aux₁.families j)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ cut) :
    rspRunMarkedPrefix C₀ d modes coins aux₀ stage initial n = rspRunMarkedPrefix C₀ d modes coins aux₁ stage initial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let choose := rspIndexedChoice C₀ modes.length d coins
    let slots := rspKeptIndices choose modes.length
    have hGrow : (slots n).length ≤ (slots (n+1)).length := by
      dsimp only [slots]
      rw [rspKeptIndices_succ]
      split <;> simp
    have hPrevious := ih (hGrow.trans hLimit)
    suffices hControls :
      rspIndexedMarkedPolicy C₀ d modes coins aux₀ n = rspIndexedMarkedPolicy C₀ d modes coins aux₁ n ∧
      rspIndexedMarkedSlot C₀ d modes coins aux₀ n = rspIndexedMarkedSlot C₀ d modes coins aux₁ n by
      simp only [rspRunMarkedPrefix, hPrevious, hControls.1, hControls.2]
    unfold rspIndexedMarkedPolicy rspIndexedMarkedSlot
    by_cases hChoose : rspIndexedChoice C₀ modes.length d coins n = true
    · simp only [hChoose, if_true]
      change aux₀.substitution d (slots n).length = aux₁.substitution d (slots n).length ∧
        (SourceCounters.nextTapeMark aux₀.marks (slots n).length, aux₀.familyAt (slots n).length) =
        (SourceCounters.nextTapeMark aux₁.marks (slots n).length, aux₁.familyAt (slots n).length)
      by_cases hFit : (slots n).length < modes.length
      · have hNext : (slots (n+1)).length = (slots n).length + 1 := by
          dsimp only [slots] at hFit ⊢
          rw [rspKeptIndices_succ]
          have hc : choose n = true := hChoose
          simp [hc, hFit]
        have hBelow : (slots n).length < cut := by
          change (slots (n+1)).length ≤ cut at hLimit
          omega
        refine ⟨aux₀.substitution_prefix_congr aux₁ d _ (fun j hj => hMarks j (hj.trans_lt hBelow))
          (fun j hj => hFamily j (hj ▸ hBelow)), ?_⟩
        simp only [SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit, dite_true,
          hMarks ⟨(slots n).length, hFit⟩ hBelow, hFamily ⟨(slots n).length, hFit⟩ hBelow]
      · simp [RSPMarkedTape.substitution, SourceCounters.nextTapeMark, RSPMarkedTape.familyAt, hFit]
    · simp [hChoose]

/-- Reading the actual completed source cycle by cycle, the branch mass
from its native operator depends only on original coin blocks already used. -/
theorem rspRunMarkedPrefix_update_future {X : Type*} (S : QFHEScheme) (κ L bits C₀ d n N : ℕ)
    (modes : List RSPComputationMode) (blocks : Fin N → Qubits (rspAttemptCoinWidth S κ L bits))
    (j : Fin N) (new : Qubits (rspAttemptCoinWidth S κ L bits)) (h : n ≤ j.val) (aux : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) :
    let e := rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits)
    let a := fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm (Function.update blocks j new)))
    let b := fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))
    rspRunMarkedPrefix C₀ d modes a aux stage initial n = rspRunMarkedPrefix C₀ d modes b aux stage initial n := by
  dsimp only
  apply rspRunMarkedPrefix_coins_congr
  intro k hk
  let i : Fin N := ⟨k, ((hk.trans_le h).trans j.isLt)⟩
  rw [← show i.val = k from rfl, rspAttemptCoinsAt_block S κ L bits N _ i, rspAttemptCoinsAt_block S κ L bits N _ i,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Function.update_of_ne]
  exact fun he => (Nat.ne_of_lt (hk.trans_le h)) (congrArg Fin.val he)

private theorem sourceKeepBlock_mean (S : QFHEScheme) (κ L bits C₀ K d : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    ((2 : ℝ) ^ rspAttemptCoinWidth S κ L bits)⁻¹ *
      (∑ block : Qubits (rspAttemptCoinWidth S κ L bits),
        if rspChoosePreparation C₀ K d (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep then 1 else 0) =
      (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits := by
  let W := rspAttemptCoinWidth S κ L bits
  let tail := (2 : ℝ) ^ ((bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L +
    S.encCoins κ (Question.frameWidth 9))
  have hCard (u : ℕ) : Fintype.card (Qubits u) = 2 ^ u := (Fintype.card_congr (bitsEquivFin u)).trans (Fintype.card_fin _)
  have hSplit (g : Qubits bits → ℝ) :
      (∑ block : Qubits W, g (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep) =
        tail * ∑ keep : Qubits bits, g keep := by
    rw [rspAttemptCoinBlock_sum S κ L bits (fun r => g r.keep)]
    simp only [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, tail, pow_add,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro keep _
    ring
  have hKeep : (∑ coin : Qubits bits, if rspChoosePreparation C₀ K d coin then (1 : ℝ) else 0) =
      (rspKeepThreshold C₀ K d bits : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, rspChoosePreparation_count C₀ K d bits hC hd hdK, mul_one]
  change ((2 : ℝ)^W)⁻¹ * (∑ block : Qubits W,
    (fun coin => if rspChoosePreparation C₀ K d coin then (1 : ℝ) else 0)
      (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep) = _
  rw [hSplit (fun coin => if rspChoosePreparation C₀ K d coin then (1 : ℝ) else 0), hKeep]
  have hWidth : (2 : ℝ)^W = (2 : ℝ)^bits * tail := by
    dsimp only [W, tail, rspAttemptCoinWidth]
    simp only [pow_add]
    ring
  rw [hWidth]
  have hPos : 0 < tail := by unfold tail; positivity
  field_simp

/-- For a chronological quantum or classical prefix on the original fair
seed, the next keep branch has its exact implemented probability. The
prefix observable can use every occupied old record and the full memory. -/
theorem rspRunMarkedPrefix_keep_factor {X : Type*} (S : QFHEScheme) (κ L bits C₀ d N : ℕ)
    (modes : List RSPComputationMode) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (j : Fin N) (aux : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (value : X → ℝ) :
    let W := rspAttemptCoinWidth S κ L bits
    let e := rspCoinTapeBlocks N W
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let mass := fun blocks => value (rspRunMarkedPrefix C₀ d modes
      (fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))) aux stage initial j.val)
    (∑ blocks : Fin N → Qubits W, (∏ i, μ (blocks i)) * mass blocks *
        (if rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits 0 (List.ofFn (blocks j))).keep then 1 else 0)) =
      (rspKeepThreshold C₀ modes.length d bits : ℝ) / (2 : ℝ)^bits *
        ∑ blocks : Fin N → Qubits W, (∏ i, μ (blocks i)) * mass blocks := by
  dsimp only
  let W := rspAttemptCoinWidth S κ L bits
  let e := rspCoinTapeBlocks N W
  let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
  let mass := fun blocks => value (rspRunMarkedPrefix C₀ d modes
    (fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))) aux stage initial j.val)
  let isKeep (block : Qubits W) : ℝ :=
    if rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits 0 (List.ofFn block)).keep then 1 else 0
  have hBlind (a b : Fin N → Qubits W) (hSame : ∀ i, i ≠ j → a i = b i) : mass a = mass b := by
    have hUpdate : Function.update b j (a j) = a := by
      funext i
      by_cases hi : i = j
      · subst i
        simp
      · rw [Function.update_of_ne hi, hSame i hi]
    have hRun := rspRunMarkedPrefix_update_future S κ L bits C₀ d j.val N modes b j (a j) le_rfl aux stage initial
    dsimp only at hRun
    rw [hUpdate] at hRun
    exact congrArg value hRun
  have hNorm : ∑ a, μ a = 1 := by
    have hc : Fintype.card (Qubits W) = 2 ^ W := (Fintype.card_congr (bitsEquivFin W)).trans (Fintype.card_fin _)
    simp [μ, Finset.sum_const, hc, nsmul_eq_mul]
  change (∑ blocks, (∏ i, μ (blocks i)) * mass blocks * isKeep (blocks j)) = _
  rw [independentTapeCoordinate_factor j μ isKeep mass hNorm hBlind]
  congr 1
  rw [show (∑ a, μ a * isKeep a) = ((2 : ℝ)^W)⁻¹ * ∑ a, isKeep a from (Finset.mul_sum ..).symm]
  exact sourceKeepBlock_mean S κ L bits C₀ modes.length d hC hd hdK

/-- For a fixed original source tape, conditioning on a chronological
prefix leaves the next unused dyadic mark and family at their original
law, even for a prefix observable on the entire entangled memory. -/
theorem rspRunMarkedPrefix_roundedFamily_factor {X : Type*} {families : ℕ}
    (C₀ d n : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (decodeFamily : Fin families → SourceDefectFamily) (coeff : Fin families → ℝ) (C r : ℝ) (precision : ℕ)
    (hC : 0 < C) (hCoeff : (∑ j, |coeff j|) ≤ C) (hr : r ∈ Set.Icc 0 1) (j : Fin modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (value : X → ℝ) (v : Option (Fin families) → ℝ)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ j.val) :
    let μ := sourceMarkRounded coeff C r precision
    let m := FiniteDyadicRounding.law (2 ^ precision) (sourceMarkCoin r) false
    let f := FiniteDyadicRounding.law (2 ^ precision) (sourceFamilyCoin coeff C) none
    let mass := fun z : Fin modes.length → Bool × Option (Fin families) => value (rspRunMarkedPrefix C₀ d modes coins
      ⟨fun i => (z i).1, fun i => (z i).2.map decodeFamily⟩ stage initial n)
    (∑ z : Fin modes.length → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z *
        (if (z j).1 then v (z j).2 else 0)) =
      (m true * ∑ a, f a * v a) * ∑ z : Fin modes.length → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z := by
  dsimp only
  apply markedFreshRoundedFamily_factor coeff C r precision hC hCoeff hr j _ _ v
  intro a b hSame
  apply congrArg value
  apply rspRunMarkedPrefix_unreached_slots C₀ d j.val n modes coins _ _ stage initial _ _ hLimit
  · intro i hi
    exact congrArg Prod.fst (hSame i (Fin.ne_of_lt hi))
  · intro i hi
    exact congrArg (fun p => p.2.map decodeFamily) (hSame i (Fin.ne_of_lt hi))

end QSampVerif.HNTest
