import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterRun
import Theorems.Lem_QSampVerif_NativeProtectedHistory
import Theorems.Lem_QSampVerif_SourceFreshMarks

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

namespace NativeMarkedCounterTrajectory

/-- Forget the destination counter and retain the exact attempt tag. -/
noncomputable def tagMass {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) : ℝ :=
  ∑ y, X.joint i c a y

theorem tagMass_eq {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) :
    X.tagMass i c a = ∑ x : Qubits m, if X.prior i x = c ∧ X.attempt i x = a then ‖X.state (i+1) x‖ ^ 2 else 0 := by
  rw [tagMass]
  simp only [joint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : X.prior i x = c ∧ X.attempt i x = a
  · rw [if_pos hx]
    simp only [hx.1, hx.2, true_and]
    rw [Finset.sum_eq_single (X.counts (i+1) x)]
    · simp
    · intro y _ hy
      exact if_neg hy.symm
    · simp
  · have hf (y : SourceCounters (i + 1) K d) :
        ¬(X.prior i x = c ∧ X.attempt i x = a ∧ X.counts (i+1) x = y) := fun h => hx ⟨h.1, h.2.1⟩
    simp only [if_neg hx, hf, if_false, Finset.sum_const_zero]

theorem tagMass_nonneg {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (a : SourceAttempt) : 0 ≤ X.tagMass i c a :=
  Finset.sum_nonneg fun y _ => X.joint_nonneg i c a y

/-- Both keep tags come from the same private branch choice, independently
of whether the subsequent measurement contributes a counted failure. -/
def isKeep : SourceAttempt → Bool
  | .keep | .keepFailure => true
  | .testLoss | .testWin => false

theorem tagMass_branch {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (branch : Qubits m → Bool)
    (hBranch : ∀ x, X.state (i+1) x ≠ 0 → isKeep (X.attempt i x) = branch x) (b : Bool) :
    (if b then X.tagMass i c .keep + X.tagMass i c .keepFailure else X.tagMass i c .testLoss + X.tagMass i c .testWin) =
      ∑ x : Qubits m, if X.prior i x = c ∧ branch x = b then ‖X.state (i+1) x‖ ^ 2 else 0 := by
  cases b <;>
    simp only [Bool.false_eq_true, if_false, if_true, tagMass_eq, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro x _ <;> by_cases hx : X.state (i+1) x = 0
  all_goals try { simp [hx] }
  all_goals
    rw [← hBranch x hx]
    cases X.attempt i x <;> by_cases hOld : X.prior i x = c <;> simp [hOld, isKeep]

/-- Events from the protected pre-attempt counters and the branch coin can
be transported through the whole stage before forgetting its outcomes. -/
theorem tagMass_branch_of_preservation {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (branch : Qubits m → Bool) (C : Layered m)
    (hState : X.state (i+1) = runLayered C (X.state i))
    (hRead : ∀ x, X.state (i+1) x ≠ 0 → isKeep (X.attempt i x) = branch x)
    (hPreserve : ∀ l ∈ C, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ x b,
      (X.prior i (Function.update x j b), branch (Function.update x j b)) = (X.prior i x, branch x)) (b : Bool) :
    (if b then X.tagMass i c .keep + X.tagMass i c .keepFailure else X.tagMass i c .testLoss + X.tagMass i c .testWin) =
      ∑ x : Qubits m, if X.prior i x = c ∧ branch x = b then ‖X.state i x‖ ^ 2 else 0 := by
  rw [X.tagMass_branch i c branch hRead b, hState]
  simpa only [Prod.mk.injEq] using runLayered_preserves_history_mass (fun x => (X.prior i x, branch x))
    (c, b) C hPreserve (X.state i)

/-- The two fresh-coin branch marginals can be read before the source
call whenever the full counter/coin projection commutes with that call. -/
theorem tagMass_branch_of_commutes {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (i : ℕ) (c : SourceCounters i K d) (branch : Qubits m → Bool) (C : Layered m)
    (hState : X.state (i+1) = runLayered C (X.state i))
    (hPrior : ∀ x, X.prior i x = X.counts i x)
    (hRead : ∀ x, X.state (i+1) x ≠ 0 → isKeep (X.attempt i x) = branch x) (b : Bool)
    (hComm : markedHistoryFiber (fun x => (X.counts i x,branch x)) (c,b) (runLayered C (X.state i)) =
      runLayered C (markedHistoryFiber (fun x => (X.counts i x,branch x)) (c,b) (X.state i))) :
    (if b then X.tagMass i c .keep + X.tagMass i c .keepFailure else X.tagMass i c .testLoss + X.tagMass i c .testWin) =
      ∑ x : Qubits m, if X.counts i x = c ∧ branch x = b then ‖X.state i x‖ ^ 2 else 0 := by
  rw [X.tagMass_branch i c branch hRead b,hState]
  simp only [hPrior]
  simpa only [Prod.mk.injEq] using historyMass_eq_of_commutes C (fun x => (X.counts i x,branch x)) (c,b)
    (X.state i) hComm

noncomputable def winRate {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (q : ℝ)
    (i : ℕ) (c : SourceCounters i K d) : ℝ := X.tagMass i c .testWin / (X.mass i c * (1-q))

noncomputable def failureRate {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (q : ℝ)
    (i : ℕ) (c : SourceCounters i K d) : ℝ := X.tagMass i c .keepFailure / (X.mass i c * q)

private theorem ratio_partition {quiet event total : ℝ}
    (hQuiet : 0 ≤ quiet) (hEvent : 0 ≤ event) (hTotal : quiet + event = total) :
    event / total ∈ Set.Icc 0 1 ∧ total * (1 - event / total) = quiet ∧ total * (event / total) = event := by
  by_cases hz : total = 0
  · have hq : quiet = 0 := by linarith only [hQuiet, hEvent, hTotal, hz]
    have he : event = 0 := by linarith only [hQuiet, hEvent, hTotal, hz]
    simp [hq, he, hz]
  · have hPos : 0 < total := lt_of_le_of_ne (by linarith only [hQuiet, hEvent, hTotal]) (Ne.symm hz)
    have hBound : event ≤ total := by linarith only [hQuiet, hEvent, hTotal]
    have hIdentity : total * (event / total) = event := mul_div_cancel₀ _ hz
    exact ⟨⟨div_nonneg hEvent hPos.le, (div_le_one hPos).mpr hBound⟩,
      by rw [mul_sub, mul_one, hIdentity]; linarith only [hTotal], hIdentity⟩

/-- The four transition identities follow from the two fresh-coin branch
marginals. The conditional rates are zero when their conditioning mass is zero. -/
theorem normalizedRates_of_branch_masses {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d)
    (q : ℝ) (i : ℕ) (c : SourceCounters i K d)
    (hKeep : X.tagMass i c .keep + X.tagMass i c .keepFailure = X.mass i c * q)
    (hTest : X.tagMass i c .testLoss + X.tagMass i c .testWin = X.mass i c * (1-q)) :
    X.winRate q i c ∈ Set.Icc 0 1 ∧ X.failureRate q i c ∈ Set.Icc 0 1 ∧
    (∀ a, X.tagMass i c a = X.mass i c * counterAttemptRate q (X.winRate q i c) (X.failureRate q i c) a) ∧
    (X.mass i c = 0 → X.winRate q i c = 0 ∧ X.failureRate q i c = 0) := by
  obtain ⟨hP, hKeep₀, hKeep₁⟩ := ratio_partition (X.tagMass_nonneg i c .keep) (X.tagMass_nonneg i c .keepFailure) hKeep
  obtain ⟨hW, hTest₀, hTest₁⟩ := ratio_partition (X.tagMass_nonneg i c .testLoss) (X.tagMass_nonneg i c .testWin) hTest
  refine ⟨hW, hP, fun a => ?_, fun h => by simp [winRate, failureRate, h]⟩
  cases a
  · exact hKeep₀.symm.trans (mul_assoc ..)
  · exact hKeep₁.symm.trans (mul_assoc ..)
  · exact hTest₀.symm.trans (mul_assoc ..)
  · exact hTest₁.symm.trans (mul_assoc ..)

end NativeMarkedCounterTrajectory

/-- On an independent array of original keep coins, the next branch has
its exact dyadic probability conditional on any previous counter event.
The prefix weight can include arbitrary quantum Born masses, provided it
is independent of the unused coin. -/
theorem markedFreshKeep_factor {N : ℕ} (C₀ K d bits : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K)
    (j : Fin N) (mass : (Fin N → Qubits bits) → ℝ)
    (hBlind : ∀ x y, (∀ i, i ≠ j → x i = y i) → mass x = mass y) :
    let μ : Qubits bits → ℝ := fun _ => ((2 : ℝ)^bits)⁻¹
    (∑ x : Fin N → Qubits bits, (∏ i, μ (x i)) * mass x * (if rspChoosePreparation C₀ K d (x j) then 1 else 0)) =
      (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits * ∑ x : Fin N → Qubits bits, (∏ i, μ (x i)) * mass x := by
  dsimp only
  let μ : Qubits bits → ℝ := fun _ => ((2 : ℝ)^bits)⁻¹
  have hCard : Fintype.card (Qubits bits) = 2 ^ bits := (Fintype.card_congr (bitsEquivFin bits)).trans (Fintype.card_fin _)
  have hNorm : ∑ a, μ a = 1 := by
    simp [μ, Finset.sum_const, hCard, nsmul_eq_mul]
  have hCoin : (∑ a : Qubits bits, μ a * (if rspChoosePreparation C₀ K d a then 1 else 0)) =
      (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits := by
    simp only [μ, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [rspChoosePreparation_count C₀ K d bits hC hd hdK, div_eq_mul_inv]
  rw [independentTapeCoordinate_factor j μ (fun a => if rspChoosePreparation C₀ K d a then 1 else 0) mass hNorm hBlind,
    hCoin]

open NativeLabel NativeMarkedKeepLayout in
/-- The attempt tag on a concrete marked run uses its original private keep
coin, independently of the G/B output stored by the stage. -/
theorem nativeMarkedRunAttempt_isKeep {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (i : ℕ) (x : Qubits (arenaWidth n N extra)) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
    NativeMarkedCounterTrajectory.isKeep (nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape i x) =
      rspIndexedChoice C₀ modes.length d coins i := by
  dsimp only [nativeMarkedRunAttempt, rspIndexedMarkedCounterReport]
  split
  · rename_i h
    rw [h]
    simp only [SourceMarkedReport.attempt]
    split <;> rfl
  · rename_i h
    rw [Bool.eq_false_iff.mpr h]
    simp only [SourceMarkedReport.attempt]
    split <;> rfl

/-- The next retained-position mark stays fresh for the dyadic physical
tape as well. Conditioning on that mark leaves its independently sampled
family law available for the G/B comparison. -/
theorem markedFreshRoundedFamily_factor {K families : ℕ} (coeff : Fin families → ℝ) (C r : ℝ) (bits : ℕ)
    (hC : 0 < C) (hCoeff : (∑ j, |coeff j|) ≤ C) (hr : r ∈ Set.Icc 0 1) (j : Fin K)
    (mass : (Fin K → Bool × Option (Fin families)) → ℝ)
    (hBlind : ∀ a b, (∀ i, i ≠ j → a i = b i) → mass a = mass b)
    (v : Option (Fin families) → ℝ) :
    let μ := sourceMarkRounded coeff C r bits
    let m := FiniteDyadicRounding.law (2 ^ bits) (sourceMarkCoin r) false
    let f := FiniteDyadicRounding.law (2 ^ bits) (sourceFamilyCoin coeff C) none
    (∑ z : Fin K → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z *
        (if (z j).1 then v (z j).2 else 0)) =
      (m true * ∑ a, f a * v a) * ∑ z : Fin K → Bool × Option (Fin families), (∏ i, μ (z i)) * mass z := by
  dsimp only
  let μ := sourceMarkRounded coeff C r bits
  let m := FiniteDyadicRounding.law (2 ^ bits) (sourceMarkCoin r) false
  let f := FiniteDyadicRounding.law (2 ^ bits) (sourceFamilyCoin coeff C) none
  have hNorm := sourceMarkRounded_sum coeff C r hC hCoeff hr.1 hr.2 bits
  have hMark : (∑ a : Bool × Option (Fin families), μ a * (if a.1 then v a.2 else 0)) = m true * ∑ a, f a * v a := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [μ, m, f, sourceMarkRounded, if_true, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero,
      add_zero, mul_assoc, Finset.mul_sum]
  rw [independentTapeCoordinate_factor j μ (fun a => if a.1 then v a.2 else 0) mass hNorm hBlind, hMark]

end QSampVerif.HNTest
