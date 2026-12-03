import Theorems.Lem_QSampVerif_RSPHonestCounterLaw
import Theorems.Lem_QSampVerif_HNCliffordCHSH

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

variable {r : ℕ} (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

private def localWeight (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits) (a : d.AttemptOutcome) : ℝ :=
  bornWeight (response (some (d.localStep 1)) request.secondMessage
    (response (some (d.localStep 0)) (rspAttemptFirstPacket request coins)
      (zeroState d.attempt.n) a.1) a.2)

private theorem localWeight_normalized (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits) :
    (∑ a : d.AttemptOutcome, localWeight d request coins a) = 1 := by
  have hRun (c : Layered d.attempt.n) (ψ : QState d.attempt.n) :
      bornWeight (runLayered c ψ) = bornWeight ψ := runLayered_preserves_born_weight c ψ
  simp only [localWeight, Fintype.sum_prod_type, response, bornWeight_sum_project,
    hRun, bornWeight_loadX, bornWeight_zeroState]

private def testRequest (test : Qubits (bits + 120)) : RSPAttemptRequest :=
  .test (sourceTrial (sampleSourceCoins (bits + 120) test))

private def testWin (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits) (a : d.AttemptOutcome) : Bool :=
  let trial := sourceTrial (sampleSourceCoins (bits + 120) coins.test)
  trial.acceptsReport (rspAttemptDecode decode (.test trial) coins (List.ofFn a.1)) (List.ofFn a.2)

/-- Win probability of one honest source test conditioned on the selected
test seed and the exact key generation and encryption coins. -/
def rspLocalTestScore (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits) : ℝ :=
  ∑ a : d.AttemptOutcome, if testWin d decode coins a then localWeight d (testRequest coins.test) coins a else 0

theorem rspLocalTestScore_bounds (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits) :
    rspLocalTestScore d decode coins ∈ Set.Icc 0 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro a _
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rfl
  · rw [← localWeight_normalized d (testRequest coins.test) coins]
    apply Finset.sum_le_sum
    intro a _
    split
    · rfl
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rspLocalTestScore_depends (decode : RSPFirstDecoder) (coins other : RSPAttemptCoins S κ L bits)
    (hTest : coins.test = other.test) (hKey : coins.keygen = other.keygen) (hEnc : coins.encrypt = other.encrypt) :
    rspLocalTestScore d decode coins = rspLocalTestScore d decode other := by
  simp only [rspLocalTestScore, testWin, localWeight, testRequest, rspAttemptDecode, rspAttemptFirstPacket, hTest, hKey, hEnc]
  rfl

/-- The physical counter law conditioned on the exact coins of this attempt. -/
def localCounterMass (C₀ K depth : ℕ) (decode : RSPFirstDecoder)
    (coins : RSPAttemptCoins S κ L bits) (b : Fin 3) : ℝ :=
  rspIdealTrialMass (if rspChoosePreparation C₀ K depth coins.keep then 1 else 0) (rspLocalTestScore d decode coins) b

theorem observedLocalMass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (tape : Str) (i : Fin d.attempts) (b : Fin 3) :
    let messages := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    (∑ a : d.AttemptOutcome, if observedClass d C₀ depth modes decode coins i a = b then
        bornWeight (d.attemptState messages (fun _ => a) i (zeroState d.attempt.n)) else 0) =
      localCounterMass d C₀ modes.length depth decode (coins i.val) b := by
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let request := rspIndexedRequest C₀ depth modes coins i.val
  let keep := rspChoosePreparation C₀ modes.length depth (coins i.val).keep
  have hEven : rspIndexedMessage S κ L bits C₀ depth modes tape (2 * i.val) =
      rspAttemptFirstPacket request (coins i.val) := by
    have hMod : (2 * i.val) % 2 = 0 := by omega
    have hDiv : (2 * i.val) / 2 = i.val := by omega
    simp only [rspIndexedMessage, hMod, hDiv, if_true, coins, request]
  have hOdd : rspIndexedMessage S κ L bits C₀ depth modes tape (2 * i.val + 1) = request.secondMessage := by
    have hMod : (2 * i.val + 1) % 2 = 1 := by omega
    have hDiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [rspIndexedMessage, hMod, hDiv, one_ne_zero, if_false, coins, request]
  change (∑ a : d.AttemptOutcome, if observedClass d C₀ depth modes decode coins i a = b then
    bornWeight (d.attemptState _ (fun _ => a) i (zeroState d.attempt.n)) else 0) =
      localCounterMass d C₀ modes.length depth decode (coins i.val) b
  have hWeight (a : d.AttemptOutcome) :
      bornWeight (d.attemptState (rspIndexedMessage S κ L bits C₀ depth modes tape)
        (fun _ => a) i (zeroState d.attempt.n)) = localWeight d request (coins i.val) a := by
    unfold HonestRSPSchedule.attemptState localWeight
    rw [hEven, hOdd]
  simp only [hWeight]
  cases h : keep
  · have hChoice : rspIndexedChoice C₀ modes.length depth coins i.val = false := h
    have hTest : request = testRequest (coins i.val).test := by
      simp only [request, rspIndexedRequest, rspAttemptRequestAtCount, show
        rspChoosePreparation C₀ modes.length depth (coins i.val).keep = false from h, Bool.false_eq_true, if_false, testRequest]
    have hClass (a : d.AttemptOutcome) : observedClass d C₀ depth modes decode coins i a =
        if testWin d decode (coins i.val) a then 2 else 1 := by
      unfold observedClass rspOutcomeClass rspIndexedWin
      rw [hChoice, show rspIndexedRequest C₀ depth modes coins i.val = testRequest (coins i.val).test from hTest]
      rfl
    simp only [hClass, hTest, localCounterMass, show
      rspChoosePreparation C₀ modes.length depth (coins i.val).keep = false from h, Bool.false_eq_true, if_false]
    fin_cases b
    · have h0 (a : d.AttemptOutcome) : (if testWin d decode (coins i.val) a then (2 : Fin 3) else 1) ≠ 0 := by
        split <;> decide
      simp [h0, rspIdealTrialMass]
    · have h1 (a : d.AttemptOutcome) :
          (if (if testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 1
            then localWeight d (testRequest (coins i.val).test) (coins i.val) a else 0) =
          localWeight d (testRequest (coins i.val).test) (coins i.val) a -
            (if testWin d decode (coins i.val) a then localWeight d (testRequest (coins i.val).test) (coins i.val) a else 0) := by
        cases testWin d decode (coins i.val) a <;> simp
      change (∑ a, if (if testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 1
        then localWeight d (testRequest (coins i.val).test) (coins i.val) a else 0) =
          (1 - 0) * (1 - rspLocalTestScore d decode (coins i.val))
      simp only [h1, Finset.sum_sub_distrib, localWeight_normalized, sub_zero, one_mul]
      rfl
    · have h2 (a : d.AttemptOutcome) :
          ((if testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 2) ↔
            testWin d decode (coins i.val) a = true := by
        cases testWin d decode (coins i.val) a <;> simp
      change (∑ a, if (if testWin d decode (coins i.val) a then (2 : Fin 3) else 1) = 2
        then localWeight d (testRequest (coins i.val).test) (coins i.val) a else 0) =
          (1 - 0) * rspLocalTestScore d decode (coins i.val)
      simp only [h2, sub_zero, one_mul]
      rfl
  · have hChoice : rspIndexedChoice C₀ modes.length depth coins i.val = true := h
    simp only [observedClass, rspOutcomeClass, hChoice, if_true, localCounterMass,
      show rspChoosePreparation C₀ modes.length depth (coins i.val).keep = true from h]
    fin_cases b <;> simp [rspIdealTrialMass, localWeight_normalized]

end

end QSampVerif.HNTest.NativeMeasurement
