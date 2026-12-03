import Theorems.Lem_QSampVerif_HNTestCoins
import Theorems.Lem_QSampVerif_CompiledCHSHKeyExperiment
import Theorems.Lem_QSampVerif_RSPScoreDecision
import Theorems.Lem_QSampVerif_HNIdealSourceTest
import Theorems.Lem_QSampVerif_VerifierFirstReport

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- The computation qubit is either a dummy Z preparation or an equatorial
preparation. Tag bases are drawn independently of the computation mode. -/
inductive RSPComputationMode
  | computational
  | equatorial
  deriving DecidableEq

def RSPComputationMode.axis (mode : RSPComputationMode) (choice : Fin 4) : Axis :=
  match mode with
  | .computational => Z
  | .equatorial => ![X, Y, F, G] choice

/-- Extra fair bits for eight independent choices from five tag bases. -/
abbrev tagSampleBits (bits : ℕ) : ℕ := bits + 19

def sampleRSPTagAxes (bits : ℕ) (seed : Qubits (tagSampleBits bits)) : Fin 8 → Axis :=
  letI : NeZero (5 ^ 8 : ℕ) := ⟨by decide⟩
  finFunctionFinEquiv.symm (residueTicket (bitsEquivFin (tagSampleBits bits) seed))

def rspPreparationAxes (mode : RSPComputationMode) (choice : Fin 4) (tags : Fin 8 → Axis) : Fin 9 → Axis :=
  Fin.cons (mode.axis choice) tags

@[simp] theorem rspPreparationAxes_computation (mode : RSPComputationMode) (choice : Fin 4) (tags : Fin 8 → Axis) :
    rspPreparationAxes mode choice tags 0 = mode.axis choice := rfl

@[simp] theorem rspPreparationAxes_tag (mode : RSPComputationMode) (choice : Fin 4) (tags : Fin 8 → Axis) (i : Fin 8) :
    rspPreparationAxes mode choice tags i.succ = tags i := rfl

inductive RSPAttemptRequest
  | test (trial : Trial 9)
  | prepare (axes : Fin 9 → Axis)

def RSPAttemptRequest.first : RSPAttemptRequest → Question 9
  | .test trial => trial.first
  | .prepare axes => preparationQuestion 9 axes

/-- Reserve a second reply slot in the fixed-round verifier. A preparation
uses an empty verifier message and its second reply is ignored. -/
def RSPAttemptRequest.secondMessage : RSPAttemptRequest → Str
  | .test trial => trial.second.code
  | .prepare _ => []

@[ext] structure RSPAttemptCoins (S : QFHEScheme) (κ L bits : ℕ) where
  keep : Qubits bits
  test : Qubits (bits + 120)
  tags : Qubits (tagSampleBits bits)
  equatorial : Qubits 2
  keygen : Qubits (S.genCoins κ L)
  encrypt : Qubits (S.encCoins κ (Question.frameWidth 9))

structure RSPRetainedPreparation where
  attempt : ℕ
  axes : Fin 9 → Axis
  label : Qubits 9

/-- Store retained preparations in reverse order for constant-time update.
The attempt indices locate their still-live prover data for the tag stage. -/
structure RSPAttemptLog where
  attempts : ℕ
  tests : ℕ
  wins : ℕ
  retained : List RSPRetainedPreparation

def RSPAttemptLog.empty : RSPAttemptLog := ⟨0, 0, 0, []⟩

def rspAttemptRequestAtCount {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (retained : ℕ) (r : RSPAttemptCoins S κ L bits) : RSPAttemptRequest :=
  if rspChoosePreparation C₀ modes.length d r.keep then
    let mode := modes.getD retained .computational
    .prepare (rspPreparationAxes mode (bitsEquivFin 2 r.equatorial) (sampleRSPTagAxes bits r.tags))
  else
    .test (sourceTrial (sampleSourceCoins (bits + 120) r.test))

def rspAttemptRequest {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (r : RSPAttemptCoins S κ L bits) : RSPAttemptRequest :=
  rspAttemptRequestAtCount C₀ d modes log.retained.length r

/-- The original two-field (evaluation key, ciphertext question) packet. -/
def rspAttemptFirstPacket {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (r : RSPAttemptCoins S κ L bits) : Str :=
  let (sk, ek) := S.gen κ L (List.ofFn r.keygen)
  let msg := A.first.fixedCode (Question.frameWidth 9)
  tup [ek, S.enc κ sk msg (List.ofFn r.encrypt)]

def rspAttemptDecode {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (r : RSPAttemptCoins S κ L bits) (raw : Str) : Str :=
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  decode S sk (A.first.fixedCode (Question.frameWidth 9)) (rspAttemptFirstPacket A r) raw

theorem rspAttemptDecode_eq_original {S : QFHEScheme} {κ L bits answers : ℕ} (decode : RSPFirstDecoder)
    (A : RSPAttemptRequest) (r : RSPAttemptCoins S κ L bits) (a : Qubits answers) :
    rspAttemptDecode decode A r (List.ofFn a) =
      compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (r.keygen, r.encrypt, a)
        (A.first.fixedCode (Question.frameWidth 9)) decode := rfl

def rspRecordAttempt (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str) : RSPAttemptLog :=
  match A with
  | .test trial =>
    { log with
      attempts := log.attempts + 1, tests := log.tests + 1,
      wins := log.wins + (trial.acceptsReport decoded second).toNat }
  | .prepare axes =>
    { log with
      attempts := log.attempts + 1,
      retained := if log.retained.length < K then
        ⟨log.attempts, axes, fun i => decoded.getD i.val false⟩ :: log.retained
      else log.retained }

def rspReplayAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (r : RSPAttemptCoins S κ L bits) (reply : Str × Str) : RSPAttemptLog :=
  let A := rspAttemptRequest C₀ d modes log r
  rspRecordAttempt modes.length log A (rspAttemptDecode decode A r reply.1) reply.2

def rspReplayAttempts {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (transcript : List (RSPAttemptCoins S κ L bits × (Str × Str))) : RSPAttemptLog :=
  transcript.foldl (fun state record => rspReplayAttempt decode C₀ d modes state record.1 record.2) log

theorem rspRecordAttempt_count (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str) :
    (rspRecordAttempt K log A decoded second).attempts = log.attempts + 1 := by cases A <;> rfl

theorem rspRecordAttempt_invariants (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str)
    (hKeep : log.retained.length ≤ K) (hWins : log.wins ≤ log.tests) (hTests : log.tests ≤ log.attempts) :
    let next := rspRecordAttempt K log A decoded second
    next.retained.length ≤ K ∧ next.wins ≤ next.tests ∧ next.tests ≤ next.attempts := by
  cases A with
  | test trial =>
    have hBit : (trial.acceptsReport decoded second).toNat ≤ 1 := by cases trial.acceptsReport decoded second <;> decide
    simp only [rspRecordAttempt]
    omega
  | prepare axes =>
    simp only [rspRecordAttempt]
    split <;> simp_all <;> omega

theorem rspReplayAttempts_count {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (tr : List (RSPAttemptCoins S κ L bits × (Str × Str))) :
    (rspReplayAttempts decode C₀ d modes log tr).attempts = log.attempts + tr.length := by
  induction tr generalizing log with
  | nil => simp [rspReplayAttempts]
  | cons row tr ih =>
    change (rspReplayAttempts decode C₀ d modes (rspReplayAttempt decode C₀ d modes log row.1 row.2) tr).attempts = _
    rw [ih]
    simp only [rspReplayAttempt, rspRecordAttempt_count, List.length_cons]
    omega

theorem rspReplayAttempts_invariants {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (tr : List (RSPAttemptCoins S κ L bits × (Str × Str)))
    (hKeep : log.retained.length ≤ modes.length) (hWins : log.wins ≤ log.tests) (hTests : log.tests ≤ log.attempts) :
    let out := rspReplayAttempts decode C₀ d modes log tr
    out.retained.length ≤ modes.length ∧ out.wins ≤ out.tests ∧ out.tests ≤ out.attempts := by
  induction tr generalizing log with
  | nil => exact ⟨hKeep, hWins, hTests⟩
  | cons row tr ih =>
    let new := rspReplayAttempt decode C₀ d modes log row.1 row.2
    have hNew : new.retained.length ≤ modes.length ∧ new.wins ≤ new.tests ∧ new.tests ≤ new.attempts :=
      rspRecordAttempt_invariants modes.length log _ _ _ hKeep hWins hTests
    exact ih new hNew.1 hNew.2.1 hNew.2.2

def rspAttemptChecks (C₀ d K : ℕ) (log : RSPAttemptLog) : Bool :=
  decide (K ≤ log.retained.length) && rspScoreAccepted C₀ K d log.tests log.wins

theorem rspAttemptChecks_iff (C₀ d K : ℕ) (log : RSPAttemptLog) (hCal : 0 < rspCalibrationNumerator C₀ K d) :
    rspAttemptChecks C₀ d K log = true ↔
      K ≤ log.retained.length ∧
      ((22 + Real.sqrt 2) / 24) * (log.tests : ℝ) - log.wins ≤
        rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d := by
  simp only [rspAttemptChecks, Bool.and_eq_true, decide_eq_true_eq, rspScoreAccepted_iff C₀ K d _ _ hCal]

end QSampVerif.HNTest
