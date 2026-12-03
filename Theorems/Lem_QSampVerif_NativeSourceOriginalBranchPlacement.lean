import Theorems.Lem_QSampVerif_NativeSourceOriginalPlacement
import Theorems.Lem_QSampVerif_NativeSourcePathNormalization

set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 550000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript

private def omittedStep (n : ℕ) : RoundStep n := ⟨[],[],[]⟩

private def submittedOutcomeEquiv {n : ℕ} : (s : Option (RoundStep n)) →
    Outcome s ≃ Qubits (s.getD (omittedStep n)).outW.length
  | none => Equiv.ofUnique Unit (Fin 0 → Bool)
  | some t => Equiv.refl (Qubits t.outW.length)

/-- An omitted prover step has the unique empty output, while a submitted
step keeps its literal output type including repeated wire positions. -/
def originalStepOutcomeEquiv (P : Prover) (j : ℕ) :
    Outcome P.steps[j]? ≃ Qubits (markedOriginalStep P j).outW.length :=
  submittedOutcomeEquiv P.steps[j]?

private theorem submittedOutcomeEquiv_word {n : ℕ} (s : Option (RoundStep n)) (a : Outcome s) :
    List.ofFn (submittedOutcomeEquiv s a) = reply s a := by
  cases s with
  | none => exact List.ofFn_zero
  | some t => rfl

theorem originalStepOutcomeEquiv_word (P : Prover) (j : ℕ) (a : Outcome P.steps[j]?) :
    List.ofFn (originalStepOutcomeEquiv P j a) = reply P.steps[j]? a :=
  submittedOutcomeEquiv_word P.steps[j]? a

private theorem submittedOutcomeEquiv_response {n : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (a : Outcome s) (ψ : QState n) :
    response (some (s.getD (omittedStep n))) msg ψ
      (show Outcome (some (s.getD (omittedStep n))) from submittedOutcomeEquiv s a) =
    response s msg ψ a := by
  cases s with
  | none =>
    funext x
    simp [omittedStep, response, project, loadX, runLayered, xmask]
  | some t => rfl

theorem originalStepOutcomeEquiv_response (P : Prover) (j : ℕ) (msg : Str)
    (a : Outcome P.steps[j]?) (ψ : QState P.n) :
    response (some (markedOriginalStep P j)) msg ψ
      (show Outcome (some (markedOriginalStep P j)) from originalStepOutcomeEquiv P j a) =
    response P.steps[j]? msg ψ a :=
  submittedOutcomeEquiv_response P.steps[j]? msg a ψ

/-- Embedding an ordered response keeps its literal raw word. -/
theorem placedFirstReplyEquiv_word {n m : ℕ} (w : List (Fin n)) (e : Fin n ↪ Fin m)
    (a : Qubits w.length) : List.ofFn (placedFirstReplyEquiv w e a) = List.ofFn a := by
  let f := fun {k l : ℕ} (h : k = l) (z : Qubits l) => List.ofFn (z ∘ finCongr h)
  have hCast {k l : ℕ} (h : k = l) (z : Qubits l) : f h z = List.ofFn z := by
    subst l
    rfl
  exact hCast (List.length_map (as := w) e) a

/-- Both measured original responses commute with extending the live
state into the current retained coordinate frame. -/
theorem placedCompiledTwoReplyState_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (S : QFHEScheme) (κ L width : ℕ)
    (first next : RoundStep n) (question second : Str) (ψ : QState n)
    (r : CompiledCHSHRecord S κ L width first.outW.length) (a : Qubits next.outW.length) :
    response (some (placeSourceRound e next)) second
      (compiledCHSHFirstState S κ L width (placeSourceRound e first) question (Steane.onRegister e ψ)
        (placeFirstRecord e S κ L width first r))
      (show Outcome (some (placeSourceRound e next)) from placedFirstReplyEquiv next.outW e a) =
    Steane.onRegister e (response (some next) second (compiledCHSHFirstState S κ L width first question ψ r)
      (show Outcome (some next) from a)) := by
  rw [compiledCHSHFirstState_onRegister,placedSourceResponse_onRegister]

/-- After a real retained call the replay state is the original prover
response with the newly added extraction workspace still blank. -/
theorem realRetainedReply_on_liveCore (P : Prover) (k i : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (question : Str) (ψ : QState P.n)
    (r : CompiledCHSHRecord S κ L (Question.frameWidth 9) (markedOriginalStep P (2*i)).outW.length)
    (a : Outcome P.steps[2*i+1]?) :
    let e := nativeSourceLiveCore P.n k
    let first := markedOriginalStep P (2*i)
    let next := markedOriginalStep P (2*i+1)
    let placed := Steane.onRegister e ψ
    let post := response (some (placeSourceRound e next)) []
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first) question placed
        (placeFirstRecord e S κ L (Question.frameWidth 9) first r))
      (show Outcome (some (placeSourceRound e next)) from
        placedFirstReplyEquiv next.outW e (originalStepOutcomeEquiv P (2*i+1) a))
    Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n k)) post =
      Steane.onRegister (nativeSourceLiveCore P.n (k+1))
        (response P.steps[2*i+1]? [] (compiledCHSHFirstState S κ L (Question.frameWidth 9) first question ψ r) a) := by
  intro e first next placed post
  have h := placedCompiledTwoReplyState_onRegister e S κ L (Question.frameWidth 9) first next question [] ψ r
    (originalStepOutcomeEquiv P (2*i+1) a)
  dsimp only [post,placed]
  rw [h,Steane.onRegister_comp,originalStepOutcomeEquiv_response]
  rfl

/-- The physical first branch is exactly the submitted prover's first
reply multiplied by the original fair key/encryption seed amplitude. -/
theorem compiledOriginalSourceFirstReply {S : QFHEScheme} {κ L bits : ℕ} (P : Prover) (i : ℕ)
    (A : RSPAttemptRequest) (seed : RSPAttemptCoins S κ L bits)
    (a : Outcome P.steps[2*i]?) (ψ : QState P.n) :
    let first := markedOriginalStep P (2*i)
    compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) ψ
      (seed.keygen,seed.encrypt,originalStepOutcomeEquiv P (2*i) a) =
    sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) ψ a := by
  intro first
  unfold sourceCipherAmplitude
  rw [if_pos (show 2*i % 2 = 0 by omega)]
  let c : ℝ := Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ *
    ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
  change (c : ℂ) • response (some first) (rspAttemptFirstPacket A seed) ψ
      (show Outcome (some first) from originalStepOutcomeEquiv P (2*i) a) =
    (c : ℂ) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) ψ a
  exact congrArg (fun u => (c : ℂ) • u)
    (originalStepOutcomeEquiv_response P (2*i) (rspAttemptFirstPacket A seed) a ψ)

/-- For a real retained preparation, both original submitted rounds are
replayed at their own indices. Omitted responses remain the identity. -/
theorem realRetainedAttempt_on_liveCore {S : QFHEScheme} {κ L bits : ℕ} (P : Prover) (k i : ℕ)
    (axes : SourceAxisRequest) (seed : RSPAttemptCoins S κ L bits) (ψ : QState P.n)
    (a : Outcome P.steps[2*i]?) (b : Outcome P.steps[2*i+1]?) :
    let A := RSPAttemptRequest.prepare axes
    let first := markedOriginalStep P (2*i)
    let next := markedOriginalStep P (2*i+1)
    let e := nativeSourceLiveCore P.n k
    let record := placeFirstRecord e S κ L (Question.frameWidth 9) first
      (seed.keygen,seed.encrypt,originalStepOutcomeEquiv P (2*i) a)
    let raw := placedFirstReplyEquiv next.outW e (originalStepOutcomeEquiv P (2*i+1) b)
    let ψ' := compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first)
      (A.first.fixedCode (Question.frameWidth 9)) (Steane.onRegister e ψ) record
    Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n k))
        (response (some (placeSourceRound e next)) A.secondMessage ψ'
          (show Outcome (some (placeSourceRound e next)) from raw)) =
      Steane.onRegister (nativeSourceLiveCore P.n (k+1))
        (response P.steps[2*i+1]? A.secondMessage
          (sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) ψ a) b) := by
  intro A first next e record raw ψ'
  change Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n k))
    (response (some (placeSourceRound e next)) [] ψ' (show Outcome (some (placeSourceRound e next)) from raw)) =
    Steane.onRegister (nativeSourceLiveCore P.n (k+1))
      (response P.steps[2*i+1]? []
        (sourceCipherAmplitude S κ L (2*i) • response P.steps[2*i]? (rspAttemptFirstPacket A seed) ψ a) b)
  have hLocal := realRetainedReply_on_liveCore P k i S κ L (A.first.fixedCode (Question.frameWidth 9)) ψ
    (seed.keygen,seed.encrypt,originalStepOutcomeEquiv P (2*i) a) b
  exact hLocal.trans (congrArg (fun u => Steane.onRegister (nativeSourceLiveCore P.n (k+1))
      (response P.steps[2*i+1]? [] u b)) (compiledOriginalSourceFirstReply P i A seed a ψ))

end QSampVerif.HNTest.NativeLabel
