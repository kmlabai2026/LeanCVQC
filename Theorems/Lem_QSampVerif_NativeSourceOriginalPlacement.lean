import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows
import Theorems.Lem_QSampVerif_HNNativeWinPlacement
import Theorems.Lem_QSampVerif_NativePublicRetainedResponse

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- An original response embedded with clean spectator wires has the
same state and raw report as the unembedded native response. -/
theorem placedSourceResponse_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n) (msg : Str)
    (raw : Qubits step.outW.length) (ψ : QState n) :
    response (some (placeSourceRound e step)) msg (Steane.onRegister e ψ)
      (show Outcome (some (placeSourceRound e step)) from placedFirstReplyEquiv step.outW e raw) =
    Steane.onRegister e (response (some step) msg ψ (show Outcome (some step) from raw)) := by
  change project (step.outW.map e) (placedFirstReplyEquiv step.outW e raw)
      (runLayered (Steane.embedCircuit e step.circ) (loadX (step.inW.map e) (padEnc msg) (Steane.onRegister e ψ))) =
    Steane.onRegister e (project step.outW raw (runLayered step.circ (loadX step.inW (padEnc msg) ψ)))
  rw [Steane.onRegister_loadX,Steane.run_onRegister]
  exact project_placedFirstReply step.outW e raw _

private theorem onRegister_scale {n m : ℕ} (e : Fin n ↪ Fin m) (z : ℂ) (ψ : QState n) :
    Steane.onRegister e (z • ψ) = z • Steane.onRegister e ψ := by
  funext x
  by_cases h : Steane.outsideZero e x <;> simp only [Steane.onRegister,h,if_true,if_false,Pi.smul_apply,smul_zero]

/-- The real encrypted first response on an initialized native chart
retains precisely the original measured state after averaging the fresh
key and encryption seeds, branch by branch. -/
theorem compiledCHSHFirstState_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (question : Str) (ψ : QState n) (r : CompiledCHSHRecord S κ L width first.outW.length) :
    compiledCHSHFirstState S κ L width (placeSourceRound e first) question (Steane.onRegister e ψ)
        (placeFirstRecord e S κ L width first r) =
      Steane.onRegister e (compiledCHSHFirstState S κ L width first question ψ r) := by
  rcases r with ⟨g,u,a⟩
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 question (List.ofFn u)
  let msg := tup [keys.2,ct]
  let c := Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ width)⁻¹)
  change (c : ℂ) • response (some (placeSourceRound e first)) msg (Steane.onRegister e ψ)
      (show Outcome (some (placeSourceRound e first)) from placedFirstReplyEquiv first.outW e a) =
    Steane.onRegister e ((c : ℂ) • response (some first) msg ψ (show Outcome (some first) from a))
  rw [placedSourceResponse_onRegister,onRegister_scale]

/-- Missing submitted prover steps have the same unique blank reply
and identity action as in the original adaptive interaction. -/
theorem nativeOriginalSourceStep_missing (P : Prover) (k i : ℕ) (second : Bool)
    (h : P.steps[2*i+second.toNat]? = none) :
    nativeOriginalSourceStep P k i second = ⟨[], [], []⟩ := by
  simp only [nativeOriginalSourceStep,markedOriginalStep,h,Option.getD_none,placeSourceRound,List.map_nil]
  rfl

end QSampVerif.HNTest.NativeLabel
