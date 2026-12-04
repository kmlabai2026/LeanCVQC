import Theorems.Lem_QSampVerif_ProtocolNativeSourceChallengeTerminal
import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceSchedule

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Classical

/-- A challenge in an original preparation leaves all original test
votes available at the same protected terminal ports. -/
theorem nativeSourceChallengeProtectedTests {S : QFHEScheme} {κ L bits N : ℕ}
    (live : ℕ → ℕ) (size : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
    (coins : ℕ → RSPAttemptCoins S κ L bits) (request : ℕ → RSPAttemptRequest)
    (cut : Fin N) (U : NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (size cut))
    (hCut : ∃ axes, request cut.val = .prepare axes)
    (hTests : ∀ (i : Fin N) (trial : Trial 9), i ≠ cut → request i.val = .test trial →
      ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
        ∀ a b, (T i).label ((T i).call.record (e (a,b))) 0 =
          trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
            (coins i.val) (List.ofFn a)) (List.ofFn b)) :
    let R := Function.update T cut U
    ∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
      ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (R i).call.Report,
        ∀ a b, (R i).label ((R i).call.record (e (a,b))) 0 =
          trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
            (coins i.val) (List.ofFn a)) (List.ofFn b) := by
  intro R i trial hRequest
  have hi : i ≠ cut := by
    intro he
    subst i
    obtain ⟨axes,hAxes⟩ := hCut
    exact RSPAttemptRequest.noConfusion (hAxes.symm.trans hRequest)
  rw [show R i = T i from Function.update_of_ne hi _ _]
  exact hTests i trial hi hRequest

end QSampVerif.HNTest.NativeLabel
