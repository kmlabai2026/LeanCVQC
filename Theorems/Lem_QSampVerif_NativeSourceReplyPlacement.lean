import Theorems.Lem_QSampVerif_NativeSourceMarkedBranchPlacement
import Theorems.Lem_QSampVerif_NativeMarkedRealBranch
import Theorems.Lem_QSampVerif_NativeSpectatorAmplitude

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1450000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket

theorem nativeChartResponse_refl {n : ℕ} (B : RoundStep n) (message : Str) (φ : QState n)
    (raw : Qubits B.outW.length) : nativeChartResponse (Function.Embedding.refl (Fin n)) B message φ raw =
      response (some B) message φ (show Outcome (some B) from raw) := by
  let e := Function.Embedding.refl (Fin n)
  have h (x y : Qubits n) : Steane.replaceBits e x y = y := funext (Steane.replaceBits_inside e x y)
  funext x
  exact congrArg (fun ψ : QState n => response (some B) message ψ (show Outcome (some B) from raw) x)
    (funext fun y => congrArg φ (h x y))

/-- Both original projected replies retain their wire order through
the placement of the original core in a larger live chart. -/
theorem nativeChartResponse_place {n k m : ℕ} (core : Fin n ↪ Fin k) (hCore : StrictMono core)
    (chart : Fin k ↪ Fin m) (B : RoundStep n) (message : Str) (φ : QState m) (raw : Qubits B.outW.length) :
    nativeChartResponse chart (placeSourceRound core B) message φ (raw ∘ Fin.cast (placeSourceRound_report_length core B)) =
      nativeChartResponse (core.trans chart) B message φ raw := by
  let R := placeSourceRound core B
  let cast := Fin.cast (placeSourceRound_report_length core B)
  let A := nativeChartResponse chart R message φ (raw ∘ cast)
  let D := nativeChartResponse (core.trans chart) B message φ raw
  funext x
  have hWire (i : Fin R.outW.length) : chart (R.outW.get i) = chart (core (B.outW.get (cast i))) := by
    apply congrArg chart
    change (B.outW.map core)[i.val]'i.isLt = core (B.outW[i.val]'(cast i).isLt)
    exact List.getElem_map (f := core)
  have hRead : (∀ i : Fin R.outW.length, x (chart (R.outW.get i)) = raw (cast i)) ↔
      ∀ j : Fin B.outW.length, x (chart (core (B.outW.get j))) = raw j := by
    simp only [hWire]
    constructor
    · intro h j
      let i := Fin.cast (placeSourceRound_report_length core B).symm j
      exact (show cast i = j from Fin.ext rfl) ▸ h i
    · intro h i
      exact h (cast i)
  have hWord : Steane.embedCircuit chart (R.nativeResponse message) =
      Steane.embedCircuit (core.trans chart) (B.nativeResponse message) := by
    rw [show R.nativeResponse message = _ from placeSourceRound_nativeResponse core hCore B message, native_embedCircuit_trans]
  have hA := nativeChartResponse_apply chart R message φ (raw ∘ cast) x
  have hD := nativeChartResponse_apply (core.trans chart) B message φ raw x
  change A x = D x
  exact hA.trans ((if_congr hRead (congrArg (fun c => runLayered c φ x) hWord) rfl).trans hD.symm)

/-- The actual first-reply branch is the projected response of the
original round placed on the same live core. -/
theorem nativeChartResponse_eq_placedResponse {n k : ℕ} (core : Fin n ↪ Fin k) (hCore : StrictMono core)
    (B : RoundStep n) (message : Str) (φ : QState k) (raw : Qubits B.outW.length) :
    let R := placeSourceRound core B
    nativeChartResponse core B message φ raw =
      response (some R) message φ (show Outcome (some R) from raw ∘ Fin.cast (placeSourceRound_report_length core B)) := by
  intro R
  let e := Function.Embedding.refl (Fin k)
  have h := nativeChartResponse_place core hCore e B message φ raw
  exact h.symm.trans (nativeChartResponse_refl R message φ _)

/-- The actual reserved second reply completes the original signed
branch on the enlarged chart. -/
theorem nativeChartResponse_reentry_eq_branch {n k : ℕ} (core : Fin n ↪ Fin k) (hCore : StrictMono core)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (t : MarkedContinuationSetting) (message : Str) (label : Qubits 9) (raw : Qubits B.outW.length) (φ : QState k) :
    let R := placeSourceRound core B
    nativeChartResponse (core.trans (regularTagInputWire k)) B message
        (nativeMarkedReentryBranch R anchor decoded active good t label φ) raw =
      nativeMarkedRoundBranch R anchor decoded active good t message label (raw ∘ Fin.cast (placeSourceRound_report_length core B)) φ := by
  intro R
  exact (nativeChartResponse_place core hCore (regularTagInputWire k) B message _ raw).symm.trans
    (nativeMarkedRoundBranch_eq_reply R anchor decoded active good t message label _ φ).symm

end QSampVerif.HNTest.NativeLabel
