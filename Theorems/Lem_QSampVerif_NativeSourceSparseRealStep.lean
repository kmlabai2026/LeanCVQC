import Theorems.Lem_QSampVerif_NativeSourceHistoryInputs
import Theorems.Lem_QSampVerif_NativeSourceSparseChartBranch

set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 3700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- A real or test step in the original logical schedule leaves a blank
extraction chart and records only the two original raw replies. -/
theorem NativeSourceHistoryInputs.step_of_real {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds)
    (p : ScheduledHistoryReport P i.val) (ψ : QState (nativeSourceWidth P.n i.val))
    (hReal : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i.val = .real) :
    let core := nativeSourceLiveCore P.n i.val
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    x.step S reference right P C₀ d κ L modes code clip anchor i.val p ψ =
      if p.2.1.1 = false ∧ p.2.1.2 = (fun _ => false) then
        Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n i.val))
          (nativeChartResponse core second (x.message S reference C₀ d κ L modes i true)
            (nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ p.1) p.2.2)
      else 0 := by
  intro core first second
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  let selected := independentMarkedStaticContinuationSetting C₀ d i.val modes coins x.tape (x.twirl i) (x.phase i)
  have hSelected : selected.policy = .real := hReal
  have hActive : markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0 = false := by
    rw [hReal]
    rfl
  simp only [NativeSourceHistoryInputs.step,dif_pos i.isLt]
  change nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) _
    (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0)
    p.2.1.1 selected (x.message S reference C₀ d κ L modes i true) p.2.1.2
    (p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second)) _ = _
  rw [hActive,nativeMarkedRoundBranch_of_real _ _ _ _ hSelected]
  exact if_congr Iff.rfl (congrArg (Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n i.val)))
    (nativeChartResponse_eq_placedResponse core (nativeSourceLiveCore_strictMono P.n i.val) second
      (x.message S reference C₀ d κ L modes i true)
      (nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ p.1) p.2.2).symm) rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
