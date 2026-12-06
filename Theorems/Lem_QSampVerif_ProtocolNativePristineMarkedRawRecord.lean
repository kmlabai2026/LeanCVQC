import Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedSectors
import Theorems.Lem_QSampVerif_NativeSourceLowPathResampling

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- Refilling the canonical first axes and unmarked first replies
keeps the entire nine-bit answer word of the marked raw replies. -/
theorem nativeSourceCanonicalMarkedAnswers_refill {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (T : Finset (Fin p.modes.length)) (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (hRawMarked : ∀ i : ↥T, (modes (Fin.cast (hK.trans hFull.symm) i.val)).isSome = true)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (modes i))
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length)
    (hRefill : p.side*p.side ≤ ((path.withFreshLabels request fresh).log (p.side*p.side)).retained.length)
    (copied : Fin (p.side*p.side) → Bool) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (log refilledLog : RSPAttemptLog) (density refilledDensity : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeSourceCanonicalMarkedAnswers P p N hK T pick marks hFull modes hMarked
      (path.withFreshLabels request fresh) hRefill copied tags refilledLog refilledDensity =
    nativeSourceCanonicalMarkedAnswers P p N hK T pick marks hFull modes hMarked path hKeep copied tags log density := by
  funext i
  exact congrArg (fun raw => nativeSourceLowActiveKeptLabel (modes _) raw.2)
    (path.withFreshLabels_raw_marked request fresh _ (hRawMarked i))

end QSampVerif.HNTest.NativeMeasurement
