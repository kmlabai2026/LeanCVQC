import Theorems.Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm
import Theorems.Lem_QSampVerif_NativeSourcePristineMixedReferenceFold

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- The mixed rectangular-operator budget of one fixed original
setup and marked family, summed over every original raw source cell. -/
noncomputable def nativeSourceCanonicalPristineMixedReferenceMass {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (right : Bool) : ℝ :=
  withNativeSourceCanonicalPristineChart 0 P p N hK setupCoins cipher anchor T f
    (fun pick marks hFull kept request hRequest input hInput modes hMarked initial =>
      nativeSourcePristineMixedReferenceFold P S p.security p.depth pick reference marks hFull
        (sourceFirstDecoder p.evalCode) kept request hRequest input hInput p.calibration p.defect right modes hMarked initial)

/-- The actual original source-only score gives exactly the mixed
operator budget of the same original marked setup. -/
theorem nativeSourceCanonicalPristineMixedReferenceMass_eq {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (right : Bool) :
    nativeSourceCanonicalPristineMixedReferenceMass P p N hK setupCoins cipher reference anchor T f right =
      nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f right := by
  unfold nativeSourceCanonicalPristineMixedReferenceMass nativeSourceCanonicalPristineReferenceMass
  apply congrArg (withNativeSourceCanonicalPristineChart (0 : ℝ) P p N hK setupCoins cipher anchor T f)
  funext pick marks hFull kept request hRequest input hInput modes hMarked initial
  have hMixed := nativeSourcePristineLowFold_scoredMixedReference P S p.security p.depth pick reference marks hFull
    (sourceFirstDecoder p.evalCode) kept request hRequest input hInput p.calibration p.defect right modes hMarked initial
  let score (K : ℕ) := nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull
    (sourceFirstDecoder p.evalCode) kept request hRequest modes hMarked initial
    (fun path hKeep => path.scoredSourceReferenceMass hFull hKeep input hInput marks p.calibration p.defect K right)
  exact hMixed.symm.trans (congrArg score hK.symm)

end QSampVerif.HNTest.NativeMeasurement
