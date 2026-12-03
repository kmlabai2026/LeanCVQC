import Theorems.Lem_QSampVerif_NativeSourceIndexedAttemptPath
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- The observable used for the stopped expansion on the all-real
argument is exactly the original adaptive observable on the literal
raw paths and cryptographic seed reindex. The extra chart is traced out
on the all-real paths. -/
theorem nativeSourceOriginalWindows_attemptPath_observable {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (base : Fin N → RSPAttemptCipherCoins S κ L)
    (anchor : ℕ → Fin 9) (reference : Question 9) (ψ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let coins := rspSourceSectionCoins setup base
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length N
    let req := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
    let axes := fun k h => sourceRequestAxes (req (windows.before[k]?.getD ([],0)).2 h)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choice := nativeWindowChoice reference decode anchor axes
    let finish := nativeSourceHistoryObservable P.n windows.before.length effect
    finish (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode req
      (fun i => nativeSourcePublicTransform S κ L first next choice i.val)) =
      ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L, ∑ path : AttemptPath P 0 N,
        let out := (sourceInitialAttemptArrayEquiv P N).symm path
        let record (i : Fin N) := nativeSourceIndexedRecord decode C₀ d modes (rspSourceSectionCoins setup cipher)
          (nativeSourceRawArray P out) i.val
        let φ := weightedAttemptPathState P (rspSourceSectionMessages C₀ d modes setup cipher)
          (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N path ψ
        (effect ((List.finRange N).map record) * Matrix.vecMulVec φ (star φ)).trace.re := by
  intro coins choose windows req axes first next choice finish
  have hDen := nativeSourceRealWindowPaths_density P S κ L windows anchor decode req reference axes ψ
  change nativeSourceKetDensity P.n windows.before.length (nativeSourceRealWindowPaths P S κ L windows decode req axes ψ) =
    nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode req
      (fun i => nativeSourcePublicTransform S κ L first next choice i.val) at hDen
  rw [← hDen,nativeSourceRealWindowPaths_eq_core P S κ L windows decode req axes ψ]
  have hPath := nativeSourceCoreWindowPaths_attemptPath P decode C₀ d N modes setup base ψ
  change nativeSourceCoreWindowPaths P S κ L windows decode req axes ψ = _ at hPath
  rw [hPath]
  simp only [map_sum,nativeSourceKets_place,nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul]
  apply Finset.sum_congr rfl
  intro cipher _
  apply Finset.sum_congr rfl
  intro path _
  exact nativeSourceHistoryObservable_branch P.n windows.before.length effect _ _

end QSampVerif.HNTest.NativeLabel
