import Theorems.Lem_QSampVerif_NativeSourceSavedPhasePaths
import Theorems.Lem_QSampVerif_NativeSourceCanonicalSavedPhase

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
private theorem nativeSourceSavedPhaseKet_apply {n κ L bits : ℕ} {S : QFHEScheme} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) (u : Qubits first.outW.length)
    (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceSavedPhaseKet first next anchor axes decode coins pair z tail u raw ψ =
      nativeMarkedSecondLinear next anchor [] raw (runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
          retainedLayoutBasis n)) := rfl

private theorem nativeSourceSavedPhaseOutput_apply {n κ L : ℕ} (S : QFHEScheme) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (pair : Fin 3) (z : Fin 4) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeMarkedSecondLinear next anchor [] raw
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n) =
      nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z r raw ψ := rfl

private theorem nativeSourceEmptyWord_run {n : ℕ} (φ : QState n) : runLayered [] φ = φ := rfl

private theorem nativeSourceSectionRecord {n κ L bits : ℕ} {S : QFHEScheme} (first : RoundStep n) (setup : RSPAttemptSetupCoins bits)
    (a : RSPAttemptCipherCoins S κ L) (u : Qubits first.outW.length) :
    (((rspAttemptCoinsFromSections setup a).keygen,(rspAttemptCoinsFromSections setup a).encrypt,u) : SourceRecord S κ L first) =
      (a.1,a.2,u) := rfl

private theorem nativeSourceSavedCompiledKet_eq {n κ L bits : ℕ} {S : QFHEScheme} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L)
    (pair : Fin 3) (z : Fin 4) (u : Qubits first.outW.length) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceSavedPhaseKet first next anchor axes decode (rspAttemptCoinsFromSections setup a) pair z [] u raw ψ =
      nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z (a.1,a.2,u) raw ψ := by
  rw [nativeSourceSavedPhaseKet_apply,nativeSourceSectionRecord first setup a u,nativeSourceEmptyWord_run,nativeSourceSavedPhaseOutput_apply]

/-- The actual saved phase at a retained position is the original
cipher average of its canonically compiled guarded native calls. -/
theorem nativeSourceSavedLogged_labelPaths {n bits tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (setup : RSPAttemptSetupCoins bits) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L first axes decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceSavedPhaseKet first next anchor axes decode (rspAttemptCoinsFromSections setup a) pair z [] u raw ψ) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z
    let labels := nativeSourceLabels history
    let x := Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro choose K labels x
  have h := nativeSourceSavedPhase_paths k S κ L first next anchor axes reference decode pair z history ψ
  have hDensity := nativeSourceSavedPhaseBranches_density_eq k S κ L first next anchor axes decode pair z labels ψ
  refine h.trans (hDensity.trans (nativeSourceSavedPhase_average k S κ L first next anchor axes decode pair z labels ψ T e hLabel ?_))
  intro a u raw
  have hEq := nativeSourceSavedCompiledKet_eq first next anchor axes decode setup a pair z u raw ψ
  exact (hKet a u raw).trans (congrArg (fun χ => (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ • χ) hEq)

end QSampVerif.HNTest.NativeLabel
