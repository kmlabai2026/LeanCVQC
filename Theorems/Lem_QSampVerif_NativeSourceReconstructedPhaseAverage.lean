import Theorems.Lem_QSampVerif_NativeSourceSavedPhaseAverage
import Theorems.Lem_QSampVerif_NativeSourceTapeCompletePhase

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourceReconstructedPhaseKet nativeMarkedSecondLinear nativeSourcePhaseBranchKet retainedRecordedKet

/-- The reconstructed phase output depends on the original encrypted
raw record and the chosen physical word. -/
noncomputable def nativeSourceReconstructedPhaseOutput {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) (r : SourceRecord S κ L first)
    (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) : QState (regularTagWidth n) :=
  let φ := nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n
  let θ := retainedRecordedKet v (runLayered tail φ) ∘ retainedLayoutBasis n
  nativeMarkedSecondLinear next anchor [] raw θ

/-- Keep the two original raw replies and label inside one outcome
sum, with the original key and ciphertext draw outside that sum. -/
theorem nativeSourceCipherTripleSum {n : ℕ} {A : Type*} [AddCommMonoid A]
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (F : SourceRecord S κ L first → Qubits 9 → Qubits next.outW.length → A) :
    (∑ r, ∑ v, ∑ raw, F r v raw) = ∑ a : RSPAttemptCipherCoins S κ L,
      ∑ r : Qubits first.outW.length × Qubits 9 × Qubits next.outW.length, F (a.1,a.2,r.1) r.2.1 r.2.2 := by
  let C := RSPAttemptCipherCoins S κ L
  let E : (C × Qubits first.outW.length) ≃ SourceRecord S κ L first := Equiv.prodAssoc _ _ _
  rw [← E.sum_comp (fun r => ∑ v, ∑ raw, F r v raw),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  exact (Fintype.sum_prod_type (fun p : Qubits 9 × Qubits next.outW.length => F (E (a,u)) p.1 p.2)).symm

/-- On fixed axes and prefix twirl, the reconstructed phase keeps all
original raw replies and label outcomes in one physical density. -/
noncomputable def nativeSourceReconstructedPhaseLabelDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth (nativeSourceWidth n k)))
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k)) :
    List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ :=
  ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
    let φ := nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail r v raw ψ
    Finsupp.single (labels ++ [v]) (Matrix.vecMulVec φ (star φ))

/-- Independently fixing the original key and ciphertext coins gives
the physical reconstructed phase on that same protected raw record. -/
theorem nativeSourceReconstructedPhase_average {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth (nativeSourceWidth n k)))
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a r, (T a).label ((T a).call.record (e a r)) = r.2.1)
    (hKet : ∀ a r,
      (T a).call.ket (e a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
        nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    nativeSourceReconstructedPhaseLabelDensity k S κ L first next anchor axes decode pair z tail labels ψ =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) (Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))) := by
  let C := RSPAttemptCipherCoins S κ L
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let value (r : SourceRecord S κ L first) (v : Qubits 9) (raw : Qubits next.outW.length) :=
    let φ := nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail r v raw ψ
    Finsupp.single (labels ++ [v]) (Matrix.vecMulVec φ (star φ))
  calc
    _ = ∑ a : C, ∑ r : R, value (a.1,a.2,r.1) r.2.1 r.2.2 :=
      nativeSourceCipherTripleSum S κ L first next value
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      let branch (r : R) := nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail
        (a.1,a.2,r.1) r.2.1 r.2.2 ψ
      refine (T a).call.publicDensityStep_weighted (e a) (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)])
        labels ψ (nativeSourceCipherWeight S κ L) (fun r => labels ++ [r.2.1]) branch
        (fun r => congrArg (fun v => labels ++ [v]) (hLabel a r).symm) fun r => ?_
      exact (nativeSourcePhaseCipherDyad S κ L (branch r)).trans (congrArg
        (fun φ => nativeSourceCipherWeight S κ L • Matrix.vecMulVec φ (star φ)) (hKet a r).symm)

end QSampVerif.HNTest.NativeLabel
