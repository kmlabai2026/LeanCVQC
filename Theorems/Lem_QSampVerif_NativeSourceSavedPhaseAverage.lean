import Theorems.Lem_QSampVerif_NativeSourceLabelDyad
import Theorems.Lem_QSampVerif_NativeSourcePhaseCipherHistory
import Theorems.Lem_QSampVerif_NativeSourcePhysicalWindowPaths
import Theorems.Lem_QSampVerif_NativeSourceLoggedCall
import Theorems.Lem_QSampVerif_NativeSourceLabelObservable
import Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseBranchKet nativeMarkedSecondLinear

/-- The exact two-round saved polarized ket with the original cipher
amplitude. It applies the genuine reserved response after reentry. -/
noncomputable def nativeSourceSavedPhaseOutput {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (pair : Fin 3) (z : Fin 4) (r : SourceRecord S κ L first) (raw : Qubits next.outW.length)
    (ψ : QState n) : QState (regularTagWidth n) :=
  nativeMarkedSecondLinear next anchor [] raw
    (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)

/-- The two original raw replies, resolved over the original ciphertext
coins, give the saved phase's density on the verifier label sectors. -/
noncomputable def nativeSourceSavedPhaseLabelDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k)) :
    List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ :=
  ∑ r : SourceRecord S κ L first, ∑ raw : Qubits next.outW.length,
    let v := preparationBits (oldSourceLabel S κ L first axes decode r)
    let φ := nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z r raw ψ
    nativeSourceLabelDyad (n := n) (k+1) (labels ++ [v]) φ

/-- The saved phase's original coin distribution gives the exact
mixture of its normalized physical fixed-cipher calls. -/
theorem nativeSourceSavedPhase_average {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L first axes decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z (a.1,a.2,u) raw ψ) :
    let x := Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))
    nativeSourceSavedPhaseLabelDensity k S κ L first next anchor axes decode pair z labels ψ =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun labels raw => labels ++ [(T a).label ((T a).call.record raw)]) x := by
  intro x
  let C := RSPAttemptCipherCoins S κ L
  let E : (C × Qubits first.outW.length) ≃ SourceRecord S κ L first := Equiv.prodAssoc _ _ _
  let R := Qubits first.outW.length × Qubits next.outW.length
  let value (r : SourceRecord S κ L first) (raw : Qubits next.outW.length) :=
    let v := preparationBits (oldSourceLabel S κ L first axes decode r)
    let φ := nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z r raw ψ
    nativeSourceLabelDyad (n := n) (k+1) (labels ++ [v]) φ
  calc
    _ = ∑ a : C, ∑ r : R, value (E (a,r.1)) r.2 := by
      change (∑ r : SourceRecord S κ L first, ∑ raw : Qubits next.outW.length, value r raw) = _
      rw [← E.sum_comp (fun r => ∑ raw, value r raw),Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type (fun r : R => value (E (a,r.1)) r.2)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      let label (r : R) := labels ++ [preparationBits (oldSourceLabel S κ L first axes decode (E (a,r.1)))]
      let branch (r : R) := nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z (E (a,r.1)) r.2 ψ
      have hRead (r : R) : label r = labels ++ [(T a).label ((T a).call.record (e a r))] :=
        congrArg (fun b => labels ++ [b]) (hLabel a r.1 r.2).symm
      refine (T a).call.publicDensityStep_weighted (e a) (fun prev r => prev ++ [(T a).label ((T a).call.record r)])
        labels ψ (nativeSourceCipherWeight S κ L) label branch hRead fun r => ?_
      have hk := hKet a r.1 r.2
      exact (nativeSourcePhaseCipherDyad S κ L (branch r)).trans (congrArg
        (fun φ => nativeSourceCipherWeight S κ L • Matrix.vecMulVec φ (star φ)) hk.symm)

end QSampVerif.HNTest.NativeLabel
