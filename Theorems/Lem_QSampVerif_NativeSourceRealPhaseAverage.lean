import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage
import Theorems.Lem_QSampVerif_NativeSourceLoggedCall
import Theorems.Lem_QSampVerif_NativeSourceLabelObservable
import Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- A real retained source stage is the exact mixture of its
canonical fixed-cipher calls, keeping the original true decoded
label after both original replies. -/
theorem nativeSourceRealRetained_average {n tape : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits (first k).outW.length × Qubits (next k).outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L (first k) (axes k) decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, let msg := (nativeSourceOriginalPacket S κ L (first k) (preparationQuestion 9 (axes k)) (a.1,a.2,u)).1
      (T a).call.ket (e a (u,raw)) ψ = Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
        (nativeSourceFixedAttemptKet (first k) (next k) msg [] (u,raw) ψ)) :
    let choose := nativeWindowChoice reference decode anchor (fun i _ => axes i)
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let labels := nativeSourceLabels history
    let out := nativeRetainedSecondTransform k (next k) (anchor k)
      (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history ρ))
    nativeSourceLabelDensity n (k+1) out =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) (Finsupp.single labels ρ) := by
  intro choose ρ labels out
  let C := RSPAttemptCipherCoins S κ L
  let R := Qubits (first k).outW.length × Qubits (next k).outW.length
  let E : (C × Qubits (first k).outW.length) ≃ SourceRecord S κ L (first k) := Equiv.prodAssoc _ _ _
  let q := preparationQuestion 9 (axes k)
  let v (r : SourceRecord S κ L (first k)) := preparationBits (oldSourceLabel S κ L (first k) (axes k) decode r)
  let φ (r : SourceRecord S κ L (first k)) (raw : Qubits (next k).outW.length) :=
    Steane.onRegister (regularTagInputWire (nativeSourceWidth n k)) (response (some (next k)) []
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) (first k) (q.fixedCode (Question.frameWidth 9)) ψ r)
        (show Outcome (some (next k)) from raw))
  let dyad (r : SourceRecord S κ L (first k)) (raw : Qubits (next k).outW.length) :=
    Matrix.vecMulVec (φ r raw) (star (φ r raw))
  have hReal := nativeSourceRealWindow_step S κ L k first next anchor (fun i _ => axes i) reference decode history ψ
  change out = _ at hReal
  have hDensity := congrArg (nativeSourceLabelDensity n (k+1)) hReal
  simp only [map_sum] at hDensity
  have hRecorded : nativeSourceLabelDensity n (k+1) out = ∑ r, ∑ raw, Finsupp.single (labels ++ [v r]) (dyad r raw) := by
    refine hDensity.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun raw _ => ?_)
    let p := nativeSourceOriginalPacket S κ L (first k) q r
    change nativeSourceLabelDensity n (k+1) (Finsupp.single (history++[(p.1,tup [p.2,List.ofFn raw],v r)]) (dyad r raw)) = _
    rw [nativeSourceLabelDensity_single,nativeSourceLabels_append]
  rw [hRecorded,← E.sum_comp (fun r => ∑ raw, Finsupp.single (labels ++ [v r]) (dyad r raw)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.sum_prod_type (fun r : R => Finsupp.single (labels ++ [v (E (a,r.1))]) (dyad (E (a,r.1)) r.2))]
  refine (T a).call.publicDensityStep_weighted (e a) (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)])
    labels ψ (nativeSourceCipherWeight S κ L) (fun r => labels ++ [v (E (a,r.1))]) (fun r => φ (E (a,r.1)) r.2)
    (fun r => congrArg (fun u => labels ++ [u]) (hLabel a r.1 r.2).symm) ?_
  intro r
  have h := nativeSourceRealRetainedBranch_fixedCipher S κ L (first k) (next k) (axes k) (E (a,r.1)) r.2 ψ
  exact h.trans (congrArg (fun ξ => nativeSourceCipherWeight S κ L • Matrix.vecMulVec ξ (star ξ)) (hKet a r.1 r.2).symm)

end QSampVerif.HNTest.NativeLabel
