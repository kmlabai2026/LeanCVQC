import Theorems.Lem_QSampVerif_NativeSourceRealClockCall
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- The real fixed clock stage carries the literal decrypted label and
both original raw replies under its retained advice. -/
theorem nativeSourceRealClockCall_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let mode : SourcePhysicalPhaseMode := .inl true
    let A := NativeSourceRetainedAdvice S κ L mode
    ∀ (T : A → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
      (e : ∀ a, (Qubits (first k).outW.length × Qubits (next k).outW.length) ≃ (T a).call.Report),
      (∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
        preparationBits (oldSourceLabel S κ L (first k) (axes k) decode (a.1.1,a.1.2,u))) →
      (∀ a u raw, let msg := (nativeSourceOriginalPacket S κ L (first k) (preparationQuestion 9 (axes k)) (a.1.1,a.1.2,u)).1
        (T a).call.ket (e a (u,raw)) ψ = Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
          (nativeSourceFixedAttemptKet (first k) (next k) msg [] (u,raw) ψ)) →
      let choose := nativeWindowChoice reference decode anchor (fun i _ => axes i)
      let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
      let B := nativeSourceSecondKetStep k (next k) (anchor k)
      let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
      nativeSourceLabelKetDensity n (k+1) (B (K (Finsupp.single (history,ψ) 1))) =
        ∑ a : A, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x := by
  intro mode A T e hLabel hKet choose K B x
  let C := RSPAttemptCipherCoins S κ L
  let F (a : C) := T (a,())
  have hStage := nativeSourceRealLogged_labelPaths k S κ L first next anchor axes reference decode history ψ F
    (fun a => e (a,())) (fun a => hLabel (a,())) (fun a => hKet (a,()))
  refine hStage.trans ?_
  change (∑ a : C, nativeSourceCipherWeight S κ L • (T (a,())).labelStep x) =
    ∑ a : C × Unit, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x
  let f (a : C × Unit) := nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (Fintype.sum_prod_type f).symm
  simp only [f,Fintype.sum_unique,nativeSourceRetainedAdviceWeight,mode,nativeSourceRetainedExtraWeight_real,mul_one]
  rfl

end QSampVerif.HNTest.NativeLabel
