import Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage
import Theorems.Lem_QSampVerif_NativeSourceSelectedWordPaths

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] sourceSignedDilation retainedSignedDataChart reconstructionCircuit

/-- The original selected word's first phase ket carries exactly the
key probability before its own literal second response. -/
noncomputable def nativeSourceSelectedFirstKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9) (word : Layered (regularTagWidth n))
    (r : SourceRecord S κ L first) (v : Qubits 9) (ψ : QState n) : QState (regularTagWidth n) :=
  let K := (retainedRecordOperator S κ L first next anchor q r).submatrix (retainedLayoutBasis n) id
  retainedRecordedKet v (runLayered word (K *ᵥ ψ)) ∘ retainedLayoutBasis n

/-- A fixed selected challenge word and the original encrypted reply
have exactly the key and encryption amplitude of the logical selected
source path, before the reserved second response. -/
theorem nativeSourceSelectedRecorded_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (question : Question 9) (word : Layered (regularTagWidth n))
    (r : SourceRecord S κ L first) (v : Qubits 9) (ψ : QState n) :
    let msg := (nativeSourceOriginalPacket S κ L first question r).1
    let K := (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis n) id
    let φ := retainedRecordedKet v (runLayered word (K *ᵥ ψ)) ∘ retainedLayoutBasis n
    let χ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ response (some first) msg ψ r.2.2)
    let unweighted := retainedRecordedKet v (runLayered word χ) ∘ retainedLayoutBasis n
    φ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) • unweighted := by
  intro msg K φ χ unweighted
  let c := nativeSourceCipherWeight S κ L
  let firstKet := response (some first) msg ψ (show Outcome (some first) from r.2.2)
  let original := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
    (question.fixedCode (Question.frameWidth 9)) ψ r
  have hCipher : original = (Real.sqrt c : ℂ) • firstKet := by
    rcases r with ⟨g,e,u⟩
    rfl
  have hChart : K *ᵥ ψ = retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ original) := by
    have hOperator := retainedRecordOperator_mulVec S κ L first next anchor question r ψ
    funext x
    change (retainedRecordOperator S κ L first next anchor question r *ᵥ ψ) (retainedLayoutBasis n x) = _
    rw [hOperator]
    change retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ original)
      ((retainedLayoutBasis n).symm (retainedLayoutBasis n x)) = _
    rw [Equiv.symm_apply_apply]
  unfold φ unweighted χ
  rw [hChart,hCipher,Matrix.mulVec_smul,map_smul,Steane.runLayered_smul]
  funext x
  simp only [Function.comp_apply,retainedRecordedKet,Pi.smul_apply,smul_eq_mul,firstKet]
  split <;> first | rfl | simp only [mul_zero]

/-- The original selected ket carries exactly the fixed packet's
weight on the same prepared state used by the circuit. -/
theorem nativeSourceSelectedFirstKet_fixedCipher {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9) (word : Layered (regularTagWidth n))
    (r : SourceRecord S κ L first) (v : Qubits 9) (ψ : QState n) :
    nativeSourceSelectedFirstKet S κ L first next anchor q word r v ψ =
      (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) •
        nativeSourceRetainedWordPreparedKet first next (nativeSourceOriginalPacket S κ L first q r).1 anchor word ψ r.2.2 v := by
  simpa only [nativeSourceSelectedFirstKet,nativeSourceRetainedWordPreparedKet] using
    nativeSourceSelectedRecorded_fixedCipher S κ L first next anchor q word r v ψ

end QSampVerif.HNTest.NativeLabel
