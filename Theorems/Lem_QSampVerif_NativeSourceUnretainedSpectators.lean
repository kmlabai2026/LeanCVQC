import Theorems.Lem_QSampVerif_NativeSourcePhysicalRecordsPlacement
import Theorems.Lem_QSampVerif_HNNativeFailurePlacement

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- One original raw reply stays on the exact local body fiber, with
the measured wire order preserved for any entangled spectator. -/
theorem placeSourceRound_response_fiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (B : RoundStep k) (msg : Str) (ψ : QState d) (r : Qubits B.outW.length)
    (a : Qubits k) (t : PayloadSpectators e) :
    response (some (placeSourceRound e B)) msg ψ (placedFirstReplyEquiv B.outW e r)
      ((wireSubsetBasisEquiv e).symm (a,t)) =
    response (some B) msg (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,t))) r a := by
  let x := (wireSubsetBasisEquiv e).symm (a,t)
  let r' := placedFirstReplyEquiv B.outW e r
  let C := placeSourceRound e B
  have hBits :
      (∀ j : Fin C.outW.length, x (C.outW.get j) = r' j) ↔ ∀ j : Fin B.outW.length, a (B.outW.get j) = r j := by
    have hRead := placeSourceRound_report e B x
    rw [payload_split_data e a t] at hRead
    have hWord : List.ofFn r' = List.ofFn r := placedFirstReplyEquiv_word B.outW e r
    constructor
    · intro h j
      have hResult : List.ofFn (fun j => a (B.outW.get j)) = List.ofFn r :=
        hRead.symm.trans ((congrArg List.ofFn (funext h)).trans hWord)
      exact congrFun (List.ofFn_injective hResult) j
    · intro h j
      have hResult : List.ofFn (fun j => x (C.outW.get j)) = List.ofFn r' :=
        hRead.trans ((congrArg List.ofFn (funext h)).trans hWord.symm)
      exact congrFun (List.ofFn_injective hResult) j
  have hAction : (C.responseMatrix msg *ᵥ ψ) x =
      (B.responseMatrix msg *ᵥ (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,t)))) a := by
    change ((placeSourceRound e B).responseMatrix msg *ᵥ ψ) x = _
    rw [placeSourceRound_responseMatrix,NativeFirstSuccess.embedOp_mulVec_fiber]
    have hData : x ∘ e = a := payload_split_data e a t
    rw [hData]
    simp only [x,Matrix.mulVec,dotProduct,payload_split_replace]

  simp only [response,project]
  by_cases h : ∀ j : Fin B.outW.length, a (B.outW.get j) = r j
  · rw [if_pos (hBits.mpr h),if_pos h]
    exact ((congrFun (RoundStep.responseMatrix_mulVec C msg ψ) x).symm.trans hAction).trans
      (congrFun (RoundStep.responseMatrix_mulVec B msg (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,t)))) a)
  · rw [if_neg (fun hh => h (hBits.mp hh)),if_neg h]


/-- Both actual replies of an intervening test or surplus attempt act
only on the original prover wires in the growing source chronology.
The selected first ciphertext record, private verdict and second
raw reply may be stored without duplicating the quantum history. -/
theorem nativeUnretainedAttempt_place_fiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep k)
    (A : RSPAttemptRequest) (r : NativeUnretainedAttemptRecord S κ L first second)
    (ψ : QState d) (a : Qubits k) (t : PayloadSpectators e) :
    let r' : NativeUnretainedAttemptRecord S κ L (placeSourceRound e first) (placeSourceRound e second) :=
      (placeFirstRecord e S κ L (Question.frameWidth 9) first r.1,placedFirstReplyEquiv second.outW e r.2)
    let input : QState k := fun u => ψ ((wireSubsetBasisEquiv e).symm (u,t))
    ((nativeUnretainedAttempt S κ L (placeSourceRound e first) (placeSourceRound e second) A).op r' *ᵥ ψ)
      ((wireSubsetBasisEquiv e).symm (a,t)) =
      ((nativeUnretainedAttempt S κ L first second A).op r *ᵥ input) a := by
  intro r' input
  let q := A.first.fixedCode (Question.frameWidth 9)
  let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first) q ψ r'.1
  let φ₀ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r.1
  have hFirst : (fun w => φ ((wireSubsetBasisEquiv e).symm (w,t))) = φ₀ :=
    funext (fun w => compiledFirstState_place_body e S κ L (Question.frameWidth 9) first q r.1 ψ w t)
  have hSecond := placeSourceRound_response_fiber e second A.secondMessage φ r.2 a t
  rw [hFirst] at hSecond
  rw [nativeUnretainedAttempt_mulVec S κ L _ _ A r' ψ,nativeUnretainedAttempt_mulVec S κ L first second A r input]
  exact hSecond

end QSampVerif.HNTest.NativeLabel
