import Theorems.Lem_QSampVerif_NativePacketPauliHistory
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

/-- The original consumed Pauli pad as a matrix on a complete measured
packet and an arbitrary carried system. -/
noncomputable def nativePacketInputPad {width : ℕ} {C : Type*}
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ :=
  Matrix.of fun p z => if z = (p.1+pad.1,p.2) then PauliBinary.sign (pad.2 ⬝ᵥ (p.1+pad.1)) else 0

theorem nativePacketInputPad_mulVec {width : ℕ} {C : Type*} [Fintype C]
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) (u : NativeMeasuredWord width × C → ℂ) :
    nativePacketInputPad pad *ᵥ u = nativePacketIncomingMaskedVector pad u := by
  funext z
  simp only [nativePacketInputPad,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,nativePacketIncomingMaskedVector]

/-- The actual compensated native response on the original ciphertext
input. The native measured-word selector is an explicit row condition,
while the underlying Kraus operator uses the entire original raw word. -/
theorem nativePacketRetainedPad_operator {n width : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (decoded : NativeMeasuredWord width)
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) :
    retainedPaddedBranch (nativePacketRawRound s select msg chart raw * K) decoded pad =
      if decoded+pad.1 = select raw then
        answerOperator s msg raw * K.submatrix chart.symm id * nativePacketInputPad pad else 0 := by
  apply Matrix.mulVec_injective
  funext u x
  rw [retainedPaddedBranch_nativePacketMaskedVector,← Matrix.mulVec_mulVec,nativePacketRawRound_mulVec]
  let P : Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ := nativePacketInputPad pad
  let B : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ := K.submatrix chart.symm id
  let t : NativeMeasuredWord width × C → ℂ := u
  by_cases h : decoded+pad.1 = select raw
  · simp only [if_pos h]
    change rawResponse (some s) msg (List.ofFn raw) ((K *ᵥ nativePacketIncomingMaskedVector pad t) ∘ chart.symm) x =
      ((answerOperator s msg raw * B * P) *ᵥ t) x
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,show P *ᵥ t = _ from nativePacketInputPad_mulVec pad t]
    have hBasis :
        (K *ᵥ nativePacketIncomingMaskedVector pad t) ∘ chart.symm =
          B *ᵥ nativePacketIncomingMaskedVector pad t := rfl
    rw [hBasis]
    exact congrFun ((rawResponse_reply (some s) msg raw _).trans (answerOperator_apply s msg raw _).symm) x
  · simp only [if_neg h,Matrix.zero_mulVec,Pi.zero_apply]

/-- The original raw-row density and pad-dependent hidden report are
partitioned by the fixed verifier acceptance fiber. Only the original
consumed pad is averaged. The ciphertext continuation can still use the
entire raw report and its arbitrary quantum reference. -/
theorem nativePacketRawRound_originalPad_twirl {n width : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord width × A) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (accept : Finset (NativeMeasuredWord width))
    (τ : Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ) :
    let W := NativeMeasuredWord width
    let M := nativePacketRawRound s select msg chart raw * K
    let actual := answerOperator s msg raw * K.submatrix chart.symm id
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if select raw+pad.1 ∈ accept then
        let U : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
        U * τ * Uᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
      R * τ * Rᴴ := by
  intro W M actual
  have hTwirl := retainedReport_postselected_twirl M τ accept
  calc
    _ = (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W, ∑ y ∈ accept,
      retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ) := by
      apply congrArg (_ • ·)
      apply Finset.sum_congr rfl
      intro pad _
      let V : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
      have hAt (y : W) :
          retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ =
            if y = select raw+pad.1 then V * τ * Vᴴ else 0 := by
        have he : y+pad.1 = select raw ↔ y = select raw+pad.1 := by
          constructor
          · intro h
            rw [← h]
            funext i
            exact ((by decide : ∀ a b : ZMod 2, (a+b)+b = a) (y i) (pad.1 i)).symm
          · rintro rfl
            funext i
            exact (by decide : ∀ a b : ZMod 2, (a+b)+b = a) (select raw i) (pad.1 i)
        rw [nativePacketRetainedPad_operator s select msg chart K raw y pad]
        by_cases h : y = select raw+pad.1
        · simp only [if_pos h,if_pos (he.mpr h),actual,V]
        · simp only [if_neg h,if_neg (he.not.mpr h),Matrix.zero_mul]
      simp only [hAt,Finset.sum_ite_eq',V]
    _ = _ := hTwirl

/-- A Pauli-refined raw reply factors as its ciphertext coefficient
applied to the exact translated plaintext row. The Z character is a
global phase and is retained in this vector identity. -/
theorem nativePacketDecodedPauliBranch_apply {width : ℕ} {C B : Type*} [Fintype C]
    (F : (NativeMeasuredWord width × NativeMeasuredWord width) → Matrix B C ℂ)
    (decoded : NativeMeasuredWord width) (q : NativeMeasuredWord width × NativeMeasuredWord width)
    (ψ : NativeMeasuredWord width × C → ℂ) :
    retainedDecodedPauliBranch F decoded q *ᵥ ψ =
      PauliBinary.sign (q.2 ⬝ᵥ (decoded+q.1)) • (F q *ᵥ fun c => ψ (decoded+q.1,c)) := by
  funext b
  simp only [retainedDecodedPauliBranch,Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul]
  rw [Fintype.sum_prod_type]
  let w := decoded+q.1
  change (∑ x : NativeMeasuredWord width, ∑ c : C,
      (if x = w then PauliBinary.sign (q.2 ⬝ᵥ x) * F q b c else 0) * ψ (x,c)) = _
  have hTerm (x : NativeMeasuredWord width) :
      (∑ c : C, (if x = w then PauliBinary.sign (q.2 ⬝ᵥ x) * F q b c else 0) * ψ (x,c)) =
        if x = w then PauliBinary.sign (q.2 ⬝ᵥ w) * ∑ c : C, F q b c * ψ (w,c) else 0 := by
    by_cases h : x = w
    · subst x
      simp only [if_true,Finset.mul_sum,mul_assoc]
    · simp only [if_neg h,zero_mul,Finset.sum_const_zero]
  simp only [hTerm,Finset.sum_ite_eq',Finset.mem_univ,if_true,w]
  rfl

end QSampVerif.NativeFixedTranscript
