import Theorems.Lem_QSampVerif_HNConjugationConditioned

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Pulling back the intersection of two tests on the same raw report is the
product of their original projectors. -/
theorem RoundStep.responseEffect_and {n : ℕ} (B : RoundStep n) (q : Str) (p r : Str → Bool) :
    B.responseEffect q p * B.responseEffect q r = B.responseEffect q (fun b => p b && r b) := by
  let U := B.responseMatrix q
  let read (x : Qubits n) := List.ofFn fun j => x (B.outW.get j)
  let D (s : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
    Matrix.diagonal (fun x => if s (read x) then 1 else 0)
  have hu : U * Uᴴ = 1 := mul_eq_one_comm.mp (B.responseMatrix_unitary q)
  have hd : D p * D r = D (fun b => p b && r b) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    have hb (b c : Bool) : ((if b then (1 : ℂ) else 0) * (if c then 1 else 0)) =
        (if b && c then 1 else 0) := by cases b <;> cases c <;> norm_num
    exact hb (p (read x)) (r (read x))
  change (Uᴴ * D p * U) * (Uᴴ * D r * U) = Uᴴ * D (fun b => p b && r b) * U
  calc
    _ = Uᴴ * (D p * (U * Uᴴ) * D r) * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu,mul_one,hd]

/-- A raw report's two cases for one answer split an arbitrary independent
condition on that same report. -/
theorem RoundStep.responseEffect_partition {n : ℕ} (B : RoundStep n) (q : Str) (p r : Str → Bool) :
    B.responseEffect q (fun b => !p b && r b) + B.responseEffect q (fun b => p b && r b) = B.responseEffect q r := by
  let U := B.responseMatrix q
  let read (x : Qubits n) := List.ofFn fun j => x (B.outW.get j)
  let D (s : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
    Matrix.diagonal (fun x => if s (read x) then 1 else 0)
  have hD : D (fun b => !p b && r b) + D (fun b => p b && r b) = D r := by
    ext x y
    by_cases he : x = y
    · subst y
      simp only [D,Matrix.add_apply,Matrix.diagonal_apply_eq]
      have hb (b c : Bool) : ((if !b && c then (1 : ℂ) else 0) + (if b && c then 1 else 0)) =
          (if c then 1 else 0) := by cases b <;> cases c <;> norm_num
      exact hb (p (read x)) (r (read x))
    · simp [D,Matrix.diagonal_apply_ne _ he]
  change Uᴴ * D (fun b => !p b && r b) * U + Uᴴ * D (fun b => p b && r b) * U = Uᴴ * D r * U
  rw [← Matrix.add_mul,← Matrix.mul_add,hD]

namespace HNTest

private theorem bool_beq_false (b : Bool) : (b == false) = !b := by cases b <;> rfl
private theorem bool_beq_true (b : Bool) : (b == true) = b := by cases b <;> rfl

/-- The two original answer bits of the literal Z/A or Z/B joint question. -/
noncomputable def nativeJointBitEffect {n : ℕ} (B : RoundStep n) (q : Str) (a z : Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  B.responseEffect q (fun r => (r.getD 0 false == a) && (r.getD 1 false == z))

theorem nativeJointBitEffect_selfadjoint {n : ℕ} (B : RoundStep n) (q : Str) (a z : Bool) :
    (nativeJointBitEffect B q a z)ᴴ = nativeJointBitEffect B q a z := B.responseEffect_hermitian _ _

theorem nativeJointBitEffect_mul {n : ℕ} (B : RoundStep n) (q : Str) (a z a' z' : Bool) :
    nativeJointBitEffect B q a z * nativeJointBitEffect B q a' z' =
      if a = a' ∧ z = z' then nativeJointBitEffect B q a z else 0 := by
  unfold nativeJointBitEffect
  rw [B.responseEffect_and]
  by_cases h : a = a' ∧ z = z'
  · obtain ⟨rfl,rfl⟩ := h
    simp [Bool.and_self]
  · rw [if_neg h]
    have hf : (fun r : Str =>
        ((r.getD 0 false == a) && (r.getD 1 false == z)) && ((r.getD 0 false == a') && (r.getD 1 false == z'))) =
        fun _ => false := by
      funext r
      have hBool (b c : Bool) :
          (((b == a) && (c == z)) && ((b == a') && (c == z'))) = false := by
        cases a <;> cases z <;> cases a' <;> cases z' <;> cases b <;> cases c <;> simp_all
      exact hBool (r.getD 0 false) (r.getD 1 false)
    rw [hf]
    simp [RoundStep.responseEffect]

theorem nativeJointBitEffect_right_projection {n : ℕ} (B : RoundStep n) (q : Str) (z : Bool) :
    conditionedRightProjection (nativeJointBitEffect B q) z = B.responseEffect q (fun r => r.getD 1 false == z) := by
  have h := B.responseEffect_partition q (fun r => r.getD 0 false) (fun r => r.getD 1 false == z)
  simpa [conditionedRightProjection,nativeJointBitEffect,bool_beq_false,bool_beq_true] using h

private theorem nativeJointBitEffect_left_projection {n : ℕ} (B : RoundStep n) (q : Str) (a : Bool) :
    nativeJointBitEffect B q a false + nativeJointBitEffect B q a true =
      B.responseEffect q (fun r => r.getD 0 false == a) := by
  have h := B.responseEffect_partition q (fun r => r.getD 1 false) (fun r => r.getD 0 false == a)
  simpa [nativeJointBitEffect,bool_beq_true,bool_beq_false,Bool.and_comm] using h

theorem nativeJointBitEffect_total {n : ℕ} (B : RoundStep n) (q : Str) :
    (nativeJointBitEffect B q false false + nativeJointBitEffect B q false true) +
      (nativeJointBitEffect B q true false + nativeJointBitEffect B q true true) = 1 := by
  rw [nativeJointBitEffect_left_projection,nativeJointBitEffect_left_projection]
  simp only [bool_beq_false,bool_beq_true,B.responseEffect_compl,sub_add_cancel]

theorem nativeJointBitEffect_left_sign {n : ℕ} (B : RoundStep n) (q : Str) :
    conditionedLeftSign (nativeJointBitEffect B q) = B.responseSign q (fun r => r.getD 0 false) := by
  rw [conditionedLeftSign,nativeJointBitEffect_left_projection,nativeJointBitEffect_left_projection]
  simp only [bool_beq_false,bool_beq_true,B.responseEffect_compl,RoundStep.responseSign,two_smul]
  abel

theorem nativeJointBitEffect_right_sign {n : ℕ} (B : RoundStep n) (q : Str) :
    conditionedRightProjection (nativeJointBitEffect B q) false -
      conditionedRightProjection (nativeJointBitEffect B q) true = B.responseSign q (fun r => r.getD 1 false) := by
  rw [nativeJointBitEffect_right_projection,nativeJointBitEffect_right_projection]
  simp only [bool_beq_false,bool_beq_true,B.responseEffect_compl,RoundStep.responseSign,two_smul]
  abel

/-- Equation (4.8) or (4.9) for the actual pulled-back two-bit answer,
without replacing the wrong-cell predicate by an abstract joint measurement. -/
theorem native_conditioned_signed_block_transfer {n : ℕ} {J : Type*} [Fintype J]
    (B : RoundStep n) (q : Str) (A P : Matrix (Qubits n) (Qubits n) ℂ) (flag : Bool)
    (answer : J → Bool) (ψ : J → QState n) :
    (∑ j, bornWeight ((A * P) *ᵥ ψ j - answerSign (answer j) • (P *ᵥ ψ j))) ≤ 4 * (
      familyBornWeight ((A - B.responseSign q (fun r => r.getD 0 false)) * P) ψ +
      4 * familyBornWeight (P - B.responseEffect q (fun r => r.getD 1 false == flag)) ψ +
      4 * ∑ j, bornWeight (nativeJointBitEffect B q (!(answer j)) flag *ᵥ ψ j)) := by
  simpa only [nativeJointBitEffect_left_sign,nativeJointBitEffect_right_projection] using
    conjugation_conditioned_marginal_transfer (nativeJointBitEffect B q) (nativeJointBitEffect_total B q)
      (nativeJointBitEffect_selfadjoint B q) (nativeJointBitEffect_mul B q) A P flag answer ψ

/-- For the actual joint Z marginal, its selected projector has one quarter
of the defect of its signed observable on the same encrypted report family. -/
theorem native_conditioned_right_marginal_mass {n : ℕ} {J : Type*} [Fintype J]
    (B : RoundStep n) (q : Str) (P₀ P₁ : Matrix (Qubits n) (Qubits n) ℂ) (hP : P₀+P₁=1)
    (flag : Bool) (ψ : J → QState n) :
    4 * familyBornWeight ((if flag then P₁ else P₀)-B.responseEffect q (fun r => r.getD 1 false == flag)) ψ =
      familyBornWeight ((P₀-P₁)-B.responseSign q (fun r => r.getD 1 false)) ψ := by
  have h := conjugation_right_marginal_projection_mass (nativeJointBitEffect B q) (nativeJointBitEffect_total B q)
    P₀ P₁ hP flag ψ
  rw [nativeJointBitEffect_right_sign,nativeJointBitEffect_right_projection] at h
  exact h

end HNTest

end QSampVerif
