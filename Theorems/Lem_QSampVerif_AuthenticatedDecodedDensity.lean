import Theorems.Lem_QSampVerif_AuthenticatedRegisterReadout
import Theorems.Lem_QSampVerif_NativeFactorizableAcceptance
import Theorems.Lem_QSampVerif_LowWeightHistory

set_option autoImplicit false
set_option maxRecDepth 3200

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

/-- The original raw strict-Z reports are measured and decoded, while
retaining all entries of the untouched quantum reference. -/
noncomputable def decodedStateZDensity {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : RegisterBasis v n → E → ℂ) (y : Qubits n) : Matrix E E ℂ :=
  ∑ raw : RegisterBasis v n,
    if decodeRegisterZ v n π k raw = some y then
      Matrix.vecMulVec (ψ raw) (star (ψ raw))
    else 0

noncomputable def decodedRegisterZDensity {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → E → ℂ) (y : Qubits n) : Matrix E E ℂ :=
  decodedStateZDensity v n π k (encodeRegister v n π k ψ) y

/-- Decoding the logical output in the physical circuit leaves exactly its
conditional quantum reference operator, including off-diagonal elements. -/
theorem decodedRegisterZDensity_eq {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → E → ℂ) (y : Qubits n) :
    decodedRegisterZDensity v n π k ψ y = Matrix.vecMulVec (ψ y) (star (ψ y)) := by
  classical
  let scale (raw : RegisterBasis v n) := ∏ i, zBranchScale v (k i) (raw i)
  let w (raw : RegisterBasis v n) : ℝ := if decodeRegisterZ v n π k raw = some y then ‖scale raw‖^2 else 0
  have hOne (raw : RegisterBasis v n) :
      (if decodeRegisterZ v n π k raw = some y then
        ‖encodeRegister v n π k (fun _ (_ : Unit) => 1) raw ()‖ ^ 2 else 0) = w raw := by
    by_cases hr : decodeRegisterZ v n π k raw = some y
    · simp only [hr, if_true, encodeRegister_decodeZ_factor, scale, w, mul_one]
    · simp only [if_neg hr, w]
  have hW : ∑ raw, w raw = 1 := by
    have h := encodeRegister_decodeZ_weight v n π k (fun _ (_ : Unit) => 1) y ()
    simpa only [hOne, norm_one, one_pow] using h
  ext r s
  simp only [decodedRegisterZDensity, decodedStateZDensity, Matrix.sum_apply]
  have hTerm (raw : RegisterBasis v n) :
      (if decodeRegisterZ v n π k raw = some y then
        Matrix.vecMulVec (encodeRegister v n π k ψ raw) (star (encodeRegister v n π k ψ raw)) else 0) r s =
        (w raw : ℂ) * (ψ y r * star (ψ y s)) := by
    by_cases hr : decodeRegisterZ v n π k raw = some y
    · have hScale : scale raw * star (scale raw) = ((‖scale raw‖^2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hr, if_true, Matrix.vecMulVec_apply, Pi.star_apply, encodeRegister_decodeZ_factor, w]
      change (scale raw * ψ y r) * star (scale raw * ψ y s) =
        ((‖scale raw‖^2 : ℝ) : ℂ) * (ψ y r * star (ψ y s))
      rw [star_mul, ← hScale]
      ring
    · simp [hr, w]
  simp only [hTerm, ← Finset.sum_mul, ← Complex.ofReal_sum, hW, Complex.ofReal_one, one_mul, Matrix.vecMulVec_apply,
    Pi.star_apply]

/-- In a good history the logical output has its prescribed amplitude,
while the unmeasured reference may be an arbitrary subnormalized vector. -/
theorem decodedRegisterZDensity_product {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (target : QState n) (aux : E → ℂ) (y : Qubits n) :
    decodedRegisterZDensity v n π k (fun b e => target b * aux e) y =
      ((‖target y‖^2 : ℝ) : ℂ) • Matrix.vecMulVec aux (star aux) := by
  rw [decodedRegisterZDensity_eq]
  have h : target y * star (target y) = ((‖target y‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext e f
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, star_mul, ← h]
  ring

/-- The literal strict output read merges with the final pad average to give
exactly the target Born probability times the history's acceptance weight. -/
theorem decodedRegisterZ_terminalPad_good {m : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (target : QState n) (aux : ((Fin m → ZMod 2) × R) → ℂ) (y : Qubits n)
    (K : Matrix B ((Fin m → ZMod 2) × R) ℂ) :
    let W := Fin m → ZMod 2
    let X := decodedRegisterZDensity v n π k (fun b e => target b * aux e) y
    let D := traceExtracted (Matrix.vecMulVec aux (star aux))
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) K =
      ‖target y‖^2 * refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ D) K := by
  apply factorizableTerminalSample_mass
  rw [decodedRegisterZDensity_product]
  ext r s
  simp only [traceExtracted, Matrix.of_apply, Matrix.smul_apply, ← Finset.smul_sum]

/-- All live low-weight native histories have the same terminal sampler
after strict decoding and the unused pad average. Histories can carry
different retained keys, auxiliary states and ciphertext continuations. -/
theorem lowWeightDecoded_terminalSampler {m v n steps : ℕ} {R B Reports V : Type*}
    [Fintype R] [Fintype B] [Fintype Reports] [DecidableEq R] [AddCommMonoid V] [Module ℂ V]
    (p : LowWeightHistory Reports V (Qubits n → Matrix ((Fin m → ZMod 2) × R) ((Fin m → ZMod 2) × R) ℂ) steps)
    (input : V) (π : Equiv.Perm (Positions v)) (keys : (Fin steps → Reports) → RegisterKeys v n)
    (target : QState n) (aux : (Fin steps → Reports) → ((Fin m → ZMod 2) × R) → ℂ)
    (K : (Fin steps → Reports) → Matrix B ((Fin m → ZMod 2) × R) ℂ)
    (hIdeal : ∀ log, p.honestAt log input =
      decodedRegisterZDensity v n π (keys log) (fun b e => target b * aux log e)) (y : Qubits n) :
    let W := Fin m → ZMod 2
    let q := ∑ log : Fin steps → Reports,
      if p.passesAt log then refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ
        traceExtracted (Matrix.vecMulVec (aux log) (star (aux log)))) (K log) else 0
    (∑ log : Fin steps → Reports, (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * p.liveAt log input y *
        (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (K log)) = ‖target y‖^2 * q := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro log _
  rw [p.liveAt_eq]
  cases hPass : p.passesAt log
  · simp only [Bool.false_eq_true, if_false, LinearMap.zero_apply, Pi.zero_apply,
      Matrix.mul_zero, Matrix.zero_mul, refMass, Matrix.trace_zero, Complex.zero_re,
      Finset.sum_const_zero, mul_zero]
  · simp only [if_true, hIdeal]
    exact decodedRegisterZ_terminalPad_good v n π (keys log) target (aux log) y (K log)

private theorem logicalInstruction_product {n : ℕ} {E : Type*} (g : RealInstr n)
    (ψ : Qubits n → Unit → ℂ) (aux : E → ℂ) :
    logicalInstruction g (fun b e => ψ b () * aux e) =
      fun b e => logicalInstruction g ψ b () * aux e := by
  funext b e
  cases g with
  | h i => simp only [logicalInstruction, logicalHadamardAt, Finset.sum_mul, mul_assoc]
  | ccz i j k => simp only [logicalInstruction]; split <;> ring

private theorem logicalSchedule_product {n : ℕ} {E : Type*} (gs : List (RealInstr n))
    (ψ : Qubits n → Unit → ℂ) (aux : E → ℂ) :
    gs.foldl (fun φ g => logicalInstruction g φ) (fun b e => ψ b () * aux e) =
      fun b e => (gs.foldl (fun φ g => logicalInstruction g φ) ψ) b () * aux e := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, logicalInstruction_product]
    exact ih (logicalInstruction g ψ)

private theorem encodeRegister_product_scale {n v : ℕ} {E : Type*} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : QState n) (aux : E → ℂ) (c : ℂ) :
    c • encodeRegister v n π k (fun b e => ψ b * aux e) =
      encodeRegister v n π k (fun b e => ψ b * (c * aux e)) := by
  funext b e
  simp only [encodeRegister, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Each completed raw authenticated gate record has the same ideal decoded
logical Born weights. The record-dependent scalar stays in the reference
density, allowing coherent histories to be joined before final pad erasure. -/
theorem HonestAuthenticatedSchedule.decodedDensity_product {v n : ℕ} {E : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)}
    (P : HonestAuthenticatedSchedule v n E π gs) (raw : InstructionRecords v gs) (k : RegisterKeys v n)
    (initial : QState n) (aux : E → ℂ) (y : Qubits n) :
    let state := encodeRegister v n π k (fun b e => initial b * aux e)
    let goal := gs.foldl (fun φ g => logicalInstruction g φ) (fun b (_ : Unit) => initial b)
    ((P.runPhysical raw k state).elim 0 (fun out => decodedStateZDensity v n π out.1 out.2 y)) =
      (P.frameTrace raw k).elim 0 (fun out => ((‖goal y ()‖^2 : ℝ) : ℂ) •
        Matrix.vecMulVec (out.2 • aux) (star (out.2 • aux))) := by
  dsimp only
  have h := P.runPhysical_factor raw k (fun b e => initial b * aux e) 1
  simp only [one_smul, one_mul] at h
  rw [h, logicalSchedule_product gs (fun b (_ : Unit) => initial b) aux]
  cases hRecord : P.frameTrace raw k with
  | none => rfl
  | some out =>
    simp only [Option.map_some, Option.elim_some, encodeRegister_product_scale]
    exact decodedRegisterZDensity_product v n π out.1
      (fun b => (gs.foldl (fun φ g => logicalInstruction g φ) (fun b (_ : Unit) => initial b)) b ())
      (out.2 • aux) y

end QSampVerif.TrapCode
