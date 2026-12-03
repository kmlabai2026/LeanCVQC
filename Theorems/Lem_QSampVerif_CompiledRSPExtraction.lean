import Theorems.Lem_QSampVerif_CompiledRSP

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Applying any fixed extraction map to the preparation density gives the sum of its
Born weights on the corresponding physical responses. The verifier's finite coins
and the public transcript filter keep their original weights. -/
theorem RSPQuestionSet.preparationBranch_refMass {n : ℕ} {B : Type*} [Fintype B]
    (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (ψ : QState n)
    (W : Fin 9 → Fin 5) (v : Str) (filter : Str → Str → Str → Bool)
    (E : Matrix B (Qubits n) ℂ) :
    refMass (Q.preparationBranch S κ L first ψ W v filter) E =
      ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let (sk, ek) := S.gen κ L (List.ofFn g)
        let a := Q.preparationQuestion W
        ((2 : ℝ) ^ S.encCoins κ a.length)⁻¹ * ∑ e : Qubits (S.encCoins κ a.length),
          let ct := S.enc κ sk a (List.ofFn e)
          let left := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)
          ∑ α : Qubits first.outW.length,
            if filter ek ct (List.ofFn α) = true ∧ Q.decodeFirst S sk a (tup [ek, ct]) (List.ofFn α) = v then
              bornWeight (E *ᵥ project first.outW α left)
            else 0 := by
  have hScale (d : ℕ) : ((2 : ℂ) ^ d)⁻¹ = Complex.ofReal (((2 : ℝ) ^ d)⁻¹) := by
    push_cast
    rfl
  unfold RSPQuestionSet.preparationBranch
  simp only [hScale, refMass_realScale, refMass_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro α _
  split_ifs
  · exact refMass_ket _ _
  · simp [refMass]

/-- The successful and unsuccessful parts of the flag-controlled extraction account
for the entire physical density when the extraction map is an isometry. -/
theorem RSPQuestionSet.preparationBranch_extraction_split {n : ℕ} {M : Type*}
    [Fintype M] [DecidableEq M] (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Qubits 9)
    (filter : Str → Str → Str → Bool) (E : Matrix (Qubits 9 × (Bool × M)) (Qubits n) ℂ)
    (hE : Eᴴ * E = 1) :
    let ρ := Q.preparationBranch S κ L first ψ W (List.ofFn v) filter
    let P := sourceExtractionProjector W v M
    refMass ρ (P * E) + refMass ρ ((1 - P) * E) = ρ.trace.re := by
  let ρ := Q.preparationBranch S κ L first ψ W (List.ofFn v) filter
  let P := sourceExtractionProjector W v M
  have hP : Pᴴ = P := sourceExtractionProjector_hermitian W v M
  have hPP : P * P = P := sourceExtractionProjector_idempotent W v M
  have hSucc : Pᴴ * P = P := by rw [hP, hPP]
  have hComp : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  have hSquare (A : Matrix (Qubits 9 × (Bool × M)) (Qubits 9 × (Bool × M)) ℂ)
      (hA : Aᴴ * A = A) : (A * E)ᴴ * (A * E) = Eᴴ * A * E := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Eᴴ, hA]
  have hTrace (A : Matrix (Qubits 9 × (Bool × M)) (Qubits 9 × (Bool × M)) ℂ)
      (hA : Aᴴ * A = A) : refMass ρ (A * E) = ((Eᴴ * A * E) * ρ).trace.re := by
    rw [refMass, Matrix.trace_mul_comm ((A * E) * ρ), ← Matrix.mul_assoc, hSquare A hA]
  change refMass ρ (P * E) + refMass ρ ((1 - P) * E) = ρ.trace.re
  rw [hTrace P hSucc, hTrace (1 - P) hComp, ← Complex.add_re, ← Matrix.trace_add,
    ← Matrix.add_mul, ← Matrix.add_mul,
    ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, hE, Matrix.one_mul]

end QSampVerif
