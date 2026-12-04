import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedAvg

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 9800

namespace QSampVerif

open NativeFixedTranscript CCZInjection
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev RowKey (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Basis (I S : Type*) := (I → Bool) × S

private theorem discardedResourceResidual_cross {A R O : Type*}
    [Fintype A] [Nonempty A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (K L : Matrix O (A × R) ℂ) (σ : Matrix R R ℂ) :
    (∑ x : A, discardedResourceResidual K x * σ * (discardedResourceResidual L x)ᴴ) =
      K * ((((Fintype.card A : ℝ)⁻¹ : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ σ) * Lᴴ := by
  let c : ℂ := (Real.sqrt (Fintype.card A) : ℂ)⁻¹
  have hCast : (Fintype.card A : ℂ) = ((Fintype.card A : ℝ) : ℂ) := by simp
  have hSquare : (Real.sqrt (Fintype.card A) : ℂ) * (Real.sqrt (Fintype.card A) : ℂ) = (Fintype.card A : ℂ) := by
    rw [hCast,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
  have hC : star c * c = ((Fintype.card A : ℝ)⁻¹ : ℂ) := by
    unfold c
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,hSquare,← hCast]
  have hTerm (x : A) : discardedResourceResidual K x * σ * (discardedResourceResidual L x)ᴴ =
      ((Fintype.card A : ℝ)⁻¹ : ℂ) • (K * (discardedBasisInclusion (R := R) x * σ *
        (discardedBasisInclusion (R := R) x)ᴴ) * Lᴴ) := by
    change (c • (K * discardedBasisInclusion x)) * σ * (c • (L * discardedBasisInclusion x))ᴴ = _
    simp only [Matrix.smul_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,smul_smul,hC,
      Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [hTerm]
  rw [← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,sum_discardedBasisInclusions,
    Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]

/-- A discarded terminal row has the exact common outer basis label on
both sides of an arbitrary original coherent term. Its fresh hidden
binary pad is averaged while the original selected pad remains fixed. -/
theorem mbqcOriginalTerminalSelectedPad_crossAverage {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] (e : A ↪ I)
    (p : RowKey A) (aux : Matrix S S ℂ) (G H : Matrix O (Basis I S) ℂ)
    (ρ : Matrix (Basis I S) (Basis I S) ℂ) :
    let F := mbqcOriginalTerminalSelectionBasis e S
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
    let Q := mbqcOriginalTerminalSelectionKeys e
    let K := G.submatrix id F.symm
    let L := H.submatrix id F.symm
    let ρ' := ρ.submatrix F.symm F.symm
    let Ref := Basis A S
    let _ : DecidableEq Ref := Classical.decEq _
    let pad := mbqcOriginalTerminalBankPauli p aux
    let C := (1 : Matrix (Drop e → Bool) (Drop e → Bool) ℂ) ⊗ₖ pad
    let σ := Matrix.of fun a b : Ref => ∑ z : Drop e → Bool, (C * ρ' * Cᴴ) (z,a) (z,b)
    (Fintype.card (RowKey (Drop e)) : ℂ)⁻¹ •
      (∑ d : RowKey (Drop e), let P := mbqcOriginalTerminalBankPauli (Q.symm (d,p)) aux
        (G * P) * ρ * (H * P)ᴴ) =
      ∑ z : Drop e → Bool, discardedResourceResidual K z * σ * (discardedResourceResidual L z)ᴴ := by
  intro F _ _ _ Q K L ρ' Ref _ pad C σ
  let D (d : RowKey (Drop e)) := mbqcTerminalRowPad d ⊗ₖ (1 : Matrix Ref Ref ℂ)
  have hEach (d : RowKey (Drop e)) :
      let P := mbqcOriginalTerminalBankPauli (Q.symm (d,p)) aux
      (G * P) * ρ * (H * P)ᴴ = K * (D d * (C * ρ' * Cᴴ) * (D d)ᴴ) * Lᴴ := by
    intro P
    let T := mbqcTerminalRowPad d ⊗ₖ pad
    have hKey := Q.apply_symm_apply (d,p)
    have hSplit := mbqcOriginalTerminalBankPauli_selection e (Q.symm (d,p)) aux
    have hd : (fun i : Drop e => Q.symm (d,p) i.val) = d := congrArg Prod.fst hKey
    have hp : (fun i : A => Q.symm (d,p) (e i)) = p := congrArg Prod.snd hKey
    change P = (mbqcTerminalRowPad (fun i : Drop e => Q.symm (d,p) i.val) ⊗ₖ
      mbqcOriginalTerminalBankPauli (fun i : A => Q.symm (d,p) (e i)) aux).submatrix F F at hSplit
    rw [hd,hp] at hSplit
    have hC : D d * C = T := by
      change (mbqcTerminalRowPad d ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((1 : Matrix (Drop e → Bool) (Drop e → Bool) ℂ) ⊗ₖ pad) = _
      rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [show P = T.submatrix F F from hSplit]
    have hOuter (M : Matrix O (Basis I S) ℂ) : M * T.submatrix F F = ((M.submatrix id F.symm) * T).submatrix id F := by
      have hChart : (M.submatrix id F.symm).submatrix id F = M := by simp [Matrix.submatrix_submatrix]
      rw [← Matrix.submatrix_mul_equiv (M.submatrix id F.symm) T id F F,hChart]
    have hρ : ρ = ρ'.submatrix F F := by simp [ρ',Matrix.submatrix_submatrix]
    rw [hOuter G,hOuter H,hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id,← hC]
    simp only [K,L,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [hEach]
  let process (M : Matrix ((Drop e → Bool) × Ref) ((Drop e → Bool) × Ref) ℂ) := K * M * Lᴴ
  let initial := C * ρ' * Cᴴ
  let factors (d : RowKey (Drop e)) := D d * initial * (D d)ᴴ
  change (Fintype.card (RowKey (Drop e)) : ℂ)⁻¹ • (∑ d, process (factors d)) = _
  have hAvg : (Fintype.card (RowKey (Drop e)) : ℂ)⁻¹ • ∑ d, factors d =
      (((Fintype.card (Drop e → Bool) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Drop e → Bool) (Drop e → Bool) ℂ)) ⊗ₖ σ := by
    have h := mbqcTerminalRowPad_average (I := Drop e) (R := Ref) initial
    change (Fintype.card (RowKey (Drop e)) : ℂ)⁻¹ • (∑ d, factors d) = _ at h
    rw [h]
    ext a b
    by_cases hEq : a.1 = b.1 <;> simp only [Matrix.of_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,hEq,if_true,if_false,Complex.ofReal_natCast,mul_one,mul_zero,zero_mul,σ,initial]
  have hRebuild := discardedResourceResidual_cross K L σ
  rw [hRebuild]
  change _ = process ((((Fintype.card (Drop e → Bool) : ℝ)⁻¹ : ℂ) •
    (1 : Matrix (Drop e → Bool) (Drop e → Bool) ℂ)) ⊗ₖ σ)
  rw [← hAvg]
  simp only [process,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]

end

end QSampVerif
