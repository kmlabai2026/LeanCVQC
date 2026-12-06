import Theorems.Lem_QSampVerif_NativeSourceCoherentMajorityOperators
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 12100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private def nativeSourceComputationCross {A B C I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (K L : I → Matrix C (A × B) ℂ) (ρ : Matrix B B ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ where
  toFun X := nativeSourceCrossLinear K L (X ⊗ₖ ρ)
  map_add' X Y := by simp only [Matrix.add_kronecker,map_add]
  map_smul' c X := by
    simp only [RingHom.id_apply,nativeSourceCrossLinear_apply,Matrix.smul_kronecker,Matrix.mul_smul,
      Matrix.smul_mul,Finset.smul_sum]

private theorem nativeSourceComputationCross_conjugate {A B C I : Type*}
    [Fintype A] [Fintype B] [DecidableEq B] [Fintype I]
    (K L : I → Matrix C (A × B) ℂ) (ρ : Matrix B B ℂ) (X Q : Matrix A A ℂ) :
    nativeSourceComputationCross K L ρ (Q * X * Qᴴ) =
      nativeSourceCrossLinear (fun i => K i * (Q ⊗ₖ (1 : Matrix B B ℂ)))
        (fun i => L i * (Q ⊗ₖ (1 : Matrix B B ℂ))) (X ⊗ₖ ρ) := by
  let P := Q ⊗ₖ (1 : Matrix B B ℂ)
  have h : (Q * X * Qᴴ) ⊗ₖ ρ = P * (X ⊗ₖ ρ) * Pᴴ := by
    simp only [P,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  change nativeSourceCrossLinear K L ((Q * X * Qᴴ) ⊗ₖ ρ) = _
  rw [h]
  simp only [nativeSourceCrossLinear_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rfl

/-- In a signed original source term, the minority Pauli is part of
both ciphertext operators. The two arms still share the full raw
path and the same orientation tape. -/
theorem nativeSourceCrossLinear_majorityTape {r : ℕ} [NeZero r] {B C I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I]
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (K L : I → Matrix C ((RSPTagVertex r → Bool) × B) ℂ) (ρ : Matrix B B ℂ)
    (t : ℕ) (ht : tagMinority marks s ≤ t) :
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks s).trans_le ht
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U hU tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf tape ⟨v,h⟩ else 0
    let weight (tape : Fin t → Fin 4) := ((2 : ℂ)^U.card / (2 : ℂ)^t) • ∏ i : U, orientationPauliSign (qOf tape i)
    let op (M : I → Matrix C ((RSPTagVertex r → Bool) × B) ℂ) (tape : Fin t → Fin 4) :=
      fun p => M p * (Q tape ⊗ₖ (1 : Matrix B B ℂ))
    let comp := orientationProduct fun v => orientedSourceTagState (s v) (label v)
    let A := orientationProduct (nativeSourceMajorityComputation r marks s label)
    nativeSourceCrossLinear K L (comp ⊗ₖ ρ) =
      (2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4, weight tape •
        nativeSourceCrossLinear (op K tape) (op L tape) (A ⊗ₖ ρ)) := by
  intro U hU qOf Q weight op comp A
  let run := nativeSourceComputationCross K L ρ
  have hComp : comp = orientationProduct (fun v => if v ∈ U then (nativeSourceMajorityComputation r marks s label v)ᵀ
    else nativeSourceMajorityComputation r marks s label v) :=
      congrArg orientationProduct (funext (nativeSourceMajorityComputation_transpose r marks s label))
  have hTape := minorityOrientation_tape_conjugation t U hU (nativeSourceMajorityComputation r marks s label)
  change run comp = _
  rw [hComp,hTape]
  simp only [map_smul,map_sum,run,nativeSourceComputationCross_conjugate,op,weight,A,Q,qOf,smul_smul,smul_eq_mul]

private theorem nativeSourceCrossLinear_realScale {A B I : Type*} [Fintype A] [Fintype I]
    (c : ℝ) (K L : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    nativeSourceCrossLinear (fun i => (c : ℂ) • K i) (fun i => (c : ℂ) • L i) ρ =
      ((c^2 : ℝ) : ℂ) • nativeSourceCrossLinear K L ρ := by
  have hConj : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  simp only [nativeSourceCrossLinear_apply,Matrix.conjTranspose_smul,hConj,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,pow_two,Complex.ofReal_mul,Finset.smul_sum]

/-- Put the padded minority probability into both physical source arms.
The remaining scalar is only the common Pauli sign, so each signed raw
record can use the normalized Fourier budgets of the two arms. -/
theorem nativeSourceCrossLinear_majorityTape_normalized {r : ℕ} [NeZero r] {B C I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I]
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (K L : I → Matrix C ((RSPTagVertex r → Bool) × B) ℂ) (ρ : Matrix B B ℂ)
    (t : ℕ) (ht : tagMinority marks s ≤ t) :
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks s).trans_le ht
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U hU tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf tape ⟨v,h⟩ else 0
    let scale : ℝ := (2 : ℝ)^U.card / (2 : ℝ)^t
    let sign (tape : Fin t → Fin 4) := ∏ i : U, orientationPauliSign (qOf tape i)
    let op (M : I → Matrix C ((RSPTagVertex r → Bool) × B) ℂ) (tape : Fin t → Fin 4) :=
      fun p => ((Real.sqrt scale : ℝ) : ℂ) • (M p * (Q tape ⊗ₖ (1 : Matrix B B ℂ)))
    let comp := orientationProduct fun v => orientedSourceTagState (s v) (label v)
    let A := orientationProduct (nativeSourceMajorityComputation r marks s label)
    nativeSourceCrossLinear K L (comp ⊗ₖ ρ) =
      ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) • ∑ tape : Fin t → Fin 4, sign tape •
        nativeSourceCrossLinear (op K tape) (op L tape) (A ⊗ₖ ρ) := by
  intro U hU qOf Q scale sign op comp A
  have hScale : 0 ≤ scale := by unfold scale; positivity
  rw [nativeSourceCrossLinear_majorityTape marks s label K L ρ t ht,smul_smul]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro tape _
  simp only [op,nativeSourceCrossLinear_realScale,Real.sq_sqrt hScale]
  have hCast : (scale : ℂ) = (2 : ℂ)^U.card / (2 : ℂ)^t := by
    simp only [scale,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [hCast,smul_smul,mul_comm]
  rfl


private theorem orientationProduct_sum_answers {A : Type*} [Fintype A] [DecidableEq A]
    (orientation : A → Bool) (axis : A → Axis) :
    (∑ label : A → Bool, orientationProduct (fun i => orientedSourceTagState (orientation i) (axis i,label i))) =
      (1 : Matrix (A → Bool) (A → Bool) ℂ) := by
  ext x y
  rw [Matrix.sum_apply]
  change (∑ label : A → Bool, ∏ i : A, orientedSourceTagState (orientation i) (axis i,label i) (x i) (y i)) = _
  rw [← Fintype.prod_sum (fun (i : A) (b : Bool) => orientedSourceTagState (orientation i) (axis i,b) (x i) (y i))]
  have hLocal (i : A) : (∑ b : Bool, orientedSourceTagState (orientation i) (axis i,b) (x i) (y i)) =
      (1 : Matrix Bool Bool ℂ) (x i) (y i) := by
    simpa only [Matrix.sum_apply] using
      congrFun (congrFun (orientedSourceTagState_sum (orientation i) (axis i)) (x i)) (y i)
  simp only [hLocal]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- With one fixed original source operator on each raw record, averaging
the independent first computation answers gives exactly the maximally
mixed live reference, keeping the original auxiliary state. -/
theorem nativeSourceCrossLinear_uniformComputation {A B C I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype I]
    (orientation : A → Bool) (axis : A → Axis)
    (K L : I → Matrix C ((A → Bool) × B) ℂ) (ρ : Matrix B B ℂ) :
    (Fintype.card (A → Bool) : ℂ)⁻¹ •
      (∑ label : A → Bool, nativeSourceCrossLinear K L
        (orientationProduct (fun i => orientedSourceTagState (orientation i) (axis i,label i)) ⊗ₖ ρ)) =
      nativeSourceCrossLinear K L (liveReference (A → Bool) ρ) := by
  let read := nativeSourceComputationCross K L ρ
  change (Fintype.card (A → Bool) : ℂ)⁻¹ • (∑ label : A → Bool, read
     (orientationProduct (fun i => orientedSourceTagState (orientation i) (axis i,label i)))) =
    read ((Fintype.card (A → Bool) : ℂ)⁻¹ • 1)
  rw [← map_sum,← map_smul,orientationProduct_sum_answers orientation axis]


/-- For one physical source arm the same uniform first-answer average
is its exact reference budget across all raw records. -/
theorem nativeSourceReferenceMass_averageAnswers {A B C I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [Fintype I]
    (orientation : A → Bool) (axis : A → Axis)
    (K : I → Matrix C ((A → Bool) × B) ℂ) (ρ : Matrix B B ℂ) :
    (Fintype.card (A → Bool) : ℝ)⁻¹ *
      (∑ label : A → Bool, (nativeSourceCrossLinear K K
        (orientationProduct (fun i => orientedSourceTagState (orientation i) (axis i,label i)) ⊗ₖ ρ)).trace.re) =
      ∑ r, refMass (liveReference (A → Bool) ρ) (K r) := by
  have h := congrArg (fun M : Matrix C C ℂ => M.trace.re)
    (nativeSourceCrossLinear_uniformComputation orientation axis K K ρ)
  have hCast : (Fintype.card (A → Bool) : ℂ)⁻¹ =
      (((Fintype.card (A → Bool) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  simp only [hCast,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,← Complex.real_smul] at h
  simpa only [Matrix.trace_sum,Complex.re_sum,nativeSourceCrossLinear_apply,refMass] using h

end

end QSampVerif.HNTest.NativeLabel
