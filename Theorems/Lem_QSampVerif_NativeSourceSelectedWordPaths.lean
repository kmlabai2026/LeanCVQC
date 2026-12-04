import Theorems.Lem_QSampVerif_NativeSourcePhysicalWindowPaths
import Theorems.Lem_QSampVerif_NativeSourceSelectedWordScore
import Mathlib.LinearAlgebra.Matrix.Bilinear

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private noncomputable def nativeRectangularSandwich {d e : Type*} [Fintype d] [Fintype e]
    (M : Matrix d e ℂ) : Matrix e e ℂ →ₗ[ℝ] Matrix d d ℂ :=
  (mulRightLinearMap d ℝ Mᴴ).comp (mulLeftLinearMap e ℝ M)

private theorem nativeRectangularSandwich_apply {d e : Type*} [Fintype d] [Fintype e]
    (M : Matrix d e ℂ) (X : Matrix e e ℂ) : nativeRectangularSandwich M X = M*X*Mᴴ := rfl

/-- Put the physical selected word's outcome blocks on the same
chronological chart used by the remaining original source. -/
noncomputable def nativeSourceWordPublicTransform {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (question : Question 9) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  let w := nativeSourceWidth n k
  let e := (retainedLayoutBasis w).symm
  Finsupp.lsum ℝ fun history =>
    ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9,
      let packet := nativeSourceOriginalPacket S κ L first question r
      let K := (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
      (Finsupp.lsingle (history++[(packet.1,packet.2,v)])).comp
        ((Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap.comp
          ((markedAnswerRead v).comp ((nativeWordChannel (word.circuit w axes)).comp (nativeRectangularSandwich K))))

/-- The verified selected score inserts the physical word transform at
the original source cut on all incoming protected public histories. -/
theorem nativeSourceCutWordValue_eq_transform {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (x : NativeSourcePublicState n k)
    (finish : NativeSourcePublicState n (k+1) →ₗ[ℝ] ℝ)
    (word : PublicSourceResidualWord) (question : Question 9)
    (hq : question = reference ∨ ∃ W, question = preparationQuestion 9 W) :
    nativeSourceCutWordValue S κ L first next anchor axes reference x finish word question =
      finish (nativeSourceWordPublicTransform k S κ L first next anchor axes word question x) := by
  rw [nativeSourceCutWordValue_eq_records S κ L first next anchor axes reference x finish word question hq]
  simp only [nativeSourceWordPublicTransform,Finsupp.lsum_apply,Finsupp.sum,LinearMap.sum_apply,map_sum,
    LinearMap.comp_apply,Finsupp.lsingle_apply,nativeRectangularSandwich_apply,
    LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv]

/-- The selected physical word records the original packet and raw
reply, then copies and clears the reconstructed label. Its kets are
unnormalized by exactly the original key and encryption weights. -/
noncomputable def nativeSourceWordKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (question : Question 9) :
    NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  let w := nativeSourceWidth n k
  Finsupp.linearCombination ℝ fun p => ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9,
    let packet := nativeSourceOriginalPacket S κ L first question r
    let K := (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
    let φ := retainedRecordedKet v (runLayered (word.circuit w axes) (K *ᵥ p.2))
    Finsupp.single (p.1++[(packet.1,packet.2,v)],φ ∘ retainedLayoutBasis w) 1

theorem nativeSourceKetDensity_word {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (question : Question 9) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourceWordKetStep k S κ L first next anchor axes word question x) =
      nativeSourceWordPublicTransform k S κ L first next anchor axes word question (nativeSourceKetDensity n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [nativeSourceWordKetStep,nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    apply congrArg (fun ρ : NativeSourcePublicState n (k+1) => c • ρ)
    rw [nativeSourceWordPublicTransform,Finsupp.lsum_single]
    simp only [map_sum,LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply,
      nativeRectangularSandwich_apply,LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv,
      Finsupp.linearCombination_single,one_smul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
      nativeWordChannel_dyad,markedAnswerRead_apply,retainedAnswerBlock_vecMulVec]
    rfl

/-- The selected original residual equals the signed public score
of complete physical word paths, with every previous and subsequent
normalized phase and both original responses in the same chronology. -/
theorem nativeSourceOriginalWindows_selected_wordPaths
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (paths : ∀ i : Fin windows.before.length, NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1))
    (hPaths : ∀ i x, nativeSourceKetDensity P.n (i.val+1) (paths i x) = retained i (nativeSourceKetDensity P.n i.val x))
    (axes : ℕ → SourceAxisRequest) (reference : Question 9) (j : Fin windows.before.length)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R := nativeSourceResidualTransform S κ L first next choose j.val
    let test (word : PublicSourceResidualWord) (q : Question 9) :=
      nativeSourceWordKetStep j.val S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val) word q
    finish (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
      (Function.update retained j R)) =
      publicSourceResidualScore (fun w q => finish (nativeSourceKetDensity P.n windows.before.length
        (nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ (Function.update paths j (test w q)))))
        (axes j.val) reference := by
  intro first next choose R test
  obtain ⟨x,tail,hCut,hScore⟩ := nativeSourceOriginalWindows_selected_residual_wordScore P S κ L
    (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request retained axes reference j finish
  rw [hScore]
  apply publicSourceResidualScore_congr
  intro w q hq
  let D := nativeSourceWordPublicTransform j.val S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val) w q
  rw [nativeSourceCutWordValue_eq_transform S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val)
    reference x _ w q hq]
  have hRefine (i : Fin windows.before.length) (z : NativeSourceKetHistory P.n i.val) :
      nativeSourceKetDensity P.n (i.val+1) (Function.update paths j (test w q) i z) =
        Function.update retained j D i (nativeSourceKetDensity P.n i.val z) := by
    by_cases hi : i = j
    · subst i
      rw [Function.update_self,Function.update_self]
      exact nativeSourceKetDensity_word j.val S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val) w q z
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
      exact hPaths i z
  rw [nativeSourceWindowKetPaths_density P S κ L windows anchor decode request ψ
    (Function.update paths j (test w q)) (Function.update retained j D) hRefine,hCut]
  rfl

end QSampVerif.HNTest.NativeLabel
