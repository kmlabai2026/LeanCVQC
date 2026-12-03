import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths
import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 660000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix BigOperators Classical

/-- The reference marginal of an initialized live-core branch is the
exact original density, including its unnormalized amplitude scale. -/
theorem referenceMarginal_onRegister_vecMulVec {n m : ℕ} (e : Fin n ↪ Fin m) (ψ φ : QState n) :
    referenceMarginal e (Matrix.vecMulVec (Steane.onRegister e ψ) (star (Steane.onRegister e φ))) =
      Matrix.vecMulVec ψ (star φ) := by
  let q := wireSubsetBasisEquiv e
  let W := {j : Fin m // j ∉ Set.range e} → Bool
  let zero : W := fun _ => false
  have hOn (u : Qubits n) (s : W) (v : QState n) :
      Steane.onRegister e v (q.symm (u,s)) = if s = zero then v u else 0 := by
    have hu : q.symm (u,s) ∘ e = u := congrArg Prod.fst (q.apply_symm_apply (u,s))
    have hs : (fun j : {j : Fin m // j ∉ Set.range e} => q.symm (u,s) j.val) = s :=
      congrArg Prod.snd (q.apply_symm_apply (u,s))
    have he : Steane.outsideZero e (q.symm (u,s)) ↔ s = zero := by
      constructor
      · intro h
        funext j
        exact (congrFun hs j).symm.trans (h j.val j.property)
      · intro h j hj
        exact (congrFun hs ⟨j,hj⟩).trans (congrFun h ⟨j,hj⟩)
    simp only [Steane.onRegister,he,hu]
  ext u v
  change (∑ s : W, Steane.onRegister e ψ (q.symm (u,s)) * star (Steane.onRegister e φ (q.symm (v,s)))) =
    ψ u * star (φ v)
  simp only [hOn]
  rw [Finset.sum_eq_single zero]
  · simp only [if_true]
  · intro s _ hs
    simp only [if_neg hs,zero_mul]
  · simp

/-- Apply the actual adaptive effect independently in each observable
source-history sector. The extra retained workspace is traced out
against the ordered live prover wires. -/
noncomputable def nativeSourceHistoryObservable (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ) :
    NativeSourcePublicState n k →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun history =>
    { toFun := fun ρ => (effect history * referenceMarginal (nativeSourceLiveCore n k) ρ).trace.re
      map_add' := by
        intro a b
        have h : referenceMarginal (nativeSourceLiveCore n k) (a+b) =
            referenceMarginal (nativeSourceLiveCore n k) a + referenceMarginal (nativeSourceLiveCore n k) b := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib]
        rw [h,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
      map_smul' := by
        intro r a
        have h : referenceMarginal (nativeSourceLiveCore n k) (r • a) =
            r • referenceMarginal (nativeSourceLiveCore n k) a := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.smul_apply,Finset.smul_sum]
        rw [h,Matrix.mul_smul,Matrix.trace_smul]
        simp only [RingHom.id_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,smul_eq_mul] }

theorem nativeSourceHistoryObservable_branch (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (history : List NativeSourcePublicRecord) (ψ : QState n) :
    let u := Steane.onRegister (nativeSourceLiveCore n k) ψ
    nativeSourceHistoryObservable n k effect (Finsupp.single history (Matrix.vecMulVec u (star u))) =
      (effect history * Matrix.vecMulVec ψ (star ψ)).trace.re := by
  intro u
  rw [nativeSourceHistoryObservable,Finsupp.lsum_single]
  change (effect history * referenceMarginal (nativeSourceLiveCore n k) (Matrix.vecMulVec u (star u))).trace.re = _
  rw [referenceMarginal_onRegister_vecMulVec]

end QSampVerif.HNTest.NativeLabel
