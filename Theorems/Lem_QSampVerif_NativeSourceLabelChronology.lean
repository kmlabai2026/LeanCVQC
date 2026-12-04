import Theorems.Lem_QSampVerif_NativeSourceLabelSecond
import Theorems.Lem_QSampVerif_NativeSourceLiteralWindowAverage

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Each verifier label sector carries the complete surviving quantum
density. Raw packet values can be projected out of the terminal read
after the per-attempt intertwiners have been checked. -/
abbrev NativeSourceLabelState (n k : ℕ) :=
  List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

theorem nativeSourceLabelKetDensity_intertwine {n i j : ℕ}
    (K : NativeSourceKetHistory n i →ₗ[ℝ] NativeSourceKetHistory n j)
    (C : NativeSourceLabelState n i →ₗ[ℝ] NativeSourceLabelState n j)
    (h : ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n i)),
      nativeSourceLabelKetDensity n j (K (Finsupp.single (history,ψ) 1)) =
        C (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ)))) :
    ∀ x, nativeSourceLabelKetDensity n j (K x) = C (nativeSourceLabelKetDensity n i x) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    have hPoint : Finsupp.single p c = c • Finsupp.single p (1 : ℝ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [hPoint]
    simp only [map_smul]
    apply congrArg (fun x : NativeSourceLabelState n j => c • x)
    have hRead : nativeSourceLabelKetDensity n i (Finsupp.single p 1) =
        Finsupp.single (nativeSourceLabels p.1) (Matrix.vecMulVec p.2 (star p.2)) := by
      simp only [nativeSourceLabelKetDensity,Finsupp.linearCombination_single,one_smul]
    exact (h p.1 p.2).trans (congrArg C hRead.symm)

private theorem nativeSourceWindow_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]
    (f : A →ₗ[ℝ] B) (K : ℕ → A →ₗ[ℝ] A) (C : ℕ → B →ₗ[ℝ] B)
    (h : ∀ i x, f (K i x) = C i (f x)) (window : List ℕ) (x : A) :
    f (nativeAttemptWindow K window x) = nativeAttemptWindow C window (f x) := by
  induction window generalizing x with
  | nil => rfl
  | cons i tail ih =>
    exact (ih (K i x)).trans (congrArg (nativeAttemptWindow C tail) (h i x))

/-- Label grouping commutes with the entire original source window
order once it commutes with each intervening and retained call. -/
theorem nativeSourceWindowIntertwine {A B : ℕ → Type*}
    [∀ k, AddCommGroup (A k)] [∀ k, Module ℝ (A k)] [∀ k, AddCommGroup (B k)] [∀ k, Module ℝ (B k)]
    (windows : RSPKeepWindows) (x : A 0) (F : ∀ k, A k →ₗ[ℝ] B k) (z : B 0) (hInit : F 0 x = z)
    (U : ∀ k, ℕ → A k →ₗ[ℝ] A k) (V : ∀ k, ℕ → B k →ₗ[ℝ] B k)
    (K : ∀ i : Fin windows.before.length, A i.val →ₗ[ℝ] A (i.val+1))
    (R : ∀ i : Fin windows.before.length, B i.val →ₗ[ℝ] B (i.val+1))
    (hUnretained : ∀ k j y, F k (U k j y) = V k j (F k y))
    (hRetained : ∀ i y, F (i.val+1) (K i y) = R i (F i.val y)) :
    let N := windows.before.length
    let P (i : Fin N) := (K i).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1)
    let Q (i : Fin N) := (R i).comp (nativeAttemptWindow (V i.val) (windows.before.get i).1)
    F N (nativeAttemptWindow (U N) windows.after (dependentChronologicalApply A x N P)) =
      nativeAttemptWindow (V N) windows.after (dependentChronologicalApply B z N Q) := by
  intro N P Q
  subst z
  have h (k : ℕ) := nativeSourceWindow_map (F k) (U k) (V k) (hUnretained k)
  rw [h N]
  apply congrArg (nativeAttemptWindow (V N) windows.after)
  apply dependentChronologicalApply_map F x N P Q
  intro i y
  simp only [P,Q,LinearMap.comp_apply]
  exact (hRetained i _).trans (congrArg (R i) (h i.val _ y))

end QSampVerif.HNTest.NativeLabel
