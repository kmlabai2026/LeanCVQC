import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem apply1_smul {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) (c : ℂ) (ψ : QState n) :
    apply1 U i (c • ψ) = c • apply1 U i ψ := by
  funext x
  simp only [apply1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem instr_smul {n : ℕ} (g : Instr n) (c : ℂ) (ψ : QState n) :
    g.apply (c • ψ) = c • g.apply ψ := by
  cases g
  · exact apply1_smul _ _ _ _
  · exact apply1_smul _ _ _ _
  · exact apply1_smul _ _ _ _
  · exact apply1_smul _ _ _ _
  · rfl

private theorem runLayer_smul {n : ℕ} (l : List (Instr n)) (c : ℂ) (ψ : QState n) :
    runLayer l (c • ψ) = c • runLayer l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runLayer gs (g.apply (c • ψ)) = c • runLayer gs (g.apply ψ)
    rw [instr_smul, ih]

private theorem runLayered_smul {n : ℕ} (p : Layered n) (c : ℂ) (ψ : QState n) :
    runLayered p (c • ψ) = c • runLayered p ψ := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    change runLayered ls (runLayer l (c • ψ)) = c • runLayered ls (runLayer l ψ)
    rw [runLayer_smul, ih]

/-- A basis-state computation can run inside an arbitrary surrounding quantum
state, provided its own input register is initialized to the specified basis
assignment. Every outside amplitude is carried through unchanged. -/
theorem Steane.runEmbedded_classicalFiber {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n)
    (a b : Qubits n) (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ e ≠ a → ψ x = 0) :
    runLayered (Steane.embedCircuit e p) ψ =
      fun x => if x ∘ e = b then ψ (Steane.replaceBits e x a) else 0 := by
  classical
  funext x
  rw [Steane.runEmbedded_apply]
  have hFiber : (fun y => ψ (Steane.replaceBits e x y)) =
      ψ (Steane.replaceBits e x a) • basisAmplitudes a := by
    funext y
    by_cases he : y = a
    · subst y
      simp [basisAmplitudes]
    · have hy : Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside _ _ _)
      simp [basisAmplitudes, he, hψ _ (by rwa [hy])]
  rw [hFiber, runLayered_smul, hp]
  by_cases he : x ∘ e = b <;> simp [basisAmplitudes, he]

end QSampVerif
