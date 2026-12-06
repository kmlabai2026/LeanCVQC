import Mathlib.Algebra.Module.LinearMap.Basic

set_option autoImplicit false

namespace QSampVerif

open scoped Classical

/-- A common linear observer exists on the retained labels whenever
all admitted originals with the same label have the same effect. Rows
of zero density make no contribution to this observation. -/
theorem mbqcOriginalSelectedObserver_factor {F I A X Y H : Type*} [Semiring F]
    [AddCommMonoid X] [Module F X] [AddCommMonoid Y] [Module F Y]
    (admitted : I → Prop) (label : I → A) (read : I → X →ₗ[F] Y) (state : I → H → X)
    (agree : ∀ i j, admitted i → admitted j → label i = label j → read i = read j)
    (cancel : ∀ i, ¬ admitted i → ∀ h, state i h = 0) :
    ∃ observer : A → X →ₗ[F] Y,
      (∀ a, observer a = 0 ∨ ∃ i, admitted i ∧ label i = a ∧ observer a = read i) ∧
      ∀ i h, read i (state i h) = observer (label i) (state i h) := by
  let observer (a : A) : X →ₗ[F] Y := if h : ∃ i, admitted i ∧ label i = a then read h.choose else 0
  refine ⟨observer,?_,?_⟩
  · intro a
    unfold observer
    split
    · rename_i h
      exact Or.inr ⟨h.choose,h.choose_spec.1,h.choose_spec.2,rfl⟩
    · exact Or.inl rfl
  · intro i a
    by_cases hi : admitted i
    · have h : ∃ j, admitted j ∧ label j = label i := ⟨i,hi,rfl⟩
      unfold observer
      rw [dif_pos h,agree i h.choose hi h.choose_spec.1 h.choose_spec.2.symm]
    · rw [cancel i hi a,map_zero,map_zero]

end QSampVerif
