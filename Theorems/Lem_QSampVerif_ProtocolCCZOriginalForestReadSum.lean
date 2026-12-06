import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSurvivorReplay

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open scoped Classical

/-- The original retained pad average commutes with the scalar clear
refinements and the visible retired matrix sum. Zero weights require
no admitted continuation. -/
theorem originalCCZUniformRetainedReadout {Pad Hidden Visible X Y : Type*}
    [Fintype Pad] [Fintype Hidden] [Fintype Visible]
    [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
    (weight : Hidden → ℝ) (density : Pad → Hidden → Visible → X)
    (read : Pad → X →ₗ[ℂ] Y) (value : Hidden → Visible → Y)
    (hRead : ∀ h, weight h ≠ 0 → ∀ a,
      (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad, read p (density p h a) = value h a) :
    (Fintype.card Pad : ℂ)⁻¹ •
        ∑ p : Pad, read p (∑ h : Hidden, (↑(weight h) : ℂ) • ∑ a : Visible, density p h a) =
      ∑ h : Hidden, (↑(weight h) : ℂ) • ∑ a : Visible, value h a := by
  let inv := (Fintype.card Pad : ℂ)⁻¹
  simp only [map_sum,map_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : weight h = 0
  · simp only [hh,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,smul_zero]
  · rw [← Finset.smul_sum,smul_comm]
    apply congrArg ((↑(weight h) : ℂ) • ·)
    rw [Finset.sum_comm,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => hRead h hh a

/-- When the physical parent row is itself a finite positive sum, its
subrows can be carried individually as visible ciphertext indices. -/
theorem originalCCZUniformRetainedReadout_subrows {Pad H I L A X Y : Type*}
    [Fintype Pad] [Fintype H] [Fintype I] [Fintype L] [Fintype A]
    [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
    (weight : H → ℝ) (row : Pad → H → I → L → X)
    (subrow : Pad → H → I → L → A → X) (read : Pad → X →ₗ[ℂ] Y)
    (value : H → I → L → A → Y)
    (hRow : ∀ p h i l, weight h ≠ 0 → row p h i l = ∑ a, subrow p h i l a)
    (hRead : ∀ h, weight h ≠ 0 → ∀ i l a,
      (Fintype.card Pad : ℂ)⁻¹ • ∑ p, read p (subrow p h i l a) = value h i l a) :
    (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad, read p (∑ h : H, (↑(weight h) : ℂ) • ∑ i, ∑ l, row p h i l) =
      ∑ h : H, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ a, value h i l a := by
  let f (p : Pad) (h : H) (a : I × L × A) := subrow p h a.1 a.2.1 a.2.2
  let r (h : H) (a : I × L × A) := value h a.1 a.2.1 a.2.2
  have hExpand := originalCCZUniformRetainedReadout weight f read r
    (fun h hh a => hRead h hh a.1 a.2.1 a.2.2)
  simp only [Fintype.sum_prod_type,f,r] at hExpand
  refine Eq.trans ?_ hExpand
  apply congrArg ((_ : ℂ) • ·)
  refine Finset.sum_congr rfl fun p _ => congrArg (read p) (Finset.sum_congr rfl fun h _ => ?_)
  by_cases hh : weight h = 0
  · simp only [hh,Complex.ofReal_zero,zero_smul]
  · apply congrArg ((↑(weight h) : ℂ) • ·)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hRow p h i l hh

end QSampVerif.TriorthogonalCCZ
