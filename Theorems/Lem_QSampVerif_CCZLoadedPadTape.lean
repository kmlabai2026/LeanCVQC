import Theorems.Lem_QSampVerif_CCZLoadedPadIdentification

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Kronecker Classical

universe u

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

private theorem cast_indexed_key {m : ℕ → ℕ} (key : ∀ i, Key (m i))
    {i j : ℕ} (h : i = j) : (Equiv.cast (congrArg (fun k => Key (m k)) h)) (key i) = key j := by
  cases h
  rfl

/-- The path of mask transports is determined by its ordinary indexed
local identities and the one terminal pad identity. -/
theorem loadedPadTransportAlong_of_table {V : ℕ → Type u}
    [∀ k, Fintype (V k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (P terminal : ∀ k, Matrix (V k) (V k) ℂ) (key : ∀ i, Key (m i))
    (k h : ℕ) (hEnd : P (k+h) = terminal (k+h))
    (hLocal : ∀ i, k ≤ i → i < k+h → ∃ phase : ZMod 2,
      W i * P i = PauliBinary.sign phase • ((wordPadMatrix (key i) ⊗ₖ P (i+1)) * U i)) :
    loadedPadTransportAlong m V W U P terminal k h
      (futureUseMasksEquiv m k h (fun i => key (k+i))) := by
  induction h generalizing k with
  | zero =>
    simpa only [loadedPadTransportAlong, Nat.add_zero] using hEnd
  | succ h ih =>
    have hTail : (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).2 =
        futureUseMasksEquiv m (k+1) h (fun i => key (k+1+i)) := by
      dsimp only [futureUseMasksEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Fin.consEquiv_symm_apply, Fin.tail, Equiv.piCongrRight_apply, Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext i
      exact cast_indexed_key key (by simp only [Fin.val_succ]; omega)
    have hHead : (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).1 = key k := rfl
    change (∃ phase, W k * P k = PauliBinary.sign phase •
        ((wordPadMatrix (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).1 ⊗ₖ P (k+1)) * U k)) ∧ _
    rw [hHead]
    refine ⟨hLocal k le_rfl (by omega),?_⟩
    rw [hTail]
    apply ih
    · rw [show k+1+h = k+(h+1) by omega]
      exact hEnd
    · intro i h₁ h₂
      exact hLocal i (by omega) (by omega)

end QSampVerif.CCZInjection
