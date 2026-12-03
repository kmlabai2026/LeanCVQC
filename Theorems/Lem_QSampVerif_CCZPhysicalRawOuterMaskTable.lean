import Theorems.Lem_QSampVerif_CCZPhysicalRawOuterSchedule

set_option autoImplicit false

namespace QSampVerif.CCZInjection

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev View (m : ℕ → ℕ) (i : ℕ) := Key (m i) × Word (m i)

private theorem cast_view_key (m : ℕ → ℕ) (t : ∀ j, View m j) {a b : ℕ} (e : a = b) :
    cast (congrArg (fun j => Key (m j)) e) (t a).1 = (t b).1 := by
  cases e
  rfl

/-- The chronological forward schedule retains exactly the same hidden
Fourier indices as the closed finite table used by native pad replay. -/
theorem physicalRawOuterMaskTail_eq_equiv (m : ℕ → ℕ) (t : ∀ j, View m j) (k h : ℕ) :
    physicalRawOuterMaskTail m t k h = futureUseMasksEquiv m k h (fun i => (t (k+i)).1) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k + (i.succ : ℕ) = (k+1) + (i : ℕ) := by
      simp only [Fin.val_succ]
      omega
    let next (i : Fin h) := cast (congrArg (fun j => Key (m j)) (e i)) (t (k+i.succ)).1
    have hNext : next = fun i : Fin h => (t ((k+1)+i)).1 := funext fun i => cast_view_key m t (e i)
    change ((t k).1,physicalRawOuterMaskTail m t (k+1) h) =
      ((t k).1,futureUseMasksEquiv m (k+1) h next)
    rw [hNext,ih]

end QSampVerif.CCZInjection
