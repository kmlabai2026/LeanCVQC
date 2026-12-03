import Theorems.Lem_QSampVerif_CCZNativeLayerHistoryMass

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Q (v k : ℕ) := W v k × W v k

/-- A complete outer tape agrees with the prescribed flip word at each
actual measured cut. The phase words stay outside the plaintext path. -/
def nativeUseLayerTapeFlipMatches (v : ℕ) (mask : ∀ j, W v j) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => True
  | k, h+1, q => q.1.1 = mask k ∧ nativeUseLayerTapeFlipMatches v mask (k+1) h q.2

private theorem flip_cast (v : ℕ) (mask : ∀ j, W v j) {j k : ℕ} (e : j = k) (q : Q v j) :
    (cast (congrArg (Q v) e) q).1 = mask k ↔ q.1 = mask j := by
  cases e
  rfl

/-- The recursively read tape and its finite physical table agree on the
flip word at every cut. -/
theorem nativeUseLayerTapeFlipMatches_equiv (v : ℕ) (mask : ∀ j, W v j)
    (k h : ℕ) (f : ∀ i : Fin h, Q v (k+i)) :
    nativeUseLayerTapeFlipMatches v mask k h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h f) ↔
      ∀ i : Fin h, (f i).1 = mask (k+i) := by
  induction h generalizing k with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ h ih =>
    let e (i : Fin h) : k + (i.succ : ℕ) = (k+1) + (i : ℕ) := by
      simp only [Fin.val_succ]
      omega
    let tail (i : Fin h) : Q v ((k+1)+i) := cast (congrArg (Q v) (e i)) (f i.succ)
    change ((f 0).1 = mask k ∧ nativeUseLayerTapeFlipMatches v mask (k+1) h
      (futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h tail)) ↔ _
    rw [ih (k+1) tail, Fin.forall_fin_succ]
    exact and_congr Iff.rfl (forall_congr' fun i => flip_cast v mask (e i) (f i.succ))

/-- Tape projection for an arbitrary finite chronology. -/
theorem nativeUseLayerTapeFlipMatches_iff_index (v : ℕ) (mask : ∀ j, W v j)
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h) :
    nativeUseLayerTapeFlipMatches v mask k h q ↔
      ∀ i : Fin h, ((futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h).symm q i).1 = mask (k+i) := by
  let E := futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h
  have hh := nativeUseLayerTapeFlipMatches_equiv v mask k h (E.symm q)
  rw [E.apply_symm_apply] at hh
  exact hh

/-- Total chronological table of flips extracted from the original
physical Fourier tape. -/
noncomputable def nativeUseLayerTapeMask (v : ℕ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) (j : ℕ) : W v j :=
  if hj : j < 14*10 then (nativeUseLayerTapeTable v q ⟨j,hj⟩).1 else 0

theorem nativeUseLayerTapeMask_matches (v : ℕ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    nativeUseLayerTapeFlipMatches v (nativeUseLayerTapeMask v q) 0 (14*10) q := by
  let E := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
  apply (nativeUseLayerTapeFlipMatches_iff_index v _ 0 (14*10) q).2
  intro i
  apply (flip_cast v (nativeUseLayerTapeMask v q) (Nat.zero_add (i : ℕ)) (E.symm q i)).1
  unfold nativeUseLayerTapeMask
  rw [dif_pos i.isLt]
  rfl

end QSampVerif.CCZInjection
