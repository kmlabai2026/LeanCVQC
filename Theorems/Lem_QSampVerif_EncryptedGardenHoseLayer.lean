import Theorems.Lem_QSampVerif_ParallelEncryptedBell
import Theorems.Lem_QSampVerif_GardenHoseRouting

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Identify the two bundles with the chosen physical arrangement of their wire positions. -/
def trackWordEquiv {n m : ℕ} (e : Fin n ≃ Bool × Fin m) :
    Tracks (Fin m) ≃ BinaryWord (Fin n) where
  toFun w i := if (e i).1 then w.2 (e i).2 else w.1 (e i).2
  invFun w := (fun i => w (e.symm (false, i)), fun i => w (e.symm (true, i)))
  left_inv w := by
    apply Prod.ext <;> funext i <;> simp
  right_inv w := by
    funext i
    have h := e.symm_apply_apply i
    rcases he : e i with ⟨b, j⟩
    rw [he] at h
    cases b <;> simp [he, h]

/-- Label the two tracks with Boolean wire indices for the multi-pair Bell operation. -/
def trackBitsEquiv {n m : ℕ} (e : Fin n ≃ Bool × Fin m) : Tracks (Fin m) ≃ (Fin n → Bool) :=
  (trackWordEquiv e).trans (bitsEquiv n)

private theorem trackWordEquiv_apply {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a : Tracks (Fin m)) (i : Fin n) :
    trackWordEquiv e a i = if (e i).1 then a.2 (e i).2 else a.1 (e i).2 := rfl

private theorem bits_add (a b : ZMod 2) : decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  decide +revert

private theorem trackBitsEquiv_add {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) (i : Fin n) :
    trackBitsEquiv e (addTracks a b) i = xor (trackBitsEquiv e a i) (trackBitsEquiv e b i) := by
  unfold trackBitsEquiv
  simp only [Equiv.trans_apply, bitsEquiv_apply, bitsOfZMod, trackWordEquiv_apply]
  by_cases h : (e i).1 = true
  · simp only [if_pos h, addTracks, Pi.add_apply]
    exact bits_add (a.2 (e i).2) (b.2 (e i).2)
  · simp only [if_neg h, addTracks, Pi.add_apply]
    exact bits_add (a.1 (e i).2) (b.1 (e i).2)

private theorem sign_sum_eq_prod {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    sign (∑ i ∈ s, a i) = ∏ i ∈ s, sign (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t h ht => simp [Finset.sum_insert, Finset.prod_insert, h, sign_add, ht]

private theorem trackWordEquiv_dot {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) :
    (∑ i : Fin n, trackWordEquiv e a i * trackWordEquiv e b i) = trackDot a b := by
  simp only [trackWordEquiv_apply]
  rw [Equiv.sum_comp e (fun j => (if j.1 then a.2 j.2 else a.1 j.2) *
    (if j.1 then b.2 j.2 else b.1 j.2))]
  simp [Fintype.sum_prod_type, trackDot, dotProduct, add_comm]

private theorem track_hadamard_product {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (x a : Tracks (Fin m)) :
    (∏ i : Fin n, hadamard (trackBitsEquiv e x i) (trackBitsEquiv e a i)) =
      plusTrapScale (Fin m) ^ 2 * sign (trackDot x a) := by
  have hh (u v : ZMod 2) : hadamard (decide (u = 1)) (decide (v = 1)) =
      (↑(Real.sqrt 2) : ℂ)⁻¹ * sign (u * v) := by
    have h (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
    rcases h u with rfl | rfl <;> rcases h v with rfl | rfl <;>
      simp [hadamard]
  change (∏ i : Fin n, hadamard (decide (trackWordEquiv e x i = 1))
    (decide (trackWordEquiv e a i = 1))) = _
  simp only [hh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← sign_sum_eq_prod, trackWordEquiv_dot, plusTrapScale, ← pow_mul]
  have he := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at he
  rw [he, Nat.mul_comm]

private theorem logicalBellPairs_sum_controls {Ref : Type*} (n : ℕ)
    (ψ : (Fin n → BellLabel) → Ref → ℂ) (b : Fin n → BellLabel) (r : Ref) :
    logicalBellPairs n ψ b r =
      ∑ a : Fin n → Bool, (∏ i, hadamard (b i).1 (a i)) *
        ψ (fun i => (a i, xor (a i) (b i).2)) r := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)
  unfold logicalBellPairs
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have h (g : Fin n → Bool) :
      (∏ i, logicalBellKernel (b i) (a i, g i)) =
        if g = (fun i => xor (a i) (b i).2) then ∏ i, hadamard (b i).1 (a i) else 0 := by
    by_cases he : g = (fun i => xor (a i) (b i).2)
    · subst g
      simp [logicalBellKernel]
    · rw [if_neg he]
      have hn : ∃ i, g i ≠ xor (a i) (b i).2 := by
        simpa only [funext_iff, not_forall] using he
      obtain ⟨i, hi⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  change (∑ g : Fin n → Bool, (∏ i, logicalBellKernel (b i) (a i, g i)) *
    ψ (fun i => (a i, g i)) r) = _
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The logical joint input to the Bell measurements has the paper's independent
routed EPR resource on the first and second endpoints. Its second endpoints survive
as part of the reference. -/
noncomputable def layerInputs {Ref : Type*} {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (R : Matrix (Tracks (Fin m)) (Tracks (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (labels : Fin n → BellLabel)
    (or : Tracks (Fin m) × Ref) : ℂ :=
  ψ ((trackBitsEquiv e).symm (fun i => (labels i).1)) or.2 *
    R or.1 ((trackBitsEquiv e).symm (fun i => (labels i).2))

/-- Convert the reported X and Z bits into the two track labels of the gadget circuit. -/
def layerReports {n m : ℕ} (e : Fin n ≃ Bool × Fin m) (b : Fin n → BellLabel) :
    BellReports (Fin m) :=
  ((trackBitsEquiv e).symm (fun i => (b i).1), (trackBitsEquiv e).symm (fun i => (b i).2))

/-- The abstract ideal branch from the checked physical Bell instrument is exactly the
garden-hose layer's bundled resource contraction. -/
theorem logicalBellPairs_layerInputs {Ref : Type*} {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (R : Matrix (Tracks (Fin m)) (Tracks (Fin m)) ℂ) (ψ : Tracks (Fin m) → Ref → ℂ)
    (b : Fin n → BellLabel) (out : Tracks (Fin m)) (r : Ref) :
    logicalBellPairs n (layerInputs e R ψ) b (out, r) =
      measureLayer R (layerReports e b) ψ out r := by
  rw [logicalBellPairs_sum_controls, ← Equiv.sum_comp (trackBitsEquiv e)]
  unfold measureLayer layerInputs
  simp only [Finset.mul_sum, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro a _
  let reports := layerReports e b
  have hx (i : Fin n) : (b i).1 = trackBitsEquiv e reports.1 i := by
    exact (congrFun ((trackBitsEquiv e).apply_symm_apply (fun j => (b j).1)) i).symm
  have hz (i : Fin n) : (b i).2 = trackBitsEquiv e reports.2 i := by
    exact (congrFun ((trackBitsEquiv e).apply_symm_apply (fun j => (b j).2)) i).symm
  have hmain : (trackBitsEquiv e).symm (fun i => xor (trackBitsEquiv e a i) (b i).2) =
      addTracks a reports.2 := by
    apply (trackBitsEquiv e).injective
    rw [Equiv.apply_symm_apply]
    funext i
    rw [hz, trackBitsEquiv_add]
  simp_rw [hx, track_hadamard_product, hmain]
  ring

/-- One complete routed layer, with literal encrypted Bell measurements and exact logical
gadget output after retaining decoded labels and discarding the individual physical strings. -/
theorem reportDensity_encryptedGardenHoseLayer {Ref : Type*} {n m v : ℕ}
    (e : Fin n ≃ Bool × Fin m) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (b : Fin n → BellLabel)
    (out out' : Tracks (Fin m)) (r s : Ref) :
    reportDensity (decodeBellPairs v n π p q)
      (measureRawPairs v n (encodeBellPairs v n π p q (layerInputs e (resourceLayer c E) ψ)))
      b (out, r) (out', s) =
      let φ := measureLayer (resourceLayer c E) (layerReports e b) ψ
      φ out r * star (φ out' s) := by
  rw [reportDensity_parallelEncryptedBell, logicalBellPairs_layerInputs, logicalBellPairs_layerInputs]

end QSampVerif.GardenHose
