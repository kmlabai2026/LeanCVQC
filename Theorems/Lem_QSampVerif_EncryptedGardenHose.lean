import Theorems.Lem_QSampVerif_EncryptedGardenHoseLayer

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Partition the independent Bell reports between the input and output layers. -/
def splitLayerLabels {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n) :
    (Fin N → BellLabel) ≃ (Fin n → BellLabel) × (Fin n → BellLabel) :=
  (Equiv.arrowCongr e (Equiv.refl BellLabel)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) BellLabel)

private theorem splitLayerLabels_left {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n)
    (b : Fin N → BellLabel) (i : Fin n) :
    (splitLayerLabels e b).1 i = b (e.symm (.inl i)) := rfl

private theorem splitLayerLabels_right {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n)
    (b : Fin N → BellLabel) (i : Fin n) :
    (splitLayerLabels e b).2 i = b (e.symm (.inr i)) := rfl

private theorem logicalBellPairs_split {Ref : Type*} {N n : ℕ} (e : Fin N ≃ Fin n ⊕ Fin n)
    (ψ : (Fin N → BellLabel) → Ref → ℂ) (b : Fin N → BellLabel) (r : Ref) :
    logicalBellPairs N ψ b r =
      logicalBellPairs n (fun o t => logicalBellPairs n
        (fun i s => ψ ((splitLayerLabels e).symm (i, o)) s) (splitLayerLabels e b).1 t)
        (splitLayerLabels e b).2 r := by
  unfold logicalBellPairs
  rw [← Equiv.sum_comp (splitLayerLabels e).symm]
  simp only [Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro i _
  let l := (splitLayerLabels e).symm (i, o)
  have hl : splitLayerLabels e l = (i, o) := (splitLayerLabels e).apply_symm_apply (i, o)
  have hprod : (∏ j, logicalBellKernel (b j) (l j)) =
      (∏ j, logicalBellKernel ((splitLayerLabels e b).1 j) (i j)) *
        (∏ j, logicalBellKernel ((splitLayerLabels e b).2 j) (o j)) := by
    rw [← Equiv.prod_comp e.symm (fun j => logicalBellKernel (b j) (l j)),
      Fintype.prod_sum_type]
    simp only [← splitLayerLabels_left e b, ← splitLayerLabels_left e l,
      ← splitLayerLabels_right e b, ← splitLayerLabels_right e l, hl]
  change (∏ j, logicalBellKernel (b j) (l j)) * ψ l r =
    (∏ j, logicalBellKernel ((splitLayerLabels e b).2 j) (o j)) *
      ((∏ j, logicalBellKernel ((splitLayerLabels e b).1 j) (i j)) * ψ l r)
  rw [hprod]
  ring

/-- Identify the input controls from the ordered logical amplitudes. -/
def controls {n m : ℕ} (e : Fin n ≃ Bool × Fin m) (b : Fin n → BellLabel) : Tracks (Fin m) :=
  (trackBitsEquiv e).symm (fun i => (b i).1)

/-- Identify the first EPR endpoints from the ordered logical amplitudes. -/
def endpoints {n m : ℕ} (e : Fin n ≃ Bool × Fin m) (b : Fin n → BellLabel) : Tracks (Fin m) :=
  (trackBitsEquiv e).symm (fun i => (b i).2)

/-- The joint logical input and selected garden-hose resource. The first-layer output
halves are the data controls for the second-layer Bell measurements. -/
noncomputable def gadgetInputs {Ref : Type*} {N n m : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tracks : Fin n ≃ Bool × Fin m)
    (c : Bool) (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (labels : Fin N → BellLabel)
    (r : Tracks (Fin m) × Ref) : ℂ :=
  let i := (splitLayerLabels split labels).1
  let o := (splitLayerLabels split labels).2
  layerInputs tracks (resourceLayer c E) ψ i (controls tracks o, r.2) *
    resourceLayer c 1 r.1 (endpoints tracks o)

/-- Consume both EPR layers of the selected logical gadget. -/
theorem logicalBellPairs_gadgetInputs {Ref : Type*} {N n m : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tracks : Fin n ≃ Bool × Fin m)
    (c : Bool) (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (b : Fin N → BellLabel)
    (out : Tracks (Fin m)) (r : Ref) :
    logicalBellPairs N (gadgetInputs split tracks c E ψ) b (out, r) =
      measureGadget c E (layerReports tracks (splitLayerLabels split b).1)
        (layerReports tracks (splitLayerLabels split b).2) ψ out r := by
  rw [logicalBellPairs_split split]
  have h (l : Fin n → BellLabel) (r : Tracks (Fin m) × Ref) :
      logicalBellPairs n (fun i s => gadgetInputs split tracks c E ψ
        ((splitLayerLabels split).symm (i, l)) s) (splitLayerLabels split b).1 r =
      layerInputs tracks (resourceLayer c 1)
        (measureLayer (resourceLayer c E) (layerReports tracks (splitLayerLabels split b).1) ψ)
        l r := by
    unfold gadgetInputs
    simp only [Equiv.apply_symm_apply]
    have hh : logicalBellPairs n
        (fun i s => layerInputs tracks (resourceLayer c E) ψ i (controls tracks l, s.2) *
          resourceLayer c 1 s.1 (endpoints tracks l)) (splitLayerLabels split b).1 r =
        logicalBellPairs n (layerInputs tracks (resourceLayer c E) ψ)
          (splitLayerLabels split b).1 (controls tracks l, r.2) *
          resourceLayer c 1 r.1 (endpoints tracks l) := by
      simp only [logicalBellPairs, Finset.sum_mul, mul_assoc]
    rw [hh, logicalBellPairs_layerInputs]
    rfl
  have he : (fun l (r : Tracks (Fin m) × Ref) =>
      logicalBellPairs n (fun i s => gadgetInputs split tracks c E ψ
        ((splitLayerLabels split).symm (i, l)) s) (splitLayerLabels split b).1 r) =
      layerInputs tracks (resourceLayer c 1)
        (measureLayer (resourceLayer c E) (layerReports tracks (splitLayerLabels split b).1) ψ) := by
    funext l r
    exact h l r
  rw [he, logicalBellPairs_layerInputs]
  rfl

/-- Tensor-product encoding of the output endpoint blocks, in terms of their independent
single-block basis encoders. -/
noncomputable def outputKernel {n m : ℕ} (tracks : Fin n ≃ Bool × Fin m)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (z : Tracks (Fin m)) (raw : Fin n → Report v) : ℂ :=
  ∏ j, encrypt π (k j) (encodeWithTraps v (fun b (_ : Unit) =>
    if b = trackBitsEquiv tracks z j then 1 else 0)) (raw j) ()

/-- Apply the physical output encoder to a two-track amplitude. -/
noncomputable def encodeTracks {Ref : Type*} {n m : ℕ} (tracks : Fin n ≃ Bool × Fin m)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (ψ : Tracks (Fin m) → Ref → ℂ) (raw : Fin n → Report v) (r : Ref) : ℂ :=
  ∑ z : Tracks (Fin m), outputKernel tracks v π k z raw * ψ z r

private theorem logicalBellPairs_encodeTracks {Ref : Type*} {N n m v : ℕ}
    (tracks : Fin n ≃ Bool × Fin m) (π : Equiv.Perm (Positions v))
    (k : Fin n → Pad (Positions v)) (ψ : (Fin N → BellLabel) → Tracks (Fin m) → Ref → ℂ)
    (b : Fin N → BellLabel) (raw : Fin n → Report v) (r : Ref) :
    logicalBellPairs N (fun u (rr : (Fin n → Report v) × Ref) =>
      encodeTracks tracks v π k (ψ u) rr.1 rr.2) b (raw, r) =
      encodeTracks tracks v π k (fun z t => logicalBellPairs N (fun u s => ψ u z s) b t) raw r := by
  simp only [logicalBellPairs, encodeTracks, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Honest encrypted consumption of the entire selected garden-hose gadget. All physical
Bell checks are grouped by decoded reports, and the surviving output is exactly the
encrypted output of the two-layer logical gadget under its original physical endpoint keys. -/
theorem reportDensity_encryptedGardenHose {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tracks : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : Tracks (Fin m) → Ref → ℂ) (b : Fin N → BellLabel)
    (raw raw' : Fin n → Report v) (r s : Ref) :
    reportDensity (decodeBellPairs v N π p q)
      (measureRawPairs v N (encodeBellPairs v N π p q (fun u (rr : (Fin n → Report v) × Ref) =>
        encodeTracks tracks v π k (fun z t => gadgetInputs split tracks c E ψ u (z, t)) rr.1 rr.2)))
      b (raw, r) (raw', s) =
      let φ := measureGadget c E (layerReports tracks (splitLayerLabels split b).1)
        (layerReports tracks (splitLayerLabels split b).2) ψ
      encodeTracks tracks v π k φ raw r * star (encodeTracks tracks v π k φ raw' s) := by
  rw [reportDensity_parallelEncryptedBell, logicalBellPairs_encodeTracks,
    logicalBellPairs_encodeTracks]
  have he : (fun z (t : Ref) => logicalBellPairs N
      (fun u s => gadgetInputs split tracks c E ψ u (z, s)) b t) =
      measureGadget c E (layerReports tracks (splitLayerLabels split b).1)
        (layerReports tracks (splitLayerLabels split b).2) ψ := by
    funext z t
    exact logicalBellPairs_gadgetInputs split tracks c E ψ b z t
  rw [he]

end QSampVerif.GardenHose
