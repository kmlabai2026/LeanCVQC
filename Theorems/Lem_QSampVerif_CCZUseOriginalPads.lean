import Theorems.Lem_QSampVerif_CCZUseKeyTrajectory

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose PauliBinary
open scoped Classical Matrix

/-- Physical pads consumed by a controlled-gate invocation that never become live
data keys. The lower inputs are the two prepared zero packets. -/
@[ext] structure ControlledUseAuxiliaryPads (K : Type*) where
  lowerInput : Fin 2 → K
  firstLeft : Fin 4 → K
  firstRight : Fin 4 → K
  secondLeft : Fin 4 → K
  deriving Fintype

/-- The first endpoints of the four H pairs and all controlled-gate auxiliary pads. -/
abbrev UseAuxiliaryPads (K : Type*) := (Fin 4 → K) × (Fin 3 → ControlledUseAuxiliaryPads K)

/-- The 59 original physical pads consumed by the four H, three controlled CNOT,
and three direct measurement calls, indexed in each prescribed readout order. -/
abbrev UseConsumedPads (K : Type*) :=
  (Fin 4 → K × K) × (Fin 3 → Fin 8 → K × K) × (Fin 3 → K)

private instance {K : Type*} [Fintype K] : Fintype (UseConsumedPads K) :=
  inferInstanceAs (Fintype ((Fin 4 → K × K) × (Fin 3 → Fin 8 → K × K) × (Fin 3 → K)))

abbrev UseParkedSlot := Fin 3 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))
abbrev UseDiscardedPads (K : Type*) := Fin 3 → Fin 2 → K

private def arrangeUseConsumed {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (p : (UseParkedSlot → K) × UseAuxiliaryPads K) :
    UseConsumedPads K × UseDiscardedPads K :=
  let h (g : Fin 4) := (p.1 (.inr (.inl g)), p.2.1 g)
  let c (g : Fin 3) (j : Fin 8) := match split j with
    | .inl k => (if (tr k).1 then (p.2.2 g).lowerInput (tr k).2 else p.1 (.inr (.inr (g,k))),
        (p.2.2 g).firstLeft k)
    | .inr k => ((p.2.2 g).firstRight k, (p.2.2 g).secondLeft k)
  ((h,c,fun j => p.1 (.inl j.rev)), fun g i => p.1 (.inr (.inr (g,tr.symm (true,i)))))

private def recoverUseConsumed {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (p : UseConsumedPads K × UseDiscardedPads K) :
    (UseParkedSlot → K) × UseAuxiliaryPads K :=
  let park (s : UseParkedSlot) := match s with
    | .inl j => p.1.2.2 j.rev
    | .inr (.inl g) => (p.1.1 g).1
    | .inr (.inr (g,k)) =>
      if (tr k).1 then p.2 g (tr k).2 else (p.1.2.1 g (split.symm (.inl k))).1
  (park, fun g => (p.1.1 g).2, fun g =>
    { lowerInput := fun i => (p.1.2.1 g (split.symm (.inl (tr.symm (true,i))))).1
      firstLeft := fun j => (p.1.2.1 g (split.symm (.inl j))).2
      firstRight := fun j => (p.1.2.1 g (split.symm (.inr j))).1
      secondLeft := fun j => (p.1.2.1 g (split.symm (.inr j))).2 })

/-- Reorder the original parked and auxiliary pads into the actual measurement
sequence plus the separately discarded lower-track output pads. -/
def useConsumedPadEquiv {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    ((UseParkedSlot → K) × UseAuxiliaryPads K) ≃ UseConsumedPads K × UseDiscardedPads K where
  toFun := arrangeUseConsumed split tr
  invFun := recoverUseConsumed split tr
  left_inv p := by
    apply Prod.ext
    · funext s
      rcases s with j | (k | ⟨g,k⟩)
      · simp [arrangeUseConsumed, recoverUseConsumed, Fin.rev_rev]
      · rfl
      · have aux (h : (tr k).1 = true) : tr.symm (true,(tr k).2) = k := by
          apply tr.injective
          simp [← h]
        cases he : (tr k).1 <;> simp [arrangeUseConsumed, recoverUseConsumed, he, aux]
    · apply Prod.ext
      · rfl
      · funext g
        apply ControlledUseAuxiliaryPads.ext <;> funext j <;>
          simp [arrangeUseConsumed, recoverUseConsumed]
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext g j
          cases he : split j with
          | inl k =>
            have aux (h : (tr k).1 = true) : tr.symm (true,(tr k).2) = k := by
              apply tr.injective
              simp [← h]
            have hf : split.symm (.inl k) = j := by simp [← he]
            cases hh : (tr k).1 <;>
              simp [arrangeUseConsumed, recoverUseConsumed, he, aux, hf, hh]
          | inr k =>
            have hf : split.symm (.inr k) = j := by simp [← he]
            simp [arrangeUseConsumed, recoverUseConsumed, he, hf]
        · funext j
          simp [arrangeUseConsumed, recoverUseConsumed, Fin.rev_rev]
    · funext g j
      simp [arrangeUseConsumed, recoverUseConsumed]

/-- The original physical input and fresh-pad table for one invocation. -/
abbrev OriginalUsePads (v : ℕ) :=
  (UsePadSlot → Report v × Report v) × UseAuxiliaryPads (Report v × Report v)

/-- At a fixed use report, the original pads bijectively yield the surviving data
pads, the complete ordered measured-pad table, and the independent discarded pads. -/
noncomputable def originalUsePadEquiv {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) :
    OriginalUsePads v ≃
      (Fin 3 → Report v × Report v) ×
        UseConsumedPads (Report v × Report v) × UseDiscardedPads (Report v × Report v) :=
  ((useKeyTables split tr π h c t).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (useConsumedPadEquiv split tr)))

private def splitUsePadFamilies {I L C D : Type*} :
    (I → L × C × D) ≃ (I → L) × (I → C) × (I → D) where
  toFun x := (fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2)
  invFun x i := (x.1 i, x.2.1 i, x.2.2 i)
  left_inv x := funext fun i => Prod.ext rfl (Prod.eta (x i).2)
  right_inv _ := rfl

/-- Simultaneously reindex the independent original pad variables for all fourteen
uses, keeping the same raw selectors and each matched decoded record. -/
noncomputable def originalUseLayerPadEquiv {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 14 → Fin 4 → BellLabel) (c : Fin 14 → Fin 3 → Fin 8 → BellLabel)
    (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
        (Fin 14 → UseConsumedPads (Report v × Report v)) ×
        (Fin 14 → UseDiscardedPads (Report v × Report v)) :=
  (Equiv.piCongrRight fun i => originalUsePadEquiv split tr π (h i) (c i) (t i)).trans splitUsePadFamilies

/-- Reindex the full original pad sum without changing its dependence on the raw report
or the untouched reference. Every consumed pad is now at its exact H, CNOT or direct
readout coordinate. The surviving and discarded pad families are independent. -/
theorem sum_originalUseLayerPads {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseConsumedPads (Report v × Report v)) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) → T) :
    (∑ p : Fin 14 → OriginalUsePads v,
      let a := originalUseLayerPadEquiv split tr π h c t p
      F a.1 a.2.1 a.2.2) = ∑ live, ∑ consumed, ∑ discarded, F live consumed discarded := by
  rw [Equiv.sum_comp (originalUseLayerPadEquiv split tr π h c t) (fun a => F a.1 a.2.1 a.2.2)]
  simp only [Fintype.sum_prod_type]

private abbrev PhysicalPadComponents (v : ℕ) := Report v × Report v

/-- Change key coordinates to the measurement basis. For an X read, the Z
mask becomes the raw-record flip and the X mask remains its phase coordinate. -/
def useBasisPad (v : ℕ) (basis : MeasurementBasis) : Equiv.Perm (PhysicalPadComponents v) :=
  match basis with
  | .x => Equiv.prodComm _ _
  | .z => Equiv.refl _

theorem useBasisPad_flip (v : ℕ) (basis : MeasurementBasis) (p : PhysicalPadComponents v) :
    (useBasisPad v basis p).1 = basis.flipMask (padComponents (Positions v) p) := by
  cases basis <;> rfl

/-- Moving the original physical pad through its chosen measurement basis gives
the oriented pad on the unpadded amplitude and only a unit sign. This also holds
for each slice of an arbitrary entangled reference. -/
theorem useBasisPad_amplitude {Ref : Type*} (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (p : PhysicalPadComponents v)
    (ψ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    basis.amplitude (encrypt π (padComponents (Positions v) p) ψ) raw r =
      PauliBinary.sign (if basis = .x then p.1 ⬝ᵥ p.2 else 0) *
        encrypt π (padComponents (Positions v) (useBasisPad v basis p)) (basis.amplitude ψ) raw r := by
  cases basis
  · simp [MeasurementBasis.amplitude, useBasisPad]
  · simp only [MeasurementBasis.amplitude, fourier_encrypt, useBasisPad, rawXIndex, encrypt,
      rawZIndex, if_true, Equiv.prodComm_apply, padComponents, Equiv.coe_fn_mk]
    have h (a : ZMod 2) : a + a = 0 := (by decide : ∀ z : ZMod 2, z + z = 0) a
    have he : p.1 ⬝ᵥ p.2 + p.1 ⬝ᵥ (raw + p.2) = raw ⬝ᵥ p.1 := by
      rw [dotProduct_add, dotProduct_comm p.1 raw, add_left_comm, h, add_zero]
    rw [← mul_assoc, ← sign_add]
    change _ = PauliBinary.sign (p.1 ⬝ᵥ p.2 + p.1 ⬝ᵥ (raw + p.2)) *
      fourier ψ ((raw + p.2) ∘ π) r
    rw [he]

/-- First propagate both pads through the prescribed Bell CNOT, then put the
control's readout in the X basis and the target's readout in the Z basis. -/
def useBellMeasuredPad (v : ℕ) : Equiv.Perm (PhysicalPadComponents v × PhysicalPadComponents v) :=
  let P := (padComponents (Positions v)).prodCongr (padComponents (Positions v))
  (P.trans ((cnotPadEquiv (Positions v)).trans P.symm)).trans
    ((useBasisPad v .x).prodCongr (useBasisPad v .z))

theorem useBellMeasuredPad_flips (v : ℕ) (p q : PhysicalPadComponents v) :
    let updated := cnotPadUpdate (padComponents (Positions v) p) (padComponents (Positions v) q)
    (useBellMeasuredPad v (p,q)).1.1 = updated.1.z ∧
      (useBellMeasuredPad v (p,q)).2.1 = updated.2.x := by
  exact ⟨rfl,rfl⟩

/-- The exact affine change from the original consumed pad table to the basis
coordinates needed by the twirl. The direct readouts are in X/Z/Z order. -/
def useConsumedMeasurementBasis (v : ℕ) : Equiv.Perm (UseConsumedPads (PhysicalPadComponents v)) :=
  (Equiv.piCongrRight fun _ : Fin 4 => useBellMeasuredPad v).prodCongr
    ((Equiv.piCongrRight fun _ : Fin 3 =>
      Equiv.piCongrRight fun _ : Fin 8 => useBellMeasuredPad v).prodCongr
      (Equiv.piCongrRight fun j : Fin 3 => useBasisPad v (if j = 0 then .x else .z)))

/-- A stage-by-stage change of basis on all consumed pads leaves the exact
global original pad sum unchanged. -/
theorem sum_useConsumedMeasurementBasis {v : ℕ} {T : Type*} [AddCommMonoid T]
    (F : (Fin 14 → UseConsumedPads (PhysicalPadComponents v)) → T) :
    (∑ p : Fin 14 → UseConsumedPads (PhysicalPadComponents v),
      F (fun i => useConsumedMeasurementBasis v (p i))) = ∑ p, F p :=
  Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin 14 => useConsumedMeasurementBasis v) F

/-- The original key sum also gives the joint product of consumed keys in their
measurement bases, with the live and discarded output keys held fixed. -/
theorem sum_originalUseLayerMeasuredPads {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → PhysicalPadComponents v) →
      (Fin 14 → UseConsumedPads (PhysicalPadComponents v)) →
      (Fin 14 → UseDiscardedPads (PhysicalPadComponents v)) → T) :
    (∑ p : Fin 14 → OriginalUsePads v,
      let a := originalUseLayerPadEquiv split tr π h c t p
      F a.1 (fun i => useConsumedMeasurementBasis v (a.2.1 i)) a.2.2) =
    ∑ live, ∑ consumed, ∑ discarded, F live consumed discarded := by
  let G live (consumed : Fin 14 → UseConsumedPads (PhysicalPadComponents v)) discarded :=
    F live (fun i => useConsumedMeasurementBasis v (consumed i)) discarded
  refine (sum_originalUseLayerPads split tr π h c t G).trans ?_
  apply Finset.sum_congr rfl
  intro live _
  exact sum_useConsumedMeasurementBasis (fun consumed => ∑ discarded, F live consumed discarded)

/-- The normalized average over original keys is exactly the product average
over the final live, chronological measured, and discarded key families. -/
theorem average_originalUseLayerPads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → PhysicalPadComponents v) →
      (Fin 14 → UseConsumedPads (PhysicalPadComponents v)) →
      (Fin 14 → UseDiscardedPads (PhysicalPadComponents v)) → ℂ) :
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ *
      (∑ p : Fin 14 → OriginalUsePads v,
        let a := originalUseLayerPadEquiv split tr π h c t p
        F a.1 a.2.1 a.2.2) =
    (Fintype.card (Fin 14 → Fin 3 → PhysicalPadComponents v) : ℂ)⁻¹ *
      (Fintype.card (Fin 14 → UseConsumedPads (PhysicalPadComponents v)) : ℂ)⁻¹ *
      (Fintype.card (Fin 14 → UseDiscardedPads (PhysicalPadComponents v)) : ℂ)⁻¹ *
      (∑ live, ∑ consumed, ∑ discarded, F live consumed discarded) := by
  rw [sum_originalUseLayerPads split tr π h c t F,
    Fintype.card_congr (originalUseLayerPadEquiv split tr π h c t)]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
  ring

end QSampVerif.CCZInjection
