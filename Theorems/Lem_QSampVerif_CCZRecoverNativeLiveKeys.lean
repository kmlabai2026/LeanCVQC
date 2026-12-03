import Theorems.Lem_QSampVerif_CCZNativeUseKeyRestriction

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev GroupPad (v : ℕ) (g : NativeUseGroup) := GroupWord v g × GroupWord v g
private abbrev PacketPad (v : ℕ) := Report v × Report v

private noncomputable def singleUseGroupedPads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    OriginalUsePads v ≃ (Fin 3 → PacketPad v) ×
      (∀ g : NativeUseGroup, GroupPad v g) × UseDiscardedPads (PacketPad v) :=
  (originalUsePadEquiv split tr π b.1 b.2.1 b.2.2).trans
    ((Equiv.refl _).prodCongr (((useConsumedMeasurementBasis v).trans (packNativeUseGroupPads v)).prodCongr
      (Equiv.refl _)))

/-- The current stage has access to its future masked packets together with
the terminal retained and discarded key tables. -/
abbrev NativeRemainingPads (v : ℕ) (g : NativeUseGroup) :=
  (Fin 3 → PacketPad v) ×
    (∀ j : {j : NativeUseGroup // g.ordinal ≤ j.ordinal}, GroupPad v j.1) ×
    UseDiscardedPads (PacketPad v)

noncomputable def nativeRemainingPads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p : OriginalUsePads v) : NativeRemainingPads v g :=
  let a := singleUseGroupedPads split tr π b p
  (a.1,fun j => a.2.1 j.1,a.2.2)

private noncomputable def completeNativeRemainingPads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p : NativeRemainingPads v g) : OriginalUsePads v :=
  (singleUseGroupedPads split tr π b).symm
    (p.1,(fun j => if h : g.ordinal ≤ j.ordinal then p.2.1 ⟨j,h⟩ else (0,0)),p.2.2)

/-- A concrete construction of the public-frame-dependent live-key operator
parameters from the independent remaining key coordinates alone. -/
noncomputable def recoverNativeLiveKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p : NativeRemainingPads v g) :
    {s : UsePadSlot // s ∉ nativeUseRetiredSlots tr g} → Pad (Positions v) :=
  fun s => nativeUsePreGroupKeys split tr π b (originalNativeUseKeys
      (completeNativeRemainingPads split tr π b g p)) g s.1

/-- The live key recovered from the remaining coordinates is the genuine
key at that stage of the original verifier trajectory. -/
theorem recoverNativeLiveKeys_original {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (p : OriginalUsePads v) (s : {s : UsePadSlot // s ∉ nativeUseRetiredSlots tr g}) :
    recoverNativeLiveKeys split tr π b g (nativeRemainingPads split tr π b g p) s =
      nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) g s.1 := by
  let a := singleUseGroupedPads split tr π b p
  let fill (j : NativeUseGroup) : GroupPad v j :=
    if g.ordinal ≤ j.ordinal then a.2.1 j else (0,0)
  let q := (singleUseGroupedPads split tr π b).symm (a.1,fill,a.2.2)
  have hQ : singleUseGroupedPads split tr π b q = (a.1,fill,a.2.2) :=
    (singleUseGroupedPads split tr π b).apply_symm_apply _
  change nativeUsePreGroupKeys split tr π b (originalNativeUseKeys q) g s.1 = _
  apply nativeUsePreGroupKeys_eqOn_remaining_words split tr π b g q p
  · have he := congrArg Prod.fst hQ
    exact he
  · have he := congrArg (fun k => k.2.2) hQ
    exact he
  · intro j hj
    have h := congrFun (congrArg (fun k => k.2.1) hQ) j
    exact h.trans (if_pos hj)
  · exact s.2

end QSampVerif.CCZInjection
