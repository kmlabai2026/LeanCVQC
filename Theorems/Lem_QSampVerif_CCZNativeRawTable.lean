import Theorems.Lem_QSampVerif_CCZNativeRawIndependence
import Theorems.Lem_QSampVerif_CCZNativeLayerTapeMass

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev G (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private def oneBellWord (v : ℕ) : BellRecord v ≃ G v (.hadamard 0) :=
  (Equiv.funUnique (Fin 1) (BellRecord v)).symm.trans (packBellWords v 1)

/-- Record the original Hadamard, controlled and direct packets in actual
local consumed-word coordinates. -/
def nativeUseRawGroupEquiv (v : ℕ) : UseRawRecord v ≃ (∀ g : NativeUseGroup, G v g) where
  toFun raw g := match g with
    | .hadamard j => oneBellWord v (raw.1 j)
    | .controlled j => packBellWords v 8 (raw.2.1 j)
    | .direct j => useReportWord v (raw.2.2 j)
  invFun w :=
    (fun j => (oneBellWord v).symm (w (.hadamard j)),
      fun j => (packBellWords v 8).symm (w (.controlled j)),
      fun j => (useReportWord v).symm (w (.direct j)))
  left_inv raw := by
    rcases raw with ⟨h,c,d⟩
    simp only [Equiv.symm_apply_apply]
  right_inv w := by
    funext g
    cases g <;> simp only [Equiv.apply_symm_apply]

private noncomputable def localAddress : Fin (14*10) ≃ Fin 14 × NativeUseGroup :=
  (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm.trans
    ((Equiv.refl (Fin 14)).prodCongr nativeUseGroupEquiv)

private theorem address_group (k : Fin (14*10)) :
    (localAddress.symm.symm k).2 = nativeUseLayerGroup (nativeUseLayerAddress k).2 := by
  rw [Equiv.symm_symm]
  change nativeUseGroupEquiv (nativeUseLayerAddress k).2 =
    nativeUseGroupEquiv (Fin.ofNat 10 (nativeUseLayerAddress k).2.val)
  apply congrArg nativeUseGroupEquiv
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (nativeUseLayerAddress k).2.isLt).symm

private theorem rawGroup_cast (v : ℕ) (raw : UseRawRecord v) {g h : NativeUseGroup} (e : g = h) :
    cast (congrArg (G v) e) (nativeUseRawGroupEquiv v raw g) = nativeUseRawGroupEquiv v raw h := by
  cases e
  rfl

private def uncurryLocal (v : ℕ) : (Fin 14 → ∀ g : NativeUseGroup, G v g) ≃
    (∀ a : Fin 14 × NativeUseGroup, G v a.2) where
  toFun x a := x a.1 a.2
  invFun x i g := x (i,g)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The complete original raw reports are exactly the public word table
on the 140 chronological addressed physical groups. -/
noncomputable def nativeUseLayerRawTableEquiv (v : ℕ) :
    (Fin 14 → UseRawRecord v) ≃ (∀ i : Fin (14*10), W v i) :=
  (Equiv.piCongrRight (fun _ : Fin 14 => nativeUseRawGroupEquiv v)).trans
    ((uncurryLocal v).trans
      ((Equiv.piCongrLeft' (fun a : Fin 14 × NativeUseGroup => G v a.2) localAddress.symm).trans
        (Equiv.piCongrRight fun k =>
          (Equiv.cast (congrArg (G v) (address_group k))).trans (nativeUseLayerWordEquiv v k).symm)))

/-- Read the addressed native group's raw word from the chronological
layer table in that group's original local coordinates. -/
theorem nativeUseLayerRawTableEquiv_local (v : ℕ) (raw : Fin 14 → UseRawRecord v) (k : Fin (14*10)) :
    nativeUseLayerWordEquiv v k (nativeUseLayerRawTableEquiv v raw k) =
      nativeUseRawGroupEquiv v (raw (nativeUseLayerAddress k).1) (nativeUseLayerGroup (nativeUseLayerAddress k).2) := by
  let E := nativeUseLayerWordEquiv v k
  let i := (nativeUseLayerAddress k).1
  change E (E.symm (cast (congrArg (G v) (address_group k))
    (nativeUseRawGroupEquiv v (raw i) (localAddress.symm.symm k).2))) = _
  rw [E.apply_symm_apply,rawGroup_cast v (raw i) (address_group k)]

private theorem loadedNativeUseRound_raw_group {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord) (g : NativeUseGroup) :
    (loadedNativeUseRound (Out := Unit) (Ref := Ref) v split tr π g raw b 0).raw =
      nativeUseRawGroupEquiv v raw g := by
  cases g <;> rfl

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- Each raw word in the public table is the exact word of the original
loaded physical verifier, for every private permutation and refinement. -/
theorem nativeUseLayerRawTableEquiv_original (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    nativeUseLayerRawTableEquiv v raw k = nativeUseLayerOriginalRawAt v split tr π raw b k := by
  unfold nativeUseLayerOriginalRawAt
  rw [dif_pos k.isLt]
  let s := (nativeUseLayerAddress k).2
  let i := (nativeUseLayerAddress k).1
  let g := nativeUseLayerGroup s
  let R := NativeUseCutSpectators v split tr s (NativeUseLayerSpectators v split tr k Unit)
  change (nativeUseLayerWordEquiv v k).symm
      (cast (congrArg (G v) (address_group k)) (nativeUseRawGroupEquiv v (raw i) (localAddress.symm.symm k).2)) =
    (nativeUseLayerWordEquiv v k).symm
      (loadedNativeUseRound (Ref := R) (Out := Unit) v split tr π g (raw i) (b i) 0).raw
  rw [rawGroup_cast v (raw i) (address_group k)]
  exact congrArg (nativeUseLayerWordEquiv v k).symm
    (loadedNativeUseRound_raw_group (Ref := R) v split tr π (raw i) (b i) g).symm

end QSampVerif.CCZInjection
