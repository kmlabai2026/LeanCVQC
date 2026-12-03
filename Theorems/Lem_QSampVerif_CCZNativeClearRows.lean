import Theorems.Lem_QSampVerif_CCZNativeUseLayerLayout

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev PacketWidth (v : ℕ) := 3 * 7 ^ v
private abbrev BellWord (v n : ℕ) := Fin (n * (PacketWidth v + PacketWidth v)) → ZMod 2
private abbrev GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Convert the physical positions in a single raw word to the unpadded trap
ordering used by the exact under-pad X/Z measurement. -/
def directClearWordEquiv (v : ℕ) (π : Equiv.Perm (Positions v)) :
    Equiv.Perm (Fin (PacketWidth v) → ZMod 2) :=
  (useReportWord v).symm.trans <|
    (Equiv.arrowCongr π.symm (Equiv.refl _)).trans (useReportWord v)

theorem directClearWordEquiv_unpack (v : ℕ) (π : Equiv.Perm (Positions v))
    (w : Fin (PacketWidth v) → ZMod 2) :
    (useReportWord v).symm (directClearWordEquiv v π w) = (useReportWord v).symm w ∘ π := by
  unfold directClearWordEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Apply the same secret position permutation to both original words of
every Bell record, preserving the literal pair and X/Z bit order. -/
def bellClearWordEquiv (v n : ℕ) (π : Equiv.Perm (Positions v)) :
    Equiv.Perm (BellWord v n) :=
  (packBellWords v n).symm.trans <|
    (Equiv.piCongrRight fun _ : Fin n =>
      (Equiv.arrowCongr π.symm (Equiv.refl _)).prodCongr
        (Equiv.arrowCongr π.symm (Equiv.refl _))).trans (packBellWords v n)

theorem bellClearWordEquiv_unpack (v n : ℕ) (π : Equiv.Perm (Positions v))
    (w : BellWord v n) (j : Fin n) :
    (packBellWords v n).symm (bellClearWordEquiv v n π w) j =
      (((packBellWords v n).symm w j).1 ∘ π, ((packBellWords v n).symm w j).2 ∘ π) := by
  unfold bellClearWordEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem preparePhysicalDirectRead_clear_rows {A C : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) :
    preparePhysicalDirectRead v basis π P =
      (preparePhysicalDirectRead v basis (Equiv.refl _) P).submatrix
        ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id := by
  ext ⟨w,a⟩ c
  simp only [preparePhysicalDirectRead, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id_eq, Function.comp_id, directClearWordEquiv_unpack]

theorem preparePhysicalBellRead_clear_rows {A C : Type*} [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) :
    preparePhysicalBellRead v n π P =
      (preparePhysicalBellRead v n (Equiv.refl _) P).submatrix
        ((bellClearWordEquiv v n π).prodCongr (Equiv.refl _)) id := by
  ext ⟨w,a⟩ c
  simp only [preparePhysicalBellRead, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id_eq, Function.comp_id, bellClearWordEquiv_unpack]

/-- The clear-word map at each of the ten chronological cuts, shared by all
fourteen invocations. -/
def nativeUseGroupClearWordEquiv (v : ℕ) (π : Equiv.Perm (Positions v))
    (g : NativeUseGroup) : Equiv.Perm (GWord v g) :=
  match g with
  | .hadamard _ => bellClearWordEquiv v 1 π
  | .controlled _ => bellClearWordEquiv v 8 π
  | .direct _ => directClearWordEquiv v π

/-- The under-pad preparation is the physical preparation with the measured bit
ordering changed by the actual trap permutation. Survivors use clear order. -/
noncomputable def nativeUsePlacedClearPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    Matrix (GWord v (nativeUseLayerGroup s) × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  (nativeUsePlacedPrepare v split tr s).submatrix
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id

/-- The clear row change does not move a surviving ciphertext coordinate or
modify any prelude CNOT, loading, address, or auxiliary endpoint. -/
theorem nativeUsePlacedClearPrepare_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (w : GWord v (nativeUseLayerGroup s)) (x : NativeUseRegister v split tr s.succ Ref) :
    (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (w,x) =
      (nativeUsePlacedPrepare v split tr s *ᵥ ψ)
        (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s) w,x) :=
  rfl

/-- The literal global register placement of the clear cut. The raw word
and addressed invocation have the same types as the actual prepared cut. -/
noncomputable def nativeUseLayerClearPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin (14*10)) :
    Matrix (GWord v (nativeUseLayerGroup k) × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ := by
  let s := (nativeUseLayerAddress k).2
  letI : Fintype (NativeUseLayerSpectators v split tr k Ref) := by
    unfold NativeUseLayerSpectators
    infer_instance
  exact (nativeUsePlacedClearPrepare (Ref := NativeUseLayerSpectators v split tr k Ref)
    v split tr π s).submatrix
      ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerOutputEquiv v split tr Ref k))
      (nativeUseLayerInputEquiv v split tr Ref k)

end QSampVerif.CCZInjection
