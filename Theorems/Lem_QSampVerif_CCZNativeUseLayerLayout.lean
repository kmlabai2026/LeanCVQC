import Theorems.Lem_QSampVerif_CCZNativeUseLayout

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

/-- How far one injection has executed at a particular global cut boundary. -/
def nativeUseLayerStage (k : ℕ) (i : Fin 14) : Fin 11 :=
  ⟨min 10 (k - 10*i.val), Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- A complete fourteen-injection physical register. Each coordinate carries
its own unopened resources, working wires, and retired lower packets. -/
abbrev NativeUseLayerRegister (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (Ref : Type*) :=
  (∀ i : Fin 14, NativeUseRegister v split tr (nativeUseLayerStage k i) Unit) × Ref

/-- The invocation coordinate and local read index at each global raw cut. -/
def nativeUseLayerAddress (k : Fin (14*10)) : Fin 14 × Fin 10 :=
  finProdFinEquiv.symm k

private theorem nativeUseLayerAddress_eq (k : Fin (14*10)) :
    k.val = (nativeUseLayerAddress k).1.val * 10 + (nativeUseLayerAddress k).2.val := by
  have h := congrArg (fun j : Fin (14*10) => j.val) (finProdFinEquiv.apply_symm_apply k)
  change (nativeUseLayerAddress k).2.val + 10 * (nativeUseLayerAddress k).1.val = k.val at h
  omega

theorem nativeUseLayerStage_before (k : Fin (14*10)) :
    nativeUseLayerStage k (nativeUseLayerAddress k).1 = (nativeUseLayerAddress k).2.castSucc := by
  have hk := nativeUseLayerAddress_eq k
  have hs := (nativeUseLayerAddress k).2.isLt
  apply Fin.ext
  change min 10 (k.val - 10*(nativeUseLayerAddress k).1.val) = (nativeUseLayerAddress k).2.val
  omega

theorem nativeUseLayerStage_after (k : Fin (14*10)) :
    nativeUseLayerStage (k.val+1) (nativeUseLayerAddress k).1 = (nativeUseLayerAddress k).2.succ := by
  have hk := nativeUseLayerAddress_eq k
  have hs := (nativeUseLayerAddress k).2.isLt
  apply Fin.ext
  change min 10 (k.val+1 - 10*(nativeUseLayerAddress k).1.val) = (nativeUseLayerAddress k).2.val+1
  omega

/-- All unused and previously completed invocation coordinates keep their
exact physical basis at a local cut. -/
theorem nativeUseLayerStage_other (k : Fin (14*10)) (j : Fin 14) (hj : j ≠ (nativeUseLayerAddress k).1) :
    nativeUseLayerStage (k.val+1) j = nativeUseLayerStage k j := by
  have hk := nativeUseLayerAddress_eq k
  have hs := (nativeUseLayerAddress k).2.isLt
  have he : j.val ≠ (nativeUseLayerAddress k).1.val := fun h => hj (Fin.ext h)
  apply Fin.ext
  change min 10 (k.val+1 - 10*j.val) = min 10 (k.val - 10*j.val)
  omega

private noncomputable def focusCoordinateEquiv {I : Type*} [DecidableEq I]
    (A : I → Type*) (i : I) :
    (∀ j, A j) ≃ A i × (∀ j : {j : I // j ≠ i}, A j.1) where
  toFun f := (f i,fun j => f j.1)
  invFun p j := if h : j = i then h.symm ▸ p.1 else p.2 ⟨j,h⟩
  left_inv f := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      simp [j.2]

private def attachNativeReference (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (Ref : Type*) :
    NativeUseRegister v split tr s Unit × Ref ≃ NativeUseRegister v split tr s Ref where
  toFun z := (z.1.1,z.1.2.1,z.1.2.2.1,z.2)
  invFun z := ((z.1,z.2.1,z.2.2.1,()),z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev NativeUseLayerSpectators (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) (Ref : Type*) :=
  (∀ j : {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1},
    NativeUseRegister v split tr (nativeUseLayerStage k j.1) Unit) × Ref

private noncomputable def nativeUseLayerFocus (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) (k : Fin (14*10)) (n : ℕ) (s : Fin 11)
    (hs : nativeUseLayerStage n (nativeUseLayerAddress k).1 = s)
    (ho : ∀ j : {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1},
      nativeUseLayerStage n j.1 = nativeUseLayerStage k j.1) :
    NativeUseLayerRegister v split tr n Ref ≃
      NativeUseRegister v split tr s (NativeUseLayerSpectators v split tr k Ref) := by
  let A (j : Fin 11) := NativeUseRegister v split tr j Unit
  let F := focusCoordinateEquiv (fun j => A (nativeUseLayerStage n j)) (nativeUseLayerAddress k).1
  let current :=  Equiv.cast (congrArg A hs)
  let rest := Equiv.piCongrRight (fun j =>
    Equiv.cast (congrArg A (ho j)))
  exact (F.prodCongr (Equiv.refl Ref)).trans
    (((current.prodCongr rest).prodCongr (Equiv.refl Ref)).trans
      ((Equiv.prodAssoc _ _ _).trans (attachNativeReference v split tr s _)))

/-- Expose the addressed invocation without moving any remaining
coordinates through its physical gates. -/
noncomputable def nativeUseLayerInputEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) (k : Fin (14*10)) :
    NativeUseLayerRegister v split tr k Ref ≃
      NativeUseRegister v split tr (nativeUseLayerAddress k).2.castSucc
        (NativeUseLayerSpectators v split tr k Ref) :=
  nativeUseLayerFocus v split tr Ref k k _ (nativeUseLayerStage_before k) (fun _ => rfl)

/-- The same addressed invocation immediately after its measurement cut. -/
noncomputable def nativeUseLayerOutputEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) (k : Fin (14*10)) :
    NativeUseLayerRegister v split tr (k.val+1) Ref ≃
      NativeUseRegister v split tr (nativeUseLayerAddress k).2.succ
        (NativeUseLayerSpectators v split tr k Ref) :=
  nativeUseLayerFocus v split tr Ref k (k.val+1) _ (nativeUseLayerStage_after k)
    (fun j => nativeUseLayerStage_other k j.1 j.2)

theorem nativeUseLayerGroup_eq_local (k : Fin (14*10)) :
    nativeUseLayerGroup k = nativeUseLayerGroup (nativeUseLayerAddress k).2 := by
  apply congrArg nativeUseGroupEquiv
  apply Fin.ext
  change k.val % 10 = (k.val % 10) % 10
  exact (Nat.mod_mod _ _).symm


private abbrev GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev LayerWord (v : ℕ) (k : Fin (14*10)) := GWord v (nativeUseLayerGroup k)
private abbrev LocalWord (v : ℕ) (k : Fin (14*10)) := GWord v (nativeUseLayerGroup (nativeUseLayerAddress k).2)

private def groupWordEquiv (v : ℕ) {g h : NativeUseGroup} (e : g = h) : GWord v g ≃ GWord v h :=
  Equiv.cast (congrArg (GWord v) e)

private theorem groupWordEquiv_add (v : ℕ) {g h : NativeUseGroup} (e : g = h)
    (x y : GWord v g) :
    groupWordEquiv v e (x+y) = groupWordEquiv v e x + groupWordEquiv v e y := by
  cases e
  rfl

/-- Moving the raw word between its global and addressed local index types. -/
noncomputable def nativeUseLayerWordEquiv (v : ℕ) (k : Fin (14*10)) : LayerWord v k ≃ LocalWord v k :=
  groupWordEquiv v (nativeUseLayerGroup_eq_local k)

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- The literal loaded physical operation at every one of the 140 cuts,
including the correct selected invocation and arbitrary entangled spectators. -/
noncomputable def nativeUseLayerPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Matrix (LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ :=
  (nativeUsePlacedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr
    (nativeUseLayerAddress k).2).submatrix
      ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerOutputEquiv v split tr Ref k))
      (nativeUseLayerInputEquiv v split tr Ref k)

/-- The exact complete-buffer ciphertext action and original verifier data
at an addressed cut of the full fourteen-injection circuit. -/
noncomputable def nativeUseLayerRound {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (M : Matrix (LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref) ℂ) :
    UseFreshRound (NativeUseLayerRegister v split tr k Ref)
      (NativeUseLayerRegister v split tr (k.val+1) Ref) (NativeUseLayerRegister v split tr (k.val+1) Ref)
      (LayerWord v k) (nativeUseLayerGroupWidth v k) :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let a := nativeUsePlacedRound (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr π
    s (raw i) (b i) 0
  let E := nativeUseLayerWordEquiv v k
  { prepare := nativeUseLayerPrepare v split tr k
    attack := keepMeasuredWord M
    raw := E.symm a.raw
    accept := fun r => (a.accept (E r)).map E.symm.toEmbedding }

private def castGroupPad {v : ℕ} {g h : NativeUseGroup} (e : g = h)
    (p : g.measuredPads v) : h.measuredPads v := cast (congrArg (NativeUseGroup.measuredPads v) e) p

private theorem groupWordEquiv_physicalWordPad (v : ℕ) {g h : NativeUseGroup} (e : g = h)
    (p : g.measuredPads v) :
    groupWordEquiv v e (g.physicalWordPad v p).1 = (h.physicalWordPad v (castGroupPad e p)).1 := by
  cases e
  rfl

private theorem castGroupPad_verifierAccepts (v : ℕ) {g h : NativeUseGroup} (e : g = h)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord) (p : g.measuredPads v) :
    h.verifierAccepts v π raw b (castGroupPad e p) ↔ g.verifierAccepts v π raw b p := by
  cases e
  rfl

/-- The actual physical acceptance predicate of the global cut agrees with
the verifier irrespective of the attack or untouched invocation coordinates. -/
theorem nativeUseLayerRound_accept {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (M : Matrix (LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref) ℂ)
    (p : (nativeUseLayerGroup k).measuredPads v) :
    let a := nativeUseLayerRound v split tr k π raw b M
    let g := nativeUseLayerGroup k
    let i := (nativeUseLayerAddress k).1
    let key : LayerWord v k × LayerWord v k := g.physicalWordPad v p
    a.raw + key.1 ∈ a.accept a.raw ↔ g.verifierAccepts v π (raw i) (b i) p := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let r := nativeUsePlacedRound (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr π
    s (raw i) (b i) 0
  let E := nativeUseLayerWordEquiv v k
  let key : LayerWord v k × LayerWord v k := (nativeUseLayerGroup k).physicalWordPad v p
  let rr : LocalWord v k := r.raw
  let A : LocalWord v k → Finset (LocalWord v k) := r.accept
  change E.symm rr + key.1 ∈ (A (E (E.symm rr))).map E.symm.toEmbedding ↔ _
  rw [E.apply_symm_apply, Finset.mem_map_equiv]
  change E (E.symm rr + key.1) ∈ A rr ↔ _
  have eAdd : E (E.symm rr + key.1) = rr + E key.1 := by
    calc
      _ = E (E.symm rr) + E key.1 := groupWordEquiv_add v (nativeUseLayerGroup_eq_local k) (E.symm rr) key.1
      _ = _ := congrArg (· + E key.1) (E.apply_symm_apply rr)
  have ePad : E key.1 = ((nativeUseLayerGroup s).physicalWordPad v
      (castGroupPad (nativeUseLayerGroup_eq_local k) p)).1 :=
    groupWordEquiv_physicalWordPad v (nativeUseLayerGroup_eq_local k) p
  rw [eAdd, ePad]
  exact (nativeUsePlacedRound_accept (Ref := NativeUseLayerSpectators v split tr k Ref)
    v split tr π s (raw i) (b i) 0 (castGroupPad (nativeUseLayerGroup_eq_local k) p)).trans
      (castGroupPad_verifierAccepts v (nativeUseLayerGroup_eq_local k) π (raw i) (b i) p)


/-- Every global placed preparation is exactly the corresponding local
native cut on its addressed invocation and the unchanged full reference. -/
theorem nativeUseLayerPrepare_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (ψ : NativeUseLayerRegister v split tr k Ref → ℂ)
    (w : LayerWord v k) (a : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    let localCut := nativeUsePlacedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref)
      v split tr (nativeUseLayerAddress k).2
    (nativeUseLayerPrepare v split tr k *ᵥ ψ) (w,a) =
      (localCut *ᵥ (ψ ∘ D.symm)) (nativeUseLayerWordEquiv v k w,E a) := by
  dsimp only
  unfold nativeUseLayerPrepare
  exact congrFun (Matrix.submatrix_mulVec_equiv _ ψ _ _) (w,a)

/-- The complete 140-cut placed physical schedule applies exactly the native
verifier's selected decoded history to the original raw record and original
jointly sampled pad table. -/
theorem nativeUseLayerRounds_eq_decode {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (M : ∀ k : Fin (14*10), Matrix (LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref)
      (LayerWord v k × NativeUseLayerRegister v split tr (k.val+1) Ref) ℂ) :
    (∀ i, decodeNativeUse split tr π (originalNativeUseAux (p i))
      (originalNativeUseKeys (p i)) (raw i) = some (b i)) ↔
    ∀ k : Fin (14*10),
      let a := nativeUseLayerRound v split tr k π raw b (M k)
      let key : LayerWord v k × LayerWord v k := (originalUseGroupedPadEquiv split tr π
        (fun i => (b i).1) (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw := by
  let valid (i : Fin 14) (g : NativeUseGroup) :=
    g.verifierAccepts v π (raw i) (b i)
      (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g)
  have h (k : Fin (14*10)) :
      let a := nativeUseLayerRound v split tr k π raw b (M k)
      let key : LayerWord v k × LayerWord v k := (originalUseGroupedPadEquiv split tr π
        (fun i => (b i).1) (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw ↔ valid (nativeUseLayerAddress k).1 (nativeUseLayerGroup k) := by
    dsimp only
    rw [← originalUseGroupedPadEquiv_physicalPad split tr π b p k]
    exact nativeUseLayerRound_accept v split tr k π raw b (M k) _
  constructor
  · intro ok k
    exact (h k).2 ((decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).1 (ok _) _)
  · intro ok i
    apply (decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).2
    intro g
    let k : Fin (14*10) := finProdFinEquiv (i,nativeUseGroupEquiv.symm g)
    have hAccept := (h k).1 (ok k)
    change valid (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      (nativeUseGroupEquiv (finProdFinEquiv.symm k : Fin 14 × Fin 10).2) at hAccept
    simpa only [k, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hAccept


theorem nativeUseLayerStage_initial (i : Fin 14) : nativeUseLayerStage 0 i = 0 := by
  apply Fin.ext
  simp [nativeUseLayerStage]

theorem nativeUseLayerStage_terminal (i : Fin 14) : nativeUseLayerStage (14*10) i = Fin.last 10 := by
  have hi := i.isLt
  apply Fin.ext
  change min 10 (14*10 - 10*i.val) = 10
  omega

private def stripInitialLowerPacketBank (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseRegister v split tr 0 Unit ≃
      RegisterBasis v 6 × NativeUseResourceTail v split tr 0 10 where
  toFun a := (a.1,a.2.1)
  invFun a := (a.1,a.2,Fin.elim0,())
  left_inv a := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext i
    exact i.elim0
  right_inv _ := rfl

private def stripTerminalResourceBank (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseRegister v split tr (Fin.last 10) Unit ≃ RegisterBasis v 3 × RegisterBasis v 6 where
  toFun a := (a.1,a.2.2.1)
  invFun a := (a.1,(),a.2,())
  left_inv _ := rfl
  right_inv _ := rfl

/-- Initially each invocation has exactly its six working ciphertext packets
and its complete unopened auxiliary bank. -/
def nativeUseLayerInitialEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    NativeUseLayerRegister v split tr 0 Ref ≃
      (Fin 14 → RegisterBasis v 6 × NativeUseResourceTail v split tr 0 10) × Ref :=
  (Equiv.piCongrRight (fun i =>
    (Equiv.cast (congrArg (fun s => NativeUseRegister v split tr s Unit)
      (nativeUseLayerStage_initial i))).trans (stripInitialLowerPacketBank v split tr))).prodCongr (Equiv.refl Ref)

/-- The terminal physical basis exposes the fourteen three-packet output
registers and the 84 separately padded lower-track endpoints. -/
def nativeUseLayerTerminalEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    NativeUseLayerRegister v split tr (14*10) Ref ≃
      ((Fin 14 → RegisterBasis v 3) × (Fin 14 → RegisterBasis v 6)) × Ref :=
  ((Equiv.piCongrRight (fun i =>
    (Equiv.cast (congrArg (fun s => NativeUseRegister v split tr s Unit)
      (nativeUseLayerStage_terminal i))).trans (stripTerminalResourceBank v split tr))).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).prodCongr (Equiv.refl Ref)

end QSampVerif.CCZInjection
