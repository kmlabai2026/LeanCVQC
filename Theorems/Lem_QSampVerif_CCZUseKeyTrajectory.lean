import Theorems.Lem_QSampVerif_CCZDecoderPads
import Theorems.Lem_QSampVerif_CCZInjection
import Theorems.Lem_QSampVerif_EncryptedControlledCNOTRaw

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open PauliBinary TrapCode GardenHose
open TriorthogonalCCZ (absorbLogicalFrameEquiv)
open scoped Classical

private def editKeyPair {A K : Type*} [DecidableEq A] (a b : A)
    (E : Equiv.Perm (K × K)) (p : A → K) (i : A) : K :=
  if i = a then (E (p a,p b)).1 else if i = b then (E (p a,p b)).2 else p i

private theorem editKeyPair_left {A K : Type*} [DecidableEq A] {a b : A}
    (E : Equiv.Perm (K × K)) (p : A → K) :
    editKeyPair a b E p a = (E (p a,p b)).1 := by simp [editKeyPair]

private theorem editKeyPair_right {A K : Type*} [DecidableEq A] {a b : A} (h : a ≠ b)
    (E : Equiv.Perm (K × K)) (p : A → K) :
    editKeyPair a b E p b = (E (p a,p b)).2 := by simp [editKeyPair, Ne.symm h]

private theorem editKeyPair_cancel {A K : Type*} [DecidableEq A] {a b : A} (h : a ≠ b)
    (E : Equiv.Perm (K × K)) (p : A → K) :
    editKeyPair a b E.symm (editKeyPair a b E p) = p := by
  have hp : (editKeyPair a b E p a, editKeyPair a b E p b) = E (p a,p b) :=
    Prod.ext (editKeyPair_left E p) (editKeyPair_right h E p)
  funext i
  by_cases ha : i = a
  · subst i
    rw [editKeyPair_left, hp, Equiv.symm_apply_apply]
  by_cases hb : i = b
  · subst i
    rw [editKeyPair_right h, hp, Equiv.symm_apply_apply]
  · simp [editKeyPair, ha, hb]

private def keyPairEquiv {A K : Type*} [DecidableEq A] (a b : A) (h : a ≠ b)
    (E : Equiv.Perm (K × K)) : Equiv.Perm (A → K) where
  toFun := editKeyPair a b E
  invFun := editKeyPair a b E.symm
  left_inv := editKeyPair_cancel h E
  right_inv := editKeyPair_cancel h E.symm

private def translateKeysAt {A K : Type*} (E : A → Equiv.Perm K) : Equiv.Perm (A → K) :=
  Equiv.piCongrRight E

/-- Virtual key slots retain the prior data pads and all newly added output endpoints.
The measured first endpoints and initial lower tracks can be adjoined independently. -/
abbrev UsePadSlot := Fin 6 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))

def useWire (i : Fin 6) : UsePadSlot := .inl i

def useHadamardEndpoint (i : Fin 4) : UsePadSlot := .inr (.inl i)

def useControlledEndpoint (g : Fin 3) (i : Fin 4) : UsePadSlot := .inr (.inr (g,i))

/-- The three native unconditioned CNOTs propagate X masks forward and Z masks backward. -/
def useCNOTKeys {ι : Type*} (a b : Fin 6) (h : a ≠ b) :
    Equiv.Perm (UsePadSlot → Pad ι) :=
  keyPairEquiv (useWire a) (useWire b) (fun he => h (Sum.inl.inj he)) (cnotPadEquiv ι)

theorem useCNOTKeys_left {ι : Type*} (a b : Fin 6) (h : a ≠ b) (p : UsePadSlot → Pad ι) :
    useCNOTKeys a b h p (useWire a) = (cnotPadUpdate (p (useWire a)) (p (useWire b))).1 :=
  editKeyPair_left _ _

theorem useCNOTKeys_right {ι : Type*} (a b : Fin 6) (h : a ≠ b) (p : UsePadSlot → Pad ι) :
    useCNOTKeys a b h p (useWire b) = (cnotPadUpdate (p (useWire a)) (p (useWire b))).2 :=
  editKeyPair_right (fun he => h (Sum.inl.inj he)) _ _

/-- The decoded Pauli correction updates the key on one live wire. -/
def usePauliKeys {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (i : Fin 6) (x z : Bool) : Equiv.Perm (UsePadSlot → Pad (Fin 3 × ι)) :=
  translateKeysAt fun s => if s = useWire i then absorbLogicalFrameEquiv π x z else Equiv.refl _

/-- A Hadamard keeps the fresh endpoint pad after its decoded frame update and
parks the consumed incoming pad in the former endpoint slot. -/
def useHKeys {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (i : Fin 6) (g : Fin 4) (b : BellLabel) : Equiv.Perm (UsePadSlot → Pad (Fin 3 × ι)) :=
  (keyPairEquiv (useWire i) (useHadamardEndpoint g) (by decide +revert)
    (Equiv.prodComm _ _)).trans (usePauliKeys π i b.1 b.2)

theorem useHKeys_live {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (g : Fin 4)
    (b : BellLabel) (p : UsePadSlot → Pad (Fin 3 × ι)) :
    useHKeys π i g b p (useWire i) = absorbLogicalFrame π (p (useHadamardEndpoint g)) b.1 b.2 := by
  simp only [useHKeys, Equiv.trans_apply, usePauliKeys, translateKeysAt, Equiv.piCongrRight_apply, Pi.map_apply,
    if_true, keyPairEquiv, Equiv.coe_fn_mk, editKeyPair_left, Equiv.prodComm_apply]
  rfl

theorem useHKeys_consumed {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (g : Fin 4)
    (b : BellLabel) (p : UsePadSlot → Pad (Fin 3 × ι)) :
    useHKeys π i g b p (useHadamardEndpoint g) = p (useWire i) := by
  have hn : useHadamardEndpoint g ≠ useWire i := by decide +revert
  simp only [useHKeys, Equiv.trans_apply, usePauliKeys, translateKeysAt, Equiv.piCongrRight_apply, Pi.map_apply,
    hn, if_false, Equiv.refl_apply, keyPairEquiv, Equiv.coe_fn_mk, editKeyPair_right (Ne.symm hn),
    Equiv.prodComm_apply]
  rfl

private def useControlledSwap {ι : Type*} (tr : Fin 4 ≃ Bool × Fin 2)
    (g : Fin 3) (a b : Fin 6) : Equiv.Perm (UsePadSlot → Pad ι) :=
  let a' := useControlledEndpoint g (tr.symm (false,0))
  let b' := useControlledEndpoint g (tr.symm (false,1))
  (keyPairEquiv (useWire a) a' (by simp [useWire, a', useControlledEndpoint]) (Equiv.prodComm _ _)).trans
    (keyPairEquiv (useWire b) b' (by simp [useWire, b', useControlledEndpoint]) (Equiv.prodComm _ _))

/-- Use the precise decoded garden-hose output frames on all four fresh endpoints. The
upper endpoints replace the two working wires. The lower endpoints stay parked. -/
def useControlledCNOTKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : Fin 3) (a b : Fin 6) (c : Bool)
    (t : Fin 8 → BellLabel) : Equiv.Perm (UsePadSlot → Pad (Positions v)) :=
  let i := layerReports tr (splitLayerLabels split t).1
  let j := layerReports tr (splitLayerLabels split t).2
  let f := gadgetOutputFrames cnotFrameUpdate c i j
  let E : UsePadSlot → Equiv.Perm (Pad (Positions v)) := fun s =>
    match s with
    | .inr (.inr (g', k)) =>
      if g' = g then absorbLogicalFrameEquiv π (trackBitsEquiv tr f.2 k) (trackBitsEquiv tr f.1 k)
      else Equiv.refl _
    | _ => Equiv.refl _
  (translateKeysAt E).trans (useControlledSwap tr g a b)

theorem useControlledCNOTKeys_live {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (h : a ≠ b) (c : Bool) (t : Fin 8 → BellLabel)
    (p : UsePadSlot → Pad (Positions v)) :
    let i := layerReports tr (splitLayerLabels split t).1
    let j := layerReports tr (splitLayerLabels split t).2
    let out := updateOutputKeys tr π (fun k => p (useControlledEndpoint g k))
      (gadgetOutputFrames cnotFrameUpdate c i j)
    (useControlledCNOTKeys split tr π g a b c t p (useWire a),
      useControlledCNOTKeys split tr π g a b c t p (useWire b)) =
      (trackKeys tr out false 0, trackKeys tr out false 1) := by
  have h' : tr.symm (false, (1 : Fin 2)) ≠ tr.symm (false, (0 : Fin 2)) :=
    fun he => (by decide : (false, (1 : Fin 2)) ≠ (false, (0 : Fin 2))) (tr.symm.injective he)
  apply Prod.ext
  · simp [useControlledCNOTKeys, translateKeysAt, useControlledSwap, keyPairEquiv, editKeyPair,
      useControlledEndpoint, useWire, h, updateOutputKeys, trackKeys, absorbLogicalFrameEquiv]
    rfl
  · simp [useControlledCNOTKeys, translateKeysAt, useControlledSwap, keyPairEquiv, editKeyPair,
      useControlledEndpoint, useWire, h', updateOutputKeys, trackKeys, absorbLogicalFrameEquiv]
    rfl

/-- Literal key trajectory of the fixed CCZ-use circuit, retaining all parked keys.
Direct X/Z/Z reads consume their slots without changing a subsequent live assignment. -/
def useKeyTrajectory {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel)
    (t : Reports) : Equiv.Perm (UsePadSlot → Pad (Positions v)) :=
  [useCNOTKeys 0 3 (by decide), useCNOTKeys 1 4 (by decide), useHKeys π 5 0 (h 0),
   useCNOTKeys 5 2 (by decide), useHKeys π 1 1 (h 1),
   useControlledCNOTKeys split tr π 0 0 1 t.1 (c 0), useHKeys π 1 2 (h 2),
   usePauliKeys π 2 false t.1, useControlledCNOTKeys split tr π 1 0 2 t.2.1 (c 1),
   usePauliKeys π 1 t.2.1 false, useControlledCNOTKeys split tr π 2 1 2 t.2.2 (c 2),
   usePauliKeys π 0 t.2.2 false, useHKeys π 2 3 (h 3)].foldl Equiv.trans (Equiv.refl _)

/-- Separate the three surviving magic-side outputs from all parked and consumed slots. -/
def useLiveSlots : UsePadSlot ≃ Fin 3 ⊕ (Fin 3 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))) :=
  (((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm).sumCongr (Equiv.refl _)).trans
    (Equiv.sumAssoc _ _ _)

private abbrev ParkedUseSlots := Fin 3 ⊕ (Fin 4 ⊕ (Fin 3 × Fin 4))

/-- At a fixed decoded trajectory, reindex jointly uniform key coordinates into
independent surviving and parked keys. The trajectory keeps the original raw report
fixed while later checks and corrections use its decoded public schedule. -/
noncomputable def useKeyTables {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) :
    (UsePadSlot → Report v × Report v) ≃
      (Fin 3 → Report v × Report v) × (ParkedUseSlots → Report v × Report v) :=
  let K := Equiv.piCongrRight (fun _ : UsePadSlot => padComponents (Positions v))
  let advance := K.trans ((useKeyTrajectory split tr π h c t).trans K.symm)
  advance.trans <| (Equiv.arrowCongr useLiveSlots (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem useKeyTables_live {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Report v × Report v) (j : Fin 3) :
    padComponents (Positions v) ((useKeyTables split tr π h c t p).1 j) =
      useKeyTrajectory split tr π h c t (fun k => padComponents (Positions v) (p k))
        (useWire (j.castAdd 3)) := by
  let K := padComponents (Positions v)
  let Q := useKeyTrajectory split tr π h c t (fun k => K (p k))
  change K (K.symm (Q (useLiveSlots.symm (.inl j)))) = Q (useWire (j.castAdd 3))
  rw [K.apply_symm_apply]
  rfl

theorem sum_useKeyTables {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (F : (Fin 3 → Report v × Report v) → (ParkedUseSlots → Report v × Report v) → T) :
    (∑ p : UsePadSlot → Report v × Report v,
      F (useKeyTables split tr π h c t p).1 (useKeyTables split tr π h c t p).2) =
      ∑ live, ∑ parked, F live parked := by
  calc
    _ = ∑ p, F p.1 p.2 := Equiv.sum_comp (useKeyTables split tr π h c t) _
    _ = _ := Fintype.sum_prod_type _

end QSampVerif.CCZInjection
