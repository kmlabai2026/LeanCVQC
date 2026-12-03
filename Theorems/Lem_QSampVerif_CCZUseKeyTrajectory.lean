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

/-- Both incoming controlled-gate pads remain recoverable in the parked upper
endpoint slots. This holds for both values of its private selector. -/
theorem useControlledCNOTKeys_consumed {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (h : a ≠ b) (c : Bool) (t : Fin 8 → BellLabel)
    (p : UsePadSlot → Pad (Positions v)) :
    (useControlledCNOTKeys split tr π g a b c t p
        (useControlledEndpoint g (tr.symm (false,0))),
      useControlledCNOTKeys split tr π g a b c t p
        (useControlledEndpoint g (tr.symm (false,1)))) =
      (p (useWire a), p (useWire b)) := by
  have h' : tr.symm (false, (0 : Fin 2)) ≠ tr.symm (false, (1 : Fin 2)) :=
    fun he => (by decide : (false, (0 : Fin 2)) ≠ (false, (1 : Fin 2))) (tr.symm.injective he)
  apply Prod.ext
  · simp [useControlledCNOTKeys, translateKeysAt, useControlledSwap, keyPairEquiv, editKeyPair,
      useControlledEndpoint, useWire, h']
  · simp [useControlledCNOTKeys, translateKeysAt, useControlledSwap, keyPairEquiv, editKeyPair,
      useControlledEndpoint, useWire, Ne.symm h]

theorem useCNOTKeys_away {ι : Type*} (a b : Fin 6) (h : a ≠ b)
    (p : UsePadSlot → Pad ι) (s : UsePadSlot) (ha : s ≠ useWire a) (hb : s ≠ useWire b) :
    useCNOTKeys a b h p s = p s := by
  simp [useCNOTKeys, keyPairEquiv, editKeyPair, ha, hb]

theorem usePauliKeys_away {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (x z : Bool)
    (p : UsePadSlot → Pad (Fin 3 × ι)) (s : UsePadSlot) (hs : s ≠ useWire i) :
    usePauliKeys π i x z p s = p s := by
  simp [usePauliKeys, translateKeysAt, hs]

theorem usePauliKeys_at {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (i : Fin 6) (x z : Bool) (p : UsePadSlot → Pad (Fin 3 × ι)) :
    usePauliKeys π i x z p (useWire i) = absorbLogicalFrame π (p (useWire i)) x z := by
  simp [usePauliKeys, translateKeysAt, absorbLogicalFrameEquiv]
  rfl

theorem useHKeys_away {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (i : Fin 6) (g : Fin 4) (b : BellLabel)
    (p : UsePadSlot → Pad (Fin 3 × ι)) (s : UsePadSlot)
    (ha : s ≠ useWire i) (hb : s ≠ useHadamardEndpoint g) :
    useHKeys π i g b p s = p s := by
  simp [useHKeys, usePauliKeys, translateKeysAt, keyPairEquiv, editKeyPair, ha, hb]

theorem useControlledCNOTKeys_away {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (c : Bool) (t : Fin 8 → BellLabel) (p : UsePadSlot → Pad (Positions v))
    (s : UsePadSlot) (ha : s ≠ useWire a) (hb : s ≠ useWire b)
    (hg : ∀ j, s ≠ useControlledEndpoint g j) :
    useControlledCNOTKeys split tr π g a b c t p s = p s := by
  have hnot (j : Fin 4) := hg j
  simp only [useControlledCNOTKeys, Equiv.trans_apply, useControlledSwap, keyPairEquiv, Equiv.coe_fn_mk,
    editKeyPair, ha, hb, hnot, if_false, translateKeysAt, Equiv.piCongrRight_apply, Pi.map_apply]
  rcases s with w | (g₀ | ⟨g₁,j⟩)
  · rfl
  · rfl
  · have hu : g₁ ≠ g := fun h => hg j (by simp [h, useControlledEndpoint])
    simp only [hu, if_false, Equiv.refl_apply]

/-- Lower-track endpoints receive the same decoded output-frame update as
upper endpoints. Their key slots are left in place when upper data are
swapped into the working wires. -/
theorem useControlledCNOTKeys_lower {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (g : Fin 3)
    (a b : Fin 6) (c : Bool) (t : Fin 8 → BellLabel)
    (p : UsePadSlot → Pad (Positions v)) (j : Fin 2) :
    let i := layerReports tr (splitLayerLabels split t).1
    let s := layerReports tr (splitLayerLabels split t).2
    let out := updateOutputKeys tr π (fun k => p (useControlledEndpoint g k))
      (gadgetOutputFrames cnotFrameUpdate c i s)
    useControlledCNOTKeys split tr π g a b c t p (useControlledEndpoint g (tr.symm (true,j))) =
      trackKeys tr out true j := by
  have hLower (k : Fin 2) : tr.symm (true,j) ≠ tr.symm (false,k) := by
    intro h
    have hh := congrArg Prod.fst (tr.symm.injective h)
    cases hh
  simp [useControlledCNOTKeys, translateKeysAt, useControlledSwap, keyPairEquiv, editKeyPair,
    useControlledEndpoint, useWire, hLower, updateOutputKeys, trackKeys, absorbLogicalFrameEquiv]
  rfl

/-- The ordered pad updates in the fixed native CCZ-use circuit. -/
def useKeyStages {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel)
    (t : Reports) : List (Equiv.Perm (UsePadSlot → Pad (Positions v))) :=
  [useCNOTKeys 0 3 (by decide), useCNOTKeys 1 4 (by decide), useHKeys π 5 0 (h 0),
   useCNOTKeys 5 2 (by decide), useHKeys π 1 1 (h 1),
   useControlledCNOTKeys split tr π 0 0 1 t.1 (c 0), useHKeys π 1 2 (h 2),
   usePauliKeys π 2 false t.1, useControlledCNOTKeys split tr π 1 0 2 t.2.1 (c 1),
   usePauliKeys π 1 t.2.1 false, useControlledCNOTKeys split tr π 2 1 2 t.2.2 (c 2),
   usePauliKeys π 0 t.2.2 false, useHKeys π 2 3 (h 3)]

/-- Literal key trajectory of the fixed CCZ-use circuit, retaining all parked keys.
Direct X/Z/Z reads consume their slots without changing a subsequent live assignment. -/
def useKeyTrajectory {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel)
    (t : Reports) : Equiv.Perm (UsePadSlot → Pad (Positions v)) :=
  (useKeyStages split tr π h c t).foldl Equiv.trans (Equiv.refl _)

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

private theorem foldKeyStages_away {A K : Type*}
    (updates : List (Equiv.Perm (A → K))) (initial : Equiv.Perm (A → K))
    (p : A → K) (s : A) (clear : ∀ E ∈ updates, ∀ q : A → K, E q s = q s) :
    (updates.foldl Equiv.trans initial) p s = initial p s := by
  induction updates generalizing initial with
  | nil => rfl
  | cons E rest ih =>
    simp only [List.foldl_cons, ih _ (fun F h => clear F (List.mem_cons_of_mem E h)),
      Equiv.trans_apply]
    exact clear E List.mem_cons_self (initial p)

private theorem unchangedAfterPrefix {A K : Type*} (updates : List (Equiv.Perm (A → K)))
    (n : ℕ) (p : A → K) (s : A)
    (clear : ∀ E ∈ updates.drop n, ∀ q : A → K, E q s = q s) :
    (updates.foldl Equiv.trans (Equiv.refl _)) p s =
      ((updates.take n).foldl Equiv.trans (Equiv.refl _)) p s := by
  conv_lhs => rw [← List.take_append_drop n updates, List.foldl_append]
  exact foldKeyStages_away _ _ p s clear

/-- A Hadamard's parked incoming pad is never used or changed by any later gate. -/
theorem useKeyTrajectory_hParked {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Pad (Positions v)) (g : Fin 4) :
    useKeyTrajectory split tr π h c t p (useHadamardEndpoint g) =
      (((useKeyStages split tr π h c t).take (![3,5,7,13] g)).foldl Equiv.trans (Equiv.refl _))
        p (useHadamardEndpoint g) := by
  apply unchangedAfterPrefix
  intro E hE q
  fin_cases g <;> simp [useKeyStages, List.drop] at hE
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useCNOTKeys_away <;> decide
      | apply useHKeys_away <;> decide
      | apply usePauliKeys_away <;> decide
      | apply useControlledCNOTKeys_away <;> decide
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide
      | apply usePauliKeys_away <;> decide
      | apply useControlledCNOTKeys_away <;> decide
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide
      | apply usePauliKeys_away <;> decide
      | apply useControlledCNOTKeys_away <;> decide

/-- Parked endpoints of a controlled CNOT, including those of the lower track,
are no longer touched by any later gate in the same use gadget. -/
theorem useKeyTrajectory_controlledParked {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Pad (Positions v)) (g : Fin 3) (j : Fin 4) :
    useKeyTrajectory split tr π h c t p (useControlledEndpoint g j) =
      (((useKeyStages split tr π h c t).take (![6,9,11] g)).foldl Equiv.trans (Equiv.refl _))
        p (useControlledEndpoint g j) := by
  apply unchangedAfterPrefix
  intro E hE q
  fin_cases g <;> simp [useKeyStages, List.drop] at hE
  · rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide +revert
      | apply usePauliKeys_away <;> decide +revert
      | apply useControlledCNOTKeys_away <;> decide +revert
  · rcases hE with rfl | rfl | rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide +revert
      | apply usePauliKeys_away <;> decide +revert
      | apply useControlledCNOTKeys_away <;> decide +revert
  · rcases hE with rfl | rfl
    all_goals
      first
      | apply useHKeys_away <;> decide +revert
      | apply usePauliKeys_away ; decide +revert

/-- The parked Hadamard key is exactly the incoming key at that position of the
original chronological circuit, before the corresponding Bell readout. -/
theorem useKeyTrajectory_hChronologicalConsumed {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (t : Reports)
    (p : UsePadSlot → Pad (Positions v)) (g : Fin 4) :
    useKeyTrajectory split tr π h c t p (useHadamardEndpoint g) =
      (((useKeyStages split tr π h c t).take (![2,4,6,12] g)).foldl Equiv.trans (Equiv.refl _))
        p (useWire (![5,1,1,2] g)) := by
  rw [useKeyTrajectory_hParked]
  fin_cases g <;> simp [useKeyStages, List.take, useHKeys_consumed]

/-- The two parked upper keys are exactly the two incoming data keys at the
corresponding chronological controlled-CNOT call. -/
theorem useKeyTrajectory_controlledChronologicalConsumed {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (p : UsePadSlot → Pad (Positions v))
    (g : Fin 3) :
    let before := (((useKeyStages split tr π h c t).take (![5,8,10] g)).foldl Equiv.trans (Equiv.refl _)) p
    (useKeyTrajectory split tr π h c t p (useControlledEndpoint g (tr.symm (false,0))),
      useKeyTrajectory split tr π h c t p (useControlledEndpoint g (tr.symm (false,1)))) =
      (before (useWire (![0,0,1] g)), before (useWire (![1,2,2] g))) := by
  dsimp only
  rw [useKeyTrajectory_controlledParked, useKeyTrajectory_controlledParked]
  fin_cases g <;> (simp [useKeyStages, List.take, -Prod.mk.injEq]; apply useControlledCNOTKeys_consumed; decide)

/-- The three direct X/Z/Z readouts take exactly the parked data keys at the
end of the preparation Clifford prefix, in measurement order. -/
theorem useKeyTrajectory_directChronologicalConsumed {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 4 → BellLabel)
    (c : Fin 3 → Fin 8 → BellLabel) (t : Reports) (p : UsePadSlot → Pad (Positions v))
    (j : Fin 3) :
    useKeyTrajectory split tr π h c t p (useWire (Fin.natAdd 3 j.rev)) =
      (((useKeyStages split tr π h c t).take 4).foldl Equiv.trans (Equiv.refl _))
        p (useWire (Fin.natAdd 3 j.rev)) := by
  apply unchangedAfterPrefix
  intro E hE q
  simp [useKeyStages, List.drop] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | apply useHKeys_away <;> decide +revert
    | apply usePauliKeys_away <;> decide +revert
    | apply useControlledCNOTKeys_away <;> decide +revert

private def splitCoordinatePads {I L D : Type*} : (I → L × D) ≃ (I → L) × (I → D) where
  toFun x := (fun j => (x j).1, fun j => (x j).2)
  invFun x j := (x.1 j,x.2 j)
  left_inv x := funext fun j => Prod.eta (x j)
  right_inv _ := rfl

/-- Apply the exact pad-table permutation jointly at all fourteen injection
coordinates, for any fixed original raw report and matching decoded history. -/
noncomputable def useLayerKeyTables {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 14 → Fin 4 → BellLabel) (c : Fin 14 → Fin 3 → Fin 8 → BellLabel)
    (t : Fin 14 → Reports) :
    (Fin 14 → UsePadSlot → Report v × Report v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) × (Fin 14 → ParkedUseSlots → Report v × Report v) :=
  (Equiv.piCongrRight fun j => useKeyTables split tr π (h j) (c j) (t j)).trans splitCoordinatePads

/-- The global average over the original physical pad table separates into independent
live keys and parked keys. The tested quantity may use all coordinates jointly. -/
theorem sum_useLayerKeyTables {v : ℕ} {T : Type*} [AddCommMonoid T]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (F : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → ParkedUseSlots → Report v × Report v) → T) :
    (∑ p : Fin 14 → UsePadSlot → Report v × Report v,
      F (useLayerKeyTables split tr π h c t p).1 (useLayerKeyTables split tr π h c t p).2) =
      ∑ live, ∑ parked, F live parked := by
  calc
    _ = ∑ p, F p.1 p.2 := Equiv.sum_comp (useLayerKeyTables split tr π h c t) _
    _ = _ := Fintype.sum_prod_type _

end QSampVerif.CCZInjection
