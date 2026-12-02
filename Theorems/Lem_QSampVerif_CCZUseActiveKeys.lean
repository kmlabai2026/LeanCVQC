import Theorems.Lem_QSampVerif_AuthenticatedControlledResource
import Theorems.Lem_QSampVerif_AuthenticatedLastRead
import Theorems.Lem_QSampVerif_CCZUseHonestNormalization

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose
open TriorthogonalCCZ (absorbLogicalFrameEquiv)

/-- The physical register drops measured suffix blocks. The verifier keeps
these and the consumed resource pads in virtual slots for later auditing. -/
def activeUseKeys {v n : ℕ} (hn : n ≤ 6) (k : NativeUseKeys v) : RegisterKeys v n :=
  fun i => k (useWire (Fin.castLE hn i))

/-- The addressed pair in every instruction remains in the live prefix. -/
def useAddressPair {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' i j e := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h e).elim
    · exact (h e.symm).elim
    · rfl

private theorem wire_castLE_ne {n : ℕ} (hn : n ≤ 6) {a b : Fin n} (h : a ≠ b) :
    useWire (Fin.castLE hn a) ≠ useWire (Fin.castLE hn b) :=
  fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) (Sum.inl.inj e)))

theorem activeUseKeys_cnot {v n : ℕ} (hn : n ≤ 6) (a b : Fin n) (h : a ≠ b)
    (k : NativeUseKeys v) :
    activeUseKeys hn (useCNOTKeys (Fin.castLE hn a) (Fin.castLE hn b)
      (fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))) k) =
      registerCNOTKeys (useAddressPair a b h) (activeUseKeys hn k) := by
  funext j
  let select := useAddressPair a b h
  let A := Fin.castLE hn a
  let B := Fin.castLE hn b
  have hab : A ≠ B := fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))
  let kk := activeUseKeys hn k
  let p := cnotPadUpdate (kk (select 0)) (kk (select 1))
  change useCNOTKeys A B hab k (useWire (Fin.castLE hn j)) =
    (selectedRegister select (Pad (Positions v))).symm (![p.1,p.2],fun u => kk u.1) j
  by_cases ha : j = a
  · subst j
    rw [show a = select 0 by rfl, selectedRegister_symm_used]
    exact useCNOTKeys_left A B hab k
  by_cases hb : j = b
  · subst j
    rw [show b = select 1 by rfl, selectedRegister_symm_used]
    exact useCNOTKeys_right A B hab k
  have hOff : j ∉ Set.range select := by
    rintro ⟨i,e⟩
    fin_cases i
    · exact ha e.symm
    · exact hb e.symm
  rw [show j = (⟨j,hOff⟩ : {i // i ∉ Set.range select}).1 by rfl, selectedRegister_symm_unused]
  exact useCNOTKeys_away A B hab k _ (wire_castLE_ne hn ha) (wire_castLE_ne hn hb)

theorem activeUseKeys_hadamard {v n : ℕ} (hn : n ≤ 6) (π : Equiv.Perm (Positions v))
    (i : Fin n) (g : Fin 4) (lab : BellLabel) (k : NativeUseKeys v) :
    activeUseKeys hn (useHKeys π (Fin.castLE hn i) g lab k) =
      Function.update (activeUseKeys hn k) i (absorbLogicalFrame π (k (useHadamardEndpoint g)) lab.1 lab.2) := by
  funext j
  by_cases hij : j = i
  · subst j
    rw [Function.update_self]
    exact useHKeys_live _ _ _ _ _
  rw [Function.update_of_ne hij]
  exact useHKeys_away _ _ _ _ _ _ (wire_castLE_ne hn hij) (by simp [useWire,useHadamardEndpoint])

theorem activeUseKeys_controlled_live {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (k : NativeUseKeys v)
    (a b : Fin n) (h : a ≠ b) :
    let pq := nativeControlledReadKeys split tr aux k (Fin.castLE hn a) (Fin.castLE hn b)
    packetData pq.1 pq.2 ∘ controlledInputSites split tr = activeUseKeys hn k ∘ useAddressPair a b h := by
  funext j
  change (nativeControlledReadKeys split tr aux k (Fin.castLE hn a) (Fin.castLE hn b)).1
    (split.symm (.inl (tr.symm (false,j)))) = activeUseKeys hn k (useAddressPair a b h j)
  simp only [nativeControlledReadKeys, Equiv.apply_symm_apply, Bool.false_eq_true, if_false]
  fin_cases j <;> rfl

theorem activeUseKeys_controlled {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (g : Fin 3) (k : NativeUseKeys v) (a b : Fin n) (h : a ≠ b) (c : Bool) (lab : Fin 8 → BellLabel) :
    activeUseKeys hn (useControlledCNOTKeys split tr π g (Fin.castLE hn a) (Fin.castLE hn b) c lab k) =
      controlledRegisterKeys (useAddressPair a b h) split tr π (activeUseKeys hn k)
        (fun j => k (useControlledEndpoint g j)) c lab := by
  funext j
  let select := useAddressPair a b h
  let A := Fin.castLE hn a
  let B := Fin.castLE hn b
  have hab : A ≠ B := fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))
  let out := updateOutputKeys tr π (fun x => k (useControlledEndpoint g x))
    (gadgetOutputFrames cnotFrameUpdate c (layerReports tr (splitLayerLabels split lab).1)
      (layerReports tr (splitLayerLabels split lab).2))
  change useControlledCNOTKeys split tr π g A B c lab k (useWire (Fin.castLE hn j)) =
    (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,fun t => activeUseKeys hn k t.1) j
  have hLive := useControlledCNOTKeys_live split tr π g A B hab c lab k
  by_cases ha : j = a
  · subst j
    rw [show a = select 0 by rfl, selectedRegister_symm_used]
    exact congrArg Prod.fst hLive
  by_cases hb : j = b
  · subst j
    rw [show b = select 1 by rfl, selectedRegister_symm_used]
    exact congrArg Prod.snd hLive
  have hOff : j ∉ Set.range select := by
    rintro ⟨i,e⟩
    fin_cases i
    · exact ha e.symm
    · exact hb e.symm
  rw [show j = (⟨j,hOff⟩ : {i // i ∉ Set.range select}).1 by rfl, selectedRegister_symm_unused]
  exact useControlledCNOTKeys_away split tr π g A B c lab k _
    (wire_castLE_ne hn ha) (wire_castLE_ne hn hb) (fun j => by simp [useWire,useControlledEndpoint])

theorem activeUseKeys_drop {v n : ℕ} (hn : n+1 ≤ 6) (k : NativeUseKeys v) :
    (fun j : Fin n => activeUseKeys hn k j.castSucc) = activeUseKeys (by omega : n ≤ 6) k := rfl


theorem activeUseKeys_pauli {v n : ℕ} (hn : n ≤ 6) (π : Equiv.Perm (Positions v))
    (i : Fin n) (x z : Bool) (k : NativeUseKeys v) :
    activeUseKeys hn (usePauliKeys π (Fin.castLE hn i) x z k) =
      Function.update (activeUseKeys hn k) i (absorbLogicalFrame π (activeUseKeys hn k i) x z) := by
  funext j
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    unfold activeUseKeys usePauliKeys
    change (if useWire (Fin.castLE hn i) = useWire (Fin.castLE hn i) then
      absorbLogicalFrameEquiv π x z else Equiv.refl _) (k (useWire (Fin.castLE hn i))) = _
    rw [if_pos rfl]
    rfl
  rw [Function.update_of_ne e]
  exact usePauliKeys_away _ _ _ _ _ _ (wire_castLE_ne hn e)

end QSampVerif.CCZInjection

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

private theorem logicalFrameAt_single_axis_involutive {Ref : Type*} {n : ℕ} (i : Fin n) (x z : Bool)
    (h : (x && z) = false) (ψ : Qubits n → Ref → ℂ) :
    logicalFrameAt i x z (logicalFrameAt i x z ψ) = ψ := by
  funext a r
  cases x <;> cases z
  · simp [logicalFrameAt, Function.update_eq_self]
  · cases hai : a i <;> simp [logicalFrameAt, hai] <;> rw [← hai, Function.update_eq_self]
  · simp [logicalFrameAt, Function.update_self, Function.update_idem, Function.update_eq_self]
  · cases h

/-- In the native use each in-place Pauli correction has at most one axis.
The physical operation is the identity, with exact updated keys and phase. -/
theorem encodeRegister_frameUpdate {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (x z : Bool) (h : (x && z) = false) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ a r =
      sign ((k i).z ⬝ᵥ logicalPhysicalMask π x) *
        encodeRegister v n π (Function.update k i (absorbLogicalFrame π (k i) x z))
          (logicalFrameAt i x z ψ) a r := by
  have hf := encodeRegister_absorbFrame π k i x z (logicalFrameAt i x z ψ) a r
  rwa [logicalFrameAt_single_axis_involutive i x z h ψ] at hf

end QSampVerif.TrapCode
