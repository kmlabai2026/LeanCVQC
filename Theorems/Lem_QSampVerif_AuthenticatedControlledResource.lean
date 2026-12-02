import Theorems.Lem_QSampVerif_AuthenticatedBellPacketFactor
import Theorems.Lem_QSampVerif_AuthenticatedControlledCNOT

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary GardenHose
open scoped Matrix Classical

/-- The two live data inputs occupy the upper controls of the first Bell layer. -/
def controlledInputSites (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Fin 2 ↪ Fin 8 × Bool where
  toFun j := (split.symm (.inl (tr.symm (false,j))),false)
  inj' a b h := by
    have hf := split.symm.injective (congrArg Prod.fst h)
    have ht := tr.symm.injective (Sum.inl.inj hf)
    exact congrArg Prod.snd ht

private theorem inputControls_at (tr : Fin 4 ≃ Bool × Fin 2) (l : Fin 4 → BellLabel)
    (b : Bool) (j : Fin 2) :
    bitsEquiv 2 (if b then (controls tr l).2 else (controls tr l).1) j =
      (l (tr.symm (b,j))).1 := by
  have h := congrFun ((trackBitsEquiv tr).apply_symm_apply (fun i => (l i).1)) (tr.symm (b,j))
  cases b <;> simpa [controls, trackBitsEquiv, trackWordEquiv, bitsOfZMod] using h

private theorem encodedGadgetLogicalFactors {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (ψ : Qubits 2 → Ref → ℂ) (l : Fin 8 → BellLabel) (z : Tracks (Fin 2)) (r : Ref) :
    gadgetInputs split tr c bundleCNOT
      (tensorTracks (fun x t => ψ (bitsEquiv 2 x) t) (fun y _ => cnotLowerTrack y)) l (z,r) =
      ψ ((bellPacketSplit (controlledInputSites split tr) l).1) r *
        gadgetInputs split tr c bundleCNOT
          (tensorTracks (fun _ (_ : Ref) => 1) (fun y _ => cnotLowerTrack y)) l (z,r) := by
  let b := (splitLayerLabels split l).1
  have h : bitsEquiv 2 (controls tr b).1 = (bellPacketSplit (controlledInputSites split tr) l).1 := by
    funext j
    exact inputControls_at tr b false j
  unfold gadgetInputs layerInputs
  change (tensorTracks (fun x t => ψ (bitsEquiv 2 x) t) (fun y _ => cnotLowerTrack y)
      (controls tr b) r * _) * _ =
      ψ ((bellPacketSplit (controlledInputSites split tr) l).1) r * _
  simp only [tensorTracks, h, one_mul, mul_assoc]
  rfl

private theorem cnotResource_readsNondata {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (l l' : Fin 8 → BellLabel) (z : Tracks (Fin 2)) (r : Ref)
    (h : (bellPacketSplit (controlledInputSites split tr) l).2 =
      (bellPacketSplit (controlledInputSites split tr) l').2) :
    gadgetInputs split tr c bundleCNOT
      (tensorTracks (fun _ (_ : Ref) => 1) (fun y _ => cnotLowerTrack y)) l (z,r) =
    gadgetInputs split tr c bundleCNOT
      (tensorTracks (fun _ (_ : Ref) => 1) (fun y _ => cnotLowerTrack y)) l' (z,r) := by
  let lo := (splitLayerLabels split l).2
  let lo' := (splitLayerLabels split l').2
  let li := (splitLayerLabels split l).1
  let li' := (splitLayerLabels split l').1
  have hRest (j : Fin 8 × Bool) (hj : j ∉ Set.range (controlledInputSites split tr)) :
      bellPacketBits 8 l j = bellPacketBits 8 l' j :=
    congrFun h ⟨j,hj⟩
  have hRight (j : Fin 4) (b : Bool) :
      (split.symm (.inr j),b) ∉ Set.range (controlledInputSites split tr) := by
    rintro ⟨j',h⟩
    have hj : split.symm (.inl (tr.symm (false,j'))) = split.symm (.inr j) := congrArg Prod.fst h
    have he : Sum.inl (tr.symm (false,j')) = Sum.inr j := split.symm.injective hj
    cases he
  have ho : lo = lo' := by
    funext j
    apply Prod.ext
    · exact hRest (split.symm (.inr j),false) (hRight j false)
    · exact hRest (split.symm (.inr j),true) (hRight j true)
  have he : endpoints tr li = endpoints tr li' := by
    unfold endpoints
    apply congrArg (trackBitsEquiv tr).symm
    funext j
    apply hRest (split.symm (.inl j),true)
    rintro ⟨j',hh⟩
    exact Bool.false_ne_true (congrArg Prod.snd hh)
  have hl : (controls tr li).2 = (controls tr li').2 := by
    apply (bitsEquiv 2).injective
    funext j
    have hOff : (split.symm (.inl (tr.symm (true,j))),false) ∉ Set.range (controlledInputSites split tr) := by
      rintro ⟨j',hh⟩
      have hf : split.symm (.inl (tr.symm (false,j'))) = split.symm (.inl (tr.symm (true,j))) := congrArg Prod.fst hh
      exact Bool.false_ne_true (congrArg Prod.fst (tr.symm.injective (Sum.inl.inj (split.symm.injective hf))))
    rw [show bitsEquiv 2 (controls tr li).2 j = (li (tr.symm (true,j))).1 from inputControls_at tr li true j,
      show bitsEquiv 2 (controls tr li').2 j = (li' (tr.symm (true,j))).1 from inputControls_at tr li' true j]
    exact hRest (split.symm (.inl (tr.symm (true,j))),false) hOff
  simp only [gadgetInputs, layerInputs, tensorTracks, one_mul]
  change (cnotLowerTrack (controls tr li).2 * resourceLayer c bundleCNOT (controls tr lo) (endpoints tr li)) *
      resourceLayer c 1 z (endpoints tr lo) =
    (cnotLowerTrack (controls tr li').2 * resourceLayer c bundleCNOT (controls tr lo') (endpoints tr li')) *
      resourceLayer c 1 z (endpoints tr lo')
  rw [ho, he, hl]


/-- All measured resource packets and both retained tracks factor from the
two live data slots at their original addresses before the physical read. -/
noncomputable def selectedCNOTResource {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (b : BellResourceSite (controlledInputSites split tr) → Bool) (out : Fin 4 → Report v) : ℂ :=
  controlledBellInput split tr π output c bundleCNOT (fun _ (_ : Unit) => 1)
    (fun z _ => cnotLowerTrack z)
    ((bellPacketSplit (controlledInputSites split tr)).symm (fun _ => false, b)) (out,())

private theorem controlledBellInput_factor {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits 2 → Ref → ℂ) (l : Fin 8 → BellLabel) (out : Fin 4 → Report v) (r : Ref) :
    controlledBellInput split tr π output c bundleCNOT (fun z t => ψ (bitsEquiv 2 z) t)
      (fun z _ => cnotLowerTrack z) l (out,r) =
      ψ ((bellPacketSplit (controlledInputSites split tr) l).1) r *
        selectedCNOTResource split tr π output c ((bellPacketSplit (controlledInputSites split tr) l).2) out := by
  let S := bellPacketSplit (controlledInputSites split tr)
  let l' := S.symm (fun _ => false, (S l).2)
  have hl : (S l').2 = (S l).2 := by
    have h' : S l' = ((fun _ => false), (S l).2) := S.apply_symm_apply _
    rw [h']
  unfold selectedCNOTResource controlledBellInput encodeTracks
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  have hf := encodedGadgetLogicalFactors split tr c ψ l z r
  have hr := cnotResource_readsNondata split tr c l l' z r hl.symm
  rw [hf, hr]
  change _ * (_ * _) = _ * (_ * gadgetInputs split tr c bundleCNOT
    (tensorTracks (fun _ (_ : Unit) => 1) (fun z _ => cnotLowerTrack z)) l' (z,()))
  ac_rfl

/-- The literal fixed resource amplitude at all its physical input and
retained endpoint coordinates. It depends on no live data or reference. -/
noncomputable def controlledResourceCipher {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v)
    (out : Fin 4 → Report v) : ℂ :=
  ∑ z, (∏ i : BellResourceSite (controlledInputSites split tr),
    cipherBasis v π (packetData p q i.1) (z i) (a i)) * selectedCNOTResource split tr π output c z out

/-- The initialized physical packet amplitude is a literal product of the
two live input ciphertext blocks and the independently supplied resource. -/
theorem encodeControlledBellInput_factor {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits 2 → Ref → ℂ) (a : Fin 8 → BellRecord v) (out : Fin 4 → Report v) (r : Ref) :
    let slots := controlledInputSites split tr
    let word := packetData (fun i => (a i).1) (fun i => (a i).2)
    encodeBellPairs v 8 π p q
      (controlledBellInput split tr π output c bundleCNOT (fun z t => ψ (bitsEquiv 2 z) t)
        (fun z _ => cnotLowerTrack z)) a (out,r) =
      encodeRegister v 2 π (packetData p q ∘ slots) ψ (word ∘ slots) r *
        controlledResourceCipher split tr π p q output c (fun i => word i.1) out := by
  dsimp only
  rw [show controlledBellInput split tr π output c bundleCNOT (fun z t => ψ (bitsEquiv 2 z) t)
      (fun z _ => cnotLowerTrack z) =
      (fun l t => ψ ((bellPacketSplit (controlledInputSites split tr) l).1) t.2 *
        selectedCNOTResource split tr π output c ((bellPacketSplit (controlledInputSites split tr) l).2) t.1)
    from funext fun l => funext fun t => controlledBellInput_factor split tr π output c ψ l t.1 t.2]
  exact encodeBellPairs_selected_factor (controlledInputSites split tr) π p q (fun s t => ψ s t.2)
    (fun b t => selectedCNOTResource split tr π output c b t.1) a (out,r)


/-- Insert the two live data ciphertext blocks at the specified Bell-packet
positions, retain the unrelated blocks, and physically read the Bell packets. -/
noncomputable def physicalControlledCNOTAt {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (inState : RegisterBasis v n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (down : Fin 2 → Report v) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  let slots := controlledInputSites split tr
  measureRawPairs v 8 (fun u (t : (Fin 4 → Report v) × Ref) =>
    let packet := packetData (fun i => (u i).1) (fun i => (u i).2)
    inState ((selectedRegister select (Report v)).symm (packet ∘ slots, fun j => a j.1)) t.2 *
      controlledResourceCipher split tr π p q output c (fun i => packet i.1) t.1)
    raw (joinCipherTracks tr (a ∘ select) down,r)

/-- A physical Bell read of the actual packet product has the same amplitude
as the encoded logical gadget input, for every raw report and lower word. -/
theorem physicalControlledCNOTAt_eq_measure {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    physicalControlledCNOTAt select split tr π p q output c (encodeRegister v n π k ψ) raw down a r =
      measureRawPairs v 8 (encodeBellPairs v 8 π p q
        (controlledBellInput split tr π output c bundleCNOT
          (fun z t => focusSelectedRegister select π k ψ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z)))
        raw (joinCipherTracks tr (a ∘ select) down,(fun j => a j.1,r)) := by
  let other := fun j : {j : Fin n // j ∉ Set.range select} => a j.1
  let φ := focusSelectedRegister select π k ψ
  let slots := controlledInputSites split tr
  let B := controlledBellInput split tr π output c bundleCNOT
    (fun z t => φ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z)
  have hPacket (u : Fin 8 → BellRecord v) (out : Fin 4 → Report v) (s : Ref) :
      let word := packetData (fun i => (u i).1) (fun i => (u i).2)
      encodeRegister v n π k ψ ((selectedRegister select (Report v)).symm (word ∘ slots, other)) s *
        controlledResourceCipher split tr π p q output c (fun i => word i.1) out =
      encodeBellPairs v 8 π p q B u (out,(other,s)) := by
    have h := encodeControlledBellInput_factor split tr π p q output c φ u out (other,s)
    dsimp only at h ⊢
    rw [encodeRegister_select select, h, hkeys]
    simp only [Function.comp_def, selectedRegister_symm_used, selectedRegister_symm_unused, slots]
    rfl
  unfold physicalControlledCNOTAt measureRawPairs
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  exact hPacket _ _ _

/-- Literal physical Bell consumption of an independent controlled-CNOT
resource is exactly the selected logical gate, with all raw and discarded
basis indices retained. -/
theorem physicalControlledCNOTAt_factor {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (hb : decodeBellPairs v 8 π p q raw = some b)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    physicalControlledCNOTAt select split tr π p q output c (encodeRegister v n π k ψ) raw down a r =
      controlledCNOTRawScalar split tr π p q output c raw b down *
        encodeRegister v n π (controlledRegisterKeys select split tr π k output c b)
          (if c then logicalCNOTAt select ψ else ψ) a r := by
  rw [physicalControlledCNOTAt_eq_measure select split tr π k p q output c hkeys]
  exact controlledCNOTRegister_raw select split tr π k p q output c ψ raw b hb a down r

set_option maxHeartbeats 1000000 in
/-- The literal physical branch has zero amplitude whenever the strict Bell
decoder rejects its original raw report. -/
theorem physicalControlledCNOTAt_reject {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (hb : decodeBellPairs v 8 π p q raw = none)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    physicalControlledCNOTAt select split tr π p q output c (encodeRegister v n π k ψ) raw down a r = 0 := by
  rw [physicalControlledCNOTAt_eq_measure select split tr π k p q output c hkeys]
  exact measureRawPairs_reject_zero v 8 π p q _ raw _ hb

end QSampVerif.TrapCode
