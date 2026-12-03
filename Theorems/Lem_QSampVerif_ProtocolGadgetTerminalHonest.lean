import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPacketKeys
import Theorems.Lem_QSampVerif_GadgetMaskedMember
import Theorems.Lem_QSampVerif_GadgetIndexedCNOT
import Theorems.Lem_QSampVerif_ProtocolPreparationTrapEncoding
import Theorems.Lem_QSampVerif_TriorthogonalNativePhysicalCNOT

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation GardenHose PauliBinary TriorthogonalCCZ
open scoped Classical Matrix

private abbrev GadgetRows (v : ℕ) := PreparationTreeKind.cnotPair.resourceRows v
private abbrev BasisWord (n : ℕ) := Fin n → ZMod 2
private abbrev BasisKey (n : ℕ) := BasisWord n × BasisWord n

/-- The literal two-member terminal CNOT transports the physical root's
arbitrary Pauli mask, preserving any coherent amplitude on the unacted-on
ambient coordinates. -/
theorem gadgetTerminalEval_authenticated {v ambient : ℕ} (place : Fin (GadgetRows v) ↪ Fin ambient)
    (keys : RegisterKeys v 32) (bare : BasisWord (GadgetRows v) → ℂ) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    runLayered (gadgetTerminalEval v place).circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x => (wordPadMatrix (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)) *ᵥ
        (bare ∘ (gadgetTerminalLayer v).pullback)) ((bitsEquiv _).symm (x ∘ place)) * η x := by
  funext x
  change Qubits ambient at x
  let u := (bitsEquiv (GadgetRows v)).symm (x ∘ place)
  let w := (bitsEquiv (GadgetRows v)) ((gadgetTerminalLayer v).pullback u)
  let y := Steane.replaceBits place x w
  let ψ (x : Qubits ambient) := (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare)
    ((bitsEquiv _).symm (x ∘ place)) * η x
  have hY : η y = η x := hη y x (fun i hi => Steane.replaceBits_outside _ _ _ _ hi)
  have hRead : y ∘ place = w := funext fun i => Steane.replaceBits_inside _ _ _ _
  change runLayered (gadgetTerminalCircuit v place) ψ x = _
  rw [gadgetTerminalCircuit_run]
  change (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (y ∘ place)) * η y = _
  rw [hY,hRead,Equiv.symm_apply_apply]
  have hFrame := congrFun ((gadgetTerminalLayer v).wordPad (flattenGadgetPacketKeys keys) bare) u
  change (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((gadgetTerminalLayer v).pullback u) =
    (wordPadMatrix ((gadgetTerminalLayer v).padUpdate (flattenGadgetPacketKeys keys)) *ᵥ
      (bare ∘ (gadgetTerminalLayer v).pullback)) u at hFrame
  rw [hFrame,gadgetTerminalPacketKeys_flat]

/-- The trap permutation commutes with the actual transversal terminal
CNOT. It changes the Pauli-free member chart without altering the public
physical command or its two controlled tracks. -/
theorem gadgetTerminalEval_honestPair {v ambient : ℕ} (place : Fin (GadgetRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) (keys : RegisterKeys v 32) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let bare := gadgetWholePairPhysicalAmplitudes layout order false
    let issued := gadgetTerminalEval v place
    runLayered issued.circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x => (wordPadMatrix (flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)) *ᵥ
        (bare ∘ (gadgetTerminalLowerCNOT layout 0 1 (by decide)).pullback))
          ((bitsEquiv _).symm (x ∘ place)) * η x := by
  intro layout bare issued
  have h := gadgetTerminalEval_authenticated place keys bare η hη
  have hC : (gadgetTerminalLowerCNOT layout 0 1 (by decide)).pullback = (gadgetTerminalLayer v).pullback := by
    funext x
    exact gadgetTerminalLowerCNOT_permuteEndpoints (gadgetTerminalLayout v) π 0 1 (by decide) x
  change runLayered (gadgetTerminalEval v place).circ _ = _
  rw [h,hC]

/-- A whole ordered pair emerges as the two independently keyed
decorated controlled resources on their original member coordinates. -/
theorem gadgetTerminalEval_honestMemberProduct {v ambient : ℕ} (place : Fin (GadgetRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) (keys : RegisterKeys v 32) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let bare := gadgetWholePairPhysicalAmplitudes layout order false
    let k := flattenGadgetPacketKeys (gadgetTerminalPacketKeys keys)
    runLayered (gadgetTerminalEval v place).circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x =>
        let word := (bitsEquiv _).symm (x ∘ place)
        (∏ m : Bool, wordGadgetMemberPad (splitGadgetMembers layout k.1 m) (splitGadgetMembers layout k.2 m)
          (gadgetMemberPhysicalAmplitudes (m ^^ order) false ∘ memberTerminalCnot 0 1)
          (splitGadgetMembers layout word m)) * η x := by
  intro layout bare k
  have hr := gadgetTerminalEval_honestPair place π order keys η hη
  refine hr.trans ?_
  funext x
  change Qubits ambient at x
  let word := (bitsEquiv (GadgetRows v)).symm (x ∘ place)
  let f := bare ∘ (gadgetTerminalLowerCNOT layout 0 1 (by decide)).pullback
  let g (b : Bool) : GadgetMemberBasis v 2 → ℂ :=
    gadgetMemberPhysicalAmplitudes (b ^^ order) false ∘ memberTerminalCnot 0 1
  have h (u : BasisWord (GadgetRows v)) : f u = ∏ b : Bool, g b (splitGadgetMembers layout u b) := by
    dsimp only [f,bare,g,Function.comp_apply]
    simp only [gadgetWholePairPhysical_memberFactors,splitGadgetMembers_terminal]
  exact congrArg (fun a : ℂ => a * η x) (wordPad_splitGadgetMembers layout k f g h word)

private theorem terminalMember_masks {v : ℕ} (π : Equiv.Perm (Fin (3*7^v)))
    (keys : RegisterKeys v 32) (m : Bool) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let p (e : GadgetMemberEndpoint 2) := keys (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2))
    (splitGadgetMembers layout (flattenGadgetPacketKeys keys).1 m,
      splitGadgetMembers layout (flattenGadgetPacketKeys keys).2 m) =
    (nativeGadgetMemberBasis (PreparationTreeKind.reportPerm v π) (fun e => (p e).x),
      nativeGadgetMemberBasis (PreparationTreeKind.reportPerm v π) (fun e => (p e).z)) := by
  intro layout pads
  let e : Fin 32 × Fin (3*7^v) ≃ Fin (GadgetRows v) := finProdFinEquiv
  apply Prod.ext <;> funext ⟨p,j⟩
  · change flatTrapReport (keys (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).1).x
      (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).2 =
      flatTrapReport ((pads p).x ∘ PreparationTreeKind.reportPerm v π) j
    rw [Equiv.symm_apply_apply]
    unfold flatTrapReport PreparationTreeKind.reportPerm
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  · change flatTrapReport (keys (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).1).z
      (e.symm (e (PreparationTreeKind.cnotGadgetEndpoints ((m,p.1),p.2),π j))).2 =
      flatTrapReport ((pads p).z ∘ PreparationTreeKind.reportPerm v π) j
    rw [Equiv.symm_apply_apply]
    unfold flatTrapReport PreparationTreeKind.reportPerm
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl

/-- The literal post-four-ary decoration gives both of the prepared
controlled resources in the indexed ciphertext chart used by Section 10
and Section 11, with the actual terminal key update built into the output. -/
theorem gadgetTerminalEval_honestIndexedPair {v ambient : ℕ} (place : Fin (GadgetRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) (keys : RegisterKeys v 32) (η : QState ambient)
    (hη : ∀ x y : Qubits ambient, (∀ j, j ∉ Set.range place → x j = y j) → η x = η y) :
    let layout := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    let bare := gadgetWholePairPhysicalAmplitudes layout order false
    let final := gadgetTerminalPacketKeys keys
    runLayered (gadgetTerminalEval v place).circ (fun x =>
      (wordPadMatrix (flattenGadgetPacketKeys keys) *ᵥ bare) ((bitsEquiv _).symm (x ∘ place)) * η x) =
      fun x =>
        (∏ m : Bool, indexedCipherColumn (PreparationTreeKind.reportPerm v π)
          (fun e : GadgetMemberEndpoint 2 => final (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2)))
          (decoratedRoutedMember (m ^^ order) 0 1)
          (fun e p => packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),finProdFinEquiv p)))))) * η x := by
  intro layout bare final
  refine (gadgetTerminalEval_honestMemberProduct place π order keys η hη).trans ?_
  funext x
  let word := (bitsEquiv (GadgetRows v)).symm (x ∘ place)
  apply congrArg (fun a : ℂ => a * η x)
  apply Finset.prod_congr rfl
  intro m _
  let pad (e : GadgetMemberEndpoint 2) := final (PreparationTreeKind.cnotGadgetEndpoints ((m,e.1),e.2))
  let a (e : GadgetMemberEndpoint 2) (p : Positions v) :=
    packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),finProdFinEquiv p))))
  have hWord : splitGadgetMembers layout word m =
      nativeGadgetMemberBasis (PreparationTreeKind.reportPerm v π) a := by
    funext ⟨e,j⟩
    change packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),π j)))) =
      packetBit (x (place (gadgetTerminalLayout v (((m,e.1),e.2),
        finProdFinEquiv (PreparationTreeKind.reportPerm v π (finProdFinEquiv.symm j))))))
    simp only [PreparationTreeKind.reportPerm,Equiv.trans_apply,Equiv.apply_symm_apply]
  have he := terminalMember_masks π final m
  change wordGadgetMemberPad (splitGadgetMembers layout (flattenGadgetPacketKeys final).1 m)
    (splitGadgetMembers layout (flattenGadgetPacketKeys final).2 m)
    (gadgetMemberPhysicalAmplitudes (m ^^ order) false ∘ memberTerminalCnot 0 1)
    (splitGadgetMembers layout word m) = indexedCipherColumn (PreparationTreeKind.reportPerm v π)
      pad (decoratedRoutedMember (m ^^ order) 0 1) a
  rw [show splitGadgetMembers layout (flattenGadgetPacketKeys final).1 m = _ from congrArg Prod.fst he,
    show splitGadgetMembers layout (flattenGadgetPacketKeys final).2 m = _ from congrArg Prod.snd he,
    hWord,indexedCipherColumn_decoratedRoutedMember (m ^^ order) 0 1 (by decide)]

/-- A genuine literal terminal decoration has one zero-padded raw report.
The accepted outcome is the same coherent ciphertext as the native
execution, with no further normalization or resampling. -/
theorem gadgetTerminalEval_rawReport {v ambient reports : ℕ} (place : Fin (GadgetRows v) ↪ Fin ambient)
    (x : Qubits ambient) :
    HonestSourceEval.evalReport (gadgetTerminalEval v place) reports x = 0 := rfl

end QSampVerif
