import Theorems.Lem_QSampVerif_TriorthogonalHonestCNOT
import Theorems.Lem_QSampVerif_TriorthogonalHonestTransversal
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix

private def unbit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem unbit_xor (a b : Bool) : unbit (xor a b) = unbit b + unbit a := by decide +revert

private def blockWord (a : Qubits 42) (r : Fin 3) : Physical :=
  fun i => unbit (a (transversalAddress i r))

private def packWords (p : Fin 3 → Physical) : Blocks Physical := (p 0,p 1,p 2)

private theorem transversalBasis_blocks (a : Qubits 42) :
    transversalBasis a = packWords (blockWord a) := rfl

private def chooseOuterCnot (r : Fin 3) (g : OuterCnot) : Fin 2 ↪ Fin 42 :=
  useAddressPair (transversalAddress g.1.1 r) (transversalAddress g.1.2 r)
    (fun e => g.2 (congrArg Prod.snd (finProdFinEquiv.injective e)))

private def outerBasisUpdate (r : Fin 3) (g : OuterCnot) (a : Qubits 42) : Qubits 42 :=
  Function.update a (transversalAddress g.1.2 r)
    (xor (a (transversalAddress g.1.1 r)) (a (transversalAddress g.1.2 r)))

/-- A CNOT within one block changes exactly its binary word, and every
other encoded block stays in its existing register coordinates. -/
private theorem blockWord_cnot (r : Fin 3) (g : OuterCnot) (a : Qubits 42) :
    blockWord (outerBasisUpdate r g a) =
      Function.update (blockWord a) r (cnotRow g.1 (blockWord a r)) := by
  funext s i
  by_cases hs : s = r
  · subst s
    rw [Function.update_self]
    by_cases hi : i = g.1.2
    · subst i
      simp only [blockWord, outerBasisUpdate, cnotRow, Function.update_self, unbit_xor]
    · have hn : transversalAddress i r ≠ transversalAddress g.1.2 r :=
        fun e => hi (congrArg Prod.snd (finProdFinEquiv.injective e))
      simp only [blockWord, outerBasisUpdate, cnotRow, Function.update_of_ne hi, Function.update_of_ne hn]
  · have hn : transversalAddress i s ≠ transversalAddress g.1.2 r :=
      fun e => hs (congrArg Prod.fst (finProdFinEquiv.injective e))
    simp only [blockWord, outerBasisUpdate, Function.update_of_ne hs, Function.update_of_ne hn]

private noncomputable abbrev blockCnotLogical {Ref : Type*} (r : Fin 3) :=
  runAddressedCnotLogical (Ref := Ref) (chooseOuterCnot r)

private abbrev blockCnotPhysical {Ref : Type*} {v : ℕ} (r : Fin 3) :=
  runAddressedCnotCipher (Ref := Ref) (v := v) (chooseOuterCnot r)

private noncomputable abbrev blockCnotKeys {v : ℕ} (r : Fin 3) :=
  runAddressedCnotKeys (v := v) (chooseOuterCnot r)

private theorem blockCnotPhysical_factor {Ref : Type*} {v : ℕ} (r : Fin 3) (gs : List OuterCnot)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (ψ : Qubits 42 → Ref → ℂ) :
    blockCnotPhysical r gs (encodeRegister v 42 π k ψ) =
      encodeRegister v 42 π (blockCnotKeys r gs k) (blockCnotLogical r gs ψ) :=
  runAddressedCnotCipher_factor (chooseOuterCnot r) gs π k ψ

private theorem blockCnotLogical_words {Ref : Type*} (r : Fin 3) (gs : List OuterCnot)
    (φ : (Fin 3 → Physical) → Ref → ℂ) :
    blockCnotLogical r gs (fun a t => φ (blockWord a) t) =
      fun a t => φ (Function.update (blockWord a) r
        ((gs.reverse.map Subtype.val).foldl (fun p g => cnotRow g p) (blockWord a r))) t := by
  induction gs generalizing φ with
  | nil =>
    funext a t
    change _ = φ (Function.update (blockWord a) r (blockWord a r)) t
    rw [Function.update_eq_self]
    rfl
  | cons g gs ih =>
    let F := fun (p : Fin 3 → Physical) (t : Ref) => φ (Function.update p r (cnotRow g.1 (p r))) t
    have h : logicalCNOTAt (chooseOuterCnot r g) (fun a t => φ (blockWord a) t) =
        (fun a t => F (blockWord a) t) := by
      funext a t
      change φ (blockWord (outerBasisUpdate r g a)) t = _
      rw [blockWord_cnot]
    simp only [blockCnotLogical, runAddressedCnotLogical, List.foldl_cons]
    change blockCnotLogical r gs (logicalCNOTAt (chooseOuterCnot r g) (fun a t => φ (blockWord a) t)) = _
    rw [h, ih]
    funext a t
    simp only [F, Function.update_self, Function.update_idem, List.reverse_cons,
      List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

/-- Literal block-major schedule through the existing 42 physical ciphertexts. -/
def runThreeBlockCnot {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (f : RegisterBasis v 42 → Ref → ℂ) : RegisterBasis v 42 → Ref → ℂ :=
  blockCnotPhysical 2 gs (blockCnotPhysical 1 gs (blockCnotPhysical 0 gs f))

/-- Packet addresses of the three-block CNOT word, in block-major order. -/
def threeBlockCNOTWord (gs : List OuterCnot) : List (Fin 2 ↪ Fin 42) :=
  gs.map (chooseOuterCnot 0) ++ gs.map (chooseOuterCnot 1) ++ gs.map (chooseOuterCnot 2)

theorem runThreeBlockCnot_eq_word {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (f : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot gs f = runAddressedCnotCipher id (threeBlockCNOTWord gs) f := by
  simp only [runThreeBlockCnot, threeBlockCNOTWord, blockCnotPhysical,
    runAddressedCnotCipher, List.foldl_append, List.foldl_map, id_eq]

noncomputable def runThreeBlockCnotKeys {v : ℕ} (gs : List OuterCnot)
    (k : RegisterKeys v 42) : RegisterKeys v 42 :=
  blockCnotKeys 2 gs (blockCnotKeys 1 gs (blockCnotKeys 0 gs k))

theorem runThreeBlockCnotKeys_eq_word {v : ℕ} (gs : List OuterCnot) (k : RegisterKeys v 42) :
    runThreeBlockCnotKeys gs k = runAddressedCnotKeys id (threeBlockCNOTWord gs) k := by
  simp only [runThreeBlockCnotKeys, threeBlockCNOTWord, blockCnotKeys,
    runAddressedCnotKeys, List.foldl_append, List.foldl_map, id_eq]

/-- The literal three-block CNOT schedule on an arbitrary joint amplitude
acts by the independently certified row pullback of all three blocks. -/
theorem runThreeBlockCnot_factor {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (φ : Blocks Physical → Ref → ℂ) :
    runThreeBlockCnot gs (encodeRegister v 42 π k (fun a t => φ (transversalBasis a) t)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys gs k) (fun a t =>
        let f p := (gs.reverse.map Subtype.val).foldl (fun x g => cnotRow g x) p
        let p := transversalBasis a
        φ (f p.1,f p.2.1,f p.2.2) t) := by
  unfold runThreeBlockCnot runThreeBlockCnotKeys
  simp only [blockCnotPhysical_factor, transversalBasis_blocks]
  congr 1
  let f p := (gs.reverse.map Subtype.val).foldl (fun x g => cnotRow g x) p
  have h0 := blockCnotLogical_words 0 gs (fun p t => φ (packWords p) t)
  have h1 := blockCnotLogical_words 1 gs (fun p t => φ (packWords (Function.update p 0 (f (p 0)))) t)
  have h2 := blockCnotLogical_words 2 gs (fun p t =>
    φ (packWords (Function.update (Function.update p 1 (f (p 1))) 0 (f (p 0)))) t)
  rw [h0,h1]
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  rw [h2]
  funext a t
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), packWords]
  rfl


/-- Both encoder and decoder words are applied in the original three data
block slots, with all underlying trap masks retained. -/
theorem runThreeBlockCnot_decoder {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (φ : Blocks Physical → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a t => φ (transversalBasis a) t)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k)
        (fun a t =>
          let p := transversalBasis a
          φ (p.1 ᵥ* encoderMatrix,p.2.1 ᵥ* encoderMatrix,p.2.2 ᵥ* encoderMatrix) t) := by
  refine (runThreeBlockCnot_factor _ π k φ).trans ?_
  apply congrArg (encodeRegister v 42 π _)
  funext x r
  have h (p : Physical) : (outerDecoderGates.reverse.map Subtype.val).foldl (fun a g => cnotRow g a) p =
      p ᵥ* encoderMatrix := by
    rw [List.map_reverse, outerDecoderGates_erase, encoderCnots_action]
  simp only [h]

theorem runThreeBlockCnot_encoder {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (φ : Blocks Physical → Ref → ℂ) :
    runThreeBlockCnot outerEncoderGates (encodeRegister v 42 π k (fun a t => φ (transversalBasis a) t)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates k)
        (fun a t =>
          let p := transversalBasis a
          φ (p.1 ᵥ* decoderMatrix,p.2.1 ᵥ* decoderMatrix,p.2.2 ᵥ* decoderMatrix) t) := by
  refine (runThreeBlockCnot_factor _ π k φ).trans ?_
  apply congrArg (encodeRegister v 42 π _)
  funext x r
  have h (p : Physical) : (outerEncoderGates.reverse.map Subtype.val).foldl (fun a g => cnotRow g a) p =
      p ᵥ* decoderMatrix := by
    rw [outerEncoderGates, List.reverse_reverse, outerDecoderGates_erase, decoderCnots_action]
  simp only [h]

/-- The literal 42-wire basis grouped into the three physical outer
decoder blocks without moving individual packet sites. -/
def decoderPacketChart (v : ℕ) : RegisterBasis v 42 ≃ (Fin 3 → Packets (Positions v)) :=
  (Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (Equiv.refl _)).trans
    (Equiv.curry _ _ _)

theorem decoderPacketChart_apply (v : ℕ) (a : RegisterBasis v 42) (r : Fin 3) (j : Fin 14) :
    decoderPacketChart v a r j = a (transversalAddress j r) := rfl

private theorem chart_packetUpdate {v : ℕ} (r : Fin 3) (g : OuterCnot) (a : RegisterBasis v 42) :
    decoderPacketChart v (Function.update a (transversalAddress g.1.2 r)
      (a (transversalAddress g.1.2 r) + a (transversalAddress g.1.1 r))) =
      Function.update (decoderPacketChart v a) r (packetCNOT g.1 (decoderPacketChart v a r)) := by
  funext s i
  by_cases hs : s = r
  · subst s
    rw [Function.update_self]
    by_cases hi : i = g.1.2
    · subst i
      simp only [decoderPacketChart_apply,packetCNOT,Function.update_self]
    · have hn : transversalAddress i r ≠ transversalAddress g.1.2 r :=
        fun e => hi (congrArg Prod.snd (finProdFinEquiv.injective e))
      simp only [decoderPacketChart_apply,packetCNOT,Function.update_of_ne hi,Function.update_of_ne hn]
  · have hn : transversalAddress i s ≠ transversalAddress g.1.2 r :=
      fun e => hs (congrArg Prod.fst (finProdFinEquiv.injective e))
    simp only [decoderPacketChart_apply,Function.update_of_ne hs,Function.update_of_ne hn]

private theorem blockCnotPhysical_packets {Ref : Type*} {v : ℕ} (r : Fin 3) (gs : List OuterCnot)
    (φ : (Fin 3 → Packets (Positions v)) → Ref → ℂ) :
    blockCnotPhysical r gs (fun a t => φ (decoderPacketChart v a) t) =
      fun a t => φ (Function.update (decoderPacketChart v a) r
        ((gs.reverse.map Subtype.val).foldl (fun p g => packetCNOT g p) (decoderPacketChart v a r))) t := by
  induction gs generalizing φ with
  | nil =>
    funext a t
    change _ = φ (Function.update (decoderPacketChart v a) r (decoderPacketChart v a r)) t
    rw [Function.update_eq_self]
    rfl
  | cons g gs ih =>
    let F := fun (p : Fin 3 → Packets (Positions v)) (t : Ref) => φ (Function.update p r (packetCNOT g.1 (p r))) t
    have h : physicalCNOTAt (chooseOuterCnot r g) (fun a t => φ (decoderPacketChart v a) t) =
        (fun a t => F (decoderPacketChart v a) t) := by
      funext a t
      change φ (decoderPacketChart v (Function.update a (transversalAddress g.1.2 r)
        (a (transversalAddress g.1.2 r) + a (transversalAddress g.1.1 r)))) t = _
      rw [chart_packetUpdate]
    change blockCnotPhysical r gs (physicalCNOTAt (chooseOuterCnot r g) (fun a t => φ (decoderPacketChart v a) t)) = _
    rw [h, ih]
    funext a t
    simp only [F, Function.update_self, Function.update_idem, List.reverse_cons,
      List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

private theorem runThreeBlockCnot_packets {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (φ : (Fin 3 → Packets (Positions v)) → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    runThreeBlockCnot gs (fun b t => φ (decoderPacketChart v b) t) a r =
      φ (fun j => (gs.reverse.map Subtype.val).foldl (fun p g => packetCNOT g p) (decoderPacketChart v a j)) r := by
  unfold runThreeBlockCnot
  let f (p : Packets (Positions v)) := (gs.reverse.map Subtype.val).foldl (fun x g => packetCNOT g x) p
  have h0 := blockCnotPhysical_packets 0 gs φ
  have h1 := blockCnotPhysical_packets 1 gs (fun p t => φ (Function.update p 0 (f (p 0))) t)
  have h2 := blockCnotPhysical_packets 2 gs (fun p t =>
    φ (Function.update (Function.update p 1 (f (p 1))) 0 (f (p 0))) t)
  rw [h0,h1]
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
  rw [h2]
  simp only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  apply congrArg (fun p => φ p r)
  funext j
  fin_cases j <;> simp [f]

private theorem reversePacketDecoder {ι : Type*} (p : Packets ι) (u : ι) :
    packetColumn (decoderCnots.reverse.foldl (fun a g => packetCNOT g a) p) u =
      packetColumn p u ᵥ* encoderMatrix := by
  rw [packetCNOT_fold_column,encoderCnots_action]

/-- The actual 177 addressed decoder CNOTs have the physical packet
pullback of the certified encoder matrix on every inner site, for
arbitrary ciphertext amplitudes outside the honest codespace. -/
theorem runThreeBlockCnot_decoder_pullback {Ref : Type*} {v : ℕ}
    (φ : RegisterBasis v 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    runThreeBlockCnot outerDecoderGates φ a r =
      φ ((decoderPacketChart v).symm (fun j l u => ((packetColumn (decoderPacketChart v a j) u) ᵥ* encoderMatrix) l)) r := by
  let E := decoderPacketChart v
  let F (p : Fin 3 → Packets (Positions v)) := φ (E.symm p)
  have hF : (fun b t => F (E b) t) = φ := by
    funext b t
    simp [F]
  have h := runThreeBlockCnot_packets outerDecoderGates F a r
  rw [hF] at h
  apply h.trans
  apply congrArg (fun p => F p r)
  funext j l u
  rw [List.map_reverse,outerDecoderGates_erase]
  exact congrFun (reversePacketDecoder (E a j) u) l

/-- The exact decoded phase-state pair beneath the updated trap encoding
after the complete three-block inverse CNOT synthesis. -/
theorem decodeThreeBlockPhaseCipher {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (encodeRegister v 42 π k (fun a r =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r)) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k)
        (fun a r =>
          let p := transversalBasis a
          let l := (decoderLogicals p.1,decoderLogicals p.2.1,decoderLogicals p.2.2)
          if (decoderZeros p.1,decoderZeros p.2.1,decoderZeros p.2.2) = 0 then
            ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
              ((phaseResourceColumn (logicalColumn l 0) : ℂ) *
                (phaseResourceColumn (logicalColumn l 1) : ℂ) * η r)
          else 0) := by
  let F := fun (p : Blocks Physical) (r : Ref) =>
    PauliBinary.sign (parity p.1 p.2.1 p.2.2) *
      encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r
  refine (runThreeBlockCnot_decoder π k F).trans ?_
  apply congrArg (encodeRegister v 42 π _)
  funext a r
  exact honestDecodedPhaseColumns η (transversalBasis a) r

end QSampVerif.TriorthogonalCCZ
