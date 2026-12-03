import Theorems.Lem_QSampVerif_CCZNativeDecoderCommands

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2150000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

noncomputable def outerDecoderPlace : Fin 42 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.decoderInputPacket member) P.place

private theorem decoderFresh_outsideOuterDecoder (g : Fin 11) (s : Fin 2) (j : Fin (3*7^v)) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),j) ∉ Set.range (P.outerDecoderPlace node member) := by
  rintro ⟨⟨r,q⟩,h⟩
  have hp := congrArg Prod.fst (P.place.injective h)
  change node.decoderInputPacket member r = _ at hp
  rw [← node.decoderWorkingPackets_zero member] at hp
  exact CCZNodeAuxPacket.decoderPacketAfter_ne_fresh_before (member node) g 0 (Nat.zero_le _) (finProdFinEquiv.symm r) s
    (congrArg Prod.snd (Sum.inr.inj hp))

/-- One representative of an inverse-decoder spectator fiber. -/
noncomputable def outerDecoderFiberBase (r : AmbientPacketReference (P.outerDecoderPlace node member)) : Qubits ambient :=
  (ambientPacketBasis (P.outerDecoderPlace node member)).symm (0,r)

private theorem outerDecoderFiberBase_agrees (x : Qubits ambient) (j : Fin ambient)
    (hj : j ∉ Set.range (P.outerDecoderPlace node member)) :
    P.outerDecoderFiberBase node member (ambientPacketBasis (P.outerDecoderPlace node member) x).2 j = x j := by
  let q := P.outerDecoderPlace node member
  let z := P.outerDecoderFiberBase node member (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  have h := ambientPacketBasis_unused q z ⟨j,hj⟩
  rw [hz] at h
  exact h.symm

private theorem outerDecoderFiberBase_future (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys 0 (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.decoderFutureAmplitude node π keys 0 x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro g _
  have h (s : Fin 2) : P.decoderPacketReport (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) (.inr (node,CCZNodeAuxPacket.decoderH g s)) =
      P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g s)) := by
    funext p
    unfold decoderPacketReport
    exact congrArg packetBit (P.outerDecoderFiberBase_agrees node member x _
      (P.decoderFresh_outsideOuterDecoder node member g s (finProdFinEquiv p)))
  unfold decoderFreshAmplitude
  rw [h 0,h 1]

private theorem outerDecoderWorkingReport (x : Qubits ambient) :
    P.decoderWorkingReport node member 0 x = (ambientPacketBasis (P.outerDecoderPlace node member) x).1 := by
  funext r p
  rw [ambientPacketBasis_used]
  unfold decoderWorkingReport decoderPacketReport
  rw [node.decoderWorkingPackets_zero member]
  rfl

/-- The actual outer inverse-CNOT command rotates the authenticated live
register and leaves the whole unused decoder bank coherent. -/
theorem outerDecoderEval_boundary {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ)
    (hMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x) :
    runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
      (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) =
      P.decoderBoundaryAmplitude node member memory π keys raw 0 (runThreeBlockCnot outerDecoderGates φ) := by
  let q := P.outerDecoderPlace node member
  let κ (r : AmbientPacketReference q) :=
    let z := P.outerDecoderFiberBase node member r
    (memory z,P.decoderFutureAmplitude node π keys 0 z)
  have hκ (x : Qubits ambient) : κ (ambientPacketBasis q x).2 = (memory x,P.decoderFutureAmplitude node π keys 0 x) :=
    Prod.ext (hMemory x) (P.outerDecoderFiberBase_future node member π keys x)
  have hEmb (f : RegisterBasis v 42 → Ref → ℂ) :
      P.decoderBoundaryAmplitude node member memory π keys raw 0 f =
        ambientPacketState q (fun a r => f a (κ r).1 * (κ r).2) := by
    funext x
    unfold decoderBoundaryAmplitude ambientPacketState
    have h : P.decoderReportsMatch node member raw 0 x := fun g hg => False.elim (Nat.not_lt_zero g.val hg)
    dsimp only
    rw [if_pos h,hκ,P.outerDecoderWorkingReport node member]
  let layers : Layered ambient := (nativeOuterDecoderEval q).circ
  change runLayered layers (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) = _
  have hRun : runLayered layers (ambientPacketState q (fun a r => φ a (κ r).1 * (κ r).2)) =
      ambientPacketState q (runThreeBlockCnot outerDecoderGates (fun a r => φ a (κ r).1 * (κ r).2)) :=
    nativeOuterDecoderEval_run q _
  rw [hEmb φ,hRun,hEmb (runThreeBlockCnot outerDecoderGates φ)]
  funext x
  change runThreeBlockCnot outerDecoderGates (fun a r => φ a (κ r).1 * (κ r).2)
      (ambientPacketBasis q x).1 (ambientPacketBasis q x).2 =
    runThreeBlockCnot outerDecoderGates φ (ambientPacketBasis q x).1 (κ (ambientPacketBasis q x).2).1 *
      (κ (ambientPacketBasis q x).2).2
  rw [runThreeBlockCnot_eq_word,runThreeBlockCnot_eq_word]
  have h (L : List (Fin 2 ↪ Fin 42)) (f : RegisterBasis v 42 → Ref → ℂ) :
      runAddressedCnotCipher id L (fun a r => f a (κ r).1 * (κ r).2) =
        fun a r => runAddressedCnotCipher id L f a (κ r).1 * (κ r).2 := by
    induction L generalizing f with
    | nil => rfl
    | cons l ls ih => exact ih (physicalCNOTAt l f)
  rw [h]

/-- The literal inverse decoder and its eleven literal H commands produce
an accepted keyed magic triple on the exact packets retained for the parent. -/
theorem honestFinalDecoder_retained {Ref : Type*} (memory : Qubits ambient → Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (hOuterMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x)
    (hBellMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hAccepted : decoderFramePrefix π keys raw (runThreeBlockCnotKeys outerDecoderGates k) 11 = some (final,c)) :
    let φ := encodeRegister v 42 π k (fun a r =>
      let p := transversalBasis a
      PauliBinary.sign (parity p.1 p.2.1 p.2.2) * encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r)
    let out := P.decoderCommandPrefix node member split tracks raw
      (runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
        (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ)) 11
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, (∀ g, P.decoderBasisBellReport node member g x = raw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        out x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * η (memory x)) * outside rest) := by
  intro φ out
  have h := P.outerDecoderEval_boundary node member memory π keys raw φ hOuterMemory
  let layers : Layered ambient := (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
  have hState : runThreeBlockCnot outerDecoderGates φ =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η) :=
    decodeThreeBlockPhaseCipher_decodedPhaseInput π k η
  change runLayered layers (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) =
    P.decoderBoundaryAmplitude node member memory π keys raw 0 (runThreeBlockCnot outerDecoderGates φ) at h
  have hOut : out = P.decoderProjectedPrefix node member raw
      (P.decoderBoundaryAmplitude node member memory π keys raw 0
        (encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η))) 11 := by
    change P.decoderCommandPrefix node member split tracks raw
      (runLayered layers (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ)) 11 = _
    rw [h,hState,P.decoderCommandPrefix_eq node member split tracks]
  rw [hOut]
  exact P.decoderProjectedFull_retained_factor node member memory π keys raw _ final c η hBellMemory hAccepted

/-- Wires untouched by the complete literal inverse decoder and its
eleven Bell commands. -/
abbrev NativeDecoderMemory :=
  {j : Fin ambient // j ∉ Set.range (P.outerDecoderPlace node member) ∧
    ∀ g, j ∉ Set.range (P.decoderBellPlace node member g)} → Bool

def decoderMemoryWord (x : Qubits ambient) : P.NativeDecoderMemory node member := fun i => x i.1

theorem decoderMemoryWord_outer (x : Qubits ambient) :
    P.decoderMemoryWord node member (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.decoderMemoryWord node member x := by
  funext i
  exact P.outerDecoderFiberBase_agrees node member x i.1 i.2.1

theorem decoderMemoryWord_bell (g : Fin 11) (x : Qubits ambient) :
    P.decoderMemoryWord node member (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = P.decoderMemoryWord node member x := by
  funext i
  exact P.decoderFiberBase_agrees node member g x i.1 (i.2.2 g)

/-- The native clock's outer inverse command is exactly the coherent CNOT
operation at the start of `honestFinalDecoder_retained`. -/
theorem roundEval_outerDecoder_eq
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    P.roundEval split tracks node member ⟨142,by decide⟩ = nativeOuterDecoderEval (P.outerDecoderPlace node member) := rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
