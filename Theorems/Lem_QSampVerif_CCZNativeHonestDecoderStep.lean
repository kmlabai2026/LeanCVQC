import Theorems.Lem_QSampVerif_CCZNativeDecoderLivePlacement
import Theorems.Lem_QSampVerif_NativePlacedHonestHadamard

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (g : Fin 11)

def decoderHData : Fin 42 := finProdFinEquiv (decoderHadamardWire g)

noncomputable def decoderBellPlace : Fin 2 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place

noncomputable def decoderPacketReport (x : Qubits ambient) (j : CCZTreePacket depth) : Report v :=
  fun p => packetBit (x (P.place (j,finProdFinEquiv p)))

/-- The working register read from the actual original physical packet bank. -/
noncomputable def decoderWorkingReport (completed : Fin 12) (x : Qubits ambient) : RegisterBasis v 42 :=
  fun j => P.decoderPacketReport x (node.decoderWorkingPackets member completed j)

private theorem bellRole_first : cczDecoderBellPacket node member g 1 = .inr (node,CCZNodeAuxPacket.decoderH g 0) := by
  change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = _
  rw [cczDecoderBellPacketChoice_first]

private theorem decoderRecipient_offBell : ∀ j : Fin (3*7^v),
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g 1),j) ∉ Set.range (P.decoderBellPlace node member g) := by
  intro j
  rintro ⟨⟨r,t⟩,h⟩
  have hp := congrArg Prod.fst (P.place.injective h)
  change cczDecoderBellPacket node member g r = _ at hp
  fin_cases r
  · change cczDecoderBellPacket node member g 0 = _ at hp
    rw [← node.decoderWorkingPackets_Bell_data member g] at hp
    exact node.decoderWorkingPackets_ne_fresh member g _ 1 hp
  · change cczDecoderBellPacket node member g 1 = _ at hp
    rw [bellRole_first node member g] at hp
    have hh := congrArg Prod.snd (Sum.inr.inj hp)
    change CCZNodeAuxPacket.decoderH g 0 = CCZNodeAuxPacket.decoderH g 1 at hh
    cases hh

private theorem decoderOther_offBell (a : Off (decoderHData g)) : ∀ j : Fin (3*7^v),
    P.place (node.decoderWorkingPackets member (g.castAdd 1) a.1,j) ∉ Set.range (P.decoderBellPlace node member g) := by
  intro j
  rintro ⟨⟨r,t⟩,h⟩
  have hp := congrArg Prod.fst (P.place.injective h)
  change cczDecoderBellPacket node member g r = _ at hp
  fin_cases r
  · change cczDecoderBellPacket node member g 0 = _ at hp
    rw [← node.decoderWorkingPackets_Bell_data member g] at hp
    exact a.2 ((node.decoderWorkingPackets member (g.castAdd 1)).injective hp).symm
  · change cczDecoderBellPacket node member g 1 = _ at hp
    rw [bellRole_first node member g] at hp
    exact node.decoderWorkingPackets_ne_fresh member g a.1 0 hp.symm

/-- The actual recipient and all still-live working packets are unmeasured
spectators of the Bell command at this stage. -/
noncomputable def decoderHSpectators {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (r : AmbientPacketReference (P.decoderBellPlace node member g)) : Report v × (Off (decoderHData g) → Report v) × Ref :=
  (fun p => packetBit (r ⟨P.place (.inr (node,CCZNodeAuxPacket.decoderH g 1),finProdFinEquiv p),
      P.decoderRecipient_offBell node member g _⟩),
    fun a p => packetBit (r ⟨P.place (node.decoderWorkingPackets member (g.castAdd 1) a.1,finProdFinEquiv p),
      P.decoderOther_offBell node member g a _⟩),memory r)

/-- The honest ciphertext supplied before this decoder command: a coherent
working register, and the single fresh authenticated H pair on its two
original physical endpoints. -/
noncomputable def decoderHInput {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v 42 → Ref → ℂ) : QState ambient :=
  ambientHonestHadamardState (P.decoderBellPlace node member g) (decoderHData g)
    (P.decoderHSpectators node member g memory) π first second φ

/-- This is the literal factor from the original physical working register
and the two fresh physical resource endpoints at that report cut. -/
theorem decoderHInput_at {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v 42 → Ref → ℂ)
    (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    P.decoderHInput node member g memory π first second φ x =
      φ (P.decoderWorkingReport node member (g.castAdd 1) x) (memory b.2) * encryptedHadamardResource v π first second
        (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 0)))
        (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 1))) := by
  intro b
  let s := P.decoderHSpectators node member g memory b.2
  have hWork : (splitAt (decoderHData g) (Report v)).symm (b.1 0,s.2.1) =
      P.decoderWorkingReport node member (g.castAdd 1) x := by
    funext j
    by_cases h : j = decoderHData g
    · subst j
      rw [splitAt_symm_same]
      funext p
      rw [show b.1 0 p = _ from ambientPacketBasis_used (P.decoderBellPlace node member g) x 0 p]
      unfold decoderWorkingReport decoderHData
      rw [node.decoderWorkingPackets_Bell_data]
      rfl
    · exact splitAt_symm_off (decoderHData g) (b.1 0) s.2.1 ⟨j,h⟩
  have hFirst : b.1 1 = P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 0)) := by
    funext p
    rw [show b.1 1 p = _ from ambientPacketBasis_used (P.decoderBellPlace node member g) x 1 p]
    change packetBit (x (P.place (cczDecoderBellPacket node member g 1,finProdFinEquiv p))) = _
    rw [bellRole_first]
    rfl
  change φ ((splitAt (decoderHData g) (Report v)).symm (b.1 0,s.2.1)) s.2.2 *
    encryptedHadamardResource v π first second (b.1 1) s.1 = _
  rw [hWork,hFirst]
  rfl

private theorem decoderH_postWorking {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    let s := P.decoderHSpectators node member g memory b.2
    (splitAt (decoderHData g) (Report v)).symm (s.1,s.2.1) = P.decoderWorkingReport node member g.succ x := by
  intro b s
  funext j
  by_cases h : j = decoderHData g
  · subst j
    rw [splitAt_symm_same]
    unfold decoderWorkingReport
    rw [node.decoderWorkingPackets_next]
    unfold decoderHData
    rw [Function.update_self]
    rfl
  · have he := splitAt_symm_off (decoderHData g) s.1 s.2.1 ⟨j,h⟩
    change (splitAt (decoderHData g) (Report v)).symm (s.1,s.2.1) j = _ at he
    rw [he]
    unfold decoderWorkingReport
    rw [node.decoderWorkingPackets_next]
    rw [Function.update_of_ne (show j ≠ finProdFinEquiv (decoderHadamardWire g) from h)]
    rfl

/-- At the original scheduled decoder Bell command, the output of the
physical read is the honest addressed H branch on the next live register. -/
theorem decoderH_run_physical {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v 42 → Ref → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    let raw := (b.1 0,b.1 1)
    runLayered (nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)).circ
      (P.decoderHInput node member g memory π first second φ) x =
      physicalHadamardAt v 42 π (decoderHData g) first second raw φ
        (P.decoderWorkingReport node member g.succ x) (memory b.2) := by
  intro b raw
  have h := nativeBellReadEval_honestHadamardAt (P.decoderBellPlace node member g) (decoderHData g)
    (P.decoderHSpectators node member g memory) π first second φ x
  dsimp only at h
  rw [P.decoderH_postWorking node member g memory x] at h
  exact h

/-- The same result for the exact command emitted by `roundEval`, with its
strict report outcome and authenticated next working register. -/
theorem roundEval_decoderH_honestFactor {Ref : Type*} (memory : AmbientPacketReference (P.decoderBellPlace node member g) → Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (round : Fin cczDistillationNodeRounds)
    (hRound : cczDistillationRoundAt round = .decoderH g)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (keys : RegisterKeys v 42)
    (ψ : Qubits 42 → Ref → ℂ) (x : Qubits ambient) :
    let b := ambientPacketBasis (P.decoderBellPlace node member g) x
    let raw := (b.1 0,b.1 1)
    let next := P.decoderWorkingReport node member g.succ x
    P.roundEval split tracks node member round = nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g) ∧
      runLayered (nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)).circ
        (P.decoderHInput node member g memory π first second (encodeRegister v 42 π keys ψ)) x =
        match decodeBell v π (keys (decoderHData g)) first raw with
        | none => 0
        | some b' => authenticatedHadamardCoeff v π (keys (decoderHData g)) first second raw b' *
            encodeRegister v 42 π (Function.update keys (decoderHData g) (absorbLogicalFrame π second b'.1 b'.2))
              (logicalHadamardAt (decoderHData g) ψ) next (memory b.2) := by
  intro b raw next
  refine ⟨by rw [CCZGlobalPreparationLayout.roundEval,hRound]; rfl,?_⟩
  exact (P.decoderH_run_physical node member g memory π first second (encodeRegister v 42 π keys ψ) x).trans
    (physicalHadamardAt_factor v 42 π keys (decoderHData g) first second raw ψ next (memory b.2))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
