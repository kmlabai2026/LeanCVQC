import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZAuxPadGeometry
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromePadTape
import Theorems.Lem_QSampVerif_ProtocolTargetCompleteCCZPads

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev PadPair (v : ℕ) := Report v × Report v
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Aux (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × TargetCCZAuxPacket

private def fourRootGadgetCNOTs : List (Fin 2 ↪ Fin 32) :=
  [useAddressPair (13 : Fin 32) 15 (by decide),useAddressPair 29 31 (by decide)]

/-- The two original terminal CNOTs permute the entire root pad table of a gadget job. -/
def originalFourRootPacketDecoration (v : ℕ) (k : PreparationTreeKind) :
    (Fin k.logicalWires → PadPair v) ≃ (Fin k.logicalWires → PadPair v) :=
  match k with
  | .cnotPair =>
    let e := Equiv.piCongrRight (fun _ : Fin 32 => padComponents (Positions v))
    e.trans ((addressedCnotKeysEquiv id fourRootGadgetCNOTs).trans e.symm)
  | .zero | .plus | .hadamard | .ccz => Equiv.refl _

private def originalFourRootRegisterDecoration (v : ℕ) : (k : PreparationTreeKind) →
    RegisterKeys v k.logicalWires → RegisterKeys v k.logicalWires
  | .cnotPair => gadgetTerminalPacketKeys
  | .zero | .plus | .hadamard | .ccz => id

theorem originalFourRootPacketDecoration_apply (v : ℕ) (k : PreparationTreeKind)
    (keys : Fin k.logicalWires → PadPair v) (packet : Fin k.logicalWires) :
    padComponents (Positions v) (originalFourRootPacketDecoration v k keys packet) =
      originalFourRootRegisterDecoration v k (padComponents (Positions v) ∘ keys) packet := by
  cases k <;> rfl

/-- Reindex a root word into its packet keys after the original Four terminal decoration. -/
def originalFourRootDecoratedPacketPads (k : PreparationTreeKind) (v : ℕ) :
    Key (k.resourceRows v) ≃ (Fin k.logicalWires → PadPair v) :=
  (originalFourRootPacketPads k v).trans (originalFourRootPacketDecoration v k)

theorem originalFourRootDecoratedPacketPads_replayed (k : PreparationTreeKind) (v depth : ℕ)
    (bank : List (Str × List Str)) (r : Fin k.logicalWires) :
    padComponents (Positions v) (originalFourRootDecoratedPacketPads k v (distillationReplayKey
      (k.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth) r) =
      nativePreparedPacketKeys k v bank 0 depth r := by
  let p := distillationReplayKey (k.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
  let raw := originalFourRootPacketPads k v p
  have h : padComponents (Positions v) ∘ raw = distillationReplayPacketKey (k.distillationOrientation v) bank 0 depth :=
    funext fun i => (originalFourRootPacketPads_apply k v p i).trans (congrFun (PreparationTreeKind.binaryResourcePads_replayed k v bank 0 depth) i)
  have hDec := originalFourRootPacketDecoration_apply v k raw r
  rw [h] at hDec
  exact hDec.trans (by cases k <;> rfl)

/-- Decompose the unreleased original Four keys into their actual decorated packet coordinates. -/
def targetOriginalFourOtherPacketPads (v depth lam : ℕ) (C : TargetCircuit) :
    TargetOriginalFourOtherPads v depth lam C ≃ (TargetOriginalFourOtherPacket v depth lam C → PadPair v) :=
  (Equiv.piCongrRight fun j : TargetOriginalFourOtherJob v depth lam C =>
    originalFourRootDecoratedPacketPads ((Jobs lam C)[originalRosterJobIndex (Jobs lam C) j.val]) v).trans
      (Equiv.piCurry fun _ _ => PadPair v).symm

private def splitPadCoordinates {α β S : Type} (e : α ↪ β) :
    (β → S) ≃ ((α → S) × ({b : β // b ∉ Set.range e} → S)) :=
  (Equiv.piEquivPiSubtypeProd (fun b => b ∈ Set.range e) (fun _ => S)).trans
    ((Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl S)).prodCongr (Equiv.refl _))

private theorem splitPadCoordinates_first {α β S : Type} (e : α ↪ β) (p : β → S) (a : α) :
    (splitPadCoordinates e p).1 a = p (e a) := rfl

private theorem splitPadCoordinates_other {α β S : Type} (e : α ↪ β) (p : β → S)
    (a : {a : β // a ∉ Set.range e}) : (splitPadCoordinates e p).2 a = p a.val := rfl

/-- The unused internal Four roots remain in the same coordinate table after opening the target auxiliaries. -/
abbrev TargetOriginalFourInternalPackets (v depth lam : ℕ) (C : TargetCircuit) :=
  {r : TargetOriginalFourOtherPacket v depth lam C // r ∉ Set.range (targetOriginalCCZAuxFourPackets v depth lam C)}

/-- Exact independent coordinates of the uniform original retained Four mask. The physical target's
zero, H, and unopened CCZ auxiliary keys are separate from the measured Section 10 packet masks. -/
def targetOriginalFourCompletePadSplit (v depth lam : ℕ) (C : TargetCircuit) :
    TargetOriginalFourRootPads v lam C ≃
      (((Fin (ambientWidth C.n (targetTicketBits lam C)) → PadPair v) ×
        (TargetHadamardIndex lam C → PadPair v × PadPair v)) ×
        ((Aux lam C → PadPair v) × (TargetOriginalFourInternalPackets v depth lam C → PadPair v))) :=
  (targetOriginalFourRootPadSplit v depth lam C).trans ((Equiv.refl _).prodCongr
    ((targetOriginalFourOtherPacketPads v depth lam C).trans
       (splitPadCoordinates (targetOriginalCCZAuxFourPackets v depth lam C))))

theorem targetOriginalFourCompletePadSplit_auxiliary (v depth lam : ℕ) (C : TargetCircuit)
    (p : TargetOriginalFourRootPads v lam C) (i : TargetCCZIndex lam C) (q : TargetCCZAuxPacket) :
    let j := targetOriginalCCZAuxFourPackets v depth lam C (i,q)
    let k := (Jobs lam C)[originalRosterJobIndex (Jobs lam C) j.1.val]
    (targetOriginalFourCompletePadSplit v depth lam C p).2.1 (i,q) =
      originalFourRootDecoratedPacketPads k v (p j.1.val) j.2 := by
  intro j k
  let p' := (targetOriginalFourRootPadSplit v depth lam C p).2
  let w := targetOriginalFourOtherPacketPads v depth lam C p'
  have h := splitPadCoordinates_first (targetOriginalCCZAuxFourPackets v depth lam C) w (i,q)
  have h' := targetOriginalFourRootPadSplit_other v depth lam C p j.1
  have h'' := congrArg (fun p => originalFourRootDecoratedPacketPads k v p j.2) h'
  exact h.trans h''

theorem targetOriginalFourCompletePadSplit_internal (v depth lam : ℕ) (C : TargetCircuit)
    (p : TargetOriginalFourRootPads v lam C) (j : TargetOriginalFourInternalPackets v depth lam C) :
    let k := (Jobs lam C)[originalRosterJobIndex (Jobs lam C) j.val.1.val]
    (targetOriginalFourCompletePadSplit v depth lam C p).2.2 j =
      originalFourRootDecoratedPacketPads k v (p j.val.1.val) j.val.2 := by
  intro k
  let p' := (targetOriginalFourRootPadSplit v depth lam C p).2
  let w := targetOriginalFourOtherPacketPads v depth lam C p'
  have h := splitPadCoordinates_other (targetOriginalCCZAuxFourPackets v depth lam C) w j
  have h' := targetOriginalFourRootPadSplit_other v depth lam C p j.val.1
  have h'' := congrArg (fun p => originalFourRootDecoratedPacketPads k v p j.val.2) h'
  exact h.trans h''

end
end QSampVerif
