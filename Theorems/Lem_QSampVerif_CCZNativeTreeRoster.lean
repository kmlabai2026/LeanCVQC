import Theorems.Lem_QSampVerif_CCZNativeTreeOrder
import Theorems.Lem_QSampVerif_CCZUseHonestChronology
import Theorems.Lem_QSampVerif_GadgetWholePair

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open CCZInjection Distillation

/-- The exact fresh packet types of the Section 10 block. The order is
outer input rows, X and Z checks, H resources, ordered pair resources,
and lower zero inputs. Incoming child triples have their own addresses. -/
abbrev CCZNodeAuxPacket := (Fin 3 × Fin 14) ⊕ ((Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 9) ⊕
  ((Fin 67 × Fin 2) ⊕ ((Fin 14 × Fin 3 × GadgetEndpoint 2) ⊕ (Fin 14 × Fin 3 × Fin 2)))))

namespace CCZNodeAuxPacket

def outer (r : Fin 3) (i : Fin 14) : CCZNodeAuxPacket := .inl (r,i)
def checkX (r c : Fin 3) : CCZNodeAuxPacket := .inr (.inl (r,c))
def checkZ (r : Fin 3) (c : Fin 9) : CCZNodeAuxPacket := .inr (.inr (.inl (r,c)))
def hadamard (j : Fin 67) (s : Fin 2) : CCZNodeAuxPacket := .inr (.inr (.inr (.inl (j,s))))
def gadget (i : Fin 14) (g : Fin 3) (j : GadgetEndpoint 2) : CCZNodeAuxPacket :=
  .inr (.inr (.inr (.inr (.inl (i,g,j)))))
def lower (i : Fin 14) (g : Fin 3) (j : Fin 2) : CCZNodeAuxPacket :=
  .inr (.inr (.inr (.inr (.inr (i,g,j)))))

/-- The paper's 56 injection H calls are followed by the 11 decoder
H calls. Both sets use the same original one-pass resource roster. -/
def hadamardRoster : (Fin 14 × Fin 4) ⊕ Fin 11 ≃ Fin 67 :=
  (finProdFinEquiv.sumCongr (Equiv.refl (Fin 11))).trans finSumFinEquiv

def useH (i : Fin 14) (g : Fin 4) (s : Fin 2) : CCZNodeAuxPacket :=
  hadamard (hadamardRoster (.inl (i,g))) s

def decoderH (g : Fin 11) (s : Fin 2) : CCZNodeAuxPacket := hadamard (hadamardRoster (.inr g)) s

theorem hadamardRoster_use (i : Fin 14) (g : Fin 4) :
    (hadamardRoster (.inl (i,g))).val = 4*i.val+g.val := by
  change g.val+4*i.val = _
  omega

theorem hadamardRoster_decode (g : Fin 11) : (hadamardRoster (.inr g)).val = 56+g.val := rfl

theorem useH_ne_decoderH (i : Fin 14) (g : Fin 4) (j : Fin 11) (s t : Fin 2) :
    useH i g s ≠ decoderH j t := by
  intro h
  simp only [useH,decoderH,hadamard,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
  have hn := hadamardRoster.injective h.1
  cases hn

theorem card : Fintype.card CCZNodeAuxPacket = 1640 := by
  simp [CCZNodeAuxPacket,Fintype.card_sum,Fintype.card_prod,GadgetEndpoint,GadgetSlot]

/-- The selected original member's second-layer upper output endpoint.
The public member bit fixes this address; its packet is on the second
endpoint, where the private first-endpoint selector swap does not act. -/
def upper (i : Fin 14) (g : Fin 3) (member : Bool) (r : Fin 2) : CCZNodeAuxPacket :=
  gadget i g ((member,false,false,r),1)

end CCZNodeAuxPacket

/-- One fixed physical allocation for the tree. Every child triple is
either an original ordered leaf or a former block's retained endpoint. -/
abbrev CCZTreePacket (depth : ℕ) := (Fin (14^depth) × Fin 3) ⊕ (CCZTreeNode depth × CCZNodeAuxPacket)

theorem cczTreePacket_card (depth : ℕ) :
    Fintype.card (CCZTreePacket depth) = 3*14^depth + 1640*((14^depth-1)/13) := by
  change Fintype.card ((Fin (14^depth) × Fin 3) ⊕ (CCZTreeNode depth × CCZNodeAuxPacket)) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,CCZNodeAuxPacket.card,cczTreeNode_card]
  simp only [Fintype.card_fin]
  omega

namespace CCZNodeAuxPacket

/-- Physical wire labels selected by one literal injection instruction.
Bell consumption replaces each working label by its original sourced
endpoint, and an ordinary X/Z read deletes its working label. -/
def routeUseInstruction {A : Type*} (hadamard : Fin 4 → A) (upper : Fin 3 → Fin 2 → A)
    (current : Fin 6 → Option A) : NativeUseInstruction → Fin 6 → Option A
  | .cnot _ _ _ | .pauli _ _ _ _ => current
  | .hadamard i g => Function.update current i (some (hadamard g))
  | .measure i _ _ => Function.update current i none
  | .controlledCNOT g i j _ _ => Function.update (Function.update current i (some (upper g 0))) j (some (upper g 1))

/-- The active live packet of an injection at outer coordinate `i`.
Each of the three retained wires comes from a different use resource. -/
def useOutput (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) : CCZNodeAuxPacket :=
  ![upper i 1 (member 1) 0, upper i 2 (member 2) 0, useH i 3 1] r

/-- Feed the actual chronological use word through the physical packet
address updates. All three survivors come from their stated original
endpoints, while every remaining logical role was physically read. -/
theorem nativeUseInstructions_route {A : Type*} (i : Fin 14) (member : Fin 3 → Bool)
    (place : CCZNodeAuxPacket → A) (current : Fin 6 → Option A) (w : Fin 6) :
    nativeUseInstructions.foldl (routeUseInstruction (fun g => place (useH i g 1))
      (fun g r => place (upper i g (member g) r))) current w =
      if h : w.val < 3 then some (place (useOutput member i ⟨w.val,h⟩)) else none := by
  fin_cases w <;> rfl

theorem useOutput_injective (member : Fin 14 → Fin 3 → Bool) :
    Function.Injective (fun p : Fin 3 × Fin 14 => useOutput (member p.2) p.2 p.1) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  fin_cases r <;> fin_cases s <;>
    simp [useOutput,upper,gadget,useH,hadamard,hadamardRoster.injective.eq_iff] at h ⊢ <;> tauto

end CCZNodeAuxPacket

end QSampVerif.TriorthogonalCCZ
