import Theorems.Lem_QSampVerif_ProtocolCCZOriginalLiveRound
import Theorems.Lem_QSampVerif_ProtocolCCZRootBlockDisjoint

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9400
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

/-- The physical slot of an original Section 10 packet in the common global pad store. -/
def ledgerPadSlot (a : Fin (cczRootJobIndices R.jobs).length × CCZTreePacket depth) : ℕ :=
  (R.rootAt a.1).layout.packetPadSlot a.2

theorem ledgerPadSlot_injective : Function.Injective R.ledgerPadSlot := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases he : i = j
  · subst j
    exact Prod.ext rfl ((R.rootAt i).layout.packetPadSlot_injective h)
  · let P := (R.rootAt i).layout
    let Q := (R.rootAt j).layout
    let zero : Fin (3*7^v) := ⟨0,by positivity⟩
    have hw : P.place (a,zero) = Q.place (b,zero) := Fin.ext h
    exact ((Set.disjoint_left.mp (R.rootAt_disjoint i j he)) ⟨(a,zero),rfl⟩ ⟨(b,zero),hw.symm⟩).elim

/-- Read a packet's original prepared fallback pad at its native ledger role. -/
def ledgerPacketPad (a : Fin (cczRootJobIndices R.jobs).length × CCZTreePacket depth) : Pad (Positions v) :=
  (R.rootAt a.1).layout.originalPacketPad a.2 (R.rootAt a.1).keyDigits

/-- The fallback at a ledger packet's actual physical address is its own original prepared pad. -/
def ledgerFallback (slot : ℕ) : Pad (Positions v) :=
  if h : ∃ a, R.ledgerPadSlot a = slot then R.ledgerPacketPad h.choose else ⟨0,0⟩

attribute [local irreducible] ledgerPacketPad in
theorem ledgerFallback_packet (j : Fin (cczRootJobIndices R.jobs).length) (a : CCZTreePacket depth) :
    R.ledgerFallback (R.ledgerPadSlot (j,a)) = R.ledgerPacketPad (j,a) := by
  have h : ∃ p, R.ledgerPadSlot p = R.ledgerPadSlot (j,a) := ⟨(j,a),rfl⟩
  have he := R.ledgerPadSlot_injective h.choose_spec
  unfold ledgerFallback
  rw [dif_pos h,he]

/-- The native root slot of one actual Section 10 round. -/
def roundRoot (clock : ℕ) (h : clock < R.horizon) : Fin (cczRootJobIndices R.jobs).length :=
  ⟨(cczDistillationRoundAddress depth clock).1,(R.address_bounds clock h).1⟩

/-- A continuation reads and updates the packet anchors of its remaining original nodes.
This set includes the possible original member choices and forgets all unrelated slots. -/
def suffixPadSlots (start : ℕ) : Set ℕ :=
  {w | ∃ (clock : ℕ) (_hTime : start ≤ clock) (h : clock < R.horizon)
    (member : CCZPublicMembers depth) (a : CCZTreePacket depth),
    a ∈ (R.nodeAt clock h).honestNodePackets member ∧ R.ledgerPadSlot (R.roundRoot clock h,a) = w}

theorem suffixPadSlots_packet (start clock : ℕ) (hTime : start ≤ clock) (h : clock < R.horizon)
    (member : CCZPublicMembers depth) (a : CCZTreePacket depth) (ha : a ∈ (R.nodeAt clock h).honestNodePackets member) :
    R.ledgerPadSlot (R.roundRoot clock h,a) ∈ R.suffixPadSlots start := ⟨clock,hTime,h,member,a,ha,rfl⟩

/-- All packet anchors used by this actual round lie in the specified live set. -/
def coversRoundPadSlots (slots : Set ℕ) (clock : ℕ) (state : NativeCCZKeyState v) : Prop :=
  ∀ h : clock < R.horizon,
    let j := R.roundRoot clock h
    let member := cczStateMembers (j.val*cczDistillationNodes depth) state.verifierState
    ∀ a ∈ (R.nodeAt clock h).honestNodePackets member, R.ledgerPadSlot (j,a) ∈ slots

theorem suffixPadSlots_coversRound (slots : Set ℕ) (start clock : ℕ) (hTime : start ≤ clock)
    (hSlots : R.suffixPadSlots start ⊆ slots) (state : NativeCCZKeyState v) :
    R.coversRoundPadSlots slots clock state :=
  fun h a ha => hSlots (R.suffixPadSlots_packet start clock hTime h _ a ha)

end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun
