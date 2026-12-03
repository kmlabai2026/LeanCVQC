import Theorems.Lem_QSampVerif_ProtocolTargetFrozenResources
import Theorems.Lem_QSampVerif_ProtocolTargetHistorySupport
import Theorems.Lem_QSampVerif_ProtocolTargetInitialGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection
open scoped BigOperators Classical

/-- The actual wires of the original roster jobs at or beyond the
current chronological resource boundary. -/
def targetFutureWires {v depth ambient : ℕ} {jobs : List PreparationTreeKind}
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (cut : ℕ) : Set (Fin ambient) :=
  {w | ∃ a : PreparedRosterAddress v depth jobs, cut ≤ a.1.val ∧ global a = w}

theorem targetFutureWires_antitone {v depth ambient : ℕ} {jobs : List PreparationTreeKind}
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) :
    Antitone (targetFutureWires global) := by
  intro a b hab w
  rintro ⟨p,hp,rfl⟩
  exact ⟨p,hab.trans hp,rfl⟩

theorem targetOlderWire_not_future {v depth ambient : ℕ} {jobs : List PreparationTreeKind}
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) {cut : ℕ}
    (a : PreparedRosterAddress v depth jobs) (h : a.1.val < cut) : global a ∉ targetFutureWires global cut := by
  rintro ⟨p,hp,he⟩
  have hp' := global.injective he
  exact (Nat.not_le_of_lt h) (hp' ▸ hp)

theorem targetInstructionRosterBase_mono (lam : ℕ) (C : TargetCircuit) :
    Monotone (targetInstructionRosterBase lam C) := by
  intro i k h
  unfold targetInstructionRosterBase
  apply Nat.add_le_add_left
  exact ((List.take_prefix_take_left (l := compiledTargetWord lam C) h).flatMap _).length_le

/-- Active resource wires are in the original roster block at or
after the current instruction. Retired jobs in those blocks may
retain their measured basis bits outside the active footprint. -/
theorem targetActiveFutureWires_subset {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (hWithin : TargetResourceWithin global support) (i : ℕ) :
    targetActiveFutureWires support i ⊆ targetFutureWires global (targetInstructionRosterBase lam C i) := by
  rintro w ⟨g,hg,hw⟩
  obtain ⟨a,ha,_,he⟩ := hWithin g w hw
  exact ⟨a,(targetInstructionRosterBase_mono lam C hg).trans ha,he⟩

/-- The remaining quantum resource product reads only the future
resource packets used by target commands. -/
theorem targetRemainingResources_futureWires {ambient lam : ℕ} {C : TargetCircuit}
    (resources : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (hResource : ∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resources i x = resources i y)
    (i : ℕ) (x y : Qubits ambient)
    (hEqual : ∀ j ∈ targetActiveFutureWires support i, x j = y j) :
    targetRemainingResources resources i x = targetRemainingResources resources i y := by
  unfold targetRemainingResources
  apply Finset.prod_congr rfl
  intro g hg
  apply hResource g x y
  intro w hw
  exact hEqual w ⟨g,(Finset.mem_filter.mp hg).2,hw⟩

/-- At a successful gate boundary, the physical core consists of the
exact compiled encoded data, the actual original unused resources, and
the retired history with no dependence on those later resource wires. -/
def TargetPhysicalBoundary {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (resources : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (π : Equiv.Perm (Positions v)) (i : ℕ)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (φ : QState ambient) : Prop :=
  let out := chart.place.trans global
  let future := targetActiveFutureWires support i
  ∃ history : AmbientPacketReference out → ℂ,
    (∀ r s : AmbientPacketReference out, (∀ j : {j : Fin ambient // j ∉ Set.range out},
      j.val ∉ future → r j = s j) → history r = history s) ∧
    φ = fun x => targetRemainingResources resources i x *
      ambientPacketState out (fun a r =>
        encodeRegister v _ π pads (fun b (_ : Unit) => targetLogicalStateAt lam C i b) a () * history r) x

/-- At the terminal boundary the future product is empty. The same
ordered live state is ready for the exact compiled terminal Born law. -/
theorem targetPhysicalBoundary_terminal {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (resources : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (π : Equiv.Perm (Positions v))
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (compiledTargetWord lam C).length) (protocolPreparationJobs lam C))
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (φ : QState ambient)
    (h : TargetPhysicalBoundary global resources support π (compiledTargetWord lam C).length chart pads φ) :
    ∃ history : AmbientPacketReference (chart.place.trans global) → ℂ,
      φ = ambientPacketState (chart.place.trans global) (encodeRegister v _ π pads (fun b r =>
        (RealInstr.run (compiledTargetWord lam C) (fun _ => false) b : ℂ) * history r)) := by
  obtain ⟨history,_,hState⟩ := h
  refine ⟨history,?_⟩
  rw [hState,targetRemainingResources_end]
  funext x
  simp only [Pi.one_apply,one_mul,ambientPacketState]
  rw [show (fun b (_ : Unit) => targetLogicalStateAt lam C (compiledTargetWord lam C).length b) =
    (fun b (_ : Unit) => (RealInstr.run (compiledTargetWord lam C) (fun _ => false) b : ℂ))
    from funext fun b => funext fun _ => targetLogicalStateAt_end lam C b]
  rw [mul_comm]
  symm
  let log (b : Qubits (ambientWidth C.n (targetTicketBits lam C))) (_ : Unit) :=
    (RealInstr.run (compiledTargetWord lam C) (fun _ => false) b : ℂ)
  change encodeRegister v _ π pads (fun b r => log b () * history r) _ _ = _
  rw [show (fun b r => log b () * history r) = (fun b r => history r * log b ()) from
    funext fun b => funext fun r => mul_comm _ _]
  exact encodeRegister_mulRef _ _ _ _ log (fun _ => ()) history _ _

/-- The encoded logical zero is the product of the original single
authenticated zero packets in logical wire order. -/
theorem targetInitialEncoded_product {v logical : ℕ} (π : Equiv.Perm (Positions v))
    (pads : RegisterKeys v logical) (a : RegisterBasis v logical) :
    encodeRegister v logical π pads (fun x (_ : Unit) => zeroState logical x) a () =
      ∏ q, cipherBasis v π (pads q) false (a q) := by
  unfold encodeRegister
  rw [Finset.sum_eq_single (fun _ : Fin logical => false)]
  · simp [zeroState]
  · intro x _ h
    simp [zeroState,h]
  · simp

/-- The exact initialized joint product from the original preparation
gives the zero-th physical invariant for the frozen resource family. -/
theorem targetInitialPhysical_ofJoint {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (resources : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (π : Equiv.Perm (Positions v))
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (φ : QState ambient) :
    let chart := targetInitialLiveGeometry v depth lam C
    let place := chart.place.trans global
    let future := targetActiveFutureWires support 0
    ∀ history : AmbientPacketReference place → ℂ,
      (∀ r s : AmbientPacketReference place, (∀ j : {j : Fin ambient // j ∉ Set.range place},
        j.val ∉ future → r j = s j) → history r = history s) →
      (∀ x : Qubits ambient, φ x = targetRemainingResources resources 0 x *
        (∏ q, cipherBasis v π (pads q) false ((ambientPacketBasis place x).1 q)) * history (ambientPacketBasis place x).2) →
      TargetPhysicalBoundary global resources support π 0 chart pads φ := by
  intro chart place future history hSupport hInput
  refine ⟨history,hSupport,?_⟩
  funext x
  rw [hInput]
  change _ = targetRemainingResources resources 0 x *
    (encodeRegister v _ π pads (fun b (_ : Unit) => targetLogicalStateAt lam C 0 b) (ambientPacketBasis place x).1 () *
      history (ambientPacketBasis place x).2)
  rw [show (fun b (_ : Unit) => targetLogicalStateAt lam C 0 b) =
    (fun b (_ : Unit) => zeroState _ b) from funext fun b => funext fun _ => congrFun (targetLogicalStateAt_zero lam C) b,
    targetInitialEncoded_product,mul_assoc]

end QSampVerif
