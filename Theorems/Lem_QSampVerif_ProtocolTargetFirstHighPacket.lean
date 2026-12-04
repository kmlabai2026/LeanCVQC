import Theorems.Lem_QSampVerif_ProtocolTargetReadPadTape
import Theorems.Lem_QSampVerif_NativePacketDirectResponse
import Theorems.Lem_QSampVerif_NativePreparedPacketPauliHistory
import Theorems.Lem_QSampVerif_CCZNativeFaultHistory
import Theorems.Lem_QSampVerif_CCZNativeShiftedTrapDecode

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Matrix Classical MatrixOrder ComplexOrder

/-- The H, native CCZ and terminal Z descriptors select their actual
packet Pauli bases. All choices here use public schedule coordinates. -/
noncomputable def TargetReadRound.faultGroup : TargetReadRound → NativeUseGroup
  | .hadamard _ => .hadamard 0
  | .ccz _ s => nativeUseLayerGroup s
  | .terminalZ _ => .direct 1

private theorem targetRoundPadWidth_group (v : ℕ) (r : TargetReadRound) :
    targetRoundPadWidth v (some r) = r.faultGroup.width v := by
  cases r <;> rfl

private abbrev RoundLabel (v : ℕ) (r : Option TargetReadRound) :=
  NativeMeasuredWord (targetRoundPadWidth v r) × NativeMeasuredWord (targetRoundPadWidth v r)

private def targetRoundFaultPacket : Option TargetReadRound → Type
  | some r => r.faultGroup.FaultPacket
  | none => Empty

private noncomputable def targetRoundFaultBasis :
    (r : Option TargetReadRound) → targetRoundFaultPacket r → MeasurementBasis
  | some r => nativeUseFaultBasis r.faultGroup
  | none => fun p => p.elim

private noncomputable def targetRoundFault (v : ℕ) :
    (r : Option TargetReadRound) → RoundLabel v r → targetRoundFaultPacket r → Pad (Positions v)
  | some r => fun q => nativeUseFaultPacket v r.faultGroup
      ((Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (targetRoundPadWidth_group v r))) q)
  | none => fun _ p => p.elim

private noncomputable def targetRoundFaultSupport (v : ℕ)
    (r : Option TargetReadRound) (q : RoundLabel v r) (p : targetRoundFaultPacket r) : Finset (Positions v) :=
  (targetRoundFaultBasis r p).flipSupport (targetRoundFault v r q p)

private abbrev TargetLabelTape (v lam : ℕ) (C : TargetCircuit) :=
  ∀ i : Fin (targetReadRounds lam C).length, RoundLabel v ((targetReadRounds lam C)[i.val]?)

private def targetRoundLowWeight (v : ℕ) (r : Option TargetReadRound) (q : RoundLabel v r) : Prop :=
  ∀ p : targetRoundFaultPacket r, (targetRoundFaultSupport v r q p).card < 3^v

private theorem targetRoundLowWeight_iff_group (v : ℕ) (r : TargetReadRound)
    (q : RoundLabel v (some r)) :
    targetRoundLowWeight v (some r) q ↔ nativeUseGroupLowWeight v r.faultGroup
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (targetRoundPadWidth_group v r)) q) := by
  rfl

private def targetRoundAvoidsTraps (v : ℕ) (π : Equiv.Perm (Positions v))
    (r : Option TargetReadRound) (q : RoundLabel v r) : Prop :=
  ∀ p : targetRoundFaultPacket r,
    (targetRoundFaultSupport v r q p).map π.symm.toEmbedding ⊆ (targetRoundFaultBasis r p).unchecked

private theorem targetRoundAvoidsTraps_iff_group (v : ℕ) (π : Equiv.Perm (Positions v))
    (r : TargetReadRound) (q : RoundLabel v (some r)) :
    targetRoundAvoidsTraps v π (some r) q ↔ nativeUseGroupAvoidsTrap v π r.faultGroup
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
        (targetRoundPadWidth_group v r)) q) := by
  rfl

private theorem targetRoundHighPacket_exists (v : ℕ) (r : Option TargetReadRound) (q : RoundLabel v r)
    (h : ¬ targetRoundLowWeight v r q) :
    ∃ p : targetRoundFaultPacket r, 3^v ≤ (targetRoundFaultSupport v r q p).card :=
  (not_forall.mp h).imp fun _ hp => Nat.le_of_not_gt hp

private noncomputable def targetRoundHighWitness (v : ℕ) (r : Option TargetReadRound) (q : RoundLabel v r)
    (h : ¬ targetRoundLowWeight v r q) : NativePacketHighRead v :=
  let w := targetRoundHighPacket_exists v r q h
  ⟨targetRoundFaultBasis r w.choose,targetRoundFaultSupport v r q w.choose,w.choose_spec⟩

private noncomputable def targetHighReadRounds (v lam : ℕ) (C : TargetCircuit) (q : TargetLabelTape v lam C) :
    Finset (Fin (targetReadRounds lam C).length) :=
  Finset.univ.filter fun i => ¬ targetRoundLowWeight v ((targetReadRounds lam C)[i.val]?) (q i)

/-- The first target read containing a high physical Pauli support,
together with one checked packet witness at that read. Its choice is
independent of the hidden trap permutation and strict refinement. -/
noncomputable def targetEarliestHighPacket (v lam : ℕ) (C : TargetCircuit) (q : TargetLabelTape v lam C) :
    Option (Fin (targetReadRounds lam C).length × NativePacketHighRead v) :=
  let bad := targetHighReadRounds v lam C q
  if h : bad.Nonempty then
    let i := bad.min' h
    let r := (targetReadRounds lam C)[i.val]?
    have hBad : ¬ targetRoundLowWeight v r (q i) := (Finset.mem_filter.mp (Finset.min'_mem bad h)).2
    some (i,targetRoundHighWitness v r (q i) hBad)
  else none

theorem targetEarliestHighPacket_none (v lam : ℕ) (C : TargetCircuit) (q : TargetLabelTape v lam C) :
    targetEarliestHighPacket v lam C q = none ↔
      ∀ i, targetRoundLowWeight v ((targetReadRounds lam C)[i.val]?) (q i) := by
  dsimp only [targetEarliestHighPacket]
  split
  next h =>
    constructor
    · intro hn
      cases hn
    · intro hLow
      obtain ⟨i,hi⟩ := h
      exact ((Finset.mem_filter.mp hi).2 (hLow i)).elim
  next h =>
    constructor
    · intro _ i
      by_contra hi
      exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    · intro _
      rfl

theorem targetEarliestHighPacket_before (v lam : ℕ) (C : TargetCircuit) (q : TargetLabelTape v lam C)
    (i : Fin (targetReadRounds lam C).length) (r : NativePacketHighRead v)
    (h : targetEarliestHighPacket v lam C q = some (i,r)) :
    ∀ j < i, targetRoundLowWeight v ((targetReadRounds lam C)[j.val]?) (q j) := by
  dsimp only [targetEarliestHighPacket] at h
  split at h
  next hHas =>
    have hi := congrArg Prod.fst (Option.some.inj h)
    intro j hj
    by_contra hBad
    let bad := targetHighReadRounds v lam C q
    have he : bad.min' hHas = i := hi
    have hj' : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hBad⟩
    exact (not_le_of_gt hj) (he ▸ Finset.min'_le bad j hj')
  next => cases h

/-- If the selected high packet hits a checked trap, its actual
scheduled read fails the packetwise trap predicate. -/
theorem targetEarliestHighPacket_trap (v lam : ℕ) (C : TargetCircuit) (q : TargetLabelTape v lam C)
    (i : Fin (targetReadRounds lam C).length) (r : NativePacketHighRead v)
    (h : targetEarliestHighPacket v lam C q = some (i,r)) (π : Equiv.Perm (Positions v))
    (hTrap : ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked) :
    ¬ targetRoundAvoidsTraps v π ((targetReadRounds lam C)[i.val]?) (q i) := by
  dsimp only [targetEarliestHighPacket] at h
  split at h
  next hHas =>
    let bad := targetHighReadRounds v lam C q
    let j := bad.min' hHas
    let d := (targetReadRounds lam C)[j.val]?
    have hBad : ¬ targetRoundLowWeight v d (q j) := (Finset.mem_filter.mp (Finset.min'_mem bad hHas)).2
    let p := targetRoundHighPacket_exists v d (q j) hBad
    let witness := targetRoundHighWitness v d (q j) hBad
    have he : (j,witness) = (i,r) := Option.some.inj h
    have hi : j = i := congrArg Prod.fst he
    have hr : witness = r := congrArg Prod.snd he
    intro avoids
    have hj : targetRoundAvoidsTraps v π d (q j) := by
      change targetRoundAvoidsTraps v π ((targetReadRounds lam C)[j.val]?) (q j)
      rw [hi]
      exact avoids
    exact hTrap (hr ▸ hj p.choose)
  next => cases h

/-- Read the chronological Pauli labels from the actual native history,
keeping all raw response fields available to its original prover map. -/
def nativePacketHistoryLabelAt {n : ℕ} (m : ℕ → ℕ) (step : ℕ → RoundStep n) :
    ∀ k, NativePacketPauliHistory m step k → ∀ i : Fin k,
      NativeMeasuredWord (m i.val) × NativeMeasuredWord (m i.val)
  | 0,_,i => i.elim0
  | k+1,(prev,_,q),i => Fin.lastCases q (fun j => nativePacketHistoryLabelAt m step k prev j) i

/-- The concrete first-high classifier for the complete original native
target history, in the type consumed by the first-high mass estimate. -/
noncomputable def targetNativeHistoryFirstHigh {n : ℕ} (v lam : ℕ) (C : TargetCircuit)
    (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) :
    Option (NativePacketHighRead v) :=
  (targetEarliestHighPacket v lam C (nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history)).map Prod.snd

theorem targetNativeHistoryFirstHigh_none {n : ℕ} (v lam : ℕ) (C : TargetCircuit)
    (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) :
    targetNativeHistoryFirstHigh v lam C step history = none ↔
      ∀ i : Fin (targetReadRounds lam C).length, targetRoundLowWeight v ((targetReadRounds lam C)[i.val]?)
        (nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history i) := by
  rw [targetNativeHistoryFirstHigh,Option.map_eq_none_iff,targetEarliestHighPacket_none]

/-- Bound the earliest high support from the original target read clock
against the actual prepared native reference mass of the arbitrary
prover. The classifier uses the original variable-width packet labels. -/
theorem targetNativeHistoryFirstHigh_mass_le {n v : ℕ} (lam : ℕ) (C : TargetCircuit)
    {A B : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Fintype (B k)]
    (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (targetReadPadWidth v lam C k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (targetReadPadWidth v lam C k) × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (Ω : ∀ k, Matrix (B k) (B k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) :
    let m := targetReadPadWidth v lam C
    let h := (targetReadRounds lam C).length
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Ω h).PosSemidef →
    ∀ accepted : NativePacketPauliHistory m step h → Equiv.Perm (Positions v) → ℝ,
    (∀ q π, accepted q π ≤ refMass (Ω h) (nativePreparedPacketHistoryOperator m step select next initial physical W K h q)) →
    (∀ q π r, firstHigh q = some r → ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) →
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory m step h,
        if (firstHigh q).isSome then accepted q π else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  intro m h firstHigh hp accepted hBudget hTrap
  exact nativePreparedPacketHistory_firstHigh_le m step select next initial physical W K Ω hReference h hp
    firstHigh accepted hBudget hTrap

/-- Bound the earliest high support from the original target read clock
against the actual prepared native reference mass of the arbitrary
prover. The classifier uses the original variable-width packet labels. -/
theorem targetNativeHistoryFirstHigh_directMass_le {n v : ℕ} (lam : ℕ) (C : TargetCircuit)
    {B : ℕ → Type} [∀ k, Fintype (B k)]
    (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (targetReadPadWidth v lam C k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (Ω : ∀ k, Matrix (B k) (B k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) :
    let m := targetReadPadWidth v lam C
    let h := (targetReadRounds lam C).length
    let firstHigh := targetNativeHistoryFirstHigh v lam C step
    (Ω h).PosSemidef →
    ∀ accepted : NativePacketPauliHistory m step h → Equiv.Perm (Positions v) → ℝ,
    (∀ q π, accepted q π ≤ refMass (Ω h) (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q)) →
    (∀ q π r, firstHigh q = some r → ¬ r.support.map π.symm.toEmbedding ⊆ r.basis.unchecked → accepted q π = 0) →
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v), ∑ q : NativePacketPauliHistory m step h,
        if (firstHigh q).isSome then accepted q π else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * refMass (Ω 0) K := by
  intro m h firstHigh hp accepted hBudget hTrap
  let mass (q : NativePacketPauliHistory m step h) := refMass (Ω h)
    (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q)
  have hNonneg (q : NativePacketPauliHistory m step h) : 0 ≤ mass q :=
    (RCLike.nonneg_iff.mp (hp.mul_mul_conjTranspose_same
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q)).trace_nonneg).1
  have hFirst := nativePacketFirstHigh_mass_le firstHigh accepted mass hNonneg hBudget hTrap
  change _ ≤ (2 / 3 : ℝ) ^ (3^v) * ∑ q : NativePacketPauliHistory m step h,
    refMass (Ω h) (nativePreparedPacketDirectHistoryOperator m step select next initial W K h q) at hFirst
  rwa [nativePreparedPacketDirectHistory_reference m step select next initial W K Ω hReference h] at hFirst

end QSampVerif
