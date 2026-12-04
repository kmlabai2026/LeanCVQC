import Theorems.Lem_QSampVerif_ProtocolTargetJointInput
import Theorems.Lem_QSampVerif_ProtocolTargetSelectorTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout HonestSourceEval TrapCode TriorthogonalCCZ NativeFixedTranscript
open scoped Classical

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private abbrev FutureInstruction (lam : ℕ) (C : TargetCircuit) (cut : ℕ) :=
  {i : Fin (compiledTargetWord lam C).length // cut ≤ i.val}

/-- The actual jointly loaded coordinates at a target gate boundary,
including both original ordered members of every unopened resource. -/
abbrev TargetBoundaryLoadedWire (v lam ambient : ℕ) (C : TargetCircuit) (i : ℕ)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) :=
  (Fin (Width lam C) × Fin (3*7^v)) ⊕ (Σ g : FutureInstruction lam C i, {w : Fin ambient // w ∈ support g.val})

private theorem targetFutureResources_disjoint {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) (hWithin : TargetResourceWithin global support)
    {g j : Fin (compiledTargetWord lam C).length} {w : Fin ambient}
    (hg : w ∈ support g) (hj : w ∈ support j) : g = j := by
  obtain ⟨a,ha,hA,he⟩ := hWithin g w hg
  obtain ⟨b,hb,hB,hf⟩ := hWithin j w hj
  have hEq := congrArg (fun a => a.1.val) (global.injective (he.trans hf.symm))
  apply Fin.ext
  rcases lt_trichotomy g.val j.val with h | h | h
  · have hNext : targetInstructionRosterBase lam C (g.val+1) ≤ targetInstructionRosterBase lam C j.val :=
      targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)
    exact (by omega : False).elim
  · exact h
  · have hNext : targetInstructionRosterBase lam C (j.val+1) ≤ targetInstructionRosterBase lam C g.val :=
      targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)
    exact (by omega : False).elim

/-- The live packet chart and the untouched original future resource
footprints embed together in the same original prover wire space. -/
def targetBoundaryLoadedPlace {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) (hWithin : TargetResourceWithin global support)
    (i : ℕ) (live : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i)
      (protocolPreparationJobs lam C)) : TargetBoundaryLoadedWire v lam ambient C i support ↪ Fin ambient := by
  let place := live.place.trans global
  let locate : TargetBoundaryLoadedWire v lam ambient C i support → Fin ambient :=
    Sum.elim place (fun p => p.2.val)
  have hDisjoint (x : Fin (Width lam C) × Fin (3*7^v)) (p : Σ g : FutureInstruction lam C i, {w : Fin ambient // w ∈ support g.val}) :
      place x ≠ p.2.val := by
    intro h
    have hFuture : place x ∈ targetActiveFutureWires support i := h ▸ (show p.2.val ∈ targetActiveFutureWires support i from
      ⟨p.1.val,p.1.property,p.2.property⟩)
    exact targetOlderWire_not_future global (live.place x) (live.earlier x.1 x.2)
      (targetActiveFutureWires_subset global support hWithin i hFuture)
  refine ⟨locate,?_⟩
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (place.injective h)
  · exact (hDisjoint a b h).elim
  · exact (hDisjoint b a h.symm).elim
  · obtain ⟨g,a⟩ := a
    obtain ⟨j,b⟩ := b
    change a.val = b.val at h
    have hj : g = j := Subtype.ext (targetFutureResources_disjoint global support hWithin a.property (h.symm ▸ b.property))
    subst j
    exact congrArg Sum.inr (congrArg (Sigma.mk g) (Subtype.ext h))

theorem targetBoundaryLoadedPlace_range {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) (hWithin : TargetResourceWithin global support)
    (i : ℕ) (live : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i)
      (protocolPreparationJobs lam C)) :
    Set.range (targetBoundaryLoadedPlace global support hWithin i live) =
      Set.range (live.place.trans global) ∪ targetActiveFutureWires support i := by
  ext w
  constructor
  · rintro ⟨q,rfl⟩
    rcases q with q | ⟨g,w⟩
    · exact Or.inl ⟨q,rfl⟩
    · exact Or.inr ⟨g.val,g.property,w.property⟩
  · rintro (⟨x,rfl⟩ | ⟨g,hg,hw⟩)
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr ⟨⟨g,hg⟩,⟨w,hw⟩⟩,rfl⟩

/-- Jointly loaded physical coordinates and their exact outside
reference, preserving every original wire in the prover basis. -/
noncomputable def targetLoadedBasis {ι : Type*} {ambient : ℕ} (place : ι ↪ Fin ambient) :
    Qubits ambient ≃ (ι → Bool) × ({j : Fin ambient // j ∉ Set.range place} → Bool) :=
  let wires := ((Equiv.ofInjective place place.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  (Equiv.arrowCongr wires.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)

/-- The exact prepared tensor at any original boundary separates the
jointly padded live/future coordinates from the untouched outside
reference. This also applies to the original initialization. -/
theorem targetPhysicalBoundary_loadedTensor {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (resources : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (hWithin : TargetResourceWithin global support)
    (hResource : ∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resources i x = resources i y)
    (π : Equiv.Perm (Positions v)) (i : ℕ)
    (live : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
    (keys : RegisterKeys v (Width lam C)) (φ : QState ambient)
    (hState : TargetPhysicalBoundary global resources support π i live keys φ) :
    let place := targetBoundaryLoadedPlace global support hWithin i live
    let chart := targetLoadedBasis place
    ∃ (loaded : (TargetBoundaryLoadedWire v lam ambient C i support → Bool) → ℂ)
      (outside : ({j : Fin ambient // j ∉ Set.range place} → Bool) → ℂ),
      ∀ x, φ x = loaded (chart x).1 * outside (chart x).2 := by
  intro place chart
  obtain ⟨ζ,hζ,hφ⟩ := hState
  let livePlace := live.place.trans global
  let outsideWire : Set (Fin ambient) := {j | j ∉ Set.range place}
  let residue (x : Qubits ambient) := ζ (ambientPacketBasis livePlace x).2
  let packet (x : Qubits ambient) := encodeRegister v _ π keys (fun a (_ : Unit) => targetLogicalStateAt lam C i a)
    (ambientPacketBasis livePlace x).1 ()
  let kept (x : Qubits ambient) := targetRemainingResources resources i x * packet x
  have hRange : Set.range place = Set.range livePlace ∪ targetActiveFutureWires support i :=
    targetBoundaryLoadedPlace_range global support hWithin i live
  obtain ⟨outside,hOutside⟩ := targetHistory_restrict outsideWire residue (fun x y h => by
    apply hζ
    intro j hj
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h j.val (fun hw => by
      rw [hRange] at hw
      exact hw.elim j.property hj))
  obtain ⟨load,hLoad⟩ := targetHistory_restrict (Set.range place) kept (fun x y h => by
    unfold kept
    apply congrArg₂ (· * ·)
    · exact targetRemainingResources_futureWires resources support hResource i x y (fun j hj => h j (hRange ▸ Or.inr hj))
    · have he : (ambientPacketBasis livePlace x).1 = (ambientPacketBasis livePlace y).1 := by
        funext a j
        rw [ambientPacketBasis_used,ambientPacketBasis_used]
        exact congrArg packetBit (h _ (hRange ▸ Or.inl ⟨(a,finProdFinEquiv j),rfl⟩))
      simp only [packet,he])
  let place' := Equiv.ofInjective place place.injective
  let loaded (z : TargetBoundaryLoadedWire v lam ambient C i support → Bool) := load (z ∘ place'.symm)
  refine ⟨loaded,outside,?_⟩
  intro x
  rw [hφ]
  change targetRemainingResources resources i x * (packet x * residue x) =
    loaded (chart x).1 * outside (chart x).2
  rw [← mul_assoc]
  change kept x * residue x = _
  rw [hLoad,hOutside]
  congr 1
  · unfold loaded
    apply congrArg load
    funext j
    change x j.val = x (place (place'.symm j))
    exact congrArg (fun w : Set.range place => x w.val) (place'.apply_symm_apply j).symm

end QSampVerif
