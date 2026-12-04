import Theorems.Lem_QSampVerif_ProtocolTargetHadamardLoadedInputChart
import Theorems.Lem_QSampVerif_ProtocolTargetSelectorTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- After removing one physical footprint from a disjoint partition,
the kept coordinates and the original outside reference exhaust its
complement. This equivalence preserves the physical address. -/
noncomputable def footprintComplementEquiv {I M K : Type*} (measured : M ↪ I) (kept : K ↪ I) (loaded : Set I)
    (hSplit : loaded = Set.range measured ∪ Set.range kept) (hDisjoint : Disjoint (Set.range measured) (Set.range kept)) :
    (K ⊕ {w : I // w ∉ loaded}) ≃ {w : I // w ∉ Set.range measured} := by
  have hLoaded {w : I} (h : w ∈ Set.range measured ∪ Set.range kept) : w ∈ loaded := by
    rw [hSplit]
    exact h
  let locate : (K ⊕ {w : I // w ∉ loaded}) → {w : I // w ∉ Set.range measured}
    | .inl k => ⟨kept k,fun h => Set.disjoint_left.mp hDisjoint h ⟨k,rfl⟩⟩
    | .inr w => ⟨w.val,fun h => w.property (hLoaded (Or.inl h))⟩
  apply Equiv.ofBijective locate
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (kept.injective (congrArg Subtype.val h))
    · exact (b.property (hLoaded (Or.inr ⟨a,congrArg Subtype.val h⟩))).elim
    · exact (a.property (hLoaded (Or.inr ⟨b,congrArg Subtype.val h.symm⟩))).elim
    · have hv := congrArg (fun x : {w : I // w ∉ Set.range measured} => x.val) h
      change a.val = b.val at hv
      exact congrArg Sum.inr (Subtype.ext hv)
  · intro w
    by_cases hw : w.val ∈ Set.range kept
    · obtain ⟨a,ha⟩ := hw
      exact ⟨.inl a,Subtype.ext ha⟩
    · have hOutside : w.val ∉ loaded := by
        rw [hSplit]
        exact fun h => h.elim w.property hw
      exact ⟨.inr ⟨w.val,hOutside⟩,rfl⟩

/-- The H read partitions its original loaded coordinates into the two
actual measured packets and the full original successor bank. -/
theorem targetHadamardLoadedPlace_range_partition {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    let input := targetHadamardLoadedPlace i q hGate live global
    let measured := (targetHadamardLiveAddress i q hGate live).trans global
    let next := (targetHadamardSelectedSuccessor i q hGate live).place.trans global
    Set.range input = Set.range measured ∪ Set.range next ∧ Disjoint (Set.range measured) (Set.range next) := by
  intro input measured next
  let F : Fin 2 ⊕ Fin (Width lam C) ≃ Fin (2+Width lam C) := finSumFinEquiv
  let resource := targetHadamardResourceAddress v depth lam C i q hGate
  obtain ⟨hNextQ,hNextRest⟩ := targetHadamardSelectedSuccessor_at i q hGate live
  obtain ⟨hFreshOff,hLiveOff⟩ := targetHadamardSpectatorWires i q hGate live global
  have hInputFresh (r : Fin 2) (j : Fin (3*7^v)) : input (F (.inl r),j) = global (resource (r,j)) :=
    targetHadamardLoadedPlace_fresh i q hGate live global r j
  have hInputLive (r : Fin (Width lam C)) (j : Fin (3*7^v)) : input (F (.inr r),j) = global (live.place (r,j)) :=
    targetHadamardLoadedPlace_live i q hGate live global r j
  have hMeasuredLive (j : Fin (3*7^v)) : measured (0,j) = global (live.place (q,j)) :=
    congrArg global (targetHadamardLiveAddress_data i q hGate live j)
  have hMeasuredFresh (j : Fin (3*7^v)) : measured (1,j) = global (resource (0,j)) :=
    congrArg global (targetHadamardLiveAddress_resource i q hGate live j)
  have hSurviveQ (j : Fin (3*7^v)) : next (q,j) = global (resource (1,j)) := congrArg global (hNextQ j)
  have hSurviveRest (r : Fin (Width lam C)) (hr : r ≠ q) (j : Fin (3*7^v)) :
      next (r,j) = global (live.place (r,j)) := congrArg global (hNextRest r hr j)
  constructor
  · ext w
    constructor
    · rintro ⟨⟨a,j⟩,rfl⟩
      obtain ⟨r,rfl⟩ := F.surjective a
      rcases r with r | r
      · fin_cases r
        · exact Or.inl ⟨(1,j),(hMeasuredFresh j).trans (hInputFresh 0 j).symm⟩
        · exact Or.inr ⟨(q,j),(hSurviveQ j).trans (hInputFresh 1 j).symm⟩
      · by_cases hr : r = q
        · subst r
          exact Or.inl ⟨(0,j),(hMeasuredLive j).trans (hInputLive q j).symm⟩
        · exact Or.inr ⟨(r,j),(hSurviveRest r hr j).trans (hInputLive r j).symm⟩
    · rintro (⟨⟨r,j⟩,rfl⟩ | ⟨⟨r,j⟩,rfl⟩)
      · fin_cases r
        · exact ⟨(F (.inr q),j),(hInputLive q j).trans (hMeasuredLive j).symm⟩
        · exact ⟨(F (.inl 0),j),(hInputFresh 0 j).trans (hMeasuredFresh j).symm⟩
      · by_cases hr : r = q
        · subst r
          exact ⟨(F (.inl 1),j),(hInputFresh 1 j).trans (hSurviveQ j).symm⟩
        · exact ⟨(F (.inr r),j),(hInputLive r j).trans (hSurviveRest r hr j).symm⟩
  · rw [Set.disjoint_left]
    rintro w hMeasured ⟨⟨r,j⟩,rfl⟩
    by_cases hr : r = q
    · subst r
      rw [hSurviveQ] at hMeasured
      exact hFreshOff j hMeasured
    · rw [hSurviveRest r hr] at hMeasured
      exact hLiveOff ⟨r,hr⟩ j hMeasured

/-- The actual remaining physical bits after an original Hadamard read
are exactly its full next live bank and unchanged outside coordinates. -/
noncomputable def targetHadamardLoadedOutputEquiv {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    AmbientPacketReference ((targetHadamardLiveAddress i q hGate live).trans global) ≃
      RegisterBasis v (Width lam C) × AmbientPacketReference (targetHadamardLoadedPlace i q hGate live global) :=
  let hSplit := targetHadamardLoadedPlace_range_partition i q hGate live global
  let wires := footprintComplementEquiv _ _ _ hSplit.1 hSplit.2
  let packets := (Equiv.curry (Fin (Width lam C)) (Fin (3*7^v)) Bool).trans
    (Equiv.piCongrRight fun _ : Fin (Width lam C) =>
      (PauliBinary.bitsEquiv (3*7^v)).symm.trans (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (ZMod 2))))
  (Equiv.arrowCongr wires.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans (packets.prodCongr (Equiv.refl _)))

/-- The surviving H register and its outside reference use the literal
wire coordinates on both sides of the complement equivalence. -/
theorem targetHadamardLoadedOutputEquiv_at {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (live : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (x : AmbientPacketReference ((targetHadamardLiveAddress i q hGate live).trans global)) :
    let E := targetHadamardLoadedOutputEquiv i q hGate live global
    let hSplit := targetHadamardLoadedPlace_range_partition i q hGate live global
    let wires := footprintComplementEquiv _ _ _ hSplit.1 hSplit.2
    (∀ r p, (E x).1 r p = packetBit (x (wires (.inl (r,finProdFinEquiv p))))) ∧
      ∀ w, (E x).2 w = x (wires (.inr w)) := ⟨fun _ _ => rfl,fun _ => rfl⟩

end QSampVerif
