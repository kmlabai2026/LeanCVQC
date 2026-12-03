import Theorems.Lem_QSampVerif_ProtocolTargetRosterIntervals
import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootOrdinal

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection
open scoped Classical
attribute [local irreducible] protocolScale

/-- The original Section 10 ledger counts exactly the target
instructions that require one magic root, in public chronological order. -/
theorem targetCCZRootIndex_count (lam : ℕ) (C : TargetCircuit) :
    Fintype.card (TargetCCZIndex lam C) = (cczRootJobIndices (protocolPreparationJobs lam C)).length := by
  let word := compiledTargetWord lam C
  let tags := word.map PhysicalEmitter.gateTag
  let p (i : Fin word.length) := PhysicalEmitter.gateTag word[i]
  let indices := (List.finRange word.length).filter p
  have hMem (i : Fin word.length) : i ∈ indices.toFinset ↔ ¬p i = false := by
    simp only [indices,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and]
    cases p i <;> decide
  have hCard : Fintype.card (TargetCCZIndex lam C) = indices.length := by
    have h : Fintype.card (TargetCCZIndex lam C) = (Finset.univ.filter (fun i => ¬p i = false)).card :=
      Fintype.card_subtype _
    have hSet : Finset.univ.filter (fun i => ¬p i = false) = indices.toFinset := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hMem]
    rw [h,hSet,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  have hTags : (List.finRange word.length).map p = tags := by
    change (List.finRange word.length).map (PhysicalEmitter.gateTag ∘ word.get) = word.map PhysicalEmitter.gateTag
    rw [← List.map_map,List.map_get_finRange]
  rw [hCard]
  unfold protocolPreparationJobs
  rw [preparationJobs_cczRootIndices_length]
  have hLen := congrArg List.length (congrArg (List.filter id) hTags)
  rw [List.filter_map,List.length_map] at hLen
  exact hLen

/-- The base at a compiled CCZ index is the job named in its original
root ledger slot, before any accepted packet choices are made. -/
theorem targetCCZRootIndex_at {lam : ℕ} {C : TargetCircuit} (i : TargetCCZIndex lam C) :
    (cczRootJobIndices (protocolPreparationJobs lam C))[targetCCZRootOrdinal lam C i.val.val]? =
      some (targetInstructionRosterBase lam C i.val.val) := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h q =>
    have ht := congrArg PhysicalEmitter.gateTag h
    exact (i.2 (ht.trans rfl)).elim
  | ccz a b c =>
    exact targetCCZRootOrdinal_at lam C i.val ![a,b,c] h

/-- Use the original target instruction as an index for the same
Section 10 root forever, without reordering the verifier's ledger. -/
noncomputable def targetCCZRootIndexEquiv (lam : ℕ) (C : TargetCircuit) :
    TargetCCZIndex lam C ≃ Fin (cczRootJobIndices (protocolPreparationJobs lam C)).length := by
  let index (i : TargetCCZIndex lam C) : Fin (cczRootJobIndices (protocolPreparationJobs lam C)).length :=
    ⟨targetCCZRootOrdinal lam C i.val.val,(List.getElem?_eq_some_iff.mp (targetCCZRootIndex_at i)).choose⟩
  have hHere (i : TargetCCZIndex lam C) : targetCCZRosterInterval i (targetInstructionRosterBase lam C i.val.val) := by
    refine ⟨le_rfl,?_⟩
    have ht : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i.val] = true := by
      cases h : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i.val]
      · exact (i.2 h).elim
      · rfl
    rw [targetInstructionRosterBase_succ lam C i.val,ht]
    apply Nat.lt_add_of_pos_right
    rw [gatePreparationJobs,List.length_append]
    exact Nat.add_pos_left (by decide) _
  have hInjective : Function.Injective index := by
    intro i j he
    have hIdx : targetCCZRootOrdinal lam C i.val.val = targetCCZRootOrdinal lam C j.val.val := congrArg Fin.val he
    have hPos : targetInstructionRosterBase lam C i.val.val = targetInstructionRosterBase lam C j.val.val := by
      have hi := targetCCZRootIndex_at i
      rw [hIdx,targetCCZRootIndex_at j] at hi
      exact (Option.some.inj hi).symm
    exact targetCCZRosterInterval_unique i j _ (hHere i) (hPos.symm ▸ hHere j)
  have hSurjective : Function.Surjective index :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact targetCCZRootIndex_count lam C))).mp hInjective
  exact Equiv.ofBijective index ⟨hInjective,hSurjective⟩

@[simp] theorem targetCCZRootIndexEquiv_val (lam : ℕ) (C : TargetCircuit) (i : TargetCCZIndex lam C) :
    (targetCCZRootIndexEquiv lam C i).val = targetCCZRootOrdinal lam C i.val.val := rfl

/-- The actual accepted run's root chart has the same start and end as
the original compiled CCZ block, since it uses the same root ledger. -/
theorem targetCCZRootIndex_run_bounds {ambient lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C),
      let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
        (targetCCZRootIndexEquiv lam C i)
      let root := R.rootAt k
      root.before.length = targetInstructionRosterBase lam C i.val.val ∧
      root.before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length =
        targetInstructionRosterBase lam C (i.val.val+1) := by
  intro μ v depth R hJobs k root
  have hi : (cczRootJobIndices R.jobs)[k.val]? = some (targetInstructionRosterBase lam C i.val.val) := by
    change (cczRootJobIndices R.jobs)[(targetCCZRootIndexEquiv lam C i).val]? = _
    rw [hJobs,targetCCZRootIndexEquiv_val]
    exact targetCCZRootIndex_at i
  rw [List.getElem?_eq_getElem k.isLt,Option.some.injEq] at hi
  have hBase := root.prefixLength.trans hi
  refine ⟨hBase,?_⟩
  have ht : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i.val] = true := by
    cases h : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i.val]
    · exact (i.2 h).elim
    · rfl
  rw [targetInstructionRosterBase_succ lam C i.val,ht,hBase]

/-- The original locked target resource for a CCZ instruction uses the
same typed root object as the Section 10 ledger-indexed replay. -/
theorem targetFrozenResource_ccz_rootIndex {ambient lam : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth)
      (state : NativeCCZKeyState v) (order : Fin 3 → Bool) (resource : QState ambient) (support : Set (Fin ambient)),
      let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
        (targetCCZRootIndexEquiv lam C i)
      let root := R.rootAt k
      TargetFrozenResourceAt i.val B R hJobs hDepth state order resource support →
      ∃ A : TargetCCZAuxiliaryBank v root.before.length depth root.layout.roster,
        resource = targetFrozenCCZResource root.layout hDepth root.keyDigits (k.val*cczDistillationNodes depth)
          state R.π order A ∧
        support = targetFrozenCCZWires root.layout hDepth (k.val*cczDistillationNodes depth) state := by
  intro μ v depth B R hJobs hDepth state order resource support k root hFrozen
  rcases hFrozen with ⟨q,h,_,_,_,_⟩ | ⟨operand,h,A,hResource,hSupport⟩
  · exact (i.2 ((congrArg PhysicalEmitter.gateTag h).trans rfl)).elim
  · exact ⟨A,hResource,hSupport⟩

end QSampVerif
