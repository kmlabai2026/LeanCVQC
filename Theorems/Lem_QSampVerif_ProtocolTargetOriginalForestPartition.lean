import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourProduct
import Theorems.Lem_QSampVerif_ProtocolTargetRosterIntervals
import Theorems.Lem_QSampVerif_NativePreparedBlockComposition

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical BigOperators
attribute [local irreducible] protocolScale

noncomputable section

private abbrev OriginalLeaf (depth lam : ℕ) (C : TargetCircuit) :=
  Σ j : Fin (protocolPreparationJobs lam C).length, Fin ((protocolPreparationJobs lam C)[j].realCopies depth)

private theorem sameOriginalLeaf {depth lam : ℕ} {C : TargetCircuit} {a b : OriginalLeaf depth lam C}
    (hJob : a.1.val = b.1.val) (hLeaf : a.2.val = b.2.val) : a = b := by
  obtain ⟨j,l⟩ := a
  obtain ⟨k,r⟩ := b
  have he : j = k := Fin.ext hJob
  subst k
  have hl : l = r := Fin.ext hLeaf
  subst r
  rfl

/-- A selected Four root belongs to the target zero/H product exactly
when it is the original root of an initialized or compiled H job. -/
theorem targetOriginalFourRoot_mem {v depth lam : ℕ} {C : TargetCircuit} (a : OriginalLeaf depth lam C) :
    a ∈ Set.range (targetOriginalFourRoots v depth lam C) ↔
      a.2.val = 0 ∧ (a.1.val < ambientWidth C.n (targetTicketBits lam C) ∨
        ∃ i : TargetHadamardIndex lam C, a.1.val = targetInstructionRosterBase lam C i.val.val) := by
  constructor
  · rintro ⟨s,rfl⟩
    rcases s with q | i
    · exact ⟨rfl,Or.inl q.isLt⟩
    · exact ⟨rfl,Or.inr ⟨i,rfl⟩⟩
  · rintro ⟨hLeaf,h | ⟨i,h⟩⟩
    · exact ⟨.inl ⟨a.1.val,h⟩,sameOriginalLeaf rfl hLeaf.symm⟩
    · exact ⟨.inr i,sameOriginalLeaf h.symm hLeaf.symm⟩

theorem targetOriginalFourRoot_not_inCCZ {v depth lam : ℕ} {C : TargetCircuit} {a : OriginalLeaf depth lam C}
    (h : a ∈ Set.range (targetOriginalFourRoots v depth lam C)) (i : TargetCCZIndex lam C) :
    ¬ targetCCZRosterInterval i a.1.val := by
  intro hi
  rcases (targetOriginalFourRoot_mem a).mp h with ⟨_,hInit | ⟨j,hJob⟩⟩
  · have hStart : ambientWidth C.n (targetTicketBits lam C) ≤ targetInstructionRosterBase lam C i.val.val :=
      targetInstructionRosterBase_mono lam C (Nat.zero_le _)
    exact (Nat.not_lt_of_ge (hStart.trans hi.1)) hInit
  · rcases lt_trichotomy i.val.val j.val.val with hBefore | hSame | hAfter
    · exact (Nat.not_lt_of_ge (hJob ▸ targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt hBefore))) hi.2
    · have he : i.val = j.val := Fin.ext hSame
      exact i.2 (he.symm ▸ j.2)
    · have hOne : targetInstructionRosterBase lam C (j.val.val+1) =
          targetInstructionRosterBase lam C j.val.val+1 := by
        rw [targetInstructionRosterBase_succ lam C j.val,targetHadamardOperand_gate j,PhysicalEmitter.gateTag]
        rfl
      have h : a.1.val+1 ≤ targetInstructionRosterBase lam C i.val.val := by
        rw [hJob,← hOne]
        exact targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt hAfter)
      exact (Nat.not_lt_of_ge hi.1) h

/-- Each selected original Four column is either an initial/target-H
root or lies in one of the original compiled CCZ blocks. -/
theorem targetOriginalFourRoot_or_ccz {v depth lam : ℕ} {C : TargetCircuit} {a : OriginalLeaf depth lam C}
    (ha : FourRosterReplay.isPreparedLeaf a) :
    a ∈ Set.range (targetOriginalFourRoots v depth lam C) ∨ ∃ i : TargetCCZIndex lam C, targetCCZRosterInterval i a.1.val := by
  let jobs := protocolPreparationJobs lam C
  by_cases hInit : a.1.val < ambientWidth C.n (targetTicketBits lam C)
  · let q : Fin (ambientWidth C.n (targetTicketBits lam C)) := ⟨a.1.val,hInit⟩
    have hZero : jobs[a.1] = .zero :=
      (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
    have hn : jobs[a.1] ≠ .ccz := by rw [hZero]; decide
    exact Or.inl ((targetOriginalFourRoot_mem a).mpr ⟨ha.resolve_left hn,Or.inl hInit⟩)
  · obtain ⟨i,hi,_⟩ := targetInstructionRosterInterval lam C a.1 (Nat.le_of_not_gt hInit)
    by_cases hGate : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false
    · let j : TargetHadamardIndex lam C := ⟨i,hGate⟩
      have hOrdinal : a.1.val = targetInstructionRosterBase lam C i.val := by
        have hOne := hi.2
        rw [targetInstructionRosterBase_succ lam C i,hGate] at hOne
        change a.1.val < targetInstructionRosterBase lam C i.val+1 at hOne
        omega
      have hHad : jobs[a.1] = .hadamard := by
        have hp := targetHadamardRosterJob lam C i (targetHadamardOperand j) (targetHadamardOperand_gate j)
        rw [← hOrdinal,List.getElem?_eq_getElem a.1.isLt] at hp
        exact Option.some.inj hp
      have hn : jobs[a.1] ≠ .ccz := by rw [hHad]; decide
      exact Or.inl ((targetOriginalFourRoot_mem a).mpr ⟨ha.resolve_left hn,Or.inr ⟨j,hOrdinal⟩⟩)
    · exact Or.inr ⟨⟨i,hGate⟩,hi⟩

/-- The original forest factorization separates the physical zero/H
wires and all original CCZ job blocks. -/
theorem targetOriginalForest_block_disjoint {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    let base := forestSelectedWires global (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C))
    let block (i : TargetCCZIndex lam C) := forestSelectedWires global
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval i a.1.val)
    (∀ i, Disjoint base (block i)) ∧ ∀ i j, i ≠ j → Disjoint (block i) (block j) := by
  intro base block
  refine ⟨?_,?_⟩
  · intro i
    exact forestSelectedWires_disjoint global _ _ (fun _ ha hb => targetOriginalFourRoot_not_inCCZ ha i hb.2)
  · intro i j h
    exact forestSelectedWires_disjoint global _ _ (fun _ ha hb => h (targetCCZRosterInterval_unique i j _ ha.2 hb.2))

private theorem prod_partition {A J : Type} [Fintype A] [Fintype J] [DecidableEq A]
    (whole first : A → Prop) (block : J → A → Prop) (f : A → ℂ)
    (hPartition : ∀ a, whole a ↔ first a ∨ ∃ j, block j a)
    (hFirst : ∀ a j, first a → ¬block j a) (hUnique : ∀ a i j, block i a → block j a → i = j) :
    (∏ a ∈ Finset.univ.filter whole, f a) =
      (∏ a ∈ Finset.univ.filter first, f a) * ∏ j, ∏ a ∈ Finset.univ.filter (block j), f a := by
  let base := Finset.univ.filter first
  let blocks (i : J) := Finset.univ.filter (block i)
  have hBase (a : A) : a ∈ base ↔ first a := by simp [base]
  have hBlock (a : A) (i : J) : a ∈ blocks i ↔ block i a := by simp [blocks]
  have hDis : Disjoint base (Finset.univ.biUnion blocks) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
    exact hFirst a i ((hBase a).mp ha) ((hBlock a i).mp hi)
  have hPair : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) blocks := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro a hi hj
    exact hne (hUnique a i j ((hBlock a i).mp hi) ((hBlock a j).mp hj))
  have hUnion : Finset.univ.filter whole = base ∪ Finset.univ.biUnion blocks := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_biUnion,hBase,hBlock]
    exact hPartition a
  rw [hUnion,Finset.prod_union hDis,Finset.prod_biUnion hPair]

/-- Partition the exact original prepared forest into the target zero/H
roots and the original chronological CCZ blocks. Every physical factor
uses the same original selected packet placement and decoded pad. -/
theorem targetOriginalForest_partition {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (columns : ∀ j : Fin (protocolPreparationJobs lam C).length,
      Fin ((protocolPreparationJobs lam C)[j].realCopies depth) →
      (Fin ((protocolPreparationJobs lam C)[j].resourceRows v) → ZMod 2) → ℂ)
    (x : Qubits ambient) :
    forestSelectedProduct global FourRosterReplay.isPreparedLeaf columns x =
      forestSelectedProduct global (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C)) columns x *
      ∏ i : TargetCCZIndex lam C, forestSelectedProduct global
        (fun a => FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval i a.1.val) columns x := by
  let first (a : OriginalLeaf depth lam C) := a ∈ Set.range (targetOriginalFourRoots v depth lam C)
  let block (i : TargetCCZIndex lam C) (a : OriginalLeaf depth lam C) :=
    FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval i a.1.val
  unfold forestSelectedProduct
  apply prod_partition FourRosterReplay.isPreparedLeaf first block (fun a => forestColumn global columns a x)
  · intro a
    refine ⟨?_,?_⟩
    · intro ha
      rcases targetOriginalFourRoot_or_ccz (v := v) ha with h | ⟨i,hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,ha,hi⟩
    · rintro (⟨s,rfl⟩ | ⟨i,ha,_⟩)
      · exact targetOriginalFourRoots_prepared v depth lam C s
      · exact ha
  · intro a i ha h
    exact targetOriginalFourRoot_not_inCCZ ha i h.2
  · intro a i j hi hj
    exact targetCCZRosterInterval_unique i j a.1.val hi.2 hj.2

end

end QSampVerif
