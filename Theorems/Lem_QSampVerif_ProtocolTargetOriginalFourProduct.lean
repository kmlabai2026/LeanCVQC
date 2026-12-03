import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourColumns
import Theorems.Lem_QSampVerif_ProtocolTargetJointInput

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement PauliBinary
open scoped Classical BigOperators
attribute [local irreducible] protocolScale

noncomputable section

/-- A compiled instruction with a false public type tag uses one
original H job. Its operand fixes the original two-packet chart. -/
abbrev TargetHadamardIndex (lam : ℕ) (C : TargetCircuit) :=
  {i : Fin (compiledTargetWord lam C).length // PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false}

theorem targetHadamardIndex_exists {lam : ℕ} {C : TargetCircuit} (i : TargetHadamardIndex lam C) :
    ∃ q : Fin (ambientWidth C.n (targetTicketBits lam C)), (compiledTargetWord lam C)[i.val] = .h q := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h q => exact ⟨q,rfl⟩
  | ccz a b c =>
    have hi := i.2
    rw [h] at hi
    exact Bool.noConfusion hi

def targetHadamardOperand {lam : ℕ} {C : TargetCircuit} (i : TargetHadamardIndex lam C) :
    Fin (ambientWidth C.n (targetTicketBits lam C)) := (targetHadamardIndex_exists i).choose

theorem targetHadamardOperand_gate {lam : ℕ} {C : TargetCircuit} (i : TargetHadamardIndex lam C) :
    (compiledTargetWord lam C)[i.val] = .h (targetHadamardOperand i) :=
  (targetHadamardIndex_exists i).choose_spec

/-- Embed the original initialization and target H jobs into the
selected Four forest. CCZ auxiliary H-like jobs keep their own distinct
positions in the original forest. -/
def targetOriginalFourRoots (v depth lam : ℕ) (C : TargetCircuit) :
    Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ TargetHadamardIndex lam C ↪
      (Σ j : Fin (protocolPreparationJobs lam C).length, Fin ((protocolPreparationJobs lam C)[j].realCopies depth)) := by
  let address (s : Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ TargetHadamardIndex lam C) :
      PreparedRosterAddress v depth (protocolPreparationJobs lam C) :=
    match s with
    | .inl q => targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩
    | .inr i => targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
      (targetHadamardOperand_gate i) (0,⟨0,by positivity⟩)
  let root (s) := (⟨(address s).1,(address s).2.1⟩ :
    Σ j : Fin (protocolPreparationJobs lam C).length, Fin ((protocolPreparationJobs lam C)[j].realCopies depth))
  have hH (i : TargetHadamardIndex lam C) :
      targetInstructionRosterBase lam C (i.val.val+1) = targetInstructionRosterBase lam C i.val.val+1 := by
    rw [targetInstructionRosterBase_succ lam C i.val,targetHadamardOperand_gate i,PhysicalEmitter.gateTag]
    rfl
  have hMin (i : TargetHadamardIndex lam C) :
      ambientWidth C.n (targetTicketBits lam C) ≤ targetInstructionRosterBase lam C i.val.val :=
    targetInstructionRosterBase_mono lam C (Nat.zero_le _)
  have hLt (i j : TargetHadamardIndex lam C) (h : i.val.val < j.val.val) :
      targetInstructionRosterBase lam C i.val.val < targetInstructionRosterBase lam C j.val.val := by
    apply Nat.lt_of_succ_le
    change targetInstructionRosterBase lam C i.val.val+1 ≤ targetInstructionRosterBase lam C j.val.val
    rw [← hH i]
    exact targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)
  refine ⟨root,?_⟩
  rintro (q | i) (r | j) he
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun a => a.1.val) he))
  · have he' : q.val = targetInstructionRosterBase lam C j.val.val := congrArg (fun a => a.1.val) he
    exact (Nat.not_le_of_lt q.isLt (he' ▸ hMin j)).elim
  · have he' : targetInstructionRosterBase lam C i.val.val = r.val := congrArg (fun a => a.1.val) he
    exact (Nat.not_le_of_lt r.isLt (he' ▸ hMin i)).elim
  · have he' : targetInstructionRosterBase lam C i.val.val = targetInstructionRosterBase lam C j.val.val :=
      congrArg (fun a => a.1.val) he
    rcases lt_trichotomy i.val.val j.val.val with h | h | h
    · exact (Nat.ne_of_lt (hLt i j h) he').elim
    · exact congrArg Sum.inr (Subtype.ext (Fin.ext h))
    · exact (Nat.ne_of_lt (hLt j i h) he'.symm).elim

theorem targetOriginalFourRoots_prepared (v depth lam : ℕ) (C : TargetCircuit)
    (s : Fin (ambientWidth C.n (targetTicketBits lam C)) ⊕ TargetHadamardIndex lam C) :
    FourRosterReplay.isPreparedLeaf (targetOriginalFourRoots v depth lam C s) := by
  rcases s with q | i
  · exact Or.inr rfl
  · exact Or.inr rfl

/-- These selected Four columns occupy exactly the initial live zero
packets and the two-packet resources for the target H instructions. -/
theorem targetOriginalFourWires {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient) :
    let roots := targetOriginalFourRoots v depth lam C
    let initial := (targetInitialLiveGeometry v depth lam C).place.trans global
    forestSelectedWires global (fun a => a ∈ Set.range roots) =
      Set.range initial ∪ {w | ∃ i : TargetHadamardIndex lam C,
        w ∈ Set.range ((targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
          (targetHadamardOperand_gate i)).trans global)} := by
  intro roots initial
  let jobs := protocolPreparationJobs lam C
  let Root := Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)
  let wires := Set.range initial ∪ {w | ∃ i : TargetHadamardIndex lam C,
    w ∈ Set.range ((targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
      (targetHadamardOperand_gate i)).trans global)}
  have hRoot (s) : ∀ row : Fin (jobs[(roots s).1].resourceRows v),
      global ⟨(roots s).1,(roots s).2,row⟩ ∈ wires := by
    rcases s with q | i
    · let a := roots (.inl q)
      intro row
      have hKind : jobs[a.1] = .zero := (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
      let p : Fin (3*7^v) := Fin.cast ((congrArg (fun k : PreparationTreeKind => k.resourceRows v) hKind).trans (by simp [PreparationTreeKind.resourceRows,PreparationTreeKind.logicalWires])) row
      apply Or.inl
      refine ⟨(q,p),congrArg global ?_⟩
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Prod.ext rfl (Fin.ext rfl))
    · let a := roots (.inr i)
      intro row
      let H := targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i) (targetHadamardOperand_gate i)
      have hKind : jobs[a.1] = .hadamard :=
        (List.getElem?_eq_some_iff.mp (targetHadamardRosterJob lam C i.val (targetHadamardOperand i) (targetHadamardOperand_gate i))).choose_spec
      let f : Fin (2*(3*7^v)) := Fin.cast (congrArg (fun k : PreparationTreeKind => k.resourceRows v) hKind) row
      let p : Fin 2 × Fin (3*7^v) := finProdFinEquiv.symm f
      apply Or.inr
      refine ⟨i,p,congrArg global ?_⟩
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change (finProdFinEquiv p).val = f.val
          exact congrArg (fun y : Fin (2*(3*7^v)) => y.val) (finProdFinEquiv.apply_symm_apply f)
  ext w
  constructor
  · rintro ⟨⟨j,l,row⟩,⟨s,hs⟩,rfl⟩
    let good (a : Root) := ∀ row : Fin (jobs[a.1].resourceRows v), global ⟨a.1,a.2,row⟩ ∈ wires
    have h : good (roots s) := hRoot s
    exact (hs ▸ h) row
  · rintro (⟨⟨q,p⟩,rfl⟩ | ⟨i,⟨p,rfl⟩⟩)
    · exact ⟨(targetInitialLiveGeometry v depth lam C).place (q,p),⟨.inl q,rfl⟩,rfl⟩
    · exact ⟨targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
        (targetHadamardOperand_gate i) p,⟨.inr i,rfl⟩,rfl⟩

/-- The selected original zero and H rows have the same footprint as
the initial live bank and all future target H resources. -/
theorem targetOriginalFourWires_frozen {ambient lam : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (resources : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i) (support i)) →
      forestSelectedWires B.place (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C)) =
        Set.range initial ∪ {w | ∃ i : TargetHadamardIndex lam C, w ∈ support i.val} := by
  intro μ v depth B R hJobs hDepth state order resources support initial hFrozen
  rw [targetOriginalFourWires]
  congr 1
  have hSupport (i : TargetHadamardIndex lam C) : support i.val =
      Set.range ((targetHadamardResourceAddress v depth lam C i.val (targetHadamardOperand i)
        (targetHadamardOperand_gate i)).trans B.place) := by
    have hGate := targetHadamardOperand_gate i
    rcases hFrozen i.val with ⟨q,h,_,hActive,_,_⟩ | ⟨args,h,_,_,_⟩
    · have he : q = targetHadamardOperand i := RealInstr.h.inj (h.symm.trans hGate)
      subst q
      exact hActive
    · rw [hGate] at h
      contradiction
  ext w
  exact ⟨fun ⟨i,h⟩ => ⟨i,(hSupport i).symm ▸ h⟩,fun ⟨i,h⟩ => ⟨i,hSupport i ▸ h⟩⟩

/-- Group the original selected zero and H columns into the exact
initial data product and the corresponding frozen H factors. -/
theorem targetOriginalFourProduct {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resources : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let F := B.fourReplay gates reports hSlots
      let jobs := protocolPreparationJobs lam C
      let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
      let roots := targetOriginalFourRoots v depth lam C
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      B.perm = flatTrapPermutation R.π →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i) (support i)) →
      ∀ x : Qubits ambient,
        forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x =
          (∏ q, cipherBasis v R.π (pads q) false ((ambientPacketBasis initial x).1 q)) *
          ∏ i : TargetHadamardIndex lam C, resources i.val x := by
  intro μ v depth B hSlots R hJobs hDepth state order pads resources support F jobs plans roots initial hPerm hZero hFrozen x
  have hSum :
      forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x =
      ∏ s, forestColumn F.originalWirePlacement F.preparedLeaf (roots s) x := by
    unfold forestSelectedProduct
    let f := fun a => forestColumn F.originalWirePlacement F.preparedLeaf a x
    refine Eq.trans ?_ (Finset.prod_map Finset.univ roots f)
    apply Finset.prod_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Set.mem_range]
  rw [hSum,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro q _
    exact targetOriginalZeroColumn B hSlots R.π hPerm pads q (hZero q) x
  · apply Finset.prod_congr rfl
    intro i _
    have hGate := targetHadamardOperand_gate i
    rcases hFrozen i.val with ⟨q,h,hs,hActive,hRes,hPads⟩ | ⟨args,h,_,_,_⟩
    · have he : q = targetHadamardOperand i := RealInstr.h.inj (h.symm.trans hGate)
      subst q
      rw [hRes x]
      exact targetOriginalHadamardColumn B hSlots R.π hPerm i.val (targetHadamardOperand i) hGate hs hPads x
    · rw [hGate] at h
      contradiction

/-- The target-ready state combines the original surviving Four
columns, the original rooted CCZ products, and the untouched retired
amplitudes. It is the same state supplied to the original verifier. -/
theorem targetInitializedJoint_of_fourCCZProduct {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resources : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let F := B.fourReplay gates reports hSlots
      let jobs := protocolPreparationJobs lam C
      let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
      let roots := targetOriginalFourRoots v depth lam C
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      B.perm = flatTrapPermutation R.π →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resources i) (support i)) →
      ∀ (φ residue : QState ambient),
        SupportedAwayFrom (Set.range initial ∪ targetActiveFutureWires support 0) residue →
        (∀ x, φ x = forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x *
          (∏ i : {i : Fin (compiledTargetWord lam C).length //
            ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false}, resources i.val x) * residue x) →
        TargetInitializedJoint B.place resources support R.π pads φ := by
  intro μ v depth B hSlots R hJobs hDepth state order pads resources support F jobs plans roots initial hPerm hZero
    hFrozen φ residue hSupport hFactor
  apply targetInitializedJoint_of_residue B.place resources support R.π pads φ residue hSupport
  intro x
  have hProd := targetOriginalFourProduct B hSlots R hJobs hDepth state order pads resources support hPerm hZero hFrozen x
  rw [hFactor,hProd]
  have hSplit : (∏ i : TargetHadamardIndex lam C, resources i.val x) *
      (∏ i : {i : Fin (compiledTargetWord lam C).length //
        ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false}, resources i.val x) =
      targetRemainingResources resources 0 x := by
    refine (Fintype.prod_subtype_mul_prod_subtype
      (fun i : Fin (compiledTargetWord lam C).length => PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false)
      (fun i => resources i x)).trans ?_
    simp only [targetRemainingResources,Nat.zero_le,Finset.filter_true]
  rw [← hSplit]
  ac_rfl

end

end QSampVerif
