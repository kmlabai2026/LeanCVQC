import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCleanPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourCCZInput

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 13300
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Cols (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) →
    (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

/-- An empty original CCZ ledger places the actual decorated Four
output directly in the initialized target chart. The original blank
outside coordinates remain part of the same physical column. -/
theorem targetOriginalCleanFourOnlyRow_placed {ambient lam gates reports : ℕ} {C : TargetCircuit}
    [IsEmpty (TargetCCZIndex lam C)]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth)
      (state : NativeCCZKeyState v) (initial : RegisterKeys v (Width lam C))
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (columns : Cols v depth (protocolPreparationJobs lam C))
      (resources : Fin (Last lam C) → QState ambient) (support : Fin (Last lam C) → Set (Fin ambient)),
      let F := B.fourReplay gates reports hSlots
      let jobs := protocolPreparationJobs lam C
      let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let φ := F.originalRosterAfterFourCCZDecoratedCipher columns
      B.perm = flatTrapPermutation R.π →
      (∀ q : Fin (Width lam C),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      ∃ η : TargetInitialOutside chart → ℂ,
        TargetInitializedJoint B.place resources support R.π initial φ ∧
        ∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
          K *ᵥ φ =
            (K * targetOriginalInitialPlacement chart hOut split tracks η) *ᵥ
              keys.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1) := by
  intro μ v depth B R hJobs hDepth state initial hSlots columns resources support F jobs plans chart keys φ hPerm hZero hFrozen
  let placed := (targetInitialLiveGeometry v depth lam C).place.trans B.place
  let roots := targetOriginalFourRoots v depth lam C
  let selected := forestSelectedWires B.place FourRosterReplay.isPreparedLeaf
  have hWhole : chart.initialWires = Set.range placed ∪ targetActiveFutureWires support 0 :=
    targetInitializedPhysicalWires_eq B R hJobs hDepth state b.order resources support hFrozen
  have hFour : forestSelectedWires B.place (fun a => a ∈ Set.range roots) =
      Set.range placed ∪ {w | ∃ i : TargetHadamardIndex lam C, w ∈ support i.val} :=
    targetOriginalFourWires_frozen B R hJobs hDepth state b.order resources support hFrozen
  have hSubset : chart.initialWires ⊆ selected := by
    have hRootSubset : forestSelectedWires B.place (fun a => a ∈ Set.range roots) ⊆ selected := by
      rintro w ⟨a,⟨i,hi⟩,hw⟩
      exact ⟨a,hi ▸ targetOriginalFourRoots_prepared v depth lam C i,hw⟩
    intro w hw
    apply hRootSubset
    rw [hFour]
    rw [hWhole] at hw
    rcases hw with h | ⟨i,_,h⟩
    · exact Or.inl h
    · by_cases hi : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false
      · exact Or.inr ⟨⟨i,hi⟩,h⟩
      · exact isEmptyElim (⟨i,hi⟩ : TargetCCZIndex lam C)
  let η (r : TargetInitialOutside chart) := F.originalRosterAfterFourCCZBlank
    (fun w => if h : w ∉ chart.initialWires then r ⟨w,h⟩ else false)
  have hOutside (x : Qubits ambient) :
      η (fun w => x w.val) = F.originalRosterAfterFourCCZBlank x := by
    apply F.originalRosterAfterFourCCZBlank_away
    intro w hw
    exact dif_pos (fun h => hw (hSubset h))
  let cc := F.originalRosterAfterFourColumns columns
  let four := forestSelectedProduct B.place (fun a => a ∈ Set.range roots) (FourRosterReplay.decorateRoster cc)
  have hPhysical (x : Qubits ambient) :
      φ x = four x * (∏ i : TargetCCZIndex lam C, resources i.val x) * η (fun w => x w.val) := by
    have hSplit := B.originalAfterFour_preparedBlocks gates reports hSlots columns x
    change φ x = (four x * ∏ i : TargetCCZIndex lam C,
      targetOriginalCCZBlockColumn B.place (FourRosterReplay.decorateRoster cc) i x) *
        F.originalRosterAfterFourCCZBlank x at hSplit
    exact hSplit.trans (by rw [Fintype.prod_empty,Fintype.prod_empty,hOutside])
  have hRoots := F.originalRosterAfterFourColumns_root columns
  exact ⟨η,targetOriginalCleanFourCCZRow_placed hOut split tracks b B R hJobs hDepth state initial hSlots cc
    resources support φ hPerm hZero hFrozen hRoots η hPhysical⟩

end
end QSampVerif
