import Theorems.Lem_QSampVerif_ProtocolTargetOriginalLiveForestInput
import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZPreparedForest

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12400
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
variable (R : NativeCCZRun (V lam C) (D lam C) ambient)
variable (hJobs : R.jobs = Jobs lam C) (hDepth : 0 < D lam C) (state : NativeCCZKeyState (V lam C))
variable (initial : RegisterKeys (V lam C) (Width lam C))

/-- The original fully retired clean forest row keeps its actual zero, H, magic and fresh target factors on their physical wires. -/
def targetOriginalLiveForestColumn {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (order : Fin (Last lam C) → Fin 3 → Bool)
    (η : TargetInitialOutside (B.selectedPhysicalInput R hJobs hDepth state) → ℂ) : QState ambient :=
  let F := B.fourReplay gates reports hSlots
  let roots := targetOriginalFourRoots (V lam C) (D lam C) lam C
  fun x => forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x *
    ((∏ j, targetOriginalLiveForestRootColumn B R hJobs hDepth state j x) *
      (∏ i, targetOriginalLiveForestFreshColumn B R hJobs hDepth state initial order i x)) * η (fun w => x w.val)

/-- The exact original clear forest survivor and the carried reference give the chronological target input under the same arbitrary prover operator. -/
theorem targetOriginalLiveForestColumn_placed {gates reports : ℕ}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (hPerm : B.perm = flatTrapPermutation R.π) (hRoster : B.roster = R.roster)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (η : TargetInitialOutside (B.selectedPhysicalInput R hJobs hDepth state) → ℂ) :
    let v := V lam C
    let depth := D lam C
    let plans := preparationRosterPlans v depth B.bits B.perm (Jobs lam C) B.tapes
    let chart := B.selectedPhysicalInput R hJobs hDepth state
    let keys := B.selectedPadInput R hJobs hDepth state initial
    let φ := targetOriginalLiveForestColumn B R hJobs hDepth state initial hSlots b.order η
    (∀ q : Fin (Width lam C),
      ∃ L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans,
        B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
    (∃ (resources : Fin (Last lam C) → QState ambient) (support : Fin (Last lam C) → Set (Fin ambient)),
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) ∧
      TargetInitializedJoint B.place resources support R.π initial φ) ∧
    ∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
      K *ᵥ φ = (K * targetOriginalInitialPlacement chart hOut split tracks η) *ᵥ
        keys.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1) := by
  intro v depth plans chart keys φ hZero
  obtain ⟨resources,support,hFrozen,_,_⟩ := targetFrozenResources_exists B R hJobs hRoster.symm hDepth state b.order
  let F := B.fourReplay gates reports hSlots
  let columns := F.originalRosterAfterFourColumns F.originalColumns
  have hRoots := F.originalRosterAfterFourColumns_root F.originalColumns
  have hFour := targetOriginalFourDecorated_roots_eq B hSlots columns hRoots
  have hPhysical (x : Qubits ambient) :
      φ x = forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C))
        (FourRosterReplay.decorateRoster columns) x * (∏ i : TargetCCZIndex lam C, resources i.val x) * η (fun w => x w.val) := by
    unfold φ targetOriginalLiveForestColumn
    rw [hFour x,targetOriginalLiveForest_product B R hJobs hDepth state hRoster initial b.order resources support hFrozen x]
  obtain ⟨hInit,hColumn⟩ := targetOriginalCleanFourCCZRow_placed hOut split tracks b B R hJobs hDepth state initial hSlots
    columns resources support φ hPerm hZero hFrozen hRoots η hPhysical
  exact ⟨⟨resources,support,hFrozen,hInit⟩,hColumn⟩

end

end QSampVerif
