import Theorems.Lem_QSampVerif_ProtocolTargetOriginalDecoderRootChart
import Theorems.Lem_QSampVerif_ProtocolTargetInitializedCipherPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestFold
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOuterEnsemble

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 16000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open TriorthogonalCCZ CCZGlobalPreparationLayout RealCompilerLayout NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

noncomputable section

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Complete only the retired decoder coordinates with zero to form a
physical representative of an arbitrary active terminal basis value. -/
def originalNodeDecoderActiveFill (a : RegisterBasis v 3 × L.OriginalDecoderExternalReference node member) :
    Qubits ambient :=
  (L.originalNodeDecoderTerminalBasis node member).symm ((originalDecoderActiveBasis v _).symm (0,a),0)

theorem originalNodeDecoderActiveRead_fill
    (a : RegisterBasis v 3 × L.OriginalDecoderExternalReference node member) :
    L.originalNodeDecoderActiveRead node member (L.originalNodeDecoderActiveFill node member a) = a := by
  unfold originalNodeDecoderActiveRead originalNodeDecoderActiveFill
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

private theorem activePacketBit_injective : Function.Injective packetBit := by
  intro a b h
  cases a <;> cases b <;> simp [packetBit] at h ⊢

/-- The actual target packet read factors through the original
retained decoder row when all loaded wires in that tree belong to the
selected retained triple. -/
theorem originalNodeDecoderActiveRead_targetInitial {lam : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : TargetCCZIndex lam C)
    (hRoot : input.root i = L.originalNodeDecoderActivePlace node member)
    (hWires : ∀ w ∈ input.initialWires, w ∈ Set.range L.place → w ∈ Set.range (input.root i))
    (x y : Qubits ambient)
    (hActive : L.originalNodeDecoderActiveRead node member x = L.originalNodeDecoderActiveRead node member y) :
    targetPhysicalInitialRead input x = targetPhysicalInitialRead input y := by
  apply targetPhysicalInitialRead_eq_on_wires input x y
  intro w hw
  by_cases hTree : w ∈ Set.range L.place
  · obtain ⟨⟨r,p⟩,rfl⟩ := hWires w hw hTree
    let place := L.originalNodeDecoderActivePlace node member
    have hRead (z : Qubits ambient) :
        (L.originalNodeDecoderActiveRead node member z).1 = (ambientPacketBasis place z).1 :=
      L.originalNodeDecoderTerminalBasis_active node member z
    have hPackets : (ambientPacketBasis place x).1 = (ambientPacketBasis place y).1 :=
      (hRead x).symm.trans ((congrArg Prod.fst hActive).trans (hRead y))
    have hBit := congrFun (congrFun hPackets r) (finProdFinEquiv.symm p)
    rw [ambientPacketBasis_used,ambientPacketBasis_used,Equiv.apply_symm_apply] at hBit
    rw [show input.root i (r,p) = place (r,p) from congrFun hRoot (r,p)]
    exact activePacketBit_injective hBit
  · let addr := L.originalNodeDecoderOutsideTreeAddress node member ⟨w,hTree⟩
    exact (L.originalNodeDecoderActiveRead_outsideTree node member x ⟨w,hTree⟩).symm.trans
      ((congrFun (congrArg Prod.snd hActive) addr).trans
        (L.originalNodeDecoderActiveRead_outsideTree node member y ⟨w,hTree⟩))

end TriorthogonalCCZ.CCZGlobalPreparationLayout

/-- Joining the target placement to each original retired decoder
ciphertext row preserves the full inactive-uniform and live-joint
reference mass. The reference on the decoder side is the actual
placed target covariance. -/
theorem originalDecoderInactiveOuter_targetPlacement_reference {v : ℕ} {R O T : Type*}
    [Fintype R] [DecidableEq R] [Fintype O] [Fintype T]
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (A : Matrix (RegisterBasis v 3 × R) T ℂ) (Ω : Matrix T T ℂ) :
    let E := originalDecoderActiveBasis v R
    let Inactive := OriginalDecoderInactiveSlot → Report v
    let H (a : Inactive) := discardedResourceResidual (G.submatrix id E.symm) a
    (∑ a : Inactive, refMass Ω (H a * A)) =
      refMass ((liveReference Inactive (A * Ω * Aᴴ)).submatrix E E) G := by
  intro E Inactive H
  have hRow (a : Inactive) : refMass Ω (H a * A) = refMass (A * Ω * Aᴴ) (H a) := by
    unfold refMass
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  calc
    _ = ∑ a : Inactive, refMass (A * Ω * Aᴴ) (H a) := Finset.sum_congr rfl (fun a _ => hRow a)
    _ = _ := originalDecoderInactiveOuter_reference G (A * Ω * Aᴴ)

/-- Two original target instruction intervals sharing a preparation job have the same instruction index. -/
theorem targetInstructionRosterInterval_eq {lam : ℕ} {C : TargetCircuit}
    {i j job : ℕ}
    (hi₀ : targetInstructionRosterBase lam C i ≤ job)
    (hi₁ : job < targetInstructionRosterBase lam C (i+1))
    (hj₀ : targetInstructionRosterBase lam C j ≤ job)
    (hj₁ : job < targetInstructionRosterBase lam C (j+1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have he : targetInstructionRosterBase lam C (i+1) ≤ targetInstructionRosterBase lam C j :=
      targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)
    exact (Nat.not_lt_of_ge (he.trans hj₀) hi₁).elim
  · exact h
  · have he : targetInstructionRosterBase lam C (j+1) ≤ targetInstructionRosterBase lam C i :=
      targetInstructionRosterBase_mono lam C (Nat.succ_le_of_lt h)
    exact (Nat.not_lt_of_ge (he.trans hi₀) hj₁).elim

/-- At the actual compiler boundary, the only loaded target wires
inside an original Section 10 tree are its selected root packets.
The unopened target auxiliaries have their own original job positions. -/
theorem targetOriginalDecoderTree_loadedWires {lam ambient : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
      (hJobs : run.jobs = protocolPreparationJobs lam C) (_hRoster : B.roster = run.roster)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let L := B.originalCCZRootLayout run hJobs i
      let input := B.selectedPhysicalInput run hJobs hDepth state
      (∀ j, TargetFrozenResourceAt j B run hJobs hDepth state (order j) (resource j) (support j)) →
      TargetResourceWithin B.place support →
      ∀ w ∈ input.initialWires, w ∈ Set.range L.place → w ∈ Set.range (input.root i) := by
  intro μ v depth B run hJobs hRoster hDepth state order resource support L input hFrozen hWithin w hLoaded hTree
  let j := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
    (targetCCZRootIndexEquiv lam C i)
  let root := run.rootAt j
  let first := j.val*cczDistillationNodes depth
  let selectedKey := state.live (targetCCZRootPlacement L hDepth first state)
    (targetCCZRootOrigin L hDepth first state B.keyDigits)
  have hAux : input.auxiliary i = L.targetUseFreshPlacement :=
    (B.selectedDecoderRoot_fromLedger run hJobs hRoster hDepth state (fun _ => ⟨0,0⟩) i selectedKey rfl).2.1
  have hPlace := B.selectedPhysicalInput_ccz run hJobs hDepth state i
  obtain ⟨_,_,hResource⟩ := targetFrozenResource_ccz_rootIndex i B run hJobs hDepth state (order i.val)
    (resource i.val) (support i.val) (hFrozen i.val)
  have hSupport : support i.val = Set.range (input.root i) ∪ Set.range (input.auxiliary i) := by
    rw [hPlace.1,hPlace.2,hResource]
    rfl
  obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i run hJobs
  have hFoot := B.originalCCZBlock_place_in_interval (hJobs.symm.trans root.jobsEq) i hStart hEnd
  obtain ⟨a,⟨_,hInterval⟩,hAddress⟩ := hFoot hTree
  have hWires := targetInitializedPhysicalWires_eq B run hJobs hDepth state order resource support hFrozen
  rw [hWires] at hLoaded
  rcases hLoaded with ⟨⟨q,p⟩,hLive⟩ | ⟨k,_,hFuture⟩
  · let initial := targetInitialLiveGeometry v depth lam C
    have hOld := initial.earlier q p
    have hSame := congrArg (fun p => p.1.val) (B.place.injective (hLive.trans hAddress.symm))
    have hBefore := targetInstructionRosterBase_mono lam C (Nat.zero_le i.val.val)
    exact ((Nat.not_lt_of_ge (hBefore.trans hInterval.1)) (hSame ▸ hOld)).elim
  · obtain ⟨b,hb₀,hb₁,hbAddress⟩ := hWithin k w hFuture
    have hAddressEq : b = a := B.place.injective (hbAddress.trans hAddress.symm)
    have hk : k = i.val := Fin.ext (targetInstructionRosterInterval_eq
      (hAddressEq.symm ▸ hInterval.1) (hAddressEq.symm ▸ hInterval.2) hb₀ hb₁).symm
    subst k
    rw [hSupport] at hFuture
    rcases hFuture with hRoot | ⟨⟨r,p⟩,he⟩
    · exact hRoot
    · have hNot := L.targetUseFresh_not_tree r p
      exact (hNot ((he.symm.trans (congrFun hAux (r,p))) ▸ hTree)).elim

/-- At the actual selected root, the full chronological target input
read is independent of the decoder coordinates already retired by the
original low-weight branch. -/
theorem targetOriginalDecoderActive_targetInitialRead {lam ambient : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
      (hJobs : run.jobs = protocolPreparationJobs lam C) (_hRoster : B.roster = run.roster)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let L := B.originalCCZRootLayout run hJobs i
      let input := B.selectedPhysicalInput run hJobs hDepth state
      let j := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
        (targetCCZRootIndexEquiv lam C i)
      let first := j.val*cczDistillationNodes depth
      let node := cczTreeRoot hDepth
      let member := cczStateMembers (depth := depth) first state.verifierState
      (∀ j, TargetFrozenResourceAt j B run hJobs hDepth state (order j) (resource j) (support j)) →
      TargetResourceWithin B.place support →
      ∀ x : Qubits ambient,
        targetPhysicalInitialRead input x =
          targetPhysicalInitialRead input (L.originalNodeDecoderActiveFill node member
            (L.originalNodeDecoderActiveRead node member x)) := by
  intro μ v depth B run hJobs hRoster hDepth state order resource support L input j first node member hFrozen hWithin x
  let selectedKey := state.live (targetCCZRootPlacement L hDepth first state)
    (targetCCZRootOrigin L hDepth first state B.keyDigits)
  have hPlace : input.root i = L.originalNodeDecoderActivePlace node member :=
    (B.selectedDecoderRoot_fromLedger run hJobs hRoster hDepth state (fun _ => ⟨0,0⟩) i selectedKey rfl).1
  have hWires := targetOriginalDecoderTree_loadedWires i B run hJobs hRoster hDepth state order resource support hFrozen hWithin
  exact L.originalNodeDecoderActiveRead_targetInitial node member input i hPlace hWires _ _
    (L.originalNodeDecoderActiveRead_fill node member _).symm

/-- Restriction to an active decoder row carries the exact loaded
target column through any previously retained ciphertext operator.
Its normalized target reference retains the original outside mass
bound. -/
theorem targetOriginalDecoderActive_cipherPlacement {lam ambient : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
      (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)) (φ : QState ambient),
      let L := B.originalCCZRootLayout run hJobs i
      let input := B.selectedPhysicalInput run hJobs hDepth state
      let j := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm)
        (targetCCZRootIndexEquiv lam C i)
      let node := cczTreeRoot hDepth
      let member := cczStateMembers (depth := depth) (j.val*cczDistillationNodes depth) state.verifierState
      let keys := B.selectedPadInput run hJobs hDepth state initial
      let Active := RegisterBasis v 3 × L.OriginalDecoderExternalReference node member
      let Chart := targetChronologicalBasis v lam C Unit hOut split tracks 0
      let e := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      let fill := L.originalNodeDecoderActiveFill node member
      let read (a : Active) : Chart := e.symm (targetPhysicalInitialRead input (fill a))
      let outside (a : Active) : TargetInitialOutside input := fun w => fill a w.val
      (∀ j, TargetFrozenResourceAt j B run hJobs hDepth state (b.order j) (resource j) (support j)) →
      TargetInitializedJoint B.place resource support run.π initial φ →
      ∃ η : TargetInitialOutside input → ℂ,
        let A := targetPlacedReferenceOperator read (η ∘ outside)
        (∀ (n : ℕ) (K : Matrix (Qubits n) Active ℂ),
          K *ᵥ (φ ∘ fill) = (K * A) *ᵥ keys.initialCipherColumn hOut run.π split tracks b 1 (fun _ : Unit => 1)) ∧
        (A * nativePacketUniformReference Chart * Aᴴ).trace.re ≤ targetInitialOutsideMass input η := by
  intro μ v depth B run hJobs hDepth state initial resource support φ L input j node member keys Active Chart e fill
    read outside hFrozen hInit
  obtain ⟨η,hColumn,_⟩ := targetInitializedJointCipherPlacement_uniformReference hOut split tracks b B run hJobs
    hDepth state initial resource support φ hFrozen hInit
  let target := keys.initialCipherColumn hOut run.π split tracks b 1 (fun _ : Unit => 1)
  let readAmbient (x : Qubits ambient) : Chart := e.symm (targetPhysicalInitialRead input x)
  let outsideAmbient (x : Qubits ambient) : TargetInitialOutside input := fun w => x w.val
  let Aambient := targetPlacedReferenceOperator readAmbient (η ∘ outsideAmbient)
  have hInput : φ = Aambient *ᵥ target := by
    have h := hColumn ambient 1
    change (1 : Matrix (Qubits ambient) (Qubits ambient) ℂ) *ᵥ φ = (1 * Aambient) *ᵥ target at h
    simpa only [Matrix.one_mulVec,Matrix.one_mul] using h
  have hPair : Function.Injective (fun a => (read a,outside a)) := by
    intro a a' h
    have hCore : read a = read a' := congrArg Prod.fst h
    have hOutside : outside a = outside a' := congrArg Prod.snd h
    have hAmbient : fill a = fill a' := targetPhysicalInitialRead_joint_injective input
      (Prod.ext (e.symm.injective hCore) hOutside)
    exact (L.originalNodeDecoderActiveRead_fill node member a).symm.trans
      ((congrArg (L.originalNodeDecoderActiveRead node member) hAmbient).trans
        (L.originalNodeDecoderActiveRead_fill node member a'))
  refine ⟨η,?_,?_⟩
  · intro n K
    have hApply := (targetPlacedReference_afterOperator read (η ∘ outside) K target
      (nativePacketUniformReference Chart)).1
    rw [hApply]
    apply congrArg (K *ᵥ ·)
    funext a
    exact (congrFun hInput (fill a)).trans
      (targetPlacedReferenceOperator_mulVec readAmbient (η ∘ outsideAmbient) target (fill a))
  · let _ : Nonempty Chart := ⟨read (0,fun _ => false)⟩
    exact targetPlacedReference_uniformTrace_le read outside η hPair

end

end QSampVerif
