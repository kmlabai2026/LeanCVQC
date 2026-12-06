import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCleanFourInput
import Theorems.Lem_QSampVerif_ProtocolTargetInitializedCipherPlacement

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 15500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

/-- Read the exact original prepared packets in chronological order and
carry the given outside amplitude on its physical ambient complement. -/
def targetOriginalInitialPlacement {v ambient lam : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (η : TargetInitialOutside chart → ℂ) :
    Matrix (Qubits ambient) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ :=
  let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
  targetPlacedReferenceOperator (E.symm ∘ targetPhysicalInitialRead chart) (fun x => η (fun w => x w.val))

/-- After the clean original Four and CCZ histories, place the zero
and H columns and the actual live CCZ triples into the original target
input. The same ambient reference and prior prover map give its literal
chronological padded column. -/
theorem targetOriginalCleanFourCCZRow_placed {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth)
      (state : NativeCCZKeyState v) (initial : RegisterKeys v (Width lam C))
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (columns : Columns v depth (protocolPreparationJobs lam C))
      (resources : Fin (Last lam C) → QState ambient) (support : Fin (Last lam C) → Set (Fin ambient))
      (φ : QState ambient),
      let F := B.fourReplay gates reports hSlots
      let jobs := protocolPreparationJobs lam C
      let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let chosen := (fun a => a ∈ Set.range (targetOriginalFourRoots v depth lam C))
      let four := forestSelectedProduct F.originalWirePlacement chosen (FourRosterReplay.decorateRoster columns)
      B.perm = flatTrapPermutation R.π →
      (∀ q : Fin (Width lam C),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      (∀ j : Fin (fourPreparationJobIndices jobs).length,
        columns (FourRosterReplay.originalRosterJobIndex jobs j) (FourRosterReplay.originalRosterRootLeaf depth j) =
          F.originalRosterPaddedRoot j) →
      ∀ η : TargetInitialOutside chart → ℂ,
        (∀ x, φ x = four x * (∏ i : TargetCCZIndex lam C, resources i.val x) * η (fun w => x w.val)) →
        TargetInitializedJoint B.place resources support R.π initial φ ∧
        ∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
          K *ᵥ φ =
            (K * targetOriginalInitialPlacement chart hOut split tracks η) *ᵥ
              keys.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1) := by
  intro μ v depth B R hJobs hDepth state initial hSlots columns resources support φ F jobs plans chart keys chosen four
    hPerm hZero hFrozen hRoots η hInput
  let place := (targetInitialLiveGeometry v depth lam C).place.trans B.place
  let reference (x : Qubits ambient) := η (fun w => x w.val)
  have hFour (x : Qubits ambient) :
      four x = (∏ q, cipherBasis v R.π (initial q) false ((ambientPacketBasis place x).1 q)) *
        ∏ i : TargetHadamardIndex lam C, resources i.val x :=
    (targetOriginalFourDecorated_roots_eq B hSlots columns hRoots x).trans
      (targetOriginalFourProduct B hSlots R hJobs hDepth state b.order initial resources support hPerm hZero hFrozen x)
  have hFactor (x : Qubits ambient) :
      φ x = targetRemainingResources resources 0 x *
        (∏ q, cipherBasis v R.π (initial q) false ((ambientPacketBasis place x).1 q)) * reference x := by
    rw [hInput,hFour]
    have hResources : (∏ i : TargetHadamardIndex lam C, resources i.val x) *
        (∏ i : TargetCCZIndex lam C, resources i.val x) = targetRemainingResources resources 0 x := by
      refine (Fintype.prod_subtype_mul_prod_subtype
        (fun i : Fin (Last lam C) => PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false)
        (fun i => resources i x)).trans ?_
      simp only [targetRemainingResources,Nat.zero_le,Finset.filter_true]
    rw [← hResources]
    dsimp only [reference]
    ac_rfl
  have hActive : chart.initialWires = Set.range place ∪ targetActiveFutureWires support 0 :=
    targetInitializedPhysicalWires_eq B R hJobs hDepth state b.order resources support hFrozen
  have hOutside (x y : Qubits ambient)
      (h : ∀ w ∉ Set.range place ∪ targetActiveFutureWires support 0, x w = y w) : reference x = reference y := by
    apply congrArg η
    funext w
    let u : Fin ambient := w.val
    have hMembership := congrArg (fun s : Set (Fin ambient) => u ∈ s) hActive
    exact h u (fun hw => w.2 (hMembership.mpr hw))
  refine ⟨targetInitializedJoint_of_residue B.place resources support R.π initial φ reference hOutside hFactor,?_⟩
  have hRead (x : Qubits ambient) (q : Fin (Width lam C)) :
      (targetPhysicalInitialRead chart x).1 q = (ambientPacketBasis place x).1 q := by
    funext w
    rw [ambientPacketBasis_used]
    rfl
  have hCipher (x : Qubits ambient) :
      φ x = targetRemainingResources resources 0 x *
        (∏ q, cipherBasis v R.π (initial q) false ((targetPhysicalInitialRead chart x).1 q)) * reference x := by
    simpa only [hRead] using hFactor x
  exact targetInitializedResidueCipherPlacement hOut split tracks b B R hJobs hDepth state
    initial resources support φ reference hFrozen hCipher

/-- The original outside amplitude bounds the sum of the positive
chronological reference masses for any physical earlier instrument. -/
theorem targetOriginalInitialPlacement_familyMass_le {v ambient lam n : ℕ} {C : TargetCircuit} {I : Type*} [Fintype I]
    (chart : TargetSelectedPhysicalInput v lam C ambient) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (η : TargetInitialOutside chart → ℂ) (K : I → Matrix (Qubits n) (Qubits ambient) ℂ)
    (hK : (∑ i, (K i)ᴴ * K i) ≤ 1) :
    let E := targetOriginalInitialPlacement chart hOut split tracks η
    (∑ i, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (K i * E)) ≤
      targetInitialOutsideMass chart η :=
  targetPhysicalInitialPlaced_familyMass_le chart η hOut split tracks K hK

/-- Each physical selector may carry its own earlier instrument.
Summing histories and averaging selectors costs the same average
outside mass, with the normalized active target input. -/
theorem targetOriginalInitialPlacement_meanFamilyMass_le
    {v ambient lam n : ℕ} {C : TargetCircuit} {O I : Type*} [Fintype O] [Fintype I]
    (chart : TargetSelectedPhysicalInput v lam C ambient) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (η : O → TargetInitialOutside chart → ℂ)
    (K : O → I → Matrix (Qubits n) (Qubits ambient) ℂ)
    (hK : ∀ o, (∑ i, (K o i)ᴴ * K o i) ≤ 1) :
    let Ω := nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)
    let E (o : O) := targetOriginalInitialPlacement chart hOut split tracks (η o)
    (∑ i, (Fintype.card O : ℝ)⁻¹ * (∑ o, refMass Ω (K o i * E o))) ≤
      (Fintype.card O : ℝ)⁻¹ * (∑ o, targetInitialOutsideMass chart (η o)) := by
  intro Ω E
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => ?_) (by positivity)
  exact targetOriginalInitialPlacement_familyMass_le chart hOut split tracks (η o) (K o) (hK o)

/-- Include the nonnegative preparation history weights in the same
normalized target mass bound. -/
theorem targetOriginalInitialPlacement_weightedMeanFamilyMass_le
    {v ambient lam n : ℕ} {C : TargetCircuit} {O I : Type*} [Fintype O] [Fintype I]
    (chart : TargetSelectedPhysicalInput v lam C ambient) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (η : O → TargetInitialOutside chart → ℂ)
    (K : O → I → Matrix (Qubits n) (Qubits ambient) ℂ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hK : ∀ o, (∑ i, (w i : ℂ) • ((K o i)ᴴ * K o i)) ≤ 1) :
    let Ω := nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)
    let E (o : O) := targetOriginalInitialPlacement chart hOut split tracks (η o)
    (∑ i, w i * ((Fintype.card O : ℝ)⁻¹ * ∑ o, refMass Ω (K o i * E o))) ≤
      (Fintype.card O : ℝ)⁻¹ * (∑ o, targetInitialOutsideMass chart (η o)) := by
  intro Ω E
  let A (o : O) (i : I) := (Real.sqrt (w i) : ℂ) • K o i
  have hSquare (i : I) : (Real.sqrt (w i) : ℂ) * (Real.sqrt (w i) : ℂ) = (w i : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hw i)]
  have hStar (i : I) : star (Real.sqrt (w i) : ℂ) = (Real.sqrt (w i) : ℂ) :=
    Complex.conj_ofReal _
  have hA (o : O) : (∑ i, (A o i)ᴴ * A o i) ≤ 1 := by
    simpa only [A,Matrix.conjTranspose_smul,hStar,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hSquare] using hK o
  have hMass (o : O) (i : I) : refMass Ω (A o i * E o) = w i * refMass Ω (K o i * E o) := by
    rw [show A o i * E o = (Real.sqrt (w i) : ℂ) • (K o i * E o) from Matrix.smul_mul _ _ _,
      refMass_real_smul,Real.sq_sqrt (hw i)]
  have h := targetOriginalInitialPlacement_meanFamilyMass_le chart hOut split tracks η A hA
  dsimp only at h
  change (∑ i, (Fintype.card O : ℝ)⁻¹ * ∑ o, refMass Ω (A o i * E o)) ≤ _ at h
  refine (le_of_eq ?_).trans h
  apply Finset.sum_congr rfl
  intro i _
  simp only [hMass,← Finset.mul_sum]
  ac_rfl

/-- Average the original starting target keys while leaving the same
physical earlier operator and the complete outside dyad in place. -/
theorem targetOriginalInitialPlacement_averageDensity {v ambient lam : ℕ} {C : TargetCircuit} {Outer : Type*}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (hOut : C.outW.Nodup)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (η : TargetInitialOutside chart → ℂ) (K : Matrix Outer (Qubits ambient) ℂ) :
    let E := targetOriginalInitialPlacement chart hOut split tracks η
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let e := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let xy (x : Qubits ambient) := (e.symm (targetPhysicalInitialRead chart x),fun w => x w.val)
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
      (∑ p : TargetPhysicalPadInput v lam C,
        amplitudeDensity ((K * E) *ᵥ p.initialCipherColumn hOut π split tracks b 1 (fun _ : Unit => 1))) =
      physicalConjugation K ((nativePacketUniformReference B ⊗ₖ amplitudeDensity η).submatrix xy xy) :=
  targetPhysicalInitialClear_placedAverageDensity chart η hOut π split tracks b K

end

end QSampVerif
