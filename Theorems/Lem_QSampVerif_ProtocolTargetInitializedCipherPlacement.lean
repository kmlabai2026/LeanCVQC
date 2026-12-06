import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalFreshCipher
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalFutureCipher
import Theorems.Lem_QSampVerif_ProtocolTargetPlacementContraction
import Theorems.Lem_QSampVerif_ProtocolTargetJointInput
import Theorems.Lem_QSampVerif_ProtocolTargetInitialPadMass

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- After uniform original target pads, the physical register and
carried reference retain the exact joint prepared covariance under any
common earlier matrix. -/
theorem targetPhysicalInitialClear_placedAverageDensity {v lam ambient : ℕ} {C : TargetCircuit} {Outer : Type*}
    (input : TargetSelectedPhysicalInput v lam C ambient) (η : TargetInitialOutside input → ℂ)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (K : Matrix Outer (Qubits ambient) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let e := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let read (x : Qubits ambient) : B := e.symm (targetPhysicalInitialRead input x)
    let outside (x : Qubits ambient) : TargetInitialOutside input := fun w => x w.val
    let placed := targetPlacedReferenceOperator read (η ∘ outside)
    let order (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let clear : B → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ e
    let pad (p : TargetPhysicalPadInput v lam C) :=
      targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0
    let joint (x : Qubits ambient) := (read x,outside x)
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
      (∑ p : TargetPhysicalPadInput v lam C, amplitudeDensity ((K * placed) *ᵥ (pad p *ᵥ clear))) =
    physicalConjugation K ((nativePacketUniformReference B ⊗ₖ amplitudeDensity η).submatrix joint joint) := by
  intro B e read outside placed order clear pad joint
  have h := targetPhysicalInitialClear_averageDensity hOut π split tracks b (K * placed)
  refine h.trans ?_
  have hCov := targetPlacedReference_uniformDensity read outside η
  change placed * nativePacketUniformReference B * placedᴴ =
    (nativePacketUniformReference B ⊗ₖ amplitudeDensity η).submatrix joint joint at hCov
  change (K * placed) * nativePacketUniformReference B * (K * placed)ᴴ =
    K * (nativePacketUniformReference B ⊗ₖ amplitudeDensity η).submatrix joint joint * Kᴴ
  rw [← hCov,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A trace-nonincreasing family at the original target boundary has a
common budget on the genuine outside wires, summed over its refined
records. -/
theorem targetPhysicalInitialPlaced_familyMass_le {v lam ambient : ℕ} {C : TargetCircuit}
    {Outer S : Type*} [Fintype Outer] [Fintype S]
    (input : TargetSelectedPhysicalInput v lam C ambient) (η : TargetInitialOutside input → ℂ)
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (K : S → Matrix Outer (Qubits ambient) ℂ) (hK : (∑ s, (K s)ᴴ * K s) ≤ 1) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let e := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let read (x : Qubits ambient) : B := e.symm (targetPhysicalInitialRead input x)
    let outside (x : Qubits ambient) : TargetInitialOutside input := fun w => x w.val
    let placed := targetPlacedReferenceOperator read (η ∘ outside)
    (∑ s, refMass (nativePacketUniformReference B) (K s * placed)) ≤ targetInitialOutsideMass input η := by
  intro B e read outside placed
  let _ : Nonempty B := ⟨read (fun _ => false)⟩
  have hInjective : Function.Injective (fun x => (read x,outside x)) := by
    intro x y h
    have hCore : read x = read y := congrArg Prod.fst h
    have hRest : outside x = outside y := congrArg Prod.snd h
    exact targetPhysicalInitialRead_joint_injective input (Prod.ext (e.symm.injective hCore) hRest)
  exact targetPlacedReference_uniformFamilyMass_le read outside η hInjective K hK

/-- The initial read's packet coordinates are exactly the initialized
live bank and the supports of all actual frozen original resources. -/
theorem targetInitializedPhysicalWires_eq {lam ambient : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (orders : Fin (Last lam C) → Fin 3 → Bool) (resource : Fin (Last lam C) → QState ambient)
      (support : Fin (Last lam C) → Set (Fin ambient)),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (orders i) (resource i) (support i)) →
      input.initialWires = Set.range input.initial ∪ targetActiveFutureWires support 0 := by
  intro μ v depth B R hJobs hDepth state orders resource support input hResource
  have hHadamard (i : TargetHadamardIndex lam C) : support i.val = Set.range (input.hadamard i) := by
    rcases hResource i.val with ⟨q,hGate,pads,hSupport,_,_⟩ | ⟨op,hGate,bank,hColumn,hSupport⟩
    · have hPlace : input.hadamard i = (targetHadamardResourceAddress v depth lam C i.val q hGate).trans B.place :=
        B.selectedPhysicalInput_hadamard R hJobs hDepth state i.val q hGate
      exact hSupport.trans (congrArg Set.range hPlace).symm
    · have hTag := i.2
      simp only [hGate,PhysicalEmitter.gateTag,Bool.true_eq_false] at hTag
  have hCCZ (i : TargetCCZIndex lam C) : support i.val = Set.range (input.root i) ∪ Set.range (input.auxiliary i) := by
    rcases hResource i.val with ⟨q,hGate,pads,hSupport,hColumn,hPads⟩ | ⟨op,hGate,bank,hColumn,hSupport⟩
    · exact (i.2 (by rw [hGate]; rfl)).elim
    · let k := targetCCZRootOrdinal lam C i.val.val
      let hk := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at i)).choose
      let P := (R.rootAt ⟨k,hk⟩).layout
      let root := targetCCZRootPlacement P hDepth (k*cczDistillationNodes depth) state
      have hPlace : input.root i = root ∧ input.auxiliary i = P.targetUseFreshPlacement :=
        B.selectedPhysicalInput_ccz R hJobs hDepth state i
      have hSupport' : support i.val = Set.range root ∪ Set.range P.targetUseFreshPlacement := hSupport
      exact hSupport'.trans (congrArg₂ (· ∪ ·) (congrArg Set.range hPlace.1).symm (congrArg Set.range hPlace.2).symm)
  ext w
  constructor
  · rintro (h | ⟨i,h⟩ | ⟨i,h⟩ | ⟨i,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.val,Nat.zero_le _,(hHadamard i).symm ▸ h⟩
    · exact Or.inr ⟨i.val,Nat.zero_le _,(hCCZ i).symm ▸ Or.inl h⟩
    · exact Or.inr ⟨i.val,Nat.zero_le _,(hCCZ i).symm ▸ Or.inr h⟩
  · rintro (h | ⟨i,_,h⟩)
    · exact Or.inl h
    · cases hGate : (compiledTargetWord lam C)[i] with
      | h q =>
        let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
        exact Or.inr (Or.inl ⟨j,hHadamard j ▸ h⟩)
      | ccz a d e =>
        let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
        have hOn : w ∈ Set.range (input.root j) ∪ Set.range (input.auxiliary j) := hCCZ j ▸ h
        exact Or.inr (Or.inr (hOn.elim (fun r => Or.inl ⟨j,r⟩) (fun p => Or.inr ⟨j,p⟩)))

/-- Keep an explicitly supplied reference amplitude fixed while
placing the independently padded, original ideal target packets. -/
theorem targetInitializedResidueCipherPlacement {lam ambient : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)) (resources : Fin (Last lam C) → QState ambient)
      (support : Fin (Last lam C) → Set (Fin ambient)) (φ reference : QState ambient),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let order (j : ℕ) := if hj : j < Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      let L := targetChronologicalBasis v lam C Unit hOut split tracks
      let clear : L 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
      let pad := targetChronologicalPad hOut R.π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      let read (x : Qubits ambient) := E.symm (targetPhysicalInitialRead input x)
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      (∀ x : Qubits ambient, φ x = targetRemainingResources resources 0 x *
        (∏ q, cipherBasis v R.π (initial q) false ((targetPhysicalInitialRead input x).1 q)) *
        reference x) →
      ∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
        K *ᵥ φ = (K * targetPlacedReferenceOperator read reference) *ᵥ (pad *ᵥ clear) := by
  intro μ v depth B R hJobs hDepth state initial resources support φ reference input keys p order E L clear pad read hResources hInput n K
  let chart := targetPhysicalInitialRead input
  let physical : QState ambient := fun x =>
    reference x * ((∏ q, cipherBasis v R.π (padComponents _ (p.1 q)) false ((chart x).1 q)) *
      (targetGateFuturePad R.π split tracks b 0 (Last lam C) p.2 *ᵥ targetClearGateFuture v lam C order 0 (Last lam C)) (chart x).2.1)
  have hCore : φ = physical := by
    funext x
    have hF :
        (targetGateFuturePad R.π split tracks b 0 (Last lam C) p.2 *ᵥ targetClearGateFuture v lam C order 0 (Last lam C)) (chart x).2.1 =
          targetRemainingResources resources 0 x :=
      targetPhysicalFutureCipher_product input R.π split tracks b p order resources x
        (fun i => targetPhysicalFreshCipher_fromAccepted split tracks b i B R hJobs hDepth state initial (resources i) (support i) (hResources i) x)
        0 (Nat.zero_le _)
    have hPad (q : Fin (Width lam C)) : padComponents _ (p.1 q) = initial q :=
      (padComponents (Positions v)).apply_symm_apply _
    unfold physical
    rw [hF,hInput x]
    simp only [hPad]
    ac_rfl
  rw [hCore]
  exact targetOriginalPhysicalProduct_afterOperator hOut R.π split tracks b p order chart reference K

/-- An original clean prepared target product, with its carried
spectator amplitude, is exactly the input column for the original
whole-word Pauli expansion. The earlier native operator and the
spectator are part of the explicit rectangular ciphertext operator. -/
theorem targetInitializedJointCipherPlacement {lam ambient : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)) (resources : Fin (Last lam C) → QState ambient)
      (support : Fin (Last lam C) → Set (Fin ambient)) (φ : QState ambient),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let order (j : ℕ) := if hj : j < Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      let L := targetChronologicalBasis v lam C Unit hOut split tracks
      let clear : L 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
      let pad := targetChronologicalPad hOut R.π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      let read (x : Qubits ambient) := E.symm (targetPhysicalInitialRead input x)
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      TargetInitializedJoint B.place resources support R.π initial φ →
      ∃ reference : QState ambient,
        (∀ x y : Qubits ambient,
          (∀ w ∉ Set.range input.initial ∪ targetActiveFutureWires support 0, x w = y w) → reference x = reference y) ∧
        ∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ),
          K *ᵥ φ = (K * targetPlacedReferenceOperator read reference) *ᵥ (pad *ᵥ clear) := by
  intro μ v depth B R hJobs hDepth state initial resources support φ input keys p order E L clear pad read hResources hInit
  obtain ⟨residue,hSupport,hInput⟩ := hInit
  let place := (targetInitialLiveGeometry v depth lam C).place.trans B.place
  let reference (x : Qubits ambient) := residue (ambientPacketBasis place x).2
  refine ⟨reference,?_,?_⟩
  · intro x y h
    apply hSupport
    intro j hj
    have hw : j.val ∉ Set.range input.initial ∪ targetActiveFutureWires support 0 := by
      exact fun h => h.elim j.2 hj
    exact h j.val hw
  · have hFactor (x : Qubits ambient) : φ x = targetRemainingResources resources 0 x *
        (∏ q, cipherBasis v R.π (initial q) false ((targetPhysicalInitialRead input x).1 q)) * reference x := by
      have hI (q : Fin (Width lam C)) : (targetPhysicalInitialRead input x).1 q = (ambientPacketBasis place x).1 q := by
        funext w
        rw [ambientPacketBasis_used]
        rfl
      simpa only [hI] using hInput x
    exact targetInitializedResidueCipherPlacement hOut split tracks b B R hJobs hDepth state initial
      resources support φ reference hResources hFactor

/-- A clean original target product carries a reference on exactly
the outside wires. The original normalized ciphertext covariance uses
at most the squared norm of that reference, with the same placed
operator as the exact initialized ket. -/
theorem targetInitializedJointCipherPlacement_uniformReference {lam ambient : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (Width lam C)) (resources : Fin (Last lam C) → QState ambient)
      (support : Fin (Last lam C) → Set (Fin ambient)) (φ : QState ambient),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let keys := B.selectedPadInput R hJobs hDepth state initial
      let p := keys.tape R.π split tracks b
      let order (j : ℕ) := if hj : j < Last lam C then b.order ⟨j,hj⟩ else fun _ => false
      let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      let L := targetChronologicalBasis v lam C Unit hOut split tracks
      let clear : L 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
      let pad := targetChronologicalPad hOut R.π split tracks b (1 : Matrix Unit Unit ℂ) p 0
      let read (x : Qubits ambient) : L 0 := E.symm (targetPhysicalInitialRead input x)
      let Outside := TargetInitialOutside input
      let outside (x : Qubits ambient) : Outside := fun w => x w.val
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (b.order i) (resources i) (support i)) →
      TargetInitializedJoint B.place resources support R.π initial φ →
      ∃ η : Outside → ℂ,
        let A := targetPlacedReferenceOperator read (η ∘ outside)
        (∀ (n : ℕ) (K : Matrix (Qubits n) (Qubits ambient) ℂ), K *ᵥ φ = (K * A) *ᵥ (pad *ᵥ clear)) ∧
          (A * nativePacketUniformReference (L 0) * Aᴴ).trace.re ≤ targetInitialOutsideMass input η := by
  intro μ v depth B R hJobs hDepth state initial resources support φ input keys p order E L clear pad read Outside outside hResources hInit
  obtain ⟨reference,hSupport,hState⟩ := targetInitializedJointCipherPlacement hOut split tracks b B R hJobs hDepth state
    initial resources support φ hResources hInit
  have hSet := targetInitializedPhysicalWires_eq B R hJobs hDepth state b.order resources support hResources
  have hRef (x y : Qubits ambient) (h : ∀ w ∈ {w : Fin ambient | w ∉ input.initialWires}, x w = y w) :
      reference x = reference y := by
    apply hSupport x y
    intro w hw
    exact h w (fun e => hw (hSet ▸ e))
  obtain ⟨η,hη⟩ := targetHistory_restrict {w : Fin ambient | w ∉ input.initialWires} reference hRef
  have hReference : reference = η ∘ outside := funext hη
  have hInjective : Function.Injective (fun x => (read x,outside x)) := by
    intro x y h
    have hCore : read x = read y := congrArg Prod.fst h
    have hRest : outside x = outside y := congrArg Prod.snd h
    apply targetPhysicalInitialRead_joint_injective input
    exact Prod.ext (E.symm.injective hCore) hRest
  refine ⟨η,?_,?_⟩
  · intro n K
    rw [← hReference]
    exact hState n K
  · let _ : Nonempty (L 0) := ⟨read (fun _ => false)⟩
    unfold targetInitialOutsideMass
    exact targetPlacedReference_uniformTrace_le read outside η hInjective

end QSampVerif
