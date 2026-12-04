import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalFreshCipher
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalFutureCipher
import Theorems.Lem_QSampVerif_ProtocolTargetPlacementContraction
import Theorems.Lem_QSampVerif_ProtocolTargetJointInput

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical Matrix
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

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

end QSampVerif
