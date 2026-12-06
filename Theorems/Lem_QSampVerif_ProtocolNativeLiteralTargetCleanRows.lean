import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetMass
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCleanPlacement

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

private abbrev Selectors (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The clean original rows with the same physical initial placement
have a literal accepted output law. Its first-high error uses the
normalized padded mass of the original earlier ciphertext operators. -/
theorem protocolNativeLiteralTargetMass_decompose_cleanPlaced
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (common : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n)
      (K : Selectors lam C → Matrix (Qubits P.n) (Qubits ambient) ℂ)
      (η : Selectors lam C → TargetInitialOutside chart → ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v))),
      let next (o : Selectors lam C) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let E (o : Selectors lam C) := targetOriginalInitialPlacement chart hOut split tracks (η o)
      let G (o : Selectors lam C) := K o * E o
      let budget := (Fintype.card (Selectors lam C) : ℝ)⁻¹ * ∑ o,
        refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G o)
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (amplitudeDensity (input k)) (List.ofFn z)).re
      (∀ k, input k ≠ 0 → (past k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape k)) i.2) = k.2.1 ∧
          ∀ tr, past k <+: tr →
            let view := V.view x (tape k) tr
            (prior.output (prior.view x (tape k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ k z d a, guard k z d a →
        ∃ φ : QState ambient,
          amplitudeDensity (input k) = amplitudeDensity (K (selected k z d) *ᵥ φ) ∧
          φ = E (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 (fun _ : Unit => 1)) →
      let uniform (z : Qubits C.outW.length) := ∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * born k z
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count Secrets hCommon hCount hWidth
    chart tape past input K η aux next book selected E G budget guard born hCharts hRow uniform
  let one : targetGatePastBasis v lam C Unit 0 → ℂ := fun _ => 1
  have hNorm : nativePlainMass one ≤ 1 := by
    simp [one,nativePlainMass,targetGatePastBasis]
  have hRow' (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count)
      (h : guard k z d a) :
      amplitudeDensity (input k) = amplitudeDensity
        (G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 one) := by
    obtain ⟨φ,hInput,hφ⟩ := hRow k z d a h
    exact hInput.trans (congrArg amplitudeDensity ((congrArg (K (selected k z d) *ᵥ ·) hφ).trans
      (Matrix.mulVec_mulVec _ _ _)))
  obtain ⟨q,hq,high,hHigh,hBudget⟩ := protocolNativeLiteralTargetMass_decompose_mean V beforeCCZ prior Pprep
    hContext hSeed split tracks hRuntime lam C hOut P common hCommon hCount hWidth chart tape past input G aux one budget
    hNorm le_rfl hCharts hRow'
  refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hBudget⟩
  exact (targetPhysicalSecrets_uniform_sum (fun k => born k z)).trans (hHigh z).2

end QSampVerif.HNTest.NativeMeasurement
