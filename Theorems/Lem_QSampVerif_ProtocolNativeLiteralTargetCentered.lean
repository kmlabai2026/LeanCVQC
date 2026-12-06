import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetCleanRows
import Theorems.Lem_QSampVerif_ProtocolNativeFullPositiveReadout

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolScale

private abbrev Selectors (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- Bound the centered actual positive accepted histogram after the
original resource histories. Each clean row uses its own selected
physical chart. Preparation and earlier authentication exceptions
retain their original accepted output weights. Clean preparation
may have a bounded weight depending on the hidden trap permutation. -/
theorem protocolNativeLiteralTargetWeightedCleanRows_centered
    {context bank seed retained offset : Str → Str} {I : Type*} [Fintype I]
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (common : Transcript) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (J checks M : ℕ) (h mass : ℝ) (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z) :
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
    ∀ (chart : I → TargetSelectedPhysicalInput v lam C ambient)
      (tape : I → Secrets → Str) (past : I → Secrets → Transcript) (input : I → Secrets → QState P.n)
      (K : I → Selectors lam C → Matrix (Qubits P.n) (Qubits ambient) ℂ)
      (η : ∀ i : I, Selectors lam C → TargetInitialOutside (chart i) → ℂ)
      (_aux : I → Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v))),
      ∀ (w : I → Equiv.Perm (Positions v) → ℝ), (∀ i π, 0 ≤ w i π) → (∀ i π, w i π ≤ 1) →
      let next (i : I) (o : Selectors lam C) (tr : Transcript) :=
        ((chart i).command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let E (i : I) (o : Selectors lam C) := targetOriginalInitialPlacement (chart i) hOut split tracks (η i o)
      let budget (i : I) := (Fintype.card (Selectors lam C) : ℝ)⁻¹ * ∑ o,
        refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (K i o * E i o)
      let guard (i : I) (k : Secrets) (z : Qubits C.outW.length)
          (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next i (selected k z d)) start a common).passes 0 count mask
      let send (i : I) (k : Secrets) (tr : Transcript) := (V.next (V.view x (tape i k) tr)).take cap
      let answer (i : I) (k : Secrets) (tr : Transcript) := V.output (V.view x (tape i k) tr)
      (∀ i k, w i k.1 ≠ 0 → input i k ≠ 0 → (past i k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart i ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun j : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C j.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape i k)) j.2) = k.2.1 ∧
          ∀ tr, past i k <+: tr →
            let view := V.view x (tape i k) tr
            (prior.output (prior.view x (tape i k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ i k z d a, w i k.1 ≠ 0 → guard i k z d a →
        ∃ φ : QState ambient,
          amplitudeDensity (input i k) = amplitudeDensity (K i (selected k z d) *ᵥ φ) ∧
          φ = E i (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 (fun _ : Unit => 1)) →
      (∑ i, weight i * budget i) ≤ mass →
      (∑ z, prep z) ≤ (2*J*Real.exp (-h/16))*mass →
      (∑ z, early z) ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass →
      let compiled := compiledTargetCircuit lam C
      let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
        (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
      let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
      let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * ∑ k : Secrets,
        (secret : ℂ) * nativeAcceptedOutput P (send i k) (answer i k) start count
          (past i k) ((w i k.1 : ℂ) • amplitudeDensity (input i k)) (List.ofFn (route z))) + (prep (route z) : ℂ) + (early (route z) : ℂ)
      acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
        2*nativeFactorizableError J M (3^v) h*mass := by
  intro x μ v depth ambient gates reports cap start count Secrets hCommon hCount hWidth chart tape past input K η aux w hw hCleanWeight
    next book selected E budget guard send answer hCharts hRows hBudget hPrep hEarly compiled route secret Y
  let density (i : I) (k : Secrets) := (w i k.1 : ℂ) • amplitudeDensity (input i k)
  have hPos (i : I) (k : Secrets) : (density i k).PosSemidef := by
    unfold density amplitudeDensity
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.nonneg_iff.mpr ⟨hw i k.1,rfl⟩)
  let read (i : I) (k : Secrets) (z : Qubits C.outW.length) :=
    nativeAcceptedOutput P (send i k) (answer i k) start count (past i k) (density i k) (List.ofFn z)
  have hClean (i : I) : ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ (∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * (read i k z).re) =
        q * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget i :=
    protocolNativeLiteralTargetMass_decompose_weightedCleanPlaced V beforeCCZ prior Pprep
      hContext hSeed split tracks hRuntime lam C hOut P common hCommon hCount hWidth
      (chart i) (tape i) (past i) (input i) (K i) (η i) (aux i) (w i) (hw i) (hCleanWeight i) (hCharts i) (hRows i)
  have hCentered := targetNativePositiveReadout_withExceptions (I := I) (v := v) (lam := lam) (C := C)
    P weight hWeight send answer start count past density hPos
    J checks M h budget mass hMass hChecks hBudget prep early hPrepPos hEarlyPos hPrep hEarly hClean
  exact hCentered

theorem protocolNativeLiteralTargetCleanRows_centered
    {context bank seed retained offset : Str → Str} {I : Type*} [Fintype I]
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (common : Transcript) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (J checks M : ℕ) (h mass : ℝ) (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z) :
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
    ∀ (chart : I → TargetSelectedPhysicalInput v lam C ambient)
      (tape : I → Secrets → Str) (past : I → Secrets → Transcript) (input : I → Secrets → QState P.n)
      (K : I → Selectors lam C → Matrix (Qubits P.n) (Qubits ambient) ℂ)
      (η : ∀ i : I, Selectors lam C → TargetInitialOutside (chart i) → ℂ)
      (_aux : I → Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v))),
      let next (i : I) (o : Selectors lam C) (tr : Transcript) :=
        ((chart i).command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let E (i : I) (o : Selectors lam C) := targetOriginalInitialPlacement (chart i) hOut split tracks (η i o)
      let budget (i : I) := (Fintype.card (Selectors lam C) : ℝ)⁻¹ * ∑ o,
        refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (K i o * E i o)
      let guard (i : I) (k : Secrets) (z : Qubits C.outW.length)
          (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next i (selected k z d)) start a common).passes 0 count mask
      let send (i : I) (k : Secrets) (tr : Transcript) := (V.next (V.view x (tape i k) tr)).take cap
      let answer (i : I) (k : Secrets) (tr : Transcript) := V.output (V.view x (tape i k) tr)
      (∀ i k, input i k ≠ 0 → (past i k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart i ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun j : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C j.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape i k)) j.2) = k.2.1 ∧
          ∀ tr, past i k <+: tr →
            let view := V.view x (tape i k) tr
            (prior.output (prior.view x (tape i k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ i k z d a, guard i k z d a →
        ∃ φ : QState ambient,
          amplitudeDensity (input i k) = amplitudeDensity (K i (selected k z d) *ᵥ φ) ∧
          φ = E i (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 (fun _ : Unit => 1)) →
      (∑ i, weight i * budget i) ≤ mass →
      (∑ z, prep z) ≤ (2*J*Real.exp (-h/16))*mass →
      (∑ z, early z) ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass →
      let compiled := compiledTargetCircuit lam C
      let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
        (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
      let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
      let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * ∑ k : Secrets,
        (secret : ℂ) * nativeAcceptedOutput P (send i k) (answer i k) start count
          (past i k) (amplitudeDensity (input i k)) (List.ofFn (route z))) + (prep (route z) : ℂ) + (early (route z) : ℂ)
      acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
        2*nativeFactorizableError J M (3^v) h*mass := by
  intro x μ v depth ambient gates reports cap start count Secrets hCommon hCount hWidth chart tape past input K η aux
  simpa only [Complex.ofReal_one,one_smul,ne_eq,one_ne_zero,not_false_eq_true,true_implies] using
    protocolNativeLiteralTargetWeightedCleanRows_centered V beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
      lam C hOut P common weight hWeight J checks M h mass hMass hChecks prep early hPrepPos hEarlyPos
      hCommon hCount hWidth chart tape past input K η aux (fun _ _ => 1) (fun _ _ => by norm_num) (fun _ _ => le_rfl)

end QSampVerif.HNTest.NativeMeasurement
