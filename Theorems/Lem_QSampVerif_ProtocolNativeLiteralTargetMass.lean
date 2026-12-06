import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetReadout
import Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands
import Theorems.Lem_QSampVerif_ProtocolTargetGroupedReadout
import Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 18100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation
open NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

/-- A common ciphertext operator and a single realization of the
initial dyad supply the identical dyad for every later strict output
refinement using the same original order. -/
theorem targetPhysicalInitialRefinement_fixedDyad {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (key : TargetPhysicalPadInput v lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ξ : Unit → ℂ) (input : QState n) (initial current : TargetStrictDecodedTape lam C)
    (hInput : amplitudeDensity input = amplitudeDensity
      (G *ᵥ key.initialCipherColumn hOut π split tracks (initial.padRefinement order) 1 ξ)) :
    amplitudeDensity input = amplitudeDensity
      (G *ᵥ key.initialCipherColumn hOut π split tracks (current.padRefinement order) 1 ξ) := by
  have hOrder (i : TargetCCZIndex lam C) :
      (initial.padRefinement order).order i.val = (current.padRefinement order).order i.val :=
    funext fun g => (initial.padRefinement_order order i g).trans (current.padRefinement_order order i g).symm
  exact hInput.trans (congrArg (fun x => amplitudeDensity (G *ᵥ x))
    (key.initialColumn_eq_of_cczOrders hOut π split tracks (initial.padRefinement order)
      (current.padRefinement order) hOrder 1 ξ))

/-- On an original positive factored row, the literal accepted target
histogram has the normalized compiled component and the original
first-high remainder. Actual accepted charts may carry different tapes
and earlier raw replies at the same clock. The weight of clean
preparation may depend on the hidden permutation. -/
theorem protocolNativeLiteralTargetMass_decompose_weightedMean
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
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n) (G : Orders → Matrix (Qubits P.n) (B 0) ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v)))
      (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (budget : ℝ),
      ∀ (w : Equiv.Perm (Positions v) → ℝ), (∀ π, 0 ≤ w π) → (∀ π, w π ≤ 1) →
      let next (o : Orders) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let placed (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 ξ
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (Matrix.vecMulVec (input k) (star (input k))) (List.ofFn z)).re
      nativePlainMass ξ ≤ 1 →
      ((Fintype.card Orders : ℝ)⁻¹ * (∑ o, refMass (nativePacketUniformReference (B 0)) (G o)) ≤ budget) →
      (∀ k, w k.1 ≠ 0 → input k ≠ 0 → (past k).length = start ∧ offset x = unary (offset x).length ∧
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
      (∀ k z d a, w k.1 ≠ 0 → guard k z d a →
        Matrix.vecMulVec (input k) (star (input k)) = Matrix.vecMulVec (placed k z d) (star (placed k z d))) →
      let uniform (z : Qubits C.outW.length) :=
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card Orders : ℝ)⁻¹ * ∑ o : Orders,
          ∑ π : Equiv.Perm (Positions v), w π * ((Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
            ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z))
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count B Orders Secrets hCommon hCount hWidth
    chart tape past input G aux ξ budget w hw hWeight next book selected placed guard born hξ hBudget hCharts hInput uniform
  have hLen : start+count ≤ P.steps.length := targetNativeReadClock_complete_of_reportWidth P start cap hCount hWidth
  refine targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedMean hOut split tracks cap P next start common born hLen
    G aux ξ hξ budget hBudget w hw hWeight ?_
  intro k z hPositive
  by_cases hZero : input k = 0
  · let ρ := Matrix.vecMulVec (input k) (star (input k))
    have hρ : ρ = 0 := by
      unfold ρ
      rw [hZero]
      ext i j
      simp only [Matrix.vecMulVec_apply,Pi.zero_apply,zero_mul,Matrix.zero_apply]
    have hBorn : born k z = 0 := by
      unfold born
      change (nativeAcceptedOutput P _ _ start count (past k) ρ (List.ofFn z)).re = 0
      rw [hρ,map_zero,Pi.zero_apply,Complex.zero_re]
    rw [hBorn]
    symm
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun a _ => ?_
    change (if guard k z d a then bornWeight (adaptivePath P (next (selected k z d)) start count a common (placed k z d)).2 else 0) = 0
    by_cases h : guard k z d a
    · rw [if_pos h]
      have hPlaced := (hInput k z d a hPositive h).symm.trans hρ
      have hTrace := adaptivePathKraus_trace_dyad P (next (selected k z d)) start count a common (placed k z d)
      dsimp only at hTrace
      rw [hPlaced,Matrix.mul_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re] at hTrace
      exact hTrace.symm
    · exact if_neg h
  obtain ⟨hPast,hOffset,L,R,hJobs,hDepth,state,initial,hPerm,hRoster,hπ,hPlace,hPads,hOrder,hView⟩ := hCharts k hPositive hZero
  let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
  let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
  let ρ := Matrix.vecMulVec (input k) (star (input k))
  have hExact := protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut (tape k) (past k) P ρ z L R hJobs hDepth state initial hPerm hRoster hPast hOffset hView
  have hDecode := targetNativeAcceptedOutput_compiled_decode lam C P send answer start count (past k) ρ z
  change (nativeAcceptedOutput P send answer start count (past k) ρ (List.ofFn z)).re = _
  rw [← hDecode,hExact]
  dsimp only
  rw [if_pos hWidth,hPlace,hPads,hOrder,hπ,Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let b := book k z d
  let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
  let cb₀ (len : ℕ) := (chart.command split tracks (selected k z d) gates reports (len-start)).take cap
  let cb : Transcript → Str := cb₀ ∘ List.length
  let K := adaptivePathKraus P cb start count a common
  have hReplace := targetNativeSelectedPath_trace_prefix_congr k.1 cap b z P cb₀ start (past k) common
    (hPast.trans hCommon.symm) a mask ρ
  change ((if (targetNativePauliPath_adaptive k.1 cap b z P cb start a (past k)).passes 0 count mask then
      let A := adaptivePathKraus P cb start count a (past k)
      (A * ρ * Aᴴ).trace else 0) : ℂ).re = _
  rw [hReplace]
  change ((if guard k z d a then (K * ρ * Kᴴ).trace else 0) : ℂ).re =
    if guard k z d a then bornWeight (adaptivePath P cb start count a common (placed k z d)).2 else 0
  by_cases h : guard k z d a
  · rw [if_pos h,if_pos h]
    have hρ : ρ = Matrix.vecMulVec (placed k z d) (star (placed k z d)) := hInput k z d a hPositive h
    rw [hρ]
    exact adaptivePathKraus_trace_dyad P cb start count a common (placed k z d)
  · rw [if_neg h,if_neg h,Complex.zero_re]

theorem protocolNativeLiteralTargetMass_decompose_mean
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
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n) (G : Orders → Matrix (Qubits P.n) (B 0) ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v)))
      (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (budget : ℝ),
      let next (o : Orders) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let placed (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 ξ
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (Matrix.vecMulVec (input k) (star (input k))) (List.ofFn z)).re
      nativePlainMass ξ ≤ 1 →
      ((Fintype.card Orders : ℝ)⁻¹ * (∑ o, refMass (nativePacketUniformReference (B 0)) (G o)) ≤ budget) →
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
        Matrix.vecMulVec (input k) (star (input k)) = Matrix.vecMulVec (placed k z d) (star (placed k z d))) →
      let uniform (z : Qubits C.outW.length) :=
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card Orders : ℝ)⁻¹ * ∑ o : Orders,
          ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
            ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z)
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count B Orders Secrets hCommon hCount hWidth
    chart tape past input G aux ξ budget
  simpa only [one_mul,ne_eq,one_ne_zero,not_false_eq_true,true_implies] using
    protocolNativeLiteralTargetMass_decompose_weightedMean V beforeCCZ prior Pprep hContext hSeed split tracks
      hRuntime lam C hOut P common hCommon hCount hWidth chart tape past input G aux ξ budget
      (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)

theorem protocolNativeLiteralTargetMass_decompose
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
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n) (G : Orders → Matrix (Qubits P.n) (B 0) ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v)))
      (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (budget : ℝ),
      let next (o : Orders) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let placed (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 ξ
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (Matrix.vecMulVec (input k) (star (input k))) (List.ofFn z)).re
      nativePlainMass ξ ≤ 1 →
      (∀ o, refMass (nativePacketUniformReference (B 0)) (G o) ≤ budget) →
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
        Matrix.vecMulVec (input k) (star (input k)) = Matrix.vecMulVec (placed k z d) (star (placed k z d))) →
      let uniform (z : Qubits C.outW.length) :=
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card Orders : ℝ)⁻¹ * ∑ o : Orders,
          ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
            ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z)
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count B Orders Secrets hCommon hCount hWidth
    chart tape past input G aux ξ budget next book selected placed guard born hξ hBudget
  exact protocolNativeLiteralTargetMass_decompose_mean V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut P common hCommon hCount hWidth chart tape past input G aux ξ budget hξ
    (targetCCZPhysicalSelectorMean_le _ budget hBudget)


end QSampVerif.HNTest.NativeMeasurement
