import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetReadout
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalAcceptedMass
import Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct
import Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12800
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The original strict target records and physical callbacks define a single linear downstream reader on the padded boundary. -/
def targetPhysicalRetainedReadout {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : Orders lam C → Transcript → Str)
    (π : Equiv.Perm (Positions v)) (order : Orders lam C) (key : TargetPhysicalPadInput v lam C) :
    (Orders lam C → Density P) →ₗ[ℂ] (Qubits C.outW.length → ℂ) := by
  let book (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement order
  let selected (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
    targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
  let K (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start (Count lam C)) :=
    adaptivePathKraus P (next (selected z d)) start (Count lam C) a past
  let passed (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start (Count lam C)) :=
    let b := book z d
    let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (key.tape π split tracks b)).1
    (targetNativePauliPath_adaptive π cap b z P (next (selected z d)) start a past).passes 0 (Count lam C) mask
  let read (ρ : Orders lam C → Density P) (z : Qubits C.outW.length) :=
    ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start (Count lam C),
      if passed z d a then (K z d a * ρ (selected z d) * (K z d a)ᴴ).trace else 0
  refine { toFun := read, map_add' := ?_, map_smul' := ?_ }
  · intro ρ σ
    funext z
    change read (ρ+σ) z = read ρ z + read σ z
    simp only [read,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : passed z d a <;> simp [h,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  · intro c ρ
    funext z
    change read (c • ρ) z = c * read ρ z
    simp only [read,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : passed z d a
    · simp only [h,if_true,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    · simp only [h,if_false,mul_zero]

/-- The exact guarded target continuation is a positive effect on each original physical input. -/
theorem targetPhysicalRetainedReadout_nonneg {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : Orders lam C → Transcript → Str)
    (π : Equiv.Perm (Positions v)) (order : Orders lam C) (key : TargetPhysicalPadInput v lam C)
    (ρ : Orders lam C → Density P) (hρ : ∀ s, (ρ s).PosSemidef) (z : Qubits C.outW.length) :
    0 ≤ targetPhysicalRetainedReadout hOut split tracks P cap start past next π order key ρ z := by
  unfold targetPhysicalRetainedReadout
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ => ?_
  let selected := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
  let K := adaptivePathKraus P (next selected) start (Count lam C) a past
  split
  · exact ((hρ selected).mul_mul_conjTranspose_same K).trace_nonneg
  · exact le_rfl

/-- For a fixed original selected physical clock, only the length of the earlier accepted transcript enters the retained reader. -/
theorem targetPhysicalRetainedReadout_prefix_eq_of_length {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past earlier : Transcript) (hClock : past.length = earlier.length)
    (next : Orders lam C → ℕ → Str)
    (π : Equiv.Perm (Positions v)) (order : Orders lam C) (key : TargetPhysicalPadInput v lam C) :
    targetPhysicalRetainedReadout hOut split tracks P cap start past (fun s => next s ∘ List.length) π order key =
      targetPhysicalRetainedReadout hOut split tracks P cap start earlier (fun s => next s ∘ List.length) π order key := by
  apply LinearMap.ext
  intro ρ
  funext z
  unfold targetPhysicalRetainedReadout
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  let b := (d.withOutput z).padRefinement order
  let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (key.tape π split tracks b)).1
  let selected := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
  exact targetNativeSelectedPath_trace_prefix_congr π cap b z P (next selected) start past earlier hClock a mask (ρ selected)

/-- The literal target guard gives exactly the canonical retained readout of the same input density and full raw suffix. -/
theorem protocolNativeLiteralTargetReadout_physicalRetained
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (past : Transcript)
    (P : Prover) (ρ : Density P) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := Count lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tr : Transcript) := V.output (V.view x tape tr)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let key := B.selectedPadInput R hJobs hDepth state initial
      let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
      let cb (sel : Orders lam C) (tr : Transcript) := (chart.command split tracks sel gates reports (tr.length-start)).take cap
      let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → past.length = start → offset x = unary (offset x).length →
      (∀ tr, past <+: tr → let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
        R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) →
      ∀ z : Qubits C.outW.length,
        nativeAcceptedOutput P next output start count past ρ (List.ofFn z) =
          if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start past cb R.π order key (fun _ => ρ) z else 0 := by
  intro x μ v depth ambient gates reports cap start count next output B R hJobs hDepth state initial chart key order cb hasWidth
    hPerm hRoster hPast hOffset hActual z
  have h := protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut tape past P ρ z B R hJobs hDepth state initial hPerm hRoster hPast hOffset hActual
  rw [← targetNativeAcceptedOutput_compiled_decode lam C P next output start count past ρ z]
  exact h

/-- The canonical clean readout has the compiled target law with a first-high remainder. The input uses the same placed matrix at each selected physical continuation. -/
theorem targetPhysicalRetainedReadout_weightedOrderCleanMass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s) ≤ budget)
    (w : Orders lam C → Equiv.Perm (Positions v) → ℝ) (hw : ∀ o π, 0 ≤ w o π) (hWeight : ∀ o π, w o π ≤ 1) :
    let Secrets := TargetPhysicalSecrets v lam C
    let column (k : Secrets) (sel : Orders lam C) := G sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
    let born (k : Secrets) (z : Qubits C.outW.length) :=
      (targetPhysicalRetainedReadout hOut split tracks P cap start past next k.1 k.2.1 k.2.2
        (fun sel => (w k.2.1 k.1 : ℂ) • amplitudeDensity (column k sel)) z).re
    let uniform (z : Qubits C.outW.length) := ∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * born k z
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro Secrets column born uniform
  let unweighted (k : Secrets) (z : Qubits C.outW.length) :=
    (targetPhysicalRetainedReadout hOut split tracks P cap start past next k.1 k.2.1 k.2.2
      (fun sel => amplitudeDensity (column k sel)) z).re
  let one : targetGatePastBasis v lam C Unit 0 → ℂ := fun _ => 1
  have hOne : nativePlainMass one ≤ 1 := by
    change nativePlainMass (fun _ : Unit => (1 : ℂ)) ≤ 1
    simp [nativePlainMass]
  obtain ⟨q,hq,high,hHigh,hMass⟩ := targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedOrderMean hOut split tracks cap P
    next start past unweighted hLen G aux one hOne budget hBudget w hw hWeight (by
      intro k z _
      change (∑ d : TargetStrictGateTape lam C, ∑ a : Path P start (Count lam C), (_ : ℂ)).re = _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      let b := (d.withOutput z).padRefinement k.2.1
      let sel := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let K := adaptivePathKraus P (next sel) start (Count lam C) a past
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
      let passed := (targetNativePauliPath_adaptive k.1 cap b z P (next sel) start a past).passes 0 (Count lam C) mask
      let χ := G sel *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks b (1 : Matrix Unit Unit ℂ) (fun _ : Unit => 1)
      change ((if passed then (K * amplitudeDensity (column k sel) * Kᴴ).trace else 0) : ℂ).re =
        if passed then bornWeight (adaptivePath P (next sel) start (Count lam C) a past χ).2 else 0
      have hOrder (i : TargetCCZIndex lam C) : (record.padRefinement k.2.1).order i.val = b.order i.val :=
        funext fun j => (record.padRefinement_order k.2.1 i j).trans ((d.withOutput z).padRefinement_order k.2.1 i j).symm
      have hCol : column k sel = χ := congrArg (G sel *ᵥ ·)
        (k.2.2.initialColumn_eq_of_cczOrders hOut k.1 split tracks _ b hOrder (1 : Matrix Unit Unit ℂ) (fun _ : Unit => 1))
      by_cases h : passed
      · rw [if_pos h,if_pos h,hCol]
        exact adaptivePathKraus_trace_dyad P (next sel) start (Count lam C) a past _
      · rw [if_neg h,if_neg h,Complex.zero_re])
  refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hMass⟩
  have hBorn (k : Secrets) : born k z = w k.2.1 k.1 * unweighted k z := by
    simp only [born,unweighted,← Pi.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  refine (targetPhysicalSecrets_uniform_sum (fun k => born k z)).trans ?_
  simp_rw [hBorn]
  simp only [← Finset.mul_sum,mul_left_comm ((Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹)]
  exact (hHigh z).2

theorem targetPhysicalRetainedReadout_weightedCleanMass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s) ≤ budget)
    (w : Equiv.Perm (Positions v) → ℝ) (hw : ∀ π, 0 ≤ w π) (hWeight : ∀ π, w π ≤ 1) :
    let Secrets := TargetPhysicalSecrets v lam C
    let column (k : Secrets) (sel : Orders lam C) := G sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
    let born (k : Secrets) (z : Qubits C.outW.length) :=
      (targetPhysicalRetainedReadout hOut split tracks P cap start past next k.1 k.2.1 k.2.2
        (fun sel => (w k.1 : ℂ) • amplitudeDensity (column k sel)) z).re
    let uniform (z : Qubits C.outW.length) := ∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * born k z
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget :=
  targetPhysicalRetainedReadout_weightedOrderCleanMass hOut split tracks P cap start past next hLen G aux record budget hBudget
    (fun _ π => w π) (fun _ π => hw π) (fun _ π => hWeight π)


end

end QSampVerif
