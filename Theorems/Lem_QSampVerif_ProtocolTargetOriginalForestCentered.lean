import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalReference
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalRetainedCentered
import Theorems.Lem_QSampVerif_CCZNativeOriginalChronologicalWeights

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
  Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

/-- A forest first-high charge reserves one factor per actual chronological CCZ node. -/
theorem TriorthogonalCCZ.NativeCCZRun.originalCCZForest_checkCap {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (hOut : 0 < C.outW.length) :
    R.nodes+1 ≤ protocolNativeCheckedBitCap lam C := by
  have hRounds : R.horizon = protocolCCZDistillationRounds lam C := by
    unfold NativeCCZRun.horizon NativeCCZRun.nodes protocolCCZDistillationRounds
    rw [hJobs,cczRootJobIndices_length,Nat.mul_assoc]
  have hNodes : R.nodes ≤ R.horizon :=
    Nat.le_mul_of_pos_right R.nodes (by decide : 0 < cczDistillationNodeRounds)
  have hThrough : R.horizon ≤ protocolThroughCCZRounds lam C := by
    rw [hRounds,protocolThroughCCZRounds]
    exact Nat.le_add_left _ _
  have hWidth : 0 < protocolFourReportSlots lam C := by unfold protocolFourReportSlots; positivity
  exact (Nat.add_le_add_right
    (hNodes.trans (hThrough.trans (Nat.le_mul_of_pos_right _ hWidth))) 1).trans
    (protocolNativeCheckedBitCap_coversPreparation lam C hOut)

/-- Sum the actual accepted early output over the first-high chronological cut and the visible histories. -/
theorem originalCCZChronologicalAcceptedHigh_le {A O : Type*} [Fintype A] [Fintype O]
    (steps distance : ℕ) (budget : (j : ℕ) → (Fin j → A) → ℝ)
    (high : (j : ℕ) → (Fin j → A) → O → ℝ)
    (hBudget : ∀ j (p : Fin j → A), (∑ a, budget (j+1) (Fin.snoc p a)) ≤ budget j p)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^distance*budget j p) :
    (∑ z, ∑ j ∈ Finset.range steps, ∑ p, high j p z) ≤
      (steps : ℝ)*(2/3 : ℝ)^distance*budget 0 Fin.elim0 := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
  exact originalCCZChronologicalHigh_le steps ((2/3 : ℝ)^distance) (by positivity)
    budget (fun j p => ∑ z, high j p z) hBudget hHigh

/-- Sum the original clean CCZ refinement weights at a fixed visible history before applying the common target effect. -/
theorem originalCCZSurvivingWeight_sumRead {A H Code D O : Type*} [Fintype H]
    [AddCommMonoid D] [Module ℂ D] [AddCommMonoid O] [Module ℂ O]
    (initial : Code → H → ℝ)
    (refineAt : (j : ℕ) → (Fin j → A) → A → Code → H → H → ℝ)
    (k : ℕ) (p : Fin k → A) (c : Code) (read : D →ₗ[ℂ] O) (ρ : D) :
    (∑ a, (originalCCZSurvivingWeight initial refineAt k p c a : ℂ) • read ρ) =
      read (((∑ a, originalCCZSurvivingWeight initial refineAt k p c a : ℝ) : ℂ) • ρ) := by
  rw [map_smul,Complex.ofReal_sum,Finset.sum_smul]

/-- Center the actual clean target continuation of the original CCZ forest. The visible operator and
the original target reader are shared across the surviving clear refinements. -/
theorem targetPhysicalRetainedReadout_centered_of_originalForest {I H : Type*} [Fintype I] [Fintype H]
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start : ℕ)
    (past : I → Transcript) (next : I → Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : I → Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : I → Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (W : I → Orders lam C → Equiv.Perm (Positions v) → H → ℝ) (hW : ∀ i o π a, 0 ≤ W i o π a)
    (hSurvive : ∀ i o π, ∑ a, W i o π a ≤ 1)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (hLocal : ∀ i, (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G i s) ≤ budget i)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass)
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (i : I) (k : Secrets) (sel : Orders lam C) := amplitudeDensity (G i sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (i : I) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i)
        k.1 k.2.1 k.2.2 (density i k) z
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z = (∑ i, (weight i : ℂ) * ∑ k : Secrets, (secret : ℂ) *
      ∑ a, (W i k.2.1 k.1 a : ℂ) * retained i k (route z)) + (prep (route z) : ℂ) + (early (route z) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro Secrets secret density retained route hY
  let w (i : I) (o : Orders lam C) (π : Equiv.Perm (Positions v)) := ∑ a, W i o π a
  have hw (i : I) (o : Orders lam C) (π : Equiv.Perm (Positions v)) : 0 ≤ w i o π :=
    Finset.sum_nonneg fun a _ => hW i o π a
  have hCentered := targetPhysicalRetainedReadout_centered_orderWeight hOut split tracks P cap start past next hLen G aux record
    weight hWeight w hw hSurvive J checks M h budget mass hMass hChecks hBudget hLocal
    prep early hPrepPos hEarlyPos hPrep hEarly
  let clean (i : I) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
    targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i)
      k.1 k.2.1 k.2.2 ((w i k.2.1 k.1 : ℂ) • density i k) z
  have he (i : I) (z : Qubits C.outW.length) : clean i z =
      ∑ k : Secrets, (secret : ℂ) * ∑ a, (W i k.2.1 k.1 a : ℂ) * retained i k z := by
    refine Finset.sum_congr rfl fun k _ => congrArg ((secret : ℂ) * ·) ?_
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,w,Complex.ofReal_sum,Finset.sum_mul,retained]
  have hOutput : Y = fun z => (∑ i, (weight i : ℂ) * clean i (route z)) +
      (prep (route z) : ℂ) + (early (route z) : ℂ) := by
    funext z
    simp only [he]
    exact hY z
  rw [hOutput]
  exact hCentered

/-- The original first-high CCZ output and all final clean refinements use one incoming normalized reference budget. -/
theorem targetPhysicalRetainedReadout_centered_of_chronologicalForest {A H : Type*} [Fintype A] [Fintype H]
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : (Fin steps → A) → Transcript) (next : (Fin steps → A) → Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : (Fin steps → A) → Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : (Fin steps → A) → Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (initial : (Orders lam C × Equiv.Perm (Positions v)) → H → ℝ)
    (refineAt : (j : ℕ) → (Fin j → A) → A → (Orders lam C × Equiv.Perm (Positions v)) → H → H → ℝ)
    (hInitial : ∀ k, (∀ a, 0 ≤ initial k a) ∧ ∑ a, initial k a ≤ 1)
    (hStep : ∀ j p a k b, (∀ t, 0 ≤ refineAt j p a k b t) ∧ ∑ t, refineAt j p a k b t ≤ 1)
    (budget : (j : ℕ) → (Fin j → A) → ℝ)
    (high : (j : ℕ) → (Fin j → A) → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : Fin j → A), (∑ a, budget (j+1) (Fin.snoc p a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 Fin.elim0)
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : Fin steps → A) (k : Secrets) (sel : Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : Fin steps → A) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let W (p : Fin steps → A) (o : Orders lam C) (π : Equiv.Perm (Positions v)) :=
      originalCCZSurvivingWeight initial refineAt steps p (o,π)
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 Fin.elim0) := by
  intro Secrets secret density retained W route hY
  let early (z : Qubits C.outW.length) := ∑ j ∈ Finset.range steps, ∑ p, high j p z
  have hEarlyPos (z : Qubits C.outW.length) : 0 ≤ early z :=
    Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun p _ => hHighPos j (Finset.mem_range.mp hj) p z
  have hEarly := originalCCZChronologicalAcceptedHigh_le steps (3^v) budget high hBudget hHigh
  have hW (p : Fin steps → A) (o : Orders lam C) (π : Equiv.Perm (Positions v)) :=
    originalCCZSurvivingWeight_subprobability initial refineAt hInitial hStep steps p (o,π)
  have hTerminal : (∑ p, (1 : ℝ)*budget steps p) ≤ budget 0 Fin.elim0 := by
    simpa only [one_mul] using joint_outer_history_budget budget hBudget steps
  have hPrep : (∑ _ : Qubits C.outW.length, (0 : ℝ)) ≤
      (2*(0 : ℝ)*Real.exp (-h/16))*budget 0 Fin.elim0 := by simp
  refine targetPhysicalRetainedReadout_centered_of_originalForest hOut split tracks P cap start past next hLen G aux record
    (fun _ => 1) (fun _ => zero_le_one) W (fun p o π => (hW p o π).1) (fun p o π => (hW p o π).2)
    0 steps M h (budget steps) (budget 0 Fin.elim0) hMass hChecks hTerminal hLocal (fun _ => 0) early
    (fun _ => le_rfl) hEarlyPos (by simpa only [Nat.cast_zero] using hPrep) hEarly Y ?_
  intro z
  simpa only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,add_zero] using hY z

end

end QSampVerif
