import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestCentered
import Theorems.Lem_QSampVerif_CCZNativeOriginalDependentFold

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
  Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Visible (A : ℕ → Type) := OriginalCCZVisiblePrefix A

section
variable {A : ℕ → Type} [∀ k, Fintype (A k)]

/-- Each dependent chronological reply clock draws from the budget of
its exact preceding ciphertext prefix. -/
theorem originalCCZDependent_budget_le
    (budget : (j : ℕ) → Visible A j → ℝ)
    (hBudget : ∀ j (p : Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p) (k : ℕ) :
    (∑ p : Visible A k, budget k p) ≤ budget 0 () := by
  induction k with
  | zero => rw [Fintype.sum_unique]
  | succ k ih =>
    have hProd : (∑ p : Visible A (k+1), budget (k+1) p) =
        ∑ p : Visible A k, ∑ a : A k, budget (k+1) (p,a) :=
      Fintype.sum_prod_type (fun p : Visible A k × A k => budget (k+1) p)
    rw [hProd]
    exact (Finset.sum_le_sum fun p _ => hBudget k p).trans ih

/-- Add the accepted first-high masses on the exact dependent visible
reply chronology, with one charge at each original node. -/
theorem originalCCZDependentAcceptedHigh_le {O : Type*} [Fintype O]
    (steps distance : ℕ) (budget : (j : ℕ) → Visible A j → ℝ)
    (high : (j : ℕ) → Visible A j → O → ℝ)
    (hBudget : ∀ j (p : Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^distance*budget j p) :
    (∑ z, ∑ j ∈ Finset.range steps, ∑ p, high j p z) ≤
      (steps : ℝ)*(2/3 : ℝ)^distance*budget 0 () := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
  calc
    _ ≤ ∑ _ ∈ Finset.range steps, (2/3 : ℝ)^distance * budget 0 () := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ ≤ ∑ p, (2/3 : ℝ)^distance * budget j p :=
          Finset.sum_le_sum fun p _ => hHigh j (Finset.mem_range.mp hj) p
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (originalCCZDependent_budget_le budget hBudget j) (by positivity)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

/-- Center the original forest output on its exact reply clocks and
the conditional probabilities of its actual clear refinements. -/
theorem targetPhysicalRetainedReadout_centered_of_dependentWeights
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : Visible A steps → Transcript) (next : Visible A steps → Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : Visible A steps → Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Visible A steps → Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (H : Orders lam C → Equiv.Perm (Positions v) → Visible A steps → Type*)
    [∀ o π p, Fintype (H o π p)]
    (W : (p : Visible A steps) → (o : Orders lam C) → (π : Equiv.Perm (Positions v)) → H o π p → ℝ)
    (hW : ∀ p o π, (∀ a, 0 ≤ W p o π a) ∧ ∑ a, W p o π a ≤ 1)
    (budget : (j : ℕ) → Visible A j → ℝ)
    (high : (j : ℕ) → Visible A j → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 ())
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : Visible A steps) (k : Secrets) (sel : Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : Visible A steps) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 ()) := by
  intro Secrets secret density retained route hY
  let early (z : Qubits C.outW.length) := ∑ j ∈ Finset.range steps, ∑ p, high j p z
  let w (p : Visible A steps) (o : Orders lam C) (π : Equiv.Perm (Positions v)) := ∑ a, W p o π a
  have hw (p : Visible A steps) (o : Orders lam C) (π : Equiv.Perm (Positions v)) : 0 ≤ w p o π :=
    Finset.sum_nonneg fun a _ => (hW p o π).1 a
  have hEarlyPos (z : Qubits C.outW.length) : 0 ≤ early z :=
    Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun p _ => hHighPos j (Finset.mem_range.mp hj) p z
  have hEarly := originalCCZDependentAcceptedHigh_le steps (3^v) budget high hBudget hHigh
  have hTerminal : (∑ p : Visible A steps, (1 : ℝ)*budget steps p) ≤ budget 0 () := by
    simpa only [one_mul] using originalCCZDependent_budget_le budget hBudget steps
  have hPrep : (∑ _ : Qubits C.outW.length, (0 : ℝ)) ≤
      (2*(0 : ℝ)*Real.exp (-h/16))*budget 0 () := by simp
  have hCentered := targetPhysicalRetainedReadout_centered_orderWeight hOut split tracks P cap start past next hLen G aux record
    (fun _ => 1) (fun _ => zero_le_one) w hw (fun p o π => (hW p o π).2)
    0 steps M h (budget steps) (budget 0 ()) hMass hChecks hTerminal hLocal (fun _ => 0) early
    (fun _ => le_rfl) hEarlyPos (by simpa only [Nat.cast_zero] using hPrep) hEarly
  let clean (p : Visible A steps) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
    targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
      k.1 k.2.1 k.2.2 ((w p k.2.1 k.1 : ℂ) • density p k) z
  have he (p : Visible A steps) (z : Qubits C.outW.length) : clean p z =
      ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k z := by
    refine Finset.sum_congr rfl fun k _ => congrArg ((secret : ℂ) * ·) ?_
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,w,Complex.ofReal_sum,Finset.sum_mul,retained]
  have hOutput : Y = fun z => (∑ p, (1 : ℂ)*clean p (route z)) +
      ((0 : ℝ) : ℂ) + (early (route z) : ℂ) := by
    funext z
    simp only [one_mul,Complex.ofReal_zero,add_zero,he]
    exact hY z
  rw [hOutput]
  exact hCentered


/-- Compose one common hidden refinement alphabet through each original
chronological physical reply path before using the strict target test. -/
theorem targetPhysicalRetainedReadout_centered_of_dependentForest
    {H : (k : ℕ) → Visible A k → Type*} [∀ k p, Fintype (H k p)]
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : Visible A steps → Transcript) (next : Visible A steps → Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : Visible A steps → Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Visible A steps → Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (initial : (Orders lam C × Equiv.Perm (Positions v)) → H 0 () → ℝ)
    (refineAt : (j : ℕ) → (p : Visible A j) → (a : A j) → (Orders lam C × Equiv.Perm (Positions v)) →
      H j p → H (j+1) (p,a) → ℝ)
    (hInitial : ∀ k, (∀ a, 0 ≤ initial k a) ∧ ∑ a, initial k a ≤ 1)
    (hStep : ∀ j p a k b, (∀ t, 0 ≤ refineAt j p a k b t) ∧ ∑ t, refineAt j p a k b t ≤ 1)
    (budget : (j : ℕ) → Visible A j → ℝ)
    (high : (j : ℕ) → Visible A j → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 ())
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : Visible A steps) (k : Secrets) (sel : Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : Visible A steps) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let W (p : Visible A steps) (o : Orders lam C) (π : Equiv.Perm (Positions v)) :=
      originalCCZDependentWeight initial refineAt steps p (o,π)
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 ()) := by
  intro Secrets secret density retained W route hY
  apply targetPhysicalRetainedReadout_centered_of_dependentWeights hOut split tracks P cap start steps past next hLen G aux record
    (fun _ _ p => H steps p) W _ budget high hHighPos hHigh hBudget hLocal M h hChecks hMass Y _
  · intro p o π
    exact originalCCZDependentWeight_subprobability initial refineAt (fun k => (hInitial k).1) (fun k => (hInitial k).2)
      (fun j p a k b => (hStep j p a k b).1) (fun j p a k b => (hStep j p a k b).2) steps p (o,π)
  · exact hY


/-- The original clear refinement cells may depend on the private code
and physical target order as well as on the visible reply prefix. -/
theorem targetPhysicalRetainedReadout_centered_of_codeDependentForest
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : Visible A steps → Transcript) (next : Visible A steps → Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : Visible A steps → Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Visible A steps → Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (H : Orders lam C → Equiv.Perm (Positions v) → (k : ℕ) → Visible A k → Type*)
    [∀ o π k p, Fintype (H o π k p)]
    (initial : (o : Orders lam C) → (π : Equiv.Perm (Positions v)) → H o π 0 () → ℝ)
    (refineAt : (o : Orders lam C) → (π : Equiv.Perm (Positions v)) →
      (j : ℕ) → (p : Visible A j) → (a : A j) → H o π j p → H o π (j+1) (p,a) → ℝ)
    (hInitial : ∀ o π, (∀ a, 0 ≤ initial o π a) ∧ ∑ a, initial o π a ≤ 1)
    (hStep : ∀ o π j p a b, (∀ t, 0 ≤ refineAt o π j p a b t) ∧ ∑ t, refineAt o π j p a b t ≤ 1)
    (budget : (j : ℕ) → Visible A j → ℝ)
    (high : (j : ℕ) → Visible A j → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 ())
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : Visible A steps) (k : Secrets) (sel : Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : Visible A steps) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let W (p : Visible A steps) (o : Orders lam C) (π : Equiv.Perm (Positions v)) :=
      originalCCZDependentWeight (fun _ : Unit => initial o π) (fun j q a _ => refineAt o π j q a) steps p ()
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 ()) := by
  intro Secrets secret density retained W route hY
  apply targetPhysicalRetainedReadout_centered_of_dependentWeights hOut split tracks P cap start steps past next hLen G aux record
    (fun o π p => H o π steps p) W _ budget high hHighPos hHigh hBudget hLocal M h hChecks hMass Y _
  · intro p o π
    exact originalCCZDependentWeight_subprobability (fun _ : Unit => initial o π) (fun j q a _ => refineAt o π j q a)
      (fun _ => (hInitial o π).1) (fun _ => (hInitial o π).2)
      (fun j q a _ b => (hStep o π j q a b).1) (fun j q a _ b => (hStep o π j q a b).2) steps p ()
  · exact hY

end

end
end QSampVerif
