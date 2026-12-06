import Theorems.Lem_QSampVerif_ProtocolTargetGuardedBornSum
import Theorems.Lem_QSampVerif_ProtocolTargetOrderedAcceptedMass

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 17000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Secrets (v lam : ℕ) (C : TargetCircuit) := Equiv.Perm (Positions v) × Orders lam C × TargetPhysicalPadInput v lam C

/-- A literal accepted histogram written as its selected strict path
sum has the original private-pad and permutation decomposition with bounded clean preparation weights. -/
theorem targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedOrderMean {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (P : Prover) (next : Orders lam C → Transcript → Str) (start : ℕ) (past : Transcript)
    (born : Secrets v lam C → Qubits C.outW.length → ℝ)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1) (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ *
      (∑ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s)) ≤ budget) :
    ∀ (w : Orders lam C → Equiv.Perm (Positions v) → ℝ), (∀ o π, 0 ≤ w o π) → (∀ o π, w o π ≤ 1) →
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let count := (targetReadRounds lam C).length
    let book (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement o
    let selected (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz o
    let tape (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      key.2.2.tape key.1 split tracks (book key.2.1 z d)
    let guard (key : Secrets v lam C) (cb : Transcript → Str) (z : Qubits C.outW.length)
        (d : TargetStrictGateTape lam C) (a : Path P start count) :=
      let b := book key.2.1 z d
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut key.1 split tracks b (tape key z d)).1
      (targetNativePauliPath_adaptive key.1 cap b z P cb start a past).passes 0 count mask
    let placed (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      let b := book key.2.1 z d
      let pads := targetChronologicalPad hOut key.1 split tracks b (1 : Matrix Unit Unit ℂ)
      let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
      let χ : B 0 → ℂ := targetClearLoadedGate orders 0 (targetClearInitialCore ξ) ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      G (selected key.2.1 z d) *ᵥ (pads (tape key z d) 0 *ᵥ χ)
    let uniform (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C,
        ∑ π : Equiv.Perm (Positions v), w o π * ((Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
          ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z))
    (∀ key z, w key.2.1 key.1 ≠ 0 → born key z = ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
      let cb := next (selected key.2.1 z d)
      if guard key cb z d a then bornWeight (adaptivePath P cb start count a past (placed key z d)).2 else 0) →
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro w hw hWeight B count book selected tape guard placed uniform hBorn
  let m := targetReadPadWidth v lam C
  let step (j : ℕ) := nativePacketProverStep P (start+j)
  let Hist := NativePacketPauliHistory m step count
  let read (j : ℕ) (_ : Transcript) : Qubits (step j).outW.length → NativeMeasuredWord (m j) :=
    targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
  let weight (s : Orders lam C) (H : Hist) := refMass (nativePacketUniformReference (B count))
    (nativePreparedPacketDirectHistoryOperator m step read (next s) past (fun j _ =>
      targetChronologicalPrepare (v := v) Unit hOut split tracks (targetPhysicalCCZTable s) none j) (G s) count H)
  let term (o : Orders lam C) (π : Equiv.Perm (Positions v)) (z : Qubits C.outW.length) (H : Hist) (d : TargetStrictGateTape lam C) :=
    weight (selected o z d) H * targetChronologicalClearHistoryWeight Unit hOut π split tracks cap step H (book o z d) z (targetClearInitialCore ξ)
  let termPath (o : Orders lam C) (π : Equiv.Perm (Positions v)) (z : Qubits C.outW.length)
      (p : TargetPhysicalPadInput v lam C) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
    if guard (π,o,p) (next (selected o z d)) z d a then
      bornWeight (adaptivePath P (next (selected o z d)) start count a past (placed (π,o,p) z d)).2 else 0
  have hUniform (o : Orders lam C) (π : Equiv.Perm (Positions v)) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :
      (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
        (∑ p : TargetPhysicalPadInput v lam C, ∑ a : Path P start count, termPath o π z p d a) =
      ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) (fun j => nativePacketProverStep P (start+j)) (targetReadRounds lam C).length, term o π z H d :=
    targetUniformPhysicalTape_historyExpansion hOut π split tracks cap (d.withOutput z) o P next start past hLen G ξ
  have hAverage (o : Orders lam C) (π : Equiv.Perm (Positions v)) (z : Qubits C.outW.length) (hπ : w o π ≠ 0) :
      (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ * (∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z) =
      ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) (fun j => nativePacketProverStep P (start+j)) (targetReadRounds lam C).length, ∑ d : TargetStrictGateTape lam C, term o π z H d := by
    have hRows (p : TargetPhysicalPadInput v lam C) :
        born (π,o,p) z = ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count, termPath o π z p d a :=
      hBorn (π,o,p) z hπ
    simp_rw [hRows]
    rw [Finset.sum_comm,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => hUniform o π z d
  obtain ⟨coeff,hCoeff,high,hDecompose,hHigh⟩ := targetChronologicalOrderedAccepted_decompose_weightedOrderMean Unit hOut split tracks cap step next past G aux ξ hξ
    budget hBudget w hw hWeight
  refine ⟨coeff,hCoeff,high,fun z => ⟨(hDecompose z).1,?_⟩,hHigh⟩
  have hMass := (hDecompose z).2
  simp only [mul_assoc] at hMass
  change (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card (Orders lam C) : ℝ)⁻¹ *
    ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v), ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) (fun j => nativePacketProverStep P (start+j)) (targetReadRounds lam C).length, ∑ d : TargetStrictGateTape lam C, w o π * term o π z H d) =
      coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z at hMass
  have hCheck : uniform z = (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
        ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) (fun j => nativePacketProverStep P (start+j)) (targetReadRounds lam C).length, ∑ d : TargetStrictGateTape lam C, w o π * term o π z H d) := by
    unfold uniform
    apply congrArg ((Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ·)
    apply congrArg ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ·)
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : w o π = 0
    · simp only [hπ,zero_mul,Finset.sum_const_zero]
    · rw [hAverage o π z hπ,Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ => Finset.mul_sum _ _ _
  exact hCheck.trans hMass

theorem targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedMean {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (P : Prover) (next : Orders lam C → Transcript → Str) (start : ℕ) (past : Transcript)
    (born : Secrets v lam C → Qubits C.outW.length → ℝ)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1) (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ *
      (∑ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s)) ≤ budget) :
    ∀ (w : Equiv.Perm (Positions v) → ℝ), (∀ π, 0 ≤ w π) → (∀ π, w π ≤ 1) →
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let count := (targetReadRounds lam C).length
    let book (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement o
    let selected (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz o
    let tape (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      key.2.2.tape key.1 split tracks (book key.2.1 z d)
    let guard (key : Secrets v lam C) (cb : Transcript → Str) (z : Qubits C.outW.length)
        (d : TargetStrictGateTape lam C) (a : Path P start count) :=
      let b := book key.2.1 z d
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut key.1 split tracks b (tape key z d)).1
      (targetNativePauliPath_adaptive key.1 cap b z P cb start a past).passes 0 count mask
    let placed (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      let b := book key.2.1 z d
      let pads := targetChronologicalPad hOut key.1 split tracks b (1 : Matrix Unit Unit ℂ)
      let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
      let χ : B 0 → ℂ := targetClearLoadedGate orders 0 (targetClearInitialCore ξ) ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      G (selected key.2.1 z d) *ᵥ (pads (tape key z d) 0 *ᵥ χ)
    let uniform (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C,
        ∑ π : Equiv.Perm (Positions v), w π * ((Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
          ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z))
    (∀ key z, w key.1 ≠ 0 → born key z = ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
      let cb := next (selected key.2.1 z d)
      if guard key cb z d a then bornWeight (adaptivePath P cb start count a past (placed key z d)).2 else 0) →
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget :=
  fun w hw hW => targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedOrderMean hOut split tracks cap P next start
    past born hLen G aux ξ hξ budget hBudget (fun _ π => w π) (fun _ π => hw π) (fun _ π => hW π)

theorem targetPhysicalAcceptedMass_decompose_of_guardedBorn_mean {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (P : Prover) (next : Orders lam C → Transcript → Str) (start : ℕ) (past : Transcript)
    (born : Secrets v lam C → Qubits C.outW.length → ℝ)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1) (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ *
      (∑ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s)) ≤ budget) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let count := (targetReadRounds lam C).length
    let book (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement o
    let selected (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz o
    let tape (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      key.2.2.tape key.1 split tracks (book key.2.1 z d)
    let guard (key : Secrets v lam C) (cb : Transcript → Str) (z : Qubits C.outW.length)
        (d : TargetStrictGateTape lam C) (a : Path P start count) :=
      let b := book key.2.1 z d
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut key.1 split tracks b (tape key z d)).1
      (targetNativePauliPath_adaptive key.1 cap b z P cb start a past).passes 0 count mask
    let placed (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      let b := book key.2.1 z d
      let pads := targetChronologicalPad hOut key.1 split tracks b (1 : Matrix Unit Unit ℂ)
      let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
      let χ : B 0 → ℂ := targetClearLoadedGate orders 0 (targetClearInitialCore ξ) ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      G (selected key.2.1 z d) *ᵥ (pads (tape key z d) 0 *ᵥ χ)
    let uniform (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C,
        ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
          ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z)
    (∀ key z, born key z = ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
      let cb := next (selected key.2.1 z d)
      if guard key cb z d a then bornWeight (adaptivePath P cb start count a past (placed key z d)).2 else 0) →
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  simpa only [one_mul,ne_eq,one_ne_zero,not_false_eq_true,true_implies] using targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedMean hOut split tracks cap P next
    start past born hLen G aux ξ hξ budget hBudget (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)

theorem targetPhysicalAcceptedMass_decompose_of_guardedBorn {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (P : Prover) (next : Orders lam C → Transcript → Str) (start : ℕ) (past : Transcript)
    (born : Secrets v lam C → Qubits C.outW.length → ℝ)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1) (budget : ℝ)
    (hBudget : ∀ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s) ≤ budget) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let count := (targetReadRounds lam C).length
    let book (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement o
    let selected (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz o
    let tape (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      key.2.2.tape key.1 split tracks (book key.2.1 z d)
    let guard (key : Secrets v lam C) (cb : Transcript → Str) (z : Qubits C.outW.length)
        (d : TargetStrictGateTape lam C) (a : Path P start count) :=
      let b := book key.2.1 z d
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut key.1 split tracks b (tape key z d)).1
      (targetNativePauliPath_adaptive key.1 cap b z P cb start a past).passes 0 count mask
    let placed (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      let b := book key.2.1 z d
      let pads := targetChronologicalPad hOut key.1 split tracks b (1 : Matrix Unit Unit ℂ)
      let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
      let χ : B 0 → ℂ := targetClearLoadedGate orders 0 (targetClearInitialCore ξ) ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      G (selected key.2.1 z d) *ᵥ (pads (tape key z d) 0 *ᵥ χ)
    let uniform (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C,
        ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
          ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z)
    (∀ key z, born key z = ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
      let cb := next (selected key.2.1 z d)
      if guard key cb z d a then bornWeight (adaptivePath P cb start count a past (placed key z d)).2 else 0) →
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget :=
  targetPhysicalAcceptedMass_decompose_of_guardedBorn_mean hOut split tracks cap P next start past born hLen G aux ξ hξ budget
    (targetCCZPhysicalSelectorMean_le _ budget hBudget)


/-- The original physical target Born law, averaged over its private
permutation, order and prepared-packet keys, splits into the common
compiled output law and the bounded high-weight remainder. -/
theorem targetPhysicalAcceptedMass_decompose {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (P : Prover) (actual : Secrets v lam C → Transcript → Str) (decision : Secrets v lam C → Transcript → Option Str)
    (input : Secrets v lam C → QState P.n) (next : Orders lam C → Transcript → Str) (start : ℕ) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1) (budget : ℝ)
    (hBudget : ∀ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s) ≤ budget) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let count := (targetReadRounds lam C).length
    let book (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement o
    let selected (o : Orders lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz o
    let tape (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      key.2.2.tape key.1 split tracks (book key.2.1 z d)
    let guard (key : Secrets v lam C) (cb : Transcript → Str) (z : Qubits C.outW.length)
        (d : TargetStrictGateTape lam C) (a : Path P start count) :=
      let b := book key.2.1 z d
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut key.1 split tracks b (tape key z d)).1
      (targetNativePauliPath_adaptive key.1 cap b z P cb start a past).passes 0 count mask
    let placed (key : Secrets v lam C) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
      let b := book key.2.1 z d
      let pads := targetChronologicalPad hOut key.1 split tracks b (1 : Matrix Unit Unit ℂ)
      let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
      let χ : B 0 → ℂ := targetClearLoadedGate orders 0 (targetClearInitialCore ξ) ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
      G (selected key.2.1 z d) *ᵥ (pads (tape key z d) 0 *ᵥ χ)
    let accepted (key : Secrets v lam C) (z : Qubits C.outW.length) (a : Path P start count) :=
      decision key (adaptivePath P (actual key) start count a past (input key)).1 = some (List.ofFn z)
    let born (key : Secrets v lam C) (z : Qubits C.outW.length) :=
      (nativeAcceptedOutput P (actual key) (decision key) start count past (Matrix.vecMulVec (input key) (star (input key))) (List.ofFn z)).re
    let uniform (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C,
        ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
          ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z)
    (∀ key z a, accepted key z a → ∃! d : TargetStrictGateTape lam C, guard key (actual key) z d a) →
    (∀ key z a d, guard key (actual key) z d a → accepted key z a) →
    (∀ key z a d, guard key (actual key) z d a → input key = placed key z d) →
    (∀ key z a d, let full := past ++ (adaptiveRecords P (actual key) start count a past).map Prod.snd
      guard key (actual key) z d a → ∀ j < count,
        actual key (full.take (past.length+j)) = next (selected key.2.1 z d) (full.take (past.length+j))) →
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro B count book selected tape guard placed accepted born uniform hUnique hAccept hInput hCommand
  refine targetPhysicalAcceptedMass_decompose_of_guardedBorn hOut split tracks cap P next start past born hLen G aux ξ hξ budget hBudget ?_
  intro key z
  exact targetGuardedBornSum_onPhysicalInput hOut key.1 split tracks cap key.2.1 key.2.2 P (actual key) (decision key)
    next start past hLen G ξ (input key) z (hUnique key z) (hAccept key z) (hInput key z) (hCommand key z)

end QSampVerif
