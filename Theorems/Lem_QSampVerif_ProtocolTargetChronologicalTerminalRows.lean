import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalTerminal
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalPauliRows
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (compiledTargetWord lam C).length
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem start_le_physicalReadPathEnd (k h : ℕ) : k ≤ physicalReadPathEnd k h := by
  rw [physicalReadPathEnd_eq_add]
  exact Nat.le_add_right ..

private theorem terminalReadBasis_chart {m : ℕ → ℕ} {A B : ℕ → Type} (start k h : ℕ) (hk : start ≤ k)
    (E : ∀ j, start ≤ j → A j ≃ B j)
    (D : ∀ j, k ≤ j → j < k+h → B j ≃ NativeMeasuredWord (m j) × B (j+1)) (x : A k) :
    let chart j (ha : k ≤ j) (hb : j < k+h) :=
      (E j (hk.trans ha)).trans ((D j ha hb).trans
        ((Equiv.refl _).prodCongr (E (j+1) ((hk.trans ha).trans (Nat.le_succ _))).symm))
    let words := terminalReadBasis k h chart x
    let result := terminalReadBasis k h D (E k hk x)
    (words.1, E (physicalReadPathEnd k h)
        (hk.trans (by rw [physicalReadPathEnd_eq_add]; exact Nat.le_add_right ..)) words.2) = result := by
  intro chart words result
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let href : start ≤ k+1 := hk.trans (Nat.le_succ _)
    let tail j (ha : k+1 ≤ j) (hb : j < (k+1)+h) := D j (by omega) (by omega)
    let tailChart j (ha : k+1 ≤ j) (hb : j < (k+1)+h) :=
      (E j (href.trans ha)).trans ((tail j ha hb).trans
        ((Equiv.refl _).prodCongr (E (j+1) ((href.trans ha).trans (Nat.le_succ _))).symm))
    let a := D k le_rfl (by omega) (E k hk x)
    let y := (E (k+1) href).symm a.2
    let read := terminalReadBasis (k+1) h tailChart y
    let output := terminalReadBasis (k+1) h tail a.2
    have hTail := ih (k+1) href tail y
    have hY : E (k+1) href y = a.2 := (E (k+1) href).apply_symm_apply _
    change (read.1,E (physicalReadPathEnd (k+1) h) _ read.2) =
      terminalReadBasis (k+1) h tail (E (k+1) href y) at hTail
    rw [hY] at hTail
    change ((a.1,read.1), E (physicalReadPathEnd (k+1) h) _ read.2) =
      ((a.1,output.1),output.2)
    exact congrArg (fun p => ((a.1,p.1),p.2)) hTail

/-- Terminal deletion on the chronological register exposes exactly
the original output words and the same surviving matrix indices. -/
theorem targetChronologicalTerminalInput_chart {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (source : Qubits C.outW.length → TargetTerminalGateReference v lam C hOut R → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let k := Start lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let E := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks
    let D := targetChronologicalTerminalReadChart R hOut π split tracks
    let ψ := targetTerminalDeleteInput v lam C source ∘ E k le_rfl
    let ξ (b : Qubits h) (x : B last) := source b (E last (start_le_physicalReadPathEnd k h) x).2
    ∀ (w : ∀ i : Fin h, NativeMeasuredWord (targetReadPadWidth v lam C (k+i.val))) (r : B last),
      ψ ((terminalReadBasis k h D).symm (terminalReadWordsEquiv (NativeMeasuredWord ∘ targetReadPadWidth v lam C) k h w,r)) =
      nativeTerminalPauliInput π ξ (targetTerminalReadWord v lam C w,r) := by
  intro B k h last E D ψ ξ w r
  let Ref := TargetTerminalGateReference v lam C hOut R
  let old := targetTerminalDeleteChart v lam C Ref π
  let e := E last (start_le_physicalReadPathEnd k h)
  let words := terminalReadWordsEquiv (NativeMeasuredWord ∘ targetReadPadWidth v lam C) k h w
  let x := (terminalReadBasis k h D).symm (words,r)
  have hChart := terminalReadBasis_chart k k h le_rfl E old x
  change ((terminalReadBasis k h D x).1,e (terminalReadBasis k h D x).2) =
    terminalReadBasis k h old (E k le_rfl x) at hChart
  have hX : terminalReadBasis k h D x = (words,r) := (terminalReadBasis k h D).apply_symm_apply _
  rw [hX] at hChart
  have hRestore : E k le_rfl x = (terminalReadBasis k h old).symm (words,e r) :=
    (terminalReadBasis k h old).eq_symm_apply.mpr hChart.symm
  change targetTerminalDeleteInput v lam C source (E k le_rfl x) = _
  rw [hRestore]
  have hInput := targetTerminalDeleteInput_chart v lam C π source w (e r)
  exact hInput

private theorem packetBankPadMatrix_identity {I : Type} [Fintype I] (v : ℕ) :
    packetBankPadMatrix (Equiv.refl (Positions v)) (fun _ : I => ⟨0,0⟩) = 1 := by
  ext a d
  change (if d = (fun q => rawZIndex (Equiv.refl (Positions v)) ⟨0,0⟩ (a q)) then
    ∏ q : I, PauliBinary.sign (0 ⬝ᵥ (a q+0)) else 0) = _
  simp only [rawZIndex,add_zero,zero_dotProduct,PauliBinary.sign_zero,
    Finset.prod_const_one,Matrix.one_apply]
  change (if d = a then (1 : ℂ) else 0) = if a = d then 1 else 0
  by_cases h : a = d
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (fun e => h e.symm)]

/-- The compiled logical state on the final gate boundary is exactly
the original terminal clear input with its conditional compiler work
column and all retired packets. -/
theorem targetTerminalDeleteInput_compiled {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (ξ : targetGatePastBasis v lam C R (Last lam C) → ℂ)
    (x : TargetGateBoundaryBasis v lam C R (Last lam C)) :
    targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ)
      (targetTerminalGateBasis v lam C hOut R x) =
    encodeRegister v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun b r => targetLogicalStateAt lam C (Last lam C) b * ξ r) x.1 x.2.2 := by
  rw [targetTerminalGateBasis_at]
  let select := targetOutputSelection lam C hOut
  let φ (b : Qubits (Width lam C)) (r : targetGatePastBasis v lam C R (Last lam C)) :=
    (RealInstr.run (compiledTargetWord lam C) (fun _ => false) b : ℂ) * ξ r
  let V := targetGatePastBasis v lam C R (Last lam C)
  have hLogical : targetLogicalStateAt lam C (Last lam C) =
      fun b => (RealInstr.run (compiledTargetWord lam C) (fun _ => false) b : ℂ) := by
    unfold targetLogicalStateAt
    simp only [Last,List.take_length]
  let fixed := Equiv.refl (Positions v)
  let zeros : Fin (Width lam C) → Pad (Positions v) := fun _ => ⟨0,0⟩
  let current := (fun j : OutsideSelection select => x.1 j.val,x.2.2)
  have hFocus (b : Qubits C.outW.length) : focusSelectedRegister select fixed zeros φ b current =
      targetGoodTerminalAmplitude v lam C hOut ξ b (targetTerminalWorkBasis lam C hOut current.1,current.2) := by
    have h := targetGoodTerminal_focus_workPads v lam C hOut fixed zeros ξ b current.1 current.2
    change focusSelectedRegister select fixed zeros φ b current =
      ((packetBankPadMatrix (I := Fin (targetGoodWorkWidth lam C hOut)) fixed (fun _ => ⟨0,0⟩) ⊗ₖ
        (1 : Matrix V V ℂ)) *ᵥ _) _ at h
    rw [packetBankPadMatrix_identity,Matrix.one_kronecker_one,Matrix.one_mulVec] at h
    exact h
  rw [hLogical]
  change encodeRegister v C.outW.length fixed (zeros ∘ select)
      (targetGoodTerminalAmplitude v lam C hOut ξ) (x.1 ∘ select)
      (targetTerminalWorkBasis lam C hOut current.1,current.2) =
    encodeRegister v (Width lam C) fixed zeros φ x.1 x.2.2
  rw [encodeRegister_select select fixed zeros φ x.1 x.2.2]
  unfold encodeRegister
  apply Finset.sum_congr rfl
  intro b _
  rw [hFocus]

/-- The terminal clear rows in the original chronological register
have the compiled conditional vector for every accepted low fault.
A checked trap hit gives zero through the same outer operator. -/
theorem targetChronologicalTerminalRows_factor {v lam ambient : ℕ} {C : TargetCircuit} {Outer : Type*}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (ξ : targetGatePastBasis v lam C R (Last lam C) → ℂ)
    (F : Matrix Outer
      (targetChronologicalBasis v lam C R hOut split tracks (physicalReadPathEnd (Start lam C) C.outW.length)) ℂ)
    (q : FutureUseMasks (targetReadPadWidth v lam C) (Start lam C) C.outW.length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let k := Start lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let E := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let path := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : NativeMeasuredWord (m j)) := path.accept j
    let source := targetGoodTerminalAmplitude v lam C hOut ξ
    let ψ := targetTerminalDeleteInput v lam C source ∘ E k le_rfl
    let η (a : Qubits h) (x : B last) := source a (E last (start_le_physicalReadPathEnd k h) x).2
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    let result := ∑ y : FutureUseOutcomes m select accept k h,
      amplitudeDensity (F *ᵥ loadedSuffixPlain m B U select accept k h q y ψ)
    ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).card < 3^v) →
      result = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j) then
        physicalConjugation F (amplitudeDensity (η output)) else 0) ∧
    (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked → result = 0) := by
  intro B m k h last E U path select accept source ψ η table qFlat result
  let D := targetChronologicalTerminalReadChart (lam := lam) R hOut π split tracks
  have hU (j : ℕ) (ha : k ≤ j) (hb : j < k+h) (u : B j → ℂ) :
      U j *ᵥ u = u ∘ (D j ha hb).symm :=
    targetChronologicalTerminalPrepare_apply R hOut π split tracks (targetRefinedCCZMember b) b j ha hb u
  exact targetNativeTerminalPauliRows_ofOperator π cap b output step msg raw U D hU η ψ F
    (targetChronologicalTerminalInput_chart R hOut π split tracks source) q

/-- Its final clear vector has the compiled probability times exactly
the mass of the same retained internal history. -/
theorem targetChronologicalTerminalSource_mass {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (ξ : targetGatePastBasis v lam C R (Last lam C) → ℂ) (output : Qubits C.outW.length) :
    let last := physicalReadPathEnd (Start lam C) C.outW.length
    let E := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks last
      (start_le_physicalReadPathEnd (Start lam C) C.outW.length)
    nativePlainMass (fun x => targetGoodTerminalAmplitude v lam C hOut ξ output (E x).2) =
      compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass ξ := by
  intro last E
  let Ref := TargetTerminalGateReference v lam C hOut R
  let F := E.trans (targetTerminalDeleteResidual v lam C Ref)
  let ψ := targetGoodTerminalAmplitude v lam C hOut ξ output
  change nativePlainMass (ψ ∘ F) = _
  have hNorm := F.sum_comp (fun x => ‖ψ x‖ ^ 2)
  change nativePlainMass (ψ ∘ F) = nativePlainMass ψ at hNorm
  rw [hNorm]
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [ψ,targetGoodTerminalAmplitude,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul,
    targetUnpaddedWorkColumn_weight]

theorem amplitudeDensity_trace_re_nativePlainMass {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,nativePlainMass]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- Summing the strict original terminal rows at fixed internal history
leaves the compiled sample probabilities with one coefficient. The
same clear suffix has zero mass whenever a checked trap is hit. -/
theorem targetChronologicalTerminal_plainMass {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (ξ : targetGatePastBasis v lam C R (Last lam C) → ℂ)
    (q : FutureUseMasks (targetReadPadWidth v lam C) (Start lam C) C.outW.length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let k := Start lam C
    let h := C.outW.length
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let path := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : NativeMeasuredWord (m j)) := path.accept j
    let source := targetGoodTerminalAmplitude v lam C hOut ξ
    let ψ := targetTerminalDeleteInput v lam C source ∘ targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    let mass := ∑ y : FutureUseOutcomes m select accept k h,
      nativePlainMass (loadedSuffixPlain m B U select accept k h q y ψ)
    ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).card < 3^v) →
      mass = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j) then
        compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass ξ else 0) ∧
    (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked → mass = 0) := by
  intro B m k h U path select accept source ψ table qFlat mass
  let L := B (physicalReadPathEnd k h)
  let I : Matrix L L ℂ := 1
  let η (x : L) := source output
    (targetTerminalChronologicalEquivAt R hOut split tracks (physicalReadPathEnd k h)
      (start_le_physicalReadPathEnd k h) x).2
  have hFactor := targetChronologicalTerminalRows_factor R hOut π split tracks cap b output step msg raw ξ I q
  have hMass : (∑ y : FutureUseOutcomes m select accept k h,
        amplitudeDensity (I *ᵥ loadedSuffixPlain m B U select accept k h q y ψ)).trace.re = mass := by
    simp only [I,Matrix.one_mulVec,Matrix.trace_sum,Complex.re_sum,amplitudeDensity_trace_re_nativePlainMass,mass]
  have hSource : (physicalConjugation I (amplitudeDensity η)).trace.re =
      compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass ξ := by
    unfold physicalConjugation I
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,
      amplitudeDensity_trace_re_nativePlainMass]
    exact targetChronologicalTerminalSource_mass R hOut split tracks ξ output
  constructor
  · intro hLow
    have hTrace := congrArg (fun D : Matrix L L ℂ => D.trace.re) (hFactor.1 hLow)
    change _ = (if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j) then
      physicalConjugation I (amplitudeDensity η) else 0).trace.re at hTrace
    by_cases hp : ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j)
    · rw [hMass,if_pos hp,hSource] at hTrace
      rwa [if_pos hp]
    · rw [hMass,if_neg hp,Matrix.trace_zero,Complex.zero_re] at hTrace
      rwa [if_neg hp]
  · intro j hTrap
    have hz := congrArg (fun D : Matrix L L ℂ => D.trace.re) (hFactor.2 j hTrap)
    rwa [hMass,Matrix.trace_zero,Complex.zero_re] at hz

end QSampVerif
