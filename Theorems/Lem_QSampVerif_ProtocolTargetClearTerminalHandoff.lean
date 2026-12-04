import Theorems.Lem_QSampVerif_ProtocolTargetClearLowPrefix
import Theorems.Lem_QSampVerif_NativePacketPlainComposition
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalTerminalRows

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

private theorem table_value_cast {D : ℕ → Type*} (f : ∀ j, D j)
    {i j : ℕ} (e : i = j) : Equiv.cast (congrArg D e) (f i) = f j := by
  cases e
  rfl

private theorem timeline_value_cast {B : ℕ → Type*} (f : ∀ j, B j → ℂ)
    {i j : ℕ} (e : i = j) (x : B i) : f j (Equiv.cast (congrArg B e) x) = f i x := by
  cases e
  rfl

private theorem word_value_cast_mem {m : ℕ → ℕ} (accept : ∀ t, Finset (Word m t))
    {i j : ℕ} (e : i = j) (x : Word m i) (hx : x ∈ accept i) :
    Equiv.cast (congrArg (Word m) e) x ∈ accept j := by
  cases e
  exact hx

private theorem targetClearGateFinalFuture {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool) :
    ∀ r : targetGateFutureBasis v lam C (Last lam C) (Last lam C-Last lam C),
      targetClearGateFuture v lam C orders (Last lam C) (Last lam C-Last lam C) r = 1 := by
  have h (n : ℕ) (hn : n = 0) (r : targetGateFutureBasis v lam C (Last lam C) n) :
      targetClearGateFuture v lam C orders (Last lam C) n r = 1 := by
    subst n
    rfl
  exact h _ (Nat.sub_self _)

/-- The original final gate state directly supplies the terminal
delete chart, with the canonical compiler work column and retired reference. -/
theorem targetChronologicalTerminalClear_input {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (orders : ℕ → Fin 3 → Bool) (ξ : targetGatePastBasis v lam C R (Last lam C) → ℂ) :
    let k := Start lam C
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (Last lam C) le_rfl)
    (targetClearGateState v lam C orders (Last lam C) ξ) ∘ E =
      targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ) ∘
        targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl := by
  intro k E
  have hE := targetTerminalChronologicalEquivAt_add (v := v) (lam := lam) R hOut split tracks 0
  change targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl =
    E.trans (targetTerminalGateBasis v lam C hOut R) at hE
  rw [hE]
  funext x
  let r := E x
  have hIn := targetTerminalDeleteInput_compiled hOut ξ r
  change targetClearGateState v lam C orders (Last lam C) ξ r =
      targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ)
        (targetTerminalGateBasis v lam C hOut R r)
  rw [hIn,targetClearGateState,targetClearGateFinalFuture,one_mul]
  let logical (s : Qubits (Width lam C)) (_ : Unit) := targetLogicalStateAt lam C (Last lam C) s
  have h := encodeRegister_mulRef v (Width lam C) (Equiv.refl _) (fun _ => ⟨0,0⟩)
    logical (fun _ : targetGatePastBasis v lam C R (Last lam C) => ()) ξ r.1 r.2.2
  have hMove : (fun s x => targetLogicalStateAt lam C (Last lam C) s * ξ x) =
      fun s x => ξ x * logical s () := funext fun s => funext fun t => mul_comm _ _
  rw [hMove,h]
  exact mul_comm _ _

/-- The actual strict gate-word tape, at low weight on all gate reads,
hands the terminal suffix its canonical clear input with one retired
amplitude. Terminal outcome fibres are independent of this handoff. -/
theorem targetClearPrefix_terminalInput {v lam ambient : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, Word (targetReadPadWidth v lam C) j × Word (targetReadPadWidth v lam C) j)
    (hLow : ∀ j, j < Start lam C → targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (q j)) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let k := Start lam C
    let path := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : Word m j) := path.accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let P := futureUseMasksEquiv m 0 k (fun j => q (0+j.val))
    let endEq : k = physicalReadPathEnd 0 k := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
    ∀ y : FutureUseOutcomes m select accept 0 k, ∃ ξ : targetGatePastBasis v lam C R (Last lam C) → ℂ,
      loadedSuffixPlain m B U select accept 0 k P y ψ₀ ∘ Equiv.cast (congrArg B endEq) =
        targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ) ∘
          targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl ∧
      nativePlainMass (loadedSuffixPlain m B U select accept 0 k P y ψ₀) = nativePlainMass ξ := by
  intro B m k path select accept U ψ₀ P endEq y
  let T := (terminalReadOutcomesEquiv select accept 0 k).symm y
  let Y (j : ℕ) : Word m j := if h : j < k then
      Equiv.cast (congrArg (Word m) (Nat.zero_add j)) (T ⟨j,h⟩).val else 0
  have hY (j : ℕ) (hj : j < k) : Y j ∈ path.accept j := by
    unfold Y
    rw [dif_pos hj]
    exact word_value_cast_mem path.accept (Nat.zero_add j) _ (T ⟨j,hj⟩).property
  have hT (i : Fin k) : Y (0+i.val) = (T i).val := by
    apply (Equiv.cast (congrArg (Word m) (Nat.zero_add i.val))).injective
    rw [table_value_cast Y (Nat.zero_add i.val)]
    exact dif_pos i.isLt
  let word (j : ℕ) := Y j+(q j).1
  let flow := loadedClearTimeline U word ψ₀
  have hTape : terminalReadShifted select accept 0 k P y =
      terminalReadWordsEquiv (Word m) 0 k (fun i => word (0+i.val)) := by
    have h := terminalReadShifted_table select accept 0 k (fun i => q (0+i.val)) T
    change terminalReadShifted select accept 0 k P (terminalReadOutcomesEquiv select accept 0 k T) = _ at h
    rw [(terminalReadOutcomesEquiv select accept 0 k).apply_symm_apply y] at h
    have hWords : (fun i : Fin k => ((T i).val : Word m (0+i.val))+(q (0+i.val)).1) =
        fun i : Fin k => word (0+i.val) := by
      funext i
      have hSame := hT i
      change (T i).val+(q (0+i.val)).1 = Y (0+i.val)+(q (0+i.val)).1
      rw [hSame]
    rwa [hWords] at h
  have hPlain : loadedSuffixPlain m B U select accept 0 k P y ψ₀ = flow (physicalReadPathEnd 0 k) :=
    loadedClearTimeline_suffix U select accept word ψ₀ 0 k P y hTape
  obtain ⟨ξ,hBoundary⟩ := targetClearTimeline_lowPrefix R hOut π split tracks b output orders hOrder aux ξ₀
    q Y (Last lam C) le_rfl hY hLow
  change flow k = _ at hBoundary
  have hCut : flow (physicalReadPathEnd 0 k) ∘ Equiv.cast (congrArg B endEq) = flow k :=
    funext (timeline_value_cast flow endEq)
  refine ⟨ξ,?_,?_⟩
  · rw [hPlain,hCut]
    exact hBoundary.trans (targetChronologicalTerminalClear_input R hOut split tracks orders ξ)
  · rw [hPlain,← nativePlainMass_comp_equiv (Equiv.cast (congrArg B endEq)),hCut]
    rw [hBoundary,nativePlainMass_comp_equiv]
    exact targetClearGateState_mass orders (Last lam C) ξ

end QSampVerif
