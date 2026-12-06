import Theorems.Lem_QSampVerif_ProtocolNativePristineTargetCuts
import Theorems.Lem_QSampVerif_ProtocolNativeGroupedCompiledOutput
import Theorems.Lem_QSampVerif_NativeAcceptedGuardedPaths
import Theorems.Lem_QSampVerif_ProtocolTargetActualNativeGuard
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalBornTape
import Theorems.Lem_QSampVerif_ProtocolTargetCounterfactualPath

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RealCompilerLayout TrapCode
open scoped Classical Matrix

private theorem targetNativeOutputWord_cast {m n : ℕ} (h : m = n) (z : Qubits m) (s : Option Str) :
    nativeOutputWord n s = some ((Equiv.cast (congrArg Qubits h)) z) ↔ s = some (List.ofFn z) := by
  cases h
  exact nativeOutputWord_some m s z

/-- Reading the native compiled-width symbol has the exact same effect
as reading its literal original output string. -/
theorem targetNativeAcceptedOutput_compiled_decode (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (next : Transcript → Str) (output : Transcript → Option Str) (start count : ℕ)
    (past : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) :
    let width := (compiledTargetCircuit lam C).outW.length
    let e := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    nativeAcceptedOutput P next (fun tr => nativeOutputWord width (output tr)) start count past ρ (e z) =
      nativeAcceptedOutput P next output start count past ρ (List.ofFn z) := by
  intro width e
  have hFlag : (fun tr => decide (nativeOutputWord width (output tr) = some (e z))) =
      fun tr => decide (output tr = some (List.ofFn z)) := by
    funext tr
    have hChosen : nativeOutputWord width (output tr) = some (e z) ↔ output tr = some (List.ofFn z) :=
      targetNativeOutputWord_cast (compiledTarget_outputWidth lam C) z (output tr)
    simp only [hChosen]
  change (adaptiveEffect P next _ start count past * ρ).trace = (adaptiveEffect P next _ start count past * ρ).trace
  rw [hFlag]

/-- The final leg of each retained original branch reads the literal
decoded word in the target wire order. The equivalence also transports
its weight to the output type of the compiled circuit. -/
theorem protocolNativeWeightedTargetCuts_trace_nativeOutput
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (weight : Qubits (compiledTargetCircuit lam C).outW.length → ℝ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := V.output (V.view x tape tr)
    let frontCount := front.rounds x-start
    let resourceCount := prior.rounds x-front.rounds x
    let targetCount := (targetReadRounds lam C).length
    let width := (compiledTargetCircuit lam C).outW.length
    let e := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history
      (fun s => nativeOutputWord width (some s)) weight * ρ).trace =
      ∑ a : Path P start frontCount,
        let first := adaptiveResourceHistory P next start frontCount a history
        let A := adaptivePathKraus P next start frontCount a history
        if (front.output (front.view x tape first)).isSome then
          ∑ c : Path P (front.rounds x) resourceCount,
            let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
            let B := adaptivePathKraus P next (front.rounds x) resourceCount c first
            if (prior.output (prior.view x tape last)).isSome then
              ∑ z : Qubits C.outW.length, (weight (e z) : ℂ) *
                nativeAcceptedOutput P next output (prior.rounds x) targetCount last (B * (A * ρ * Aᴴ) * Bᴴ) (List.ofFn z)
            else 0
        else 0 := by
  intro x next output frontCount resourceCount targetCount width e
  have hDecode (tr : Transcript) : (output tr).bind (fun s => nativeOutputWord width (some s)) =
      nativeOutputWord width (output tr) := by
    cases output tr <;> rfl
  let out (tr : Transcript) := (output tr).bind (fun s => nativeOutputWord width (some s))
  have hTerminal (last : Transcript) (F : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) :
      nativeAcceptedOutput P next out (prior.rounds x) targetCount last F (e z) =
      nativeAcceptedOutput P next output (prior.rounds x) targetCount last F (List.ofFn z) := by
    rw [show out = (fun tr => nativeOutputWord width (output tr)) from funext hDecode]
    exact targetNativeAcceptedOutput_compiled_decode lam C P next output (prior.rounds x) targetCount last F z
  have hSum (last : Transcript) (F : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
      (nativeAcceptedWeightedEffect P next out (prior.rounds x) targetCount last weight * F).trace =
      ∑ z : Qubits C.outW.length, (weight (e z) : ℂ) *
        nativeAcceptedOutput P next output (prior.rounds x) targetCount last F (List.ofFn z) := by
    rw [nativeAcceptedWeightedEffect_trace]
    calc
      _ = ∑ z : Qubits C.outW.length, (weight (e z) : ℂ) *
        nativeAcceptedOutput P next out (prior.rounds x) targetCount last F (e z) := (e.sum_comp _).symm
      _ = _ := Finset.sum_congr rfl fun z _ => congrArg ((weight (e z) : ℂ) * ·) (hTerminal last F z)
  rw [protocolNativeWeightedTargetCuts_trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  split
  · refine Finset.sum_congr rfl fun c _ => ?_
    split
    · exact hSum _ _
    · rfl
  · rfl

/-- The guard replay of `targetActualNativePath_guards` determines the
entire accepted histogram at the target cut. The physical callback is
used only on its strict chosen row. Short responses contribute zero. -/
theorem protocolNativeTargetOutput_guardedPaths {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ)
    (order : (TargetCCZIndex lam C × Fin 3) → Bool) (pads : TargetPhysicalPadInput v lam C)
    (P : Prover) (actual : Transcript → Str) (decision : Transcript → Option Str)
    (next : ((TargetCCZIndex lam C × Fin 3) → Bool) → Transcript → Str)
    (start : ℕ) (past : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) :
    let width := (compiledTargetCircuit lam C).outW.length
    let e := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let count := (targetReadRounds lam C).length
    let book (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement order
    let selected (d : TargetStrictGateTape lam C) :=
      targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
    let strict (cb : Transcript → Str) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
      let b := book d
      let pad := pads.tape π split tracks b
      (targetNativePauliPath_adaptive π cap b z P cb start a past).passes 0 count
        (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b pad).1
    let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
    (∀ a : Path P start count,
      let full := past ++ (adaptiveRecords P actual start count a past).map Prod.snd
      let accepted := decision (adaptivePath P actual start count a past (0 : QState P.n)).1 = some (List.ofFn z)
      (accepted → hasWidth ∧ ∃! d : TargetStrictGateTape lam C, strict actual d a) ∧
      (hasWidth → ∀ d : TargetStrictGateTape lam C, strict actual d a → accepted ∧
        ∀ j < count, actual (full.take (past.length+j)) = next (selected d) (full.take (past.length+j)))) →
    nativeAcceptedOutput P actual (fun tr => nativeOutputWord width (decision tr)) start count past ρ (e z) =
      if hasWidth then ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
        let K := adaptivePathKraus P (next (selected d)) start count a past
        if strict (next (selected d)) d a then (K * ρ * Kᴴ).trace else 0
      else 0 := by
  intro width e count book selected strict hasWidth hGuards
  let out (tr : Transcript) := nativeOutputWord width (decision tr)
  let guard (a : Path P start count) (d : TargetStrictGateTape lam C) := hasWidth ∧ strict actual d a
  have hAccept (a : Path P start count) :
      out (adaptiveResourceHistory P actual start count a past) = some (e z) ↔
        decision (adaptivePath P actual start count a past (0 : QState P.n)).1 = some (List.ofFn z) := by
    rw [adaptivePath_eq_replay]
    exact targetNativeOutputWord_cast (compiledTarget_outputWidth lam C) z
      (decision (adaptiveResourceHistory P actual start count a past))
  have hUnique (a : Path P start count) (h : out (adaptiveResourceHistory P actual start count a past) = some (e z)) :
      ∃! d, guard a d := by
    obtain ⟨hw,d,hd,hOnly⟩ := (hGuards a).1 ((hAccept a).mp h)
    exact ⟨d,⟨hw,hd⟩,fun f hf => hOnly f hf.2⟩
  have hAdmit (a : Path P start count) (d : TargetStrictGateTape lam C) (h : guard a d) :
      out (adaptiveResourceHistory P actual start count a past) = some (e z) :=
    (hAccept a).mpr ((hGuards a).2 h.1 d h.2).1
  have hCommand (a : Path P start count) (d : TargetStrictGateTape lam C) (h : guard a d) :
      let full := adaptiveResourceHistory P actual start count a past
      ∀ j < count, actual (full.take (past.length+j)) = next (selected d) (full.take (past.length+j)) :=
    ((hGuards a).2 h.1 d h.2).2
  have hStrict (a : Path P start count) (d : TargetStrictGateTape lam C) :
      strict actual d a ↔ strict (next (selected d)) d a :=
    targetNativePauliPath_adaptive_passes_replay π cap (book d) z P actual (next (selected d)) start a past
      (targetOriginalNativeReadPadTapeEquiv hOut π split tracks (book d) (pads.tape π split tracks (book d))).1
  refine (nativeAcceptedOutput_guardedPaths P actual out start count past ρ (e z) (next ∘ selected) guard
    hUnique hAdmit hCommand).trans ?_
  by_cases hw : hasWidth
  · simp only [guard,hw,true_and,if_true,Function.comp_apply,hStrict]
  · simp only [guard,hw,false_and,if_false,Finset.sum_const_zero]

end QSampVerif.HNTest.NativeMeasurement
