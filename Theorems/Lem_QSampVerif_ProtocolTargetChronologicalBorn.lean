import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalGateTape
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalTerminal
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadRetirement
import Theorems.Lem_QSampVerif_NativePacketPauliRefinement

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)

private theorem targetChronologicalRead_count (lam : ℕ) (C : TargetCircuit) :
    (targetReadRounds lam C).length = Start lam C+C.outW.length := by
  rw [targetReadRounds_length_eq,targetTerminalWires_length]

theorem targetOriginalNativeReadPadTapeEquiv_residual {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b) :
    let final := targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) 0 (Last lam C) p
    (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).2 =
      ((targetTerminalPadReadEquiv v lam C hOut final.1).2,(targetCompiledSpentPadReadEquiv π split tracks b final.2).2) := rfl

/-- On the final carried register only the original retained work and
retired packet pads remain. The same matrix is defined on earlier
terminal charts using the zero output pad. -/
noncomputable def targetChronologicalResidualPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (T : Matrix R R ℂ) (p : OriginalTargetResidualPads v lam C hOut) (k : ℕ) :
    Matrix (targetChronologicalBasis v lam C R hOut split tracks k)
      (targetChronologicalBasis v lam C R hOut split tracks k) ℂ :=
  if hk : Start lam C ≤ k then
    let work := packetBankPadMatrix π (padComponents _ ∘ p.1)
    let past := targetGatePastPad π T (Last lam C) (targetGatePastOfRetired v lam C p.2)
    let chart := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks k hk
    (targetTerminalDeletePad (lam := lam) π (fun _ => ⟨0,0⟩) (work ⊗ₖ past) k).submatrix chart chart
  else 0

theorem targetChronologicalPad_final {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) :
    let k := Start lam C+C.outW.length
    targetChronologicalPad hOut π split tracks b T p k =
      targetChronologicalResidualPad hOut π split tracks T (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).2 k := by
  intro k
  have hk : Start lam C ≤ k := Nat.le_add_right ..
  let cut := targetCompiledGatePadCut π split tracks b
  let final := targetOriginalPadTapeEquiv cut 0 (Last lam C) p
  let state := targetGatePadStateAt π split tracks b p (Last lam C) le_rfl
  have hLive : state.live = final.1 :=
    state.remaining_live_final.symm.trans (targetGatePadStateAt_remaining_live p (Last lam C) le_rfl)
  have hPast : state.past = targetGatePastOfRetired v lam C (targetCompiledSpentPadReadEquiv π split tracks b final.2).2 :=
    targetGatePadStateAt_final_past p
  let work := (targetTerminalPadReadEquiv v lam C hOut final.1).2
  have hWork : targetTerminalWorkKeys lam C hOut (padComponents _ ∘ state.live) = padComponents _ ∘ work := by
    rw [hLive]
    rfl
  rw [targetChronologicalPad_terminalAt hOut π split tracks b T p k hk, targetOriginalNativeReadPadTapeEquiv_residual]
  rw [targetChronologicalResidualPad,dif_pos hk,targetTerminalChronologicalPad]
  have hKeys (keys : Fin C.outW.length → Pad (Positions v)) :
      (fun i : {i : Fin C.outW.length // k ≤ Start lam C+i.val} => keys i.val) = fun _ => ⟨0,0⟩ := by
    funext i
    have hLen := i.val.isLt
    have hAt := i.property
    change Start lam C+C.outW.length ≤ Start lam C+i.val.val at hAt
    omega
  change (targetTerminalDeletePad (lam := lam) π
      (padComponents _ ∘ state.live ∘ targetOutputSelection lam C hOut)
      (packetBankPadMatrix π (targetTerminalWorkKeys lam C hOut (padComponents _ ∘ state.live)) ⊗ₖ
        targetGatePastPad π T (Last lam C) state.past) k).submatrix _ _ = _
  rw [hPast,hWork]
  unfold targetTerminalDeletePad
  rw [hKeys]

/-- The complete original pad tape transports through every literal
target gate and terminal measurement with its exact retained reference. -/
theorem targetChronologicalTape_transport {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) :
    let P := targetChronologicalPad hOut π split tracks b T p
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let Q := targetChronologicalResidualPad hOut π split tracks T (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).2
    loadedPadTransportAlong (targetReadPadWidth v lam C) (targetChronologicalBasis v lam C R hOut split tracks) W U P Q
      0 (targetReadRounds lam C).length (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1 := by
  intro P W U Q
  apply targetOriginalNativeReadPadTapeEquiv_transport hOut π split tracks b
  · exact targetChronologicalGateTape_transport hOut π split tracks b T p
  · let state := targetGatePadStateAt π split tracks b p (Last lam C) le_rfl
    have hLive := state.remaining_live_final.symm.trans (targetGatePadStateAt_remaining_live p (Last lam C) le_rfl)
    rw [← hLive]
    exact loadedPadTransportAlong_terminal_congr W U P P Q (Start lam C) C.outW.length
      (targetTerminalPadReadEquiv v lam C hOut state.live).1
      (targetChronologicalPad_final hOut π split tracks b T p)
      (targetChronologicalTerminal_transport hOut π split tracks b T p)

/-- On one complete literal adaptive target transcript, independently
uniform original pads give exactly the chronological Pauli diagonal on
the shared carried basis. The original final work and retired pads
remain independent and uniformly averaged. -/
theorem targetChronological_bornReplay_originalTape {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length) (T : Matrix R R ℂ)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ) :
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let pads := targetChronologicalPad hOut π split tracks b T
    let terminal := targetChronologicalResidualPad hOut π split tracks T
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      ∑ s : OriginalTargetResidualPads v lam C hOut,
        (nativePacketDirectTwirledSuffix (targetReadPadWidth v lam C) path.step path.msg path.raw path.select
          path.accept U (fun k => (W k)ᴴ) (terminal s) 0 count G ψ).trace.re :=
  targetNativePauliPath_bornReplay_directOriginalTape hOut π split tracks cap b output P next start a tr hLen
    _ _ _ _ G ψ
    (targetChronologicalPrepare_isometry R hOut split tracks (targetRefinedCCZMember b))
    (targetChronologicalTape_transport hOut π split tracks b T)

/-- The original Born sum separates the physical coefficient of each
complete Pauli history from the compatible clear rows and the original
remaining work and retired packet pads. -/
theorem targetChronological_bornReplay_historyWeights {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length) (T : Matrix R R ℂ)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let pads := targetChronologicalPad hOut π split tracks b T
    let terminal := targetChronologicalResidualPad hOut π split tracks T
    let raw (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : NativeMeasuredWord (m j)) := path.accept j
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      ∑ s : OriginalTargetResidualPads v lam C hOut,
        ∑ q : FutureUseMasks m 0 count, ∑ y : FutureUseOutcomes m raw accept 0 count,
          (amplitudeDensity (path.fixedDirectPauliOperator W 0 count q G *ᵥ
            (terminal s (physicalReadPathEnd 0 count) *ᵥ
              loadedSuffixPlain m B U raw accept 0 count q y ψ))).trace.re := by
  intro B m count path E W U pads terminal raw accept
  have hBorn := targetChronological_bornReplay_originalTape hOut π split tracks cap b output P next start a tr hLen T G ψ
  refine hBorn.trans (congrArg (fun x => (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ * x) ?_)
  apply Finset.sum_congr rfl
  intro s _
  rw [path.directTwirledSuffix_complete_histories W U (terminal s) 0 count G ψ]
  simp only [Matrix.trace_sum,Complex.re_sum]
  rfl

end QSampVerif
