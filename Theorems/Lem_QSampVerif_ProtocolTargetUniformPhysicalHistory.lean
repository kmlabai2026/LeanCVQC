import Theorems.Lem_QSampVerif_ProtocolTargetHistoryMass
import Theorems.Lem_QSampVerif_ProtocolTargetOrderReference
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalPadInput

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 14000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- Averaging the actual physical target pad bank for a strict gate
record gives the exact complete native Pauli-history sum. The
ciphertext reference uses only the selected physical member table. -/
theorem targetUniformPhysicalTape_historyExpansion {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (d : TargetStrictDecodedTape lam C) (o : Orders lam C)
    (P : Prover) (next : Orders lam C → Transcript → Str) (start : ℕ) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let b := d.padRefinement o
    let z := d.2.2
    let s := targetCCZOrderSelectorsEquiv lam C (d.padRefinement (fun _ => false)).ccz o
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let pads := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ)
    let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let χ : B 0 → ℂ := targetClearLoadedGate orders 0 (targetClearInitialCore ξ) ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
      (∑ p : TargetPhysicalPadInput v lam C, ∑ a : Path P start count,
        let tape := p.tape π split tracks b
        let path := targetNativePauliPath_adaptive π cap b z P (next s) start a past
        if path.passes 0 count (E tape).1 then
          bornWeight (adaptivePath P (next s) start count a past (G s *ᵥ (pads tape 0 *ᵥ χ))).2 else 0) =
    ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) (fun j => nativePacketProverStep P (start+j)) (targetReadRounds lam C).length,
      refMass (nativePacketUniformReference (B count))
        (nativePreparedPacketDirectHistoryOperator m step read (next s) past (fun j _ =>
          targetChronologicalPrepare (v := v) Unit hOut split tracks (targetPhysicalCCZTable s) none j) (G s) count H) *
      targetChronologicalClearHistoryWeight Unit hOut π split tracks cap step H b z (targetClearInitialCore ξ) := by
  intro B m count b z s E pads orders χ step read
  let T := TargetPhysicalPadInput.tapeEquiv π split tracks b
  let W := targetChronologicalPrepare (v := v) Unit hOut split tracks (targetRefinedCCZMember b) none
  let W' := targetChronologicalPrepare (v := v) Unit hOut split tracks (targetPhysicalCCZTable s) none
  have hW : W = W' := by
    let index := targetCCZOrderSelectorsEquiv lam C (d.padRefinement (fun _ => false)).ccz
    have h := targetChronologicalPrepare_reindexed_order (v := v) Unit hOut split tracks d s
    change targetChronologicalPrepare (v := v) Unit hOut split tracks (targetRefinedCCZMember (d.padRefinement (index.symm s))) none = W' at h
    rw [show index.symm s = o from index.symm_apply_apply o] at h
    exact h
  let each (p : OriginalTargetPadTape π split tracks b) (a : Path P start count) :=
    let path := targetNativePauliPath_adaptive π cap b z P (next s) start a past
    if path.passes 0 count (E p).1 then bornWeight (adaptivePath P (next s) start count a past (G s *ᵥ (pads p 0 *ᵥ χ))).2 else 0
  let row (H : NativePacketPauliHistory m step count) :=
    refMass (nativePacketUniformReference (B count)) (nativePreparedPacketDirectHistoryOperator m step read (next s) past
      (fun j _ => W' j) (G s) count H) *
    targetChronologicalClearHistoryWeight Unit hOut π split tracks cap step H b z (targetClearInitialCore ξ)
  have hEach (a : Path P start count) :
      (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ * (∑ p, each p a) =
        ∑ q : FutureUseMasks m 0 count, row (nativePacketProverPauliPathEquiv P m start count (a,q)) := by
    have h := targetChronological_bornReplay_historyExpansion hOut π split tracks cap b z P (next s) start a past hLen (G s) (targetClearInitialCore ξ)
    change _ = ∑ q : FutureUseMasks m 0 count,
      let H := nativePacketProverPauliPathEquiv P m start count (a,q)
      refMass (nativePacketUniformReference (B count))
        (nativePreparedPacketDirectHistoryOperator m step read (next s) past (fun j _ => W j) (G s) count H) *
      targetChronologicalClearHistoryWeight Unit hOut π split tracks cap step H b z (targetClearInitialCore ξ) at h
    rw [hW] at h
    exact h
  change (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
    (∑ p : TargetPhysicalPadInput v lam C, ∑ a : Path P start count, each (T p) a) = _
  rw [Fintype.card_congr T]
  calc
    _ = (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
        (∑ p : OriginalTargetPadTape π split tracks b, ∑ a : Path P start count, each p a) := by
      exact congrArg ((Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ * ·)
        (Fintype.sum_equiv T _ _ (fun _ => rfl))
    _ = ∑ a : Path P start count, ∑ q : FutureUseMasks m 0 count, row (nativePacketProverPauliPathEquiv P m start count (a,q)) := by
      rw [Finset.sum_comm,Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => hEach a
    _ = _ := by
      rw [← Fintype.sum_prod_type (fun pq : Path P start count × FutureUseMasks m 0 count =>
        row (nativePacketProverPauliPathEquiv P m start count pq))]
      exact Fintype.sum_equiv (nativePacketProverPauliPathEquiv P m start count) _ _ (fun _ => rfl)

end QSampVerif
