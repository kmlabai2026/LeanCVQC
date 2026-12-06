import Theorems.Lem_QSampVerif_ProtocolTargetNativePauliPath
import Theorems.Lem_QSampVerif_NativePacketOriginalPadReplay
import Theorems.Lem_QSampVerif_NativePacketPauliPathHistory

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout
open NativeFixedTranscript
open scoped Matrix Classical

private noncomputable instance (v lam : ℕ) (C : TargetCircuit) (k : ℕ) : Fintype (targetReadRetiredPads v lam C k) := by
  unfold targetReadRetiredPads
  split
  · letI : Fintype (TargetCCZInactivePads v) := Pi.instFintype
    exact inferInstance
  · exact inferInstanceAs (Fintype Unit)

private noncomputable instance targetRetiredPadSuffixFintype (retired : ℕ → Type) [∀ k, Fintype (retired k)] :
    ∀ k h, Fintype (TargetRetiredPadSuffix retired k h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | k,h+1 => @instFintypeProd _ _ inferInstance (targetRetiredPadSuffixFintype retired (k+1) h)

abbrev OriginalTargetPadTape {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) :=
  (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ×
    targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length

abbrev OriginalTargetResidualPads (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :=
  (Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v) ×
    TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (compiledTargetWord lam C).length

private theorem targetReadPadWidth_pos {v lam : ℕ} {C : TargetCircuit} {k : ℕ}
    (hk : k < (targetReadRounds lam C).length) : 0 < targetReadPadWidth v lam C k := by
  rw [targetReadPadWidth,List.getElem?_eq_getElem hk]
  cases (targetReadRounds lam C)[k] with
  | hadamard i => simp only [targetRoundPadWidth]; positivity
  | terminalZ i => simp only [targetRoundPadWidth]; positivity
  | ccz i s =>
    simp only [targetRoundPadWidth]
    unfold NativeUseGroup.width
    split <;> positivity

/-- Complete clipped replies in a nonempty target suffix force the
actual prover schedule to reach the end of that suffix. -/
theorem targetNativeReadClock_complete_of_reportWidth {v lam : ℕ} {C : TargetCircuit}
    (P : Prover) (start cap : ℕ) (hCount : 0 < (targetReadRounds lam C).length)
    (hWidth : ∀ j < (targetReadRounds lam C).length,
      targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) :
    start+(targetReadRounds lam C).length ≤ P.steps.length := by
  by_contra hLen
  let j := P.steps.length-start
  have hj : j < (targetReadRounds lam C).length := by
    dsimp only [j]
    omega
  have hMissing : P.steps[start+j]? = none := List.getElem?_eq_none_iff.mpr (by
    dsimp only [j]
    omega)
  have hw := hWidth j hj
  have hPos := targetReadPadWidth_pos (v := v) hj
  rw [nativePacketProverStep,hMissing] at hw
  change targetReadPadWidth v lam C j ≤ min cap 0 at hw
  omega

/-- A branch with all its original clipped reports wide enough contains
every scheduled prover step in the target suffix. -/
theorem targetNativePauliPath_widths_imply_steps_length {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hStart : start ≤ P.steps.length) :
    let count := (targetReadRounds lam C).length
    let R := targetNativePauliPath_adaptive π cap b output P next start a tr
    (∀ k < count, targetReadPadWidth v lam C k ≤ ((List.ofFn (R.raw k)).take cap).length) →
      start+count ≤ P.steps.length := by
  intro count R hWidth
  by_contra hLen
  let k := P.steps.length-start
  have hk : k < count := by omega
  have hMissing : P.steps[start+k]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  have hEmpty : R.step k = ⟨[],[],[]⟩ := by
    change (NativePacketPathFields.adaptive P next start count a tr).step k = _
    rw [NativePacketPathFields.adaptive_step P next start count a tr k hk,hMissing]
    rfl
  have hRaw := hWidth k hk
  have hMeasure := targetReadPadWidth_pos (v := v) hk
  rw [List.length_take,List.length_ofFn,hEmpty] at hRaw
  simp at hRaw
  omega

/-- The complete original target key average on one literal adaptive
prover transcript is the joint chronological Pauli diagonal with the
original retained work and retired packet pads. The hypotheses identify
the physical pad operator by its original local transports. -/
theorem targetNativePauliPath_bornReplay_directOriginalTape {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (pads : OriginalTargetPadTape π split tracks b → ∀ k, Matrix (B k) (B k) ℂ)
    (terminal : OriginalTargetResidualPads v lam C hOut → ∀ k, Matrix (B k) (B k) ℂ)
    (G : Matrix (Qubits P.n) (B 0) ℂ) (ψ : B 0 → ℂ) :
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    (∀ k, k < count → (W k)ᴴ * W k = 1) →
    (∀ p, loadedPadTransportAlong (targetReadPadWidth v lam C) B W U (pads p) (terminal (E p).2) 0 count (E p).1) →
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      ∑ s : OriginalTargetResidualPads v lam C hOut,
        (nativePacketDirectTwirledSuffix (targetReadPadWidth v lam C) path.step path.msg path.raw path.select
          path.accept U (fun k => (W k)ᴴ) (terminal s) 0 count G ψ).trace.re := by
  intro count path E hW hLocal
  have h := path.bornReplay_directEquivOriginalPads W U 0 count E pads terminal
    (fun j _ hj => hW j (by simpa only [Nat.zero_add] using hj)) hLocal G ψ
  have hRecords : path.records 0 count = adaptiveRecords P next start count a tr :=
    targetNativePauliPath_adaptive_records π cap b output P next start a tr hLen
  simpa only [adaptivePath_eq_replay,hRecords] using h

theorem targetNativePauliPath_bornReplay_originalTape {v lam : ℕ} {C : TargetCircuit}
    {A B : ℕ → Type*} [∀ k, Fintype (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (physical : ∀ k, NativeMeasuredWord (targetReadPadWidth v lam C k) × A k ≃ Qubits P.n)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (pads : OriginalTargetPadTape π split tracks b → ∀ k, Matrix (B k) (B k) ℂ)
    (terminal : OriginalTargetResidualPads v lam C hOut → ∀ k, Matrix (B k) (B k) ℂ)
    (G : Matrix (Qubits P.n) (B 0) ℂ) (ψ : B 0 → ℂ) :
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    (∀ k, k < count → (W k)ᴴ * W k = 1) →
    (∀ p, loadedPadTransportAlong (targetReadPadWidth v lam C) B W U (pads p) (terminal (E p).2) 0 count (E p).1) →
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      ∑ s : OriginalTargetResidualPads v lam C hOut,
        (nativePacketTwirledSuffix (targetReadPadWidth v lam C) path.step path.msg path.raw path.select physical
          path.accept U (fun k => (W k)ᴴ) (terminal s) 0 count G ψ).trace.re := by
  simpa only [nativePacketTwirledSuffix_eq_direct] using targetNativePauliPath_bornReplay_directOriginalTape hOut π
    split tracks cap b output P next start a tr hLen W U pads terminal G ψ

end QSampVerif
