import Theorems.Lem_QSampVerif_ProtocolTargetClearGateRefinementRows

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- The original strict gate records and complete terminal word table
retain every absolute native clear word, even across different
refinements and private gadget orders. -/
theorem targetClearActualRows_recoverWords {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b d : TargetPadRefinement lam C) (u z : Qubits C.outW.length)
    (y w : ∀ j, Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b u ((targetReadRounds lam C)[j]?))
    (hW : ∀ j, j < (targetReadRounds lam C).length →
      w j ∈ targetRoundNativeAccept π d z ((targetReadRounds lam C)[j]?))
    (hG : ∀ i : Fin (Last lam C),
      targetClearActualGateRow π b u i (compiledTargetWord lam C)[i] rfl y hY =
        targetClearActualGateRow π d z i (compiledTargetWord lam C)[i] rfl w hW)
    (hT : ∀ j : Fin C.outW.length, y (Start lam C+j.val) = w (Start lam C+j.val))
    (j : Fin (targetReadRounds lam C).length) : y j.val = w j.val := by
  have hRecord (i : Fin (Last lam C)) (g : RealInstr (Width lam C))
      (hGate : (compiledTargetWord lam C)[i] = g) :
      targetClearActualGateRow π b u i g hGate y hY = targetClearActualGateRow π d z i g hGate w hW := by
    subst g
    exact hG i
  rcases targetReadRound_cases_at lam C j with ⟨i,wire,hGate,hAt,_⟩ | ⟨i,a,c,e,s,hGate,hAt,_⟩ | ⟨out,hAt,_⟩
  · let k := targetReadGateStart lam C i.val
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let read (r : TargetStrictGateRead v π (.h wire)) := r.2.val
    have h := congrArg read (hRecord i (.h wire) hGate)
    change Equiv.cast (congrArg NativeMeasuredWord width) (y k) =
      Equiv.cast (congrArg NativeMeasuredWord width) (w k) at h
    exact hAt.symm ▸ (Equiv.cast (congrArg NativeMeasuredWord width)).injective h
  · let k := targetReadGateStart lam C i.val+s.val
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a c e s hGate)
    let read (r : TargetStrictGateRead v π (.ccz a c e)) :=
      let T := (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π r.1) 0 10).symm r.2
      nativePacketAbsoluteWords (fun t : Fin 10 => (T t).val) s.val
    have h := congrArg read (hRecord i (.ccz a c e) hGate)
    let EL := terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10
    let ER := terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (d.ccz i)) 0 10
    let L := EL.symm (targetStrictCCZGateRows π b u i a c e hGate y hY)
    let R := ER.symm (targetStrictCCZGateRows π d z i a c e hGate w hW)
    change nativePacketAbsoluteWords (fun t : Fin 10 => (L t).val) s.val =
      nativePacketAbsoluteWords (fun t : Fin 10 => (R t).val) s.val at h
    have hL : nativePacketAbsoluteWords (fun t : Fin 10 => (L t).val) s.val =
        (targetStrictCCZGateWord π b u i a c e hGate y hY s).val :=
      targetStrictCCZGateRows_table π b u i a c e hGate y hY s
    have hR : nativePacketAbsoluteWords (fun t : Fin 10 => (R t).val) s.val =
        (targetStrictCCZGateWord π d z i a c e hGate w hW s).val :=
      targetStrictCCZGateRows_table π d z i a c e hGate w hW s
    rw [hL,hR] at h
    change Equiv.cast (congrArg NativeMeasuredWord width) (y k) =
      Equiv.cast (congrArg NativeMeasuredWord width) (w k) at h
    exact hAt.symm ▸ (Equiv.cast (congrArg NativeMeasuredWord width)).injective h
  · let j' := Fin.cast (targetTerminalWires_length lam C) out
    exact hAt.symm ▸ hT j'

end QSampVerif
