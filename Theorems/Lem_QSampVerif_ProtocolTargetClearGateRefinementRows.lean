import Theorems.Lem_QSampVerif_ProtocolTargetClearGateHistory
import Theorems.Lem_QSampVerif_ProtocolTargetClearLowPrefix
import Theorems.Lem_QSampVerif_NativePacketAbsoluteWords

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev W (v s : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v s)

private theorem targetCCZ_accept_cast {v : ℕ} (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    {k j : ℕ} (e : k = j) (w : W v k) :
    w ∈ nativeUseBareAccept v π b k 0 →
      Equiv.cast (congrArg (W v) e) w ∈ nativeUseBareAccept v π b j 0 := by
  cases e
  exact id

private theorem targetCCZ_bareAccept_iff (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (k : ℕ) (w : W v k) :
    w ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup k) ↔ w ∈ nativeUseBareAccept v π b k 0 := by
  rw [nativeUseGroupAcceptSet_mem_iff_decode]
  simp only [nativeUseBareAccept,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem targetCCZ_width_cast_back {v : ℕ} (Y : ∀ (j : ℕ), W v j)
    {a b : ℕ} (he : a = b) : Equiv.cast (congrArg (W v) he) (Y a) = Y b := by
  cases he
  rfl

/-- Recover the original strict H row on its exact physical packet width. -/
noncomputable def targetStrictHadamardGateRow {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (Last lam C)) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    ↥(strictBellWords v 1 π (fun _ => b.hadamard i)) := by
  let k := targetReadGateStart lam C i.val
  let desc := targetReadRound_hadamard lam C i wire hGate
  let Y := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) desc) (y k)
  have h := targetRoundNativeAccept_reindex π b output desc (y k)
    (hY k (List.getElem?_eq_some_iff.mp desc).choose)
  change Y ∈ targetRoundNativeAccept π b output (some (.hadamard i.val)) at h
  rw [targetRoundNativeAccept,dif_pos i.isLt] at h
  exact ⟨Y,h⟩

/-- Recover each strict CCZ row from its absolute native word without
changing the original stage index or the complete decoded record. -/
noncomputable def targetStrictCCZGateWord {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (s : Fin 10) : ↥(nativeUseBareAccept v π (b.ccz i) s 0) := by
  let k := targetReadGateStart lam C i.val+s.val
  let desc := targetReadRound_ccz lam C i a d e s hGate
  let Y := Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) desc) (y k)
  have h := targetRoundNativeAccept_reindex π b output desc (y k)
    (hY k (List.getElem?_eq_some_iff.mp desc).choose)
  change Y ∈ targetRoundNativeAccept π b output (some (.ccz i.val s)) at h
  rw [targetRoundNativeAccept,dif_pos i.isLt] at h
  exact ⟨Y,(targetCCZ_bareAccept_iff v π (b.ccz i) s Y).mp h⟩

/-- Gather the actual ten compatible absolute words into one strict
original CCZ outcome tape. -/
noncomputable def targetStrictCCZGateRows {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    NativeUseBareBranchWords v π (b.ccz i) 0 10 :=
  (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10)
    (fun s =>
      let word := targetStrictCCZGateWord π b output i a d e hGate y hY s
      let e := (Nat.zero_add s.val).symm
      ⟨Equiv.cast (congrArg (W v) e) word.val,
        targetCCZ_accept_cast π (b.ccz i) e word.val word.property⟩)

theorem targetStrictCCZGateRows_table {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (Last lam C)) (a d e : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (s : Fin 10) :
    let E := terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π (b.ccz i)) 0 10
    let T := E.symm (targetStrictCCZGateRows π b output i a d e hGate y hY)
    nativePacketAbsoluteWords (fun j : Fin 10 => (T j).val) s.val =
      (targetStrictCCZGateWord π b output i a d e hGate y hY s).val := by
  intro E T
  let A : ∀ j : Fin 10, ↥(nativeUseBareAccept v π (b.ccz i) (0+j.val) 0) := fun j =>
    let w := targetStrictCCZGateWord π b output i a d e hGate y hY j
    let e := (Nat.zero_add j.val).symm
    ⟨Equiv.cast (congrArg (W v) e) w.val,targetCCZ_accept_cast π (b.ccz i) e w.val w.property⟩
  have h : T = A := E.symm_apply_apply A
  rw [h]
  let Y := nativePacketAbsoluteWords (fun j : Fin 10 => (A j).val)
  have hApply : Y (0+s.val) = (A s).val := nativePacketAbsoluteWords_fin _ s
  have hMove : Equiv.cast (congrArg (W v) (Nat.zero_add s.val)) (Y (0+s.val)) = Y s.val :=
    targetCCZ_width_cast_back Y (Nat.zero_add s.val)
  rw [hApply] at hMove
  refine hMove.symm.trans ?_
  let word := (targetStrictCCZGateWord π b output i a d e hGate y hY s).val
  change Equiv.cast (congrArg (W v) (Nat.zero_add s.val))
    (Equiv.cast (congrArg (W v) (Nat.zero_add s.val).symm) word) = word
  have cancel {a c : ℕ} (he : a = c) (w : W v c) :
      Equiv.cast (congrArg (W v) he) (Equiv.cast (congrArg (W v) he.symm) w) = w := by
    cases he
    rfl
  exact cancel (Nat.zero_add s.val) word

/-- Record the exact strict gate fibre present in the original absolute
clear history. Its H or CCZ record is the same one used by the original
per-cut acceptance predicate. -/
noncomputable def targetClearActualGateRow {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin (Last lam C)) (g : RealInstr (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)) :
    TargetStrictGateRead v π g := by
  cases g with
  | h wire =>
    exact ⟨b.hadamard i,targetStrictHadamardGateRow π b output i wire hGate y hY⟩
  | ccz a d e =>
    exact ⟨b.ccz i,targetStrictCCZGateRows π b output i a d e hGate y hY⟩

/-- The same original refinement as an absolute table on the compiled
gate clock, compatible with the reduced strict history type. -/
noncomputable def targetClearActualGateReadAt {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (j : ℕ) : targetClearGateReadAt v lam C π j :=
  if h : j < Last lam C then
    let i : Fin (Last lam C) := ⟨j,h⟩
    (Equiv.cast (targetClearGateReadAt_eq v lam C π i).symm)
      (targetClearActualGateRow π b output i (compiledTargetWord lam C)[i] rfl y hY)
  else Equiv.cast (show targetClearGateReadAt v lam C π j = Unit from dif_neg h).symm ()

theorem targetClearActualGateReadAt_valid {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (y : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (i : Fin (Last lam C)) :
    (Equiv.cast (targetClearGateReadAt_eq v lam C π i)) (targetClearActualGateReadAt π b output y hY i.val) =
      targetClearActualGateRow π b output i (compiledTargetWord lam C)[i] rfl y hY := by
  unfold targetClearActualGateReadAt
  rw [dif_pos i.isLt]
  let e := Equiv.cast (targetClearGateReadAt_eq v lam C π i)
  change e (e.symm _) = _
  exact e.apply_symm_apply _

end QSampVerif
