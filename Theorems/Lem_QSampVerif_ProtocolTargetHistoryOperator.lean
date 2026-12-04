import Theorems.Lem_QSampVerif_ProtocolTargetNativeClearHistory

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

private theorem targetHistoryLabel_cast {m : ℕ → ℕ} (q : ∀ k, Word m k × Word m k) {a b : ℕ} (h : a = b) :
    (Equiv.cast (congrArg (fun k => Word m k × Word m k) h)) (q a) = q b := by
  cases h
  rfl

theorem targetNativeHistoryLabel_eq_cut {n v lam : ℕ} {C : TargetCircuit} (step : ℕ → RoundStep n)
    (H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length) (j : ℕ) :
    targetNativeHistoryLabel step H j = (nativePacketHistoryCut (targetReadPadWidth v lam C) step H j).2 := by
  by_cases hj : j < (targetReadRounds lam C).length
  · exact (targetNativeHistoryLabel_at step H ⟨j,hj⟩).trans
      (nativePacketHistoryLabelAt_eq_cut (targetReadPadWidth v lam C) step _ H ⟨j,hj⟩)
  · simp only [targetNativeHistoryLabel,nativePacketHistoryCut,dif_neg hj]

/-- The snoc history exposes the same original Fourier word, including
its original zero-based absolute cut transport. -/
theorem targetNativeHistory_masks {v lam : ℕ} {C : TargetCircuit} (P : Prover) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start count (a,q)
    futureUseMasksEquiv m 0 count (fun j => (nativePacketHistoryCut m step H (0+j.val)).2) = q := by
  intro m count step H
  apply (futureUseMasksEquiv m 0 count).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  let E := Equiv.cast (congrArg (fun k => Word m k × Word m k) (Nat.zero_add j.val))
  apply E.injective
  exact (targetHistoryLabel_cast (fun k => (nativePacketHistoryCut m step H k).2) (Nat.zero_add j.val)).trans
    (nativePacketProverPauliPathEquiv_label P m start count a q j)

private theorem targetResponsePauli_eq_of_record {n m : ℕ} {B : Type}
    (select : ∀ width, Qubits width → NativeMeasuredWord m)
    (left right : RoundStep n) (msg msg' : Str) (raw : Qubits left.outW.length) (raw' : Qubits right.outW.length)
    (K : Matrix (Qubits n) (NativeMeasuredWord m × B) ℂ)
    (q : NativeMeasuredWord m × NativeMeasuredWord m)
    (hRecord : (some left,msg,List.ofFn raw) = (some right,msg',List.ofFn raw')) :
    nativePacketResponsePauli left (select _) msg K raw q = nativePacketResponsePauli right (select _) msg' K raw' q := by
  have hStep : left = right := Option.some.inj (congrArg Prod.fst hRecord)
  subst right
  have hMsg : msg = msg' := congrArg (Prod.fst ∘ Prod.snd) hRecord
  have hRaw : raw = raw' := List.ofFn_injective (congrArg (Prod.snd ∘ Prod.snd) hRecord)
  subst msg'
  subst raw'
  rfl

private theorem targetFixedDirectOperator_eq_of_records {n : ℕ} {m : ℕ → ℕ} {B : ℕ → Type}
    [∀ k, Fintype (B k)] (left right : NativePacketReadPath n m)
    (select : ∀ k width, Qubits width → Word m k)
    (hSelect : ∀ k, left.select k = select k _)
    (hSelect' : ∀ k, right.select k = select k _)
    (W : ∀ k, Matrix (Word m k × B (k+1)) (B k) ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) (G : Matrix (Qubits n) (B k) ℂ)
    (hRecords : left.records k h = right.records k h) :
    left.fixedDirectPauliOperator W k h q G = right.fixedDirectPauliOperator W k h q G := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    unfold NativePacketReadPath.records at hRecords
    obtain ⟨head,tail⟩ := List.cons.inj hRecords
    rw [NativePacketReadPath.fixedDirectPauliOperator,NativePacketReadPath.fixedDirectPauliOperator,hSelect,hSelect']
    rw [targetResponsePauli_eq_of_record (select k) _ _ _ _ _ _ _ _ head]
    exact ih (k+1) q.2 _ tail

/-- The actual original complete target path and the budget's native
snoc history have the same direct ciphertext operator. The operator
uses all original reply bits at each cut. -/
theorem targetChronologicalHistory_operator_eq {v lam : ℕ} {C : TargetCircuit} {B : ℕ → Type}
    [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C)
    (output : Qubits C.outW.length) (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length)
    (W : ∀ k, Matrix (Word (targetReadPadWidth v lam C) k × B (k+1)) (B k) ℂ)
    (G : Matrix (Qubits P.n) (B 0) ℂ) :
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start count (a,q)
    let read (k : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?)
    let e : physicalReadPathEnd 0 count = count := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
    (targetNativePauliPath_adaptive π cap b output P next start a past).fixedDirectPauliOperator W 0 count q G =
      (nativePreparedPacketDirectHistoryOperator m step read next past (fun k _ => W k) G count H).submatrix id
        (Equiv.cast (congrArg B e)) := by
  intro m count step H read e
  let L := targetNativePauliPath_adaptive π cap b output P next start a past
  let accept (k : ℕ) := targetRoundNativeAccept π b output ((targetReadRounds lam C)[k]?)
  let R := nativePacketHistoryReadPath m step next past H read accept
  have hRecords : L.records 0 count = R.records 0 count :=
    (targetNativePauliPath_adaptive_records π cap b output P next start a past hLen).trans
      (nativePacketHistoryReadPath_adaptive_records P m start count next past a q hLen read accept).symm
  have hTape : futureUseMasksEquiv m 0 count (fun j => (nativePacketHistoryCut m step H (0+j.val)).2) = q :=
    targetNativeHistory_masks P start a q
  calc
    L.fixedDirectPauliOperator W 0 count q G = R.fixedDirectPauliOperator W 0 count q G :=
      targetFixedDirectOperator_eq_of_records L R
        (fun k _ => targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?)) (fun _ => rfl) (fun _ => rfl)
        W 0 count q G hRecords
    _ = _ := by
      have h := nativePacketHistoryReadPath_directOperator m step next past read accept (fun k _ => W k) G count H
      dsimp only at h
      rw [hTape] at h
      exact h

end QSampVerif
