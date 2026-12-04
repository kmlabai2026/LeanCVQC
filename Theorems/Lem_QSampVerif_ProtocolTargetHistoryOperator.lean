import Theorems.Lem_QSampVerif_ProtocolTargetNativeClearHistory

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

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
    futureUseMasksEquiv m 0 count (fun j => (nativePacketHistoryCut m step H (0+j.val)).2) = q :=
  nativePacketProverPauliPathEquiv_masks P (targetReadPadWidth v lam C) start (targetReadRounds lam C).length a q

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

/-- The fixed ciphertext coefficient follows only the original complete
record and the same physical word selector at every cut. -/
theorem nativeFixedDirectOperator_eq_of_records {n : ℕ} {m : ℕ → ℕ} {B : ℕ → Type}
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

/-- A complete physical path and its paired adaptive reference history
give the same ciphertext coefficient for any public per-cut selector. -/
theorem nativeAdaptiveReadPath_fixedDirectOperator_eq {B : ℕ → Type} [∀ k, Fintype (B k)]
    (P : Prover) (m : ℕ → ℕ) (next : Transcript → Str) (start count : ℕ) (past : Transcript)
    (a : Path P start count) (hLen : start+count ≤ P.steps.length) (q : FutureUseMasks m 0 count)
    (select : ∀ k width, Qubits width → Word m k) (L : NativePacketReadPath P.n m)
    (hSelect : ∀ k, L.select k = select k _) (hRecords : L.records 0 count = adaptiveRecords P next start count a past)
    (W : ∀ k, Matrix (Word m k × B (k+1)) (B k) ℂ) (G : Matrix (Qubits P.n) (B 0) ℂ) :
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let H := nativePacketProverPauliPathEquiv P m start count (a,q)
    let read (k : ℕ) (_ : Transcript) := select k (step k).outW.length
    let e : physicalReadPathEnd 0 count = count := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
    L.fixedDirectPauliOperator W 0 count q G =
      (nativePreparedPacketDirectHistoryOperator m step read next past (fun k _ => W k) G count H).submatrix id
        (Equiv.cast (congrArg B e)) := by
  intro step H read e
  let R := nativePacketHistoryReadPath m step next past H read (fun _ => ∅)
  have hHistory : R.records 0 count = adaptiveRecords P next start count a past :=
    nativePacketHistoryReadPath_adaptive_records P m start count next past a q hLen read (fun _ => ∅)
  have hTape : futureUseMasksEquiv m 0 count (fun j => (nativePacketHistoryCut m step H (0+j.val)).2) = q :=
    nativePacketProverPauliPathEquiv_masks P m start count a q
  calc
    _ = R.fixedDirectPauliOperator W 0 count q G :=
      nativeFixedDirectOperator_eq_of_records L R select hSelect (fun _ => rfl) W 0 count q G
        (hRecords.trans hHistory.symm)
    _ = _ := by
      have h := nativePacketHistoryReadPath_directOperator m step next past read (fun _ => ∅)
        (fun k _ => W k) G count H
      dsimp only at h
      rw [hTape] at h
      exact h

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
  exact nativeAdaptiveReadPath_fixedDirectOperator_eq P m next start count past a hLen q
    (fun k _ => targetRoundNativeSelector v cap ((targetReadRounds lam C)[k]?)) L (fun _ => rfl)
    (targetNativePauliPath_adaptive_records π cap b output P next start a past hLen) W G

end QSampVerif
