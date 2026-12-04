import Theorems.Lem_QSampVerif_NativeSourceSparseAdviceSchedule
import Theorems.Lem_QSampVerif_NativeSourceSparseSelectedMass

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

/-- Append the original ciphertext, both raw words and the protected
label of one literal attempt. -/
noncomputable def NativeSourceHistoryInputs.rawPublicRecord {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (j : ℕ) (p : ScheduledHistoryReport P j) : NativeSourcePublicRecord :=
  if hj : j < rounds then x.publicRecordAt S reference C₀ d κ L modes code clip ⟨j,hj⟩ p
  else ([],[],fun _ => false)

/-- The grouped raw history is the exact protected original log read
by the verifier's score, shortage and Bell checks. -/
theorem NativeSourceHistoryInputs.rawHistory_groupedLog {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :
    let record := x.rawPublicRecord (P := P) S reference C₀ d κ L modes code clip
    let request := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original)
    let history := nativeRawHistoryLog (fun j h r => h ++ [record j r]) [] rounds p
    nativeSourceGroupedLog modes.length request history =
      nativeSourceProtectedLog modes.length rounds request (x.protectedLabel S reference C₀ d κ L modes code clip p) := by
  intro record request history
  have hHistory : history = List.ofFn (fun i : Fin rounds => record i.val (nativeArenaHistoryGet rounds p i.val i.isLt)) :=
    nativeRawHistoryLog_append_record record rounds p
  have hLength : history.length = rounds := by rw [hHistory,List.length_ofFn]
  have hLabels : (fun j => (history.getD j ([],[],fun _ => false)).2.2) =
      x.protectedLabel S reference C₀ d κ L modes code clip p := by
    funext j
    by_cases h : j < rounds
    · simp only [hHistory,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos h,Option.getD_some,record,
        NativeSourceHistoryInputs.rawPublicRecord,NativeSourceHistoryInputs.publicRecordAt,NativeSourceHistoryInputs.protectedLabel]
    · rw [List.getD_eq_default _ _ (hLength.symm ▸ Nat.le_of_not_gt h)]
      simp only [NativeSourceHistoryInputs.protectedLabel,dif_neg h]
  rw [nativeSourceGroupedLog_eq_protected,hLabels,hLength]

private theorem sourceRawAdvice_at {Advice R : ℕ → Type} (t : ℕ)
    (p : NativeArenaHistory (fun j => Advice j × R j) t) (i : Fin t) :
    let q := nativeRawHistoryAdviceEquiv Advice R t p
    nativeArenaHistoryGet t p i.val i.isLt = (q.1 i,nativeArenaHistoryGet t q.2 i.val i.isLt) := by
  induction t with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [nativeRawHistoryAdviceEquiv,Equiv.coe_fn_mk,Fin.snocEquiv_apply,Fin.snoc_last,Fin.val_last,
        nativeArenaHistoryGet,dif_pos rfl,dif_pos trivial]
    · have hNe : k.val ≠ j := Nat.ne_of_lt k.isLt
      simpa only [nativeRawHistoryAdviceEquiv,Equiv.coe_fn_mk,Fin.snocEquiv_apply,Fin.snoc_castSucc,Fin.val_castSucc,
        nativeArenaHistoryGet,dif_neg hNe] using ih p.1 k

/-- The record accumulated from single-slot advice equals the original
complete public path obtained from that same array of advice. -/
theorem nativeSourceRawPublicHistory_advice {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (a : Fin rounds → NativeSourceMarkedAdvice S κ L) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :
    let x := nativeSourceHistoryInputs_ofAdvice S κ L setup tape a
    let record := x.rawPublicRecord (P := P) S reference C₀ d κ L modes code clip
    let localRecord (j : ℕ) (b : NativeSourceMarkedAdvice S κ L) (r : ScheduledHistoryReport P j) :=
      (nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => b)).rawPublicRecord S reference C₀ d κ L modes code clip j r
    let e := nativeRawHistoryAdviceEquiv (fun _ => NativeSourceMarkedAdvice S κ L) (ScheduledHistoryReport P) rounds
    nativeRawHistoryLog (fun j h r => h ++ [localRecord j r.1 r.2]) [] rounds (e.symm (a,p)) =
      nativeRawHistoryLog (fun j h r => h ++ [record j r]) [] rounds p := by
  intro x record localRecord e
  rw [nativeRawHistoryLog_append_record,nativeRawHistoryLog_append_record]
  congr 1
  funext i
  have hRead : nativeArenaHistoryGet rounds (e.symm (a,p)) i.val i.isLt =
      (a i,nativeArenaHistoryGet rounds p i.val i.isLt) := by
    have h := sourceRawAdvice_at rounds (e.symm (a,p)) i
    change nativeArenaHistoryGet rounds (e.symm (a,p)) i.val i.isLt =
      ((e (e.symm (a,p))).1 i,nativeArenaHistoryGet rounds (e (e.symm (a,p))).2 i.val i.isLt) at h
    rwa [Equiv.apply_symm_apply] at h
  change localRecord i.val _ _ = _
  rw [hRead]
  simp only [localRecord,record,NativeSourceHistoryInputs.rawPublicRecord,dif_pos i.isLt]
  exact nativeSourcePublicRecord_advice_congr S reference C₀ d κ L modes code clip setup tape (fun _ => a i) a i rfl _

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
