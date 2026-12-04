import Theorems.Lem_QSampVerif_NativeMBQCDirectInterleave

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7600

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

private def emptyHistoryArray (A : Fin 0 → Type*) : Unit ≃ (∀ j, A j) :=
  ⟨fun _ j => j.elim0,fun _ => (),fun _ => rfl,fun _ => funext (fun j => j.elim0)⟩

/-- A typed chronological table for every original physical raw and
measured-Pauli label, indexed by the exact native graph clocks. -/
def nativeMBQCInterleavedArray {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) :
    (h : ℕ) → NativeMBQCInterleavedHistory step layout h ≃
      (∀ j : Fin h, (layout j.val).Label × Qubits (step j.val).outW.length)
  | 0 => emptyHistoryArray _
  | h+1 => (nativeMBQCInterleavedArray step layout h).prodCongr (Equiv.refl _) |>.trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun j : Fin (h+1) => (layout j.val).Label × Qubits (step j.val).outW.length))

/-- Literal transcript length at every prefix of the original
interleaved raw and measured-Pauli chronology. -/
theorem nativeMBQCInterleavedTranscript_length {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (history : Transcript)
    (h : ℕ) (p : NativeMBQCInterleavedHistory step layout h) :
    (nativeMBQCInterleavedTranscript step layout next history h p).length = history.length+h := by
  induction h with
  | zero => simp only [nativeMBQCInterleavedTranscript,Nat.add_zero]
  | succ h ih =>
    obtain ⟨p,q,r⟩ := p
    simp only [nativeMBQCInterleavedTranscript,List.length_append,List.length_singleton,ih,Nat.add_assoc]

/-- Replaying the common published word at its original clock identifies
the budget operator with any prefix family following the same complete
raw responses, measured labels, and public physical inverses. -/
theorem nativeMBQCInterleavedDirectOperator_eq_prefix {n : ℕ} {D : ℕ → Type*} [∀ k, Fintype (D k)]
    (step : ℕ → RoundStep n) (cap : ℕ) (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (msg : ℕ → Str) (history : Transcript) (undo : ∀ k, Matrix (D k) (D k) ℂ)
    (labels : ∀ k, (layout k).Label) (raw : ∀ k, Qubits (step k).outW.length)
    (K : ∀ k, Matrix (Qubits n) (D k) ℂ) (h : ℕ)
    (hStep : ∀ k < h, K (k+1) = (layout k).directBranch (step k) cap (msg k) (K k) (undo k) (labels k) (raw k)) :
    let next (tr : Transcript) := msg (tr.length-history.length)
    let p := (nativeMBQCInterleavedArray step layout h).symm (fun j => (labels j.val,raw j.val))
    nativeMBQCInterleavedDirectOperator step cap layout next history (fun k _ => undo k) (K 0) h p = K h := by
  intro next
  induction h with
  | zero => rfl
  | succ h ih =>
    intro p
    let tail := (nativeMBQCInterleavedArray step layout h).symm (fun j => (labels j.val,raw j.val))
    let table (j : Fin (h+1)) : (layout j.val).Label × Qubits (step j.val).outW.length := (labels j.val,raw j.val)
    have hPath : p = (tail,labels h,raw h) := by
      change ((nativeMBQCInterleavedArray step layout (h+1)).symm (fun j => (labels j.val,raw j.val))) = _
      apply (nativeMBQCInterleavedArray step layout (h+1)).injective
      rw [Equiv.apply_symm_apply]
      change table = Fin.snoc (nativeMBQCInterleavedArray step layout h tail) (table (Fin.last h))
      rw [show nativeMBQCInterleavedArray step layout h tail = Fin.init table from
        (nativeMBQCInterleavedArray step layout h).apply_symm_apply (Fin.init table)]
      exact (Fin.snoc_init_self (q := table)).symm
    rw [hPath,nativeMBQCInterleavedDirectOperator]
    have hSend : next (nativeMBQCInterleavedTranscript step layout next history h tail) = msg h := by
      unfold next
      rw [nativeMBQCInterleavedTranscript_length,Nat.add_sub_cancel_left]
    have hPrior : nativeMBQCInterleavedDirectOperator step cap layout next history (fun k _ => undo k) (K 0) h tail = K h :=
      ih (fun k hk => hStep k (Nat.lt_succ_of_lt hk))
    rw [hSend,hPrior]
    exact (hStep h (Nat.lt_succ_self h)).symm

end QSampVerif.NativeFixedTranscript
