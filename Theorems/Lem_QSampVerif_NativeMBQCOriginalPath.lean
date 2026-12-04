import Theorems.Lem_QSampVerif_NativeMBQCDirectInterleave
import Theorems.Lem_QSampVerif_NativePacketPauliPathHistory

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Matrix

namespace NativeMBQCReferenceLayout

/-- The original private measured label is either empty or precisely one
binary Pauli pair at a horizontal command. -/
def measuredWidth {A B : Type*} : NativeMBQCReferenceLayout A B → ℕ
  | .raw _ => 0
  | .measured _ => 1

/-- Empty raw-only labels and horizontal one-bit labels inhabit the
same chronological pad-history representation. -/
def labelWordEquiv {A B : Type*} (L : NativeMBQCReferenceLayout A B) :
    L.Label ≃ NativeMeasuredWord L.measuredWidth × NativeMeasuredWord L.measuredWidth :=
  match L with
  | .raw _ => ⟨fun _ => (Fin.elim0,Fin.elim0),fun _ => (),fun _ => rfl,
      fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)⟩
  | .measured _ => Equiv.refl _

end NativeMBQCReferenceLayout

/-- Reindex complete raw and Pauli records of the literal MBQC chronology.
Each physical raw word stays in its original prover reply type. -/
def nativeMBQCInterleavedPauliHistory {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k ≃
      NativePacketPauliHistory (fun j => (layout j).measuredWidth) step k
  | 0 => Equiv.refl _
  | k+1 => (nativeMBQCInterleavedPauliHistory step layout k).prodCongr
      (((layout k).labelWordEquiv.prodCongr (Equiv.refl _)).trans (Equiv.prodComm _ _))

/-- The chronological MBQC and native prover path models give exactly
the same classical transcript. Internal labels are invisible to the
adaptive controller. -/
theorem nativeMBQCInterleavedPauliHistory_transcript {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (initial : Transcript)
    (k : ℕ) (path : NativeMBQCInterleavedHistory step layout k) :
    nativeMBQCInterleavedTranscript step layout next initial k path =
      nativePacketPauliTranscript (fun j => (layout j).measuredWidth) step next initial k
        (nativeMBQCInterleavedPauliHistory step layout k path) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨past,q,raw⟩ := path
    change nativeMBQCInterleavedTranscript step layout next initial (k+1) (past,q,raw) =
      nativePacketPauliTranscript (fun j => (layout j).measuredWidth) step next initial (k+1)
        (nativeMBQCInterleavedPauliHistory step layout k past,raw,(layout k).labelWordEquiv q)
    rw [nativeMBQCInterleavedTranscript,nativePacketPauliTranscript,ih past]

/-- The original MBQC Pauli history is exactly a native prover path and
its private measured tape, including genuinely omitted prover steps. -/
def nativeMBQCOriginalProverPathEquiv {D : ℕ → Type*} (P : Prover) (start : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (k : ℕ) :
    (Path P start k × FutureUseMasks (fun j => (layout j).measuredWidth) 0 k) ≃
      NativeMBQCInterleavedHistory (fun j => nativePacketProverStep P (start+j)) layout k :=
  (nativePacketProverPauliPathEquiv P (fun j => (layout j).measuredWidth) start k).trans
    (nativeMBQCInterleavedPauliHistory (fun j => nativePacketProverStep P (start+j)) layout k).symm

/-- Every chart-free MBQC history replays the exact original submitted
messages and complete raw replies on its physical prover path. -/
theorem nativeMBQCOriginalProverPathEquiv_transcript {D : ℕ → Type*} (P : Prover) (start : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (initial : Transcript)
    (k : ℕ) (raw : Path P start k) (q : FutureUseMasks (fun j => (layout j).measuredWidth) 0 k) :
    nativeMBQCInterleavedTranscript (fun j => nativePacketProverStep P (start+j)) layout next initial k
      (nativeMBQCOriginalProverPathEquiv P start layout k (raw,q)) =
      initial ++ (adaptiveRecords P next start k raw initial).map Prod.snd := by
  rw [nativeMBQCInterleavedPauliHistory_transcript]
  rw [nativeMBQCOriginalProverPathEquiv,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact nativePacketProverPauliPathEquiv_transcript P (fun j => (layout j).measuredWidth) start k next initial raw q

/-- Native MBQC can use the original optional step with its unique empty
report. The same accepted-output formula covers submitted measurements,
unmeasured replies and omitted prover rounds. -/
theorem nativeMBQCOriginalRawCore {O : Type*} [DecidableEq O] (P : Prover) (start rounds : ℕ)
    (history : Transcript) (send : Transcript → Str) (finish : Transcript → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let s := nativePacketProverStep P start
    let msg := send history
    nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
      ∑ a : Qubits s.outW.length, let A := answerOperator s msg a
        nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o := by
  intro s msg
  classical
  let Goal (t : RoundStep P.n) : Prop :=
    nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
      ∑ a : Qubits t.outW.length, let A := answerOperator t msg a
        nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o
  change Goal s
  cases h : P.steps[start]? with
  | some step =>
    have hStep : s = step := by simp [s,nativePacketProverStep,h]
    have hh : Goal step := nativeAcceptedOutput_measuredRawCore P send finish start rounds history step h ρ o
    exact hStep.symm ▸ hh
  | none =>
    let idle : RoundStep P.n := ⟨[],[],[]⟩
    have hIdle : s = idle := by simp [s,nativePacketProverStep,h,idle]
    refine hIdle.symm ▸ (show Goal idle from ?_)
    unfold Goal
    have hIdentity (a : Qubits idle.outW.length) : answerOperator idle msg a = 1 := by
      apply Matrix.mulVec_injective
      funext ψ
      rw [answerOperator_apply,Matrix.one_mulVec]
      funext y
      simp [idle,project,loadX,runLayered,xmask]
    have hWord (a : Qubits idle.outW.length) : List.ofFn a = [] := List.ofFn_zero
    let _ : Unique (Qubits idle.outW.length) := inferInstanceAs (Unique (Fin 0 → Bool))
    simp only [hIdentity,hWord,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,Fintype.sum_unique]
    change (adaptiveEffect P send (fun z => decide (finish z = some o)) start (rounds+1) history * ρ).trace = _
    rw [adaptiveEffect,h]
    rfl

end QSampVerif.NativeFixedTranscript
