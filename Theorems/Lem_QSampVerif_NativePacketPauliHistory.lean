import Theorems.Lem_QSampVerif_NativePacketMeasuredPauli
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7100

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

/-- Rewriting the output basis by an equivalence preserves the carried
ciphertext trace mass. -/
theorem nativePacket_refMass_reindex_rows {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (K : Matrix B A ℂ) (Ω : Matrix A A ℂ) (e : C ≃ B) : refMass Ω (K.submatrix e id) = refMass Ω K := by
  unfold refMass
  have h : K.submatrix e id * Ω * (K.submatrix e id)ᴴ = (K * Ω * Kᴴ).submatrix e e := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  rw [h]
  congr 1
  exact e.sum_comp (fun p => (K * Ω * Kᴴ) p p)

/-- The ciphertext reference for a consumed arbitrary-width packet and
its surviving plaintext chart. -/
noncomputable def nativePacketInitialReference {C D : Type*} {width : ℕ}
    (plain : NativeMeasuredWord width × C ≃ D) (Ω : Matrix C C ℂ) : Matrix D D ℂ :=
  ((((Fintype.card (NativeMeasuredWord width) : ℂ)⁻¹) • (1 : Matrix (NativeMeasuredWord width) (NativeMeasuredWord width) ℂ)) ⊗ₖ Ω).submatrix
    plain.symm plain.symm

/-- One actual packet Pauli step retaining the native prover basis and
using the original plaintext chart to identify the consumed coordinates. -/
noncomputable def nativePacketPauliPhysicalRawBranch {n width : ℕ} {A C D : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n) (plain : NativeMeasuredWord width × C ≃ D)
    (K : Matrix (Qubits n) D ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (Qubits n) C ℂ :=
  nativePacketPauliCarriedRawBranch s select msg physical (K.submatrix physical plain) raw q

/-- The Pauli coefficients of the actual raw reply retain exactly the
previous reference, even when the physical and plaintext charts differ. -/
theorem nativePacketPauliPhysicalRawBranch_reference {n width : ℕ} {A C D : Type*}
    [Fintype A] [Fintype C] [Fintype D] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (physical : NativeMeasuredWord width × A ≃ Qubits n) (plain : NativeMeasuredWord width × C ≃ D)
    (K : Matrix (Qubits n) D ℂ) (Ω : Matrix C C ℂ) :
    (∑ raw : Qubits s.outW.length, ∑ q : NativeMeasuredWord width × NativeMeasuredWord width,
      refMass Ω (nativePacketPauliPhysicalRawBranch s select msg physical plain K raw q)) =
    refMass (nativePacketInitialReference plain Ω) K := by
  unfold nativePacketPauliPhysicalRawBranch
  rw [nativePacketPauliCarriedRawBranch_reference]
  let Ω₀ := (((Fintype.card (NativeMeasuredWord width) : ℂ)⁻¹) • (1 : Matrix (NativeMeasuredWord width) (NativeMeasuredWord width) ℂ)) ⊗ₖ Ω
  change refMass Ω₀ ((K.submatrix id plain).submatrix physical id) = _
  rw [nativePacket_refMass_reindex_rows,refMass_reindex_columns]
  rfl

/-- Each original round can consume a different width, retaining its
exact original reply and an internal Pauli label of that width. -/
abbrev NativePacketPauliHistory {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n) : ℕ → Type
  | 0 => Unit
  | k+1 => NativePacketPauliHistory width step k ×
    (Qubits (step k).outW.length × (NativeMeasuredWord (width k) × NativeMeasuredWord (width k)))

noncomputable instance nativePacketPauliHistoryFintype {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n) :
    (k : ℕ) → Fintype (NativePacketPauliHistory width step k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd (NativePacketPauliHistory width step k)
      (Qubits (step k).outW.length × (NativeMeasuredWord (width k) × NativeMeasuredWord (width k)))
      (nativePacketPauliHistoryFintype width step k) inferInstance

/-- Read the same complete native history as an indexed tape. The
widths of raw replies and Pauli labels follow the original clock. -/
def nativePacketPauliHistoryTapeEquiv {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n) :
    (k : ℕ) → NativePacketPauliHistory width step k ≃
      (∀ i : Fin k, Qubits (step i.val).outW.length × (NativeMeasuredWord (width i.val) × NativeMeasuredWord (width i.val)))
  | 0 => { toFun := fun _ i => Fin.elim0 i
           invFun := fun _ => ()
           left_inv := fun _ => rfl
           right_inv := fun _ => funext (fun i => Fin.elim0 i) }
  | k+1 =>
    let A := fun i : Fin (k+1) => Qubits (step i.val).outW.length ×
      (NativeMeasuredWord (width i.val) × NativeMeasuredWord (width i.val))
    ((nativePacketPauliHistoryTapeEquiv width step k).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodComm (∀ i : Fin k, A i.castSucc) (A (Fin.last k))).trans (Fin.snocEquiv A))

theorem nativePacketPauliHistoryTapeEquiv_prefix {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (k : ℕ) (prev : NativePacketPauliHistory width step k) (raw : Qubits (step k).outW.length)
    (q : NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) (i : Fin k) :
    nativePacketPauliHistoryTapeEquiv width step (k+1) (prev,raw,q) i.castSucc =
      nativePacketPauliHistoryTapeEquiv width step k prev i := by
  change Fin.snoc (α := fun j : Fin (k+1) => Qubits (step j.val).outW.length ×
    (NativeMeasuredWord (width j.val) × NativeMeasuredWord (width j.val)))
    (nativePacketPauliHistoryTapeEquiv width step k prev) (raw,q) i.castSucc = _
  exact Fin.snoc_castSucc _ _ _

theorem nativePacketPauliHistoryTapeEquiv_last {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (k : ℕ) (prev : NativePacketPauliHistory width step k) (raw : Qubits (step k).outW.length)
    (q : NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) :
    nativePacketPauliHistoryTapeEquiv width step (k+1) (prev,raw,q) (Fin.last k) = (raw,q) := by
  change Fin.snoc (α := fun j : Fin (k+1) => Qubits (step j.val).outW.length ×
    (NativeMeasuredWord (width j.val) × NativeMeasuredWord (width j.val)))
    (nativePacketPauliHistoryTapeEquiv width step k prev) (raw,q) (Fin.last k) = _
  exact Fin.snoc_last _ _

/-- The nested native history formed by the rows in their original order. -/
def nativePacketPauliHistoryFromRows {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (raw : ∀ k, Qubits (step k).outW.length) (q : ∀ k, NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) :
    (k : ℕ) → NativePacketPauliHistory width step k
  | 0 => ()
  | k+1 => (nativePacketPauliHistoryFromRows width step raw q k,raw k,q k)

theorem nativePacketPauliHistoryTapeEquiv_fromRows {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (raw : ∀ k, Qubits (step k).outW.length) (q : ∀ k, NativeMeasuredWord (width k) × NativeMeasuredWord (width k))
    (k : ℕ) (i : Fin k) :
    nativePacketPauliHistoryTapeEquiv width step k (nativePacketPauliHistoryFromRows width step raw q k) i =
      (raw i.val,q i.val) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [nativePacketPauliHistoryFromRows]
    apply Fin.lastCases (motive := fun i => nativePacketPauliHistoryTapeEquiv width step (k+1)
      (nativePacketPauliHistoryFromRows width step raw q k,raw k,q k) i = (raw i.val,q i.val)) _ _ i
    · exact nativePacketPauliHistoryTapeEquiv_last width step k _ _ _
    · intro i'
      exact (nativePacketPauliHistoryTapeEquiv_prefix width step k _ _ _ i').trans (ih i')

/-- Follow the original adaptive classical policy on complete raw
reports. The internal Pauli label is never part of the transcript. -/
def nativePacketPauliTranscript {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) :
    (k : ℕ) → NativePacketPauliHistory width step k → Transcript
  | 0, _ => initial
  | k+1, (old,raw,_q) =>
    let tr := nativePacketPauliTranscript width step next initial k old
    tr ++ [(next tr,List.ofFn raw)]

/-- The adaptive verifier history determined by the literal raw reply
tape. The analytical Pauli labels never enter the transcript. -/
def nativePacketTranscriptFromRows {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (raw : ∀ k, Qubits (step k).outW.length) : ℕ → Transcript
  | 0 => initial
  | k+1 =>
    let tr := nativePacketTranscriptFromRows step next initial raw k
    tr ++ [(next tr,List.ofFn (raw k))]

theorem nativePacketTranscriptFromRows_length {n : ℕ} (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length) (k : ℕ) :
    (nativePacketTranscriptFromRows step next initial raw k).length = initial.length+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nativePacketTranscriptFromRows,List.length_append,ih,List.length_singleton,Nat.add_assoc]

/-- The snoc history and its chronological raw table replay the same
original verifier messages. -/
theorem nativePacketTranscriptFromRows_foldl {n : ℕ} (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length) (k : ℕ) :
    nativePacketTranscriptFromRows step next initial raw k =
      (List.ofFn (fun i : Fin k => List.ofFn (raw i.val))).foldl (fun tr r => tr ++ [(next tr,r)]) initial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nativePacketTranscriptFromRows,ih,List.ofFn_succ_last,List.foldl_append]
    rfl

theorem nativePacketTranscriptFromRows_take {n : ℕ} (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length)
    (k h : ℕ) (hk : k ≤ h) :
    (nativePacketTranscriptFromRows step next initial raw h).take (initial.length+k) =
      nativePacketTranscriptFromRows step next initial raw k := by
  induction h with
  | zero =>
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp only [nativePacketTranscriptFromRows,Nat.add_zero,List.take_length]
  | succ h ih =>
    by_cases he : k = h+1
    · subst k
      rw [← nativePacketTranscriptFromRows_length step next initial raw (h+1),List.take_length]
    · rw [nativePacketTranscriptFromRows,List.take_append_of_le_length,ih (by omega)]
      rw [nativePacketTranscriptFromRows_length]
      exact Nat.add_le_add_left (by omega) _

theorem nativePacketPauliTranscript_fromRows {n : ℕ} (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (next : Transcript → Str) (initial : Transcript) (raw : ∀ k, Qubits (step k).outW.length)
    (q : ∀ k, NativeMeasuredWord (width k) × NativeMeasuredWord (width k)) (k : ℕ) :
    nativePacketPauliTranscript width step next initial k (nativePacketPauliHistoryFromRows width step raw q k) =
      nativePacketTranscriptFromRows step next initial raw k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nativePacketPauliHistoryFromRows,nativePacketPauliTranscript,nativePacketTranscriptFromRows,ih]

/-- Replay the sequence of literal arbitrary-prover Pauli coefficients in
chronological order, carrying the whole native ciphertext operator. -/
noncomputable def nativePacketPauliHistoryOperator {n : ℕ} {A C : ℕ → Type} [∀ k, Fintype (A k)]
    (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (width k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (width k) × A k ≃ Qubits n)
    (plain : ∀ k, NativeMeasuredWord (width k) × C (k+1) ≃ C k)
    (K : Matrix (Qubits n) (C 0) ℂ) :
    (k : ℕ) → NativePacketPauliHistory width step k → Matrix (Qubits n) (C k) ℂ
  | 0, _ => K
  | k+1, (old,raw,q) =>
    let tr := nativePacketPauliTranscript width step next initial k old
    nativePacketPauliPhysicalRawBranch (step k) (select k tr) (next tr) (physical k tr) (plain k)
      (nativePacketPauliHistoryOperator width step select next initial physical plain K k old) raw q

/-- The exact variable-width adaptive transcript and its Pauli
refinements preserve the original reference budget at every prefix. -/
theorem nativePacketPauliHistory_reference {n : ℕ} {A C : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (width : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (width k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (width k) × A k ≃ Qubits n)
    (plain : ∀ k, NativeMeasuredWord (width k) × C (k+1) ≃ C k)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hΩ : ∀ k, Ω k = nativePacketInitialReference (plain k) (Ω (k+1))) (rounds : ℕ) :
    (∑ path : NativePacketPauliHistory width step rounds, refMass (Ω rounds)
      (nativePacketPauliHistoryOperator width step select next initial physical plain K rounds path)) =
    refMass (Ω 0) K := by
  induction rounds with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) K) = _
    simp
  | succ k ih =>
    rw [← ih]
    change (∑ path : NativePacketPauliHistory width step k ×
         (Qubits (step k).outW.length × (NativeMeasuredWord (width k) × NativeMeasuredWord (width k))),
        refMass (Ω (k+1)) (nativePacketPauliHistoryOperator width step select next initial physical plain K (k+1) path)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let T := nativePacketPauliTranscript width step next initial k prev
    let prior := nativePacketPauliHistoryOperator width step select next initial physical plain K k prev
    rw [hΩ k]
    exact nativePacketPauliPhysicalRawBranch_reference (step k) (select k T) (next T) (physical k T) (plain k) prior (Ω (k+1))

end QSampVerif.NativeFixedTranscript
