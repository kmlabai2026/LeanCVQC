import Theorems.Lem_QSampVerif_NativeFourOriginalLiveReference

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Copies (n : ℕ) := Fin 4 → Word n

/-- The physical Four chronology carries one residual operator on the
current live words. Jobs may use different word widths. The entire
native prover reply is part of the history; the Pauli label is private. -/
noncomputable def nativeFourLiveHistoryOperator {ambient rounds : ℕ} {L B : ℕ → Type*} {S : Type*}
    [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [Fintype S] [DecidableEq S]
    (n : ℕ → ℕ) (step : ℕ → RoundStep ambient)
    (before : ∀ k, k < rounds → L k ≃ Copies (n k) × B k)
    (after : ∀ k, k < rounds → L (k+1) ≃ Word (n k) × B k)
    (pattern : ∀ k, Fin (n k) → Bool) (bad : ℕ → Transcript → Fin 4 → Bool)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (3*n k))
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (L 0 × S) ℂ) :
    (k : ℕ) → k ≤ rounds → NativePacketPauliHistory (fun j => 3*n j) step k →
      Matrix (Qubits ambient) (L k × S) ℂ
  | 0,_,_ => G
  | k+1,hk,(old,raw,q) =>
    let h := Nat.lt_of_succ_le hk
    let tr := nativePacketPauliTranscript (fun j => 3*n j) step next initial k old
    let prior := nativeFourLiveHistoryOperator n step before after pattern bad select next initial G k
      (Nat.le_of_lt h) old
    nativeFourLiveResponse (before k h) (after k h) (pattern k) (step k) (select k tr) (next tr)
      prior (bad k tr) raw q

/-- Simultaneous budget for every original Four prefix, with one
unchanged reference and no workspace-size constraint on the prover. -/
theorem nativeFourLiveHistory_reference {ambient rounds : ℕ} {L B : ℕ → Type*} {S : Type*}
    [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    [Fintype S] [DecidableEq S]
    (n : ℕ → ℕ) (step : ℕ → RoundStep ambient)
    (before : ∀ k, k < rounds → L k ≃ Copies (n k) × B k)
    (after : ∀ k, k < rounds → L (k+1) ≃ Word (n k) × B k)
    (pattern : ∀ k, Fin (n k) → Bool) (bad : ℕ → Transcript → Fin 4 → Bool)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → Word (3*n k))
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (L 0 × S) ℂ)
    (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ rounds) :
    (∑ h : NativePacketPauliHistory (fun j => 3*n j) step k, refMass (liveReference (L k) Ω)
      (nativeFourLiveHistoryOperator n step before after pattern bad select next initial G k hk h)) =
      refMass (liveReference (L 0) Ω) G := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (liveReference (L 0) Ω) G) = _
    simp
  | succ k ih =>
    let w := fun j => 3*n j
    let hNext := Nat.lt_of_succ_le hk
    let F := nativeFourLiveHistoryOperator n step before after pattern bad select next initial G
    rw [← ih (Nat.le_of_lt hNext)]
    change (∑ h : NativePacketPauliHistory w step k × (Qubits (step k).outW.length × Key (3*n k)),
      refMass (liveReference (L (k+1)) Ω) (F (k+1) hk h)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro past _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript w step next initial k past
    let K := F k (Nat.le_of_lt hNext) past
    have h := nativeFourLiveResponse_reference (before k hNext) (after k hNext) (pattern k)
      (step k) (select k tr) (next tr) K (bad k tr) Ω
    simpa only [F,nativeFourLiveHistoryOperator,w,tr,K] using h

end QSampVerif.Distillation
