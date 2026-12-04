import Theorems.Lem_QSampVerif_NativePacketPauliRefinement
import Theorems.Lem_QSampVerif_NativeTerminalPauliDiagonal

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms Distillation CCZInjection
open scoped Matrix Classical

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

/-- A measurement chart records each measured register in its chronological
position and keeps the entire surviving reference. -/
abbrev TerminalReadWords (D : ℕ → Type) (k : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => D k × TerminalReadWords D (k+1) h

/-- A sequence of one-packet measurements splits the initial basis
into its successive measured words and its final reference basis. -/
def terminalReadBasis {m : ℕ → ℕ} {C : ℕ → Type*}
    (k : ℕ) : (h : ℕ) →
    (∀ j, k ≤ j → j < k+h → C j ≃ Word m j × C (j+1)) →
      C k ≃ TerminalReadWords (Word m) k h × C (physicalReadPathEnd k h)
  | 0,_ => {
      toFun := fun x => ((),x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨(),_⟩ => rfl }
  | h+1,chart => (chart k le_rfl (by omega)).trans
      (((Equiv.refl _).prodCongr (terminalReadBasis (k+1) h
        (fun j hj hj' => chart j (by omega) (by omega)))).trans (Equiv.prodAssoc _ _ _).symm)

/-- Reindex the chronological tree of words by finite round positions. -/
def terminalReadWordsEquiv (D : ℕ → Type) (k : ℕ) :
    (h : ℕ) → (∀ i : Fin h, D (k+i)) ≃ TerminalReadWords D k h
  | 0 => {
      toFun := fun _ => ()
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := by intro x; cases x; rfl }
  | h+1 =>
    let split := (Fin.consEquiv (fun i : Fin (h+1) => D (k+i))).symm
    let align := Equiv.piCongrRight (fun i : Fin h =>
      Equiv.cast (congrArg D (show k+(i.succ : ℕ) = k+1+(i : ℕ) by simp only [Fin.val_succ]; omega)))
    split.trans ((Equiv.refl (D k)).prodCongr (align.trans (terminalReadWordsEquiv D (k+1) h)))

/-- Put the hidden decoded terminal words in the same time order as the
fixed Pauli history. The shift is on the physical packet of that round. -/
def terminalReadShifted {m : ℕ → ℕ} (raw : ∀ k, Word m k)
    (accept : ∀ k, Word m k → Finset (Word m k)) (k : ℕ) :
    (h : ℕ) → FutureUseMasks m k h → FutureUseOutcomes m raw accept k h → TerminalReadWords (Word m) k h
  | 0,_,_ => ()
  | h+1,q,y => ((y.1 : Word m k)+q.1.1,terminalReadShifted raw accept (k+1) h q.2 y.2)

/-- The terminal value of each accepted row has the original
strict acceptance condition at its absolute chronological round. -/
def terminalReadOutcomesEquiv {m : ℕ → ℕ} (raw : ∀ k, Word m k)
    (accept : ∀ k, Word m k → Finset (Word m k)) (k : ℕ) :
    (h : ℕ) →
      (∀ i : Fin h, ↥(accept (k+i) (raw (k+i)))) ≃ FutureUseOutcomes m raw accept k h
  | 0 => {
      toFun := fun _ => ()
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := by intro x; cases x; rfl }
  | h+1 =>
    let split := (Fin.consEquiv (fun i : Fin (h+1) => ↥(accept (k+i) (raw (k+i))))).symm
    let align := Equiv.piCongrRight (fun i : Fin h =>
      Equiv.cast (congrArg (fun j => ↥(accept j (raw j)))
        (show k+(i.succ : ℕ) = k+1+(i : ℕ) by simp only [Fin.val_succ]; omega)))
    split.trans ((Equiv.refl _).prodCongr (align.trans (terminalReadOutcomesEquiv raw accept (k+1) h)))

private theorem terminalReadShift_cast {m : ℕ → ℕ} (raw : ∀ k, Word m k)
    (accept : ∀ k, Word m k → Finset (Word m k))
    {a b : ℕ} (e : a = b) (q : Word m a × Word m a) (y : ↥(accept a (raw a))) :
    (Equiv.cast (congrArg (Word m) e)) ((y : Word m a)+q.1) =
      ((Equiv.cast (congrArg (fun j => ↥(accept j (raw j))) e)) y : Word m b) +
        ((Equiv.cast (congrArg (fun j => Word m j × Word m j) e)) q).1 := by
  cases e
  rfl

/-- Forgetting the acceptance subtypes gives the pointwise physical
shift at every original round, with the variable word widths intact. -/
theorem terminalReadShifted_table {m : ℕ → ℕ} (raw : ∀ k, Word m k)
    (accept : ∀ k, Word m k → Finset (Word m k)) (k h : ℕ)
    (q : ∀ i : Fin h, Word m (k+i) × Word m (k+i))
    (y : ∀ i : Fin h, ↥(accept (k+i) (raw (k+i)))) :
    terminalReadShifted raw accept k h (futureUseMasksEquiv m k h q) (terminalReadOutcomesEquiv raw accept k h y) =
      terminalReadWordsEquiv (Word m) k h (fun i => (y i : Word m (k+i))+(q i).1) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = k+1+(i : ℕ) := by simp only [Fin.val_succ]; omega
    let q' (i : Fin h) := (Equiv.cast (congrArg (fun j => Word m j × Word m j) (e i))) (q i.succ)
    let y' (i : Fin h) := (Equiv.cast (congrArg (fun j => ↥(accept j (raw j))) (e i))) (y i.succ)
    let w' (i : Fin h) := (Equiv.cast (congrArg (Word m) (e i))) ((y i.succ : Word m (k+i.succ))+(q i.succ).1)
    change ((y 0).val+(q 0).1,
      terminalReadShifted raw accept (k+1) h (futureUseMasksEquiv m (k+1) h q') (terminalReadOutcomesEquiv raw accept (k+1) h y')) =
      ((y 0).val+(q 0).1,terminalReadWordsEquiv (Word m) (k+1) h w')
    rw [ih]
    exact congrArg (fun f => ((y 0).val+(q 0).1,terminalReadWordsEquiv (Word m) (k+1) h f))
      (funext fun i => (terminalReadShift_cast raw accept (e i) (q i.succ) (y i.succ)).symm)

/-- For terminal cuts, the clear part of a chronological fixed Pauli
path is the joint coordinate slice. The original response operator is
absent from this identity and can be left unchanged on every branch. -/
theorem loadedSuffixPlain_terminalReadBasis {m : ℕ → ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (raw : ∀ k, Word m k) (accept : ∀ k, Word m k → Finset (Word m k))
    (k h : ℕ) (chart : ∀ j, k ≤ j → j < k+h → C j ≃ Word m j × C (j+1))
    (hU : ∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (ψ : C j → ℂ), U j *ᵥ ψ = ψ ∘ (chart j h₁ h₂).symm)
    (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h) (ψ : C k → ℂ) :
    loadedSuffixPlain m C U raw accept k h q y ψ =
      fun r => ψ ((terminalReadBasis k h chart).symm (terminalReadShifted raw accept k h q y,r)) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let tailChart j (hj : k+1 ≤ j) (hj' : j < k+1+h) := chart j (by omega) (by omega)
    have hTail j (hj : k+1 ≤ j) (hj' : j < k+1+h) (u : C j → ℂ) :
        U j *ᵥ u = u ∘ (tailChart j hj hj').symm := hU j (by omega) (by omega) u
    rw [loadedSuffixPlain,ih (k+1) tailChart hTail,hU k le_rfl (by omega)]
    funext r
    rw [nativeMeasuredWordSlice_mulVec]
    rfl

private theorem terminalReadWord_cast {m : ℕ → ℕ} (word : ∀ j, Word m j)
    {j k : ℕ} (e : j = k) : (Equiv.cast (congrArg (Word m) e)) (word j) = word k := by
  cases e
  rfl

/-- Splitting an entire terminal basis records the chronological packet
words and the last element of the same basis trajectory. -/
theorem terminalReadBasis_of_trajectory {m : ℕ → ℕ} {C : ℕ → Type*}
    (word : ∀ j, Word m j) (x : ∀ j, C j)
    (k h : ℕ) (chart : ∀ j, k ≤ j → j < k+h → C j ≃ Word m j × C (j+1))
    (hStep : ∀ j (hj : k ≤ j) (hj' : j < k+h), chart j hj hj' (x j) = (word j,x (j+1))) :
    terminalReadBasis k h chart (x k) =
      (terminalReadWordsEquiv (Word m) k h (fun i => word (k+i.val)),x (physicalReadPathEnd k h)) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let tailChart j (hj : k+1 ≤ j) (hj' : j < k+1+h) := chart j (by omega) (by omega)
    have hTail j (hj : k+1 ≤ j) (hj' : j < k+1+h) : tailChart j hj hj' (x j) = (word j,x (j+1)) :=
      hStep j (by omega) (by omega)
    let e (i : Fin h) : k+(i.succ : ℕ) = k+1+i.val := by simp only [Fin.val_succ]; omega
    let tail (i : Fin h) := (Equiv.cast (congrArg (Word m) (e i))) (word (k+i.succ.val))
    have hWords : tail = fun i : Fin h => word (k+1+i.val) := funext fun i => terminalReadWord_cast word (e i)
    change (let a := chart k le_rfl (by omega) (x k)
      let b := terminalReadBasis (k+1) h tailChart a.2
      ((a.1,b.1),b.2)) =
      ((word k,terminalReadWordsEquiv (Word m) (k+1) h tail),x (physicalReadPathEnd (k+1) h))
    rw [hStep k le_rfl (by omega),hWords]
    exact congrArg (fun p => ((word k,p.1),p.2)) (ih (k+1) tailChart hTail)


end QSampVerif.NativeFixedTranscript
