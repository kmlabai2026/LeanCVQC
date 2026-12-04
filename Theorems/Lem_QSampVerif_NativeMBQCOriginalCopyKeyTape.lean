import Theorems.Lem_QSampVerif_NativeMBQCOriginalKeyCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalKeyCut

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200

namespace QSampVerif

open MBQCPadWord
open scoped Classical

private abbrev W := Fin 1 → ZMod 2
private abbrev At (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev Keys (rows cols k : ℕ) := At rows cols k → Key

/-- The original private mask and projected raw bit exist exactly at
the actual original measured horizontal turns. -/
def mbqcOriginalCopyOpening (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => Bool × Bool
  | _ => Unit

/-- The three private refinement coordinates are ordered at exactly
the same original graph turns and leave every unmeasured turn raw-only. -/
def mbqcOriginalCopyRefinement (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => ZMod 8 × (W × W) × W
  | _ => Unit

private def lastColumnKeep {rows cols k : ℕ}
    (h : (brickworkEdges rows cols)[k]? = none) : Keys rows cols k ≃ Keys rows cols (k+1) :=
  have hk := List.getElem?_eq_none_iff.mp h
  have hEq : (brickworkEdges rows cols).take k = (brickworkEdges rows cols).take (k+1) :=
    (List.take_of_length_le hk).trans (List.take_of_length_le (hk.trans (Nat.le_succ k))).symm
  Equiv.cast (congrArg (fun t => MBQCOriginalLiveVertex rows cols t → Key) hEq)

/-- The actual original live key update at a graph turn, including
the matched horizontal opening and unmeasured vertical rekey. -/
noncomputable def mbqcOriginalCopyKeyStep (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ) :
    (Keys rows cols k × mbqcOriginalCopyOpening rows cols k) ≃
      Keys rows cols (k+1) × mbqcOriginalCopyRefinement rows cols k := by
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    simpa only [mbqcOriginalCopyOpening,mbqcOriginalCopyRefinement,h] using mbqcOriginalHorizontalKeyCut h (mode r c)
  | some (.vertical r c) =>
    simpa only [mbqcOriginalCopyOpening,mbqcOriginalCopyRefinement,h] using
      (mbqcOriginalVerticalKeyCut h).prodCongr (Equiv.refl Unit)
  | none =>
    simpa only [mbqcOriginalCopyOpening,mbqcOriginalCopyRefinement,h] using
      (lastColumnKeep h).prodCongr (Equiv.refl Unit)

private def swapLast {A B C : Type*} : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl A).prodCongr (Equiv.prodComm B C)).trans (Equiv.prodAssoc _ _ _).symm)

private def emptyTable {A B : Fin 0 → Type*} : (∀ i, A i) ≃ ∀ i, B i where
  toFun _ i := i.elim0
  invFun _ i := i.elim0
  left_inv _ := funext fun i => i.elim0
  right_inv _ := funext fun i => i.elim0

/-- The complete original graph key tape is an exact finite coordinate
change from all initial pads and horizontal openings to all surviving
live pads and the original chronological refinements. -/
noncomputable def mbqcOriginalCopyKeyTape (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) :
    (k : ℕ) → (Keys rows cols 0 × (∀ i : Fin k, mbqcOriginalCopyOpening rows cols i.val)) ≃
      Keys rows cols k × (∀ i : Fin k, mbqcOriginalCopyRefinement rows cols i.val)
  | 0 => (Equiv.refl _).prodCongr emptyTable
  | k+1 =>
    let openLast := (Fin.snocEquiv (fun i : Fin (k+1) => mbqcOriginalCopyOpening rows cols i.val)).symm
    let refineLast := Fin.snocEquiv (fun i : Fin (k+1) => mbqcOriginalCopyRefinement rows cols i.val)
    let prior := mbqcOriginalCopyKeyTape rows cols mode k
    let current := mbqcOriginalCopyKeyStep rows cols mode k
    ((((Equiv.refl _).prodCongr openLast).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (swapLast.trans (prior.prodCongr (Equiv.refl _))))).trans
      (swapLast.trans (current.prodCongr (Equiv.refl _)))).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr refineLast))

/-- Appending a chronological original opening appends exactly its
refinement to the existing original record and updates only its next
live pad table. -/
theorem mbqcOriginalCopyKeyTape_succ (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ)
    (key : Keys rows cols 0) (op : ∀ i : Fin (k+1), mbqcOriginalCopyOpening rows cols i.val) :
    let previous := mbqcOriginalCopyKeyTape rows cols mode k (key,Fin.init op)
    let current := mbqcOriginalCopyKeyStep rows cols mode k (previous.1,op (Fin.last k))
    mbqcOriginalCopyKeyTape rows cols mode (k+1) (key,op) =
      (current.1,Fin.snoc previous.2 current.2) := rfl

end QSampVerif
