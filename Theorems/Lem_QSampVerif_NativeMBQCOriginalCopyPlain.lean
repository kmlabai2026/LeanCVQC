import Theorems.Lem_QSampVerif_NativeMBQCOriginalDeferredPads
import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearRows

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

private theorem width_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyMeasuredWidth rows cols k = 1 := by
  simp only [mbqcOriginalCopyMeasuredWidth,h]

private def horizontalWord {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : W rows cols k ≃ NativeMeasuredWord 1 :=
  Equiv.cast (congrArg NativeMeasuredWord (width_horizontal h))

/-- The exact prescribed plaintext step on the original live chart.
A horizontal gate consumes the actual private clear row and a chosen
formal measured Pauli. A vertical gate updates the clear column and
preserves the original coordinate table. -/
noncomputable def mbqcOriginalCopyPlainAdvance (rows cols : ℕ) (S : Type*) [Fintype S] [DecidableEq S]
    (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ) (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    MBQCOriginalCopyBasis rows cols S (k+1) → ℂ :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let eIn := mbqcOriginalHorizontalInputChart h S
    let eOut := mbqcOriginalHorizontalOutputChart h S
    let word := horizontalWord h
    nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ eIn.symm) (word q.1,word q.2) (word d) ∘ eOut
  | some (.vertical _ _) =>
    (mbqcOriginalVerticalPlacedUndo h S *ᵥ ψ) ∘ mbqcOriginalCopyVerticalEquiv S h
  | none =>
    have hLe := List.getElem?_eq_none_iff.mp h
    have he : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k :=
      (List.take_of_length_le (hLe.trans (Nat.le_succ k))).trans (List.take_of_length_le hLe).symm
    ψ ∘ Equiv.cast (congrArg (fun p => (MBQCOriginalLiveVertex rows cols p → Bool) × S) he)

/-- A checked original graph turn keeps exactly its legal private clear
words in the chronological native Pauli expansion. -/
noncomputable def mbqcOriginalCopyAccept (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ) :
    Finset (W rows cols k) :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    Finset.univ.filter fun d => nativeMBQCOriginalHorizontalPass (mode r c) (horizontalWord h d)
  | some (.vertical _ _) => Finset.univ
  | none => Finset.univ

/-- The public message in a reindexed original graph history is the
published angle at the horizontal clock and the original empty
instruction at a vertical clock. -/
def mbqcOriginalCopyPublicMessage (rows cols : ℕ) (angles : ∀ k, mbqcOriginalCopyPublicAngle rows cols k)
    (k : ℕ) : Str :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) =>
    let e : mbqcOriginalCopyPublicAngle rows cols k = ZMod 8 := by
      simp only [mbqcOriginalCopyPublicAngle,h]
    List.ofFn (phaseBits (cast e (angles k)))
  | _ => []

end QSampVerif
