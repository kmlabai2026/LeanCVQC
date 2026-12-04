import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyKeyTape
import Theorems.Lem_QSampVerif_NativePacketMaskSplit

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection MBQCPadWord
open scoped Classical

private abbrev Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key

/-- The actual original MBQC native measured width is one only at a
horizontal graph edge. Vertical responses have their entire raw word
but consume no analytical plaintext coordinate. -/
def mbqcOriginalCopyMeasuredWidth (rows cols k : ℕ) : ℕ :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => 1
  | _ => 0

/-- The public angle occurs at the actual horizontal clocks. The
original vertical evaluation is a fixed public instruction. -/
def mbqcOriginalCopyPublicAngle (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => ZMod 8
  | _ => Unit

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev Pad (rows cols k : ℕ) := W rows cols k × W rows cols k

/-- The original horizontal cut measures exactly the one-bit graph word. -/
def mbqcOriginalCopyHorizontalWord {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : W rows cols k ≃ NativeMeasuredWord 1 :=
  Equiv.cast (congrArg NativeMeasuredWord (show mbqcOriginalCopyMeasuredWidth rows cols k = 1 by
    simp only [mbqcOriginalCopyMeasuredWidth,h]))

private theorem emptyWord_eq (a : NativeMeasuredWord 0) : (Fin.elim0 : NativeMeasuredWord 0) = a :=
  funext (fun i => i.elim0)

private def blankRoundEquiv : Unit ≃ Unit × (NativeMeasuredWord 0 × NativeMeasuredWord 0) × NativeMeasuredWord 0 where
  toFun _ := ((),(Fin.elim0,Fin.elim0),Fin.elim0)
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro ⟨u,⟨a,b⟩,c⟩
    cases u
    exact Prod.ext rfl (Prod.ext (Prod.ext (emptyWord_eq a) (emptyWord_eq b)) (emptyWord_eq c))

/-- The exact original refinement at a graph position separates its
public instruction, consumed mask and decoded plaintext word. -/
def mbqcOriginalCopyRefinementSplit (rows cols k : ℕ) :
    mbqcOriginalCopyRefinement rows cols k ≃
      mbqcOriginalCopyPublicAngle rows cols k × Pad rows cols k × W rows cols k := by
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) =>
    simp only [mbqcOriginalCopyRefinement,mbqcOriginalCopyPublicAngle,Pad,W,mbqcOriginalCopyMeasuredWidth,h]
    exact Equiv.refl _
  | some (.vertical _ _) =>
    simp only [mbqcOriginalCopyRefinement,mbqcOriginalCopyPublicAngle,Pad,W,mbqcOriginalCopyMeasuredWidth,h]
    exact blankRoundEquiv
  | none =>
    simp only [mbqcOriginalCopyRefinement,mbqcOriginalCopyPublicAngle,Pad,W,mbqcOriginalCopyMeasuredWidth,h]
    exact blankRoundEquiv

/-- The original clock at the selected position gets exactly the
original clipped raw bit, or the unique empty plaintext coordinate
at an unmeasured position. -/
def mbqcOriginalCopyProjectedRaw {n : ℕ} (rows cols cap k : ℕ) (s : RoundStep n) (a : Qubits s.outW.length) :
    W rows cols k := by
  change NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    rw [show mbqcOriginalCopyMeasuredWidth rows cols k = 1 by simp [mbqcOriginalCopyMeasuredWidth,h]]
    exact nativeMBQCDirectClippedWord cap a
  | some (.vertical r c) =>
    rw [show mbqcOriginalCopyMeasuredWidth rows cols k = 0 by simp [mbqcOriginalCopyMeasuredWidth,h]]
    exact 0
  | none =>
    rw [show mbqcOriginalCopyMeasuredWidth rows cols k = 0 by simp [mbqcOriginalCopyMeasuredWidth,h]]
    exact 0

/-- The inverse of the literal one-turn rekey supplies its old live
pads and original private opening from the public instruction and
the next live pads. -/
noncomputable def mbqcOriginalCopyInverseKeyStep (rows cols : ℕ)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ)
    (angle : mbqcOriginalCopyPublicAngle rows cols k) (pad : Pad rows cols k) (word : W rows cols k)
    (next : Keys rows cols (k+1)) :
    Keys rows cols k × mbqcOriginalCopyOpening rows cols k :=
  (mbqcOriginalCopyKeyStep rows cols mode k).symm
    (next,(mbqcOriginalCopyRefinementSplit rows cols k).symm (angle,pad,word))

/-- Reconstruct the native pad table backward along the fixed original
raw path. At each measured cut the corresponding decoded word is
exactly the clipped raw word shifted by the consumed measured pad. -/
noncomputable def mbqcOriginalCopyDeferredKeys {n : ℕ}
    (rows cols cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (angle : ∀ k, mbqcOriginalCopyPublicAngle rows cols k) (finish : ∀ k, Keys rows cols k) :
    (k h : ℕ) → FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h → Keys rows cols k
  | k,0,_ => finish k
  | k,h+1,(pad,tail) =>
    let survivor := mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angle finish (k+1) h tail
    (mbqcOriginalCopyInverseKeyStep rows cols mode k (angle k) pad
      (mbqcOriginalCopyProjectedRaw rows cols cap k (step k) (raw k)+pad.1) survivor).1

end QSampVerif
