import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyPlain
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyBudget
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPath

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- The exact auxiliary reference and the clear graph have the same
original horizontal and vertical positions. -/
theorem mbqcOriginalCopyReferenceWidth (rows cols : ℕ) (S : Type*) (k : ℕ) :
    (mbqcOriginalCopyReferenceLayout rows cols S k).measuredWidth =
      mbqcOriginalCopyMeasuredWidth rows cols k := by
  unfold mbqcOriginalCopyReferenceLayout mbqcOriginalCopyMeasuredWidth
  split <;> simp only [*,NativeMBQCReferenceLayout.measuredWidth]

/-- The public horizontal angle on the original graph. A vertical
operation does not read this coordinate. -/
def mbqcOriginalCopyAngleAt (rows cols : ℕ) (angles : ∀ k, mbqcOriginalCopyPublicAngle rows cols k) (k : ℕ) :
    ZMod 8 :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) =>
    let e : mbqcOriginalCopyPublicAngle rows cols k = ZMod 8 := by
      simp only [mbqcOriginalCopyPublicAngle,h]
    cast e (angles k)
  | _ => 0

/-- The common ciphertext after one actual original full raw reply is
its physical arbitrary-prover coefficient composed with the published
inverse, on the exact chronological physical chart. -/
noncomputable def mbqcOriginalCopyCipherAdvance {n : ℕ} (rows cols : ℕ) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (angles : ∀ k, mbqcOriginalCopyPublicAngle rows cols k) (k : ℕ)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (q : W rows cols k × W rows cols k) :
    Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S (k+1)) ℂ :=
  let L := mbqcOriginalCopyReferenceLayout rows cols S k
  let eq : mbqcOriginalCopyMeasuredWidth rows cols k = L.measuredWidth := (mbqcOriginalCopyReferenceWidth rows cols S k).symm
  let reindex := Equiv.cast (congrArg (fun m => NativeMeasuredWord m × NativeMeasuredWord m) eq)
  let U := mbqcOriginalCopyPlacedUndo rows cols S (mbqcOriginalCopyAngleAt rows cols angles) (fun _ => 0) k
  L.directBranch s cap (mbqcOriginalCopyPublicMessage rows cols angles k) G U (L.labelWordEquiv.symm (reindex q)) raw

end QSampVerif
