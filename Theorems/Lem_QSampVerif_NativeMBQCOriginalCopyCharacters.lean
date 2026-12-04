import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterCuts
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep

set_option autoImplicit false
set_option maxHeartbeats 4950000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

noncomputable section

private abbrev Live (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev Ch := MBQCOriginalKeyCharacter

/-- One original copy cut updates its live character table using its
physical edge and records its actual local coefficient at that edge.
The recorded coefficient has a single term when no vertex is read. -/
def mbqcOriginalCopyCharacterStep {rows cols k : ℕ} {edge : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some edge) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (angle : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) (f : Live rows cols k → Ch) :
    (Live rows cols (k+1) → Ch) × (Bool → ℂ) :=
  match edge with
  | .vertical _ _ => (mbqcOriginalVerticalCharacters h f ∘ mbqcOriginalVerticalRetain h,fun b => if b then 0 else 1)
  | .horizontal r c =>
    let A := mbqcOriginalHorizontalSurvivors h
    let L := mbqcOriginalHorizontalLeft h
    let R := mbqcOriginalHorizontalRight h
    let w := mbqcOriginalCopyHorizontalWord h
    (mbqcOriginalHorizontalCharacters h f,mbqcOriginalHorizontalCharacterTerm (mode r c)
      (mbqcOriginalCopyAngleAt rows cols angle k) (w q.1,w q.2) (w d) (f L) (f (A R).val))

/-- The exact original MBQC inverse at a fixed public angle and
chronological Pauli/decoded read transports its whole carried Fourier
character to the original output keys with the copied local factor. -/
theorem mbqcOriginalCopyInverseKeyStep_characters {rows cols k : ℕ} {edge : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some edge) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (angle : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) (f : Live rows cols k → Ch)
    (next : Live rows cols (k+1) → Key) :
    let old := (mbqcOriginalCopyInverseKeyStep rows cols mode k (angle k) q d next).1
    let C := mbqcOriginalCopyCharacterStep h mode angle q d f
    mbqcOriginalLiveCharacters f old = mbqcOriginalLiveCharacters C.1 next * ∑ b : Bool, C.2 b := by
  intro old C
  cases edge with
  | horizontal r c =>
    unfold old
    rw [mbqcOriginalCopyInverseKeyStep_horizontal h]
    exact mbqcOriginalHorizontalKeyCut_characters h (mode r c) f next _ _ _
  | vertical r c =>
    unfold old
    rw [mbqcOriginalCopyInverseKeyStep_vertical h]
    have hCut := mbqcOriginalVerticalKeyCut_characters h f ((mbqcOriginalVerticalKeyCut h).symm next)
    rw [Equiv.apply_symm_apply] at hCut
    change _ = mbqcOriginalLiveCharacters (mbqcOriginalVerticalCharacters h f ∘ mbqcOriginalVerticalRetain h) next *
      ∑ b : Bool, if b then (0 : ℂ) else 1
    simpa only [Fintype.sum_bool,if_true,if_false,Bool.false_eq_true,zero_add,mul_one] using hCut

end

end QSampVerif
