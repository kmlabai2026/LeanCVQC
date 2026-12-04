import Theorems.Lem_QSampVerif_NativeMBQCOriginalTrapGraph

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- The actual horizontal label flips a checked vertex of the original
trap color at this native graph cut. -/
def mbqcOriginalTrapLocalFault (rows cols k : ℕ) (color : Bool) (q : W rows cols k × W rows cols k) : Prop :=
  ∃ (r c : ℕ) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)),
    (TrapCopy.brickColor (mbqcOriginalHorizontalLeft h).val == color) = true ∧
      nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord h q.1) = true

/-- The original clear trap-copy scalar passes through a vertical
round unchanged. A horizontal round with a tested Pauli fault forces
the exact surviving vector to have zero scalar on every legal decode. -/
theorem mbqcOriginalTrapLiveProduct_step {rows cols k : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (color : Bool) (α : ℂ)
    (q : W rows cols k × W rows cols k) (d : W rows cols k)
    (hAccept : d ∈ mbqcOriginalCopyAccept rows cols (MBQCCopyChoice.trap color).mode k) :
    ∃ β : ℂ, mbqcOriginalCopyPlainAdvance rows cols Unit (MBQCCopyChoice.trap color).mode k
        (mbqcOriginalTrapLiveProduct rows cols k color α) q d =
      mbqcOriginalTrapLiveProduct rows cols (k+1) color β ∧
      ((α = 0 ∨ mbqcOriginalTrapLocalFault rows cols k color q) → β = 0) := by
  let e := (brickworkEdges rows cols)[k]
  have he : (brickworkEdges rows cols)[k]? = some e := List.getElem?_eq_getElem hk
  cases hEdge : e with
  | vertical r c =>
    have h := he.trans (congrArg some hEdge)
    refine ⟨α,mbqcOriginalTrapLiveProduct_vertical h color α q d,?_⟩
    rintro (hZero | ⟨r',c',h',_⟩)
    · exact hZero
    · cases Option.some.inj (h.symm.trans h')
  | horizontal r c =>
    have h := he.trans (congrArg some hEdge)
    let checked := TrapCopy.brickColor (mbqcOriginalHorizontalLeft h).val == color
    let word := mbqcOriginalCopyHorizontalWord h
    let β := α * TrapCopy.trapMeasuredKet checked (nativeMBQCMeasuredBit (word q.1))
      (nativeMBQCMeasuredBit (word q.2)) (nativeMBQCMeasuredBit (word d))
    refine ⟨β,mbqcOriginalTrapLiveProduct_horizontal h color α q d,?_⟩
    rintro (hZero | ⟨r',c',h',hColor,hFlip⟩)
    · simp only [β,hZero,zero_mul]
    · have hSame := Option.some.inj (h.symm.trans h')
      obtain ⟨rfl,rfl⟩ := BrickworkEdge.horizontal.inj hSame
      have hChecked : checked = true := hColor
      have hX : nativeMBQCMeasuredBit (word q.1) = true := hFlip
      have hMode : (MBQCCopyChoice.trap color).mode r c = .trap checked := rfl
      rw [mbqcOriginalCopyAccept_horizontal h] at hAccept
      have hPass : nativeMBQCOriginalHorizontalPass (.trap true) (word d) = true := by
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and,hMode,hChecked] using hAccept
      have hDecoded : word d 0 = 0 := by
        simpa only [nativeMBQCOriginalHorizontalPass,Bool.not_true,Bool.false_or,decide_eq_true_eq] using hPass
      have hBit : nativeMBQCMeasuredBit (word d) = false := by
        change decide (word d 0 = 1) = false
        rw [hDecoded]
        decide
      simp [β,hChecked,hX,hBit,TrapCopy.trapMeasuredKet_checked]

end QSampVerif
