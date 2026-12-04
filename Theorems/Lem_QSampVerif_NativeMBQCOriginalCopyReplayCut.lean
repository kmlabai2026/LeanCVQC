import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyReplayKeys
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawTape

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9450

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

/-- The original fresh mask at a graph cut is the corresponding
verifier tape bit, with a unique value on vertical rounds. -/
def mbqcOriginalCopyReplayMask (rows cols k : ℕ) (B : MBQCCopyReplay) : mbqcOriginalCopyFreshMask rows cols k :=
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    cast (show Bool = mbqcOriginalCopyFreshMask rows cols k by simp only [mbqcOriginalCopyFreshMask,h]) (B.mask r c)
  | some (.vertical _ _) =>
    cast (show Unit = mbqcOriginalCopyFreshMask rows cols k by simp only [mbqcOriginalCopyFreshMask,h]) ()
  | none => cast (show Unit = mbqcOriginalCopyFreshMask rows cols k by simp only [mbqcOriginalCopyFreshMask,h]) ()

theorem mbqcOriginalCopyReplayMask_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (B : MBQCCopyReplay) :
    let E : mbqcOriginalCopyFreshMask rows cols k ≃ Bool := Equiv.cast (by simp only [mbqcOriginalCopyFreshMask,h])
    E (mbqcOriginalCopyReplayMask rows cols k B) = B.mask r c := by
  intro E
  rw [mbqcOriginalCopyReplayMask.eq_1]
  split
  · rename_i he
    have hc := h.symm.trans he
    simp only [Option.some.injEq,BrickworkEdge.horizontal.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact E.apply_symm_apply _
  all_goals
    rename_i he
    cases h.symm.trans he

/-- On arbitrary original complete raw paths, the physical one-cut
reindexing carries exactly the verifier's real next key table. -/
theorem mbqcOriginalCopyFixedRawKeyStep_replay {n rows cols k : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (cap : ℕ) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (hReport : ∀ r c, (brickworkEdges rows cols)[k]? = some (.horizontal r c) →
      B.report r c = nativeMBQCClippedFirst cap raw) :
    ((mbqcOriginalCopyFixedRawKeyStep hk cap B.choice.mode s raw)
      (mbqcOriginalCopyReplayKeys rows cols k B,mbqcOriginalCopyReplayMask rows cols k B)).1 =
        mbqcOriginalCopyReplayKeys rows cols (k+1) B := by
  have hGet : (brickworkEdges rows cols)[k]? = some (brickworkEdges rows cols)[k] := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case vertical r c =>
    have h := hGet.trans (congrArg some he)
    rw [mbqcOriginalCopyFixedRawKeyStep_vertical_key hk h]
    exact mbqcOriginalCopyReplayKeys_vertical_next h B hRows
  case horizontal r c =>
    have h := hGet.trans (congrArg some he)
    have hStep := congrArg Prod.fst (mbqcOriginalCopyFixedRawKeyStep_horizontal_values hk h cap B.choice.mode s raw
      (mbqcOriginalCopyReplayKeys rows cols k B) (mbqcOriginalCopyReplayMask rows cols k B))
    change _ = (mbqcOriginalHorizontalFixedRawKeyCut h (B.choice.mode r c) (nativeMBQCClippedFirst cap raw)
      (mbqcOriginalCopyReplayKeys rows cols k B,
        (Equiv.cast (show mbqcOriginalCopyFreshMask rows cols k = Bool by simp only [mbqcOriginalCopyFreshMask,h]))
          (mbqcOriginalCopyReplayMask rows cols k B))).1 at hStep
    rw [mbqcOriginalCopyReplayMask_horizontal h B] at hStep
    exact hStep.trans (mbqcOriginalCopyReplayKeys_horizontal_next h B hRows raw (hReport r c h))

end QSampVerif
