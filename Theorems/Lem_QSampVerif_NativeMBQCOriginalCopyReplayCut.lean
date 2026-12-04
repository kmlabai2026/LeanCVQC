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

/-- In the native fixed-raw horizontal fiber, the selected angle is
the original verifier command and the clear acceptance bit is its
original private trap check on that reply. -/
theorem mbqcOriginalCopyFixedRawKeyStep_horizontal_records {n rows cols k r c : ℕ}
    (hk : k < (brickworkEdges rows cols).length) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (cap : ℕ) (B : MBQCCopyReplay) (hRows : B.rows = rows) (s : RoundStep n) (raw : Qubits s.outW.length)
    (hReport : B.report r c = nativeMBQCClippedFirst cap raw) :
    let old := mbqcOriginalCopyReplayKeys rows cols k B
    let mask := mbqcOriginalCopyReplayMask rows cols k B
    let v := mbqcOriginalCopyFixedRawKeyStep hk cap B.choice.mode s raw (old,mask)
    let a : mbqcOriginalCopyPublicAngle rows cols k ≃ ZMod 8 := Equiv.cast (by simp only [mbqcOriginalCopyPublicAngle,h])
    let d := mbqcOriginalCopyProjectedRaw rows cols cap k s raw + v.2.2.1
    a v.2.1 = B.horizontalMessage r c ∧
      nativeMBQCOriginalHorizontalPass (B.choice.mode r c) ((mbqcOriginalCopyHorizontalWord h) d) =
        (mbqcHorizontalResult (B.choice.mode r c) (B.horizontalKey r c) (B.initial r (c+1)) (B.mask r c) (B.report r c)).2 := by
  intro old mask v a d
  let l := mbqcOriginalHorizontalLeft h
  let j := mbqcOriginalHorizontalRight h
  let r0 := (mbqcOriginalHorizontalSurvivors h j).val
  let b := nativeMBQCClippedFirst cap raw
  let mode := B.choice.mode r c
  let t := mbqcOriginalHorizontalFixedRawKeyCut h mode b (old,B.mask r c)
  have hL : old l = B.horizontalKey r c := mbqcOriginalCopyReplayKeys_horizontal_current h B hRows l rfl
  have hAddr : r0.val = j.val := mbqcOriginalHorizontalSurvivors_address h j
  have hR : old r0 = B.initial r (c+1) := mbqcOriginalCopyReplayKeys_horizontal_successor h B r0
    (congrArg (fun v : Fin rows × Fin cols => v.1.val) hAddr)
    (congrArg (fun v : Fin rows × Fin cols => v.2.val) hAddr)
  have hAngle := congrArg Prod.snd (mbqcOriginalCopyFixedRawKeyStep_horizontal_values hk h cap B.choice.mode s raw old mask)
  have hPad := congrArg Prod.fst (mbqcOriginalCopyFixedRawKeyStep_horizontal_pad hk h cap B.choice.mode s raw old mask)
  rw [mbqcOriginalCopyReplayMask_horizontal h B] at hAngle hPad
  have hh := mbqcOriginalHorizontalFixedRawKeyCut_replay (cap := cap) h mode s raw old (B.mask r c)
  have hMsg := hh.1
  change mbqcHorizontalInstruction mode (old l) (old r0) (B.mask r c) = t.2.1 at hMsg
  rw [hL,hR] at hMsg
  refine ⟨hAngle.trans hMsg.symm,?_⟩
  have hCheck := congrArg Prod.snd hh.2
  change (mbqcHorizontalResult mode (old l) (old r0) (B.mask r c) b).2 =
    nativeMBQCOriginalHorizontalPass mode (nativeMBQCDirectClippedWord cap raw+t.2.2.1) at hCheck
  rw [hL,hR,← show B.report r c = b from hReport] at hCheck
  change (mbqcOriginalCopyHorizontalWord h) v.2.2.1 = t.2.2.1 at hPad
  unfold d
  rw [mbqcOriginalCopyProjectedRaw_add_horizontal h s raw,hPad]
  exact hCheck.symm

end QSampVerif
