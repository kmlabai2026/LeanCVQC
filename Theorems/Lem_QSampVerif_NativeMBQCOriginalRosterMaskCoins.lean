import Theorems.Lem_QSampVerif_NativeMBQCOriginalInputChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterMeasuredSites
import Theorems.Lem_QSampVerif_MBQCPrivateTape

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms.Complexity NativeFixedTranscript HNTest HNTest.RSPMBQCSharedReplay MBQCPadWord
open scoped Classical

noncomputable section

/-- Each consumed mask occupies the original source-slot position of
its outgoing graph vertex, irrespective of intervening vertical cuts. -/
def mbqcOriginalRosterMaskAddress (plans : List MBQCCopyPlan) :
    MBQCOriginalRosterMeasuredSite plans ↪ Fin (mbqcPlanVertices plans) where
  toFun v := mbqcOriginalInputAddress plans ⟨v.1,(v.2.1,⟨v.2.2.val,by have := v.2.2.isLt; omega⟩)⟩
  inj' := by
    rintro ⟨i,r,c⟩ ⟨j,s,d⟩ he
    have h := (mbqcOriginalInputAddress plans).injective he
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨rfl,h⟩ := h
    have hs := congrArg Prod.fst (eq_of_heq h)
    have hd := congrArg (fun t => t.2.val) (eq_of_heq h)
    exact congrArg (Sigma.mk i) (Prod.ext hs (Fin.ext hd))

abbrev MBQCOriginalRosterUnusedMask (plans : List MBQCCopyPlan) :=
  {i : Fin (mbqcPlanVertices plans) // i ∉ Set.range (mbqcOriginalRosterMaskAddress plans)}

/-- The complete original verifier mask seed is a product of the bits
consumed at the actual measured clocks and the unused source-slot bits. -/
def mbqcOriginalRosterMaskCoins (plans : List MBQCCopyPlan) :
    (Fin (mbqcPlanVertices plans) → Bool) ≃
      (MBQCOriginalRosterMeasuredClock plans → Bool) × (MBQCOriginalRosterUnusedMask plans → Bool) :=
  let used := mbqcOriginalRosterMaskAddress plans
  let clocks := mbqcOriginalRosterMeasuredSiteEquiv plans
  let index : MBQCOriginalRosterMeasuredClock plans ⊕ MBQCOriginalRosterUnusedMask plans ≃ Fin (mbqcPlanVertices plans) :=
    ((clocks.symm.trans (Equiv.ofInjective used used.injective)).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  (Equiv.arrowCongr index.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem mbqcOriginalRosterMaskCoins_at (plans : List MBQCCopyPlan) (mask : Fin (mbqcPlanVertices plans) → Bool)
    (v : MBQCOriginalRosterMeasuredSite plans) :
    (mbqcOriginalRosterMaskCoins plans mask).1 (mbqcOriginalRosterMeasuredSiteEquiv plans v) =
      mask (mbqcOriginalRosterMaskAddress plans v) := by
  change mask (mbqcOriginalRosterMaskAddress plans ((mbqcOriginalRosterMeasuredSiteEquiv plans).symm
    (mbqcOriginalRosterMeasuredSiteEquiv plans v))) = _
  rw [Equiv.symm_apply_apply]

/-- The replay uses exactly the uniform coordinate at this measured
clock of the unchanged original mask tape. -/
theorem mbqcOriginalRosterMaskCoins_replay (plans : List MBQCCopyPlan) (keys : List Key)
    (mask : Fin (mbqcPlanVertices plans) → Bool) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (v : MBQCOriginalRosterMeasuredSite plans) :
    (mbqcOriginalRosterReplay plans keys (List.ofFn mask) V x tr v.1).mask v.2.1.val v.2.2.val =
      (mbqcOriginalRosterMaskCoins plans mask).1 (mbqcOriginalRosterMeasuredSiteEquiv plans v) := by
  rw [mbqcOriginalRosterMaskCoins_at]
  let i : Fin (dimensions plans).length := ⟨v.1.val,by simpa only [dimensions,List.length_map] using v.1.isLt⟩
  let j := mbqcOriginalRosterMaskAddress plans v
  change (replay plans 0 keys (List.ofFn mask) V x tr i).mask v.2.1.val v.2.2.val = mask j
  unfold replay MBQCCopyLayout.replay
  rw [copy_info]
  change (List.ofFn mask).getD j.val false = mask j
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]

/-- The original serializer places these mask coins immediately after
all four-bit source pad seeds, with their original contiguous offsets. -/
theorem mbqcOriginalRosterMaskCoins_tape (plans : List MBQCCopyPlan) (sourceBits : ℕ) (tape : Str)
    (v : MBQCOriginalRosterMeasuredSite plans) :
    let seed := fun i : Fin (mbqcPlanVertices plans) => tape.getD (sourceBits+4*mbqcPlanVertices plans+i.val) false
    mbqcMaskTape tape sourceBits (mbqcPlanVertices plans) = List.ofFn seed ∧
      (mbqcOriginalRosterMaskCoins plans seed).1 (mbqcOriginalRosterMeasuredSiteEquiv plans v) =
        tape.getD (sourceBits+4*mbqcPlanVertices plans+(mbqcOriginalRosterMaskAddress plans v).val) false := by
  intro seed
  exact ⟨rfl,mbqcOriginalRosterMaskCoins_at plans seed v⟩

end

end QSampVerif
