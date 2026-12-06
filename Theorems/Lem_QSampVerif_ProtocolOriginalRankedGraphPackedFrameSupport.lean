import Theorems.Lem_QSampVerif_ProtocolNativeGraphProfileFrameTransport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFrameSupport

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif

open QAlgorithms
open scoped Classical

/-- Read a chronological choice at one of its actual physical clocks. -/
theorem MBQCOriginalCopyChoices.table_ofFunction_at {D : ℕ → Type} (fallback choices : ∀ j, D j)
    (k h j : ℕ) (hStart : k ≤ j) (hEnd : j < k+h) :
    table fallback k h (ofFunction choices k h) j = choices j := by
  induction h generalizing k with
  | zero => omega
  | succ h ih =>
    by_cases here : k = j
    · subst j
      simp [ofFunction,table]
    · have later : k+1 ≤ j := by omega
      simp only [ofFunction,table,dif_neg here]
      exact ih (k+1) later (by omega)

namespace HNTest.NativeMeasurement

/-- A fixed supported profile frame has its original chronological
support after decoding any private roster of the common geometry. -/
theorem originalGraphSourceFrameTable_support {p q : List MBQCCopyPlan} {K : ℕ}
    (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K) (marks : Finset (Fin K))
    (equatorial : Fin K → Prop) :
    let E := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p hp marks equatorial)
    let F := mbqcOriginalGraphMarkedEmbedding q (originalGraphSourceEquator q hq marks equatorial)
    ∀ (b : MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) =>
      decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))) (j : ℕ), j < mbqcPlanEdgeRounds q →
      MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) b.val) j = true →
        j ∈ mbqcOriginalMarkedFrameClocks F := by
  intro E F b j hj hOdd
  obtain ⟨I,_,_,_,hI,_,_⟩ := mbqcOriginalGraphMarkedCharge_geometry geometry hp hq marks
    equatorial equatorial (fun _ _ => Iff.rfl)
  have hClock := mbqcOriginalMarkedFrameClocks_geometry geometry I E F hI
  have hCount : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q :=
    congrArg List.sum (mbqcOriginalRoster_geometry_clocks geometry).1
  have hj' := hCount.symm ▸ hj
  have here : j ∈ mbqcOriginalMarkedFrameClocks E := by
    apply mbqcOriginalMarkedFrame_ofFunction_support E b j hj'
    rw [mbqcOriginalFrame_ofArray,
      MBQCOriginalCopyChoices.table_ofFunction_at _ _ 0 (mbqcPlanEdgeRounds p) j (Nat.zero_le _)
        (by simpa only [Nat.zero_add] using hj')] at hOdd
    exact hOdd
  exact (congrArg (fun s : Finset ℕ => j ∈ s) hClock).mpr here

end HNTest.NativeMeasurement
end QSampVerif
