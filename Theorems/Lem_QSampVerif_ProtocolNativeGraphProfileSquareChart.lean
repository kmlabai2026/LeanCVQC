import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedCoefficient
import Theorems.Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileCharts

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms MBQCPadWord
open scoped Classical

private abbrev Frame (p : List MBQCCopyPlan) {K : ℕ} (fit : mbqcPlanVertices p ≤ K)
    (T : Finset (Fin K)) (equatorial : Fin K → Prop) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks
    (mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p fit T equatorial))))

/-- Move the original marked mode profile to the physical source
square by its chronological positions. -/
def originalGraphProfileOnSquare {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (profile : Fin T.card → Bool)
    (j : Fin K') : Prop :=
  originalGraphProfileEquatorial T profile ((finCongr h).symm j)

/-- The transported equatorial predicate is the actual source mode
at a marked square position of the original profile. -/
theorem originalGraphProfileOnSquare_mode {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (D : Finset (Fin K'))
    (hD : D = T.map (finCongr h).toEmbedding) (profile : Fin T.card → Bool) (modes : List RSPComputationMode)
    (hProfile : originalGraphMarkedModeProfile T modes = profile) (j : Fin K') (hj : j ∈ D) :
    originalGraphProfileOnSquare h T profile j ↔ modes.getD j.val .computational = .equatorial := by
  rw [hD,Finset.mem_map_equiv] at hj
  exact originalGraphProfileEquatorial_of_mem T modes profile hProfile ((finCongr h).symm j) hj

/-- Casting marked positions onto the physical source square keeps
both the exact Fourier frame tables and their long-key descriptions. -/
theorem originalGraphProfileChart_onSquare {K K' : ℕ} (h : K = K') (T : Finset (Fin K)) (D : Finset (Fin K'))
    (hD : D = T.map (finCongr h).toEmbedding) (profile : Fin T.card → Bool)
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) :
    let profileMode := originalGraphProfileEquatorial T profile
    let whereAt := originalGraphProfileOnSquare h T profile
    let fit' := fit.trans h.le
    ∃ E : originalGraphProfileFrames plans fit T profile ≃ Frame plans fit' D whereAt,
      (∀ frame, MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) frame.val) =
        MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
          (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) (E frame).val)) ∧
      ∃ W : OriginalGraphSourceLabels plans fit T profileMode ≃ OriginalGraphSourceLabels plans fit' D whereAt,
        ∀ key, originalGraphSourceWord plans fit' D whereAt key = W (originalGraphSourceWord plans fit T profileMode key) := by
  subst K'
  have hIdentity : (finCongr (rfl : K = K)).toEmbedding = Function.Embedding.refl _ := by
    ext j
    rfl
  rw [hIdentity,Finset.map_refl] at hD
  subst D
  intro profileMode whereAt fit'
  exact ⟨Equiv.refl _,fun _ => rfl,Equiv.refl _,fun _ => rfl⟩

/-- The packed original marked square has precisely the physical
Fourier chart of its actual ranked mode profile. -/
theorem nativeSourcePristineGraphRawCell_originalMarkedProfileCharts {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup}
    [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (profile : Fin T.card → Bool) (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) :
    let profileMode := originalGraphProfileEquatorial T profile
    let whereAt := originalGraphProfileOnSquare hK T profile
    let fit' := fit.trans hK.le
    ∃ E : originalGraphProfileFrames plans fit T profile ≃ Frame plans fit' cell.originalMarkedPositions whereAt,
      (∀ frame, MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) frame.val) =
        MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds plans)
          (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans) (E frame).val)) ∧
      ∃ W : OriginalGraphSourceLabels plans fit T profileMode ≃ OriginalGraphSourceLabels plans fit' cell.originalMarkedPositions whereAt,
        ∀ key, originalGraphSourceWord plans fit' cell.originalMarkedPositions whereAt key = W (originalGraphSourceWord plans fit T profileMode key) := by
  have hD : cell.originalMarkedPositions = T.map (finCongr hK).toEmbedding :=
    nativeSourceCanonicalRawCell_markedPositions (rfl : K = K) T f hK
  exact originalGraphProfileChart_onSquare hK T cell.originalMarkedPositions hD profile plans fit

end QSampVerif.HNTest.NativeMeasurement
