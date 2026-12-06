import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowLeaves
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGeometryTrap

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

noncomputable section

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes
private abbrev Pauli (p : List MBQCCopyPlan) :=
  ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j)

variable {v d bits base ambient sourceRounds gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
  (R' : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')

/-- The same disclosed ordered selections identify the same original
physical copy for every retained leaf across private code and order tapes. -/
theorem originalRosterLeafCopyEmbedding_of_selection
    (hSelect : ∀ j, (R.originalRosterJobLeaves j).selected = (R'.originalRosterJobLeaves j).selected)
    (hGeo : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (a : PreparationRosterLeaf d jobs) :
    mbqcOriginalRosterGeometryCopies hGeo (R.originalRosterLeafCopyEmbedding a) =
      R'.originalRosterLeafCopyEmbedding a := by
  let j := a.1
  let L := R.originalRosterJobLeaves j
  let L' := R'.originalRosterJobLeaves j
  let i := R.originalRosterSelectedIndex j a.2
  let i' := R'.originalRosterSelectedIndex j a.2
  have hFirst : L.first = L'.first :=
    (preparationRevealCopyOffset_eq v d bits π jobs tapes R.rows j.val).trans
      (preparationRevealCopyOffset_eq v d bits π' jobs tapes' R'.rows j.val).symm
  apply Fin.ext
  change L.first+L.selected[i] = L'.first+L'.selected[i']
  rw [hFirst]
  have hGet (s s' : List ℕ) (hs : s = s') (i : Fin s.length) (i' : Fin s'.length) (h : i.val = i'.val) :
      s[i] = s'[i'] := by
    subst s'
    obtain rfl := Fin.ext h
    rfl
  exact congrArg (L'.first + ·) (hGet L.selected L'.selected (hSelect j) i i' rfl)

/-- A retained leaf is marked faulty by the same public graph record
throughout any private code and target-order fiber of its disclosure. -/
theorem originalRosterGraphRecordBad_geometry {K : ℕ}
    (hGeo : (Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hCopy : ∀ a, mbqcOriginalRosterGeometryCopies hGeo (R.originalRosterLeafCopyEmbedding a) =
      R'.originalRosterLeafCopyEmbedding a)
    (marks : Finset (Fin K)) (q : Pauli (Plans v d bits π jobs tapes)) :
    R.originalRosterGraphRecordBad marks q =
      R'.originalRosterGraphRecordBad marks (mbqcOriginalRosterGeometryPauli hGeo q) := by
  ext a
  simp only [originalRosterGraphRecordBad,Finset.mem_filter,Finset.mem_univ,true_and]
  let plans' := Plans v d bits π' jobs tapes'
  let badAt (i : Fin plans'.length) : Prop :=
    i ∈ mbqcTouchedCopies plans' marks ∨ ∃ j, mbqcOriginalRosterSiteFlip plans'
      (mbqcOriginalRosterGeometryPauli hGeo q) i j = true
  let i := R.originalRosterLeafCopyEmbedding a
  change _ ↔ badAt (R'.originalRosterLeafCopyEmbedding a)
  rw [← hCopy a]
  unfold badAt
  refine or_congr (mbqcTouchedCopies_geometry hGeo marks i).symm ?_
  let e := mbqcOriginalRosterGeometrySite hGeo i
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,(mbqcOriginalRosterGeometry_siteFlip hGeo q i j).symm.trans hj⟩
  · rintro ⟨j,hj⟩
    obtain ⟨k,rfl⟩ := e.surjective j
    exact ⟨k,(mbqcOriginalRosterGeometry_siteFlip hGeo q i k).trans hj⟩

/-- The actual CCZ fault table in root and leaf order is common to
all private code and target-order refinements of the disclosed graph record. -/
theorem originalRosterGraphCCZFault_of_selection {K : ℕ}
    (hSelect : ∀ j, (R.originalRosterJobLeaves j).selected = (R'.originalRosterJobLeaves j).selected)
    (marks : Finset (Fin K)) (q : Pauli (Plans v d bits π jobs tapes)) :
    let hGeo := (preparationRosterPlans_geometry v d bits π jobs tapes R.rows).trans
      (preparationRosterPlans_geometry v d bits π' jobs tapes' R'.rows).symm
    R.originalRosterGraphCCZFault marks q =
      R'.originalRosterGraphCCZFault marks (mbqcOriginalRosterGeometryPauli hGeo q) := by
  intro hGeo
  have h := R.originalRosterGraphRecordBad_geometry R' hGeo
    (R.originalRosterLeafCopyEmbedding_of_selection R' hSelect hGeo) marks q
  funext i l
  unfold originalRosterGraphCCZFault
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,h]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
