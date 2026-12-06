import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralFiberPlans

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

private abbrev Pauli (p : List MBQCCopyPlan) :=
  ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j)

/-- The contiguous original job bank is defined even on physical
records that the verifier rejects before constructing a Four replay. -/
def originalGraphContiguousCopyBank (p : List MBQCCopyPlan) (first size : ℕ) : Finset (Fin p.length) :=
  Finset.univ.filter fun i => first ≤ i.val ∧ i.val < first+size

/-- The private selected leaves do not enter the original high graph event. -/
def originalGraphContiguousBankHigh {K : ℕ} (p : List MBQCCopyPlan) (first size : ℕ)
    (marks : Finset (Fin K)) (label : Pauli p) (cutoff : ℕ) : Bool :=
  decide (cutoff < (mbqcOriginalRosterDetectableSupport p (originalGraphContiguousCopyBank p first size)
    (mbqcTouchedCopies p marks) label).card)

private theorem mem_contiguous {p : List MBQCCopyPlan} {first size : ℕ} {i : Fin p.length} :
    i ∈ originalGraphContiguousCopyBank p first size ↔ first ≤ i.val ∧ i.val < first+size := by
  simp only [originalGraphContiguousCopyBank,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem contiguous_map {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (first size : ℕ) :
    (originalGraphContiguousCopyBank p first size).map (mbqcOriginalRosterGeometryCopies h).toEmbedding =
      originalGraphContiguousCopyBank q first size := by
  let E := mbqcOriginalRosterGeometryCopies h
  ext i
  obtain ⟨a,rfl⟩ := E.surjective i
  constructor
  · intro hi
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hi
    have hba : b = a := E.injective he
    subst b
    exact (mem_contiguous (i := E a)).mpr ((mem_contiguous (i := a)).mp hb)
  · intro hi
    exact Finset.mem_map.mpr ⟨a,(mem_contiguous (i := a)).mpr ((mem_contiguous (i := E a)).mp hi),rfl⟩

private theorem touched_map {K : ℕ} {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (marks : Finset (Fin K)) :
    (mbqcTouchedCopies p marks).map (mbqcOriginalRosterGeometryCopies h).toEmbedding = mbqcTouchedCopies q marks := by
  let E := mbqcOriginalRosterGeometryCopies h
  ext i
  obtain ⟨a,rfl⟩ := E.surjective i
  constructor
  · intro hi
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hi
    have hba : b = a := E.injective he
    exact (mbqcTouchedCopies_geometry h marks a).mpr (hba ▸ hb)
  · intro hi
    exact Finset.mem_map.mpr ⟨a,(mbqcTouchedCopies_geometry h marks a).mp hi,rfl⟩

/-- The physical high flag keeps its value on every geometry chart. -/
theorem originalGraphContiguousBankHigh_geometry {K : ℕ} {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (first size : ℕ)
    (marks : Finset (Fin K)) (label : Pauli p) (cutoff : ℕ) :
    originalGraphContiguousBankHigh p first size marks label cutoff =
      originalGraphContiguousBankHigh q first size marks (mbqcOriginalRosterGeometryPauli h label) cutoff := by
  have hCard := congrArg Finset.card (mbqcOriginalRosterDetectableSupport_geometry h
    (originalGraphContiguousCopyBank p first size) (mbqcTouchedCopies p marks) label)
  rw [Finset.card_map,contiguous_map,touched_map] at hCard
  exact congrArg (fun t : ℕ => decide (cutoff < t)) hCard

/-- The definition on all raw records agrees with the literal Four
replay's detectable-support test on every passing record. -/
theorem FourRosterReplay.originalRosterGraphHighEvent_contiguous
    {K v d bits base ambient sourceRounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (j : Fin jobs.length) (marks : Finset (Fin K)) (label : Pauli (preparationRosterPlans v d bits π jobs tapes)) (cutoff : ℕ) :
    let p := preparationRosterPlans v d bits π jobs tapes
    let first := ((jobs.take j.val).map fun k => k.copies d).sum
    F.originalRosterGraphHighEvent j marks label cutoff =
      originalGraphContiguousBankHigh p first (jobs[j].copies d) marks label cutoff := by
  intro p first
  have hBank : F.originalRosterJobCopyBank j = originalGraphContiguousCopyBank p first (jobs[j].copies d) := by
    ext i
    rw [mem_contiguous]
    constructor
    · intro hi
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
      have hVal : first+a.val = i.val := congrArg Fin.val ha
      omega
    · rintro ⟨h₁,h₂⟩
      let a : Fin (jobs[j].copies d) := ⟨i.val-first,by omega⟩
      refine Finset.mem_map.mpr ⟨a,Finset.mem_univ _,Fin.ext ?_⟩
      change first + (i.val-first) = i.val
      omega
  unfold originalRosterGraphHighEvent originalGraphContiguousBankHigh
  rw [hBank]

/-- The same flag equals the rank/color fiber's exact exceptional event. -/
theorem originalGraphContiguousBankHigh_ranked {K m : ℕ} {p : List MBQCCopyPlan}
    (first : ℕ) (addr : Fin m ↪ Fin p.length) (hAddr : ∀ i, (addr i).val = first+i.val)
    (marks : Finset (Fin K)) (label : Pauli p) (cutoff : ℕ) :
    originalGraphContiguousBankHigh p first m marks label cutoff =
      decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport p addr marks label).card) := by
  have hBank : originalGraphContiguousCopyBank p first m = Finset.univ.map addr := by
    ext i
    rw [mem_contiguous]
    constructor
    · rintro ⟨h₁,h₂⟩
      let a : Fin m := ⟨i.val-first,by omega⟩
      refine Finset.mem_map.mpr ⟨a,Finset.mem_univ _,Fin.ext ?_⟩
      rw [hAddr]
      change first+(i.val-first) = i.val
      omega
    · intro hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
      rw [hAddr]
      omega
  unfold originalGraphContiguousBankHigh
  rw [hBank,← originalRankedPreparationDetectedSupport_card]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
