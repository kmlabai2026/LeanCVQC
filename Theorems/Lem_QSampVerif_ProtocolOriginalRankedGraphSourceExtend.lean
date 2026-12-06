import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonCharge

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Source (n r : ℕ) [NeZero r] (S : Type*) := Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ

/-- Every short charged source description is realized by an original
long key on the same retained graph clock. -/
theorem originalGraphSourceWord_surjective {K : ℕ} (p : List MBQCCopyPlan) (fit : mbqcPlanVertices p ≤ K)
    (marks : Finset (Fin K)) (equatorial : Fin K → Prop) :
    Function.Surjective (originalGraphSourceWord p fit marks equatorial) := by
  let E := mbqcOriginalRosterInputKeysEquiv p
  let e := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p fit marks equatorial)
  let c := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceComp p fit marks equatorial)
  intro ν
  obtain ⟨word,hWord⟩ := mbqcOriginalRosterSourceDescriptions_surjective e c ν
  refine ⟨E word,?_⟩
  change mbqcOriginalRosterSourceDescriptions e c (E.symm (E word)) = ν
  rwa [E.symm_apply_apply]

/-- The physical key correspondence fixes the induced letter chart. -/
theorem originalGraphSourceWord_reindex_unique {K : ℕ} {p q : List MBQCCopyPlan}
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K) (marks : Finset (Fin K)) (equatorial : Fin K → Prop)
    (E F : OriginalGraphSourceLabels p hp marks equatorial ≃ OriginalGraphSourceLabels q hq marks equatorial)
    (h : ∀ key, E (originalGraphSourceWord p hp marks equatorial key) = F (originalGraphSourceWord p hp marks equatorial key)) : E = F := by
  apply Equiv.ext
  intro ν
  obtain ⟨key,rfl⟩ := originalGraphSourceWord_surjective p hp marks equatorial ν
  exact h key

/-- Extend a guarded roster family to the common physical source
chart so that the full private rank law remains available for the
positive estimates. On active rosters the source coefficient is the
actual guarded coefficient. -/
theorem originalGraphSourceCommonSide_extend {S : Type*} [Fintype S] {n r m : ℕ} [NeZero r]
    {p q : List MBQCCopyPlan} (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (η : Ref r m S → ℂ) (K : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial → Source n r S)
    (L : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → Source n r S) (active : Prop) :
    let PKey := originalGraphSourceWord p (hp ▸ fit) marks equatorial
    let QKey (key : Fin (mbqcPlanVertices p) → Key) := originalGraphSourceWord q (hq ▸ fit) marks equatorial
      (key ∘ (finCongr (congrArg mbqcVertexCount geom)).symm)
    (active → ∀ key, K (PKey key) = L (QKey key)) →
    ∃ extended : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → Source n r S,
      (active → extended = L) ∧
      ∃ letters : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial ≃ OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial,
        (∀ key, QKey key = letters (PKey key)) ∧
        ∀ ν,
          let w := originalGraphSourceCommonSide p hp fit marks equatorial H conjugate pauli count bound η K ν
          let t := originalGraphSourceCommonSide q hq fit marks equatorial H conjugate pauli count bound η extended (letters ν)
          w.cipher = t.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geom (Ref r m S) 0) ∧
          mbqcOriginalRosterGeometryCharacters geom 0 w.charge = t.charge := by
  intro PKey QKey hCoeff
  obtain ⟨freq,hFreq,_⟩ := originalGraphSourceCommonSide_geometry geom hp hq fit marks equatorial H conjugate pauli count bound η K L
  let L' (z : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial) := if active then L z else K (freq.symm z)
  have hKey (key : Fin (mbqcPlanVertices p) → Key) : K (PKey key) = L' (QKey key) := by
    by_cases h : active
    · simpa only [L',if_pos h] using hCoeff h key
    · have hLabel : QKey key = freq (PKey key) := hFreq key
      unfold L'
      rw [if_neg h,hLabel,freq.symm_apply_apply]
  obtain ⟨letter,hLetter,hMatched⟩ := originalGraphSourceCommonSide_geometry geom hp hq fit marks equatorial
    H conjugate pauli count bound η K L'
  exact ⟨L',fun h => funext (fun a => if_pos h),letter,hLetter,hMatched hKey⟩

end

end QSampVerif.HNTest.NativeMeasurement
