import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentCut
import Theorems.Lem_QSampVerif_SourcePhaseCharacters
import Theorems.Lem_QSampVerif_MBQCSourceFaultSupport

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9850

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

private abbrev Vertices (plans : List MBQCCopyPlan) (k : ℕ) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans k i
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

private def embedFrequency {A B T : Type*} [Zero T] (e : A ↪ B) (ν : A → T) (j : B) : T :=
  if h : ∃ a, e a = j then ν (Classical.choose h) else 0

private theorem embedFrequency_at {A B T : Type*} [Zero T] (e : A ↪ B) (ν : A → T) (a : A) :
    embedFrequency e ν (e a) = ν a := by
  let h : ∃ x, e x = e a := ⟨a,rfl⟩
  unfold embedFrequency
  rw [dif_pos h]
  exact congrArg ν (e.injective (Classical.choose_spec h))

private theorem embedFrequency_away {A B T : Type*} [Zero T] (e : A ↪ B) (ν : A → T) (j : B)
    (hj : j ∉ Set.range e) : embedFrequency e ν j = 0 := dif_neg hj

private theorem finiteCharacter_embed {A B T U : Type*} [Fintype A] [Fintype B] [Zero T]
    (e : A ↪ B) (ν : A → T) (x : B → U) (χ : T → U → ℂ) (hZero : ∀ u, χ 0 u = 1) :
    (∏ j : B, χ (embedFrequency e ν j) (x j)) = ∏ a : A, χ (ν a) (x (e a)) := by
  let s := (Finset.univ : Finset A).map e
  have hSubset : s ⊆ Finset.univ := Finset.subset_univ s
  have hAway (j : B) (_ : j ∈ Finset.univ) (hj : j ∉ s) : χ (embedFrequency e ν j) (x j) = 1 := by
    have hRange : j ∉ Set.range e := by
      rintro ⟨a,rfl⟩
      exact hj (Finset.mem_map.mpr ⟨a,Finset.mem_univ a,rfl⟩)
    rw [embedFrequency_away e ν j hRange,hZero]
  rw [← Finset.prod_subset hSubset hAway]
  simp only [s,Finset.prod_map,embedFrequency_at]

/-- The designated defective or minority source sites are read in
the original copied preparation description group on their actual
vertex pads. Equatorial coordinates are the signed X/T exponents. -/
def mbqcOriginalRosterSourceDescriptions {plans : List MBQCCopyPlan} {k e z : ℕ}
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k) (key : MBQCOriginalRosterKeys plans k) : Labels e z :=
  (fun i => let v := equator i; equatorPadExponent (key v.1 v.2).1 (key v.1 v.2).2,
    fun i => let v := comp i; (key v.1 v.2).1)

/-- Insert the original source Fourier frequency at its precise
physical source vertex. Nonselected vertices have zero charge. -/
def mbqcOriginalRosterSourceCharge {plans : List MBQCCopyPlan} {k e z : ℕ}
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k) (ν : Labels e z) :
    MBQCOriginalRosterCharacters plans k :=
  fun j v => (embedFrequency equator ν.1 ⟨j,v⟩,embedFrequency comp ν.2 ⟨j,v⟩)

/-- A vertex outside the equatorial source embedding has zero
equatorial frequency, independently of its computational charge. -/
theorem mbqcOriginalRosterSourceCharge_equator_zero {plans : List MBQCCopyPlan} {k e z : ℕ}
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k) (ν : Labels e z)
    (v : Vertices plans k) (hv : v ∉ Set.range equator) :
    (mbqcOriginalRosterSourceCharge equator comp ν v.1 v.2).1 = 0 :=
  embedFrequency_away equator ν.1 v hv

/-- Source character insertion has zero charge on a whole original
copy when every marked physical vertex belongs to another copy. -/
theorem mbqcOriginalRosterSourceCharge_zero_of_away {plans : List MBQCCopyPlan} {k e z : ℕ}
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k) (ν : Labels e z)
    (i : Fin plans.length) (hE : ∀ a, (equator a).1 ≠ i) (hC : ∀ a, (comp a).1 ≠ i) :
    mbqcOriginalRosterSourceCharge equator comp ν i = 0 := by
  funext v
  have hAway {t : ℕ} (f : Fin t ↪ Vertices plans k) (hF : ∀ a, (f a).1 ≠ i) : ⟨i,v⟩ ∉ Set.range f := by
    rintro ⟨a,ha⟩
    exact hF a (congrArg Sigma.fst ha)
  change (embedFrequency equator ν.1 ⟨i,v⟩,embedFrequency comp ν.2 ⟨i,v⟩) = ((0 : ZMod 8),(0 : ZMod 2))
  rw [embedFrequency_away _ _ _ (hAway equator hE),embedFrequency_away _ _ _ (hAway comp hC)]

/-- A Fourier component placed at original source slots in the fault
set has zero charge on every copy outside the compiled touched set. -/
theorem mbqcOriginalRosterSourceCharge_zero_of_defects {plans : List MBQCCopyPlan} {K e z : ℕ}
    (hFit : mbqcPlanVertices plans ≤ K) (defects : Finset (Fin K))
    (equator : Fin e ↪ Vertices plans 0) (comp : Fin z ↪ Vertices plans 0) (ν : Labels e z)
    (hE : ∀ a, let v := equator a; mbqcCopySourceSlot plans hFit v.1 v.2.val.1 v.2.val.2 ∈ defects)
    (hC : ∀ a, let v := comp a; mbqcCopySourceSlot plans hFit v.1 v.2.val.1 v.2.val.2 ∈ defects)
    (i : Fin plans.length) (hi : i ∉ mbqcTouchedCopies plans defects) :
    mbqcOriginalRosterSourceCharge equator comp ν i = 0 := by
  have hAway (v : Vertices plans 0)
      (hv : mbqcCopySourceSlot plans hFit v.1 v.2.val.1 v.2.val.2 ∈ defects) : v.1 ≠ i := by
    intro h
    obtain ⟨j,p⟩ := v
    change j = i at h
    subst j
    exact mbqcTouchedCopies_unaffected plans defects i hi p.val.1.val p.val.2.val
      p.val.1.isLt p.val.2.isLt (mbqcCopySourceSlot plans hFit i p.val.1 p.val.2) rfl hv
  exact mbqcOriginalRosterSourceCharge_zero_of_away equator comp ν i
    (fun a => hAway (equator a) (hE a)) (fun a => hAway (comp a) (hC a))

/-- The source Fourier factor of the exact original preparation key
book is the charged graph entry's physical character product. -/
theorem mbqcOriginalRosterSourceCharge_value {plans : List MBQCCopyPlan} {k e z : ℕ}
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k) (ν : Labels e z)
    (key : MBQCOriginalRosterKeys plans k) :
    mbqcOriginalRosterCharactersValue (mbqcOriginalRosterSourceCharge equator comp ν) key =
      sourcePhaseCharacter ν (mbqcOriginalRosterSourceDescriptions equator comp key) := by
  let E (v : Vertices plans k) := equatorPadExponent (key v.1 v.2).1 (key v.1 v.2).2
  let X (v : Vertices plans k) := (key v.1 v.2).1
  let zChar (f x : ZMod 2) := PauliBinary.sign (f*x)
  have hE := finiteCharacter_embed equator ν.1 E equatorCharacter (fun x => by simp [equatorCharacter])
  have hX := finiteCharacter_embed comp ν.2 X zChar (fun x => by simp [zChar])
  have h (v : Vertices plans k) : mbqcOriginalKeyCharacter (mbqcOriginalRosterSourceCharge equator comp ν v.1 v.2)
        (key v.1 v.2) = equatorCharacter (embedFrequency equator ν.1 v) (E v) * zChar (embedFrequency comp ν.2 v) (X v) := by
    rcases v with ⟨i,v⟩
    rfl
  change (∏ j, ∏ v, mbqcOriginalKeyCharacter (mbqcOriginalRosterSourceCharge equator comp ν j v) (key j v)) = _
  rw [← Fintype.prod_sigma (f := fun v : Vertices plans k =>
    mbqcOriginalKeyCharacter (mbqcOriginalRosterSourceCharge equator comp ν v.1 v.2) (key v.1 v.2))]
  simp only [h,Finset.prod_mul_distrib,hE,hX]
  rfl

/-- A source Fourier operator, its original clear product vector and
its physical key character define the exact graph input record. -/
def mbqcOriginalRosterSourceFourierSide {n k e z : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k)
    (K : Labels e z → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S k → ℂ) (ν : Labels e z) : MBQCOriginalRosterCoherentSide n plans S k :=
  ⟨instrumentFourierCoeff K (sourcePhaseCharacter ν),ψ,mbqcOriginalRosterSourceCharge equator comp ν⟩

/-- A physical placed source operator family indexed by its designated
private source descriptions has the exact Fourier-to-charged-roster
entry. The clear copy vectors and the complete original pad book are
shared with the original source term. -/
theorem mbqcOriginalRosterSourceFourierStart_ket {n k e z : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S]
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k)
    (K : Labels e z → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S k → ℂ) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let branch := mbqcOriginalRosterSourceFourierSide equator comp K ψ
    K (mbqcOriginalRosterSourceDescriptions equator comp key) *ᵥ (mbqcOriginalRosterPadBank key aux *ᵥ ψ) =
      ∑ ν, (branch ν).ket key aux := by
  intro branch
  rw [sourcePhaseFourier_inversion K (mbqcOriginalRosterSourceDescriptions equator comp key)]
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,branch,mbqcOriginalRosterSourceFourierSide,
    MBQCOriginalRosterCoherentSide.ket,mbqcOriginalRosterSourceCharge_value]

/-- The physical source Fourier expansion retains every cross term of
the original source dyad. The two sides can have separate designated
defect descriptions and share exactly the same original private pads. -/
theorem mbqcOriginalRosterSourceFourierStart_cross {n k e z e' z' : ℕ} {plans : List MBQCCopyPlan}
    {S : Type*} [Fintype S]
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k)
    (equator' : Fin e' ↪ Vertices plans k) (comp' : Fin z' ↪ Vertices plans k)
    (K : Labels e z → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (L : Labels e' z' → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans S k → ℂ) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let pad := mbqcOriginalRosterPadBank key aux
    let left := K (mbqcOriginalRosterSourceDescriptions equator comp key) *ᵥ (pad *ᵥ ψ)
    let right := L (mbqcOriginalRosterSourceDescriptions equator' comp' key) *ᵥ (pad *ᵥ φ)
    let F := mbqcOriginalRosterSourceFourierSide equator comp K ψ
    let H := mbqcOriginalRosterSourceFourierSide equator' comp' L φ
    Matrix.vecMulVec left (star right) =
      ∑ ν : Labels e z, ∑ μ : Labels e' z', Matrix.vecMulVec ((F ν).ket key aux) (star ((H μ).ket key aux)) := by
  intro pad left right F H
  have hL : left = ∑ ν, (F ν).ket key aux := mbqcOriginalRosterSourceFourierStart_ket equator comp K ψ key aux
  have hR : right = ∑ μ, (H μ).ket key aux := mbqcOriginalRosterSourceFourierStart_ket equator' comp' L φ key aux
  rw [hL,hR,nativeCoherentDyad_sum]

/-- The exact average reference mass of the placed source operator
equals the total reference mass of its actual charged graph entries. -/
theorem mbqcOriginalRosterSourceFourierStart_reference {n k e z : ℕ} {plans : List MBQCCopyPlan}
    {S : Type*} [Fintype S]
    (equator : Fin e ↪ Vertices plans k) (comp : Fin z ↪ Vertices plans k)
    (K : Labels e z → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S k → ℂ)
    (Ω : Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ) :
    (∑ ν : Labels e z, refMass Ω ((mbqcOriginalRosterSourceFourierSide equator comp K ψ ν).cipher)) =
      (Fintype.card (Labels e z) : ℝ)⁻¹ * ∑ x, refMass Ω (K x) := by
  change (∑ ν : Labels e z, refMass Ω (instrumentFourierCoeff K (sourcePhaseCharacterEquiv e z ν))) = _
  rw [(sourcePhaseCharacterEquiv e z).sum_comp (fun χ => refMass Ω (instrumentFourierCoeff K χ))]
  exact instrumentFourier_parseval K Ω

end

end QSampVerif
