import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorAverage
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationReference
import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAnswerAverage

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement Distillation
open MarkedSourcePrepass
open scoped Classical Matrix Kronecker ComplexOrder

private abbrev TagMemory (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)

/-- Complete the first replies of the unused original computation
sites while retaining all original source axes and tag labels. -/
noncomputable def nativeSourceGraphSpectatorLabelCompletion {r m : ℕ} [NeZero r] (hFit : m ≤ r*r)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (word : Qubits (r*r-m)) (v : RSPTagVertex r) : Fin 9 → Axis × Bool :=
  let addr := nativeSourceGraphPrefixAddresses hFit
  let first := match addr.symm v with
    | .inl _ => label v 0
    | .inr j => ((label v 0).1,word j)
  Fin.cons first (fun j => label v j.succ)

theorem nativeSourceGraphSpectatorLabelCompletion_unused {r m : ℕ} [NeZero r] (hFit : m ≤ r*r)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (word : Qubits (r*r-m)) (i : Fin (r*r-m)) :
    let v := nativeSourceGraphPrefixAddresses hFit (.inr i)
    nativeSourceGraphSpectatorLabelCompletion hFit label word v 0 = ((label v 0).1,word i) := by
  intro v
  unfold nativeSourceGraphSpectatorLabelCompletion
  rw [Fin.cons_zero]
  change (match (nativeSourceGraphPrefixAddresses hFit).symm ((nativeSourceGraphPrefixAddresses hFit) (.inr i)) with
    | .inl _ => label v 0
    | .inr j => ((label v 0).1,word j)) = _
  rw [Equiv.symm_apply_apply]

/-- At the original unused reply word the completed spectator is
exactly the one carried by the physical Bell and graph readout. -/
theorem nativeSourceGraphSpectatorLabelCompletion_original {r n m : ℕ} [NeZero r] (hFit : m ≤ r*r)
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Fin 9 → Axis × Bool) (ψ₀ : QState n) :
    let word (j : Fin (r*r-m)) := (label (nativeSourceGraphPrefixAddresses hFit (.inr j)) 0).2
    nativeSourceGraphSpectatorKet hFit marks s (nativeSourceGraphSpectatorLabelCompletion hFit label word) ψ₀ =
      nativeSourceGraphSpectatorKet hFit marks s label ψ₀ := by
  intro word
  refine nativeSourceGraphSpectatorKet_congr hFit marks s _ _ ψ₀ (fun i => ?_) (fun _ _ => rfl)
  exact (nativeSourceGraphSpectatorLabelCompletion_unused hFit label word i).trans (Prod.eta _)

private theorem dummyTagOrientation (b : Bool) :
    orientedSourceTagState b (Z,false) = orientedSourceTagState false (Z,false) := by
  cases b
  · rfl
  · simp only [orientedSourceTagState,if_true,Bool.false_eq_true,if_false,sourceTagState_conj]
    have h : sourceTagConjugation (Z,false) = (Z,false) := by decide
    rw [h]

/-- The checked tag workspace is common to both graph majority
conventions. The changed flags at marked sites act only on real
dummy tag states. -/
theorem NativeSourceOrientationHistory.graphSpectatorWorkspace {S : QFHEScheme}
    {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (b : Bool) :
    let s := if b then X.graphBankOrientation marks true else X.orientation marks
    X.input ⊗ₖ (orientationProduct (fun p : RSPTagVertex r × Fin 8 =>
      orientedSourceTagState (s p.1) (X.graphLabels marks a p.1 p.2.succ))) = X.computationReferenceAux marks a := by
  intro s
  have hTag (p : RSPTagVertex r × Fin 8) :
      orientedSourceTagState (s p.1) (X.graphLabels marks a p.1 p.2.succ) =
        orientedSourceTagState (X.orientation marks p.1) (X.labels marks a p.1 p.2.succ) := by
    change orientedSourceTagState (s p.1) (X.labels marks a p.1 p.2.succ) = _
    by_cases h : p.1 ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,NativeSourceOrientationHistory.orientation,if_pos h]
      exact dummyTagOrientation _
    · cases b <;> simp only [s,Bool.false_eq_true,if_false,if_true,NativeSourceOrientationHistory.graphBankOrientation,if_neg h]
  unfold NativeSourceOrientationHistory.computationReferenceAux
  rw [show (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (X.graphLabels marks a p.1 p.2.succ)) = _
    from funext hTag]

/-- The original checked source workspace is positive, with the
unchanged prover input and the actual pure checked tag states. -/
theorem NativeSourceOrientationHistory.graphSpectatorWorkspace_pos {S : QFHEScheme}
    {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (ψ₀ : QState n) (hInput : X.input = amplitudeDensity ψ₀) :
    (X.computationReferenceAux marks a).PosSemidef := by
  let η (p : RSPTagVertex r × Fin 8) := nativeOrientedLabelKet (X.orientation marks p.1) (X.labels marks a p.1 p.2.succ)
  let χ (p : TagMemory n r) := ψ₀ p.1 * ∏ j : RSPTagVertex r × Fin 8, η j (p.2 j)
  have h : X.computationReferenceAux marks a = amplitudeDensity χ := by
    unfold NativeSourceOrientationHistory.computationReferenceAux
    rw [hInput]
    simp only [← nativeOrientedLabelKet_density]
    ext x y
    simp only [Matrix.kroneckerMap_apply,orientationProduct,Matrix.of_apply,amplitudeDensity,Matrix.vecMulVec_apply,
      Pi.star_apply,χ,η,star_mul,star_prod,Finset.prod_mul_distrib]
    ring
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star χ

/-- The complete normalized unused reply average of the actual
source spectator has the original mixed computation and tag reference
in either majority sector. -/
theorem NativeSourceOrientationHistory.graphSpectatorReference_average {S : QFHEScheme}
    {κ L n r m : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (hFit : m ≤ r*r)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (b : Bool) (ψ₀ : QState n) (hNorm : bornWeight ψ₀ = 1) (hInput : X.input = amplitudeDensity ψ₀) :
    let W := Qubits (r*r-m)
    let s := if b then X.graphBankOrientation marks true else X.orientation marks
    let labels (w : W) := nativeSourceGraphSpectatorLabelCompletion hFit (X.graphLabels marks a) w
    (Fintype.card W : ℝ)⁻¹ • ∑ w : W, amplitudeDensity (nativeSourceGraphSpectatorKet hFit marks s (labels w) ψ₀) =
      liveReference W (X.computationReferenceAux marks a) := by
  intro W s labels
  let tag (p : RSPTagVertex r × Fin 8) := X.graphLabels marks a p.1 p.2.succ
  let axis (i : Fin (r*r-m)) := (X.graphLabels marks a (nativeSourceGraphPrefixAddresses hFit (.inr i)) 0).1
  have h := nativeSourceGraphSpectatorKet_average hFit marks s labels tag axis ψ₀ hNorm
    (fun _ _ _ => rfl) (nativeSourceGraphSpectatorLabelCompletion_unused hFit (X.graphLabels marks a))
  let Ω : Matrix (TagMemory n r) (TagMemory n r) ℂ :=
    amplitudeDensity ψ₀ ⊗ₖ (orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (tag p)))
  change (Fintype.card W : ℂ)⁻¹ • ∑ w : W, amplitudeDensity (nativeSourceGraphSpectatorKet hFit marks s (labels w) ψ₀) =
    liveReference W Ω at h
  have hΩ : Ω = X.computationReferenceAux marks a := by
    unfold Ω
    rw [← hInput]
    exact X.graphSpectatorWorkspace marks a b
  rw [hΩ] at h
  ext i j
  have hEntry := congrArg (fun M : Matrix (W × TagMemory n r) (W × TagMemory n r) ℂ => M i j) h
  simpa only [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul] using hEntry

/-- Fixing the unused marked first replies in the positive graph
reference adds their exact mass cost. Together with the active reply
condition there is one factor of two per original marked source site. -/
theorem nativeSourceGraphReference_markedUnused_le {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r))
    (mass : Qubits (r*r-m) → ℝ) (hMass : ∀ w, 0 ≤ mass w) (budget : ℝ)
    (hBudget : (Fintype.card (Qubits (r*r-m)) : ℝ)⁻¹ * ∑ w : Qubits (r*r-m), mass w ≤ budget) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let unused := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    let A := {j : Fin (r*r-m) // j ∉ unused} → Bool
    ∀ (word : ↥unused → Bool),
    (2 : ℝ)^active.card * ((Fintype.card A : ℝ)⁻¹ * ∑ free : A,
      mass (nativeSourceComputationMarkedAnswers unused word free)) ≤ (2 : ℝ)^marks.card * budget := by
  intro addr active unused A word
  have hSplit := nativeSourceOriginalGraphMarkedReplies_card hFit marks
  change active.card + unused.card = marks.card at hSplit
  calc
    _ ≤ (2 : ℝ)^active.card * ((2 : ℝ)^unused.card * ((Fintype.card (Qubits (r*r-m)) : ℝ)⁻¹ *
        ∑ w : Qubits (r*r-m), mass w)) :=
      mul_le_mul_of_nonneg_left (nativeSourceComputation_markedAnswers_average_le unused word mass hMass) (by positivity)
    _ ≤ (2 : ℝ)^active.card * ((2 : ℝ)^unused.card * budget) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget (by positivity)) (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,hSplit]

end QSampVerif.HNTest.NativeLabel
