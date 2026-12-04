import Theorems.Lem_QSampVerif_NativeSourceMarkedPairMass
import Theorems.Lem_QSampVerif_RSPMarkedStaticRequest
import Theorems.Lem_QSampVerif_StoppedDefect

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Retained calls before the last mark use their ideal operation at
unmarked positions. After the last mark the original real calls resume. -/
noncomputable def nativeStoppedMarkedMode {K : ℕ} (A : Finset (Fin K))
    (family : ↥A → SourceDefectFamily) (i : Fin K) : Bool ⊕ SourceDefectFamily :=
  if h : i ∈ A then .inr (family ⟨i,h⟩) else .inl (decide (∃ j ∈ A, i < j))

/-- A physical tape with exactly the designated marks generates the
same substitutions, in the actual retained-call order. -/
theorem nativeStoppedMarkedMode_eq_static {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (tape : RSPMarkedTape K)
    (hMark : ∀ i, tape.marks i = decide (i ∈ A))
    (hFamily : ∀ i : ↥A, tape.families i.val = some (family i)) (i : Fin K) :
    tape.substitution d i.val = match nativeStoppedMarkedMode A family i with
      | .inl b => if b then .ideal else .real
      | .inr f => .paired f := by
  let earlier := A.filter fun j => j < i
  have hCount : SourceCounters.tapeCount tape.marks i.val = earlier.card := by
    unfold SourceCounters.tapeCount
    calc
      _ = ∑ j : Fin K, if j ∈ earlier then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j < i <;> by_cases hj : j ∈ A <;> simp [earlier,h,show j.val < i.val ↔ j < i from Iff.rfl,hj,hMark]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hSmall : earlier.card < d ↔ ∃ j ∈ A, ¬j < i := by
    rw [← hA]
    constructor
    · intro h
      by_contra he
      have hFull : earlier = A := by
        apply Finset.filter_eq_self.mpr
        intro j hj
        exact Classical.byContradiction (fun hn => he ⟨j,hj,hn⟩)
      rw [hFull] at h
      exact (lt_irrefl _) h
    · rintro ⟨j,hj,hn⟩
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _,fun he => hn ?_⟩
      exact (Finset.mem_filter.mp (show j ∈ earlier from he.symm ▸ hj)).2
  unfold RSPMarkedTape.substitution RSPMarkedTape.familyAt SourceCounters.nextTapeMark
  rw [if_pos i.isLt,dif_pos i.isLt,dif_pos i.isLt,hCount]
  by_cases hi : i ∈ A
  · have hBefore : earlier.card < d := hSmall.mpr ⟨i,hi,lt_irrefl _⟩
    simp [nativeStoppedMarkedMode,sourceSubstitution,hi,hMark,hFamily ⟨i,hi⟩,hBefore]
  · have hBeyond : earlier.card < d ↔ ∃ j ∈ A, i < j := by
      rw [hSmall]
      constructor
      · rintro ⟨j,hj,h⟩
        have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
        exact ⟨j,hj,lt_of_le_of_ne (le_of_not_gt h) hne⟩
      · exact fun ⟨j,hj,h⟩ => ⟨j,hj,not_lt_of_ge h.le⟩
    by_cases h : earlier.card < d
    · simp [nativeStoppedMarkedMode,sourceSubstitution,hi,hMark,h,hBeyond.mp h]
    · have hNone : ¬ ∃ j ∈ A, i < j := fun he => h (hBeyond.mpr he)
      simp only [nativeStoppedMarkedMode,sourceSubstitution,dif_neg hi,if_neg h,hNone,decide_false,
        Bool.false_eq_true,if_false]

/-- A side contributes one failure exactly where the selected family
requires its bad projector. These counts refer only to surviving sides. -/
def nativeMarkedFamilyFailures {K : ℕ} (A : Finset (Fin K)) (family : ↥A → SourceDefectFamily)
    (right : Bool) : ℕ :=
  ∑ i : ↥A, let pair := sourceDefectPair (family i).2
    if (if right then pair.2 else pair.1) then 0 else 1

theorem nativeMarkedFamilyFailures_cover {K : ℕ} (A : Finset (Fin K))
    (family : ↥A → SourceDefectFamily) :
    A.card ≤ nativeMarkedFamilyFailures A family false + nativeMarkedFamilyFailures A family true := by
  unfold nativeMarkedFamilyFailures
  rw [← Finset.sum_add_distrib]
  calc
    A.card = ∑ _ : ↥A, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      generalize (family i).2 = pair
      fin_cases pair <;> decide

/-- A selected mark set of the prescribed count with one family per mark. -/
abbrev StoppedMarkedTerm (K d : ℕ) :=
  Σ A : ↥((Finset.univ : Finset (Fin K)).powersetCard d), ↥A.val → SourceDefectFamily

theorem sum_stoppedMarkedTerm {K d : ℕ} {E : Type*} [AddCommMonoid E]
    (g : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → E) :
    (∑ a : StoppedMarkedTerm K d, g a.1.val a.2) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily, g A f := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_attach ((Finset.univ : Finset (Fin K)).powersetCard d)
    (fun A => ∑ f : ↥A → SourceDefectFamily, g A f)

/-- The physical mark law for one selected family on each marked
position, after summing out the unused family draws at unmarked calls. -/
theorem nativeStoppedMarkedWeight_eq {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (r : ℝ) :
    (∏ i : Fin K, if h : i ∈ A then r * (|sourceDefectCoefficient (family ⟨i,h⟩)| / 63) else 1-r) =
      (r^d * (1-r)^(K-d) / 63^d) * |∏ i : ↥A, sourceDefectCoefficient (family i)| := by
  let c (i : Fin K) := if h : i ∈ A then sourceDefectCoefficient (family ⟨i,h⟩) else 0
  have hD (i : Fin K) : (if h : i ∈ A then r * (|sourceDefectCoefficient (family ⟨i,h⟩)| / 63) else 1-r) =
      if i ∈ A then r * (|c i| / 63) else 1-r := by
    by_cases h : i ∈ A <;> simp [h,c]
  simp only [hD]
  rw [stopped_defect_mark_probability Finset.univ A (Finset.subset_univ A) r 63 c,hA,
    Finset.card_univ,Fintype.card_fin]
  congr 2
  symm
  change (∏ i ∈ A.attach, sourceDefectCoefficient (family i)) = ∏ i ∈ A, c i
  calc
    _ = ∏ i ∈ A.attach, c i := by
      apply Finset.prod_congr rfl
      intro i _
      simp [c,i.property]
    _ = _ := Finset.prod_attach _ _

/-- Bound the exact stopped high sum of the original window execution
by the two physically marked endpoint moments, with their common
coefficient conversion and the failures on both surviving sides. -/
theorem nativeSourceStoppedMarked_observable_bound
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef)
    (d : ℕ) (r s B : ℝ) (hr : 0 < r) (hrOne : r < 1) (hs : 0 ≤ s) (hB : 0 ≤ B) :
    let K := windows.before.length
    let high := (Finset.univ : Finset (Fin K)).powersetCard d
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let finish := nativeSourceHistoryObservable P.n K effect
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L
      (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request)
    let weight (A : Finset (Fin K)) (f : ↥A → SourceDefectFamily) := ∏ i : ↥A, sourceDefectCoefficient (f i)
    let markFactor := r^d * (1-r)^(K-d) / (63 : ℝ)^d
    let paths A f := nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ ψ
      (nativeStoppedMarkedMode A f)
    let value A f := F (fun i => match nativeStoppedMarkedMode A f i with
      | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := b}) i.val
      | .inr family => nativeSourceFamilyTransform S κ L first next choose i.val family)
    (∀ right : Bool, (∑ A ∈ high, ∑ f : ↥A → SourceDefectFamily,
      markFactor * |weight A f| * Real.exp (s * nativeMarkedFamilyFailures A f right) *
        nativeSourcePairedSideMass effect (paths A f) right) ≤ B) →
    |∑ A ∈ high, ∑ f : ↥A → SourceDefectFamily, weight A f * value A f| ≤
      Real.exp (-s * d / 2) / markFactor * B := by
  intro K high first next finish F weight markFactor paths value hMom
  let T := StoppedMarkedTerm K d
  let c (a : T) := weight a.1.val a.2
  let X (a : T) := value a.1.val a.2
  let mass (right : Bool) (a : T) := nativeSourcePairedSideMass effect (paths a.1.val a.2) right
  let fail (right : Bool) (a : T) : ℝ := nativeMarkedFamilyFailures a.1.val a.2 right
  have hSides (a : T) : 0 ≤ mass false a ∧ 0 ≤ mass true a ∧
      ‖X a‖ ≤ Real.sqrt (mass false a * mass true a) := by
    have hPath := nativeSourceMarkedPairWindows_density P S κ L windows anchor decode request choose ψ ψ
      (nativeStoppedMarkedMode a.1.val a.2)
    change nativeSourcePairedDensity P.n K (paths a.1.val a.2) = _ at hPath
    have hX := congrArg finish hPath
    change finish (nativeSourcePairedDensity P.n K (paths a.1.val a.2)) = X a at hX
    have hPos := nativeSourceMarkedPairWindows_nonneg P S κ L windows anchor decode request choose ψ ψ
      (nativeStoppedMarkedMode a.1.val a.2)
    have h := nativeSourcePairedHistory_observable_le effect hEffect (paths a.1.val a.2) hPos
    change 0 ≤ mass false a ∧ 0 ≤ mass true a ∧
      |finish (nativeSourcePairedDensity P.n K (paths a.1.val a.2))| ≤
        Real.sqrt (mass false a * mass true a) at h
    rw [hX] at h
    simpa only [Real.norm_eq_abs] using h
  have hFailure (a : T) : (d : ℝ) ≤ fail false a + fail true a := by
    have hCard : a.1.val.card = d := (Finset.mem_powersetCard.mp a.1.property).2
    have h := nativeMarkedFamilyFailures_cover a.1.val a.2
    rw [hCard] at h
    dsimp only [fail]
    exact_mod_cast h
  have hMoment (right : Bool) :
      (∑ a : T, markFactor * |c a| * Real.exp (s * fail right a) * mass right a) ≤ B := by
    exact (sum_stoppedMarkedTerm (fun A f => markFactor * |weight A f| *
      Real.exp (s * nativeMarkedFamilyFailures A f right) * nativeSourcePairedSideMass effect (paths A f) right)).trans_le
      (hMom right)
  have hMark : 0 < markFactor := by
    unfold markFactor
    positivity [sub_pos.mpr hrOne]
  have h := stopped_defect_bound_of_physical_sides (Finset.univ : Finset T) c X
    (mass false) (mass true) (fail false) (fail true) d s markFactor B hs hMark hB
    (fun a => (hSides a).1) (fun a => (hSides a).2.1) (fun a _ => (hSides a).2.2)
    (fun a _ => hFailure a) (hMoment false) (hMoment true)
  simp only [Real.norm_eq_abs,smul_eq_mul,c,X] at h
  have hSum := sum_stoppedMarkedTerm (d := d) (fun A f => weight A f * value A f)
  rwa [hSum] at h

/-- Charge the stopped sum after averaging the original private setup and
later tape. The two moments average over the private setup as well, so
no bound is needed on an experiment conditioned on its future coins. -/
theorem nativeSourceStoppedMarked_average_observable_bound {Θ : Type*} [Fintype Θ]
    (P : Prover) (S : QFHEScheme) (κ L K d : ℕ) (windows : Θ → RSPKeepWindows)
    (anchor : Θ → ℕ → Fin 9) (decode : Θ → RSPFirstDecoder)
    (request : Θ → ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : Θ → ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (effect : Θ → List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ θ h, (effect θ h).PosSemidef) (tapeWeight : Θ → ℝ) (hTape : ∀ θ, 0 ≤ tapeWeight θ)
    (r s B : ℝ) (hr : 0 < r) (hrOne : r < 1) (hs : 0 ≤ s) (hB : 0 ≤ B) :
    let length (θ : Θ) := (windows θ).before.length
    let high (θ : Θ) := (Finset.univ : Finset (Fin (length θ))).powersetCard d
    let weight (θ : Θ) (A : Finset (Fin (length θ))) (f : ↥A → SourceDefectFamily) :=
      tapeWeight θ * ∏ i : ↥A, sourceDefectCoefficient (f i)
    let markFactor := r^d * (1-r)^(K-d) / (63 : ℝ)^d
    let paths (θ : Θ) (A : Finset (Fin (length θ))) (f : ↥A → SourceDefectFamily) :=
      nativeSourceMarkedPairWindows P S κ L (windows θ) (anchor θ) (decode θ) (request θ) (choose θ) ψ ψ
        (nativeStoppedMarkedMode A f)
    let value (θ : Θ) (A : Finset (Fin (length θ))) (f : ↥A → SourceDefectFamily) :=
      nativeSourceHistoryObservable P.n (length θ) (effect θ)
        (nativeSourcePairedDensity P.n (length θ) (paths θ A f))
    (∀ right : Bool, (∑ θ, ∑ A ∈ high θ, ∑ f : ↥A → SourceDefectFamily,
      markFactor * (tapeWeight θ * |∏ i : ↥A, sourceDefectCoefficient (f i)|) *
        Real.exp (s * nativeMarkedFamilyFailures A f right) *
        nativeSourcePairedSideMass (effect θ) (paths θ A f) right) ≤ B) →
    |∑ θ, ∑ A ∈ high θ, ∑ f : ↥A → SourceDefectFamily, weight θ A f * value θ A f| ≤
      Real.exp (-s * d / 2) / markFactor * B := by
  intro length high weight markFactor paths value hMom
  let T := Σ θ : Θ, StoppedMarkedTerm (length θ) d
  let c (a : T) := weight a.1 a.2.1.val a.2.2
  let X (a : T) := value a.1 a.2.1.val a.2.2
  let mass (right : Bool) (a : T) := nativeSourcePairedSideMass (effect a.1) (paths a.1 a.2.1.val a.2.2) right
  let fail (right : Bool) (a : T) : ℝ := nativeMarkedFamilyFailures a.2.1.val a.2.2 right
  have hSides (a : T) : 0 ≤ mass false a ∧ 0 ≤ mass true a ∧
      ‖X a‖ ≤ Real.sqrt (mass false a * mass true a) := by
    have hPos := nativeSourceMarkedPairWindows_nonneg P S κ L (windows a.1) (anchor a.1) (decode a.1)
      (request a.1) (choose a.1) ψ ψ (nativeStoppedMarkedMode a.2.1.val a.2.2)
    simpa only [Real.norm_eq_abs] using nativeSourcePairedHistory_observable_le (effect a.1) (hEffect a.1)
      (paths a.1 a.2.1.val a.2.2) hPos
  have hFailure (a : T) : (d : ℝ) ≤ fail false a + fail true a := by
    have hCard : a.2.1.val.card = d := (Finset.mem_powersetCard.mp a.2.1.property).2
    have h := nativeMarkedFamilyFailures_cover a.2.1.val a.2.2
    rw [hCard] at h
    dsimp only [fail]
    exact_mod_cast h
  have hMoment (right : Bool) :
      (∑ a : T, markFactor * |c a| * Real.exp (s * fail right a) * mass right a) ≤ B := by
    rw [show (∑ a : T, markFactor * |c a| * Real.exp (s * fail right a) * mass right a) =
      ∑ θ, ∑ a : StoppedMarkedTerm (length θ) d,
        markFactor * |weight θ a.1.val a.2| * Real.exp (s * nativeMarkedFamilyFailures a.1.val a.2 right) *
          nativeSourcePairedSideMass (effect θ) (paths θ a.1.val a.2) right from Fintype.sum_sigma _]
    have hReindex := Finset.sum_congr (rfl : (Finset.univ : Finset Θ) = Finset.univ) fun θ _ =>
      sum_stoppedMarkedTerm (d := d) (fun A f =>
      markFactor * |weight θ A f| * Real.exp (s * nativeMarkedFamilyFailures A f right) *
        nativeSourcePairedSideMass (effect θ) (paths θ A f) right)
    rw [hReindex]
    simpa only [weight,abs_mul,abs_of_nonneg (hTape _)] using hMom right
  have hMark : 0 < markFactor := by
    unfold markFactor
    positivity [sub_pos.mpr hrOne]
  have h := stopped_defect_bound_of_physical_sides (Finset.univ : Finset T) c X
    (mass false) (mass true) (fail false) (fail true) d s markFactor B hs hMark hB
    (fun a => (hSides a).1) (fun a => (hSides a).2.1) (fun a _ => (hSides a).2.2)
    (fun a _ => hFailure a) (hMoment false) (hMoment true)
  simp only [Real.norm_eq_abs,smul_eq_mul] at h
  have hSum : (∑ a : T, c a * X a) =
      ∑ θ, ∑ A ∈ high θ, ∑ f : ↥A → SourceDefectFamily, weight θ A f * value θ A f := by
    rw [show (∑ a : T, c a * X a) = ∑ θ, ∑ a : StoppedMarkedTerm (length θ) d,
      weight θ a.1.val a.2 * value θ a.1.val a.2 from Fintype.sum_sigma _]
    exact Finset.sum_congr rfl fun θ _ => sum_stoppedMarkedTerm (d := d) (fun A f => weight θ A f * value θ A f)
  rwa [hSum] at h

end QSampVerif.HNTest.NativeLabel
