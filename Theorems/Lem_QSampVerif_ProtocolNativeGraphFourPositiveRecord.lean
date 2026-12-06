import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourierRead
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowLeaves
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 13600

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] originalRosterTerminalByLeaf originalRosterGraphRecordColumns
  originalRosterGraphRecordSpectator originalRosterGraphColumnVector mbqcOriginalTerminalSelectedOperator

private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : I plans, MBQCOriginalRosterVertex plans 0 i
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Drop {A B : Type*} (embedding : A ↪ B) := {b : B // b ∉ Set.range embedding}
private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes
private abbrev SelectedRows (v d : ℕ) (jobs : List PreparationTreeKind) := Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- A selected product density is read by applying the same observer
to each physical discarded row. -/
theorem originalTerminalSelectedDyads_read {A I S O Y : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    [AddCommMonoid Y] [Module ℂ Y]
    (e : A ↪ I) (pad : Matrix ((A → Bool) × S) ((A → Bool) × S) ℂ)
    (G : (Drop e → Bool) → Matrix O ((A → Bool) × S) ℂ)
    (u : (Drop e → Bool) → (A → Bool) × S → ℂ) (read : Matrix O O ℂ →ₗ[ℂ] Y)
    (enumerate : Fintype (Drop e → Bool)) :
    let _ : Fintype (Drop e → Bool) := enumerate
    read (mbqcOriginalTerminalSelectedDyads e pad G G u u) =
      ∑ z : Drop e → Bool, ∑ a : Drop e → Bool, read (amplitudeDensity (G z *ᵥ (pad *ᵥ u a))) := by
  intro _
  simp only [mbqcOriginalTerminalSelectedDyads,map_sum,amplitudeDensity]
  exact Finset.sum_congr (by ext; simp) fun _ _ => Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The original uniform selected-pad sum may be performed inside
each fixed discarded ciphertext and clear record. -/
theorem originalTerminalSelectedDyads_average_read {A I S O Y J : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O] [Fintype J]
    [AddCommMonoid Y] [Module ℂ Y]
    (e : A ↪ I) (pad : J → Matrix ((A → Bool) × S) ((A → Bool) × S) ℂ)
    (G : (Drop e → Bool) → Matrix O ((A → Bool) × S) ℂ)
    (u : (Drop e → Bool) → (A → Bool) × S → ℂ) (read : J → Matrix O O ℂ →ₗ[ℂ] Y)
    (enumerate : Fintype (Drop e → Bool)) (w : ℂ) :
    let _ : Fintype (Drop e → Bool) := enumerate
    (w • ∑ p, read p (mbqcOriginalTerminalSelectedDyads e (pad p) G G u u)) =
      ∑ z : Drop e → Bool, ∑ a : Drop e → Bool, w • ∑ p, read p (amplitudeDensity (G z *ᵥ (pad p *ᵥ u a))) := by
  intro _
  have h (p : J) := originalTerminalSelectedDyads_read e (pad p) G u (read p) enumerate
  rw [Finset.sum_congr rfl (fun p _ => h p)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The reference trace is the sum of the same pure entering
graph-product weights used by the selected-pad observer. -/
theorem originalTerminalSelectedDyads_average_trace {A I S O J : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O] [Fintype J]
    (e : A ↪ I) (pad : J → Matrix ((A → Bool) × S) ((A → Bool) × S) ℂ)
    (G : (Drop e → Bool) → Matrix O ((A → Bool) × S) ℂ)
    (u : (Drop e → Bool) → (A → Bool) × S → ℂ) (enumerate : Fintype (Drop e → Bool)) (w : ℝ) :
    let _ : Fintype (Drop e → Bool) := enumerate
    w * ∑ p, (mbqcOriginalTerminalSelectedDyads e (pad p) G G u u).trace.re =
      ∑ z : Drop e → Bool, ∑ a : Drop e → Bool, w * ∑ p, bornWeight (G z *ᵥ (pad p *ᵥ u a)) := by
  intro _
  have hBorn (x : O → ℂ) : (amplitudeDensity x).trace.re = bornWeight x := by
    simpa only [refMass,Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_one,Matrix.one_mulVec,amplitudeDensity,bornWeight] using
      refMass_ket x (1 : Matrix O O ℂ)
  have h := congrArg Complex.re (originalTerminalSelectedDyads_average_read e pad G u
    (fun _ => Matrix.traceLinearMap O ℂ ℂ) enumerate (w : ℂ))
  simpa only [Matrix.traceLinearMap_apply,smul_eq_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hBorn] using h

private theorem originalGraphPositiveRead_product {S O Y : Type*}
    [Fintype S] [DecidableEq S] [Fintype O] [AddCommMonoid Y] [Module ℂ Y] {K : ℕ}
    (marks : Finset (Fin K)) :
    let plans := Plans v d bits π jobs tapes
    let selected := R.originalRosterTerminalByLeaf
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let graphBasis := (Rows plans → Bool) × S
    ∀ (pauli : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j) ×
        NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j))
      (τ : Rows plans → ZMod 4) (aux : Matrix S S ℂ) (G : Matrix O graphBasis ℂ)
      (f : Rows plans → MBQCOriginalKeyCharacter) (ψ : graphBasis → ℂ) (η : S → ℂ)
      (read : (SelectedRows v d jobs → ZMod 2 × ZMod 2) → Matrix O O ℂ →ₗ[ℂ] Y),
    let bad := R.originalRosterGraphRecordBad marks pauli
    (ψ = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
      mbqcOriginalTerminalCharacterGauge f *ᵥ ψ = (fun p => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
      ∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) →
    let q (p : SelectedRows v d jobs → ZMod 2 × ZMod 2) := read p
      (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux G G ψ ψ f f)
    let average := (Fintype.card (SelectedRows v d jobs → ZMod 2 × ZMod 2) : ℂ)⁻¹
    let terminal := average • ∑ p, q p
    terminal = 0 ∨
      ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
      (∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) ∧
      let op := mbqcOriginalTerminalSelectedOperator selected τ G f
      let columns := R.originalRosterGraphRecordColumns factor
      let ref := fun a => R.originalRosterGraphRecordSpectator factor a η
      let vec a := originalRosterGraphColumnVector (columns a) (ref a)
      terminal = average • ∑ p, read p (mbqcOriginalTerminalSelectedDyads selected
        (mbqcOriginalTerminalBankPauli p aux) op op vec vec) := by
  intro plans selected _ _ graphBasis pauli τ aux G f ψ η read bad hArm q average terminal
  rcases hArm with hZero | ⟨factor,hFactor,hClean⟩
  · have h (p : SelectedRows v d jobs → ZMod 2 × ZMod 2) : q p = 0 :=
      mbqcOriginalGraphSelectedRead_zero_left selected τ p aux G G _ _ f f hZero (read p)
    have hTotal : (∑ p, q p) = 0 := Finset.sum_eq_zero fun p _ => h p
    exact Or.inl ((congrArg (average • ·) hTotal).trans (smul_zero _))
  refine Or.inr ⟨factor,hClean,?_⟩
  intro op columns ref vec
  have hRead (p : SelectedRows v d jobs → ZMod 2 × ZMod 2) :
      q p = read p (mbqcOriginalTerminalSelectedDyads selected (mbqcOriginalTerminalBankPauli p aux) op op vec vec) :=
    R.originalRosterGraphRecordedOutput τ p aux G G ψ ψ f f factor factor η η hFactor hFactor (read p)
  exact congrArg (average • ·) (Finset.sum_congr rfl fun p _ => hRead p)


/-- One positive original Fourier record averages over the full
selected-pad fiber as a sum of genuine resource product kets. The
discarded ciphertext reply and discarded clear row remain separate. -/
theorem originalRosterGraphFourierPositiveRecord {P : Prover} {S Y : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y] {K e z cap start : ℕ}
    (hv : 1 ≤ v) (fit : mbqcPlanVertices (Plans v d bits π jobs tapes) ≤ K) (marks : Finset (Fin K))
    (eq : Fin e ↪ Vertices (Plans v d bits π jobs tapes)) (co : Fin z ↪ Vertices (Plans v d bits π jobs tapes))
    (hEq : ∀ j, let a := eq j; mbqcCopySourceSlot (Plans v d bits π jobs tapes) fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (hCo : ∀ j, let a := co j; mbqcCopySourceSlot (Plans v d bits π jobs tapes) fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (X : Label e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis (Plans v d bits π jobs tapes) S 0) ℂ)
    (frequency : Label e z) (η : S → ℂ)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (hCols : ∀ i : I (Plans v d bits π jobs tapes), 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (decoded : NativeFramedOutcomes r.width r.accepts 0 r.count) (aux : Matrix S S ℂ)
    (read : (SelectedRows v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y) :
    let plans := Plans v d bits π jobs tapes
    let selected := R.originalRosterTerminalByLeaf
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let bad := R.originalRosterGraphRecordBad marks r.pauli
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let u := mbqcOriginalRosterSourceFourierSide eq co X input frequency
    let out := r.out u decoded
    let _E := mbqcOriginalRosterTerminalFlatEquiv plans S r.last_ge hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans r.last_ge hCols
    let G := r.matrix hCols out
    let f := F out.charge
    let q (p : SelectedRows v d jobs → ZMod 2 × ZMod 2) := read p (r.selectedDiagonal hCols u selected aux decoded p)
    let average := (Fintype.card (SelectedRows v d jobs → ZMod 2 × ZMod 2) : ℂ)⁻¹
    let terminal := average • ∑ p, q p
    terminal = 0 ∨
      ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
      (∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) ∧
      let op := mbqcOriginalTerminalSelectedOperator selected r.correction G f
      let columns := R.originalRosterGraphRecordColumns factor
      let ref := fun a => R.originalRosterGraphRecordSpectator factor a η
      let vec a := originalRosterGraphColumnVector (columns a) (ref a)
      terminal = average • ∑ p, read p (mbqcOriginalTerminalSelectedDyads selected
        (mbqcOriginalTerminalBankPauli p aux) op op vec vec) := by
  intro plans selected _ _ bad input u out E F G f q average terminal
  have hArm := R.originalRosterGraphFourierTerminalArm hv fit marks eq co hEq hCo X frequency η hCols cap
    (fun k => nativePacketProverStep P (start+k)) r.raw r.pauli r.angle r.frames decoded
  change out.clear = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
      mbqcOriginalTerminalCharacterGauge f *ᵥ (out.clear ∘ E.symm) =
        (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
      ∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π at hArm
  refine R.originalGraphPositiveRead_product marks r.pauli r.correction aux G f (out.clear ∘ E.symm) η read ?_
  exact hArm.imp (fun hZero => by rw [hZero]; rfl) id

/-- The same positive graph factorization holds before applying the
observer, so its literal accepted output and its reference trace
use the very same discarded words and graph resource columns. -/
theorem originalRosterGraphFourierPositiveDensity {P : Prover} {S : Type*}
    [Fintype S] [DecidableEq S] {K e z cap start : ℕ}
    (hv : 1 ≤ v) (fit : mbqcPlanVertices (Plans v d bits π jobs tapes) ≤ K) (marks : Finset (Fin K))
    (eq : Fin e ↪ Vertices (Plans v d bits π jobs tapes)) (co : Fin z ↪ Vertices (Plans v d bits π jobs tapes))
    (hEq : ∀ j, let a := eq j; mbqcCopySourceSlot (Plans v d bits π jobs tapes) fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (hCo : ∀ j, let a := co j; mbqcCopySourceSlot (Plans v d bits π jobs tapes) fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (X : Label e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis (Plans v d bits π jobs tapes) S 0) ℂ)
    (frequency : Label e z) (η : S → ℂ)
    (r : MBQCOriginalRankedGraphRecord P (Plans v d bits π jobs tapes) S cap start)
    (hCols : ∀ i : I (Plans v d bits π jobs tapes), 0 < (Plans v d bits π jobs tapes)[i].shape.columns)
    (decoded : NativeFramedOutcomes r.width r.accepts 0 r.count) (aux : Matrix S S ℂ) :
    let plans := Plans v d bits π jobs tapes
    let selected := R.originalRosterTerminalByLeaf
    let bad := R.originalRosterGraphRecordBad marks r.pauli
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let u := mbqcOriginalRosterSourceFourierSide eq co X input frequency
    let out := r.out u decoded
    let _E := mbqcOriginalRosterTerminalFlatEquiv plans S r.last_ge hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans r.last_ge hCols
    let G := r.matrix hCols out
    let f := F out.charge
    let q (p : SelectedRows v d jobs → ZMod 2 × ZMod 2) := r.selectedDiagonal hCols u selected aux decoded p
    (∀ p, q p = 0) ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
      (∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) ∧
      let op := mbqcOriginalTerminalSelectedOperator selected r.correction G f
      let columns := R.originalRosterGraphRecordColumns factor
      let ref := fun a => R.originalRosterGraphRecordSpectator factor a η
      let vec a := originalRosterGraphColumnVector (columns a) (ref a)
      ∀ p, q p = mbqcOriginalTerminalSelectedDyads selected (mbqcOriginalTerminalBankPauli p aux) op op vec vec := by
  intro plans selected bad input u out E F G f q
  have hArm := R.originalRosterGraphFourierTerminalArm hv fit marks eq co hEq hCo X frequency η hCols cap
    (fun k => nativePacketProverStep P (start+k)) r.raw r.pauli r.angle r.frames decoded
  change out.clear = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
      mbqcOriginalTerminalCharacterGauge f *ᵥ (out.clear ∘ E.symm) =
        (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
      ∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π at hArm
  rcases hArm with hZero | ⟨factor,hFactor,hClean⟩
  · have hClear : out.clear ∘ E.symm = 0 := by rw [hZero]; rfl
    exact Or.inl (fun p => mbqcOriginalGraphSelectedRead_zero_left selected r.correction p aux G G _ _ f f hClear LinearMap.id)
  exact Or.inr ⟨factor,hClean,fun p => R.originalRosterGraphRecordedOutput r.correction p aux G G
    (out.clear ∘ E.symm) (out.clear ∘ E.symm) f f factor factor η η hFactor hFactor LinearMap.id⟩

/-- At one literal decoded graph record, the two physical Fourier
arms enter the same selected-pad reader as padded resource products.
Each arm keeps its own original source mark set and clear factors. -/
theorem originalRosterGraphFourierPairedDensity {P : Prover} {S : Type*}
    [Fintype S] [DecidableEq S] {K e₁ z₁ e₂ z₂ cap start : ℕ}
    (hv : 1 ≤ v) (fit : mbqcPlanVertices (Plans v d bits π jobs tapes) ≤ K)
    (marksL marksR : Finset (Fin K)) :
    let plans := Plans v d bits π jobs tapes
    ∀ (eqL : Fin e₁ ↪ Vertices plans) (cpL : Fin z₁ ↪ Vertices plans)
      (eqR : Fin e₂ ↪ Vertices plans) (cpR : Fin z₂ ↪ Vertices plans),
    (∀ j, let a := eqL j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marksL) →
    (∀ j, let a := cpL j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marksL) →
    (∀ j, let a := eqR j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marksR) →
    (∀ j, let a := cpR j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marksR) →
    ∀ (X : Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (Y : Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (ν : Label e₁ z₁) (ω : Label e₂ z₂) (η ξ : S → ℂ) (r : MBQCOriginalRankedGraphRecord P plans S cap start)
      (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
      (decoded : NativeFramedOutcomes r.width r.accepts 0 r.count)
      (l b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count) (aux : Matrix S S ℂ),
    let selected := R.originalRosterTerminalByLeaf
    let badL := R.originalRosterGraphRecordBad marksL r.pauli
    let badR := R.originalRosterGraphRecordBad marksR r.pauli
    let inputL := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let inputR := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) ξ
    let u := mbqcOriginalRosterSourceFourierSide eqL cpL X inputL ν
    let w := mbqcOriginalRosterSourceFourierSide eqR cpR Y inputR ω
    let left := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks decoded l u
    let right := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks decoded b w
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S r.last_ge hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans r.last_ge hCols
    let G := r.matrix hCols left
    let H := r.matrix hCols right
    let f := F left.charge
    let g := F right.charge
    let density (pad : SelectedRows v d jobs → ZMod 2 × ZMod 2) :=
      mbqcOriginalTerminalSelectedCoherentAt selected r.correction pad aux G H (left.clear ∘ E.symm) (right.clear ∘ E.symm) f g
    (∀ pad, density pad = 0) ∨
      ∃ leftFactor rightFactor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
        (∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ badL →
          ∃ c : ℂ, R.originalRosterGraphRecordColumns leftFactor discarded a.1 a.2 =
            c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) ∧
        (∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ badR →
          ∃ c : ℂ, R.originalRosterGraphRecordColumns rightFactor discarded a.1 a.2 =
            c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) ∧
        ∀ pad, density pad = mbqcOriginalTerminalSelectedDyads selected (mbqcOriginalTerminalBankPauli pad aux)
          (mbqcOriginalTerminalSelectedOperator selected r.correction G f)
          (mbqcOriginalTerminalSelectedOperator selected r.correction H g)
          (fun discarded => originalRosterGraphColumnVector (R.originalRosterGraphRecordColumns leftFactor discarded)
            (R.originalRosterGraphRecordSpectator leftFactor discarded η))
          (fun discarded => originalRosterGraphColumnVector (R.originalRosterGraphRecordColumns rightFactor discarded)
            (R.originalRosterGraphRecordSpectator rightFactor discarded ξ)) := by
  intro plans eqL cpL eqR cpR heL hcL heR hcR X Y ν ω η ξ r hCols decoded l b aux
    selected badL badR inputL inputR u w left right E F G H f g density
  have hL := R.originalRosterGraphFourierTerminalArm hv fit marksL eqL cpL heL hcL X ν η hCols cap
    (fun k => nativePacketProverStep P (start+k)) r.raw r.pauli r.angle l decoded
  have hR := R.originalRosterGraphFourierTerminalArm hv fit marksR eqR cpR heR hcR Y ω ξ hCols cap
    (fun k => nativePacketProverStep P (start+k)) r.raw r.pauli r.angle b decoded
  change left.clear = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
    mbqcOriginalTerminalCharacterGauge f *ᵥ (left.clear ∘ E.symm) =
      (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
      ∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ badL →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π at hL
  change right.clear = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
    mbqcOriginalTerminalCharacterGauge g *ᵥ (right.clear ∘ E.symm) =
      (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * ξ p.2) ∧
      ∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ badR →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π at hR
  rcases hL with hZero | ⟨leftFactor,hLeft,hCleanLeft⟩
  · have hClear : left.clear ∘ E.symm = 0 := by rw [hZero]; rfl
    exact Or.inl (fun pad => mbqcOriginalGraphSelectedRead_zero_left selected r.correction pad aux G H _ _ f g hClear LinearMap.id)
  rcases hR with hZero | ⟨rightFactor,hRight,hCleanRight⟩
  · have hClear : right.clear ∘ E.symm = 0 := by rw [hZero]; rfl
    exact Or.inl (fun pad => mbqcOriginalGraphSelectedRead_zero_right selected r.correction pad aux G H _ _ f g hClear LinearMap.id)
  exact Or.inr ⟨leftFactor,rightFactor,hCleanLeft,hCleanRight,fun pad =>
    R.originalRosterGraphRecordedOutput r.correction pad aux G H (left.clear ∘ E.symm) (right.clear ∘ E.symm) f g
      leftFactor rightFactor η ξ hLeft hRight LinearMap.id⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
