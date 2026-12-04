import Theorems.Lem_QSampVerif_NativeSourceLowFixedPath
import Theorems.Lem_QSampVerif_NativeSourceGroupedBellMinority
import Theorems.Lem_QSampVerif_NativeSourceLowSignedHistory

set_option autoImplicit false
set_option maxRecDepth 10600
set_option maxHeartbeats 4800000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- Match the actual retained window ranks to the original graph.
The path supplies the exact physical ideal call and marked map at each
rank, with the verifier log read from the same original raw history. -/
noncomputable def orientationHistory (p : NativeSourceLowFixedPath P S κ L windows family) {r : ℕ} [NeZero r]
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (right : Bool) :
    NativeSourceOrientationHistory S κ L P.n r (fun i => NativeSourceMarkedSideKrausIndex S κ L
      (nativeOriginalRetainedStep P windows false i.val)) where
  calls i := (p.retained (Fin.cast hLen.symm i) right).ideal
  defect i := (p.retained (Fin.cast hLen.symm i) right).marked
  copied := fun _ => false
  log := p.log (r*r)
  report := []
  kept := hKeep
  input := input
  input_nonneg := hInput
  finish := 0
  finish_monotone := monotone_const

theorem retained_active (p : NativeSourceLowFixedPath P S κ L windows family) (i : Fin windows.before.length) (right : Bool) :
    (p.retained i right).active = true := by
  rw [p.retained_eq_window]
  exact nativeSourceLowActiveWindowBranch_active P S κ L i.val _ _ p.decode (fun j _ => p.request j) p.anchor p.reference
    _ (family i) right (windows.before.get i).1 (p.history i.val) (p.raw i)

private theorem ideal_keptBranch_side {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choice : NativeSourceChoice) (anchor : Fin 9)
    (family : Option SourceDefectFamily) (history : List NativeSourcePublicRecord)
    (before : Matrix (Qubits n) (Qubits n) ℂ)
    (raw : NativeSourceLowActiveKeptRaw S κ L first next choice.reference family) :
    (nativeSourceLowKeptBranch S κ L first next choice anchor family true history before
      (nativeSourceLowActiveKeptRaw_toRaw family raw)).ideal =
    (nativeSourceLowKeptBranch S κ L first next choice anchor family false history before
      (nativeSourceLowActiveKeptRaw_toRaw family raw)).ideal := by
  cases family with
  | none =>
    obtain ⟨v,r,s⟩ := raw
    rfl
  | some f =>
    obtain ⟨r,s⟩ := raw
    rfl

theorem retained_ideal_side (p : NativeSourceLowFixedPath P S κ L windows family) (i : Fin windows.before.length) :
    (p.retained i true).ideal = (p.retained i false).ideal := by
  rw [p.retained_eq_window,p.retained_eq_window]
  let k := i.val
  let before := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k p.decode (fun j _ => p.request j))
    (windows.before.get i).1 (p.history k) (p.raw i).1
  let c := nativeWindowChoice p.reference p.decode p.anchor (MarkedSourcePrepass.nativeSourceWindowKeptAxes windows p.request) k before.1
  exact ideal_keptBranch_side S κ L _ _ c (p.anchor k) (family i) before.1 before.2 (p.raw i).2

private theorem sourceChronologicalCore_cast (n count other : ℕ) (h : count = other)
    (initial : Density n 0) (T : Density n count)
    (steps : ∀ i : Fin count, Density n i.val →ₗ[ℝ] Density n (i.val+1)) :
    let Y := dependentChronologicalApply (Density n) initial count steps
    let T' := cast (congrArg (Density n) h) T
    let Y' := dependentChronologicalApply (Density n) initial other (fun i => steps (Fin.cast h.symm i))
    referenceMarginal (nativeSourceLiveCore n count) (T * Y * Tᴴ) =
      referenceMarginal (nativeSourceLiveCore n other) (T' * Y' * T'ᴴ) := by
  cases h
  rfl

/-- The density up to the original Bell cut on either positive endpoint
of the low signed expansion, including the original trailing work. -/
noncomputable def positiveCore (p : NativeSourceLowFixedPath P S κ L windows family)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (right : Bool) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let T := p.trailing.2
  let Y := dependentChronologicalApply (Density P.n) input windows.before.length
    (fun i => (p.retained i right).densityLinear (family i))
  referenceMarginal (nativeSourceLiveCore P.n windows.before.length) (T * Y * Tᴴ)

/-- The original signed low-order branch at the Bell cut, prior to
resolving any copied pristine orientations. -/
noncomputable def signedCore (p : NativeSourceLowFixedPath P S κ L windows family)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let T := p.trailing.2
  let Y := dependentChronologicalApply (Density P.n) input windows.before.length
    (fun i => nativeSourceLowSignedBranchLinear (p.retained i false) (p.retained i true) (family i))
  referenceMarginal (nativeSourceLiveCore P.n windows.before.length) (T * Y * Tᴴ)

private theorem pathOrientation_markedOrdinals {r : ℕ} [NeZero r] (hLen : windows.before.length = r*r)
    (marks : Finset (RSPTagVertex r)) (hMark : ∀ i : Fin (r*r),
      (family (Fin.cast hLen.symm i)).isSome = true ↔ (rspTagVertexOrder r).symm i ∈ marks) :
    Finset.univ.filter (fun i => (family (Fin.cast hLen.symm i)).isSome) =
      marks.map (rspTagVertexOrder r).toEmbedding := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,hMark,Finset.mem_map]
  constructor
  · intro hi
    exact ⟨_,hi,(rspTagVertexOrder r).apply_symm_apply i⟩
  · rintro ⟨v,hv,he⟩
    change rspTagVertexOrder r v = i at he
    simpa only [← he,Equiv.symm_apply_apply] using hv

/-- The positive source density equals the fixed original operator
chronology evaluated at the chosen checked labels. -/
theorem positiveCore_eq_orientationDefect (p : NativeSourceLowFixedPath P S κ L windows family) {r : ℕ} [NeZero r]
    (hLen : windows.before.length = r*r) {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (right : Bool)
    (defect : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (hStep : ∀ i : Fin (r*r), (p.retained (Fin.cast hLen.symm i) right).densityLinear (family (Fin.cast hLen.symm i)) =
      nativeSourceFixedHistoryOriginalStep (fun j => (x.calls j).withLabels (x.labels marks a ((rspTagVertexOrder r).symm j)))
        (marks.map (rspTagVertexOrder r).toEmbedding) I defect i) :
    let T := cast (congrArg (Density P.n) hLen) p.trailing.2
    let y : NativeSourceOrientationHistory S κ L P.n r I := {x with defect := defect}
    p.positiveCore x.input right = y.coreDensity marks a T := by
  intro T y
  let V := Density P.n
  let J (j : Fin (r*r)) := (x.calls j).withLabels (x.labels marks a ((rspTagVertexOrder r).symm j))
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let B (i : Fin windows.before.length) := (p.retained i right).densityLinear (family i)
  let B' (i : Fin (r*r)) := nativeSourceFixedHistoryOriginalStep J D I defect i
  have he := sourceChronologicalCore_cast P.n windows.before.length (r*r) hLen x.input p.trailing.2 B
  change p.positiveCore x.input right = referenceMarginal (nativeSourceLiveCore P.n (r*r))
    (T * dependentChronologicalApply V x.input (r*r) (fun i => B (Fin.cast hLen.symm i)) * Tᴴ) at he
  have hEq : (fun i : Fin (r*r) => B (Fin.cast hLen.symm i)) = B' := funext hStep
  rw [hEq] at he
  exact he

theorem positiveCore_eq_orientation (p : NativeSourceLowFixedPath P S κ L windows family) {r : ℕ} [NeZero r]
    (hLen : windows.before.length = r*r) {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (right : Bool)
    (hStep : ∀ i : Fin (r*r), (p.retained (Fin.cast hLen.symm i) right).densityLinear (family (Fin.cast hLen.symm i)) =
      nativeSourceFixedHistoryOriginalStep (fun j => (x.calls j).withLabels (x.labels marks a ((rspTagVertexOrder r).symm j)))
        (marks.map (rspTagVertexOrder r).toEmbedding) I x.defect i) :
    let T := cast (congrArg (Density P.n) hLen) p.trailing.2
    p.positiveCore x.input right = x.coreDensity marks a T :=
  p.positiveCore_eq_orientationDefect hLen x marks a right x.defect hStep

private noncomputable def pathCoreRead (n k : ℕ) (T : Density n k) :
    Density n k →ₗ[ℝ] Matrix (Qubits n) (Qubits n) ℂ where
  toFun Y := referenceMarginal (nativeSourceLiveCore n k) (T * Y * Tᴴ)
  map_add' x y := by
    ext i j
    simp only [referenceMarginal,Matrix.of_apply,Matrix.add_apply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    ext i j
    simp only [referenceMarginal,Matrix.of_apply,Matrix.smul_apply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

/-- The signed physical source density is the sum over its copied
pristine orientation flags. The formula is before the Bell round,
so any actual grouped terminal effect may test this density. -/
theorem signedCore_eq_orientation_sum (p : NativeSourceLowFixedPath P S κ L windows family) {r : ℕ} [NeZero r]
    (hLen : windows.before.length = r*r) {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (hStep : ∀ i : Fin (r*r), let e := Fin.cast hLen.symm i
      nativeSourceLowSignedBranchLinear (p.retained e false) (p.retained e true) (family e) =
        nativeSourceSignedOrientationStep (fun j => (x.calls j).withLabels (x.labels marks a ((rspTagVertexOrder r).symm j)))
          (marks.map (rspTagVertexOrder r).toEmbedding) I x.defect right none i) :
    let T := cast (congrArg (Density P.n) hLen) p.trailing.2
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    p.signedCore x.input = ∑ s : Fin (r*r) → Bool, W •
      ({x with copied := s} : NativeSourceOrientationHistory S κ L P.n r I).signedCoreDensity marks a right T := by
  intro T W
  let V := Density P.n
  let J (j : Fin (r*r)) := (x.calls j).withLabels (x.labels marks a ((rspTagVertexOrder r).symm j))
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let B (i : Fin windows.before.length) := nativeSourceLowSignedBranchLinear (p.retained i false) (p.retained i true) (family i)
  let B' := nativeSourceSignedOrientationStep J D I x.defect right none
  let R := pathCoreRead P.n (r*r) T
  have he := sourceChronologicalCore_cast P.n windows.before.length (r*r) hLen x.input p.trailing.2 B
  change p.signedCore x.input = R (dependentChronologicalApply V x.input (r*r) (fun i => B (Fin.cast hLen.symm i))) at he
  have hEq : (fun i : Fin (r*r) => B (Fin.cast hLen.symm i)) = B' := funext hStep
  have hsum := congrArg R (nativeSourceSignedOrientation_chronological J D I x.defect right x.input)
  rw [map_sum] at hsum
  simp only [map_smul] at hsum
  exact he.trans ((congrArg (fun F => R (dependentChronologicalApply V x.input (r*r) F)) hEq).trans hsum)

private theorem keptOperators_orientationSteps {n count : ℕ}
    (first : ∀ j : Fin count, RoundStep (nativeSourceWidth n j.val)) (i : Fin count)
    (left right : NativeSourceLowKeptBranch S κ L (first i)) (mode : Option SourceDefectFamily)
    (J : ∀ j : Fin count, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n j.val))
    (D : Finset (Fin count)) :
    let I (j : Fin count) := NativeSourceMarkedSideKrausIndex S κ L (first j)
    ∀ (L₀ R₀ : ∀ j : Fin count, I j → Matrix (Qubits (nativeSourceWidth n (j.val+1))) (Qubits (nativeSourceWidth n j.val)) ℂ),
    (i ∈ D ↔ mode.isSome = true) → left.active = true → right.active = true →
    (mode = none → left.ideal = J i ∧ right.ideal = J i) →
    (mode.isSome = true → left.marked = L₀ i ∧ right.marked = R₀ i) →
    left.densityLinear mode = nativeSourceFixedHistoryOriginalStep J D I L₀ i ∧
    right.densityLinear mode = nativeSourceFixedHistoryOriginalStep J D I R₀ i ∧
    nativeSourceLowSignedBranchLinear left right mode = nativeSourceSignedOrientationStep J D I L₀ R₀ none i := by
  intro I L₀ R₀ hD hActive₁ hActive₂ hIdeal hBad
  cases mode with
  | none =>
    have hOutside : i ∉ D := fun hi => by simpa only [Option.isSome_none,Bool.false_eq_true] using hD.mp hi
    obtain ⟨hL,hR⟩ := hIdeal rfl
    refine ⟨?_,?_,?_⟩
    · ext ρ : 1
      change left.density none ρ = _
      simp only [NativeSourceLowKeptBranch.density,hActive₁,if_true,hL,nativeSourceFixedHistoryOriginalStep,if_neg hOutside] <;> rfl
    · ext ρ : 1
      change right.density none ρ = _
      simp only [NativeSourceLowKeptBranch.density,hActive₂,if_true,hR,nativeSourceFixedHistoryOriginalStep,if_neg hOutside] <;> rfl
    · simp only [nativeSourceLowSignedBranchLinear,hL,nativeSourceSignedOrientationStep,if_neg hOutside]
  | some f =>
    have hIn := hD.mpr rfl
    obtain ⟨hL,hR⟩ := hBad rfl
    refine ⟨?_,?_,?_⟩
    · ext ρ : 1
      change left.density (some f) ρ = _
      simp only [NativeSourceLowKeptBranch.density,hActive₁,if_true,hL,nativeSourceFixedHistoryOriginalStep,if_pos hIn] <;> rfl
    · ext ρ : 1
      change right.density (some f) ρ = _
      simp only [NativeSourceLowKeptBranch.density,hActive₂,if_true,hR,nativeSourceFixedHistoryOriginalStep,if_pos hIn] <;> rfl
    · simp only [nativeSourceLowSignedBranchLinear,hL,hR,nativeSourceSignedOrientationStep,if_pos hIn]

/-- Local retained operators determine both the original positive
endpoint and the signed orientation expansion on the same raw path. -/
theorem orientationSteps_of_retainedOperators (p : NativeSourceLowFixedPath P S κ L windows family)
    {r : ℕ} [NeZero r] (hLen : windows.before.length = r*r)
    (x : NativeSourceOrientationHistory S κ L P.n r (fun i => NativeSourceMarkedSideKrausIndex S κ L
      (nativeOriginalRetainedStep P windows false i.val))) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val) →
      Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (hMark : ∀ i : Fin (r*r), (family (Fin.cast hLen.symm i)).isSome = true ↔ (rspTagVertexOrder r).symm i ∈ marks)
    (hIdeal : ∀ i : Fin (r*r), family (Fin.cast hLen.symm i) = none → ∀ b,
      (p.retained (Fin.cast hLen.symm i) b).ideal = (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i)))
    (hLeft : ∀ i : Fin (r*r), (family (Fin.cast hLen.symm i)).isSome = true →
      (p.retained (Fin.cast hLen.symm i) false).marked = x.defect i)
    (hRight : ∀ i : Fin (r*r), (family (Fin.cast hLen.symm i)).isSome = true →
      (p.retained (Fin.cast hLen.symm i) true).marked = right i) :
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
    ∀ i : Fin (r*r), let e := Fin.cast hLen.symm i
    (p.retained e false).densityLinear (family e) = nativeSourceFixedHistoryOriginalStep J D I x.defect i ∧
    (p.retained e true).densityLinear (family e) = nativeSourceFixedHistoryOriginalStep J D I right i ∧
    nativeSourceLowSignedBranchLinear (p.retained e false) (p.retained e true) (family e) =
      nativeSourceSignedOrientationStep J D I x.defect right none i := by
  intro I D J i e
  have hSet := pathOrientation_markedOrdinals (family := family) hLen marks hMark
  have hD : i ∈ D ↔ (family e).isSome = true := by
    change i ∈ marks.map (rspTagVertexOrder r).toEmbedding ↔ _
    rw [← hSet]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,e]
  exact keptOperators_orientationSteps (fun j => nativeOriginalRetainedStep P windows false j.val) i
    (p.retained e false) (p.retained e true) (family e) J D x.defect right hD
    (p.retained_active e false) (p.retained_active e true) (fun he => ⟨hIdeal i he false,hIdeal i he true⟩)
    (fun he => ⟨hLeft i he,hRight i he⟩)

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
