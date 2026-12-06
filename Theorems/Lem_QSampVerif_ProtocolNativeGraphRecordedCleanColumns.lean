import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCopyProduct
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourierArm
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedTensorRead
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalPadColumns

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection TrapCode PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev I (p : List MBQCCopyPlan) := Fin p.length
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : I p, Fin p[i].shape.rows
private abbrev Vertices (p : List MBQCCopyPlan) := Σ i : I p, MBQCOriginalRosterVertex p 0 i
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- On a surviving literal decoded row, each canonical recorded
factor still supplies the original ideal resource column on every
unflipped real copy outside this arm's genuine source marks. -/
theorem originalRosterGraphRecordedCopyColumns_clean {P : Prover} {S : Type*} [Fintype S] [DecidableEq S]
    {K e z cap start : ℕ} (hv : 1 ≤ v) (fit : mbqcPlanVertices (Plans v d bits π jobs tapes) ≤ K)
    (marks : Finset (Fin K)) :
    let plans := Plans v d bits π jobs tapes
    ∀ (eq : Fin e ↪ Vertices plans) (co : Fin z ↪ Vertices plans),
    (∀ j, let a := eq j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    (∀ j, let a := co j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    ∀ (X : Label e z → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (ν : Label e z) (η : S → ℂ) (r : MBQCOriginalRankedGraphRecord P plans S cap start)
      (hCols : ∀ i : I plans, 0 < plans[i].shape.columns) (b : ℕ → Bool)
      (decoded : NativeFramedOutcomes r.width r.accepts 0 r.count),
    let ψ := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let u := mbqcOriginalRosterSourceFourierSide eq co X ψ ν
    let localFactor (i : I plans) (x : Fin plans[i].shape.rows → Bool) :=
      r.copyFactor hCols b u i (r.decodedCopies decoded i,x)
    r.decodedClear hCols b u η decoded ≠ 0 →
    ∀ (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (a : Leaves d jobs),
      a ∉ R.originalRosterGraphRecordBad marks r.pauli →
      ∃ c : ℂ, R.originalRosterGraphRecordColumns localFactor discarded a.1 a.2 =
        c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  intro plans eq co hEq hCo X ν η r hCols b decoded ψ u localFactor hNonzero discarded a hGood
  let t : MBQCOriginalRankedGraphRecord P plans S cap start := {r with frame := b}
  let out := t.out u decoded
  let E := mbqcOriginalRosterTerminalFlatEquiv plans S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters plans r.last_ge hCols
  let clear := mbqcOriginalTerminalCharacterGauge (F out.charge) *ᵥ (out.clear ∘ E.symm)
  have hActual : clear = r.decodedClear hCols b u η decoded := r.copyFactor_product hCols b u η rfl decoded
  have hArm := R.originalRosterGraphFourierTerminalArm hv fit marks eq co hEq hCo X ν η hCols cap
    (fun k => nativePacketProverStep P (start+k)) r.raw r.pauli r.angle t.frames decoded
  change out.clear = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
    clear = (fun x : (Rows plans → Bool) × S => (∏ i, factor i (fun j => x.1 ⟨i,j⟩)) * η x.2) ∧
      ∀ (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (a : Leaves d jobs),
        a ∉ R.originalRosterGraphRecordBad marks r.pauli →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π at hArm
  rcases hArm with hZero | ⟨factor,hFactor,hColumns⟩
  · have hClear : out.clear ∘ E.symm = 0 := by rw [hZero]; rfl
    have hZ : clear = 0 := by unfold clear; rw [hClear,Matrix.mulVec_zero]
    exact (hNonzero (hActual.symm.trans hZ)).elim
  · let i := R.originalRosterLeafCopyEmbedding a
    obtain ⟨c,hc⟩ := hColumns discarded a hGood
    have hEqProduct : (fun x : (Rows plans → Bool) × S => (∏ j, localFactor j (fun k => x.1 ⟨j,k⟩)) * η x.2) =
        fun x => (∏ j, factor j (fun k => x.1 ⟨j,k⟩)) * η x.2 := hActual.symm.trans hFactor
    obtain ⟨z,hz⟩ := MBQCOriginalRankedGraphRecord.terminalCopyFactor_proportional localFactor factor η hEqProduct hNonzero i
    have hCol : R.originalRosterGraphRecordColumns localFactor discarded a.1 a.2 =
        z • R.originalRosterGraphRecordColumns factor discarded a.1 a.2 := by
      unfold originalRosterGraphRecordColumns mbqcOriginalSelectedLeafColumn
      funext x
      exact congrFun hz _
    refine ⟨z*c,?_⟩
    rw [hCol,hc,smul_smul]

/-- An arbitrary admitted positive tensor branch yields exactly one
original selected column per real leaf and the original scalar from
the discarded clear copies. -/
theorem originalRosterGraphRecordSelectedProduct
    (factor : ∀ i : I (Plans v d bits π jobs tapes),
      (Fin (Plans v d bits π jobs tapes)[i].shape.rows → Bool) → ℂ)
    (a : Drop R.originalRosterTerminalByLeaf → Bool)
    (y : (Σ j : Leaves d jobs, Fin (jobs[j.1].resourceRows v)) → Bool) :
    let selected := R.originalRosterTerminalByLeaf
    (∏ i, factor i (fun j => mbqcOriginalTerminalMergedWord selected a y ⟨i,j⟩)) =
      originalRosterGraphColumnVector (R.originalRosterGraphRecordColumns factor a)
        (R.originalRosterGraphRecordSpectator factor a (fun _ : Unit => 1)) (y,()) := by
  intro selected
  let plans := Plans v d bits π jobs tapes
  let U (j : Leaves d jobs) := Fin (jobs[j.1].resourceRows v)
  let W (i : I plans) := Fin plans[i].shape.rows
  let copy := R.originalRosterLeafCopyEmbedding
  let E := mbqcOriginalTerminalSelectionBasis selected Unit
  let term (i : Drop copy) := factor i.val (fun j => (E.symm (a,(fun _ => false),())).1 ⟨i.val,j⟩)
  have h := mbqcOriginalSelectedLeafProduct U W copy selected R.originalRosterTerminalByLeaf_copy factor
    (fun _ : Unit => (1 : ℂ)) a (y,())
  dsimp only at h
  simp only [mul_one] at h
  have hWord (j : Leaves d jobs) :
      (bitsEquiv (jobs[j.1].resourceRows v)).toFun ((bitsEquiv (jobs[j.1].resourceRows v)).symm (fun a => y ⟨j,a⟩)) =
        (fun a => y ⟨j,a⟩) := (bitsEquiv (jobs[j.1].resourceRows v)).apply_symm_apply _
  unfold originalRosterGraphColumnVector mbqcOriginalTerminalLeafProduct
    originalRosterGraphRecordColumns originalRosterGraphRecordSpectator
  simp only [id_eq,hWord,mul_one]
  refine h.trans ?_
  apply congrArg (fun z : ℂ =>
    (∏ i, mbqcOriginalSelectedLeafColumn U W copy selected factor a i (fun j => y ⟨i,j⟩)) * z)
  apply congrArg (fun xs : Finset (Drop copy) => ∏ i ∈ xs, term i)
  exact congrArg (fun choice : Fintype (Drop copy) => @Finset.univ (Drop copy) choice) (Subsingleton.elim _ _)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
