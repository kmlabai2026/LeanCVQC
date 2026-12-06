import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedReadFactors

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11700

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation TrapCode PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev U (v : ℕ) {jobs : List PreparationTreeKind} {d : ℕ} (a : Leaves d jobs) :=
  Fin (jobs[a.1].resourceRows v)
private abbrev W (plans : List MBQCCopyPlan) (i : Fin plans.length) := Fin plans[i].shape.rows
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i, W plans i
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes

/-- On the original selected graph chart, the same authenticated
terminal read acts on the exact padded leaf products and carries both
discarded words in its positive or coherent pair. -/
theorem originalRosterGraphRecordedOutput {S O Y : Type*} [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y]
    (τ : Rows (Plans v d bits π jobs tapes) → ZMod 4) (p : (Σ a : Leaves d jobs, U v a) → ZMod 2 × ZMod 2)
    (aux : Matrix S S ℂ)
    (G H : Matrix O (((Rows (Plans v d bits π jobs tapes)) → Bool) × S) ℂ)
    (ψ φ : (((Rows (Plans v d bits π jobs tapes)) → Bool) × S) → ℂ)
    (f g : Rows (Plans v d bits π jobs tapes) → MBQCOriginalKeyCharacter)
    (left right : ∀ i, (W (Plans v d bits π jobs tapes) i → Bool) → ℂ) (η ξ : S → ℂ)
    (hL : mbqcOriginalTerminalCharacterGauge f *ᵥ ψ = fun z => (∏ i, left i (fun r => z.1 ⟨i,r⟩)) * η z.2)
    (hR : mbqcOriginalTerminalCharacterGauge g *ᵥ φ = fun z => (∏ i, right i (fun r => z.1 ⟨i,r⟩)) * ξ z.2)
    (read : Matrix O O ℂ →ₗ[ℂ] Y) :
    let rows := R.originalRosterTerminalByLeaf
    let P := mbqcOriginalTerminalBankPauli p aux
    let leftOp := mbqcOriginalTerminalSelectedOperator rows τ G f
    let rightOp := mbqcOriginalTerminalSelectedOperator rows τ H g
    let arm (factors : ∀ i, (W (Plans v d bits π jobs tapes) i → Bool) → ℂ) (ref : S → ℂ)
        (discarded : Drop rows → Bool) :=
      originalRosterGraphColumnVector (R.originalRosterGraphRecordColumns factors discarded)
        (R.originalRosterGraphRecordSpectator factors discarded ref)
    read (mbqcOriginalTerminalSelectedCoherentAt rows τ p aux G H ψ φ f g) =
      read (mbqcOriginalTerminalSelectedDyads rows P leftOp rightOp (arm left η) (arm right ξ)) := by
  intro rows P leftOp rightOp arm
  let plans := Plans v d bits π jobs tapes
  let U₀ := U (jobs := jobs) (d := d) v
  let W₀ := W plans
  let copy := R.originalRosterLeafCopyEmbedding
  let E := mbqcOriginalTerminalSelectionBasis rows Unit
  let current : Fintype (Drop copy) := inferInstance
  let keptWith (enumerate : Fintype (Drop copy)) (a : Drop rows → Bool) (x : ((Σ l : Leaves d jobs, U₀ l) → Bool) × S)
      (factor : ∀ i, (W₀ i → Bool) → ℂ) (s : S → ℂ) :=
    let _ : Fintype (Drop copy) := enumerate
    (∏ l, mbqcOriginalSelectedLeafColumn U₀ W₀ copy rows factor a l (fun r => x.1 ⟨l,r⟩)) *
      ((∏ i : Drop copy, factor i.val (fun r => (E.symm (a,(fun _ => false),())).1 ⟨i.val,r⟩)) * s x.2)
  let kept := keptWith current
  have hArm (factor : ∀ i, (W₀ i → Bool) → ℂ) (ref : S → ℂ) :
      arm factor ref = fun a x => kept a x factor ref := by
    funext a x
    have hWord (l : Leaves d jobs) :
        (bitsEquiv (jobs[l.1].resourceRows v)).toFun
          ((bitsEquiv (jobs[l.1].resourceRows v)).symm (fun r => x.1 ⟨l,r⟩)) =
            (fun r => x.1 ⟨l,r⟩) :=
      (bitsEquiv (jobs[l.1].resourceRows v)).apply_symm_apply _
    unfold arm originalRosterGraphColumnVector mbqcOriginalTerminalLeafProduct
      originalRosterGraphRecordColumns originalRosterGraphRecordSpectator kept keptWith
    simp only [id_eq,hWord]
    rfl
  have hGeneric (factor : ∀ i, (W₀ i → Bool) → ℂ) (ref : S → ℂ) :
      mbqcOriginalTerminalSelectedLeafVector U₀ W₀ copy rows factor ref = fun a x => kept a x factor ref := by
    funext a x
    unfold mbqcOriginalTerminalSelectedLeafVector kept keptWith
    apply congrArg (fun z : ℂ =>
      (∏ l, mbqcOriginalSelectedLeafColumn U₀ W₀ copy rows factor a l (fun r => x.1 ⟨l,r⟩)) * (z * ref x.2))
    apply congrArg (fun xs : Finset (Drop copy) =>
      ∏ i ∈ xs, factor i.val (fun r => (E.symm (a,(fun _ => false),())).1 ⟨i.val,r⟩))
    exact congrArg (fun choice : Fintype (Drop copy) => @Finset.univ (Drop copy) choice) (Subsingleton.elim _ _)
  have hProduct (factor : ∀ i, (W₀ i → Bool) → ℂ) (ref : S → ℂ) :
      arm factor ref = mbqcOriginalTerminalSelectedLeafVector U₀ W₀ copy rows factor ref :=
    (hArm factor ref).trans (hGeneric factor ref).symm
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged,hL,hR,hProduct left η,hProduct right ξ]
  exact congrArg read (mbqcOriginalTerminalSelectedGauged_leafVectors U₀ W₀ copy rows
    (R.originalRosterTerminalByLeaf_copy) P leftOp rightOp left right η ξ)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
