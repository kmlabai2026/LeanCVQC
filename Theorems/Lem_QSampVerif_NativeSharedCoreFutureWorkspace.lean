import Theorems.Lem_QSampVerif_NativeSharedCoreFullMass

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical BigOperators

/-- The workspace for an unused scheduled cut remains zero through an
arbitrary intervening block of the actual prover and verifier. -/
theorem sharedEval_workspace_through_block {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) (j : Fin rounds)
    (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ P.steps.length+j.val) (past : Transcript) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let site := sharedEvalPlacement M P gates reports rounds j
    ∀ (path : Path Q first count) (ψ : QState Q.n),
      site.WorkspaceZero M.toTM2ComputableAux ψ →
      site.WorkspaceZero M.toTM2ComputableAux (adaptivePath Q next first count path past ψ).2 := by
  intro Q site
  induction count generalizing first past with
  | zero => intro path ψ h; exact h
  | succ count ih =>
    intro path ψ h
    obtain ⟨a,tail⟩ := path
    let step := Q.steps[first]?
    let msg := next past
    let raw := reply step a
    have hStep := appendSharedPipeline_workspace_before M.toTM2ComputableAux P
      (sharedEvalBounds M P.n gates reports) rfl rounds j first (by omega) msg raw ψ h
    change site.WorkspaceZero M.toTM2ComputableAux (rawResponse step msg raw ψ) at hStep
    erw [rawResponse_reply step msg a ψ] at hStep
    exact ih (first+1) (by omega) (past++[(msg,raw)]) tail (response step msg ψ a) hStep

/-- Adding freshness of all future workspaces to the branch invariant
does not remove any of the mass certified by a successful block. -/
theorem sharedEval_good_mass_with_futureWork {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) (next : Transcript → Str) (first count : ℕ)
    (past : Transcript) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    ∀ (ψ : QState Q.n) (good : Transcript → QState Q.n → Prop),
    let clean (_tr : Transcript) (ψ : QState Q.n) :=
      ∀ j : Fin rounds, first+count ≤ P.steps.length+j.val →
        (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux ψ
    clean past ψ →
    (∑ path : Path Q first count,
      let leaf := adaptivePath Q next first count path past ψ
      if good leaf.1 leaf.2 then bornWeight leaf.2 else 0) =
    ∑ path : Path Q first count,
      let leaf := adaptivePath Q next first count path past ψ
      if good leaf.1 leaf.2 ∧ clean leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro Q ψ good clean hReady
  apply Finset.sum_congr rfl
  intro path _
  have hClean : clean (adaptivePath Q next first count path past ψ).1 (adaptivePath Q next first count path past ψ).2 := by
    intro j hj
    exact sharedEval_workspace_through_block M P gates reports rounds j next first count hj past path ψ (hReady j hj)
  simp only [hClean,and_true]

end QSampVerif.NativeEvalProgram
