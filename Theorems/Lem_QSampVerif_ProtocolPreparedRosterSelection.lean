import Theorems.Lem_QSampVerif_ProtocolFourDecoratedForest
import Theorems.Lem_QSampVerif_NativeFourForestSelection

set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 4750000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → Word (jobs[j].resourceRows v) → ℂ

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- Every original CCZ leaf and exactly the surviving root of each
four-ary job is usable after the native Four and decoration stages. -/
def isPreparedLeaf (a : Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)) : Prop :=
  jobs[a.1] = .ccz ∨ a.2.val = 0

def preparedLeaf (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) : Word (jobs[j].resourceRows v) → ℂ :=
  let kind := jobs[j]
  let first := if kind = .ccz then l.val else 0
  let height := if kind = .ccz then 0 else depth
  let pad := distillationReplayKey (kind.distillationOrientation v) (R.originalLeafPads j) first height
  let resource := wordPadMatrix pad *ᵥ kind.plainResourceColumn v (R.originalJobSecret j) π
  if h : kind = .cnotPair then resource ∘ terminalPullback v (congrArg (fun z => z.resourceRows v) h.symm) else resource

private theorem terminalJob_exists (j : Fin jobs.length) (hj : jobs[j] = .cnotPair) :
    ∃ i : Fin (gadgetTerminalJobIndices jobs).length, terminalJob i = j := by
  have hi : j.val ∈ gadgetTerminalJobIndices jobs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr j.isLt,?_⟩
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact decide_eq_true hj
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hi
  exact ⟨⟨i,hi⟩,Fin.ext he⟩

theorem preparedLeaf_ccz (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) (hj : jobs[j] = .ccz) :
    R.preparedLeaf j l = R.originalColumns j l := by
  unfold preparedLeaf
  change (if h : jobs[j] = .cnotPair then _ else _) = _
  have hn : jobs[j] ≠ .cnotPair := by rw [hj]; decide
  rw [dif_neg hn,if_pos hj,if_pos hj,distillationReplayKey_leaf]
  rfl

theorem decoratedColumns_selected (hist : ∀ j : Fin jobs.length, FourTreeNode depth → Fin 3 → Word (jobs[j].resourceRows v))
    (a : Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)) (ha : isPreparedLeaf a) :
    ∃ c : ℂ, decorateRoster (R.columnsThrough hist (rounds jobs depth)) a.1 a.2 = c • R.preparedLeaf a.1 a.2 := by
  obtain ⟨j,l⟩ := a
  by_cases hCCZ : jobs[j] = .ccz
  · have hn : jobs[j] ≠ .cnotPair := by rw [hCCZ]; decide
    refine ⟨1,?_⟩
    rw [decorateRoster_other _ j hn,R.columnsThrough_ccz hist j hCCZ _ le_rfl,R.preparedLeaf_ccz j l hCCZ,one_smul]
  · have hl : l.val = 0 := ha.resolve_left hCCZ
    obtain ⟨s,hs⟩ := R.original_root_column_of_job hist j hCCZ
    have hRoot : R.columnsThrough hist (rounds jobs depth) j l = s •
        (wordPadMatrix (distillationReplayKey (jobs[j].distillationOrientation v) (R.originalLeafPads j) 0 depth) *ᵥ
          jobs[j].plainResourceColumn v (R.originalJobSecret j) π) := by
      have he : l = ⟨0,by rw [jobs[j].realCopies_of_four depth hCCZ]; positivity⟩ := Fin.ext hl
      exact (congrArg (R.columnsThrough hist (rounds jobs depth) j) he).trans hs
    refine ⟨s,?_⟩
    by_cases hCNOT : jobs[j] = .cnotPair
    · obtain ⟨i,hi⟩ := terminalJob_exists j hCNOT
      subst j
      have hLeaf : l = terminalJobRoot (depth := depth) i := Fin.ext hl
      rw [hLeaf] at hRoot ⊢
      rw [decorateRoster_root,hRoot]
      unfold preparedLeaf
      change _ = _ • (if h : jobs[terminalJob i] = .cnotPair then _ else _)
      rw [dif_pos hCNOT,if_neg hCCZ,if_neg hCCZ]
      rfl
    · rw [decorateRoster_other _ j hCNOT,hRoot]
      unfold preparedLeaf
      change _ = _ • (if h : jobs[j] = .cnotPair then _ else _)
      rw [dif_neg hCNOT,if_neg hCCZ,if_neg hCCZ]

/-- On every strict original Four and decoration path, the entire
physical core factors into normalized original authorized resources
and one arbitrary reference independent of all of those live wires. -/
theorem strict_decorated_selected (raw : R.StrictReportArray) (hg : 2*(3*7^v) ≤ gates)
    (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    let afterFour := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep afterFour
    ∃ residual : QState ambient, SupportedAwayFrom (forestSelectedWires R.originalWirePlacement isPreparedLeaf) residual ∧
      ∀ x, decorated x = forestSelectedProduct R.originalWirePlacement isPreparedLeaf R.preparedLeaf x * residual x := by
  intro ψ afterFour decorated
  obtain ⟨hist,hHist⟩ := R.strict_decorated_output raw hg ref
  classical
  let cols := decorateRoster (R.columnsThrough hist (rounds jobs depth))
  have hScale (a : Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)) :
      ∃ scale : ℂ, isPreparedLeaf a → cols a.1 a.2 = scale • R.preparedLeaf a.1 a.2 := by
    by_cases ha : isPreparedLeaf a
    · obtain ⟨scale,h⟩ := R.decoratedColumns_selected hist a ha
      exact ⟨scale,fun _ => h⟩
    · exact ⟨0,fun hh => (ha hh).elim⟩
  choose scale hScale using hScale
  obtain ⟨residual,hSupport,hOut⟩ := fourForestState_select R.originalWirePlacement isPreparedLeaf cols R.preparedLeaf ref scale hScale
  exact ⟨residual,hSupport,fun x => (congrFun hHist x).trans (hOut x)⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
