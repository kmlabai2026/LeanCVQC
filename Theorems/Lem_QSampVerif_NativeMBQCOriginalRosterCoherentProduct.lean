import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCoherentProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainProduct

set_option autoImplicit false
set_option maxHeartbeats 7700000
set_option maxRecDepth 9990

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev CopyWord (plans : List MBQCCopyPlan) (i : Fin plans.length) (t : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take t) → Bool
private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- One actual original charged roster cut updates only its addressed
clear-copy vector. Every idle original copy keeps its factor on the
same physical vertices, and the external reference factor is intact. -/
theorem mbqcOriginalRosterCutAt_coherent_clear_product {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (f : MBQCOriginalRosterCharacters plans k) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let i := mbqcOriginalEdgeCopy plans hk
    let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    let input := Equiv.cast (congrArg (CopyWord plans i) (mbqcOriginalCopyProgress_current plans hk).1)
    let output := Equiv.cast (congrArg (CopyWord plans i) (mbqcOriginalCopyProgress_current plans hk).2)
    let idle (j : {j : Fin plans.length // j ≠ i}) :=
      Equiv.cast (congrArg (CopyWord plans j.val) (mbqcOriginalCopyProgress_away plans hk j.val j.property))
    let source : MBQCOriginalRosterCoherentSide n plans S k := ⟨G,mbqcOriginalRosterClearProduct u η,f⟩
    let localSource : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns Unit r :=
      ⟨0,fun p => u i (input.symm p.1),(mbqcOriginalRosterEdgeCharactersBefore plans hk f).1⟩
    ∀ (q : W D × W D) (d : W D) (b : Bool),
    let A := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
    let U := (mbqcOriginalCopyCoherentAdvance localSource cap s raw (mode i) A q d b).clear
    ∃ next : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ,
      (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a source q d b).clear =
        mbqcOriginalRosterClearProduct next η ∧
      next i = (fun w => U (output w,())) ∧
      ∀ j : {j : Fin plans.length // j ≠ i}, next j.val = u j.val ∘ idle j := by
  intro D i r input output idle source localSource q d b A U
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let ref (p : R) := (∏ j : {j : Fin plans.length // j ≠ i}, u j.val (p.1 j)) * η p.2
  let I := Equiv.piSplitAt i (fun j => MBQCOriginalRosterCopyWords plans (k+1) j → ℂ)
  let next := I.symm ((fun w => U (output w,())),fun j => u j.val ∘ idle j)
  have hNext := I.apply_symm_apply ((fun w => U (output w,())),fun j => u j.val ∘ idle j)
  have hAt : next i = fun w => U (output w,()) := congrArg Prod.fst hNext
  have hAway : ∀ j : {j : Fin plans.length // j ≠ i}, next j.val = u j.val ∘ idle j :=
    fun j => congrFun (congrArg Prod.snd hNext) j
  refine ⟨next,?_,hAt,hAway⟩
  let focus := source.focus hk
  let f₀ := (mbqcOriginalRosterEdgeCharactersBefore plans hk f).1
  let work : MBQCOriginalCopyCoherentSide n plans[i].shape.rows plans[i].shape.columns R r :=
    ⟨focus.cipher,fun p => u i (input.symm p.1) * ref p.2,f₀⟩
  have hClear : focus.clear = fun p => u i (input.symm p.1) * ref p.2 := by
    exact mbqcRosterProduct_focusEquiv (U := MBQCOriginalRosterCopyWords plans k) (i := i) input (fun _ => Equiv.refl _) u η
  have hWork : focus = work := by
    change focus = ⟨focus.cipher,_,focus.charge⟩
    rw [← hClear]
  change (mbqcOriginalCopyCoherentAdvance focus cap s raw (mode i) A q d b).clear ∘ F = _
  rw [hWork]
  have hLocal := mbqcOriginalCopyCoherentAdvance_clear_product (S := R) (rows := plans[i].shape.rows)
    (cols := plans[i].shape.columns) (k := r) (mbqcOriginalEdgeCopy_at plans hk) focus.cipher 0
    (fun w => u i (input.symm w)) ref f₀ cap s raw (mode i) A q d b
  change (mbqcOriginalCopyCoherentAdvance work cap s raw (mode i) A q d b).clear =
    fun p => U (p.1,()) * ref p.2 at hLocal
  rw [hLocal]
  have hOutput : mbqcOriginalRosterClearProduct next η ∘ F.symm =
      fun p => next i (output.symm p.1) * ((∏ j : {j : Fin plans.length // j ≠ i}, next j.val ((idle j).symm (p.2.1 j))) * η p.2.2) :=
    mbqcRosterProduct_focusEquiv (U := MBQCOriginalRosterCopyWords plans (k+1)) (i := i) output idle next η
  funext p
  have hOut := congrFun hOutput (F p)
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply,hAt,hAway] at hOut
  exact hOut.symm

end

end QSampVerif
