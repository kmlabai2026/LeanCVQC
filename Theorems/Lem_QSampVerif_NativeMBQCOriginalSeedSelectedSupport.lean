import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedPadReplacement

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows

/-- The opened original graph measurements and the public terminal
correction on one fixed raw graph path. -/
def mbqcOriginalRosterSeedPublicRecord (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (seed : Seed plans) :
    let e := mbqcPlanEdgeRounds plans
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts plans S (V.msgBound x) mode step
    (Rows plans → ZMod 4) × (MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e ×
      FutureUseMasks (fun j => (D j).width) 0 e) := by
  intro e mode step D
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
  let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
  let opened := K ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
    (mbqcOriginalRosterMaskTapeEquiv plans S (V.msgBound x) mode step seed.2).1)
  let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols
  exact ((key opened.1).2,opened.2)

/-- The complete original raw path admits all selected pad words on
the same opened graph and terminal correction. Prescribing the pads
does not change the original graph guard at the final preparation cut. -/
theorem mbqcOriginalRosterSeed_replaceSelectedPads {A : Type*} (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (seed : Seed plans) (selected : A ↪ Rows plans) (p : A → ZMod 2 × ZMod 2) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let pad := mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a
    let publicRecord := mbqcOriginalRosterSeedPublicRecord P plans S V x start hCols a
    let pass (s : Seed plans) :=
      let keys := List.ofFn s.1
      let mask := List.ofFn s.2
      let next := retainedNext plans keys mask V x
      validateCopies plans 0 keys mask V x
        (adaptiveResourceHistory P next start (e+t) (appendPath P start e t a b) []) = true
    ∃ seed' : Seed plans,
      pad seed' ∘ selected = p ∧ publicRecord seed' = publicRecord seed ∧ (pass seed' ↔ pass seed) := by
  intro e t pad publicRecord pass
  let extend := Function.extend selected p (pad seed)
  have hExtend : extend ∘ selected = p := funext fun j => selected.injective.extend_apply p (pad seed) j
  let graphPass (s : Seed plans) :=
    let keys := List.ofFn s.1
    let mask := List.ofFn s.2
    let next := retainedNext plans keys mask V x
    validateCopies plans 0 keys mask V x (adaptiveResourceHistory P next start e a []) = true
  have hPass (s : Seed plans) : pass s ↔ graphPass s := by
    let keys := List.ofFn s.1
    let mask := List.ofFn s.2
    let next := retainedNext plans keys mask V x
    let before := adaptiveResourceHistory P next start e a []
    have hBefore : before.length = e := by
      simpa only [List.length_nil,zero_add] using adaptiveResourceHistory_length P next start e a []
    change validateCopies plans 0 keys mask V x (adaptiveResourceHistory P next start (e+t) (appendPath P start e t a b) []) = true ↔
      validateCopies plans 0 keys mask V x before = true
    rw [adaptiveResourceHistory_appendPath]
    change validateCopies plans 0 keys mask V x (before++(adaptiveRecords P next (start+e) t b before).map Prod.snd) = true ↔ _
    rw [validateCopies_append_after_graph plans keys mask V x before _ hBefore.ge]
  obtain ⟨seed',hPad,hPhase,hOpen,hGraph⟩ := mbqcOriginalRosterSeed_replaceTerminalPads P plans S V x start hCols a seed extend
  have hPad' : pad seed' = extend := hPad
  have hGuard' : graphPass seed' ↔ graphPass seed := hGraph
  have hPublic : publicRecord seed' = publicRecord seed := Prod.ext hPhase hOpen
  exact ⟨seed',(congrArg (fun f => f ∘ selected) hPad').trans hExtend,hPublic,
    (hPass seed').trans (hGuard'.trans (hPass seed).symm)⟩

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
