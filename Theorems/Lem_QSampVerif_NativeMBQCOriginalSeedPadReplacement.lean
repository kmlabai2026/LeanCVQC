import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedGraphGuard

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows

/-- A complete original raw graph path permits any terminal binary pad
table with the same public angle tape, public terminal corrections,
and strict graph verdict. -/
theorem mbqcOriginalRosterSeed_replaceTerminalPads (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (seed : Seed plans) (pads : Rows plans → ZMod 2 × ZMod 2) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let openSeed (s : Seed plans) := K ((mbqcOriginalRosterInputKeysEquiv plans).symm s.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step s.2).1)
    let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols
    let pass (s : Seed plans) :=
      let keys := List.ofFn s.1
      let mask := List.ofFn s.2
      let next := retainedNext plans keys mask V x
      validateCopies plans 0 keys mask V x (adaptiveResourceHistory P next start e a []) = true
    ∃ seed' : Seed plans,
      (key (openSeed seed').1).1 = pads ∧
      (key (openSeed seed').1).2 = (key (openSeed seed).1).2 ∧
      (openSeed seed').2 = (openSeed seed).2 ∧
      (pass seed' ↔ pass seed) := by
  intro e cap mode step raw D K openSeed key pass
  let E := (((mbqcOriginalRosterInputKeysEquiv plans).symm.prodCongr
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step)).trans (Equiv.prodAssoc _ _ _).symm).trans
      (K.prodCongr (Equiv.refl _))
  let new := key.symm (pads,(key (openSeed seed).1).2)
  let seed' := E.symm ((new,(openSeed seed).2),(E seed).2)
  have he : openSeed seed' = (new,(openSeed seed).2) :=
    congrArg Prod.fst (E.apply_symm_apply ((new,(openSeed seed).2),(E seed).2))
  have hKey : key (openSeed seed').1 = (pads,(key (openSeed seed).1).2) :=
    (congrArg (fun u => key u.1) he).trans (key.apply_symm_apply _)
  have hBoth : (openSeed seed').2 = (openSeed seed).2 := by rw [he]
  have hPhase : (key (openSeed seed').1).2 = (key (openSeed seed).1).2 := by rw [hKey]
  refine ⟨seed',congrArg Prod.fst hKey,hPhase,hBoth,?_⟩
  let test : NativePacketReadPath P.n (fun j => (D j).width) := ⟨step,fun _ => [],raw,fun j => (D j).select,fun j => (D j).accept⟩
  have hPass (s : Seed plans) : pass s ↔ test.passes 0 e (openSeed s).2.2 :=
    mbqcOriginalRosterSeedGraphGuard P plans S V x start a s
  rw [hPass seed',hPass seed,hBoth]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
