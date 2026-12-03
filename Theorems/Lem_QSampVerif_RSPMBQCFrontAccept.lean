import Theorems.Lem_QSampVerif_RSPAcceptedPrefixKeys
import Theorems.Lem_QSampVerif_RSPPrivateStage
import Theorems.Lem_QSampVerif_RSPPreparedMBQCFinish

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval

private theorem conjunctionWord_polytime : PolyTimeComputable (fun w : Str => [w.all id]) := by
  have hFold (s : Str) (first : Bool) : s.foldl (fun a b => a && b) first = (first && s.all id) := by
    induction s generalizing first with
    | nil => simp
    | cons b rest ih => simp [ih,Bool.and_assoc]
  have h : (fun w : Str => [w.foldl (fun a b => a && b) true]) = fun w => [w.all id] := by
    funext w
    simp [hFold]
  exact h ▸ FiniteStateReadout.polytime (fun (a b : Bool) => a && b) (fun b => [b]) true

/-- The literal front acceptance is the source verdict and every trap
flag in the original clipped transcript. Source acceptance guarantees
that the private key replay has a complete retained bank. -/
theorem rspMBQCFrontAccept_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan),
        let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let terminalFirst := sourceRounds+mbqcPlanEdgeRounds plans
        let past := tr.take sourceRounds
        let raw := past.map fun row => row.2.take (V.msgBound x)
        let accepted := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m keyTape
        let checks := copies.map fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns
        setup (V.view x tape past) = p.encode → p.Valid →
        p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
        (∀ q ∈ plans, q.Valid) → terminalFirst ≤ tr.length →
        f (rspPreparedMBQCInput sourceRounds terminalFirst m keyTape maskTape (V.view x tape tr) plans) = [accepted && checks.all id] := by
  obtain ⟨source,hSource,hs⟩ := rspPrivateStageAccepted_polytime hS hSetup
  obtain ⟨trap,hTrap,ht⟩ := rspPreparedTrapFlags_polytime hS hSetup
  choose field hField hF using (fun i : Fin 7 => tupField_polytime i)
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => [w.getD 0 false])
  let sourceInput (w : Str) := tup [field 0 w,field 5 w]
  have hSourceInput : PolyTimeComputable sourceInput := (hField 0).tup2 (hField 5)
  let check (w : Str) := [(bit (source (sourceInput w)) ++ trap w).all id]
  have hCheck : PolyTimeComputable check := conjunctionWord_polytime.comp ((hBit.comp (hSource.comp hSourceInput)).append hTrap)
  refine ⟨check,hCheck,?_⟩
  intro V x tape keyTape maskTape tr p hSide plans sourceRounds m copies terminalFirst past raw accepted log keys checks hSetupEq hValid hSetupModes hPlan hFirst
  let view := V.view x tape tr
  let a : Fin 7 → Str := ![unary sourceRounds,unary terminalFirst,unary m,keyTape,maskTape,view,tup (plans.map MBQCCopyPlan.encode)]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hS : source (sourceInput w) = unary accepted.toNat := by
    dsimp only [sourceInput]
    rw [hA 0,hA 5]
    exact hs V p x tape tr sourceRounds hSetupEq hValid
  have hBitEq : bit (source (sourceInput w)) = [accepted] := by
    rw [hS,hb _ (by cases accepted <;> decide)]
    cases accepted <;> rfl
  change [(bit (source (sourceInput w)) ++ trap w).all id] = _
  rw [hBitEq]
  cases hAccept : accepted
  · rfl
  · have hKept : p.modes.length ≤ log.retained.length := by
      exact (rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw hAccept).ge
    have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
      rw [mbqcSourceModes_width]
      simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
    have hM : m ≤ p.modes.length := by
      rw [hSetupModes,rspPaddedModes_length,hArea]
      exact (le_max_right p.defect m).trans (rspGridSide_least _).1
    have hFlags : trap w = checks := ht V x tape keyTape maskTape tr sourceRounds p plans hSetupEq hValid hM hKept hPlan hFirst
    rw [hFlags]
    rfl

end QSampVerif.HNTest
