import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedPrior
import Theorems.Lem_QSampVerif_ProtocolTargetRosterWire
import Theorems.Lem_QSampVerif_HNQuestionDecoding

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale protocolCCZRecordedKeys

/-- Common packet placement and selected keys for the actual logical target. -/
structure TargetAcceptedLayout (v depth ambient lam : ℕ) (C : TargetCircuit) where
  bits : ℕ
  base : ℕ
  sourceRounds : ℕ
  perm : Equiv.Perm (Fin (3*7^v))
  tapes : List Str
  keys : List Str
  tapesLength : (protocolPreparationJobs lam C).length = tapes.length
  dataFits : base+mbqcPlanVertices (preparationRosterPlans v depth bits perm (protocolPreparationJobs lam C) tapes) ≤ ambient
  keysFit : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits perm
    (protocolPreparationJobs lam C) tapes)).map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length
  keyDigits : ∀ w ∈ keys, w.length ≤ 2

namespace TargetAcceptedLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (B : TargetAcceptedLayout v depth ambient lam C)

noncomputable def roster : List Str :=
  let jobs := protocolPreparationJobs lam C
  let plans := preparationRosterPlans v depth B.bits B.perm jobs B.tapes
  let reveals := preparationRosterRevealRows v depth B.bits B.perm jobs B.tapes
  preparationSelectedRosterBank v B.base jobs reveals (mbqcVerifierCopies 0 0 B.sourceRounds plans) B.keys

noncomputable def place : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient :=
  preparationRosterWirePlacement v depth B.bits B.base ambient B.sourceRounds B.perm
    (protocolPreparationJobs lam C) B.tapes B.keys B.tapesLength B.dataFits B.keysFit

end TargetAcceptedLayout

/-- The accepted target chart retains the original prepared forest's
actual public geometry and literal terminal key bytes. -/
def TargetAcceptedLayout.MatchesFourData {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (bits base sourceRounds : ℕ)
    (perm : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str) : Prop :=
  B.bits = bits ∧ B.base = base ∧ B.sourceRounds = sourceRounds ∧
    B.perm = perm ∧ B.tapes = tapes ∧ B.keys = keys

namespace HNTest.NativeMeasurement

/-- The accepted preparation reports recover the concrete global layout
used by the fixed typed run, including when the CCZ root list is empty. -/
theorem targetAcceptedLayout_fromFront_original {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hMsg : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    ∀ (R : NativeCCZRun v depth ambient),
      front.rounds x ≤ tr.length →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
      bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      ∃ B : TargetAcceptedLayout v depth ambient lam C,
        B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
        B.base = (physicalBase x).length ∧ preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes =
          protocolRosterPlansFromTape lam C (offset x).length tape ∧
        let plans := protocolRosterPlansFromTape lam C (offset x).length tape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
          (2*rspAttemptCount p.calibration p.modes.length p.defect+1)
          (protocolPrivatePermutation lam C (offset x).length tape)
          (protocolPreparationRunTapes lam C (offset x).length tape)
          (protocolCCZRecordedKeys S V lam C (offset x).length tape tr p) := by
  intro x μ v depth ambient R hLen hPass hBank
  obtain ⟨hGeometry,hBase,hFit⟩ := hLayout lam C
  let boundary := (offset x).length
  let bits := protocolCoinPrecision μ
  let base := (physicalBase x).length
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
  let π := protocolPrivatePermutation lam C boundary tape
  let tapes := protocolPreparationRunTapes lam C boundary tape
  let keys := protocolCCZRecordedKeys S V lam C boundary tape tr p
  have hData : base+mbqcPlanVertices plans ≤ ambient := hFit tape
  have hKeys : ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length :=
    (protocolCCZRecordedKeys_length S V lam C boundary tape tr p).ge
  have hPlans : preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes = plans := rfl
  have hReveals : preparationRosterRevealRows v depth bits π (protocolPreparationJobs lam C) tapes =
      protocolPreparationRevealRows lam C boundary tape := rfl
  have hFits : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient := by
    rw [hPlans]
    exact hData
  have hKeysFit : ((mbqcVerifierCopies 0 0 sourceRounds
        (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length := by
    rw [hPlans]
    exact hKeys
  let B : TargetAcceptedLayout v depth ambient lam C :=
    ⟨bits,base,sourceRounds,π,tapes,keys,(protocolPreparationRunTapes_length lam C boundary tape).symm,hFits,hKeysFit,
      fun w hw => (protocolCCZRecordedKeys_width S V lam C boundary tape tr p w hw).le⟩
  obtain ⟨hOffset,hBank'⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hMsg lam C tape tr base ambient
    hGeometry hBase hData hLen hPass
  have hFullBank : bank (V.view x tape tr) = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    unfold TargetAcceptedLayout.roster
    dsimp only [B]
    rw [hReveals,hPlans]
    exact hBank'
  have hEq : [wireList (List.ofFn B.perm),tup B.roster] =
      [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] :=
    tup_inj (hFullBank.symm.trans hBank)
  have hPerm : wireList (List.ofFn B.perm) = wireList (List.ofFn (flatTrapPermutation R.π)) :=
    congrArg (fun l : List Str => l.headD []) hEq
  have hRoster : tup B.roster = tup R.roster := congrArg (fun l : List Str => l.getD 1 []) hEq
  refine ⟨B,preparationPermutation_eq_of_code hPerm,tup_inj hRoster,hOffset,rfl,hPlans,?_⟩
  change B.MatchesFourData bits base sourceRounds π tapes keys
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The accepted preparation reports recover the concrete global layout
used by the fixed typed run, including when the CCZ root list is empty. -/
theorem targetAcceptedLayout_fromFront_active {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hMsg : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    ∀ (R : NativeCCZRun v depth ambient),
      front.rounds x ≤ tr.length →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
      bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      ∃ B : TargetAcceptedLayout v depth ambient lam C,
        B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
        B.base = (physicalBase x).length ∧ preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes =
          protocolRosterPlansFromTape lam C (offset x).length tape := by
  intro x μ v depth ambient R hLen hPass hBank
  obtain ⟨B,hPerm,hRoster,hOffset,hBase,hPlans,_⟩ :=
    targetAcceptedLayout_fromFront_original hFront hAuth hLayout hMsg lam C tape tr R hLen hPass hBank
  exact ⟨B,hPerm,hRoster,hOffset,hBase,hPlans⟩

/-- The accepted roster and private permutation are the ones used by the
literal Section 10 state. -/
theorem targetAcceptedLayout_fromFront {S : QFHEScheme} {b : ℕ}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {front V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hMsg : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    ∀ (R : NativeCCZRun v depth ambient),
      front.rounds x ≤ tr.length →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
      bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      ∃ B : TargetAcceptedLayout v depth ambient lam C,
        B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length := by
  intro x μ v depth ambient R hLen hPass hBank
  obtain ⟨B,hPerm,hRoster,hOffset,_,_⟩ := targetAcceptedLayout_fromFront_active hFront hAuth hLayout hMsg lam C tape tr R hLen hPass hBank
  exact ⟨B,hPerm,hRoster,hOffset⟩

end HNTest.NativeMeasurement
end QSampVerif
