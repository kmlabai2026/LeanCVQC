import Theorems.Lem_QSampVerif_ProtocolOpaqueBellCallback

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativeFixedTranscript
attribute [local irreducible] protocolScale

/-- After the fixed source tape selects the kept physical banks, the
Bell question itself has no dependence on the secret of any preparation
or on the replies used for the source score. -/
def rspFixedBellRequest {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d r N : ℕ)
    (coins : ℕ → RSPAttemptCoins S κ L bits) : Str :=
  tup [unary r,tup ((rspKeptIndices (rspIndexedChoice C₀ K d coins) K N).map unary)]

theorem rspIndexedLog_tagMessage_eq_fixed {S : QFHEScheme} {κ L bits : ℕ} (C₀ d r N : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) :
    rspVerifierTagMessage r (rspIndexedLog decode C₀ d modes coins reply N) =
      rspFixedBellRequest C₀ modes.length d r N coins := by
  simp only [rspVerifierTagMessage,rspIndexedLog,List.reverse_reverse,List.map_map,rspFixedBellRequest]
  rfl

/-- The exact original verifier uses a single fixed Bell message on
source-accepted histories. A separate physical score flag can enforce
this restriction without controlling the prover's Bell unitary. -/
theorem protocolOriginalBell_eq_fixed {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let raw := tr.map (fun row => row.2.take (V.msgBound x))
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape raw
    tr.length = 2*N → rspAttemptChecks p.calibration p.defect p.modes.length log = true →
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      (rspFixedBellRequest p.calibration p.modes.length p.defect p.side N
        (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape)).take (V.msgBound x) := by
  intro x plans p N raw log hLen hScore
  obtain ⟨_,_,_,hValid,_,_,hRounds,_,_,hSpec⟩ := hFront lam C tape
  have hEarly : tr.length < front.rounds x := by
    change front.rounds x = 2*N+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hRounds
    omega
  have hMessage : front.next (front.view x tape tr) =
      rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw := by
    obtain ⟨hSetup,hAt,_⟩ := hSpec tr
    rw [show raw = tr.map (fun row => row.2.take (front.msgBound x)) by simp only [raw,hCap]]
    exact (hAt hValid).1 (hLen.trans_lt (Nat.lt_succ_self _)) hSetup
  have hRaw : raw.length = 2*N := by simpa only [raw,List.length_map] using hLen
  have hOpaque := rspVerifierNext_after_attempts_of_controlView S p.security p.depth p.bits p.calibration p.defect p.side
    p.modes (sourceFirstDecoder p.evalCode) tape raw log hRaw rfl
  have hTag : rspVerifierTagMessage p.side log = rspFixedBellRequest p.calibration p.modes.length p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape) := by
    unfold log
    rw [rspVerifierPrefixLog_eq_indexed,show raw.length/2 = N by omega]
    exact rspIndexedLog_tagMessage_eq_fixed ..
  rw [hNext lam C tape tr hEarly,hMessage,hOpaque,hScore,if_pos rfl,hTag]

end QSampVerif.HNTest
