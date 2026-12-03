import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInvariant
import Theorems.Lem_QSampVerif_NativeSharedCoreFutureWorkspace

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ NativeEvalProgram HNTest.NativeMeasurement

/-- The exact live-table fold run by the original target verifier. -/
noncomputable def targetLiteralLive (context retained seed hStep cStep : Str → Str)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (tr : Transcript) (i : ℕ) : Option Str :=
  let view := V.view (commonInput lam C) tape tr
  let advance (tag : Bool) (payload table : Str) :=
    targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
  (targetLiveCompiledInstructions lam C i (tup [context view,retained view])).foldl
    (targetLiveAdvance advance) (some (seed view))

/-- The original controller and the physical core share one authenticated
live table at the gate cut. Workspace translations affect only the
appended interpreter, even when earlier replies are retained there. -/
def TargetLiteralGateState {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) {v depth lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin P.n)
    (resource : Fin (compiledTargetWord lam C).length → QState P.n)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin P.n))
    (π : Equiv.Perm (Positions v)) (live : Transcript → ℕ → Option Str)
    (base : Transcript) (i : ℕ) (tr : Transcript) (state : QState (sharedEvalWidth M P gates reports rounds)) : Prop :=
  let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
  base <+: tr ∧ tr.length = base.length+targetReadGateStart lam C i ∧
  ∃ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (φ : QState P.n)
    (mask : Qubits (sharedEvalWidth M P gates reports rounds)),
    live tr i = some (tup (chart.rows global keys)) ∧
    TargetPhysicalBoundary global resource support π i chart keys φ ∧
    (∀ j, j.val < P.n → mask j = false) ∧ state = appendZeroState φ work ∘ xorBits mask

end QSampVerif
