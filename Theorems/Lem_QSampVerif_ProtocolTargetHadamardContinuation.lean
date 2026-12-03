import Theorems.Lem_QSampVerif_ProtocolTargetHadamardLoadedMass
import Theorems.Lem_QSampVerif_NativeSharedCoreFullMass

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement
open scoped BigOperators Classical

/-- A literal single-gate H block carries the entire incoming prover
Born weight to the continued chart whenever the actual next command and
strict reply update are known on that same transcript. -/
theorem targetHadamardAdaptive_full_mass {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds start : ℕ) (hRound : start+1 ≤ rounds)
    (next : Transcript → Str) (past : Transcript)
    {v depth lam : ℕ} {C : TargetCircuit} (i : Fin (compiledTargetWord lam C).length)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin P.n)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (logical : QState (ambientWidth C.n (targetTicketBits lam C)))
    (ξ : (TargetHadamardOutside i q hGate chart global → Bool) → ℂ) (φ : QState P.n)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j, j.val < P.n → carried j = false)
    (good : Transcript → QState (sharedEvalWidth M P gates reports rounds) → Prop)
    (hCount : 2*(3*7^v) ≤ reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let initial : QState Q.n := appendZeroState φ work ∘ xorBits carried
    let resource := (targetHadamardResourceAddress v depth lam C i q hGate).trans global
    let place := (targetHadamardLiveAddress i q hGate chart).trans global
    let E := nativeBellReadEval (pairs := 1) place
    ∀ hGates : E.circ.flatten.length ≤ gates,
    (∀ x : Qubits P.n, φ x =
      encodeRegister v _ π keys (fun b (_ : Unit) => logical b) (ambientPacketBasis (chart.place.trans global) x).1 () *
        encryptedHadamardResource v π first second ((ambientPacketBasis resource x).1 0) ((ambientPacketBasis resource x).1 1) *
        ξ (fun w => x w.val)) →
    (sharedEvalPlacement M P gates reports rounds ⟨start,by omega⟩).WorkspaceZero M.toTM2ComputableAux initial →
    next past = evalProgram P.n gates reports E le_rfl →
    let record (reply : Qubits reports) : SharedEvalRecord P.n gates reports := ⟨E,le_rfl,hGates,reply⟩
    (∀ (raw : BellRecord v), (decodeBell v π (keys q) first raw).isSome →
      ∀ tr, past <+: tr → tr.length = past.length+1 →
      (tr[past.length]?).map Prod.snd = some (List.ofFn (targetHadamardPaddedReply hCount raw)) →
      ∀ mask : Qubits Q.n, (∀ j, j.val < P.n → mask j = false) →
        good tr (appendZeroState (sharedEvalCoreStep φ (record (targetHadamardPaddedReply hCount raw))) work ∘ xorBits mask)) →
    bornWeight initial ≤ ∑ path : Path Q (P.steps.length+start) 1,
      let leaf := adaptivePath Q next (P.steps.length+start) 1 path past initial
      if good leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro Q work initial resource place E hGates hLoaded hClean hNext record hGood
  let valid (reply : Qubits reports) := ∃ raw : BellRecord v, targetHadamardPaddedReply hCount raw = reply ∧
    (decodeBell v π (keys q) first raw).isSome
  let output (raw : Fin 1 → Qubits reports) (_ : Fin 1) := record (raw 0)
  have hUnit (j : Fin 1) : j = 0 := Subsingleton.elim _ _
  have hRecord (raw : Fin 1 → Qubits reports) :
      (List.ofFn (output raw)).foldl sharedEvalCoreStep φ = sharedEvalCoreStep φ (record (raw 0)) := by
    rw [List.ofFn_succ]
    rfl
  apply sharedEvalAdaptivePath_full_mass M P gates reports rounds next start 1 hRound past φ carried hCore
    good (fun raw => valid (raw 0)) output hDecoder
  · intro j
    rw [hUnit j]
    exact hClean
  · intro raw _ tr hPrefix _ _ j
    have hTake : tr.take past.length = past := (List.prefix_iff_eq_take.mp hPrefix).symm
    rw [hUnit j]
    refine ⟨rfl,?_⟩
    change next (tr.take past.length) = _
    rw [hTake]
    exact hNext
  · intro raw hValid tr hPrefix hLength hRaw mask hMask
    obtain ⟨bell,hBell,hDecode⟩ := hValid
    have hStored := hRaw 0
    simp only [Fin.val_zero,Nat.add_zero] at hStored
    rw [← hBell] at hStored
    change good tr (appendZeroState ((List.ofFn (output raw)).foldl sharedEvalCoreStep φ) work ∘ xorBits mask)
    rw [hRecord,← hBell]
    exact hGood bell hDecode tr hPrefix hLength hStored mask hMask
  · simp only [hRecord]
    have hSum := Eq.trans (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Qubits reports))
      (fun r => if valid r then bornWeight (sharedEvalCoreStep φ (record r)) else 0))
      (targetHadamardLoadedPadded_mass i q hGate chart global π first second keys logical ξ φ hCount hGates hLoaded)
    exact hSum

end QSampVerif
