import Theorems.Lem_QSampVerif_ProtocolNativeProtectedPostBell
import Theorems.Lem_QSampVerif_NativeSyntheticSuffixPhysical
import Theorems.Lem_QSampVerif_NativeSyntheticSuffixBudget
import Theorems.Lem_QSampVerif_FiniteStackAlphabet

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeTapeTemplate NativeMeasurement
open Turing BoundedStackExecution E261Clock SyntheticSuffixData AdaptiveArena
open NativePacket (withPacket packetWire)
open scoped Matrix Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] protocolScale protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- One polynomially sized native circuit finishes the original protocol
from the copied retained labels and genuine Bell reply. It is the same
circuit for every realized source history and every incoming live state. -/
theorem protocolNativeProtectedPostBell_placedCircuit {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT) :
    ∃ wires gates : Polynomial ℕ, ∀ (lam : ℕ) (C : TargetCircuit) (base : Str),
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
      let cap := V.msgBound x
      let later := base.drop sourceBits
      let start := 2*N+1
      let after := V.rounds x-start
      ∀ {tape : ℕ} (P : Prover) (D : QDistinguisher) (hD : D.inW.Nodup) (width budget : ℕ)
        (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
        (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (label : ℕ → Fin 9 → Fin tape)
        (bell : Template tape),
        let req := rspIndexedRequest p.calibration p.defect p.modes coins
        let data := nativeSourcePostBellData A seed x later K N req label bell
        let Q := boundedRelativeProver P start after
        rspChoosePreparation p.calibration K p.defect seed = true →
        tape ≤ budget → Q.size ≤ budget → D.size ≤ budget → after ≤ budget → cap ≤ budget →
        (data.stageInput Q 0).length ≤ budget →
        ∃ m, ∃ G : Layered m, ∃ answer : Fin m, ∃ place : Fin (P.n+tape) ↪ Fin m,
          m ≤ wires.eval budget ∧ numInstr G ≤ gates.eval budget ∧ (∀ l ∈ G, LayerOk l) ∧
          ∀ (a : Qubits tape) (actualTape : Str) (actual : Transcript) (ψ : QState P.n),
            let log := nativeSourceProtectedLog K N req (fun i j => a (label i j))
            let raw := actual.map (fun row => row.2.take cap)
            let decode := sourceFirstDecoder p.evalCode
            let logged := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode actualTape raw
            rspAttemptChecks p.calibration p.defect K log = true →
            (instantiate a bell).length ≤ cap →
            (∀ _ : NeZero p.side, rspTagReplyAccepted p.side log (instantiate a bell) = true) →
            actual.length = start → actualTape.drop sourceBits = later → logged.retainedLabels = log.retainedLabels →
            (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
              decode actualTape raw = true) →
            (∀ tail : Transcript, tail.length = after → ∀ s, V.output (V.view x actualTape (actual++tail)) = some s → s.length = width) →
            (∑ y : Qubits m, if y answer then ‖runLayered G (Steane.onRegister place (withPacket ψ a)) y‖^2 else 0) =
              acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape start after actual (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  obtain ⟨send,clipped,finish,normalized,⟨M₀⟩,⟨MF₀⟩,hClip,hFinish,hCallbacks⟩ := nativeSourcePostBellData_callbacks V hV
  let M := FiniteStackAlphabet.normalize M₀
  let MF := FiniteStackAlphabet.normalize MF₀
  let _ : ∀ k, Fintype (M.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet M₀ k
  let _ : ∀ k, Fintype (MF.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet MF₀ k
  obtain ⟨wires,gates,hBudget⟩ := suffixBudget_polynomial M MF
  refine ⟨wires,gates,?_⟩
  intro lam C base x plans p K N sourceBits cap later start after tape P D hD width budget A seed coins label bell req data Q
    hSeed hTape hP hDSize hAfter hCap hInput
  let endTime := MF.time.eval (data.inputBudget Q after)
  let endCap := data.inputBudget Q after+endTime*pushMax MF.tm.m+D.inW.length+1
  let Ccap := data.stackCapacity Q M after
  let time := data.stackTime Q M after
  let block := Padded.width M.toTM2ComputableAux Ccap time+(Q.size+4+Padded.width MF.toTM2ComputableAux endCap endTime)
  let n := tapeWidth Q tape block
  let m := D.n+(Q.n+n)+1
  let answer := packetWire (D.n+(Q.n+n)) 1 0
  let place := protectedSuffixInputPlacement Q tape block D.n
  obtain ⟨G,hValid,hSize,hRun⟩ := data.compile_original_suffix_uniformTape M MF hClip hFinish D hD V P start after width
  obtain ⟨hm,hg⟩ := hBudget data Q D after budget (boundedRelativeProver_steps_le P start after)
    hTape hP hDSize hAfter hCap hInput
  refine ⟨m,G,answer,place,hm,hSize.trans hg,hValid,?_⟩
  intro a actualTape actual ψ log raw decode logged hChecks hBellLen hBell hLen hLater hLabels hPass hWidth
  have hView := protocolNativeProtectedPostBell_view_eq hFront hSuffix lam C base A seed coins (fun i j => a (label i j))
    (instantiate a bell) actualTape actual hSeed hChecks hBellLen hBell hLen hLater hLabels hPass
  have hOutput (tail : Transcript) (hTail : tail.length = after) := (hView.1 tail hTail).trans
    (hCallbacks A seed x later K N req label bell a tail).1.symm
  have hNext (tail : Transcript) (hTail : tail.length < after)
      (hLive : ∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x actualTape (actual++tail++extra))).isSome = true) :=
    (congrArg (List.take cap) (hView.2 tail hTail hLive)).trans
      (hCallbacks A seed x later K N req label bell a tail).2.symm
  have hExpect := hRun x actualTape a actual ψ hNext hOutput hWidth
  change (∑ y : Qubits m, if y answer then ‖runLayered G
    (withPacket (Steane.onRegister (packetWire D.n (Q.n+n)) (withPacket ψ (cleanTape Q block a)))
      (fun _ : Fin 1 => false)) y‖^2 else 0) = _ at hExpect
  rw [protectedSuffixInputPlacement_init Q block D.n a ψ] at hExpect
  exact hExpect

end QSampVerif.HNTest.NativeLabel
