import Theorems.Lem_QSampVerif_ProtocolCCZRetainedKeyReplay
import Theorems.Lem_QSampVerif_ProtocolCCZDisclosureController

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

/-- Compare the two original controllers on extensions of their
accepted Four histories. Equal retained pads and clipped CCZ replies
give the same output guard, retained state and active command. -/
theorem protocolOriginalCCZController_retainedSuffix
    {v depth ambient : ℕ} (R T : NativeCCZRun v depth ambient) (hRetained : R.RetainedKeysEq T)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V prior : ClassicalVerifier) (retained : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (start : ℕ) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let L := R.stateAt split tracks start cap left
    let M := T.stateAt split tracks start cap right
    let state (z : Option (NativeCCZKeyState v)) := encOpt (z.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))
    let sendL (h : left.length-start < R.horizon) := (L.map (R.command split tracks (left.length-start)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD []
    let sendR (h : right.length-start < T.horizon) := (M.map (T.command split tracks (right.length-start)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD []
    left.length = right.length →
    (∀ j, start ≤ j → (left.getD j ([],[])).2.take cap = (right.getD j ([],[])).2.take cap) →
    retained (V.view x leftTape left) = state L →
    retained (V.view x rightTape right) = state M →
    prior.output (prior.view x leftTape left) = L.map (fun _ => []) →
    prior.output (prior.view x rightTape right) = M.map (fun _ => []) →
    (∀ h, V.next (V.view x leftTape left) = sendL h) →
    (∀ h, V.next (V.view x rightTape right) = sendR h) →
    L = M ∧ retained (V.view x leftTape left) = retained (V.view x rightTape right) ∧
      prior.output (prior.view x leftTape left) = prior.output (prior.view x rightTape right) ∧
      (left.length-start < R.horizon → V.next (V.view x leftTape left) = V.next (V.view x rightTape right)) := by
  intro x cap L M state sendL sendR hLen hRaw hL hR hOutL hOutR hNextL hNextR
  have hState : L = M := hRetained.stateAt split tracks start cap left right hLen hRaw
  have hOutput : prior.output (prior.view x leftTape left) = prior.output (prior.view x rightTape right) := by
    rw [hOutL,hOutR,hState]
  refine ⟨hState,hL.trans ((congrArg state hState).trans hR.symm),hOutput,?_⟩
  intro hr
  have ht : right.length-start < T.horizon := by rw [← hLen,← hRetained.horizon]; exact hr
  rw [hNextL hr,hNextR ht]
  unfold sendL sendR
  rw [hState]
  have hAt {j k : ℕ} (he : j = k) (hj : j < T.horizon) (hk : k < T.horizon) :
      T.command split tracks j (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hj =
        T.command split tracks k (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hk := by
    subst k
    rfl
  have ht' : left.length-start < T.horizon := hRetained.horizon ▸ hr
  have hSend : R.command split tracks (left.length-start) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hr =
      T.command split tracks (right.length-start) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) ht :=
    (funext (hRetained.command split tracks (left.length-start) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) hr ht')).trans
      (hAt (congrArg (fun j => j-start) hLen) ht' ht)
  rw [hSend]

end QSampVerif.HNTest.NativeMeasurement
