import Theorems.Lem_QSampVerif_ProtocolPreparedFinishEffect
import Theorems.Lem_QSampVerif_RSPPlacedInputState

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeEvalProgram
open scoped Classical Matrix

noncomputable section

/-- The finish effect from the original verifier history can be used on
compact copy states. The same effect evaluates the original physical
history and a compact state placed at the original addresses. -/
theorem ProtocolPreparedFinishWitness.compact {S : QFHEScheme} {p : RSPPublicSetup}
    {front V : ClassicalVerifier} {x later : Str} {Q : Prover} {cut rounds core n r m : ℕ}
    {active : Fin n ↪ Fin core} {embedInput : QState core → QState Q.n}
    {event : Finset Str} {raw : Transcript → List Str}
    (hFinish : ProtocolPreparedFinishWitness S p front V x later Q cut rounds (r := r) active embedInput event raw)
    (e : Fin m ↪ Fin core) (data : Fin n ↪ Fin m) (hPlace : data.trans e = active) :
    ∃ finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript →
        Matrix (Qubits m) (Qubits m) ℂ,
      (∀ axes labels tr, IndependentEnsembleHybrid.IsEffect (finish axes labels tr)) ∧
      ∀ axes labels tr (tape : Str) (history : Transcript),
        ProtocolPreparedFinishHistory S p front V x later (List.ofFn fun i => (axes i,labels i)) (raw tr) (tape,history) →
        let next (hist : Transcript) := (V.next (V.view x tape hist)).take (V.msgBound x)
        let accept (hist : Transcript) := acceptedEvent (V.output (V.view x tape hist)) event
        (∀ ψ : QState core,
          runFrom (party next accept) Q (some [true]) cut rounds history (embedInput ψ) =
            (finish axes labels tr * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re) ∧
        ∀ φ : QState m,
          runFrom (party next accept) Q (some [true]) cut rounds history (embedInput (placeZeroSpectators e φ)) =
            (finish axes labels tr * Matrix.vecMulVec φ (star φ)).trace.re := by
  obtain ⟨finish,hBound,hLaw⟩ := hFinish
  refine ⟨fun axes labels tr => liftReferenceEffect data (finish axes labels tr),
    fun axes labels tr => liftReferenceEffect_bounded data _ (hBound axes labels tr),?_⟩
  intro axes labels tr tape history hHistory next accept
  have hTrace (ψ : QState core) :
      (liftReferenceEffect data (finish axes labels tr) * referenceMarginal e
        (Matrix.vecMulVec ψ (star ψ))).trace.re =
      (finish axes labels tr * referenceMarginal active (Matrix.vecMulVec ψ (star ψ))).trace.re := by
    rw [← quad_liftReferenceEffect e, liftReferenceEffect_trans,hPlace,quad_liftReferenceEffect]
  have hRun (ψ : QState core) :
      runFrom (party next accept) Q (some [true]) cut rounds history (embedInput ψ) =
        (liftReferenceEffect data (finish axes labels tr) * referenceMarginal e
          (Matrix.vecMulVec ψ (star ψ))).trace.re :=
    (hLaw axes labels tr tape history hHistory ψ).trans (hTrace ψ).symm
  refine ⟨hRun,fun φ => ?_⟩
  have h := hRun (placeZeroSpectators e φ)
  rw [referenceMarginal_placeZeroSpectators] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement
