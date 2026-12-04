import Theorems.Lem_QSampVerif_NativeSourceLoggedRealCalls
import Theorems.Lem_QSampVerif_NativeSourceLocalCosts
import Theorems.Lem_QSampVerif_NativeSourceRetainedAdvice

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The real retained stage preserves the original two literal replies
and private verifier label, with the original cipher average and the
actual reversible decoder's gate cost. -/
theorem nativeSourceRealClockCall_compile {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (k i : ℕ) (axes : SourceAxisRequest)
    (code : Str) (setup : RSPAttemptSetupCoins bits)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code message u)) =
        markedDefectPayload (axes,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins
          (instantiate a u)))) (budget : ℕ) :
    let m := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let c := rspAttemptCoinsFromSections setup
    let template (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceFixedDiagnosisTemplate axes (S.gen κ L (List.ofFn (c a).keygen)).1 code
        (rspAttemptFirstPacket (.prepare axes) (c a)) (nativeSourceAttemptFirstTemplate r s)
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := nativeSourceAttemptTapeWidth r s work
    let cost := 2*m+numInstr first.circ+r+numInstr next.circ+s+(4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time))
    let mode : SourcePhysicalPhaseMode := .inl true
    let A := NativeSourceRetainedAdvice S κ L mode
    (∀ a, (template a).length ≤ budget) →
    ∃ T : A → NativeSourceLoggedCall m (regularTagWidth m) tape,
      (∀ a, (T a).call.input = regularTagInputWire m) ∧
      (∀ a, numInstr (T a).call.circuit ≤ cost) ∧
      (∀ a, (T a).tests = []) ∧
      ∃ e : ∀ a : A, (Qubits r × Qubits s) ≃ (T a).call.Report,
        (∀ a u v, (T a).label ((T a).call.record (e a (u,v))) =
          preparationBits (oldSourceLabel S κ L first axes (sourceFirstDecoder code) (a.1.1,a.1.2,u))) ∧
        ∀ a u v ψ, let msg := (nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) (a.1.1,a.1.2,u)).1
          (T a).call.ket (e a (u,v)) ψ = Steane.onRegister (regularTagInputWire m)
            (nativeSourceFixedAttemptKet first next msg [] (u,v) ψ) := by
  intro m first next r s c template time cap work tape cost mode A hTemplate
  obtain ⟨F,hInput,_,hTests,hCircuit,e,hLabel,hKet⟩ :=
    nativeSourceLoggedReal_calls P k i code axes setup M hDecode budget hTemplate
  let T (a : A) := F a.1
  refine ⟨T,fun a => hInput a.1,?_,fun a => hTests a.1,?_⟩
  · intro a
    have hAppend (U W : Layered (m+tape)) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
    change numInstr (F a.1).call.circuit ≤ cost
    rw [hCircuit a.1,NativeRoutedLookup.embedCircuit_numInstr,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add (nativeSourceFixedAttempt_size P k i _ _ _ _) (programCircuit_numInstr_le M cap time _ (template a.1))
  · exact ⟨fun a => e a.1,fun a => hLabel a.1,fun a => hKet a.1⟩

end QSampVerif.HNTest.NativeLabel
