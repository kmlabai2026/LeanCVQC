import Theorems.Lem_QSampVerif_NativeSourceLoggedPhaseCalls
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The three retained polarized cases use the exact actual guarded
circuits, with fresh cipher advice and only the independent twirl and
axis choices prescribed by the original phase. -/
theorem nativeSourcePolarizedClockCall_compile {n κ L bits : ℕ} {S : QFHEScheme}
    (k : ℕ) (first next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9) (code : Str)
    (setup : RSPAttemptSetupCoins bits) (family : SourceDefectFamily) (z : Fin 4)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ (W : SourceAxisRequest) {tape : ℕ} (coins : RSPAttemptCoins S κ L bits)
      (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare W) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate W secret code message u)) =
        markedDefectPayload (W,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare W) coins
          (instantiate a u)))) (budget : ℕ) :
    let m := nativeSourceWidth n k
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := nativeSourceAttemptTapeWidth r s work+2
    let mode : SourcePhysicalPhaseMode := .inr (family,z)
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,sourceFirstDecoder code⟩
    let A := NativeSourceRetainedAdvice S κ L mode
    (∀ (W : SourceAxisRequest) (a : RSPAttemptCipherCoins S κ L),
      (nativeSourceCanonicalDiagnosisTemplate r s W (rspAttemptCoinsFromSections setup a) code).length ≤ budget) →
    ∃ T : A → NativeSourceLoggedCall m (regularTagWidth m) tape,
      (∀ a, (T a).call.input = regularTagInputWire m) ∧
      (∀ a, numInstr (T a).call.circuit ≤ nativeSourceLoggedPhaseCostForGates M cap time first next anchor 48904) ∧
      (∀ a, (T a).tests.length = 2) ∧
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState m),
        let K := nativeSourcePhaseKetStep k S κ L first next choose family z
        let B := nativeSourceSecondKetStep k next anchor
        let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
        nativeSourceLabelKetDensity n (k+1) (B (K (Finsupp.single (history,ψ) 1))) =
          ∑ a : A, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x := by
  intro m r s time cap work tape mode choose A hTemplate
  rcases family with ⟨⟨ticket,side⟩,pair⟩
  cases ticket with
  | none =>
    cases side
    · obtain ⟨F,hInput,_,hTests,hSize,e,hLabel,hKet⟩ :=
        nativeSourceLoggedSaved_calls first next anchor code axes setup pair z M (hDecode axes) budget (hTemplate axes)
      let T (a : A) := F a.1
      have hCost := nativeSourceLoggedPhaseCost_le M cap time first next anchor [] 48904 (by simp [numInstr])
      refine ⟨T,fun a => hInput a.1,fun a => (hSize a.1).trans hCost,fun a => hTests a.1,?_⟩
      intro history ψ K B x
      have h := nativeSourceSavedLogged_labelPaths k S κ L first next anchor axes reference (sourceFirstDecoder code)
        pair z setup history ψ F e hLabel (fun a u v => hKet a u v ψ)
      refine h.trans ?_
      change _ = ∑ a : RSPAttemptCipherCoins S κ L × Unit,
        nativeSourceRetainedAdviceWeight S κ L mode • (F a.1).labelStep x
      simp only [Fintype.sum_prod_type,Fintype.sum_unique,nativeSourceRetainedAdviceWeight,mode,
        nativeSourceRetainedExtraWeight_saved,mul_one,NativeSourceLoggedCall.labelStep]
      rfl
    · let tail := reconstructionCircuit (retainedLabelLayout m) axes
      obtain ⟨F,hInput,_,hTests,hSize,e,hLabel,hKet⟩ :=
        nativeSourceLoggedReconstructed_calls first next anchor code axes setup pair z tail M (hDecode axes) budget (hTemplate axes)
      let T (a : A) := F a.1
      have hTail : numInstr tail ≤ 48904 := (reconstructionCircuit_size_le _ _).trans (by decide)
      have hCost := nativeSourceLoggedPhaseCost_le M cap time first next anchor tail 48904 hTail
      refine ⟨T,fun a => hInput a.1,fun a => (hSize a.1).trans hCost,fun a => hTests a.1,?_⟩
      intro history ψ K B x
      have h := nativeSourceReconstructedLogged_labelPaths k S κ L first next anchor axes reference
        (sourceFirstDecoder code) pair z history ψ F e hLabel (fun a u => hKet a u ψ)
      refine h.trans ?_
      change _ = ∑ a : RSPAttemptCipherCoins S κ L × Unit,
        nativeSourceRetainedAdviceWeight S κ L mode • (F a.1).labelStep x
      simp only [Fintype.sum_prod_type,Fintype.sum_unique,nativeSourceRetainedAdviceWeight,mode,
        nativeSourceRetainedExtraWeight_saved,mul_one,NativeSourceLoggedCall.labelStep]
      rfl
  | some j =>
    let W (a : Qubits j.val × SourceAxisRequest) := forcedSourceAxes j a.2
    let tail (a : Qubits j.val × SourceAxisRequest) := defectRecordedTail m axes j side a.1
    have hFamily (a : Qubits j.val × SourceAxisRequest) :=
      nativeSourceLoggedReconstructed_calls first next anchor code (W a) setup pair z (tail a)
        M (hDecode (W a)) budget (hTemplate (W a))
    choose F hInput hSeed hTests hSize e hLabel hKet using hFamily
    let T (a : A) := F a.2 a.1
    have hTail (a : Qubits j.val × SourceAxisRequest) : numInstr (tail a) ≤ 48904 := by
      have hAppend (U V : Layered (regularTagWidth m)) : numInstr (U++V) = numInstr U+numInstr V := by simp [numInstr]
      rw [show tail a = nativeTwirlOuterWord m j side a.1++reconstructionCircuit (retainedLabelLayout m) axes from rfl,hAppend]
      exact (Nat.add_le_add (nativeTwirlOuterWord_size m j side a.1) (reconstructionCircuit_size_le _ _)).trans (by decide)
    refine ⟨T,fun a => hInput a.2 a.1,fun a => (hSize a.2 a.1).trans
      (nativeSourceLoggedPhaseCost_le M cap time first next anchor (tail a.2) 48904 (hTail a.2)),fun a => hTests a.2 a.1,?_⟩
    intro history ψ K B x
    have h := nativeSourceForcedLogged_labelPaths k S κ L first next anchor axes reference
      (sourceFirstDecoder code) j side pair z history ψ F e hLabel (fun a b u => hKet a b u ψ)
    refine h.trans ?_
    let value (a : RSPAttemptCipherCoins S κ L) (w : Qubits j.val × SourceAxisRequest) :=
      nativeSourceRetainedAdviceWeight S κ L mode • (F w a).labelStep x
    change (∑ w, ∑ a, value a w) = ∑ a : RSPAttemptCipherCoins S κ L × (Qubits j.val × SourceAxisRequest), value a.1 a.2
    exact Finset.sum_comm.trans (Fintype.sum_prod_type (fun a => value a.1 a.2)).symm

end QSampVerif.HNTest.NativeLabel
