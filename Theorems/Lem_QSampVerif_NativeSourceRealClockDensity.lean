import Theorems.Lem_QSampVerif_NativeSourceRealClockCall
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The real fixed clock stage carries the literal decrypted label and
both original raw replies under its retained advice. -/
theorem nativeSourceRealClockCall_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (decode : RSPFirstDecoder)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let mode : SourcePhysicalPhaseMode := .inl true
    let A := NativeSourceRetainedAdvice S κ L mode
    ∀ (T : A → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
      (e : ∀ a, (Qubits (first k).outW.length × Qubits (next k).outW.length) ≃ (T a).call.Report),
      (∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
        preparationBits (oldSourceLabel S κ L (first k) (axes k) decode (a.1.1,a.1.2,u))) →
      (∀ a u raw, let msg := (nativeSourceOriginalPacket S κ L (first k) (preparationQuestion 9 (axes k)) (a.1.1,a.1.2,u)).1
        (T a).call.ket (e a (u,raw)) ψ = Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
          (nativeSourceFixedAttemptKet (first k) (next k) msg [] (u,raw) ψ)) →
      let choose := nativeWindowChoice reference decode anchor (fun i _ => axes i)
      let K := nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k)
      let B := nativeSourceSecondKetStep k (next k) (anchor k)
      let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
      nativeSourceLabelKetDensity n (k+1) (B (K (Finsupp.single (history,ψ) 1))) =
        ∑ a : A, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x := by
  intro mode A T e hLabel hKet choose K B x
  let C := RSPAttemptCipherCoins S κ L
  let F (a : C) := T (a,())
  have hStage := nativeSourceRealLogged_labelPaths k S κ L first next anchor axes reference decode history ψ F
    (fun a => e (a,())) (fun a => hLabel (a,())) (fun a => hKet (a,()))
  refine hStage.trans ?_
  change (∑ a : C, nativeSourceCipherWeight S κ L • (T (a,())).labelStep x) =
    ∑ a : C × Unit, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x
  let f (a : C × Unit) := nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (Fintype.sum_prod_type f).symm
  simp only [f,Fintype.sum_unique,nativeSourceRetainedAdviceWeight,mode,nativeSourceRetainedExtraWeight_real,mul_one]
  rfl

attribute [local irreducible] nativeSourcePreparationKetStep nativeSourceSecondKetStep
  nativeSourceLabelKetDensity NativeFiniteChoice.prepareUniform

/-- The real compiler packages the original two-reply density with its physical gate bound. -/
theorem nativeSourceRealClockCall_density {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (k i : ℕ) (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9)
    (code : Str) (setup : RSPAttemptSetupCoins bits)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ Z : SourceAxisRequest, ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare Z) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate Z secret code message u)) =
        markedDefectPayload (Z,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare Z) coins
          (instantiate a u)))) (budget : ℕ) :
    let m := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let c := rspAttemptCoinsFromSections setup
    let template (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceFixedDiagnosisTemplate (axes k) (S.gen κ L (List.ofFn (c a).keygen)).1 code
        (rspAttemptFirstPacket (.prepare (axes k)) (c a)) (nativeSourceAttemptFirstTemplate r s)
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
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState m),
        let choose := nativeWindowChoice reference (sourceFirstDecoder code) anchor (fun j _ => axes j)
        let K := nativeSourcePreparationKetStep k S κ L first next (choose k)
        let B := nativeSourceSecondKetStep k next (anchor k)
        let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
        nativeSourceLabelKetDensity P.n (k+1) (B (K (Finsupp.single (history,ψ) 1))) =
          ∑ a : A, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x := by
  intro m first next r s c template time cap work tape cost mode A hTemplate
  obtain ⟨T,hInput,hSize,hTests,e,hLabel,hKet⟩ :=
    nativeSourceRealClockCall_compile P k i (axes k) code setup M (hDecode (axes k)) budget hTemplate
  refine ⟨T,hInput,hSize,hTests,?_⟩
  intro history ψ choose K B x
  let fst j := nativeOriginalSourceStep P j i false
  let snd j := nativeOriginalSourceStep P j i true
  let C := RSPAttemptCipherCoins S κ L
  let F (a : C) := T (a,())
  have hReplay := nativeSourceRealLogged_labelPaths (n := P.n) (tape := tape) k S κ L fst snd anchor axes
    reference (sourceFirstDecoder code) history ψ F (fun a => e (a,())) (fun a => hLabel (a,()))
      (fun a u v => hKet (a,()) u v ψ)
  let initial : NativeSourceKetHistory P.n k := Finsupp.single (history,ψ) 1
  let read := nativeSourceLabelKetDensity P.n (k+1)
  let rawAvg := ∑ a : C, nativeSourceCipherWeight S κ L • (F a).call.publicDensityStep
    (fun labels raw => labels++[(F a).label ((F a).call.record raw)]) x
  let avg := ∑ a : C, nativeSourceCipherWeight S κ L • (T (a,())).labelStep x
  let result := ∑ a : A, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x
  let original := nativeWindowChoice reference (sourceFirstDecoder code) anchor (fun j _ => axes j)
  let prepare := nativeSourcePreparationKetStep k S κ L (fst k) (snd k) (original k)
  let reserve := nativeSourceSecondKetStep k (snd k) (anchor k)
  have hFirst : fst k = first := rfl
  have hNext : snd k = next := rfl
  have hChoose : original k = choose k := rfl
  have hPrepare : prepare = K := by
    change nativeSourcePreparationKetStep k S κ L (fst k) (snd k) (original k) =
      nativeSourcePreparationKetStep k S κ L first next (choose k)
    rw [hFirst,hNext,hChoose]
  have hReserve : reserve = B := congrArg (fun Q => nativeSourceSecondKetStep k Q (anchor k)) hNext
  have hRaw : read (reserve (prepare initial)) = rawAvg := hReplay
  have hRead : read (B (K initial)) = rawAvg := by
    have hLeft := congrArg₂ (fun R K' => read (R (K' initial))) hReserve hPrepare
    exact hLeft.symm.trans hRaw
  have hAvg : rawAvg = avg := Finset.sum_congr rfl fun a _ => rfl
  have hSum : avg = result := by
    change (∑ a : C, nativeSourceCipherWeight S κ L • (T (a,())).labelStep x) =
      ∑ a : C × Unit, nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x
    let value (a : C × Unit) := nativeSourceRetainedAdviceWeight S κ L mode • (T a).labelStep x
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (Fintype.sum_prod_type value).symm
    simp only [value,Fintype.sum_unique,nativeSourceRetainedAdviceWeight,mode,nativeSourceRetainedExtraWeight_real,mul_one]
    rfl
  exact hRead.trans (hAvg.trans hSum)

end QSampVerif.HNTest.NativeLabel
