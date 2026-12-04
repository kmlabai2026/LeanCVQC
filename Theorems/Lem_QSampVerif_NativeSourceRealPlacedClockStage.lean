import Theorems.Lem_QSampVerif_NativeSourceRetainedClockStage
import Theorems.Lem_QSampVerif_NativeSourceRealClockDensity

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option cleanup.letToHave false
set_option maxRecDepth 8600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeSourcePreparationKetStep nativeSourceSecondKetStep
  nativeSourceLabelKetDensity NativeSourceLoggedCall.labelStep NativeFiniteChoice.prepareUniform

/-- Compile and place the literal real preparation and reserved reply
at their retained rank in the original attempt clock. -/
theorem nativeSourceRealPlacedClockStage_compile {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
    (anchor : ℕ → Fin 9) (axes : ℕ → SourceAxisRequest) (reference : Question 9) (code : Str) (setup : RSPAttemptSetupCoins bits)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ Z : SourceAxisRequest, ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare Z) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate Z secret code message u)) =
        markedDefectPayload (Z,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare Z) coins
          (instantiate a u)))) (budget : ℕ) :
    let k := nativeSourceAttemptRank W i.val
    let m := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let r := first.outW.length
    let s := next.outW.length
    let cap := nativeSourceFormatterCapacity M budget
    let time := M.time.eval budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let width := nativeSourceAttemptTapeWidth r s work
    let cost := 2*m+numInstr first.circ+r+numInstr next.circ+s+
      (4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time))
    let hOut : k+1 = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    let read (history : List NativeSourcePublicRecord) (ψ : QState m) :=
      let choose := nativeWindowChoice reference (sourceFirstDecoder code) anchor (fun j _ => axes j)
      let K := nativeSourcePreparationKetStep k S κ L first next (choose k)
      let B := nativeSourceSecondKetStep k next (anchor k)
      nativeSourceLabelKetDensity P.n (k+1) (B (K (Finsupp.single (history,ψ) 1)))
    let A := NativeSourceRetainedAdvice S κ L (.inl true)
    (∀ a : RSPAttemptCipherCoins S κ L, (nativeSourceCanonicalDiagnosisTemplate r s (axes k)
      (rspAttemptCoinsFromSections setup a) code).length ≤ budget) →
    ∃ T : NativeSourceClockStageFamily P.n W i A cost, T.width = width ∧
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState m),
        let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
        cast (congrArg (NativeSourceLabelState P.n) hOut) (read history ψ) =
          ∑ a : A, nativeSourceRetainedAdviceWeight S κ L (.inl true) • (T.run a).labelStep ρ := by
  intro k m first next r s cap time work width cost hOut read A hTemplate
  let coins := rspAttemptCoinsFromSections (S := S) (κ := κ) (L := L) setup
  have hInput (a : RSPAttemptCipherCoins S κ L) :
      (nativeSourceFixedDiagnosisTemplate (axes k) (S.gen κ L (List.ofFn (coins a).keygen)).1 code
        (rspAttemptFirstPacket (.prepare (axes k)) (coins a)) (nativeSourceAttemptFirstTemplate r s)).length ≤ budget := by
    have h := hTemplate a
    unfold nativeSourceCanonicalDiagnosisTemplate at h
    exact h
  obtain ⟨T,hPlace,hSize,hGuard,hReplay⟩ :=
    nativeSourceRealClockCall_density (S := S) (κ := κ) (L := L) (bits := bits)
      P k i.val anchor axes reference code setup M hDecode budget hInput
  let w := nativeSourceRetainedAdviceWeight S κ L (.inl true)
  let hTest (a : A) : (T a).tests.length ≤ 2 := (congrArg List.length (hGuard a)).le.trans (Nat.zero_le _)
  refine nativeSourceRetainedStage_place (n := P.n) (tape := width) (A := A) W i hFlag cost read w T hPlace hSize hTest ?_
  intro history ψ
  refine Eq.trans ?_ (hReplay history ψ)
  let choose := nativeWindowChoice reference (sourceFirstDecoder code) anchor (fun j _ => axes j)
  let K := nativeSourcePreparationKetStep k S κ L first next (choose k)
  let B := nativeSourceSecondKetStep k next (anchor k)
  let initial : NativeSourceKetHistory P.n k := Finsupp.single (history,ψ) 1
  change nativeSourceLabelKetDensity P.n (k+1) (B (K initial)) = _
  apply congrArg (nativeSourceLabelKetDensity P.n (k+1))
  apply congrArg₂ (fun (B : NativeSourceKetHistory P.n (k+1) →ₗ[ℝ] NativeSourceKetHistory P.n (k+1)) v => B v)
  · exact rfl
  · apply congrArg₂ (fun (K : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1)) v => K v)
    · exact rfl
    · exact rfl

end QSampVerif.HNTest.NativeLabel
