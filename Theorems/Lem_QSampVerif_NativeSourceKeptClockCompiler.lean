import Theorems.Lem_QSampVerif_NativeSourceClockStageMode
import Theorems.Lem_QSampVerif_NativeSourceIdealPlacedClockStage
import Theorems.Lem_QSampVerif_NativeSourceRealPlacedClockStage

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeSourcePreparationKetStep nativeSourceSecondKetStep
  nativeSourcePhaseKetStep nativeSourceLabelKetDensity NativeSourceLoggedCall.labelStep

private theorem sourceOriginalPreparationMode {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (real : Bool) :
    nativeSourcePhysicalModeKet k S κ L first next (fun _ => c) (.inl real) =
      nativeSourcePreparationKetStep k S κ L first next (fun _ => {c with ideal := !real}) := by
  cases real <;> simp only [nativeSourcePhysicalModeKet,sourceHybridPhaseTerm,Sum.elim_inl,
    Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true]

private theorem sourceOriginalPhaseMode {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (family : SourceDefectFamily) (phase : Fin 4) :
    nativeSourcePhysicalModeKet k S κ L first next (fun _ => c) (.inr (family,phase)) =
      nativeSourcePhaseKetStep k S κ L first next (fun _ => c) family phase := by
  simp only [nativeSourcePhysicalModeKet,sourceHybridPhaseTerm,Sum.elim_inr]

private theorem sourceKeptMode_widen {n bound common : ℕ} {W : RSPKeepWindows} {i : Fin W.tagged.length}
    {A : Type*} [Fintype A] (T : NativeSourceClockStageFamily n W i A bound) (hBound : bound ≤ common)
    (weight : ℝ) (ρ : NativeSourceLabelState n (nativeSourceAttemptRank W i.val)) :
    (∑ a : A, weight • (T.run a).labelStep ρ) =
      ∑ a : A, weight • ((T.withGateBound hBound).run a).labelStep ρ := rfl

/-- For every mode of the retained source hybrid, compile the local call
and replay its original advice average with a common width and gate bound. -/
theorem nativeSourceKeptClockStage_compile {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
    (anchorAt : ℕ → Fin 9) (axesAt : ℕ → SourceAxisRequest) (reference : Question 9) (code : Str)
    (setup : RSPAttemptSetupCoins bits) (mode : SourcePhysicalPhaseMode)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ (Z : SourceAxisRequest) {tape : ℕ} (coins : RSPAttemptCoins S κ L bits)
      (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare Z) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate Z secret code message u)) =
        markedDefectPayload (Z,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare Z) coins
          (instantiate a u)))) (budget bound : ℕ) :
    let k := nativeSourceAttemptRank W i.val
    let anchor := anchorAt k
    let axes := axesAt k
    let m := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let second := reentryResponseStep next anchor []
    let r := first.outW.length
    let s := next.outW.length
    let cap := nativeSourceFormatterCapacity M budget
    let time := M.time.eval budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let pad := 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time)
    let ordinary := 2*m+numInstr first.circ+r+numInstr next.circ+s+pad
    let ideal := m+numInstr first.circ+r+
      (numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth m+numInstr second.circ+second.outW.length)
    let phase := nativeSourceLoggedPhaseCostForGates M cap time first next anchor 48904
    let hOut : k+1 = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    let c : NativeSourceChoice := ⟨false,anchor,axes,reference,sourceFirstDecoder code⟩
    let A := NativeSourceRetainedAdvice S κ L mode
    (∀ (Z : SourceAxisRequest) (a : RSPAttemptCipherCoins S κ L), (nativeSourceCanonicalDiagnosisTemplate r s Z
      (rspAttemptCoinsFromSections setup a) code).length ≤ budget) →
    nativeSourceAttemptTapeWidth r s work+2 ≤ bound → ordinary ≤ bound → ideal ≤ bound → phase ≤ bound →
    ∃ T : NativeSourceClockStageFamily P.n W i A bound, T.width ≤ bound ∧
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState m),
        let K := (nativeSourceSecondKetStep k next anchor).comp
          (nativeSourcePhysicalModeKet k S κ L first next (fun _ => c) mode)
        let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
        cast (congrArg (NativeSourceLabelState P.n) hOut)
          (nativeSourceLabelKetDensity P.n (k+1) (K (Finsupp.single (history,ψ) 1))) =
          ∑ a : A, nativeSourceRetainedAdviceWeight S κ L mode • (T.run a).labelStep ρ := by
  rcases mode with real | ⟨family,z⟩
  · cases real <;> intro k anchor axes m first next second r s cap time work pad ordinary ideal phase hOut c A hInput hTape hOrdinary hIdeal hPhase
    · have hSecond : second.outW.length = s := List.length_map _
      let cIdeal : NativeSourceChoice := {c with ideal := true}
      let U := nativeSourceIdealPlacedClockStage S κ L W i hFlag first next cIdeal work
      let T : NativeSourceClockStageFamily P.n W i (NativeSourceRetainedAdvice S κ L (.inl false)) bound :=
        U.withGateBound hIdeal
      have hWidth : T.width = nativeSourceAttemptTapeWidth r second.outW.length work := rfl
      have hBound : T.width ≤ bound := by
        rw [hWidth,hSecond]
        exact (Nat.le_add_right _ 2).trans hTape
      refine ⟨T,hBound,?_⟩
      intro history ψ K ρ
      let fst j := nativeOriginalSourceStep P j i.val false
      let snd j := nativeOriginalSourceStep P j i.val true
      have hMode := sourceOriginalPreparationMode (n := P.n) k S κ L first next c false
      have hReplay := nativeSourceIdealPlacedClockStage_replay (n := P.n) S κ L W i hFlag fst snd
        (fun _ _ => cIdeal) cIdeal (fun _ => rfl) (fun _ => rfl) work history ψ
      let initial : NativeSourceKetHistory P.n k := Finsupp.single (history,ψ) 1
      have hEnd := sourceKeptMode_widen U hIdeal (nativeSourceRetainedAdviceWeight S κ L (.inl false)) ρ
      refine (Eq.trans ?_ hReplay).trans hEnd
      apply congrArg (cast (congrArg (NativeSourceLabelState P.n) hOut))
      apply congrArg (nativeSourceLabelKetDensity P.n (k+1))
      apply congrArg (fun L : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) => L initial)
      apply congrArg₂ (fun (B : NativeSourceKetHistory P.n (k+1) →ₗ[ℝ] NativeSourceKetHistory P.n (k+1)) L => B.comp L)
      · exact rfl
      · exact hMode
    · obtain ⟨U,hWidth,hReplay⟩ := nativeSourceRealPlacedClockStage_compile (S := S) (κ := κ) (L := L)
        (bits := bits) P W i hFlag anchorAt axesAt reference code setup M hDecode budget (hInput axes)
      let T : NativeSourceClockStageFamily P.n W i (NativeSourceRetainedAdvice S κ L (.inl true)) bound :=
        U.withGateBound hOrdinary
      have hSame : T.width = U.width := U.withGateBound_width hOrdinary
      have hLocal : U.width = nativeSourceAttemptTapeWidth r s work := hWidth
      have hBound : T.width ≤ bound := (hSame.trans hLocal).le.trans ((Nat.le_add_right _ 2).trans hTape)
      refine ⟨T,hBound,?_⟩
      intro history ψ K ρ
      have hMode := sourceOriginalPreparationMode (n := P.n) k S κ L first next c true
      let before := nativeSourcePhysicalModeKet k S κ L first next (fun _ => c) (.inl true)
      let reserve := nativeSourceSecondKetStep k next anchor
      let initial : NativeSourceKetHistory P.n k := Finsupp.single (history,ψ) 1
      have hEnd := sourceKeptMode_widen U hOrdinary (nativeSourceRetainedAdviceWeight S κ L (.inl true)) ρ
      refine (Eq.trans ?_ (hReplay history ψ)).trans hEnd
      apply congrArg (cast (congrArg (NativeSourceLabelState P.n) hOut))
      apply congrArg (nativeSourceLabelKetDensity P.n (k+1))
      refine (LinearMap.comp_apply reserve before initial).trans ?_
      apply congrArg₂ (fun (B : NativeSourceKetHistory P.n (k+1) →ₗ[ℝ] NativeSourceKetHistory P.n (k+1)) v => B v)
      · exact rfl
      · apply congrArg (fun L : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) => L initial)
        exact hMode
  · intro k anchor axes m first next second r s cap time work pad ordinary ideal phase hOut c A hInput hTape hOrdinary hIdeal hPhase
    have hSecond : second.outW.length = s := List.length_map _
    have hTemplate (Z : SourceAxisRequest) (a : RSPAttemptCipherCoins S κ L) :
        (nativeSourceCanonicalDiagnosisTemplate r second.outW.length Z
          (rspAttemptCoinsFromSections setup a) code).length ≤ budget := by
      rw [hSecond]
      exact hInput Z a
    obtain ⟨U,hWidth,hReplay⟩ := nativeSourcePhasePlacedClockStage_compile (S := S) (κ := κ) (L := L)
      (bits := bits) P W i hFlag anchor axes reference code setup family z M hDecode budget hTemplate
    let T : NativeSourceClockStageFamily P.n W i (NativeSourceRetainedAdvice S κ L (.inr (family,z))) bound :=
      U.withGateBound hPhase
    have hSame : T.width = U.width := U.withGateBound_width hPhase
    have hLocal : U.width = nativeSourceAttemptTapeWidth r second.outW.length work+2 := hWidth
    have hBound : T.width ≤ bound := by rw [hSame,hLocal,hSecond]; exact hTape
    refine ⟨T,hBound,?_⟩
    intro history ψ K ρ
    have hMode := sourceOriginalPhaseMode (n := P.n) k S κ L first next c family z
    let initial : NativeSourceKetHistory P.n k := Finsupp.single (history,ψ) 1
    have hEnd := sourceKeptMode_widen U hPhase (nativeSourceRetainedAdviceWeight S κ L (.inr (family,z))) ρ
    refine (Eq.trans ?_ (hReplay history ψ)).trans hEnd
    apply congrArg (cast (congrArg (NativeSourceLabelState P.n) hOut))
    apply congrArg (nativeSourceLabelKetDensity P.n (k+1))
    apply congrArg (fun L : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) => L initial)
    apply congrArg₂ (fun (B : NativeSourceKetHistory P.n (k+1) →ₗ[ℝ] NativeSourceKetHistory P.n (k+1)) L => B.comp L)
    · exact rfl
    · exact hMode

end QSampVerif.HNTest.NativeLabel
