import Theorems.Lem_QSampVerif_NativeSourceIdealClockReplay
import Theorems.Lem_QSampVerif_NativeSourceClockStagePlacement
import Theorems.Lem_QSampVerif_NativeSourceClockCallAverage

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Place the original ideal retained call on the chart at its literal
clock position. Its gates and private tape come from the same compiled call. -/
noncomputable def nativeSourceIdealPlacedClockStage {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank W i.val)))
    (c : NativeSourceChoice) (work : ℕ) :
    let m := nativeSourceWidth n (nativeSourceAttemptRank W i.val)
    let second := reentryResponseStep next c.anchor []
    let cost := m+numInstr first.circ+first.outW.length+
      (numInstr (nativeMarkedExtraction next c.anchor)+48904+18+regularTagWidth m+numInstr second.circ+second.outW.length)
    NativeSourceClockStageFamily n W i (NativeSourceRetainedAdvice S κ L (.inl false)) cost := by
  intro m second cost
  let T := nativeSourceIdealClockCall S κ L first next c.anchor c.axes c.reference work
  have hBound (a : NativeSourceRetainedAdvice S κ L (.inl false)) :=
    nativeSourceIdealClockCall_resources S κ L first next c.anchor c.axes c.reference work a
  exact NativeSourceClockStageFamily.growing W i hFlag cost T (fun a => (hBound a).1)
    (fun a => (hBound a).2.2) (fun a => (congrArg List.length (hBound a).2.1).le.trans (Nat.zero_le _))

private theorem sourceIdealPlacedCast_sum {n k k' : ℕ} {A : Type*} [Fintype A]
    (h : k = k') (w : ℝ) (F : A → NativeSourceLabelState n k) :
    cast (congrArg (NativeSourceLabelState n) h) (∑ a, w • F a) =
      ∑ a, w • cast (congrArg (NativeSourceLabelState n) h) (F a) := by
  subst k'
  rfl

/-- The compiled ideal clock stage, transported to its exact output
rank, has the original independent cipher and twirl density. -/
theorem nativeSourceIdealPlacedClockStage_replay {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
    (first next : (j : ℕ) → RoundStep (nativeSourceWidth n j))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (c : NativeSourceChoice)
    (hChoice : ∀ history, choose (nativeSourceAttemptRank W i.val) history = c)
    (hIdeal : ∀ history, (choose (nativeSourceAttemptRank W i.val) history).ideal = true) (work : ℕ) :
    let k := nativeSourceAttemptRank W i.val
    let hOut : k+1 = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    let T := nativeSourceIdealPlacedClockStage S κ L W i hFlag (first k) (next k) c work
    let K := (nativeSourceSecondKetStep k (next k) c.anchor).comp
      (nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k))
    ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)),
      cast (congrArg (NativeSourceLabelState n) hOut)
        (nativeSourceLabelKetDensity n (k+1) (K (Finsupp.single (history,ψ) 1))) =
        ∑ a : NativeSourceRetainedAdvice S κ L (.inl false), nativeSourceRetainedAdviceWeight S κ L (.inl false) •
          (T.run a).labelStep (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))) := by
  intro k hOut T K history ψ
  let U := nativeSourceIdealClockCall S κ L (first k) (next k) c.anchor c.axes c.reference work
  let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
  let w := nativeSourceRetainedAdviceWeight S κ L (.inl false)
  let hLive := congrArg (nativeSourceWidth n) hOut
  have hStage a : T.run a = (U a).withOutputWidth hLive := rfl
  have hPure := nativeSourceIdealClock_replay_onStage (n := n) k S κ L first next choose c hChoice hIdeal work history ψ
  have hCast := congrArg (cast (congrArg (NativeSourceLabelState n) hOut)) hPure
  exact hCast.trans ((sourceIdealPlacedCast_sum hOut w (fun a => (U a).labelStep ρ)).trans
    (Finset.sum_congr rfl (fun a _ => congrArg (w • ·)
      (((U a).withOutputWidth_labelStep hLive ρ).symm.trans
        (congrArg (fun C => C.labelStep ρ) (hStage a).symm)))))

end QSampVerif.HNTest.NativeLabel
