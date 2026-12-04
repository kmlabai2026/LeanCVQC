import Theorems.Lem_QSampVerif_NativeSourceKeptClockCompiler
import Theorems.Lem_QSampVerif_NativeSourceOriginalStationaryClock
import Theorems.Lem_QSampVerif_NativeSourceUniformSlotBounds
import Theorems.Lem_QSampVerif_NativeSourceCanonicalSlotPolicy
import Theorems.Lem_QSampVerif_NativeSourceClockStageRead

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open MarkedSourcePrepass
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeUnretainedKetStep nativeSourcePhysicalModeKet nativeSourceSecondKetStep
  nativeSourceLabelKetDensity NativeSourceLoggedCall.labelStep

/-- Compile each original unchallenged position with one uniform polynomial.
The advice includes the genuine independent cipher of each position and the
prescribed retained mode's private draw. Both the original votes and the
complete local label channels agree with the source program. -/
theorem nativeSourceOriginalClockStages_compile {S : QFHEScheme} (hS : S.Efficient) :
    ∃ resource : Polynomial ℕ,
      ∀ {N κ L bits : ℕ} (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode) (code : Str)
        (reference : Question 9) (anchor : Fin N → Fin 9) (setup : Fin N → RSPAttemptSetupCoins bits)
        (baseline : Fin N → RSPAttemptCipherCoins S κ L) (B : ℕ),
      let coins := rspSourceSectionCoins setup baseline
      let keep := rspIndexedChoice C₀ modes.length d coins
      let W := rspSourceKeepWindows keep modes.length N
      let request := rspIndexedRequest C₀ d modes coins
      let rank := nativeSourceAttemptRank W
      let hLen : W.tagged.length = N := by simp [W,rspSourceKeepWindows_tagged]
      let atAnchor := nativeSourceWindowKeptAnchor W anchor
      let atAxes (k : ℕ) := nativeSourceWindowKeptAxes W request k []
      let bound := resource.eval B
      κ+L+bits+2*P.size+code.length ≤ B → modes.length ≤ B →
      ∀ mode : Fin W.before.length → SourcePhysicalPhaseMode,
      let A (i : Fin W.tagged.length) := NativeSourceAttemptAdvice S κ L (nativeSourceAttemptMode W mode i)
      ∃ T : ∀ i : Fin W.tagged.length, NativeSourceClockStageFamily P.n W i (A i) bound,
        (∀ i, (T i).width ≤ bound) ∧
        (∀ (i : Fin W.tagged.length) (a : A i) (trial : Trial 9), request i.val = .test trial →
          NativeSourceClockTestReport code trial (rspAttemptCoinsFromSections (setup (Fin.cast hLen i))
            (nativeSourceAttemptCipherAdvice S κ L (nativeSourceAttemptMode W mode i) a)) ((T i).run a)) ∧
        (∀ (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = false)
          (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth P.n (rank i.val))),
          let k := rank i.val
          let hOut : k = rank (i.val+1) := by dsimp only [k,rank]; rw [nativeSourceAttemptRank_succ,hFlag]; rfl
          let U := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i.val false)
            (nativeOriginalSourceStep P k i.val true) (sourceFirstDecoder code) (fun _ => request i.val)
          let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
          cast (congrArg (NativeSourceLabelState P.n) hOut)
            (nativeSourceLabelKetDensity P.n k (U (Finsupp.single (history,ψ) 1))) =
            ∑ a : A i, nativeSourceAttemptAdviceWeight S κ L (nativeSourceAttemptMode W mode i) • ((T i).run a).labelStep ρ) ∧
        ∀ (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
          (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth P.n (rank i.val))),
          let k := rank i.val
          let hOut : k+1 = rank (i.val+1) := by dsimp only [k,rank]; rw [nativeSourceAttemptRank_succ,hFlag]; rfl
          let b := mode ⟨k,nativeSourceAttemptRank_lt_of_kept W i hFlag⟩
          let R := nativeSourceClockModeHistory P S κ L k i.val atAnchor atAxes reference (sourceFirstDecoder code) b
          let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
          cast (congrArg (NativeSourceLabelState P.n) hOut)
            (nativeSourceLabelKetDensity P.n (k+1) (R (Finsupp.single (history,ψ) 1))) =
            ∑ a : A i, nativeSourceAttemptAdviceWeight S κ L (nativeSourceAttemptMode W mode i) • ((T i).run a).labelStep ρ := by
  obtain ⟨vote,V,hVFinite,hVote⟩ := nativeSourceFixedVote_finiteMachine hS
  obtain ⟨diagnose,D,hDFinite,hDiagnosis⟩ := nativeSourceFixedDiagnosis_finiteMachine hS
  let _ : ∀ j, Fintype (V.tm.Γ j) := hVFinite
  let _ : ∀ j, Fintype (D.tm.Γ j) := hDFinite
  obtain ⟨input,hInput⟩ := nativeSourceOriginalFormatterBudget hS
  obtain ⟨pv,hVoteCosts⟩ := nativeSourceInputSlotResources_polynomial V input
  obtain ⟨pd,hDiagnosisCosts⟩ := nativeSourceInputSlotResources_polynomial D input
  refine ⟨pv+pd,?_⟩
  intro N κ L bits P C₀ d modes code reference anchor setup baseline B coins keep W request rank hLen atAnchor atAxes bound
    hSize hModes mode A
  let budget := input.eval B
  have hVoteBound : pv.eval B ≤ bound := by simp only [bound,Polynomial.eval_add]; exact Nat.le_add_right _ _
  have hDiagnosisBound : pd.eval B ≤ bound := by simp only [bound,Polynomial.eval_add]; exact Nat.le_add_left _ _
  have hP : P.size ≤ B := by omega
  have hCount : W.before.length ≤ modes.length := by
    have h := congrArg List.length (rspSourceKeepWindows_spec keep modes.length N).1
    rw [List.length_map,rspKeptIndices,List.length_take] at h
    exact h.le.trans (Nat.min_le_left _ _)
  have hRank (i : Fin W.tagged.length) : rank i.val ≤ B :=
    (nativeSourceAttemptRank_le W i.val).trans (hCount.trans hModes)
  have hStationary (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = false) := by
    let j := Fin.cast hLen i
    have hCost := hVoteCosts P (rank i.val) i.val (anchor j) B hP (hRank i)
    have hTape := (Nat.le_add_right _ 2).trans (hCost.1.trans hVoteBound)
    exact nativeSourceOriginalStationaryClock_compile (S := S) (κ := κ) (L := L) (bits := bits)
      P W hLen i hFlag code C₀ d modes setup baseline V (fun {tape} c u v a => hVote (tape := tape) c code u v a) budget bound
      (fun a => (hInput P (rank i.val) i.val B code hSize).1 (rspAttemptCoinsFromSections (setup j) a))
      hTape (hCost.2.1.trans hVoteBound)
  have hGrowing (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true) := by
    let j := Fin.cast hLen i
    let k := rank i.val
    let b := mode ⟨k,nativeSourceAttemptRank_lt_of_kept W i hFlag⟩
    have hCost := hDiagnosisCosts P k i.val (atAnchor k) B hP (hRank i)
    exact nativeSourceKeptClockStage_compile (S := S) (κ := κ) (L := L) (bits := bits) P W i hFlag
      atAnchor atAxes reference code (setup j) b D
      (fun Z {tape} c u a => hDiagnosis (tape := tape) Z c code u a) budget bound
      (fun Z a => (hInput P k i.val B code hSize).2 Z (rspAttemptCoinsFromSections (setup j) a))
      (hCost.1.trans hDiagnosisBound) (hCost.2.1.trans hDiagnosisBound)
      (hCost.2.2.1.trans hDiagnosisBound) (hCost.2.2.2.trans hDiagnosisBound)
  let stationary (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = false) := Classical.choose (hStationary i hFlag)
  let growing (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true) := Classical.choose (hGrowing i hFlag)
  let T (i : Fin W.tagged.length) : NativeSourceClockStageFamily P.n W i (A i) bound :=
    NativeSourceClockStageFamily.byOriginalKeep S κ L W mode i bound (stationary i) (growing i)
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i
    cases hFlag : (W.tagged.get i).2 with
    | false =>
      rw [show T i = _ from NativeSourceClockStageFamily.byOriginalKeep_stationary S κ L W mode i bound (stationary i) (growing i) hFlag]
      exact (Classical.choose_spec (hStationary i hFlag)).1
    | true =>
      rw [show T i = _ from NativeSourceClockStageFamily.byOriginalKeep_growing S κ L W mode i bound (stationary i) (growing i) hFlag]
      exact (Classical.choose_spec (hGrowing i hFlag)).1
  · intro i a trial hTrial
    have hFlag := nativeSourceClockTag_test_stationary C₀ d N modes coins i trial hTrial
    exact NativeSourceClockStageFamily.byOriginalKeep_testReport W mode i bound (stationary i) (growing i) hFlag
      code trial (setup (Fin.cast hLen i)) (fun u => (Classical.choose_spec (hStationary i hFlag)).2.1 u trial hTrial) a
  · intro i hFlag history ψ k hOut U ρ
    have hAverage := NativeSourceClockStageFamily.byOriginalKeep_stationary_average S κ L W mode i bound (stationary i) (growing i) hFlag
    have hReplay := (Classical.choose_spec (hStationary i hFlag)).2.2 history ψ
    have hApplied : (∑ a : A i, nativeSourceAttemptAdviceWeight S κ L (nativeSourceAttemptMode W mode i) • ((T i).run a).labelStep) ρ =
        (∑ a, nativeSourceCipherWeight S κ L • ((stationary i hFlag).run a).labelStep) ρ :=
      congrArg (fun F => F ρ) hAverage
    have hSum : (∑ a : A i, nativeSourceAttemptAdviceWeight S κ L (nativeSourceAttemptMode W mode i) • ((T i).run a).labelStep ρ) =
        ∑ a, nativeSourceCipherWeight S κ L • ((stationary i hFlag).run a).labelStep ρ := by
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply] using hApplied
    refine (Eq.trans ?_ hReplay).trans hSum.symm
    let initial : NativeSourceKetHistory P.n k := Finsupp.single (history,ψ) 1
    change cast (congrArg (NativeSourceLabelState P.n) hOut) (nativeSourceLabelKetDensity P.n k (U initial)) = _
    apply congrArg (cast (congrArg (NativeSourceLabelState P.n) hOut))
    apply congrArg (nativeSourceLabelKetDensity P.n k)
    apply congrArg (fun L : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n k => L initial)
    exact rfl
  · intro i hFlag history ψ k hOut b R ρ
    have hAverage := NativeSourceClockStageFamily.byOriginalKeep_growing_average S κ L W mode i bound (stationary i) (growing i) hFlag
    have hReplay := (Classical.choose_spec (hGrowing i hFlag)).2 history ψ
    have hApplied : (∑ a : A i, nativeSourceAttemptAdviceWeight S κ L (nativeSourceAttemptMode W mode i) • ((T i).run a).labelStep) ρ =
        (∑ a, nativeSourceRetainedAdviceWeight S κ L b • ((growing i hFlag).run a).labelStep) ρ :=
      congrArg (fun F => F ρ) hAverage
    have hSum : (∑ a : A i, nativeSourceAttemptAdviceWeight S κ L (nativeSourceAttemptMode W mode i) • ((T i).run a).labelStep ρ) =
        ∑ a, nativeSourceRetainedAdviceWeight S κ L b • ((growing i hFlag).run a).labelStep ρ := by
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply] using hApplied
    let c : NativeSourceChoice := ⟨false,atAnchor k,atAxes k,reference,sourceFirstDecoder code⟩
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let choose := nativeWindowChoice reference (sourceFirstDecoder code) atAnchor (fun j _ => atAxes j) k
    let reserve := nativeSourceSecondKetStep k next (atAnchor k)
    let initial : NativeSourceKetHistory P.n k := Finsupp.single (history,ψ) 1
    have hChoose : choose = (fun _ => c) := by
      funext history
      rfl
    have hMap : R = reserve.comp (nativeSourcePhysicalModeKet k S κ L first next choose b) := by
      unfold R nativeSourceClockModeHistory
      rfl
    refine (Eq.trans ?_ hReplay).trans hSum.symm
    change cast (congrArg (NativeSourceLabelState P.n) hOut) (nativeSourceLabelKetDensity P.n (k+1) (R initial)) = _
    apply congrArg (cast (congrArg (NativeSourceLabelState P.n) hOut))
    apply congrArg (nativeSourceLabelKetDensity P.n (k+1))
    apply congrArg (fun L : NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) => L initial)
    refine hMap.trans ?_
    apply congrArg reserve.comp
    exact congrArg (fun pick => nativeSourcePhysicalModeKet k S κ L first next pick b) hChoose

end QSampVerif.HNTest.NativeLabel
