import Theorems.Lem_QSampVerif_NativeSourceScheduledCausality
import Theorems.Lem_QSampVerif_NativeSourceSparseReplay
import Theorems.Lem_QSampVerif_NativeSourceIndependentMarkedAdvice
import Theorems.Lem_QSampVerif_RSPSourceSetupSeparation

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 4100000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

attribute [local irreducible] nativeMarkedRoundBranch nativeChartResponse

/-- A sparse attempt only uses the current private cipher and auxiliary
draws, the current capped retained rank, and the prescribed marked tape. -/
theorem NativeSourceHistoryInputs.sparseStep_congr_local {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x y : NativeSourceHistoryInputs rounds modes.length bits) (retain : ℕ → Bool)
    (i : Fin rounds)
    (hCurrent : rspAttemptCoinsAt S κ L bits i x.original = rspAttemptCoinsAt S κ L bits i y.original)
    (hRank : rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i =
      rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j y.original) i)
    (hTape : x.tape = y.tape) (hDiag : x.diagnostic i = y.diagnostic i)
    (hTwirl : x.twirl i = y.twirl i) (hPhase : x.phase i = y.phase i) :
    x.sparseStep S reference right P C₀ d κ L modes code clip anchor retain i.val =
      y.sparseStep S reference right P C₀ d κ L modes code clip anchor retain i.val := by
  let cx := fun j => rspAttemptCoinsAt S κ L bits j x.original
  let cy := fun j => rspAttemptCoinsAt S κ L bits j y.original
  obtain ⟨hm,hd,hc,hp⟩ := independentMarkedStatic_controls_rank_congr S κ L bits C₀ d i.val modes x.original y.original
    x.tape y.tape (x.diagnostic i) (x.twirl i) (x.phase i) reference code hCurrent hRank (fun _ => by rw [hTape]; simp)
  have hMessage (b : Bool) : x.message S reference C₀ d κ L modes i b = y.message S reference C₀ d κ L modes i b :=
    (hm b).trans (congrArg (independentMarkedStaticMessage S κ L bits C₀ d (2*i.val+b.toNat) modes y.original reference y.tape) hDiag)
  let k := nativeSparseChartCount retain i.val
  let core := nativeSourceLiveCore P.n k
  let first := markedOriginalStep P (2*i.val)
  let second := markedOriginalStep P (2*i.val+1)
  funext report ψ
  by_cases hKeep : retain i.val = true
  · let cast := (finCongr (congrArg (nativeSourceWidth P.n)
      (show k+1 = nativeSparseChartCount retain (i.val+1) by simp [k,nativeSparseChartCount,hKeep]))).toEmbedding
    let raw := (List.ofFn report.1).take clip
    let diagnosis (a : NativeSourceHistoryInputs rounds modes.length bits) :=
      independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes a.original a.tape (a.diagnostic i) reference code raw
    have hDiagnosis : diagnosis x = diagnosis y :=
      (hd raw).trans (congrArg (fun fresh => independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes
        y.original y.tape fresh reference code raw) hDiag)
    have hCont : independentMarkedStaticContinuationSetting C₀ d i.val modes cx x.tape (x.twirl i) (x.phase i) =
        independentMarkedStaticContinuationSetting C₀ d i.val modes cy y.tape (y.twirl i) (y.phase i) :=
      hc.trans (congrArg₂ (independentMarkedStaticContinuationSetting C₀ d i.val modes cy y.tape) hTwirl hPhase)
    let params (a : NativeSourceHistoryInputs rounds modes.length bits) :
        DefectSetting × MarkedContinuationSetting × SourceSubstitution SourceDefectFamily × Str × Str :=
      let coins := fun j => rspAttemptCoinsAt S κ L bits j a.original
      (diagnosis a,independentMarkedStaticContinuationSetting C₀ d i.val modes coins a.tape (a.twirl i) (a.phase i),
        rspIndexedMarkedPolicy C₀ d modes coins a.tape i.val,
        a.message S reference C₀ d κ L modes i false,a.message S reference C₀ d κ L modes i true)
    let run (a : DefectSetting × MarkedContinuationSetting × SourceSubstitution SourceDefectFamily × Str × Str) :=
      Steane.onRegister cast (nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) a.1
        (markedPolicyRecord right a.2.2.1 0) report.2.1.1 a.2.1 a.2.2.2.2 report.2.1.2
        (report.2.2 ∘ Fin.cast (placeSourceRound_report_length core second)) (nativeChartResponse core first a.2.2.2.1 ψ report.1))
    have hArgs : params x = params y := Prod.ext hDiagnosis (Prod.ext hCont (Prod.ext hp (Prod.ext (hMessage false) (hMessage true))))
    simp only [NativeSourceHistoryInputs.sparseStep,dif_pos i.isLt,dif_pos hKeep]
    change run (params x) = run (params y)
    exact congrArg run hArgs
  · simp only [NativeSourceHistoryInputs.sparseStep,dif_pos i.isLt,dif_neg hKeep,hMessage false,hMessage true]

/-- Reconstruct the original verifier input for fixed setup choices and
one independent marked advice value at each original attempt. -/
noncomputable def nativeSourceHistoryInputs_ofAdvice {rounds K bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape K)
    (advice : Fin rounds → NativeSourceMarkedAdvice S κ L) : NativeSourceHistoryInputs rounds K bits :=
  NativeSourceHistoryInputs.ofExactAxes
    (List.ofFn ((rspCoinTapeSections S κ L bits rounds).symm (setup,fun i => (advice i).1)))
    tape (fun i => (advice i).2.1) (fun i => (advice i).2.2)

/-- The original seed at the current slot reads exactly its fixed setup
and its independent local cryptographic advice. -/
theorem sourceAdviceCoins_fin {rounds K bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape K)
    (advice : Fin rounds → NativeSourceMarkedAdvice S κ L) (i : Fin rounds) :
    rspAttemptCoinsAt S κ L bits i.val (nativeSourceHistoryInputs_ofAdvice S κ L setup tape advice).original =
      rspAttemptCoinsFromSections (setup i) (advice i).1 := by
  have h := rspSourceSectionCoins_parse setup (fun j => (advice j).1) [] i
  change rspAttemptCoinsAt S κ L bits i.val
    (List.ofFn ((rspCoinTapeSections S κ L bits rounds).symm (setup,fun j => (advice j).1))) = _
  simpa only [List.append_nil,rspSourceSectionCoins_fin] using h

/-- Adjacent source transfers can take a single independent advice
draw at the current original clock slot. All other cipher and auxiliary
entries can be fixed, holding the original setup and marked tape fixed. -/
theorem nativeSourceSparseStep_advice_congr {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (a b : Fin rounds → NativeSourceMarkedAdvice S κ L) (retain : ℕ → Bool) (i : Fin rounds) (h : a i = b i) :
    (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a).sparseStep S reference right P C₀ d κ L modes code clip anchor retain i.val =
      (nativeSourceHistoryInputs_ofAdvice S κ L setup tape b).sparseStep S reference right P C₀ d κ L modes code clip anchor retain i.val := by
  let x := nativeSourceHistoryInputs_ofAdvice S κ L setup tape a
  let y := nativeSourceHistoryInputs_ofAdvice S κ L setup tape b
  have hCurrent : rspAttemptCoinsAt S κ L bits i.val x.original = rspAttemptCoinsAt S κ L bits i.val y.original := by
    rw [sourceAdviceCoins_fin S κ L setup tape a i,sourceAdviceCoins_fin S κ L setup tape b i,h]
  have hRank : rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val =
      rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j y.original) i.val := by
    unfold rspIndexedMarkedKept
    apply congrArg List.length
    apply rspKeptIndices_congr
    intro j hj
    unfold rspIndexedChoice
    let slot : Fin rounds := ⟨j,hj.trans i.isLt⟩
    change rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits slot.val x.original).keep =
      rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits slot.val y.original).keep
    rw [sourceAdviceCoins_fin S κ L setup tape a slot,sourceAdviceCoins_fin S κ L setup tape b slot]
    rfl
  have hDiag : x.diagnostic i = y.diagnostic i := by
    change sourceDiagnosticRepresentative bits (a i).2.1 = sourceDiagnosticRepresentative bits (b i).2.1
    rw [h]
  have hTwirl : x.twirl i = y.twirl i := by
    change (a i).2.2 ∘ NativePacket.coreWire 19 1 = (b i).2.2 ∘ NativePacket.coreWire 19 1
    rw [h]
  have hPhase : x.phase i = y.phase i := by
    change (a i).2.2 (NativePacket.packetWire 19 1 0) = (b i).2.2 (NativePacket.packetWire 19 1 0)
    rw [h]
  exact x.sparseStep_congr_local S reference right P C₀ d κ L modes code clip anchor y retain i hCurrent hRank rfl hDiag hTwirl hPhase

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
