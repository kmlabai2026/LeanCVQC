import Theorems.Lem_QSampVerif_NativeSourceFormatWords
import Theorems.Lem_QSampVerif_RSPNativeMarkedCausality

set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel HonestSourceEval

theorem rspIndexedMarkedKept_prefix_congr {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d i : ℕ)
    (a b : ℕ → RSPAttemptCoins S κ L bits) (h : ∀ j < i, a j = b j) :
    rspIndexedMarkedKept C₀ K d a i = rspIndexedMarkedKept C₀ K d b i := by
  unfold rspIndexedMarkedKept rspKeptIndices
  congr 2
  apply List.filter_congr
  intro j hj
  simp only [rspIndexedChoice,h j (List.mem_range.mp hj)]

/-- All machine outputs used by a literal marked attempt depend on
its current original coin block, its chosen request, and the mark slots
already reached by that attempt. Tests read no new marked slot. -/
theorem independentMarkedStatic_controls_rank_congr (S : QFHEScheme) (κ L bits C₀ d i : ℕ)
    (modes : List RSPComputationMode) (a b : Str) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (diagnostic : Qubits (tagSampleBits bits)) (twirl : Qubits 19) (phase : Bool) (reference : Question 9) (code : Str) :
    let coins₀ := fun j => rspAttemptCoinsAt S κ L bits j a
    let coins₁ := fun j => rspAttemptCoinsAt S κ L bits j b
    let reach := rspIndexedMarkedKept C₀ modes.length d coins₀ i
    coins₀ i = coins₁ i →
    rspIndexedMarkedKept C₀ modes.length d coins₀ i = rspIndexedMarkedKept C₀ modes.length d coins₁ i →
    (rspIndexedChoice C₀ modes.length d coins₀ i = true →
      (∀ j : Fin modes.length, j.val ≤ reach → aux₀.marks j = aux₁.marks j) ∧
      (∀ j : Fin modes.length, j.val = reach → aux₀.families j = aux₁.families j)) →
    (∀ p : Bool, independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes a reference aux₀ diagnostic =
      independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes b reference aux₁ diagnostic) ∧
    (∀ raw, independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes a aux₀ diagnostic reference code raw =
      independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes b aux₁ diagnostic reference code raw) ∧
    independentMarkedStaticContinuationSetting C₀ d i modes coins₀ aux₀ twirl phase =
      independentMarkedStaticContinuationSetting C₀ d i modes coins₁ aux₁ twirl phase ∧
    rspIndexedMarkedPolicy C₀ d modes coins₀ aux₀ i = rspIndexedMarkedPolicy C₀ d modes coins₁ aux₁ i := by
  intro coins₀ coins₁ reach hCurrent hRank hTape
  have hChoice : rspIndexedChoice C₀ modes.length d coins₀ i = rspIndexedChoice C₀ modes.length d coins₁ i := by
    unfold rspIndexedChoice
    rw [hCurrent]
  have hCount : (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins₀) modes.length i).length =
      (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins₁) modes.length i).length := hRank
  have hRequest : rspIndexedRequest C₀ d modes coins₀ i = rspIndexedRequest C₀ d modes coins₁ i := by
    unfold rspIndexedRequest
    rw [hCount,hCurrent]
  have hOrdinal : rspIndexedCodeIndex C₀ d modes coins₀ i = rspIndexedCodeIndex C₀ d modes coins₁ i := by
    simp only [rspIndexedCodeIndex,hChoice,hCount,hCurrent]
  have hHalf (p : Bool) : (2*i+p.toNat)/2 = i := by cases p <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have hMessage₀ (p : Bool) : independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes a reference aux₀ diagnostic =
      if (2*i+p.toNat)%2 = 0 then independentMarkedFirstPacket (rspIndexedRequest C₀ d modes coins₀ i) reference
        (aux₀.substitution d reach) (sampleRSPTagAxes bits diagnostic) (coins₀ i)
      else (rspIndexedRequest C₀ d modes coins₀ i).secondMessage := by
    simp only [independentMarkedStaticMessage,hHalf,coins₀,reach]
  have hMessage₁ (p : Bool) : independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes b reference aux₁ diagnostic =
      if (2*i+p.toNat)%2 = 0 then independentMarkedFirstPacket (rspIndexedRequest C₀ d modes coins₁ i) reference
        (aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i)) (sampleRSPTagAxes bits diagnostic) (coins₁ i)
      else (rspIndexedRequest C₀ d modes coins₁ i).secondMessage := by
    simp only [independentMarkedStaticMessage,hHalf,coins₁]
  have hPolicy : rspIndexedMarkedPolicy C₀ d modes coins₀ aux₀ i = rspIndexedMarkedPolicy C₀ d modes coins₁ aux₁ i := by
    by_cases hc : rspIndexedChoice C₀ modes.length d coins₀ i = true
    · have agree := hTape hc
      have hs := aux₀.substitution_prefix_congr aux₁ d reach agree.1 agree.2
      simp only [rspIndexedMarkedPolicy,← hChoice,hc,if_true,← hRank]
      exact hs
    · simp only [rspIndexedMarkedPolicy,← hChoice,hc,Bool.false_eq_true,if_false]
  have hCont : independentMarkedStaticContinuationSetting C₀ d i modes coins₀ aux₀ twirl phase =
      independentMarkedStaticContinuationSetting C₀ d i modes coins₁ aux₁ twirl phase := by
    let build (ord : Fin 9) (policy : SourceSubstitution SourceDefectFamily) (coin : RSPAttemptCoins S κ L bits) :=
      let mode := markedModeIndex.symm ⟨ord.val-1,by have := ord.isLt; omega⟩
      (⟨policy,rspPreparationAxes mode.1 mode.2 (sampleRSPTagAxes bits coin.tags),twirl,phase⟩ : MarkedContinuationSetting)
    change build _ _ _ = build _ _ _
    rw [hOrdinal,hPolicy,hCurrent]
  let diagnosis (A : RSPAttemptRequest) (policy : SourceSubstitution SourceDefectFamily) (coin : RSPAttemptCoins S κ L bits)
      (raw : Str) : DefectSetting :=
    let axes := sampleRSPTagAxes bits diagnostic
    let sk := (S.gen κ L (List.ofFn coin.keygen)).1
    let label := decodeFirstReply S sk code (independentMarkedFirstPacket A reference policy axes coin) raw
    match A with
    | .test _ => (fun _ => Z,fun _ => false)
    | .prepare W => (independentMarkedAxes (markedPreparationChoice policy) W axes,markedDefectLabels label)
  have hD₀ (raw : Str) : independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes a aux₀ diagnostic reference code raw =
      diagnosis (rspIndexedRequest C₀ d modes coins₀ i) (aux₀.substitution d reach) (coins₀ i) raw := rfl
  have hD₁ (raw : Str) : independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes b aux₁ diagnostic reference code raw =
      diagnosis (rspIndexedRequest C₀ d modes coins₁ i)
        (aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i)) (coins₁ i) raw := rfl
  by_cases hc : rspIndexedChoice C₀ modes.length d coins₀ i = true
  · have agree := hTape hc
    have hs := aux₀.substitution_prefix_congr aux₁ d reach agree.1 agree.2
    have hs' : aux₀.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₀ i) =
        aux₁.substitution d (rspIndexedMarkedKept C₀ modes.length d coins₁ i) := hs.trans (congrArg (aux₁.substitution d) hRank)
    refine ⟨?_,?_,hCont,hPolicy⟩
    · intro p
      rw [hMessage₀,hMessage₁,hRequest,hCurrent,show aux₀.substitution d reach = _ from hs']
    · intro raw
      rw [hD₀,hD₁,hRequest,hCurrent,show aux₀.substitution d reach = _ from hs']
  · have hTest : rspIndexedRequest C₀ d modes coins₀ i = .test (sourceTrial (sampleSourceCoins (bits+120) (coins₀ i).test)) := by
      change (if rspIndexedChoice C₀ modes.length d coins₀ i then _ else _) = _
      rw [if_neg hc]
    have hTest₁ := hRequest.symm.trans hTest
    refine ⟨?_,?_,hCont,hPolicy⟩
    · intro p
      rw [hMessage₀,hMessage₁,hTest,hTest₁,hCurrent]
      rfl
    · intro raw
      simp only [hD₀,hD₁,hTest,hTest₁,diagnosis]

/-- Equal consumed coin prefixes determine the same literal marked controls. -/
theorem independentMarkedStatic_controls_congr (S : QFHEScheme) (κ L bits C₀ d i : ℕ)
    (modes : List RSPComputationMode) (a b : Str) (aux₀ aux₁ : RSPMarkedTape modes.length)
    (diagnostic : Qubits (tagSampleBits bits)) (twirl : Qubits 19) (phase : Bool) (reference : Question 9) (code : Str) :
    let coins₀ := fun j => rspAttemptCoinsAt S κ L bits j a
    let coins₁ := fun j => rspAttemptCoinsAt S κ L bits j b
    let reach := rspIndexedMarkedKept C₀ modes.length d coins₀ i
    (∀ j ≤ i, coins₀ j = coins₁ j) →
    (rspIndexedChoice C₀ modes.length d coins₀ i = true →
      (∀ j : Fin modes.length, j.val ≤ reach → aux₀.marks j = aux₁.marks j) ∧
      (∀ j : Fin modes.length, j.val = reach → aux₀.families j = aux₁.families j)) →
    (∀ p : Bool, independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes a reference aux₀ diagnostic =
      independentMarkedStaticMessage S κ L bits C₀ d (2*i+p.toNat) modes b reference aux₁ diagnostic) ∧
    (∀ raw, independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes a aux₀ diagnostic reference code raw =
      independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i modes b aux₁ diagnostic reference code raw) ∧
    independentMarkedStaticContinuationSetting C₀ d i modes coins₀ aux₀ twirl phase =
      independentMarkedStaticContinuationSetting C₀ d i modes coins₁ aux₁ twirl phase ∧
    rspIndexedMarkedPolicy C₀ d modes coins₀ aux₀ i = rspIndexedMarkedPolicy C₀ d modes coins₁ aux₁ i := by
  intro coins₀ coins₁ reach hCoins hTape
  have hRank := rspIndexedMarkedKept_prefix_congr C₀ modes.length d i coins₀ coins₁ (fun j hj => hCoins j hj.le)
  exact independentMarkedStatic_controls_rank_congr S κ L bits C₀ d i modes a b aux₀ aux₁ diagnostic twirl phase reference code
    (hCoins i le_rfl) hRank hTape

end QSampVerif.HNTest
