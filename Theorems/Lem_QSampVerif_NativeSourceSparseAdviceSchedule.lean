import Theorems.Lem_QSampVerif_NativeSourceSparseLocalAdvice
import Theorems.Lem_QSampVerif_NativeSourceSparseProtectedLog

set_option autoImplicit false
set_option maxRecDepth 11800
set_option maxHeartbeats 3600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

private theorem sourceCoins_past_end (S : QFHEScheme) (κ L bits i : ℕ) (raw : Str)
    (h : raw.length ≤ i * rspAttemptCoinWidth S κ L bits) :
    rspAttemptCoinsAt S κ L bits i raw = rspAttemptCoinsAt S κ L bits i [] := by
  apply RSPAttemptCoins.ext <;> funext v <;> change raw.getD _ false = false <;> apply List.getD_eq_default <;> omega

/-- The full parsed seed function is the split original seed bank with
the same zero padding after its last attempt. -/
theorem sourceAdviceCoins_eq_sections {rounds K bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape K)
    (advice : Fin rounds → NativeSourceMarkedAdvice S κ L) :
    (fun j => rspAttemptCoinsAt S κ L bits j (nativeSourceHistoryInputs_ofAdvice S κ L setup tape advice).original) =
      rspSourceSectionCoins setup (fun j => (advice j).1) := by
  funext j
  by_cases hj : j < rounds
  · exact (sourceAdviceCoins_fin S κ L setup tape advice ⟨j,hj⟩).trans
      (rspSourceSectionCoins_fin setup (fun i => (advice i).1) ⟨j,hj⟩).symm
  · let pre := (nativeSourceHistoryInputs_ofAdvice S κ L setup tape advice).original
    have hLen : pre.length = rounds * rspAttemptCoinWidth S κ L bits := List.length_ofFn
    rw [sourceCoins_past_end S κ L bits j pre (hLen.le.trans (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hj)))]
    simp only [rspSourceSectionCoins,dif_neg hj]
    rfl

/-- For fixed original scheduling and test coins, private advice leaves
the attempt choices, requests, and growing chart schedule invariant. -/
theorem nativeSourceAdviceControls_eq {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (a b : Fin rounds → NativeSourceMarkedAdvice S κ L) :
    let x := nativeSourceHistoryInputs_ofAdvice S κ L setup tape a
    let y := nativeSourceHistoryInputs_ofAdvice S κ L setup tape b
    let cx j := rspAttemptCoinsAt S κ L bits j x.original
    let cy j := rspAttemptCoinsAt S κ L bits j y.original
    rspIndexedChoice C₀ modes.length d cx = rspIndexedChoice C₀ modes.length d cy ∧
      rspIndexedRequest C₀ d modes cx = rspIndexedRequest C₀ d modes cy ∧
      rspIndexedMarkedPolicy C₀ d modes cx x.tape = rspIndexedMarkedPolicy C₀ d modes cy y.tape ∧
      x.retain S C₀ κ L d modes = y.retain S C₀ κ L d modes := by
  intro x y cx cy
  have hx := sourceAdviceCoins_eq_sections S κ L setup tape a
  have hy := sourceAdviceCoins_eq_sections S κ L setup tape b
  change cx = _ at hx
  change cy = _ at hy
  have hKeep : rspIndexedChoice C₀ modes.length d cx = rspIndexedChoice C₀ modes.length d cy := by
    rw [hx,hy]
    exact rspIndexedChoice_sections C₀ modes.length d setup _ _
  have hReq : rspIndexedRequest C₀ d modes cx = rspIndexedRequest C₀ d modes cy := by
    rw [hx,hy]
    exact rspIndexedRequest_sections C₀ d modes setup _ _
  have hRank : rspIndexedMarkedKept C₀ modes.length d cx = rspIndexedMarkedKept C₀ modes.length d cy := by
    unfold rspIndexedMarkedKept
    rw [hKeep]
  refine ⟨hKeep,hReq,?_,?_⟩
  · funext j
    change (if rspIndexedChoice C₀ modes.length d cx j then tape.substitution d (rspIndexedMarkedKept C₀ modes.length d cx j) else .real) =
      (if rspIndexedChoice C₀ modes.length d cy j then tape.substitution d (rspIndexedMarkedKept C₀ modes.length d cy j) else .real)
    rw [hKeep,hRank]
  · funext j
    change (rspIndexedChoice C₀ modes.length d cx j && decide (rspIndexedMarkedKept C₀ modes.length d cx j < modes.length)) =
      (rspIndexedChoice C₀ modes.length d cy j && decide (rspIndexedMarkedKept C₀ modes.length d cy j < modes.length))
    rw [hKeep,hRank]

/-- The complete original public record at one attempt reads only its
current advice when the original setup and selected tape are fixed. -/
theorem nativeSourcePublicRecord_advice_congr {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (a b : Fin rounds → NativeSourceMarkedAdvice S κ L) (i : Fin rounds) (h : a i = b i)
    (p : ScheduledHistoryReport P i) :
    (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a).publicRecordAt S reference C₀ d κ L modes code clip i p =
      (nativeSourceHistoryInputs_ofAdvice S κ L setup tape b).publicRecordAt S reference C₀ d κ L modes code clip i p := by
  let x := nativeSourceHistoryInputs_ofAdvice S κ L setup tape a
  let y := nativeSourceHistoryInputs_ofAdvice S κ L setup tape b
  let cx j := rspAttemptCoinsAt S κ L bits j x.original
  let cy j := rspAttemptCoinsAt S κ L bits j y.original
  obtain ⟨hChoose,hRequest,hPolicy,hRetain⟩ := nativeSourceAdviceControls_eq S C₀ d κ L modes setup tape a b
  have hCurrent : cx i = cy i := by
    change rspAttemptCoinsAt S κ L bits i x.original = rspAttemptCoinsAt S κ L bits i y.original
    rw [sourceAdviceCoins_fin S κ L setup tape a i,sourceAdviceCoins_fin S κ L setup tape b i,h]
  have hRank : rspIndexedMarkedKept C₀ modes.length d cx i = rspIndexedMarkedKept C₀ modes.length d cy i := by
    unfold rspIndexedMarkedKept
    exact congrArg (fun f => (rspKeptIndices f modes.length i).length) hChoose
  have hAxis : x.diagnostic i = y.diagnostic i := by
    change sourceDiagnosticRepresentative bits (a i).2.1 = sourceDiagnosticRepresentative bits (b i).2.1
    rw [h]
  have hm := (independentMarkedStatic_controls_rank_congr S κ L bits C₀ d i.val modes x.original y.original
    x.tape y.tape (x.diagnostic i) (x.twirl i) (x.phase i) reference code hCurrent hRank
      (fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩)).1 false
  have hPacket : x.message S reference C₀ d κ L modes i false = y.message S reference C₀ d κ L modes i false :=
    hm.trans (congrArg (independentMarkedStaticMessage S κ L bits C₀ d (2*i.val+false.toNat) modes y.original reference y.tape) hAxis)
  have hLabel : x.protectedLabelAt S reference C₀ d κ L modes code clip i p =
      y.protectedLabelAt S reference C₀ d κ L modes code clip i p := by
    have hReq : rspIndexedRequest C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k x.original) i.val =
        rspIndexedRequest C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k y.original) i.val := congrFun hRequest i.val
    have hKeep : x.retain S C₀ κ L d modes i.val = y.retain S C₀ κ L d modes i.val := congrFun hRetain i.val
    have hPol : rspIndexedMarkedPolicy C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k x.original) x.tape i.val =
        rspIndexedMarkedPolicy C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k y.original) y.tape i.val := congrFun hPolicy i.val
    have hCoin : rspAttemptCoinsAt S κ L bits i.val x.original = rspAttemptCoinsAt S κ L bits i.val y.original := hCurrent
    simp only [NativeSourceHistoryInputs.protectedLabelAt,hReq,hKeep,hPol,hCoin,hPacket]
  exact Prod.ext hPacket (Prod.ext rfl hLabel)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
