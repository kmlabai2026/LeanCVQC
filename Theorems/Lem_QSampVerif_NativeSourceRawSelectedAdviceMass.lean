import Theorems.Lem_QSampVerif_NativeSourceRawPublicHistory

set_option autoImplicit false
set_option maxRecDepth 12600
set_option maxHeartbeats 4800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators

/-- Composing the original independent advice and selected raw responses
gives exactly the original positive mass averaged over the advice array.
The final bare source check uses the protected original accumulated log. -/
theorem nativeSourceRawSelectedMass_advice {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L) :
    let A := NativeSourceMarkedAdvice S κ L
    let R := ScheduledHistoryReport P
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let keep := fixed.retain S C₀ κ L d modes
    let policy := rspIndexedMarkedPolicy C₀ d modes coins tape
    let request := rspIndexedRequest C₀ d modes coins
    let selected (j : ℕ) (p : R j) := if nativeSourceSelectedReport right (policy j) p then (1 : ℝ) else 0
    let next (j : ℕ) (a : A) :=
      (nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j
    let record (j : ℕ) (a : A) (p : R j) :=
      (nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)).rawPublicRecord S reference C₀ d κ L modes code clip j p
    let raw := fun j => A × R j
    let log := nativeRawHistoryLog (fun j h (p : raw j) => h++[record j p.1 p.2]) [] rounds
    let φ := nativeArenaHistoryKet (fun j (p : raw j) => next j p.1 p.2) (zeroState P.n) rounds
    let weight := nativeRawHistoryWeight (fun j (p : raw j) => nativeSourceMarkedAdviceWeight S κ L p.1 * selected j p.2) rounds
    (∑ h : NativeArenaHistory raw rounds,
      if rspAttemptChecks C₀ d modes.length (nativeSourceGroupedLog modes.length request (log h)) then
        weight h * bornWeight (φ h) else 0) =
      ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
        nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
          (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a) := by
  intro A R fixed coins keep policy request selected next record raw log φ weight
  let e := nativeRawHistoryAdviceEquiv (fun _ => A) R rounds
  let pass (history : List NativeSourcePublicRecord) := rspAttemptChecks C₀ d modes.length
    (nativeSourceGroupedLog modes.length request history)
  let term (h : NativeArenaHistory raw rounds) := if pass (log h) then weight h * bornWeight (φ h) else 0
  change (∑ h, term h) = _
  rw [← e.symm.sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let x := nativeSourceHistoryInputs_ofAdvice S κ L setup tape a
  let cx := fun j => rspAttemptCoinsAt S κ L bits j x.original
  let marked := rspIndexedMarkedPolicy C₀ d modes cx x.tape
  let req := rspIndexedRequest C₀ d modes cx
  let allow (j : ℕ) (p : R j) := if nativeSourceSelectedReport right (marked j) p then (1 : ℝ) else 0
  let w := ∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)
  obtain ⟨_,hReq,hPolicy,hKeep⟩ := nativeSourceAdviceControls_eq S C₀ d κ L modes setup tape baseline a
  have hSelect : selected = allow := by
    change (fun j p => if nativeSourceSelectedReport right (policy j) p then 1 else 0) = _
    have h : policy = marked := hPolicy
    rw [h]
  let update := x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep
  let χ := nativeArenaHistoryKet update (zeroState P.n) rounds
  let protectedLog (p : NativeArenaHistory R rounds) := nativeSourceProtectedLog modes.length rounds req
    (x.protectedLabel S reference C₀ d κ L modes code clip p)
  have hMass : nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor x =
      ∑ p : NativeArenaHistory R rounds, if rspAttemptChecks C₀ d modes.length (protectedLog p) then
        nativeRawHistoryWeight allow rounds p * bornWeight (χ p) else 0 := by
    have h := nativeSourceSparseAcceptedMass_eq_selectedHistory S reference right P C₀ d κ L modes code clip anchor x
    have hk : keep = x.retain S C₀ κ L d modes := hKeep
    unfold χ update
    rw [hk]
    exact h
  change (∑ p, term (e.symm (a,p))) = w * nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor x
  rw [hMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  let q := e.symm (a,p)
  have hWeight : weight q = w * nativeRawHistoryWeight allow rounds p := by
    have h := nativeRawHistoryWeight_advice (fun _ => nativeSourceMarkedAdviceWeight S κ L) selected rounds q
    change weight q = (∏ i, nativeSourceMarkedAdviceWeight S κ L ((e q).1 i)) * nativeRawHistoryWeight selected rounds (e q).2 at h
    rw [show e q = (a,p) from e.apply_symm_apply (a,p),hSelect] at h
    exact h
  have hKet : φ q = χ p := by
    have h := nativeRawHistoryKet_advice next update (zeroState P.n) rounds q
    change (∀ i : Fin rounds, next i.val ((e q).1 i) = update i.val) → φ q = χ (e q).2 at h
    rw [show e q = (a,p) from e.apply_symm_apply (a,p)] at h
    exact h (fun i => nativeSourceSparseStep_advice_congr S reference right P C₀ d κ L modes code clip anchor setup tape
      (fun _ => a i) a keep i rfl)
  have hLog : nativeSourceGroupedLog modes.length request (log q) = protectedLog p := by
    have hRaw := nativeSourceRawPublicHistory_advice S reference C₀ d κ L modes code clip setup tape a p
    have hGrouped := x.rawHistory_groupedLog S reference C₀ d κ L modes code clip p
    change log q = _ at hRaw
    rw [hRaw,show request = req from hReq]
    exact hGrouped
  change (if rspAttemptChecks C₀ d modes.length (nativeSourceGroupedLog modes.length request (log q)) then
      weight q * bornWeight (φ q) else 0) = _
  rw [hLog,hWeight,hKet]
  cases rspAttemptChecks C₀ d modes.length (protectedLog p) <;> simp [mul_assoc]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
