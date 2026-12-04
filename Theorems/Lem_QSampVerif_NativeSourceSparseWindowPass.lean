import Theorems.Lem_QSampVerif_NativeSourceRawSelectedAdviceMass
import Theorems.Lem_QSampVerif_NativeSourceSparseWindowOrder
import Theorems.Lem_QSampVerif_NativeSourcePassedDensity

set_option autoImplicit false
set_option maxRecDepth 12400
set_option maxHeartbeats 4700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix

/-- When the raw formulas hold at the original slots, applying the bare
source test to the entire window density gives the exact original sparse
accepted mass. The private advice is sampled once at its own clock slot. -/
theorem nativeSourceSparseWindowPass_of_slotDensities {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (U : ∀ k, ℕ → NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n k)
    (R : ∀ k, ℕ → NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1)) :
    let A := NativeSourceMarkedAdvice S κ L
    let raw := fun j => A × ScheduledHistoryReport P j
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length rounds
    let keep := fixed.retain S C₀ κ L d modes
    let rank := nativeSparseChartCount keep
    let policy := rspIndexedMarkedPolicy C₀ d modes coins tape
    let request := rspIndexedRequest C₀ d modes coins
    let pass (history : List NativeSourcePublicRecord) := rspAttemptChecks C₀ d modes.length
      (nativeSourceGroupedLog modes.length request history)
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    let next (j : ℕ) (p : raw j) := (draw p.1).sparseStep S reference right P C₀ d κ L modes code clip anchor keep j p.2
    let log (j : ℕ) (h : List NativeSourcePublicRecord) (p : raw j) :=
      h ++ [(draw p.1).rawPublicRecord S reference C₀ d κ L modes code clip j p.2]
    let weight (j : ℕ) (p : raw j) := nativeSourceMarkedAdviceWeight S κ L p.1 *
      (if nativeSourceSelectedReport right (policy j) p.2 then 1 else 0)
    let grow := fixed.sparseWindowGrowth S C₀ d κ L modes
    let K := windows.before.length
    let seed := nativeSourceRecordDyad (n := P.n) (k := 0) [] (zeroState P.n)
    let output := nativeAttemptWindow (U K) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n) seed K
        (fun i => (R i.val (windows.before.get i).2).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1)))
    (∀ i : Fin windows.tagged.length, ∀ h (ψ : QState (nativeSourceWidth P.n (rank i.val))),
      nativeSourceWindowSlotLinearOn windows rank grow U R i (nativeSourceRecordDyad (n := P.n) h ψ) =
        ∑ p : raw i.val, weight i.val p • nativeSourceRecordDyad (n := P.n) (log i.val h p) (next i.val p ψ)) →
      nativeSourceHistoryObservable P.n K (fun h => if pass h then 1 else 0) output =
        ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
          nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
            (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a) := by
  intro A raw fixed coins choose windows keep rank policy request pass draw next log weight grow K seed output hSlots
  have hLen : windows.tagged.length = rounds := by simp [windows,rspSourceKeepWindows_tagged]
  have hRank : rank windows.tagged.length = nativeSourceAttemptRank windows windows.tagged.length :=
    fixed.sparseRank_eq_windowRank S C₀ d κ L modes windows.tagged.length hLen.le
  have finalRank : rank windows.tagged.length = K := hRank.trans (nativeSourceAttemptRank_final windows)
  have hD := nativeSourceWindowDensity_onRank_of_raw (P := P) windows rank rfl finalRank grow (zeroState P.n) U R log weight next hSlots
  let D (N : ℕ) (p : NativeArenaHistory raw N) := nativeRawHistoryLog log [] N p
  let W (N : ℕ) (p : NativeArenaHistory raw N) := nativeRawHistoryWeight weight N p
  let Φ (N : ℕ) (p : NativeArenaHistory raw N) := nativeArenaHistoryKet next (zeroState P.n) N p
  let mass (N : ℕ) := ∑ p : NativeArenaHistory raw N, if pass (D N p) then W N p * bornWeight (Φ N p) else 0
  let N := windows.tagged.length
  have hOutput : output = cast (congrArg (NativeSourcePublicState P.n) finalRank)
      (∑ p : NativeArenaHistory raw N, W N p • nativeSourceRecordDyad (n := P.n) (D N p) (Φ N p)) := hD
  rw [hOutput]
  have hEval := nativeSourcePassObservable_cast_rawSum finalRank pass (D N) (Φ N) (W N)
  have hRead : mass rounds = _ := nativeSourceRawSelectedMass_advice S reference right P C₀ d κ L modes code clip anchor setup tape baseline
  exact hEval.trans ((congrArg mass hLen).trans hRead)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
