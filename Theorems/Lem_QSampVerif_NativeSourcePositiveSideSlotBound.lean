import Theorems.Lem_QSampVerif_NativeSourceSparseWindowPass

set_option autoImplicit false
set_option maxRecDepth 12400
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- The native transfer at a retained rank includes the original
reserved reply at that rank's actual clock position. -/
noncomputable def nativeSourcePositiveRetainedSlot (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) (k _ : ℕ) :
    NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1) :=
  if hk : k < windows.before.length then
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    (nativeRetainedSecondTransform k (next k) (anchor k)).comp
      (nativeSourceMarkedSideRetainedDensity S κ L first next choose right k (mode ⟨k,hk⟩))
  else 0

/-- The actual original terminal positive side is bounded by the exact
accepted sparse mass whenever its individual original replies agree with
the window transfers. This applies to each marked high or low term. -/
theorem nativeSourcePositiveSideSlotBound_of_raw {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (keptAnchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hContract : ∀ h, (1-effect h).PosSemidef) :
    let A := NativeSourceMarkedAdvice S κ L
    let raw := fun j => A × ScheduledHistoryReport P j
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length rounds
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
    let U (k i : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) (sourceFirstDecoder code) (fun _ => request i)
    ∀ (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily),
    let R := nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right
    (∀ h, pass h = false → effect h = 0) →
    (∀ i : Fin windows.tagged.length, ∀ h (ψ : QState (nativeSourceWidth P.n (rank i.val))),
      nativeSourceWindowSlotLinearOn windows rank grow U R i (nativeSourceRecordDyad (n := P.n) h ψ) =
        ∑ p : raw i.val, weight i.val p • nativeSourceRecordDyad (n := P.n) (log i.val h p) (next i.val p ψ)) →
    nativeSourcePairedSideMass effect
      (nativeSourceMarkedPairWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
        (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode) right ≤
      ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
        nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
          (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a) := by
  intro A raw fixed coins windows keep rank policy request pass draw next log weight grow U mode R hReject hSlots
  have hSide := nativeSourcePairedSideMass_le_passWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
    (fun i _ => request i) choose (zeroState P.n) mode right effect pass hContract hReject
  refine hSide.trans_eq ?_
  have h := nativeSourceSparseWindowPass_of_slotDensities S reference right P C₀ d κ L modes code clip anchor setup tape baseline U R hSlots
  rw [nativeSourceOriginalWindows_apply]
  refine (congrArg (nativeSourceHistoryObservable P.n windows.before.length (fun h => if pass h then 1 else 0)) ?_).trans h
  apply congrArg (nativeAttemptWindow (U windows.before.length) windows.after)
  change dependentChronologicalApply (NativeSourcePublicState P.n) (nativeSourceRecordDyad (n := P.n) [] (zeroState P.n))
      windows.before.length _ = dependentChronologicalApply (NativeSourcePublicState P.n)
        (nativeSourceRecordDyad (n := P.n) [] (zeroState P.n)) windows.before.length _
  apply congrArg (dependentChronologicalApply (NativeSourcePublicState P.n)
    (nativeSourceRecordDyad (n := P.n) [] (zeroState P.n)) windows.before.length)
  funext i
  have hR : R i.val (windows.before.get i).2 =
      (nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (keptAnchor i.val)).comp
        (nativeSourceMarkedSideRetainedDensity S κ L (nativeOriginalRetainedStep P windows false)
          (nativeOriginalRetainedStep P windows true) choose right i.val (mode i)) := by
    unfold R nativeSourcePositiveRetainedSlot
    rw [dif_pos i.isLt]
  rw [hR]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
