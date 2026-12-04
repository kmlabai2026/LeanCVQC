import Theorems.Lem_QSampVerif_NativeSourceLowRawLabelSplit

set_option autoImplicit false
set_option maxRecDepth 9600
set_option maxHeartbeats 3700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

attribute [local irreducible] nativeMarkedSecondLinear nativeSourceOriginalPacket nativeSourceIdealFixedRawRecord
  nativeSourceMarkedSidePacketKraus nativeSourcePublicTransform nativeCompleteSourceCall

/-- The intervening native circuit is literally the same whenever its
actual requests agree on the window, even when retained labels change. -/
theorem nativeSourceOriginalRawWindowPath_sameRequests (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (left right : ℕ → RSPAttemptRequest)
    (window : List ℕ) (history : List NativeSourcePublicRecord)
    (raw : NativeSourceRawWindow
      (fun i => NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true))
      window) (hRequest : ∀ j ∈ window, left j = right j) :
    nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => left j))
      window history raw =
    nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => right j))
      window history raw := by
  induction window generalizing history with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨r,v⟩ := raw
    let L₀ := nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => left j)
    let R₀ := nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => right j)
    have h₀ : L₀ j history r = R₀ j history r := by
      unfold L₀ R₀ nativeSourceOriginalRawWindowStep
      dsimp only
      rw [hRequest j List.mem_cons_self]
    simp only [nativeSourceRawWindowPath]
    change
      ((nativeSourceRawWindowPath L₀ js (L₀ j history r).1 v).1,
        (nativeSourceRawWindowPath L₀ js (L₀ j history r).1 v).2 * (L₀ j history r).2) =
      ((nativeSourceRawWindowPath R₀ js (R₀ j history r).1 v).1,
        (nativeSourceRawWindowPath R₀ js (R₀ j history r).1 v).2 * (R₀ j history r).2)
    rw [h₀,ih (R₀ j history r).1 v (fun i hi => hRequest i (List.mem_cons_of_mem _ hi))]

theorem nativeSourceOriginalRawWindowPath_matrix_of_tagResampling (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (left right : ℕ → RSPAttemptRequest)
    (window : List ℕ) (h₁ h₂ : List NativeSourcePublicRecord)
    (raw : NativeSourceRawWindow
      (fun i => NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true))
      window) (hRequest : ∀ j ∈ window, left j = right j) :
    (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => left j))
      window h₁ raw).2 =
    (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => right j))
      window h₂ raw).2 := by
  rw [nativeSourceOriginalRawWindowPath_prefix P S κ L k decode left window h₁ raw,
    nativeSourceOriginalRawWindowPath_prefix P S κ L k decode right window h₂ raw]
  have h := nativeSourceOriginalRawWindowPath_sameRequests P S κ L k decode left right window [] raw hRequest
  rw [h]

/-- At an unmarked retained slot, changing the private tag registers
and the fresh reported bits changes only the private labels on its
fixed ideal call. -/
theorem nativeSourceLowKeptBranch_ideal_tagResampling {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choice : NativeSourceChoice) (anchor : Fin 9)
    (history₁ history₂ : List NativeSourcePublicRecord) (before : Matrix (Qubits n) (Qubits n) ℂ)
    (raw : SourceRecord S κ L first) (nextRaw : Qubits next.outW.length)
    (axes : SourceAxisRequest) (label₁ label₂ : Qubits 9) (right : Bool) :
    let leftBranch := nativeSourceLowKeptBranch S κ L first next choice anchor none right history₁ before (.inl (label₁,raw,nextRaw))
    let rightBranch := nativeSourceLowKeptBranch S κ L first next {choice with axes := axes} anchor none right history₂ before (.inl (label₂,raw,nextRaw))
    rightBranch.ideal = leftBranch.ideal.withLabels (fun j => (axes j,label₂ j)) := by
  intro leftBranch rightBranch
  let c : NativeSourceChoice := {choice with ideal := true}
  let c' : NativeSourceChoice := {c with axes := axes}
  let L₀ := nativeSourceIdealFixedRawCall S κ L first next c rfl label₁ raw before nextRaw
  let R₀ := nativeSourceIdealFixedRawCall S κ L first next c' rfl label₂ raw before nextRaw
  have hLeft : leftBranch.ideal = L₀ := rfl
  have hRight : rightBranch.ideal = R₀ := rfl
  rw [hLeft,hRight]
  exact nativeSourceIdealFixedRawCall_withLabels S κ L first next c rfl raw before nextRaw axes label₁ label₂

/-- On a marked retained slot, the private tickets outside that slot
and the earlier recorded classical labels leave its two side
operators unchanged. -/
theorem nativeSourceLowKeptBranch_marked_sameOperators {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choice : NativeSourceChoice) (anchor : Fin 9)
    (history₁ history₂ : List NativeSourcePublicRecord) (before : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (raw : ↥(nativeSourceQuestionSupport S κ L first choice.reference))
    (nextRaw : Qubits next.outW.length) (right : Bool) :
    let leftBranch := nativeSourceLowKeptBranch S κ L first next choice anchor (some f) right history₁ before (.inr (raw,nextRaw))
    let rightBranch := nativeSourceLowKeptBranch S κ L first next choice anchor (some f) right history₂ before (.inr (raw,nextRaw))
    rightBranch.marked = leftBranch.marked := by
  simp only [nativeSourceLowKeptBranch]

end QSampVerif.HNTest.NativeLabel
