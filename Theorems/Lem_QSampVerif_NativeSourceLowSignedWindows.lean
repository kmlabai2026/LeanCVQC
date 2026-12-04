import Theorems.Lem_QSampVerif_NativeSourceLowWindowChoices
import Theorems.Lem_QSampVerif_NativeSourceLowActiveRaw
import Theorems.Lem_QSampVerif_NativeSourceRecordedHistory
import Theorems.Lem_QSampVerif_NativeSourceMarkedCrossDensity
import Theorems.Lem_QSampVerif_NativeSourceLowSignedBranch

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

attribute [local irreducible] nativeSourcePublicTransform nativeRetainedSecondTransform
  nativeCompleteSourceCall nativeSourceIdealFixedRawCall NativeSourceFixedIdealCall.original nativeSourceMarkedSidePacketKraus

private noncomputable def nativeSourceLowSignedRetained {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) :
    Option SourceDefectFamily → NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1)
  | none => nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) k
  | some f => nativeSourceFamilyTransform S κ L first next choose k f

private theorem nativeSourceLowSignedKept_density_none (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
    (anchor : Fin 9) (reference : Question 9)
    (hAnchor : (choose k history).anchor = anchor) (hReference : (choose k history).reference = reference) :
    let c := choose k history
    nativeRetainedSecondTransform (n := P.n) k (next k) anchor
      (nativeSourceLowSignedRetained (n := P.n) S κ L k first next choose none (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ raw : NativeSourceLowActiveKeptRaw S κ L (first k) (next k) reference none,
        let x := (show NativeSourceLowActiveKeptRaw S κ L (first k) (next k) c.reference none from hReference.symm ▸ raw)
        let p := nativeSourceLowActiveKeptRaw_toRaw none x
        let left := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor none false history before p
        let right := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor none true history before p
        Finsupp.single left.record (nativeSourceLowSignedBranchLinear left right none ρ) := by
  intro c
  have h := nativeSourceLowKeptBranch_density_chart P S κ L k first next choose none false history before ρ
    anchor reference hAnchor hReference
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro raw _
  let u : NativeSourceLowActiveKeptRaw S κ L (first k) (next k) c.reference none := hReference.symm ▸ raw
  let p := nativeSourceLowActiveKeptRaw_toRaw none u
  let left := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor none false history before p
  let right := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor none true history before p
  have hActive : left.active = true :=
    nativeSourceLowActiveKeptBranch_active S κ L (first k) (next k) c anchor none false history before u
  change Finsupp.single left.record (left.density none ρ) =
    Finsupp.single left.record (nativeSourceLowSignedBranchLinear left right none ρ)
  simp only [NativeSourceLowKeptBranch.density,hActive,if_true,nativeSourceLowSignedBranchLinear,nativeSourceCrossLinear_same]

private theorem nativeSourceLowSignedKept_density_some (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
    (anchor : Fin 9) (reference : Question 9)
    (hReference : (choose k history).reference = reference) :
    let c := choose k history
    nativeRetainedSecondTransform (n := P.n) k (next k) anchor
      (nativeSourceLowSignedRetained (n := P.n) S κ L k first next choose (some f) (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ raw : NativeSourceLowActiveKeptRaw S κ L (first k) (next k) reference (some f),
        let x := (show NativeSourceLowActiveKeptRaw S κ L (first k) (next k) c.reference (some f) from hReference.symm ▸ raw)
        let p := nativeSourceLowActiveKeptRaw_toRaw (some f) x
        let left := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor (some f) false history before p
        let right := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor (some f) true history before p
        Finsupp.single left.record (nativeSourceLowSignedBranchLinear left right (some f) ρ) := by
  subst reference
  intro c
  let support := nativeSourceQuestionSupport S κ L (first k) c.reference
  let value (r : NativeSourcePublicRecord) (second : Qubits (next k).outW.length) : NativeSourcePublicState P.n (k+1) :=
    let M := (nativeMarkedSecondLinear (next k) anchor [] second).toMatrix'
    let K (right : Bool) (s : NativeSourceMarkedSideKrausIndex S κ L (first k)) :=
      M * nativeSourceMarkedSidePacketKraus S κ L (first k) (next k) c f right r s * before
    Finsupp.single (history++[(r.1,tup [r.2.1,List.ofFn second],r.2.2)]) (nativeSourceCrossLinear (K false) (K true) ρ)
  have h := nativeSourceMarkedCrossFixedRawCall_density (n := P.n) k S κ L first next anchor choose f history before ρ
  have hReindex : (∑ p : ↥support × Qubits (next k).outW.length, value p.1.val p.2) =
      ∑ r ∈ support, ∑ second : Qubits (next k).outW.length, value r second :=
    (Fintype.sum_prod_type (fun p : ↥support × Qubits (next k).outW.length => value p.1.val p.2)).trans
      (Finset.sum_coe_sort support (fun r => ∑ second, value r second))
  exact h.trans hReindex.symm

private theorem nativeSourceLowSignedKeptBranch_density (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (family : Option SourceDefectFamily) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
    (anchor : Fin 9) (reference : Question 9)
    (hAnchor : (choose k history).anchor = anchor) (hReference : (choose k history).reference = reference) :
    let c := choose k history
    nativeRetainedSecondTransform (n := P.n) k (next k) anchor
      (nativeSourceLowSignedRetained (n := P.n) S κ L k first next choose family (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ raw : NativeSourceLowActiveKeptRaw S κ L (first k) (next k) reference family,
        let x := (show NativeSourceLowActiveKeptRaw S κ L (first k) (next k) c.reference family from hReference.symm ▸ raw)
        let p := nativeSourceLowActiveKeptRaw_toRaw family x
        let left := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor family false history before p
        let right := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor family true history before p
        Finsupp.single left.record (nativeSourceLowSignedBranchLinear left right family ρ) := by
  cases family with
  | none =>
    exact nativeSourceLowSignedKept_density_none P S κ L k first next choose history before ρ anchor reference hAnchor hReference
  | some f =>
    exact nativeSourceLowSignedKept_density_some P S κ L k first next choose f history before ρ anchor reference hReference

private theorem nativeSourceLowSignedWindowBranch_density (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (anchor : ℕ → Fin 9)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Option SourceDefectFamily) (window : List ℕ)
    (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) :
    let U (j : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
      (nativeOriginalSourceStep P k j true) decode (request j)
    let choose := nativeWindowChoice reference decode anchor axes
    let R := nativeSourceLowSignedRetained (n := P.n) S κ L k first next choose family
    nativeRetainedSecondTransform k (next k) (anchor k) (R (nativeAttemptWindow U window (Finsupp.single history ρ))) =
      ∑ raw : NativeSourceLowActiveWindowRaw P S κ L k (first k) (next k) reference window family,
        let p := nativeSourceLowActiveWindowRaw_toRaw (P := P) raw
        let left := nativeSourceLowWindowBranch P S κ L k (first k) (next k) decode request anchor reference axes
          family false window history p
        let right := nativeSourceLowWindowBranch P S κ L k (first k) (next k) decode request anchor reference axes
          family true window history p
        Finsupp.single left.record (nativeSourceLowSignedBranchLinear left right family ρ) := by
  intro U choose R
  rw [nativeSourceOriginalRawWindow_density P S κ L k decode request window history ρ,map_sum,map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro raw _
  let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history raw
  exact nativeSourceLowSignedKeptBranch_density P S κ L k first next choose family q.1 q.2 ρ
    (anchor k) reference rfl rfl

/-- Resolve the complete original signed low-order source chronology
into its actual recorded history. The two marked operators share each
raw refinement, and every original intervening and trailing response
acts on the same full carried workspace. -/
theorem nativeSourceLowWindows_crossDensity (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (anchor : ℕ → Fin 9)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Fin windows.before.length → Option SourceDefectFamily) (ψ φ : QState P.n) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let second := nativeOriginalRetainedStep P windows true
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (second i.val) reference (windows.before.get i).1 (family i)
    let T (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P N i false)
      (nativeOriginalSourceStep P N i true)
    let W (i : Fin N) (right : Bool) (raw : R i) (h : List NativeSourcePublicRecord) :=
      nativeSourceLowWindowBranch P S κ L i.val (first i.val) (second i.val) decode request anchor reference axes
        (family i) right (windows.before.get i).1 h (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw)
    let mode (i : Fin N) := (family i).elim (.inl true) Sum.inr
    nativeSourcePairedDensity P.n N (nativeSourceMarkedPairWindows P S κ L windows anchor decode request
      (nativeWindowChoice reference decode anchor axes) ψ φ mode) =
      ∑ raw : ∀ i, R i,
        let history := nativeSourceRecordedHistory (fun i u h => (W i false u h).record) raw []
        let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ
        let ρ := dependentChronologicalApply V (Matrix.vecMulVec ψ (star φ)) N
          (fun i => nativeSourceLowSignedBranchLinear (W i false (raw i) (history i.val)) (W i true (raw i) (history i.val)) (family i))
        ∑ tail : NativeSourceRawWindow T windows.after,
          let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L N decode request)
            windows.after (history N) tail
          Finsupp.single q.1 (q.2 * ρ * q.2ᴴ) := by
  intro N first second R T W mode
  let choose := nativeWindowChoice reference decode anchor axes
  let F (i : Fin N) := nativeSourceLowSignedRetained (n := P.n) S κ L i.val first second choose (family i)
  let U k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let G (i : Fin N) := ((nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)).comp (F i)).comp
    (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ
  have hG (i : Fin N) (h : List NativeSourcePublicRecord) (ρ : V i.val) : G i (Finsupp.single h ρ) =
      ∑ raw : R i, Finsupp.single (W i false raw h).record
        (nativeSourceLowSignedBranchLinear (W i false raw h) (W i true raw h) (family i) ρ) :=
    nativeSourceLowSignedWindowBranch_density P S κ L i.val first second decode request anchor reference axes
      (family i) (windows.before.get i).1 h ρ
  rw [nativeSourceMarkedPairWindows_density]
  have hMode (i : Fin N) :
      (match mode i with
        | .inl b => nativeSourcePublicTransform S κ L first second (fun j h => {choose j h with ideal := b}) i.val
        | .inr f => nativeSourceFamilyTransform S κ L first second choose i.val f) = F i := by
    cases h : family i <;> simp only [mode,F,nativeSourceLowSignedRetained,h,Option.elim_none,Option.elim_some]
  change nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star φ)) windows anchor decode request
    (fun i => match mode i with
      | .inl b => nativeSourcePublicTransform S κ L first second (fun j h => {choose j h with ideal := b}) i.val
      | .inr f => nativeSourceFamilyTransform S κ L first second choose i.val f) = _
  rw [funext hMode,nativeSourceOriginalWindows_apply]
  change nativeAttemptWindow (U N) windows.after
    (dependentChronologicalApply (fun k => List NativeSourcePublicRecord →₀ V k)
      (Finsupp.single [] (Matrix.vecMulVec ψ (star φ))) N G) = _
  rw [nativeSourceRecordedHistory_apply (V := V) (R := R) _ _ G hG,map_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let history := nativeSourceRecordedHistory (fun i u h => (W i false u h).record) raw []
  let ρ := dependentChronologicalApply V (Matrix.vecMulVec ψ (star φ)) N
    (fun i => nativeSourceLowSignedBranchLinear (W i false (raw i) (history i.val)) (W i true (raw i) (history i.val)) (family i))
  exact nativeSourceOriginalRawWindow_density P S κ L N decode request windows.after (history N) ρ

end QSampVerif.HNTest.NativeLabel
