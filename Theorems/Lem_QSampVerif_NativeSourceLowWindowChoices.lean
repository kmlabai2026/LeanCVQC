import Theorems.Lem_QSampVerif_NativeSourceLowKeptPhysical
import Theorems.Lem_QSampVerif_NativeSourceRecordedHistory

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

attribute [local irreducible] nativeSourcePublicTransform nativeRetainedSecondTransform nativeCompleteSourceCall
  nativeSourceIdealFixedRawCall NativeSourceFixedIdealCall.original nativeSourceMarkedSidePacketKraus

private theorem nativeSourceTwoRawChoices {A B V Y : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid V] [AddCommMonoid Y] [Module ℝ V] [Module ℝ Y]
    (D : V →ₗ[ℝ] Y) (start : A → V) (emit : A → B → Y)
    (h : ∀ a, D (start a) = ∑ b, emit a b) :
    D (∑ a, start a) = ∑ p : A × B, emit p.1 p.2 := by
  simp only [map_sum,Fintype.sum_prod_type,h]

theorem nativeSourceLowWindowBranch_density (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (anchor : ℕ → Fin 9)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Option SourceDefectFamily) (right : Bool) (window : List ℕ)
    (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) :
    let U (j : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
      (nativeOriginalSourceStep P k j true) decode (request j)
    let choose := nativeWindowChoice reference decode anchor axes
    let mode := family.elim (.inl true) Sum.inr
    nativeRetainedSecondTransform (n := P.n) k (next k) (anchor k)
      (nativeSourceMarkedSideRetainedDensity (n := P.n) S κ L first next choose right k mode
        (nativeAttemptWindow U window (Finsupp.single history ρ))) =
      ∑ raw : NativeSourceLowActiveWindowRaw P S κ L k (first k) (next k) reference window family,
        let q := nativeSourceLowWindowBranch P S κ L k (first k) (next k) decode request anchor reference axes
          family right window history (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw)
        Finsupp.single q.record (q.density family ρ) := by
  intro U choose mode
  let D := (nativeRetainedSecondTransform (n := P.n) k (next k) (anchor k)).comp
    (nativeSourceMarkedSideRetainedDensity (n := P.n) S κ L first next choose right k mode)
  let A := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P k j false) (nativeOriginalSourceStep P k j true)) window
  let B := NativeSourceLowActiveKeptRaw S κ L (first k) (next k) reference family
  let Q (raw : A) := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history raw
  let start (raw : A) : NativeSourcePublicState P.n k := Finsupp.single (Q raw).1 ((Q raw).2 * ρ * (Q raw).2ᴴ)
  let emit (a : A) (b : B) : NativeSourcePublicState P.n (k+1) :=
    let q := nativeSourceLowKeptBranch S κ L (first k) (next k) (choose k (Q a).1) (anchor k)
      family right (Q a).1 (Q a).2 (nativeSourceLowActiveKeptRaw_toRaw family b)
    Finsupp.single q.record (q.density family ρ)
  have hStart : nativeAttemptWindow U window (Finsupp.single history ρ) = ∑ a, start a :=
    nativeSourceOriginalRawWindow_density P S κ L k decode request window history ρ
  have hStep (a : A) : D (start a) = ∑ b : B, emit a b :=
    nativeSourceLowKeptBranch_density_chart P S κ L k first next choose family right (Q a).1 (Q a).2 ρ
      (anchor k) reference rfl rfl
  let B' := NativeSourceLowActiveWindowRaw P S κ L k (first k) (next k) reference window family
  let value (raw : B') : NativeSourcePublicState P.n (k+1) :=
    let q := nativeSourceLowWindowBranch P S κ L k (first k) (next k) decode request anchor reference axes
      family right window history (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw)
    Finsupp.single q.record (q.density family ρ)
  have hEmit (p : A × B) : emit p.1 p.2 = value p := by
    rcases p with ⟨a,b⟩
    rfl
  have hSum := (congrArg D hStart).trans (nativeSourceTwoRawChoices D start emit hStep)
  have hRaw : (∑ p : A × B, emit p.1 p.2) = ∑ p : B', value p := by
    change (∑ p : A × B, emit p.1 p.2) = ∑ p : A × B, value p
    exact Finset.sum_congr rfl fun p _ => hEmit p
  exact hSum.trans hRaw

/-- Resolve the complete original low-source positive side into
physical histories. Each pristine input is an original ideal retained
call, each designated marked input has its own exact Kraus family,
and no intervening or trailing raw reply is erased. -/
theorem nativeSourceLowWindows_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (anchor : ℕ → Fin 9)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Fin windows.before.length → Option SourceDefectFamily) (right : Bool) (ψ : QState P.n) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let second := nativeOriginalRetainedStep P windows true
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (second i.val) reference (windows.before.get i).1 (family i)
    let T (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P N i false)
      (nativeOriginalSourceStep P N i true)
    let W (i : Fin N) (raw : R i) (h : List NativeSourcePublicRecord) :=
      nativeSourceLowWindowBranch P S κ L i.val (first i.val) (second i.val) decode request anchor reference axes
        (family i) right (windows.before.get i).1 h (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw)
    let mode (i : Fin N) := (family i).elim (.inl true) Sum.inr
    nativeSourceKetDensity P.n N (nativeSourceMarkedSideWindows P S κ L windows anchor decode request
      (nativeWindowChoice reference decode anchor axes) ψ mode right) =
      ∑ raw : ∀ i, R i,
        let history := nativeSourceRecordedHistory (fun i u h => (W i u h).record) raw []
        let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ
        let ρ := dependentChronologicalApply V (Matrix.vecMulVec ψ (star ψ)) N
          (fun i => (W i (raw i) (history i.val)).densityLinear (family i))
        ∑ tail : NativeSourceRawWindow T windows.after,
          let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L N decode request)
            windows.after (history N) tail
          Finsupp.single q.1 (q.2 * ρ * q.2ᴴ) := by
  intro N first second R T W mode
  let choose := nativeWindowChoice reference decode anchor axes
  let F (i : Fin N) := nativeSourceMarkedSideRetainedDensity (n := P.n) S κ L first second choose right i.val (mode i)
  let U k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let G (i : Fin N) := ((nativeRetainedSecondTransform (n := P.n) i.val (second i.val) (anchor i.val)).comp (F i)).comp
    (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ
  have hG (i : Fin N) (h : List NativeSourcePublicRecord) (ρ : V i.val) :
      G i (Finsupp.single h ρ) =
        ∑ raw : R i, Finsupp.single (W i raw h).record ((W i raw h).densityLinear (family i) ρ) :=
    nativeSourceLowWindowBranch_density P S κ L i.val first second decode request anchor reference axes
      (family i) right (windows.before.get i).1 h ρ
  rw [nativeSourceMarkedSideWindows_density,nativeSourceOriginalWindows_apply]
  change nativeAttemptWindow (U N) windows.after
    (dependentChronologicalApply (fun k => List NativeSourcePublicRecord →₀ V k)
      (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) N G) = _
  rw [nativeSourceRecordedHistory_apply (V := V) (R := R) _ _ G hG,map_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let history := nativeSourceRecordedHistory (fun i u h => (W i u h).record) raw []
  let ρ := dependentChronologicalApply V (Matrix.vecMulVec ψ (star ψ)) N
    (fun i => (W i (raw i) (history i.val)).densityLinear (family i))
  exact nativeSourceOriginalRawWindow_density P S κ L N decode request windows.after (history N) ρ

end QSampVerif.HNTest.NativeLabel
