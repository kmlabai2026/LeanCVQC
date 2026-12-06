import Theorems.Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm
import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAxisAverage
import Theorems.Lem_QSampVerif_NativeSourcePristineComputationFold
import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphFullClock

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The canonical marked low term on a specified original keep
schedule and its actual verifier requests. -/
noncomputable def nativeSourceCanonicalPristineLowReadoutOnSchedule {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) : Y :=
  let K := p.side*p.side
  let windows := rspSourceKeepWindows pick K N
  if hFull : windows.before.length = K then
    let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    have hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let start := zeroState P.n
    let input := Matrix.vecMulVec start (star start)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star start).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
      (nativeSourceWindowKeptAnchor windows anchor) request hRequest family hMarked initial fun path hKeep =>
      path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep)
  else 0

/-- Read a canonical marked source term using the same fixed kept
schedule for every original first-axis tape with a given keep/test
background. Only the literal original requests change across its
first-axis samples. -/
theorem nativeSourceCanonicalPristineLowReadout_axisChart {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120)) (axis baseline : Fin N → Qubits 2)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let base := fun i => (bg i,baseline i)
    let coins (tags : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axis i)) tags) cipher
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N base (fun _ _ => Z)) cipher)
    let request (tags : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes (coins tags)
    let hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick := fun tags =>
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalComputationSetup_controls bg axis baseline tags cipher p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls base tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1)
    nativeSourceCanonicalPristineLowReadout P p N hK (fun i => (bg i,axis i)) cipher reference anchor t T f read =
      nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick request hRequest reference anchor t T f read := by
  intro base coins pick request hRequest
  let axisPick := rspIndexedChoice p.calibration p.modes.length p.defect (coins (fun _ _ => Z))
  have hPick : axisPick = pick :=
    (nativeSourceOriginalComputationSetup_controls bg axis baseline (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
  have hActual : ∀ tags, sourceRequestPrepares (request tags) = axisPick := fun tags =>
    (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
      (nativeSourceOriginalTagSetup_controls (fun i => (bg i,axis i)) tags (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1
  have hCongr (x y : ℕ → Bool) (hx : ∀ tags, sourceRequestPrepares (request tags) = x)
      (hy : ∀ tags, sourceRequestPrepares (request tags) = y) (h : x = y) :
      nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK x request hx reference anchor t T f read =
        nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK y request hy reference anchor t T f read := by
    subst y
    rfl
  change nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK axisPick request hActual reference anchor t T f read = _
  exact hCongr axisPick pick hActual hRequest hPick

/-- Split the actual canonical source setup average at the original
graph clocks. The keep/test sample and the complement of those
first-axis coins are held outside the independent active-axis average. -/
theorem nativeSourceCanonicalPristineLowReadout_graphAxes {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let B := Fin N → Qubits p.bits × Qubits (p.bits+120)
    let pick (bg : B) := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let I (bg : B) := Fin (min m (rspSourceKeepWindows (pick bg) p.modes.length N).before.length)
    let e (bg : B) := nativeSourceOriginalGraphAxisClock (pick bg) p.modes.length N m
    let E (bg : B) := nativeSourceComputationTicketSplit (e bg)
    let Other (bg : B) := {j : Fin N // j ∉ Set.range (e bg)}
    let request (bg : B) (axis : Fin N → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes
        (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axis i)) tags) cipher)
    let hRequest (bg : B) (axis : Fin N → Qubits 2) : ∀ tags, sourceRequestPrepares (request bg axis tags) = pick bg :=
      fun tags => (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalComputationSetup_controls bg axis (fun _ _ => false) tags cipher p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1)
    (Fintype.card (Fin N → NativeSourceSetupWithoutTags p.bits) : ℂ)⁻¹ • ∑ setup,
      nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f read =
    (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
      (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ • ∑ outside : Other bg → Qubits 2,
        (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ • ∑ active : I bg → Qubits 2,
          let axis := (E bg).symm (active,outside)
          nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK (pick bg) (request bg axis) (hRequest bg axis)
            reference anchor t T f read := by
  intro B pick I e E Other request hRequest
  let value (bg : B) (a : I bg → Qubits 2) (b : Other bg → Qubits 2) :=
    nativeSourceCanonicalPristineLowReadout P p N hK (fun i => (bg i,(E bg).symm (a,b) i)) cipher reference anchor t T f read
  have h := nativeSourceSetupComputation_originalGraphAverage p.calibration p.defect m p.modes cipher (fun _ _ => Z)
    (fun setup => nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f read)
  refine h.trans ?_
  apply congrArg (((Fintype.card B : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun bg _ => ?_
  let c := (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹
  let d := (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹
  have hComm : c • ∑ a : I bg → Qubits 2, d • ∑ b : Other bg → Qubits 2, value bg a b =
      d • ∑ b : Other bg → Qubits 2, c • ∑ a : I bg → Qubits 2, value bg a b := by
    simp only [← Finset.smul_sum,smul_smul]
    rw [mul_comm c d,Finset.sum_comm (s := (Finset.univ : Finset (I bg → Qubits 2)))]
  refine hComm.trans (congrArg (d • ·) (Finset.sum_congr rfl fun b _ => ?_))
  refine congrArg (c • ·) (Finset.sum_congr rfl fun a _ => ?_)
  exact nativeSourceCanonicalPristineLowReadout_axisChart P p N hK bg ((E bg).symm (a,b)) (fun _ _ => false)
    cipher reference anchor t T f read

/-- Only full retained original schedules contribute to the pristine
graph readout. Each contributing schedule uses the actual graph
vertex ordinals for its independent first axis mean. -/
theorem nativeSourceCanonicalPristineLowReadout_graphAxesOnFull {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let B := Fin N → Qubits p.bits × Qubits (p.bits+120)
    let pick (bg : B) := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let request (bg : B) (axis : Fin N → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes
        (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axis i)) tags) cipher)
    let hRequest (bg : B) (axis : Fin N → Qubits 2) : ∀ tags, sourceRequestPrepares (request bg axis tags) = pick bg :=
      fun tags => (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalComputationSetup_controls bg axis (fun _ _ => false) tags cipher p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1)
    (Fintype.card (Fin N → NativeSourceSetupWithoutTags p.bits) : ℂ)⁻¹ • ∑ setup,
      nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f read =
    (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
      if hFull : (rspSourceKeepWindows (pick bg) (p.side*p.side) N).before.length = p.side*p.side then
        let hSlot : m ≤ (rspSourceKeepWindows (pick bg) p.modes.length N).before.length := by rw [hK,hFull]; exact hSize
        let old := nativeSourceOriginalGraphAxisClock (pick bg) p.modes.length N m
        let relabel := finCongr (Nat.min_eq_left hSlot).symm
        let clock := relabel.toEmbedding.trans old
        let Other := {j : Fin N // j ∉ Set.range clock}
        (Fintype.card (Other → Qubits 2) : ℝ)⁻¹ • ∑ outside : Other → Qubits 2,
          (Fintype.card (Fin m → Qubits 2) : ℝ)⁻¹ • ∑ active : Fin m → Qubits 2,
            let axis := (nativeSourceComputationTicketSplit clock).symm (active,outside)
            nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK (pick bg) (request bg axis) (hRequest bg axis)
              reference anchor t T f read
      else 0 := by
  intro B pick request hRequest
  refine (nativeSourceCanonicalPristineLowReadout_graphAxes P p N m hK cipher reference anchor t T f read).trans ?_
  apply congrArg ((Fintype.card B : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun bg _ => ?_
  let val (axis : Fin N → Qubits 2) := nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK (pick bg)
    (request bg axis) (hRequest bg axis) reference anchor t T f read
  by_cases hFull : (rspSourceKeepWindows (pick bg) (p.side*p.side) N).before.length = p.side*p.side
  · rw [dif_pos hFull]
    have hSlot : m ≤ (rspSourceKeepWindows (pick bg) p.modes.length N).before.length := by rw [hK,hFull]; exact hSize
    have h := nativeSourceOriginalGraphAxisAverage_full (pick bg) p.modes.length N m hSlot val
    have hMean (n : ℕ) (y : Y) : ((n : ℂ)⁻¹) • y = ((n : ℝ)⁻¹) • y := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
      have hUnit : Complex.ofReal ((n : ℝ)⁻¹) = ((n : ℝ)⁻¹) • (1 : ℂ) := by rw [Complex.real_smul,mul_one]
      rw [hUnit,smul_assoc,one_smul]
    simpa only [hMean] using h
  · rw [dif_neg hFull]
    have hFail := hFull
    dsimp only [pick] at hFail
    simp only [nativeSourceCanonicalPristineLowReadoutOnSchedule,dif_neg hFail,Finset.sum_const_zero,smul_zero]

/-- Resolve the canonical source term on a full original schedule
into common raw cells, with the original first-axis and pristine
first-reply averages taken inside each cell. -/
theorem nativeSourceCanonicalPristineLowReadoutOnSchedule_axisAndComputationLast
    {S : QFHEScheme} {A Y : Type*} [Fintype A] [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ hFull : windows.before.length = r*r,
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let kept := nativeSourceWindowKeptAnchor windows anchor
    let input := Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let Comp := NativeSourcePristineSite r marks → Bool
    let aWeight := (Fintype.card A : ℝ)⁻¹
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    aWeight • ∑ x : A, nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick (request x) (hRequest x)
      reference anchor t T f read =
    w • ∑ raw : ∀ i, Background i, ∑ outside : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
      aWeight • ∑ x : A, ∑ comp : Comp,
        let path := nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
          kept (request x) family hMarked raw tail outside unchecked initial comp
        have hPrep : sourceRequestPrepares path.request = pick := hRequest x _
        have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares path.request) (r*r) N := by
          rw [hPrep]
          exact (rspSourceKeepWindows_spec pick (r*r) N).1
        let hKeep := (((path.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull)).ge
        path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep) := by
  intro r windows hFull marks family hMarked kept input hInput initial first next e Background Tail Other Unchecked Comp aWeight w
  have hFold (x : A) : nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick (request x) (hRequest x)
      reference anchor t T f read =
      nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode) kept
        (request x) (hRequest x) family hMarked initial (fun path hKeep =>
          path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep)) := by
    unfold nativeSourceCanonicalPristineLowReadoutOnSchedule
    rw [dif_pos hFull]
  simp only [hFold]
  exact nativeSourcePristineLowFold_axisAndComputationLast P S p.security p.depth pick reference marks hFull
    (sourceFirstDecoder p.evalCode) kept request hRequest family hMarked initial (fun _ path hKeep =>
      path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep))

end QSampVerif.HNTest.NativeMeasurement
