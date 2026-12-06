import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedRawChart

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 15000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- A reader at the original source cut before the active graph
axis, reply, pad and mask sums. Every such reader shares the same raw
source registers and the same retained schedule. -/
abbrev NativeSourcePristineRawCellReader {S : QFHEScheme} {Y : Type*}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (reference : Question 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) : Type _ :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    ((i : Fin windows.before.length) → Background i) → Other → Unchecked → Tail →
      (Fin (r*r) → Bool) → Tags → Y

/-- Sum the original raw source and copied orientation fields with
their exact weights before invoking the physical continuation. -/
noncomputable def nativeSourcePristineRawCellFold {S : QFHEScheme} {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (reference : Question 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (t : ℝ) (read : NativeSourcePristineRawCellReader (S := S) (Y := Y) P p N K hK pick reference T f hFull) : Y :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let ok := (Finset.univ : Finset (Fin (r*r) → Bool)).filter
      (fun s => (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t)
    w • ∑ raw : ∀ i, Background i, ∑ outside : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
      ∑ s ∈ ok, W • ∑ tags : Tags, read raw outside unchecked tail s tags

/-- At a fixed raw cell apply the original mode-dependent requests
to its common source data and average the four original private words. -/
noncomputable def nativeSourcePristineRawCell_apply
    {S : QFHEScheme} {A Pad Mask Y : Type*} [Fintype A] [Fintype Pad] [Fintype Mask]
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P p N Y)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    : NativeSourcePristineRawCellReader (S := S) (Y := Y) P p N K hK pick reference T f hFull :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let kept := nativeSourceWindowKeptAnchor windows anchor
    let initial : Tags := fun _ => ((Z,false),(Z,false))
    let Comp := NativeSourcePristineSite r marks → Bool
    let aWeight := (Fintype.card A : ℝ)⁻¹
    let pWeight := (Fintype.card Pad : ℝ)⁻¹
    let mWeight := (Fintype.card Mask : ℝ)⁻¹
    let path (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) (comp : Comp) :=
      nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept (request x) family hMarked raw tail outside unchecked initial comp
    let hKeep (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) (comp : Comp) :
        r*r ≤ ((path raw outside unchecked tail x comp).log (r*r)).retained.length := by
      let v := path raw outside unchecked tail x comp
      have hPrep : sourceRequestPrepares v.request = pick := hRequest x _
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) (r*r) N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact ((v.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
    fun raw outside unchecked tail s tags =>
      aWeight • ∑ x : A, ∑ comp : Comp,
        let v := path raw outside unchecked tail x comp
        let keep := hKeep raw outside unchecked tail x comp
        let log := (v.log (r*r)).withCheckedTags r marks tags
        let density := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks s tags
        pWeight • ∑ pad : Pad, mWeight • ∑ mask : Mask,
          read pad mask pick marks hFull family hMarked v keep s tags log density


/-- The original full retained readout uses the shared raw cell
fold with the actual active-axis, reply, pad and mask means. -/
theorem nativeSourceCanonicalPristineRawCells_eq_fold
    {S : QFHEScheme} {A Pad Mask Y : Type*} [Fintype A] [Fintype Pad] [Fintype Mask]
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P p N Y)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) :
    nativeSourceCanonicalPristineRawCells P p N hK pick request hRequest reference anchor t T f read hFull =
      nativeSourcePristineRawCellFold (S := S) P p N p.modes.length hK pick reference T f hFull t
        (nativeSourcePristineRawCell_apply P p N p.modes.length hK pick request hRequest reference anchor T f read hFull) := rfl

/-- The original keep/test tape can be fixed once for all mode books
of the same length and public source geometry. -/
abbrev NativeSourcePristineGraphBackground (bits N : ℕ) := Fin N → Qubits bits × Qubits (bits+120)

noncomputable def nativeSourcePristineGraphPick {S : QFHEScheme}
    (p : RSPPublicSetup) (N K : ℕ) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (bg : NativeSourcePristineGraphBackground p.bits N) : ℕ → Bool :=
  rspIndexedChoice p.calibration K p.defect (rspSourceSectionCoins
    (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)

/-- This chart identifies the actual retained attempt clocks without using
the privately selected mode at any of those clocks. -/
def nativeSourcePristineGraphClock (p : RSPPublicSetup) (N K m : ℕ) (pick : ℕ → Bool)
    (hK : K = p.side*p.side) (hSize : m ≤ p.side*p.side)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) : Fin m ↪ Fin N :=
  let hSlot : m ≤ (rspSourceKeepWindows pick K N).before.length := by rw [hK,hFull]; exact hSize
  (finCongr (Nat.min_eq_left hSlot).symm).toEmbedding.trans (nativeSourceOriginalGraphAxisClock pick K N m)

/-- The common original keep/test and outside-axis tape before the
raw-cell continuation. A short retained schedule contributes zero. -/
abbrev NativeSourcePristineGraphOuterReader {S : QFHEScheme} {Y : Type*}
    (p : RSPPublicSetup) (N K m : ℕ) (hK : K = p.side*p.side) (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) : Type _ :=
  ∀ bg : NativeSourcePristineGraphBackground p.bits N,
    let pick := nativeSourcePristineGraphPick p N K cipher bg
    ∀ hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side,
    let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
    ({j : Fin N // j ∉ Set.range clock} → Qubits 2) → Y

noncomputable def nativeSourcePristineGraphOuterFold {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y]
    (p : RSPPublicSetup) (N K m : ℕ) (hK : K = p.side*p.side) (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : NativeSourcePristineGraphOuterReader (Y := Y) p N K m hK hSize cipher) : Y :=
  let B := NativeSourcePristineGraphBackground p.bits N
  (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
    let pick := nativeSourcePristineGraphPick p N K cipher bg
    if hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side then
      let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
      let Other := {j : Fin N // j ∉ Set.range clock}
      (Fintype.card (Other → Qubits 2) : ℝ)⁻¹ • ∑ outside : Other → Qubits 2, read bg hFull outside
    else 0

/-- The complete common chart indexes one exact original raw
source cell, independently of the private mode book used to read it. -/
abbrev NativeSourcePristineGraphRawReader {S : QFHEScheme} {Y : Type*}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ)
    (hK : K = p.side*p.side) (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : Type _ :=
  ∀ bg : NativeSourcePristineGraphBackground p.bits N,
    let pick := nativeSourcePristineGraphPick p N K cipher bg
    ∀ hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side,
    let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
    ({j : Fin N // j ∉ Set.range clock} → Qubits 2) →
      NativeSourcePristineRawCellReader (S := S) (Y := Y) P p N K hK pick reference T f hFull

/-- Fold every common source coordinate before evaluating a single joint
readout at that physical raw cell. -/
noncomputable def nativeSourcePristineGraphRawFold {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f) : Y :=
  nativeSourcePristineGraphOuterFold p N K m hK hSize cipher fun bg full outside =>
    nativeSourcePristineRawCellFold P p N K hK (nativeSourcePristineGraphPick p N K cipher bg) reference T f full t
      (read bg full outside)

/-- At a fixed common outer source record the physical request book
determines the actual internal first axes on the original clocks. -/
noncomputable def nativeSourcePristineGraphModeCellReader {S : QFHEScheme} {Pad Mask Y : Type*}
    [Fintype Pad] [Fintype Mask] [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f :=
  fun bg hFull outside =>
    let pick := nativeSourcePristineGraphPick p N K cipher bg
    let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let coins (axes : Fin N → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes i)) tags) cipher
    let req (active : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect modes (coins (axes active) tags)
    let hReq (active : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :
        sourceRequestPrepares (req active tags) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect modes (coins (axes active) tags)).trans
        ((nativeSourceOriginalComputationSetup_controls bg (axes active) (fun _ _ => false) tags cipher
          p.calibration p.defect modes).1.trans
          ((nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tags (fun _ _ => Z) cipher
            p.calibration p.defect modes).1.trans
            (congrArg (fun k => rspIndexedChoice p.calibration k p.defect
              (coins (fun _ _ => false) (fun _ _ => Z))) hModes)))
    nativeSourcePristineRawCell_apply P p N K hK pick req hReq reference anchor T f read hFull

/-- Changing only the original computation mode list changes the
raw-cell continuation and keeps the independent source backgrounds,
retained clocks, marked support and axis complement common. -/
theorem nativeSourceCanonicalPristineGraphRawMean_commonModeChart {S : QFHEScheme} {Pad Mask Y : Type*}
    [Fintype Pad] [Fintype Mask] [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P {p with modes := modes} N Y) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    nativeSourceCanonicalPristineGraphRawMean P q N m (hModes.trans hK) hSize cipher reference anchor t marked.1 marked.2 read =
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (nativeSourcePristineGraphModeCellReader P p N K m hK hSize modes hModes cipher reference anchor T f read) := by
  intro q marked
  cases hModes
  cases p
  rfl

/-- The original common raw source fold commutes with a linear readout
of the outputs carried at each cell. -/
theorem nativeSourcePristineGraphRawFold_map {S : QFHEScheme} {Y Z : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    [AddCommMonoid Z] [Module ℂ Z] [Module ℝ Z] [IsScalarTower ℝ ℂ Z]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f)
    (L : Y →ₗ[ℂ] Z) :
    L (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read) =
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags => L (read bg full outside raw outTags unchecked tail s tags)) := by
  have hSmul (c : ℝ) (y : Y) : L (c • y) = c • L y := (L.restrictScalars ℝ).map_smul c y
  unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  simp only [map_smul,map_sum]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun bg _ => ?_
  by_cases hFull :
      (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull,hSmul,map_sum]
    apply congrArg (_ • ·)
    refine Finset.sum_congr rfl fun outside _ => ?_
    simp only [nativeSourcePristineRawCellFold,hSmul,map_sum]
  · simp only [dif_neg hFull,map_zero]

/-- The exact source average can keep the full uniform private roster
mean inside each common raw cell. A mode profile is selected by a zero
guard and retains the original roster denominator. -/
theorem nativeSourcePristineGraphRawFold_uniformRoster {S : QFHEScheme} {R Y : Type*} [Fintype R]
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (expected : R → Bool)
    (read : R → NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f) :
    (Fintype.card R : ℂ)⁻¹ • (∑ u : R,
      if expected u then nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (read u) else 0) =
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          (Fintype.card R : ℂ)⁻¹ • ∑ u : R,
            if expected u then read u bg full outside raw outTags unchecked tail s tags else 0) := by
  let data : NativeSourcePristineGraphRawReader (S := S) (Y := R → Y) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags u =>
      if expected u then read u bg full outside raw outTags unchecked tail s tags else 0
  let mean : (R → Y) →ₗ[ℂ] Y := (Fintype.card R : ℂ)⁻¹ • ∑ u : R, LinearMap.proj u
  let fold (d : NativeSourcePristineGraphRawReader (S := S) (Y := R → Y) P p N K m hK hSize cipher reference T f) :=
    nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f d
  have hZero : nativeSourcePristineGraphRawFold (Y := Y) P p N K m hK hSize cipher reference t T f
      (fun _ _ _ _ _ _ _ _ _ => 0) = 0 := by
    unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
    have hIf (bg : NativeSourcePristineGraphBackground p.bits N) :
        (if _h : (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length =
          p.side*p.side then (0 : Y) else 0) = 0 := by split <;> rfl
    simp only [nativeSourcePristineRawCellFold,Finset.sum_const_zero,smul_zero,hIf]
  have hProj (u : R) : fold data u =
      if expected u then nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (read u) else 0 := by
    have h := nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data (LinearMap.proj u)
    change fold data u = _ at h
    by_cases hu : expected u = true
    · simp only [data,LinearMap.proj_apply,hu,if_true] at h ⊢
      exact h
    · have hFalse := Bool.eq_false_iff.mpr hu
      simp only [data,LinearMap.proj_apply,hFalse,Bool.false_eq_true,if_false,hZero] at h ⊢
      exact h
  have hMean := nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data mean
  change mean (fold data) = _ at hMean
  simpa only [mean,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.proj_apply,hProj,data] using hMean

end QSampVerif.HNTest.NativeMeasurement
