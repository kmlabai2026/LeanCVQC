import Theorems.Lem_QSampVerif_NativeSourcePristineGraphTicketCell
import Theorems.Lem_QSampVerif_ProtocolNativePristineMarkedRawRecord
import Theorems.Lem_QSampVerif_ProtocolNativePristineReplayOnSeed
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedSectorMean
import Theorems.Lem_QSampVerif_ProtocolNativePristineRawCells

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristineRankedMarkedSector
  protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

/-- The canonical finite raw source cells at a full retained schedule.
Their physical raw background, copied orientation, checked tags and exact
axis, reply, pad and mask means are all shared by the branch reader. -/
noncomputable def nativeSourceCanonicalPristineRawCells
    {S : QFHEScheme} {A Pad Mask Y : Type*} [Fintype A] [Fintype Pad] [Fintype Mask]
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P p N Y)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) : Y :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let kept := nativeSourceWindowKeptAnchor windows anchor
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let initial : Tags := fun _ => ((Z,false),(Z,false))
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
    let pWeight := (Fintype.card Pad : ℝ)⁻¹
    let mWeight := (Fintype.card Mask : ℝ)⁻¹
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let ok := (Finset.univ : Finset (Fin (r*r) → Bool)).filter
      (fun s => (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t)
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
    w • ∑ raw : ∀ i, Background i, ∑ outside : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
      ∑ s ∈ ok, W • ∑ tags : Tags, aWeight • ∑ x : A, ∑ comp : Comp,
        let v := path raw outside unchecked tail x comp
        let keep := hKeep raw outside unchecked tail x comp
        let log := (v.log (r*r)).withCheckedTags r marks tags
        let density := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks s tags
        pWeight • ∑ pad : Pad, mWeight • ∑ mask : Mask,
          read pad mask pick marks hFull family hMarked v keep s tags log density

/-- The original source setup mean, with the actual canonical clock
split and a common finite raw cell before the independent graph tape. -/
noncomputable def nativeSourceCanonicalPristineGraphRawMean {S : QFHEScheme} {Pad Mask Y : Type*} [Fintype Pad] [Fintype Mask]
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P p N Y) : Y :=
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
    (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
      if hFull : (rspSourceKeepWindows (pick bg) (p.side*p.side) N).before.length = p.side*p.side then
        let hSlot : m ≤ (rspSourceKeepWindows (pick bg) p.modes.length N).before.length := by rw [hK,hFull]; exact hSize
        let old := nativeSourceOriginalGraphAxisClock (pick bg) p.modes.length N m
        let relabel := finCongr (Nat.min_eq_left hSlot).symm
        let clock := relabel.toEmbedding.trans old
        let Other := {j : Fin N // j ∉ Set.range clock}
        (Fintype.card (Other → Qubits 2) : ℝ)⁻¹ • ∑ outside : Other → Qubits 2,
          let activeRequest (a : Fin m → Qubits 2) := request bg ((nativeSourceComputationTicketSplit clock).symm (a,outside))
          let hActive (a : Fin m → Qubits 2) := hRequest bg ((nativeSourceComputationTicketSplit clock).symm (a,outside))
          nativeSourceCanonicalPristineRawCells P p N hK (pick bg) activeRequest hActive reference anchor t T f read hFull
      else 0

/-- Reindex the original source setup mean into its full retained clocks
and common raw cells, preserving every original normalization. -/
theorem nativeSourceCanonicalPristineLowReadout_graphRawCells {S : QFHEScheme} {Pad Mask Y : Type*} [Fintype Pad] [Fintype Mask]
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9) (anchor : Fin N → Fin 9)
    (t : ℝ) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : Pad → Mask → NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let average : NativeSourceCanonicalBranchReader (S := S) P p N Y :=
      fun pick vertices full modes marked path keep s tags log density =>
        (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
          read pad mask pick vertices full modes marked path keep s tags log density
    (Fintype.card (Fin N → NativeSourceSetupWithoutTags p.bits) : ℂ)⁻¹ • ∑ setup,
      nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f average =
    nativeSourceCanonicalPristineGraphRawMean P p N m hK hSize cipher reference anchor t T f read := by
  intro average
  refine (nativeSourceCanonicalPristineLowReadout_graphAxesOnFull P p N m hK hSize cipher reference anchor t T f average).trans ?_
  unfold nativeSourceCanonicalPristineGraphRawMean
  dsimp only
  apply congrArg (((Fintype.card (Fin N → Qubits p.bits × Qubits (p.bits+120)) : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun bg _ => ?_
  by_cases hFull : (rspSourceKeepWindows
    (rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher))
    (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull]
    apply congrArg (_ • ·)
    refine Finset.sum_congr rfl fun other _ => ?_
    exact nativeSourceCanonicalPristineLowReadoutOnSchedule_rawCells P p N hK _ _ _ reference anchor t T f read hFull
  · simp only [dif_neg hFull]

/-- For each exact ranked roster and marked sector, resolve the
literal source mean into the canonical graph clocks and raw cells. -/
theorem protocolNativePristineRankedMarkedSector_rawCells
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let after := List.ofFn (encodePreparationCoins slots bits roster.1 roster.2)
    let x := commonInput lam C
    let boundary := (offset x).length
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
    let marks := nativeSourceCastFamily hK T f
    let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
      have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
        congrArg mbqcVertexCount hGeo
      rw [← hs,hVertices]
      exact protocolPreparationPublic_fits lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let t : ℕ := 256*(8*protocolScale lam C.encode.length)
    let read (pad : Pad) (mask : Mask) :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
        (fun s => nativeOutputWord width (some s)) (fun i => if i = o then 1 else 0) t q
      nativeSourcePristineMarkedSectorBranch P p N h.2.2.2.2 marks.1 q physical majority (nativeSourceCastFamilyReply hK T f word) neg
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    nativeSourceCanonicalPristineGraphRawMean P p N m h.2.2.2.2
      (by exact (congrArg mbqcVertexCount hGeo).symm.le.trans hSize)
      (fun _ => default) reference (fun _ => 0) t marks.1 marks.2 read := by
  intro m bits slots Pad Mask after x boundary tape plans p h inst hGeo hs hK marks hSize N t read
  let _ : NeZero p.side := inst
  refine (protocolNativePristineRankedMarkedSector_meanReaders hFront lam C P reference width roster T f majority q word neg o).trans ?_
  exact nativeSourceCanonicalPristineLowReadout_graphRawCells P p N m h.2.2.2.2 _ (fun _ => default)
    reference (fun _ => 0) t marks.1 marks.2 read

/-- The ranked raw chart can use the exact selected plan vertex count
for its pad, mask and active-clock words. -/
theorem protocolNativePristineRankedMarkedSector_planRawCells
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (roster : PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C))
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (f : ↥T → SourceDefectFamily) (majority : Bool) (q : Fin (256*(8*protocolScale lam C.encode.length)) → Fin 4)
    (word : ↥T → Qubits 9) (neg : Bool) (o : Qubits width) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let after := List.ofFn (encodePreparationCoins slots bits roster.1 roster.2)
    let x := commonInput lam C
    let boundary := (offset x).length
    let tape := List.replicate boundary false++after
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let m := mbqcPlanVertices plans
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    let hs := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
    let hK := (congrArg (fun n : ℕ => n*n) hs).trans h.2.2.2.2.symm
    let marks := nativeSourceCastFamily hK T f
    let hSize : mbqcPlanVertices plans ≤ p.side*p.side := by
      have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
        congrArg mbqcVertexCount hGeo
      rw [← hs,hVertices]
      exact protocolPreparationPublic_fits lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let t : ℕ := 256*(8*protocolScale lam C.encode.length)
    let read (pad : Pad) (mask : Mask) :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
        (fun s => nativeOutputWord width (some s)) (fun i => if i = o then 1 else 0) t q
      nativeSourcePristineMarkedSectorBranch P p N h.2.2.2.2 marks.1 q physical majority (nativeSourceCastFamilyReply hK T f word) neg
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width
      roster T f majority q word neg o =
    nativeSourceCanonicalPristineGraphRawMean P p N m h.2.2.2.2
      hSize
      (fun _ => default) reference (fun _ => 0) t marks.1 marks.2 read := by
  intro bits slots after x boundary tape plans m Pad Mask p h inst hGeo hs hK marks hSize N t read
  let _ : NeZero p.side := inst
  have hOriginal := protocolNativePristineRankedMarkedSector_rawCells (prior := prior) (V := V) hFront lam C P reference width roster T f majority q word neg o
  refine hOriginal.trans ?_
  let mean (m' : ℕ) (hFit : m' ≤ p.side*p.side) :=
    let read' (pad : Fin m' → Qubits 4) (mask : Qubits m') :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hSize later
        (fun s => nativeOutputWord width (some s)) (fun i => if i = o then 1 else 0) t q
      nativeSourcePristineMarkedSectorBranch P p N h.2.2.2.2 marks.1 q physical majority (nativeSourceCastFamilyReply hK T f word) neg
    nativeSourceCanonicalPristineGraphRawMean P p N m' h.2.2.2.2 hFit (fun _ => default) reference (fun _ => 0)
      t marks.1 marks.2 read'
  have hMove (a b : ℕ) (ha : a ≤ p.side*p.side) (hb : b ≤ p.side*p.side) (he : a = b) :
      mean a ha = mean b hb := by subst b; rfl
  exact hMove _ _ _ _ (congrArg mbqcVertexCount hGeo).symm

/-- Each reported marked index in the canonical source family refers
to a marked physical raw record under the full retained schedule. -/
theorem nativeSourcePristineCanonicalGraphFamily_marked {K r : ℕ} {windows : RSPKeepWindows}
    (hK : K = r*r) (hFull : windows.before.length = r*r)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    ∀ i : ↥T, (family (Fin.cast (hK.trans hFull.symm) i.val)).isSome = true := by
  intro family i
  have hIndex : Fin.cast (hFull.trans hK.symm) (Fin.cast (hK.trans hFull.symm) i.val) = i.val := Fin.ext rfl
  have hMem : Fin.cast (hFull.trans hK.symm) (Fin.cast (hK.trans hFull.symm) i.val) ∈ T := hIndex.symm ▸ i.property
  unfold family
  rw [dif_pos hMem]
  rfl

/-- The original first-axis split and the literal retained site identify
the same attempt, also when the public mode count and square are named separately. -/
theorem nativeSourcePristineGraphClock_sameAttempt (pick : ℕ → Bool) (K K' N m : ℕ) (h : K = K')
    (hSource : m ≤ (rspSourceKeepWindows pick K N).before.length)
    (hRefill : m ≤ (rspSourceKeepWindows pick K' N).before.length) (j : Fin m) :
    let old := nativeSourceOriginalGraphAxisClock pick K N m
    let clock := (finCongr (Nat.min_eq_left hSource).symm).toEmbedding.trans old
    let hFit : m ≤ (rspKeptIndices pick K' N).length :=
      hRefill.trans (by rw [← (rspSourceKeepWindows_spec pick K' N).1,List.length_map])
    (clock j).val = originalGraphRetainedAttemptEmbedding pick K' N m hFit j := by
  intro old clock hFit
  subst K'
  exact nativeSourceOriginalGraphAxisClock_full pick K N m hSource j

/-- In each full canonical raw cell the original setup at the all-zero
active axes and pristine first replies authenticates the common original
keep schedule. Every other first-axis/reply/pad draw is the literal graph
refill, with the same original marked replies and source score. -/
theorem nativeSourcePristineComputationCell_graphBase {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (reference : Question 9) (anchor : Fin N → Fin 9)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120))
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) :
    let r := p.side
    let K := r*r
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let windows := rspSourceKeepWindows pick K N
    ∀ (hFull : windows.before.length = K) (marks : Finset (RSPTagVertex r)),
    let order := nativeSourcePristineRetainedOrder pick hFull
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let hSlot : m ≤ windows.before.length := hSize.trans hFull.symm.le
    let hSource : m ≤ (rspSourceKeepWindows pick p.modes.length N).before.length := by rw [hK]; exact hSlot
    let clock := (finCongr (Nat.min_eq_left hSource).symm).toEmbedding.trans
      (nativeSourceOriginalGraphAxisClock pick p.modes.length N m)
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (outside : {j : Fin N // j ∉ Set.range clock} → Qubits 2)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (first i.val) (next i.val) reference (windows.before.get i).1 (family i))
      (outsideTags : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
        windows.after),
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let baseAxis : Fin m → Qubits 2 := fun _ _ => false
    let baseReply : NativeSourcePristineSite r marks → Bool := fun _ => false
    let chart := nativeSourcePristineLabelEquiv r marks
    let tags := (nativeSourceExactTagTicketSplit e).symm
      ((fun v => (chart.symm ((initial,unchecked),baseReply) v).1),outsideTags)
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setup (active : Fin m → Qubits 2) := nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes active i))
    let coins := rspSourceSectionCoins (setup baseAxis tags) cipher
    let request (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (setup active tag) cipher)
    let path (active : Fin m → Qubits 2) :=
      nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        (nativeSourceWindowKeptAnchor windows anchor) (request active) family hMarked raw tail outsideTags unchecked initial
    let base := path baseAxis baseReply
    let address := nativeSourceGraphPrefixAddresses hSize
    let marked := Finset.univ.filter (fun i : Fin m => address (.inl i) ∈ marks)
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let word (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (base.raw (j.val.castLE hSlot)).2 0
    let activeReply (comp : NativeSourcePristineSite r marks → Bool) (j : {i : Fin m // i ∉ marked}) :=
      (F comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let unused (comp : NativeSourcePristineSite r marks → Bool) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks (F comp).2 ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let tickets (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) (j : Fin m) :=
      ((active j,nativeSourceComputationMarkedAnswers marked word (activeReply comp) j),pad j)
    let answer (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4)
        (i : Fin windows.before.length) :=
      if hi : i.val < m then (tickets active comp pad ⟨i.val,hi⟩).1.2 else unused comp i
    let replay (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) :=
      rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site (tickets active comp pad) coins)
    rspIndexedChoice p.calibration p.modes.length p.defect coins = pick ∧
    base.request = rspIndexedRequest p.calibration p.defect p.modes coins ∧
    base.decode = sourceFirstDecoder p.evalCode ∧
    ∀ active comp pad,
      path active comp = base.withFreshLabels (replay active comp pad) (base.computationReplies (answer active comp pad)) ∧
      rspAttemptChecks p.calibration p.defect K ((path active comp).log K) =
        rspAttemptChecks p.calibration p.defect K (base.log K) ∧
      ∀ j : Fin m, let i := j.castLE hSlot; (family i).isSome = true →
        nativeSourceLowActiveKeptLabel (family i) (base.raw i).2 0 = (tickets active comp pad j).1.2 := by
  intro r K pick windows hFull marks order first next hSlot hSource clock hFit site e
    family hMarked outside raw outsideTags unchecked tail initial baseAxis baseReply chart tags axes setup coins request
    path base address marked F word activeReply unused tickets answer replay
  have hSite (j : Fin m) : site j = (clock j).val :=
    (nativeSourcePristineGraphClock_sameAttempt pick p.modes.length K N m hK hSource hSlot j).symm
  have hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins = pick :=
    (nativeSourceOriginalComputationSetup_controls bg (axes baseAxis) (fun _ _ => false) tags cipher
      p.calibration p.defect p.modes).1.trans
      (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tags (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1
  have hRequest : base.request = rspIndexedRequest p.calibration p.defect p.modes coins := rfl
  have hPrep : sourceRequestPrepares base.request = pick :=
    (congrArg sourceRequestPrepares hRequest).trans
      ((nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes coins).trans hPick)
  have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares base.request) K N := by
    rw [hPrep]
    exact (rspSourceKeepWindows_spec pick K N).1
  refine ⟨hPick,hRequest,rfl,fun active comp pad => ?_⟩
  have hCell := nativeSourcePristineComputationCell_graphTicketWord P p.calibration p.defect p.modes pick reference marks
    hFull hSize (sourceFirstDecoder p.evalCode) (nativeSourceWindowKeptAnchor windows anchor)
    clock site hSite bg cipher baseAxis outside family hMarked raw tail outsideTags unchecked initial baseReply comp active pad
  have hReplay : path active comp = base.withFreshLabels (replay active comp pad) (base.computationReplies (answer active comp pad)) :=
    hCell.1
  have hPrepReplay : sourceRequestPrepares (replay active comp pad) = pick :=
    (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (originalGraphReticketCoins site (tickets active comp pad) coins)).trans
      hPick
  have hTest (j : ℕ) (hj : sourceRequestPrepares base.request j = false) : base.request j = replay active comp pad j := by
    have hAway : j ∉ Set.range site := by
      rintro ⟨i,hi⟩
      have hMem : site i ∈ rspKeptIndices pick K N := List.getElem_mem (i.isLt.trans_le hFit)
      have hKept := (List.mem_filter.mp (List.mem_of_mem_take hMem)).2
      rw [hPrep,← hi,hKept] at hj
      contradiction
    exact (congrFun hRequest j).trans
      (originalGraphReticket_request_off p.calibration p.defect p.modes site (tickets active comp pad) coins j hAway).symm
  have hScore := base.withFreshLabels_score_bellQuestion_of_requests p.calibration p.defect K N r
    (rspSourceKeepWindows_spec pick K N).2 hSchedule (replay active comp pad) (base.computationReplies (answer active comp pad))
    (hPrep.trans hPrepReplay.symm) hTest
  exact ⟨hReplay,(congrArg (fun v => rspAttemptChecks p.calibration p.defect K (v.log K)) hReplay).trans hScore.1,hCell.2⟩

/-- Separate a fixed complete marked record and the original score from
the whole active-axis, pristine-reply, pad and mask mean. The passing
branch retains the exact physical readout on every original raw path. -/
theorem protocolNativePristineMarkedRawCell_guarded {S : QFHEScheme}
    {O AxisBook Comp Pad Mask : Type*} [Fintype O] [DecidableEq O]
    [Fintype AxisBook] [Fintype Comp] [Fintype Pad] [Fintype Mask]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Pad → Mask → Str) (decode : Str → Option O) (o : O)
    {t : ℕ} (q : Fin t → Fin 4) (T : Finset (Fin p.modes.length))
    (majority : Bool) (word : ↥T → Qubits 9) (neg : Bool)
    (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (family : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (hRawMarked : ∀ i : ↥T, (family (Fin.cast (hK.trans hFull.symm) i.val)).isSome = true)
    (base : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) family)
    (hBase : p.side*p.side ≤ (base.log (p.side*p.side)).retained.length)
    (path : AxisBook → Comp → NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) family)
    (hKeep : ∀ a c, p.side*p.side ≤ ((path a c).log (p.side*p.side)).retained.length)
    (copied : Fin (p.side*p.side) → Bool) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (request : AxisBook → Comp → Pad → ℕ → RSPAttemptRequest)
    (fresh : AxisBook → Comp → Pad → ∀ i, NativeSourceLowFreshLabel (family i))
    (hRefill : ∀ a c pad, path a c = base.withFreshLabels (request a c pad) (fresh a c pad))
    (hScore : ∀ a c, rspAttemptChecks p.calibration p.defect (p.side*p.side) ((path a c).log (p.side*p.side)) =
      rspAttemptChecks p.calibration p.defect (p.side*p.side) (base.log (p.side*p.side))) :
    let r := p.side
    let K := r*r
    let baseRecord := (nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied),
      fun i : ↥T => nativeSourceLowActiveKeptLabel (family (Fin.cast (hK.trans hFull.symm) i.val))
        (base.raw (Fin.cast (hK.trans hFull.symm) i.val)).2,
      decide (nativeSourceMinorityPauliSign (nativeSourceMinoritySites r marks (nativeSourceCopiedOrientation marks copied)) q = -1))
    let physical (pad : Pad) (mask : Mask) := protocolNativePristinePhysicalSourceBranch (S := S)
      front prior V P lam C p N plans hSize (later pad mask) decode (fun i => if i = o then 1 else 0) t q
    let read (reader : NativeSourceCanonicalBranchReader (S := S) P p N ℂ) (a : AxisBook) (c : Comp) :=
      let v := path a c
      reader pick marks hFull family hMarked v (hKeep a c) copied tags
        ((v.log K).withCheckedTags r marks tags)
        (NativeSourceLowFixedPath.canonicalOrientationDensity v hFull (hKeep a c) marks copied tags)
    let mean (G : AxisBook → Comp → Pad → Mask → ℂ) :=
      (Fintype.card AxisBook : ℂ)⁻¹ • ∑ a : AxisBook, ∑ c : Comp,
        (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, G a c pad mask
    (Fintype.card AxisBook : ℝ)⁻¹ • ∑ a : AxisBook, ∑ c : Comp,
      (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
        read (nativeSourcePristineMarkedSectorBranch P p N hK T q (physical pad mask) majority word neg) a c =
    if baseRecord = (majority,word,neg) ∧ rspAttemptChecks p.calibration p.defect K (base.log K) = true then
      mean (fun a c pad mask => read (physical pad mask) a c)
    else 0 := by
  intro r K baseRecord physical read mean
  let bLog := (base.log K).withCheckedTags r marks tags
  let bDen : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
    NativeSourceLowFixedPath.canonicalOrientationDensity base hFull hBase marks copied tags
  have hPoint (a : AxisBook) (c : Comp) (pad : Pad) (mask : Mask) :
      read (nativeSourcePristineMarkedSectorBranch P p N hK T q (physical pad mask) majority word neg) a c =
        if baseRecord = (majority,word,neg) then read (physical pad mask) a c else 0 := by
    let v := path a c
    let refill := base.withFreshLabels (request a c pad) (fresh a c pad)
    have hv : v = refill := hRefill a c pad
    let eval (w : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick K N) family)
        (keep : K ≤ (w.log K).retained.length) (reader : NativeSourceCanonicalBranchReader (S := S) P p N ℂ) :=
      reader pick marks hFull family hMarked w keep copied tags ((w.log K).withCheckedTags r marks tags)
        (NativeSourceLowFixedPath.canonicalOrientationDensity w hFull keep marks copied tags)
    have hKeepRefill : K ≤ (refill.log K).retained.length := hv ▸ hKeep a c
    have hEval (R : NativeSourceCanonicalBranchReader (S := S) P p N ℂ)
        (u w : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick K N) family)
        (hu : K ≤ (u.log K).retained.length) (hw : K ≤ (w.log K).retained.length)
        (he : u = w) : eval u hu R = eval w hw R := by subst w; rfl
    have he (R : NativeSourceCanonicalBranchReader (S := S) P p N ℂ) : read R a c = eval refill hKeepRefill R :=
      hEval R v refill (hKeep a c) hKeepRefill hv
    rw [he,he]
    exact nativeSourcePristineMarkedSectorBranch_refill P p N hK T pick marks hFull family hMarked hRawMarked
      base (request a c pad) (fresh a c pad) hBase hKeepRefill copied tags bLog
      ((refill.log K).withCheckedTags r marks tags) bDen
      (NativeSourceLowFixedPath.canonicalOrientationDensity refill hFull hKeepRefill marks copied tags) q
      (physical pad mask) majority word neg
  have hZero (hb : rspAttemptChecks p.calibration p.defect K (base.log K) = false)
      (a : AxisBook) (c : Comp) (pad : Pad) (mask : Mask) : read (physical pad mask) a c = 0 := by
    let v := path a c
    let log := (v.log K).withCheckedTags r marks tags
    have hs : rspAttemptChecks p.calibration p.defect p.modes.length log = false := by
      rw [RSPAttemptLog.withCheckedTags_score,hK]
      exact (hScore a c).trans hb
    exact protocolNativePristinePhysicalSourceBranch_zero_of_score front prior V P lam C p N plans hSize (later pad mask)
      decode (fun i => if i = o then 1 else 0) t q pick marks hFull family hMarked v (hKeep a c) copied tags log _ hs
  by_cases hPassed : baseRecord = (majority,word,neg) ∧ rspAttemptChecks p.calibration p.defect K (base.log K) = true
  · simp only [hPoint,if_pos hPassed.1,if_pos hPassed,mean,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul]
  · rw [if_neg hPassed]
    by_cases hRecord : baseRecord = (majority,word,neg)
    · have hb : rspAttemptChecks p.calibration p.defect K (base.log K) = false :=
        Bool.eq_false_iff.mpr (fun hTrue => hPassed ⟨hRecord,hTrue⟩)
      simp only [hPoint,if_pos hRecord,hZero hb,Finset.sum_const_zero,smul_zero]
    · simp only [hPoint,if_neg hRecord,Finset.sum_const_zero,smul_zero]

end QSampVerif.HNTest.NativeMeasurement
