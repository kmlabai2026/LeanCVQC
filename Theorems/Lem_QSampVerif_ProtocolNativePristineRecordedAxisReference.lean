import Theorems.Lem_QSampVerif_ProtocolNativePristineReticketedReference
import Theorems.Lem_QSampVerif_ProtocolNativePristineReferencePartition

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ
private abbrev PhysicalSourceRawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- The scored positive reference in a canonical raw cell evaluates
the same physical first-axis rectangles as the recorded graph arm. -/
def NativeSourcePristineCanonicalRawAxisReference {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (reference : Question 9) (anchor : Fin N → Fin 9)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120))
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily) : Prop :=
    let r := p.side
    let K := r*r
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let windows := rspSourceKeepWindows pick K N
    ∀ (hFull : windows.before.length = K),
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let order := nativeSourcePristineRetainedOrder pick hFull
    let hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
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
    ∀ (outside : {j : Fin N // j ∉ Set.range clock} → Qubits 2)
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
    let baseTags := (nativeSourceExactTagTicketSplit e).symm
      ((fun v => (chart.symm ((initial,unchecked),baseReply) v).1),outsideTags)
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setup (active : Fin m → Qubits 2) := nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes active i))
    let coins := rspSourceSectionCoins (setup baseAxis baseTags) cipher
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
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let Raw := PhysicalSourceRawArm P.n r I
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))) ℂ
    ∀ (copied : Fin K → Bool) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (right : Bool)
      (axisCipher : (Fin m → Axis) → Raw → Src),
    let keep (active : Fin m → Qubits 2) : K ≤ ((path active baseReply).log K).retained.length := by
      let g := (nativeSourceComputationTicketSplit clock).symm (active,outside)
      let prepared := rspSourceSectionCoins (setup active baseTags) cipher
      have hPrep : sourceRequestPrepares (path active baseReply).request = pick :=
        (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes prepared).trans
          ((nativeSourceOriginalComputationSetup_controls bg g (fun _ _ => false) baseTags cipher
            p.calibration p.defect p.modes).1.trans
            (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) baseTags (fun _ _ => Z) cipher
              p.calibration p.defect p.modes).1)
      have hSchedule : windows.before.map Prod.snd =
          rspKeptIndices (sourceRequestPrepares (path active baseReply).request) K N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick K N).1
      exact ((((path active baseReply).retained_length K N (rspSourceKeepWindows_spec pick K N).2 hSchedule).trans hFull)).ge
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let originalHistory : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {base.orientationHistory hFull (keep baseAxis) input hInput false with copied := copied}
    let sourceOp (c : Fin m → (Qubits 2 × Bool) × Qubits 4) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (z : Raw) : Src :=
      let newRequest := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
      let v := base.withFreshLabels newRequest fresh
      (nativeSourceOrientationPathOperator (fun i => (v.retained (Fin.cast hFull.symm i) right).ideal)
        (marks.map (rspTagVertexOrder r).toEmbedding) I (fun i => (v.retained (Fin.cast hFull.symm i) right).marked) copied
        (cast (congrArg (Density P.n) hFull) v.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    (∀ (c : Fin m → (Qubits 2 × Bool) × Qubits 4) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)),
      let axes (j : Fin m) := (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (c j).1.1)
      axisCipher axes = sourceOp c fresh) →
    let Comp := NativeSourcePristineSite r marks → Bool
    let AxisBook := Fin m → Qubits 2
    let Ω := liveReference (RSPTagVertex r → Bool) (originalHistory.computationReferenceAux marks tags)
    let scored := rspAttemptChecks p.calibration p.defect K ((base.log K).withCheckedTags r marks tags)
    nativeSourcePristineGraphReferenceReader P p N p.modes.length m hK hSize rfl cipher reference anchor T f right
      bg hFull outside raw outsideTags unchecked tail copied tags =
    (Fintype.card Comp : ℝ) * ((Fintype.card AxisBook : ℝ)⁻¹ * ∑ axis : AxisBook,
      if scored then ∑ z : Raw, refMass Ω (axisCipher
        (fun j => (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) z) else 0)

/-- The original frame coefficient reference uses exactly the same
source rectangles as the normalized first-axis reference. -/
theorem nativeSourcePristineCanonicalRawAxisReference_recorded {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (reference : Question 9) (anchor : Fin N → Fin 9)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120))
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily) :
    NativeSourcePristineCanonicalRawAxisReference P p N m hK hSize reference anchor bg cipher T f := by
  unfold NativeSourcePristineCanonicalRawAxisReference
  intro r K pick windows hFull marks family order hMarked first next hSlot hSource clock hFit site e outside raw outsideTags
    unchecked tail initial baseAxis baseReply chart baseTags axes setup coins request path base address marked F word activeReply
    unused tickets answer replay I Raw Src copied tags right axisCipher keep input hInput originalHistory sourceOp hAxis
    Comp AxisBook Ω scored
  have hChart := nativeSourcePristineComputationCell_graphBase P p N m hK hSize reference anchor bg cipher
    hFull marks family hMarked outside raw outsideTags unchecked tail
  dsimp only at hChart
  have hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins = pick := hChart.1
  have hRequested : base.request = rspIndexedRequest p.calibration p.defect p.modes coins := hChart.2.1
  have hPaths := hChart.2.2.2
  let refValue (v : NativeSourceLowFixedPath P S p.security p.depth windows family)
      (h : K ≤ (v.log K).retained.length) :=
    nativeSourceOriginalGraphAxisReference v hFull h marks tags copied p.calibration p.defect right
  change (Fintype.card Comp : ℝ) * ((Fintype.card AxisBook : ℝ)⁻¹ * ∑ axis : AxisBook,
    refValue (path axis baseReply) (keep axis)) = _
  apply congrArg ((Fintype.card Comp : ℝ) * ·)
  apply congrArg (((Fintype.card AxisBook : ℝ)⁻¹) * ·)
  refine Finset.sum_congr rfl fun axis _ => ?_
  let pad : Fin m → Qubits 4 := fun _ _ => false
  let c := tickets axis baseReply pad
  let a := answer axis baseReply pad
  let v := base.withFreshLabels (replay axis baseReply pad) (base.computationReplies a)
  have hPath : path axis baseReply = v := (hPaths axis baseReply pad).1
  have hKeep : K ≤ (v.log K).retained.length := hPath ▸ keep axis
  have hRef (v w : NativeSourceLowFixedPath P S p.security p.depth windows family)
      (hv : K ≤ (v.log K).retained.length) (hw : K ≤ (w.log K).retained.length) (he : v = w) :
      refValue v hv = refValue w hw := by subst w; rfl
  rw [hRef (path axis baseReply) v (keep axis) hKeep hPath]
  have hRet := @nativeSourceOriginalGraphAxisReference_reticketOnSchedule S p.security p.depth p.bits N r m _
    P p.calibration p.defect p.modes coins pick hPick
  unfold NativeSourceOriginalGraphAxisReferenceReticketOnSchedule at hRet
  have hSelected := @hRet family base hFull hSlot (keep baseAxis) hRequested marks tags copied right c a hKeep
  refine hSelected.trans ?_
  have hAxes := hAxis c (base.computationReplies a)
  let G (z : Raw) := sourceOp c (base.computationReplies a) z
  change axisCipher (fun j => (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) = G at hAxes
  change (if scored then ∑ z : Raw, refMass Ω (G z) else 0) = _
  rw [hAxes]

end QSampVerif.HNTest.NativeMeasurement
