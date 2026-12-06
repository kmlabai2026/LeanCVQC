import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliTicketInverse
import Theorems.Lem_QSampVerif_NativeSourcePristineGraphTicketCell
import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketRetained
import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphSeedMaskAverage

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 15600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePhysicalPauliReadout
  protocolNativeGraphSourcePauliOnSeed protocolNativeGraphSourcePauliSeedReadout

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ
private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × (Qubits n × (RSPTagVertex r × Fin 8 → Bool))
private abbrev RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- The actual Pauli readout of one original marked source cell
averages exactly as its guarded analytic seed readout. Replay uses the
authenticated representative table and the canonical inverse of the
same long key, carrying the unused first replies independently. -/
theorem protocolNativeGraphSourcePhysicalPauliReadout_cellAverage {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L bits N r t : ℕ} [NeZero r]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (stop sourceBits : ℕ)
    (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (K : ℕ) (hKMode : K = modes.length)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (marks : Finset (RSPTagVertex r))
    (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4)
    (rwitness : Seed (mbqcPlanVertices plans) → Str × Transcript) (rl : Seed (mbqcPlanVertices plans) → RSPAttemptLog) :
    let m := mbqcPlanVertices plans
    let pick := rspIndexedChoice calibration modes.length defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlot : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r),
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    (∀ j : Fin (r*r), j ∈ D ↔ (family (Fin.cast hFull.symm j)).isSome = true) →
    path.request = rspIndexedRequest calibration defect modes coins →
    let hSize := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let marked := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let G := nativeSourceComputationKeyTableRegroup mode
    let word (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let active (comp : Comp) (j : {i : Fin m // i ∉ marked}) :=
      (F comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let ticket (axis : AxisBook) (comp : Comp) (pad : Pad) (j : Fin m) :=
      ((axis j,nativeSourceComputationMarkedAnswers marked word (active comp) j),pad j)
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → Ticket) := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have h := path.graphTickets_retained_length (N := N) P calibration defect modes coins K hKMode hSlot c
        (path.computationReplies (answer c u))
      change ((refill c u).log K).retained.length = windows.before.length at h
      have hLength := congrArg (fun k => ((refill c u).log k).retained.length) (hKMode.trans hModes).symm
      exact ((hLength.trans h).trans hFull).ge
    ∀ (hSmall : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t)
      (actual : AxisBook → Comp → Pad → Mask → Str × Transcript),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → Ticket) (u : Unused) : NativeSourceOrientationHistory S κ L P.n r Index :=
      {(refill c u).orientationHistory hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → Ticket) (u : Unused) := cast (congrArg (Density P.n) hFull) (refill c u).trailing.2
    let R := GraphRef P.n r m
    let A := RawArm P.n r Index
    let E := mbqcOriginalRosterInputEquiv plans R
    let graph (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (ψ : Qubits m → ℂ) (η : R → ℂ)
        (left right : A → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C stop sourceBits r decode o plans w l E ψ η left right
    (∀ axis comp pad mask,
      let c := ticket axis comp pad
      let u := (F comp).2
      let seed : Seed m := ((G c).1,mask)
      let log := (X c u).log.withCheckedTags r marks tags
      ∀ P' ψ η left right, graph P' (actual axis comp pad mask) log ψ η left right =
        graph P' (rwitness seed) (rl seed) ψ η left right) →
    let physical (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) :=
      let c := ticket axis comp pad
      let u := (F comp).2
      let w := actual axis comp pad mask
      protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C w.1 stop sourceBits w.2 decode o plans hSize
        (X c u) marks tags (other c u) (tail c u) hSmall ψ₀ conjugate q
    let read (seed : Seed m) (u : Unused) :=
      let c := originalRSPGraphSeedTickets mode seed.1
      protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
        (X c u) marks tags (other c u) (tail c u) hSmall ψ₀ conjugate q (rwitness seed) (rl seed)
    (Fintype.card AxisBook : ℂ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, physical axis comp pad mask =
      ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ u : Unused,
        (Fintype.card (Seed m) : ℂ)⁻¹ • ∑ seed : Seed m,
          if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = word then
            read seed u else 0) := by
  subst K
  intro m pick windows family path hSlot hFull D hMarked hRequest hSize hFit site mode addr marked Comp Unused
    AxisBook Pad Mask F G word active ticket unused request answer refill hKeep hSmall actual
    input hInput Index X other tail R A E graph hReplay physical read
  have hPhysical (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) :
      physical axis comp pad mask = read ((G (ticket axis comp pad)).1,mask) (F comp).2 := by
    let c := ticket axis comp pad
    let u := (F comp).2
    let seed : Seed m := ((G c).1,mask)
    let w := actual axis comp pad mask
    have hCell := hReplay axis comp pad mask
    have hRep := protocolNativeGraphSourcePhysicalPauliReadout_representative front prior V P lam C w.1 stop sourceBits w.2
      decode o plans hSize (X c u) marks tags (other c u) (tail c u) hSmall ψ₀ conjugate q (rwitness seed) (rl seed) hCell
    have hInverse := protocolNativeGraphSourcePauliOnSeed_ticketInverse front prior V P lam C stop decode o plans
      calibration defect modes hModes coins marks tags copied ψ₀ conjugate q (rwitness seed) (rl seed) sourceBits
      path hSlot hFull hMarked hRequest c (unused u) (fun k => hKeep k u) hSmall
    exact hRep.trans hInverse
  simp only [hPhysical]
  exact nativeSourceOriginalGraphComputation_seedMaskAverage hSize marks mode word read

end QSampVerif.HNTest.NativeMeasurement
