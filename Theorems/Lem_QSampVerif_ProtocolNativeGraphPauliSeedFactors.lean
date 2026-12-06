import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay
import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketFourier
import Theorems.Lem_QSampVerif_NativeSourceLowGraphSpectatorCompletion
import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAnswerTickets

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 15800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The marked chronological slots in the original graph agree with
the marked sites of the full physical source prefix. -/
theorem nativeSourceGraphActiveMarked_eq (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSize : mbqcPlanVertices plans ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    mbqcOriginalActiveMarkedSlots plans hSize (marks.map (rspTagVertexOrder r).toEmbedding) =
      Finset.univ.filter (fun i : Fin (mbqcPlanVertices plans) => nativeSourceGraphPrefixAddresses hSize (.inl i) ∈ marks) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact mbqcOriginalActiveMarkedSlots_source plans hSize marks i

/-- At one original raw source cell with fixed unused pristine bits,
the authenticated seed readout uses two guarded Fourier coefficients,
the prescribed clear graph input, and the original completed spectator.
Each coefficient also has the same normalized physical first-axis
reference needed by the positive bound. -/
theorem protocolNativeGraphSourcePauliOnSeed_physicalFactors {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L bits N r t : ℕ} [NeZero r]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (stop sourceBits : ℕ)
    (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4) :
    let m := mbqcPlanVertices plans
    let pick := rspIndexedChoice calibration modes.length defect coins
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlot : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r),
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    (∀ j : Fin (r*r), j ∈ D ↔ (family (Fin.cast hFull.symm j)).isSome = true) →
    path.request = rspIndexedRequest calibration defect modes coins →
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let marked := mbqcOriginalActiveMarkedSlots plans hSize D
    let equator := marked.filter fun j => mode j = false
    let comp := marked.filter fun j => mode j = true
    let Letters := (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    let addr := nativeSourceGraphPrefixAddresses hSize
    ∀ (word : ↥marked → Bool),
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let guard (key : Fin m → Key) := (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word
    let order := nativeSourcePristineRetainedOrder pick hFull
    let ticket (key : Fin m → Key) := originalRSPGraphSeedTickets mode key
    let answer (key : Fin m → Key) (unused : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (ticket key ⟨i.val,hi⟩).1.2 else nativeSourceGraphUnusedReply hSize marks unused (order.symm i)
    let label (key : Fin m → Key) (unused : Unused) : ∀ i, NativeSourceLowFreshLabel (family i) :=
      path.computationReplies (answer key unused)
    let request (key : Fin m → Key) := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site (ticket key) coins)
    let refill (key : Fin m → Key) (unused : Unused) : NativeSourceLowFixedPath P S κ L windows family :=
      path.withFreshLabels (request key) (label key unused)
    ∀ (hKeep : r*r ≤ (path.log (r*r)).retained.length) (hRefill : ∀ key u, r*r ≤ ((refill key u).log (r*r)).retained.length)
      (hSmall : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t)
      (witness : ((Fin m → Key) × Qubits m) → Str × Transcript) (logs : ((Fin m → Key) × Qubits m) → RSPAttemptLog),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X₀ : NativeSourceOrientationHistory S κ L P.n r Index :=
      {path.orientationHistory (r := r) hFull hKeep input hInput false with copied := copied}
    let X (key : Fin m → Key) (u : Unused) : NativeSourceOrientationHistory S κ L P.n r Index :=
      {(refill key u).orientationHistory (r := r) hFull (hRefill key u) input hInput false with copied := copied}
    let other (key : Fin m → Key) (u : Unused) (i : Fin (r*r)) := ((refill key u).retained (Fin.cast hFull.symm i) true).marked
    let tail (key : Fin m → Key) (u : Unused) := cast (congrArg (Density P.n) hFull) (refill key u).trailing.2
    let orientation := if conjugate then X₀.graphBankOrientation marks true else X₀.orientation marks
    let minority := nativeSourceMinoritySites r marks orientation
    let hMinor : minority.card ≤ t := by
      have h : tagMinority marks (X₀.orientation marks) ≤ t := hSmall
      change (nativeSourceMinoritySites r marks orientation).card ≤ t
      cases conjugate
      · exact (nativeSourceMinoritySites_card r marks (X₀.orientation marks)).trans_le h
      · exact (nativeSourceMinoritySites_card r marks (X₀.graphBankOrientation marks true)).trans_le
          ((X₀.graphBankOrientation_minority marks true).trans_le h)
    let pauli := nativeSourcePauliReadoutWord minority hMinor q
    let missing := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    let unusedMarked (j : ↥missing) :=
      let i := order (addr (.inr j.val))
      nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0
    let free (unused : Unused) (j : {i : Fin (r*r-m) // i ∉ missing}) :=
      unused ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let completion (u : Unused) := nativeSourceComputationMarkedAnswers missing unusedMarked (free u)
    let ψ (u : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let η (u : Unused) : Qubits (r*r-m) × Workspace P.n r → ℂ := nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) (completion u)) ψ₀
    let Ref := Qubits (r*r-m) × Workspace P.n r
    let Raw := (∀ i : Fin (r*r), Qubits 9 ⊕ (Index i × Qubits 9)) ×
      ({j : Fin (nativeSourceWidth P.n (r*r)) // j ∉ Set.range (nativeSourceLiveCore P.n (r*r))} → Bool)
    let Den := Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × Workspace P.n r) ℂ
    let sourceOp (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
        (side : Bool) (z : Raw) : Src :=
      let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
      let p := path.withFreshLabels request fresh
      (nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
        D Index (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied
        (cast (congrArg (Density P.n) hFull) p.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let normalized : Src → Den := protocolNativeGraphSourceEntryCipher plans hSize conjugate pauli minority.card t
    let graphProver : Prover := ⟨P.n,if conjugate then P.conjugated.steps else P.steps⟩
    let spectator (u : Unused) := if conjugate then star (η u) else η u
    ∃ (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop) (A B : (Fin m → Axis) → Raw → Src),
      (∀ book : MBQCOriginalRosterKeys plans 0,
        let key := mbqcOriginalRosterInputKeysEquiv plans book
        let axes (j : Fin m) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).1
        (allowL (describe book) ↔ guard key) ∧ (allowR (describe book) ↔ guard key) ∧
          (∀ z, left (describe book) z = if guard key then A axes z else 0) ∧
          ∀ z, right (describe book) z = if guard key then B axes z else 0) ∧
      (∀ (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)),
        let axes (j : Fin m) := (modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
        A axes = sourceOp tickets fresh false ∧ B axes = sourceOp tickets fresh true) ∧
      ∀ (seed : (Fin m → Key) × Qubits m) (u : Unused) (o : O), guard seed.1 →
        let letters := describe ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1)
        let leftArm (z : Raw) := normalized (left letters z)
        let rightArm (z : Raw) := normalized (right letters z)
        protocolNativeGraphSourcePauliOnSeed (S := S) (κ := κ) (L := L) (r := r) (t := t) (I := Index)
          front prior V P lam C stop sourceBits decode o plans hSize (X seed.1 u) marks tags (other seed.1 u) (tail seed.1 u)
          hSmall ψ₀ conjugate q (witness seed) (logs seed) =
        protocolNativeGraphSourcePauliSeedReadout front prior V graphProver lam C stop sourceBits r
          decode o plans (witness seed) (logs seed) E ψ (spectator u) leftArm rightArm := by
  intro m pick windows family path hSlot hFull D hD hRequest hSize hFit site mode marked equator comp Letters describe addr
    word Unused guard order ticket answer label request refill hKeep hRefill hSmall witness logs
    input hInput Index X₀ X other tail orientation minority hMinor pauli missing unusedMarked free completion ψ η Ref Raw Den Src sourceOp E normalized
    graphProver spectator
  let referenceLabel (key : Fin m → Key) := label key (fun _ => false)
  have hLeft := path.reticketGraph_guardedFourierOperator P calibration defect modes coins plans (r*r) hModes.symm hSlot
    hFull D hD referenceLabel word copied false
  have hRight := path.reticketGraph_guardedFourierOperator P calibration defect modes coins plans (r*r) hModes.symm hSlot
    hFull D hD referenceLabel word copied true
  obtain ⟨F,allowL,A,hF,hA⟩ := hLeft
  obtain ⟨G,allowR,B,hG,hB⟩ := hRight
  let lift (K : Raw → Matrix (Qubits P.n) (Qubits P.n × (NativeSourceUnreadBank (r*r) 0 → Qubits 9)) ℂ) (z : Raw) : Src :=
    (K z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
  let left (ν : Letters) (z : Raw) : Src := lift (F ν) z
  let right (ν : Letters) (z : Raw) : Src := lift (G ν) z
  refine ⟨left,right,allowL,allowR,fun a => lift (A a),fun a => lift (B a),?_,?_,?_⟩
  · intro book key axes
    have hf := hF book
    have hg := hG book
    refine ⟨hf.2.1,hg.2.1,?_,?_⟩
    · intro z
      unfold left
      rw [hf.2.2]
      by_cases h : guard key
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h]
        rfl
    · intro z
      unfold right
      rw [hg.2.2]
      by_cases h : guard key
      · rw [if_pos h,if_pos h]
      · rw [if_neg h,if_neg h]
        rfl
  · intro tickets fresh axes
    exact ⟨congrArg lift (hA tickets fresh),congrArg lift (hB tickets fresh)⟩
  intro seed unused o hGuard letters leftArm rightArm
  let key := seed.1
  let book := (mbqcOriginalRosterInputKeysEquiv plans).symm key
  have hBook : mbqcOriginalRosterInputKeysEquiv plans book = key := (mbqcOriginalRosterInputKeysEquiv plans).apply_symm_apply key
  have hMarked (i : Fin windows.before.length) : (family i).isSome = true ↔ order.symm i ∈ marks := by
    change (family i).isSome = true ↔ (rspTagVertexOrder r).symm (Fin.cast hFull i) ∈ marks
    have h := (hD (Fin.cast hFull i)).symm
    simpa only [D,Finset.mem_map_equiv,Fin.cast_cast,Fin.cast_eq_self] using h
  have hUnused := nativeSourceOriginalGraphUnusedAnswers_complete P pick marks hFull hSize hMarked path
    (fun j => (ticket key j).1.2) unused
  have hSpectator := path.graphTickets_spectatorCompletion P calibration defect modes hModes coins plans marks tags input hInput
    copied ψ₀ (r*r) hModes.symm hSlot hFull (ticket key) (answer key unused) hRequest hKeep (hRefill key unused)
  have hKet : nativeSourceGraphSpectatorKet hSize marks orientation ((X key unused).graphLabels marks tags) ψ₀ = η unused := by
    have h := hSpectator.1 orientation
    change _ = nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) _) ψ₀ at h
    exact h.trans (congrArg (fun u => nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) u) ψ₀) hUnused)
  have hClear := funext hSpectator.2
  have hFbook := hF book
  have hGbook := hG book
  have hYes : (fun j : ↥(mbqcOriginalActiveMarkedSlots plans (hSlot.trans hFull.le) D) =>
      (nativeSourceComputationKeyAxisReply
        (decide (modes.getD j.val.val .computational = .computational)) (key j.val)).2) = word := hGuard
  -- The identical original retained call supplies the ideal part on either side.
  -- The right marked Kraus row is selected independently of that ideal part.
  have hIdeal (i : Fin (r*r)) := ((refill key unused).retained_ideal_side (Fin.cast hFull.symm i)).symm
  let base := refill key (fun _ => false)
  have hReplay : base.withFreshLabels (request key) (label key unused) = refill key unused := by
    unfold base refill NativeSourceLowFixedPath.withFreshLabels
    dsimp only
    rw [Equiv.apply_symm_apply]
  let op (p : NativeSourceLowFixedPath P S κ L windows family) (side : Bool) :=
    nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
      D Index (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied
      (cast (congrArg (Density P.n) hFull) p.trailing.2)
  have hOp (side : Bool) : op (refill key unused) side = op base side := by
    have h := base.withFreshLabels_orientationPathOperator hFull (request key) (label key unused) D hD
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) copied side
    change op (base.withFreshLabels (request key) (label key unused)) side = op base side at h
    exact (congrArg (fun p => op p side) hReplay).symm.trans h
  rw [hBook] at hFbook hGbook
  have hSmallX : tagMinority marks ((X seed.1 unused).orientation marks) ≤ t := hSmall
  change protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
    (X seed.1 unused) marks tags (other seed.1 unused) (tail seed.1 unused) hSmallX ψ₀ conjugate q (witness seed) (logs seed) = _
  unfold protocolNativeGraphSourcePauliOnSeed
  dsimp only
  cases conjugate <;> simp only [graphProver,spectator,if_true,if_false,Bool.false_eq_true] at *
  all_goals
    first
    | have h : nativeSourceGraphSpectatorKet hSize marks ((X seed.1 unused).orientation marks) ((X seed.1 unused).graphLabels marks tags) ψ₀ = η unused := hKet
      rw [h]
    | have h : nativeSourceGraphSpectatorKet hSize marks ((X seed.1 unused).graphBankOrientation marks true) ((X seed.1 unused).graphLabels marks tags) ψ₀ = η unused := hKet
      rw [h]
    rw [hClear]
    congr 1
    · funext z
      unfold leftArm left
      rw [hFbook.1,if_pos hYes]
      -- The same raw ciphertext map is used at every unused first reply word.
      exact congrArg (fun f => normalized (lift f z)) (hOp false)
    · funext z
      unfold rightArm right
      rw [hGbook.1,if_pos hYes]
      have h := hOp true
      unfold op at h
      have hIdealFun : (fun i : Fin (r*r) => ((refill key unused).retained (Fin.cast hFull.symm i) true).ideal) =
          fun i : Fin (r*r) => ((refill key unused).retained (Fin.cast hFull.symm i) false).ideal := (funext hIdeal).symm
      conv at h => lhs; rw [hIdealFun]
      exact congrArg (fun f => normalized (lift f z)) h

end QSampVerif.HNTest.NativeMeasurement
