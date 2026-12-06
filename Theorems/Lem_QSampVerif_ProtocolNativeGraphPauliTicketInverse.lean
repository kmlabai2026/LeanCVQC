import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay
import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketSeedOperator
import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketSpectator

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- On a fixed authenticated graph seed, inverting the original long
key preserves the entire physical Pauli readout of the actual source
ticket cell, including both ciphertext arms and the same spectator. -/
theorem protocolNativeGraphSourcePauliOnSeed_ticketInverse {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L bits N r t : ℕ} [NeZero r]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (stop : ℕ)
    (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4)
    (w : Str × Transcript) (log : RSPAttemptLog) (sourceBits : ℕ) :
    let m := mbqcPlanVertices plans
    let K := modes.length
    let pick := rspIndexedChoice calibration K defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlot : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r),
    let marked := marks.map (rspTagVertexOrder r).toEmbedding
    (∀ j : Fin (r*r), j ∈ marked ↔ (family (Fin.cast hFull.symm j)).isSome = true) →
    path.request = rspIndexedRequest calibration defect modes coins →
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    ∀ (tickets : Fin m → Ticket) (unused : Fin windows.before.length → Bool),
    let inverse := originalRSPGraphSeedTickets mode (nativeSourceComputationKeyTableRegroup mode tickets).1
    let request (c : Fin m → Ticket) := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → Ticket) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused i
    let refill (c : Fin m → Ticket) := path.withFreshLabels (request c) (path.computationReplies (answer c))
    ∀ (hKeep : ∀ c, r*r ≤ ((refill c).log (r*r)).retained.length),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → Ticket) : NativeSourceOrientationHistory S κ L P.n r Index :=
      {(refill c).orientationHistory hFull (hKeep c) input hInput false with copied := copied}
    let other (c : Fin m → Ticket) (i : Fin (r*r)) := ((refill c).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → Ticket) := cast (congrArg (Density P.n) hFull) (refill c).trailing.2
    ∀ (hSmall : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
      (X tickets) marks tags (other tickets) (tail tickets) hSmall ψ₀ conjugate q w log =
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop sourceBits decode o plans hSize
      (X inverse) marks tags (other inverse) (tail inverse) hSmall ψ₀ conjugate q w log := by
  intro m K pick windows family path hSlot hFull marked hMarked hRequest hSize hFit site mode tickets unused inverse
    request answer refill hKeep input hInput Index X other tail hSmall
  have hOperator (side : Bool) := path.reticketGraph_seedInverse_orientationPathOperator P calibration defect modes coins
    hSlot hFull marked hMarked tickets (path.computationReplies (answer tickets)) (path.computationReplies (answer inverse)) copied side
  have hL : (X tickets).computationReferenceOperator marks (tail tickets) =
      (X inverse).computationReferenceOperator marks (tail inverse) := by
    as_aux_lemma =>
      funext z
      exact congrArg (fun (f : _ → _) => (f z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)) (hOperator false)
  have hR :
      ({X tickets with defect := other tickets} : NativeSourceOrientationHistory S κ L P.n r Index).computationReferenceOperator
        marks (tail tickets) =
      ({X inverse with defect := other inverse} : NativeSourceOrientationHistory S κ L P.n r Index).computationReferenceOperator
        marks (tail inverse) := by
    as_aux_lemma =>
      funext z
      have hReference (c : Fin m → Ticket) :
          (fun i : Fin (r*r) => ((refill c).retained (Fin.cast hFull.symm i) false).ideal) =
            fun i : Fin (r*r) => ((refill c).retained (Fin.cast hFull.symm i) true).ideal :=
        funext fun i => ((refill c).retained_ideal_side (Fin.cast hFull.symm i)).symm
      unfold NativeSourceOrientationHistory.computationReferenceOperator
      dsimp only [X,NativeSourceLowFixedPath.orientationHistory]
      rw [hReference tickets,hReference inverse]
      exact congrArg (fun (f : _ → _) => (f z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)) (hOperator true)
  let Label := RSPTagVertex r → Fin 9 → Axis × Bool
  let clear (label : Label) (u : Qubits m) := ∏ i,
    let read := label (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0
    (computationSiteLabel read.1 read.2).unpadded (u i)
  let ref (u : Qubits m) := ∏ j : Fin m,
    (computationSiteLabel ((modes.getD j.val .computational).axis 0) false).unpadded (u j)
  have hSpec : (∀ s, nativeSourceGraphSpectatorKet hSize marks s ((X tickets).graphLabels marks tags) ψ₀ =
        nativeSourceGraphSpectatorKet hSize marks s ((X inverse).graphLabels marks tags) ψ₀) ∧
      (X tickets).computationReferenceAux marks tags = (X inverse).computationReferenceAux marks tags ∧
      clear ((X tickets).graphLabels marks tags) = ref ∧ clear ((X inverse).graphLabels marks tags) = ref := by
    exact path.graphTickets_spectator P calibration defect modes hModes coins plans marks tags input hInput
      false copied ψ₀ hSlot hFull tickets inverse unused hRequest (hKeep tickets) (hKeep inverse)
  obtain ⟨hSpectator,_,hActive,hActiveInverse⟩ := hSpec
  have hClear := hActive.trans hActiveInverse.symm
  have hOrient : (X tickets).orientation marks = (X inverse).orientation marks := by
    change nativeSourceCopiedOrientation marks copied = nativeSourceCopiedOrientation marks copied
    rfl
  have hConsequent := protocolNativeGraphSourcePauliOnSeed_congr front prior V P lam C stop sourceBits decode o plans hSize
    (X tickets) (X inverse) marks tags (other tickets) (other inverse) (tail tickets) (tail inverse)
    hSmall hSmall ψ₀ conjugate q w log hOrient hL hR hSpectator
  exact hConsequent hClear

end QSampVerif.HNTest.NativeMeasurement
