import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReference
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedRoster
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedActorTransport

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Workspace (P : Prover) (r : ℕ) := Qubits P.n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev Live (plans : List MBQCCopyPlan) := ∀ i : Fin plans.length, MBQCOriginalRosterCopyWords plans 0 i

/-- The positive reference at one original Bell and source Kraus row. -/
def nativeOriginalGraphIncomingMass {L : Type*}
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (ν : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt)
    (u : cell.OriginalGraphUnused) (a : Outcome (nativeRecordedGraphProver P majority).steps[2*N]?)
    (i : cell.OriginalRawArm) : ℝ :=
  let r := p.side
  let bell := (nativeRecordedGraphProver P majority).steps[2*N]?
  let log := cell.originalGraphPriorLog p.modes
  let η := cell.originalGraphSpectator p.modes hModes majority u
  let pauli := nativeSourcePauliReadoutWord cell.originalGraphMinority (cell.originalGraphMinority_card.trans_le hCut) q
  let H := responseKraus bell ((rspVerifierTagMessage r log).take cap) a
  let coeff ν := if book.allow (letter ν) then book.coefficient (letter ν) i else 0
  let arm := originalGraphSourceCommonSide plans hm hSize cell.originalMarkedPositions whereAt H majority pauli
    cell.minority t η coeff ν
  refMass (liveReference (Live plans) (amplitudeDensity η)) arm.cipher

/-- Positivity of the same original source reference before any
conditional graph or target read. -/
theorem nativeOriginalGraphIncomingMass_nonneg {L : Type*}
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (ν : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt)
    (u : cell.OriginalGraphUnused) (a : Outcome (nativeRecordedGraphProver P majority).steps[2*N]?)
    (i : cell.OriginalRawArm) :
    0 ≤ nativeOriginalGraphIncomingMass cell plans hm hModes whereAt majority cap q hCut book letter ν u a i := by
  unfold nativeOriginalGraphIncomingMass
  let η := cell.originalGraphSpectator p.modes hModes majority u
  have hΩ := liveReference_pos (L := Live plans) _ (Matrix.posSemidef_vecMulVec_self_star η)
  exact (RCLike.nonneg_iff.mp ((hΩ.mul_mul_conjTranspose_same _).trace_nonneg)).1

/-- Average the original incoming reference over the complete tape.
The public angles and final corrections retain their uniform weights. -/
def nativeOriginalGraphIncomingFrameMass {A Q L : Type*}
    [Fintype A] [Fintype Q] {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (ν : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt) : ℝ :=
  let bell := (nativeRecordedGraphProver P majority).steps[2*N]?
  let log := cell.originalGraphPriorLog p.modes
  let pass (a : Outcome bell) := rspTagReplyAccepted p.side log ((reply bell a).take cap) = true
  graphRecordedFrameMean cell.originalGraphRecordScale pass
    (fun u a i (_ : A) (_ : Q) => nativeOriginalGraphIncomingMass cell plans hm hModes whereAt majority cap
      q hCut book letter ν u a i)

/-- On the representative roster, the guarded original graph Fourier
arms are bounded by the positive first-axis reference of the same
packed source cell. This keeps the physical Bell guard, raw Kraus word and
unused copied source labels in the averaging measure. -/
theorem OriginalPackedGraphSourceBook.incomingCommonFrameReference {A Q L : Type*}
    [Fintype A] [Fintype Q] [Nonempty A] [Nonempty Q]
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap graphCap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (hModeBook : modes = p.modes)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (hKey : ∀ key : Fin (mbqcPlanVertices plans) → Key,
      book.word (key ∘ finCongr hm) =
        letter (originalGraphSourceWord plans (hm ▸ hSize) cell.originalMarkedPositions whereAt key))
    (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (hScore : rspAttemptChecks p.calibration p.defect (p.side*p.side)
      ((cell.originalBase p.modes).log (p.side*p.side)) = true) :
    (∑ ν, nativeOriginalGraphIncomingFrameMass (A := A) (Q := Q)
      cell plans hm hModes whereAt majority cap q hCut book letter ν) ≤
      (2 : ℝ)^T.card * cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes
        cipher reference (fun _ => 0) T f side) := by
  subst modes
  subst m
  cases hModes
  let marks := cell.originalMarkedPositions
  let e := originalGraphSourceEquator plans hSize marks whereAt
  let z := originalGraphSourceComp plans hSize marks whereAt
  let eq := mbqcOriginalGraphMarkedEmbedding plans e
  let co := mbqcOriginalGraphMarkedEmbedding plans z
  let Labels := OriginalGraphSourceLabels plans hSize marks whereAt
  let words (key : Fin (mbqcPlanVertices plans) → Key) :=
    originalGraphSourceWord plans hSize marks whereAt key
  have hWord (key : Fin (mbqcPlanVertices plans) → Key) : book.word key = letter (words key) := hKey key
  let refBook : OriginalPackedGraphSourceBook cell p.modes side Labels :=
    ⟨words,book.coefficient ∘ letter,book.allow ∘ letter,book.axis,
      (fun key => by
        have h := book.keyed key
        rw [hWord key] at h
        exact h),book.ticketed⟩
  let r := p.side
  let prover := nativeRecordedGraphProver P majority
  let bell := prover.steps[2*N]?
  let log := cell.originalGraphPriorLog p.modes
  let pass (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap) = true
  let U := cell.OriginalGraphUnused
  let Ref := Qubits (r*r-mbqcPlanVertices plans) × Workspace P r
  let inst : DecidableEq (Workspace P r) := Classical.decEq _
  let _ : DecidableEq (Workspace P r) := inst
  let graph := mbqcOriginalRosterCuts plans Ref graphCap (fun i => plans[i].choice.mode)
    (fun j => nativePacketProverStep prover (2*N+1+j))
  let Angles := MBQCOriginalCopyChoices (fun j => (graph j).Angle) 0 (mbqcPlanEdgeRounds plans)
  let Phase := Rows plans → ZMod 4
  let _ : Nonempty Angles := ⟨MBQCOriginalCopyChoices.ofFunction
    (mbqcOriginalRosterCuts_defaultAngle plans Ref graphCap (fun i => plans[i].choice.mode)
      (fun j => nativePacketProverStep prover (2*N+1+j))) 0 (mbqcPlanEdgeRounds plans)⟩
  let η (u : U) := cell.originalGraphSpectator p.modes rfl majority u
  let pauli := nativeSourcePauliReadoutWord cell.originalGraphMinority (cell.originalGraphMinority_card.trans_le hCut) q
  let ψ (w : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
    (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (w j)
  let E := mbqcOriginalRosterInputEquiv plans Ref
  let left (a : Outcome bell) (i : cell.OriginalRawArm) (ν : Labels) :=
    if refBook.allow ν then responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
      protocolNativeGraphSourceEntryCipher plans hSize majority pauli cell.minority t (refBook.coefficient ν i) else 0
  let incoming (u : U) (a : Outcome bell) (i : cell.OriginalRawArm) (ν : Labels) :=
    refMass (liveReference (Live plans) (amplitudeDensity (η u)))
      (mbqcOriginalRosterSourceFourierSide eq co (left a i) (fun x => ψ (E x).1 * η u (E x).2) ν).cipher
  let cost := (2 : ℝ)^T.card * cell.eval (nativeSourcePristineGraphReferenceReader P p N p.modes.length
    (mbqcPlanVertices plans) hK hSize rfl cipher reference (fun _ => 0) T f side)
  have hRef : (∑ ν : Labels, graphRecordedFrameMean cell.originalGraphRecordScale pass
      (fun u a i (_ : Angles) (_ : Phase) => incoming u a i ν)) ≤ cost :=
    refBook.incomingFrameReference plans hSize cell side columns eq co (fun key => by
      change words (mbqcOriginalRosterInputKeysEquiv plans key) = _
      unfold words originalGraphSourceWord
      rw [Equiv.symm_apply_apply]) majority cap graphCap ψ pauli hCut hScore
  have hMatrix (a : Outcome bell) (i : cell.OriginalRawArm) (ν : Labels) :
      protocolNativeGraphSourceCommonCipher plans rfl hSize
        (responseKraus bell ((rspVerifierTagMessage r log).take cap) a) majority pauli cell.minority t
        (if book.allow (letter ν) then book.coefficient (letter ν) i else 0) = left a i ν := by
    change _ = if book.allow (letter ν) then _ else 0
    by_cases h : book.allow (letter ν)
    · simp only [if_pos h,protocolNativeGraphSourceCommonCipher_self]
      rfl
    · simp only [if_neg h,protocolNativeGraphSourceCommonCipher_self,protocolNativeGraphSourceEntryCipher_zero,Matrix.mul_zero]
  refine (Finset.sum_congr rfl fun ν _ => ?_).le.trans hRef
  refine (graphRecordedFrameMean_congr _ _ _ _ ?_).trans
    (graphRecordedFrameMean_incomingPublic cell.originalGraphRecordScale pass (fun u a i => incoming u a i ν))
  intro u a i θ τ _
  change refMass (liveReference (Live plans) (amplitudeDensity (η u))) _ = incoming u a i ν
  unfold incoming originalGraphSourceCommonSide
  change refMass _ (instrumentFourierCoeff _ (sourcePhaseCharacter ν)) =
    refMass _ (instrumentFourierCoeff (left a i) (sourcePhaseCharacter ν))
  congr 2
  exact funext (hMatrix a i)

end

end QSampVerif.HNTest.NativeMeasurement
