import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliEntry
import Theorems.Lem_QSampVerif_ProtocolNativeGraphReferenceCell
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationReference

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

attribute [local irreducible] protocolNativeGraphSourceBellReadout commonInput

private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × Workspace n r
private abbrev RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- The sampled minority Paulis on the original source grid, with
identity on all remaining source ciphertext columns. -/
noncomputable def nativeSourcePauliReadoutWord {r t : ℕ} (U : Finset (RSPTagVertex r)) (hU : U.card ≤ t)
    (q : Fin t → Fin 4) (v : RSPTagVertex r) : Fin 4 :=
  if h : v ∈ U then (minorityOrientationTape U hU q).1 ⟨v,h⟩ else 0

theorem nativeSourcePauliReadoutWord_congr {r t : ℕ} {U V : Finset (RSPTagVertex r)}
    (hU : U.card ≤ t) (hV : V.card ≤ t) (q : Fin t → Fin 4) (h : U = V) :
    nativeSourcePauliReadoutWord U hU q = nativeSourcePauliReadoutWord V hV q := by
  subst V
  rfl

/-- Read the literal Bell and graph for a fixed original authenticated
log and long seed. The graph input still carries the original
source-side spectator column. -/
noncomputable def protocolNativeGraphSourcePauliSeedReadout {O A R B : Type*}
    [Fintype O] [DecidableEq O] [Fintype A] [Fintype R] [DecidableEq R]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (w : Str × Transcript) (log : RSPAttemptLog) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R)
    (ψ : B → ℂ) (η : R → ℂ)
    (K L : A → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) : ℂ :=
  let m := mbqcPlanVertices plans
  let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m)
    front (commonInput lam C)
  protocolNativeGraphSourceBellReadout front prior V P lam C w.1 stop r w.2 log decode o plans next
    (originalRSPGraphSeed plans log w.1 bits) E ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) K L

/-- Evaluate the original signed source data on an authenticated
representative of its long graph seed. -/
noncomputable def protocolNativeGraphSourcePauliOnSeed {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits : ℕ) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) (representative : Str × Transcript) (representativeLog : RSPAttemptLog) : ℂ :=
    let m := mbqcPlanVertices plans
    let R := GraphRef P.n r m
    let A := RawArm P.n r I
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis P.n r
    let F := mbqcOriginalRosterInputEquiv plans R
    let addr := nativeSourceGraphPrefixAddresses hSize
    let s := match conjugate with
      | false => X.orientation marks
      | true => X.graphBankOrientation marks true
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := by
      change (nativeSourceMinoritySites r marks s).card ≤ t
      cases conjugate
      · exact (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
      · exact (nativeSourceMinoritySites_card r marks (X.graphBankOrientation marks true)).trans_le
          ((X.graphBankOrientation_minority marks true).trans_le hSmall)
    let Q := nativeSourcePauliReadoutWord U hU q
    let cipher op (z : A) := (nativeSourceOrientationPathOperator X.calls D I op X.copied trailing z).submatrix id E
    let arm op z := protocolNativeGraphSourceEntryCipher plans hSize conjugate Q U.card t (cipher op z)
    let labels := X.graphLabels marks a
    let ψ (w : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
    let η := nativeSourceGraphSpectatorKet hSize marks s labels ψ₀
    match conjugate with
    | true => protocolNativeGraphSourcePauliSeedReadout front prior V P.conjugated lam C stop bits r decode o plans
        representative representativeLog F ψ (star η) (arm X.defect) (arm right)
    | false => protocolNativeGraphSourcePauliSeedReadout front prior V P lam C stop bits r decode o plans
        representative representativeLog F ψ η (arm X.defect) (arm right)

/-- Replacing the authenticated raw transcript by its common graph
seed representative carries the same physical Pauli source data in
both majority cases. The unchanged data include the two rectangular
arms, the prescribed clear graph input, and the pure spectator. -/
theorem protocolNativeGraphSourcePhysicalPauliReadout_representative {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (stop bits : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) (representative : Str × Transcript) (representativeLog : RSPAttemptLog) :
    let m := mbqcPlanVertices plans
    let R := GraphRef P.n r m
    let A := RawArm P.n r I
    let F := mbqcOriginalRosterInputEquiv plans R
    let log := X.log.withCheckedTags r marks a
    let read (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (f : Qubits m → ℂ) (u : R → ℂ)
        (K L : A → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C stop bits r decode o plans w l F f u K L
    (∀ P' f u K L, read P' (tape,history) log f u K L = read P' representative representativeLog f u K L) →
    protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape stop bits history decode o plans hSize
      X marks a right trailing hSmall ψ₀ conjugate q =
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop bits decode o plans hSize
      X marks a right trailing hSmall ψ₀ conjugate q representative representativeLog := by
  intro m R A F log read hRead
  have hEntry := protocolNativeGraphSourcePhysicalPauliReadout_entry front prior V P lam C tape stop bits history decode o
    plans hSize X marks a right trailing hSmall ψ₀ conjugate q
  refine hEntry.trans ?_
  unfold protocolNativeGraphSourcePauliOnSeed nativeSourcePauliReadoutWord
  cases conjugate
  · exact hRead P _ _ _ _
  · exact hRead P.conjugated _ _ _ _

/-- On a common authenticated seed, equality of the original source
rectangles, the clear graph ket and the unused spectator suffices for
the entire Pauli replay. The two raw paths may use different spare
coins or different realizations of the source requests. -/
theorem protocolNativeGraphSourcePauliOnSeed_congr {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits : ℕ) (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X Y : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (rightX rightY : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (tailX tailY : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmallX : tagMinority marks (X.orientation marks) ≤ t) (hSmallY : tagMinority marks (Y.orientation marks) ≤ t)
    (ψ₀ : QState P.n) (conjugate : Bool) (q : Fin t → Fin 4) (w : Str × Transcript) (log : RSPAttemptLog)
    (hOrient : X.orientation marks = Y.orientation marks)
    (hL : X.computationReferenceOperator marks tailX = Y.computationReferenceOperator marks tailY)
    (hR : ({X with defect := rightX} : NativeSourceOrientationHistory S κ L P.n r I).computationReferenceOperator marks tailX =
      ({Y with defect := rightY} : NativeSourceOrientationHistory S κ L P.n r I).computationReferenceOperator marks tailY)
    (hSpectator : ∀ s, nativeSourceGraphSpectatorKet hSize marks s (X.graphLabels marks a) ψ₀ =
      nativeSourceGraphSpectatorKet hSize marks s (Y.graphLabels marks a) ψ₀) :
    let addr := nativeSourceGraphPrefixAddresses hSize
    let clear (Z : NativeSourceOrientationHistory S κ L P.n r I) (u : Qubits (mbqcPlanVertices plans)) := ∏ i,
      (computationSiteLabel (Z.graphLabels marks a (addr (.inl i)) 0).1
        (Z.graphLabels marks a (addr (.inl i)) 0).2).unpadded (u i)
    clear X = clear Y →
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop bits decode o plans hSize
      X marks a rightX tailX hSmallX ψ₀ conjugate q w log =
    protocolNativeGraphSourcePauliOnSeed front prior V P lam C stop bits decode o plans hSize
      Y marks a rightY tailY hSmallY ψ₀ conjugate q w log := by
  intro addr clear hClear
  have hGraph : X.graphBankOrientation marks true = Y.graphBankOrientation marks true := by
    funext v
    unfold NativeSourceOrientationHistory.graphBankOrientation
    rw [hOrient]
  have hPauli (hX : (nativeSourceMinoritySites r marks (X.orientation marks)).card ≤ t)
      (hY : (nativeSourceMinoritySites r marks (Y.orientation marks)).card ≤ t) :
      nativeSourcePauliReadoutWord _ hX q = nativeSourcePauliReadoutWord _ hY q :=
    nativeSourcePauliReadoutWord_congr hX hY q (congrArg (nativeSourceMinoritySites r marks) hOrient)
  have hGraphPauli (hX : (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)).card ≤ t)
      (hY : (nativeSourceMinoritySites r marks (Y.graphBankOrientation marks true)).card ≤ t) :
      nativeSourcePauliReadoutWord _ hX q = nativeSourcePauliReadoutWord _ hY q :=
    nativeSourcePauliReadoutWord_congr hX hY q (congrArg (nativeSourceMinoritySites r marks) hGraph)
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let E := nativeSourceMajorityOperatorBasis P.n r
  have hLeft (z : RawArm P.n r I) :
      (nativeSourceOrientationPathOperator X.calls D I X.defect X.copied tailX z).submatrix id E =
        (nativeSourceOrientationPathOperator Y.calls D I Y.defect Y.copied tailY z).submatrix id E :=
    congrFun hL z
  have hRight (z : RawArm P.n r I) :
      (nativeSourceOrientationPathOperator X.calls D I rightX X.copied tailX z).submatrix id E =
        (nativeSourceOrientationPathOperator Y.calls D I rightY Y.copied tailY z).submatrix id E :=
    congrFun hR z
  have hKets (u : Qubits (mbqcPlanVertices plans)) :
      (∏ i, (computationSiteLabel (X.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).1
          (X.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).2).unpadded (u i)) =
      (∏ i, (computationSiteLabel (Y.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).1
          (Y.graphLabels marks a (nativeSourceGraphPrefixAddresses hSize (.inl i)) 0).2).unpadded (u i)) :=
    congrFun hClear u
  dsimp only [D,E] at hLeft hRight
  cases conjugate
  · simp only [protocolNativeGraphSourcePauliOnSeed,hOrient,hLeft,hRight,hSpectator,hKets]
    rw [hPauli _ ((nativeSourceMinoritySites_card r marks (Y.orientation marks)).trans_le hSmallY)]
  · simp only [protocolNativeGraphSourcePauliOnSeed,hGraph,hLeft,hRight,hSpectator,hKets]
    rw [hGraphPauli _ ((nativeSourceMinoritySites_card r marks (Y.graphBankOrientation marks true)).trans_le
      ((Y.graphBankOrientation_minority marks true).trans_le hSmallY))]


end QSampVerif.HNTest.NativeMeasurement
