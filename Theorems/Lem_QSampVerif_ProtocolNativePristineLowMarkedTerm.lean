import Theorems.Lem_QSampVerif_ProtocolNativePristineLowAverage
import Theorems.Lem_QSampVerif_NativeSourceCanonicalLowPayoffs
import Theorems.Lem_QSampVerif_NativeSourceLowWindowCompensator
import Theorems.Lem_QSampVerif_ProtocolNativeCheckedOrientationOutput
import Theorems.Lem_QSampVerif_NativeSourceMajorityInput

set_option autoImplicit false
set_option maxRecDepth 13300
set_option maxHeartbeats 5300000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The shared chart for one marked source term. Its raw windows, label
coordinates, and starting density are independent of the terminal test. -/
noncomputable def withNativeSourceCanonicalPristineChart {S : QFHEScheme} {B : Type*} (empty : B)
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : ∀ (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
      (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
      (_anchor : ℕ → Fin 9) (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
      (_hRequests : ∀ a, sourceRequestPrepares (request a) = pick)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (_hInput : 0 ≤ input)
      (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
      (_hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks),
      (Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel) → B) : B :=
  let coins (axes : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher
  let pick := rspIndexedChoice p.calibration p.modes.length p.defect (coins (fun _ _ => Z))
  let windows := rspSourceKeepWindows pick (p.side*p.side) N
  if hFull : windows.before.length = p.side*p.side then
    let hLen := hFull.trans hK.symm
    let order := nativeSourcePristineRetainedOrder pick hFull
    let vertex := (rspTagVertexOrder p.side).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let modes (i : Fin windows.before.length) :=
      if h : Fin.cast hLen i ∈ T then some (f ⟨Fin.cast hLen i,h⟩) else none
    have hMarked (i : Fin windows.before.length) : (modes i).isSome = true ↔ order.symm i ∈ marks := by
      exact (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1 i
    let request (a : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes (coins a)
    have hRequests (a : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        (nativeSourceOriginalTagSetup_controls setupCoins a (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    let ψ := zeroState P.n
    let input := Matrix.vecMulVec ψ (star ψ)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star ψ).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    read pick marks hFull (nativeSourceWindowKeptAnchor windows anchor) request hRequests input hInput modes hMarked initial
  else empty

/-- Canonical marked-term orientation components on the exact tag law. -/
noncomputable def nativeSourceCanonicalPristineLowParts {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ × ℝ :=
  withNativeSourceCanonicalPristineChart (0,0) P p N hK setupCoins cipher anchor T f
    fun pick marks hFull kept req hReq input hInput modes hMarked initial =>
      nativeSourcePristineLowParts P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept req hReq input hInput t effect modes hMarked initial

/-- Each admitted raw orientation carries the original retained path,
the agreement of its marked sites, and its complete checked labels. -/
abbrev NativeSourceCanonicalBranchReader {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (B : Type*) :=
  ∀ (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (_hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes),
  p.side*p.side ≤ (path.log (p.side*p.side)).retained.length →
  (Fin (p.side*p.side) → Bool) → (Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel) →
  RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → B

/-- Sum the low source term before evaluating its terminal trace. -/
noncomputable def nativeSourceCanonicalPristineLowReadout {S : QFHEScheme} {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) : B :=
  withNativeSourceCanonicalPristineChart 0 P p N hK setupCoins cipher anchor T f
    fun pick marks hFull kept req hReq input hInput modes hMarked initial =>
      nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept req hReq modes hMarked initial fun path hKeep =>
      path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull modes hMarked path hKeep)

theorem nativeSourceCanonicalPristineLowReadout_map {S : QFHEScheme} {B D : Type*}
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid D] [Module ℝ D]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) (g : B →ₗ[ℝ] D) :
    g (nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read) =
      nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
          g (read pick marks hFull modes hMarked path hKeep s a log ρ)) := by
  unfold nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
  dsimp only
  split
  · rw [nativeSourcePristineLowFold_map]
    simp only [NativeSourceLowFixedPath.smallOrientationFold_map]
  · exact map_zero g

/-- A classification of the actual raw source paths partitions their
signed readout without changing the weight or phase of any branch. -/
theorem nativeSourceCanonicalPristineLowReadout_split {S : QFHEScheme} {B I : Type*}
    [AddCommMonoid B] [Module ℝ B] [Fintype I] [DecidableEq I]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (classify : NativeSourceCanonicalBranchReader (S := S) P p N I)
    (read : NativeSourceCanonicalBranchReader (S := S) P p N B) :
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read =
      ∑ i : I, nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
        (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
          if classify pick marks hFull modes hMarked path hKeep s a log ρ = i then
            read pick marks hFull modes hMarked path hKeep s a log ρ else 0) := by
  let eval (i : I) : (I → B) →ₗ[ℝ] B := LinearMap.proj i
  let total : (I → B) →ₗ[ℝ] B := ∑ i, eval i
  let tag : NativeSourceCanonicalBranchReader (S := S) P p N (I → B) :=
    fun pick marks hFull modes hMarked path hKeep s a log ρ i =>
      if classify pick marks hFull modes hMarked path hKeep s a log ρ = i then
        read pick marks hFull modes hMarked path hKeep s a log ρ else 0
  let Y := nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f tag
  have hTotal : total Y = nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read := by
    unfold Y
    rw [nativeSourceCanonicalPristineLowReadout_map]
    congr 1
    funext pick marks hFull modes hMarked path hKeep s a log ρ
    simp only [total, eval, tag, LinearMap.sum_apply, LinearMap.proj_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← hTotal]
  simp only [total,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact nativeSourceCanonicalPristineLowReadout_map P p N hK setupCoins cipher reference anchor t T f tag (eval i)

/-- The proposed answer word reads the original retained raw reply at
each marked source position. Unmarked and trailing replies do not
enter the proposal. -/
def nativeSourceCanonicalMarkedAnswers {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (T : Finset (Fin p.modes.length)) : NativeSourceCanonicalBranchReader (S := S) P p N (↥T → Qubits 9) :=
  fun _ _ hFull modes _ path _ _ _ _ _ i =>
    let j := Fin.cast (hK.trans hFull.symm) i.val
    nativeSourceLowActiveKeptLabel (modes j) (path.raw j).2

/-- Reconstructing the marked answer word costs exactly one factor
of 512 for each marked original source position. -/
theorem nativeSourceCanonicalPristineLowReadout_answer_reconstruction {S : QFHEScheme} {B : Type*}
    [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N B) :
    let record := nativeSourceCanonicalMarkedAnswers (S := S) P p N hK T
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f read =
      (512 : ℝ)^T.card • (((512 : ℝ)^T.card)⁻¹ • ∑ guess : ↥T → Qubits 9,
        nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
          (fun pick marks hFull modes hMarked path hKeep s a log ρ =>
            if record pick marks hFull modes hMarked path hKeep s a log ρ = guess then
              read pick marks hFull modes hMarked path hKeep s a log ρ else 0)) := by
  intro record
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  exact nativeSourceCanonicalPristineLowReadout_split P p N hK setupCoins cipher reference anchor t T f record read

/-- The graph orientation uses the actual copied source bits at the
pristine sites. The submitted orientation of a marked site is erased. -/
def nativeSourceCopiedOrientation {r : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (s : Fin (r*r) → Bool) (v : RSPTagVertex r) : Bool :=
  if v ∈ marks then false else s (rspTagVertexOrder r v)

def nativeSourceCanonicalMajority {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) : NativeSourceCanonicalBranchReader (S := S) P p N Bool :=
  fun _ marks _ _ _ _ _ s _ _ _ => nativeSourceMajority p.side marks (nativeSourceCopiedOrientation marks s)

/-- Only the admitted small-minority paths need an identity between
the two physical continuation formulas. -/
theorem nativeSourceCanonicalPristineLowReadout_congr {S : QFHEScheme} {B : Type*}
    [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (left right : NativeSourceCanonicalBranchReader (S := S) P p N B)
    (agree : ∀ pick marks hFull modes hMarked path hKeep s a log ρ,
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      left pick marks hFull modes hMarked path hKeep s a log ρ =
      right pick marks hFull modes hMarked path hKeep s a log ρ) :
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f left =
      nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f right := by
  unfold nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
  dsimp only
  split
  · simp only [nativeSourcePristineLowFold]
    refine Finset.sum_congr rfl fun path _ => congrArg (_ • ·) ?_
    simp only [NativeSourceLowFixedPath.smallOrientationFold]
    refine Finset.sum_congr rfl fun s hs => congrArg (_ • ·) ?_
    apply Finset.sum_congr rfl
    intro a _
    apply agree
    exact (Finset.mem_filter.mp hs).2
  · rfl

theorem nativeSourceCanonicalPristineLowParts_re {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (nativeSourceCanonicalPristineLowParts P p N hK setupCoins cipher reference anchor t T f effect).2 =
    (nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f
      (fun _ _ _ _ _ _ _ _ _ log ρ => (effect log * ρ).trace)).re := by
  unfold nativeSourceCanonicalPristineLowParts nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
  dsimp only
  split
  · exact nativeSourcePristineLowParts_re P S p.security p.depth _ reference _ _ (sourceFirstDecoder p.evalCode)
      _ _ _ _ _ _ effect _ _ _
  · rfl

/-- The canonical exact-tag small-minority term has one output independent
of the weight applied to the accepted original verifier words. -/
theorem protocolNativeCanonicalPristineLowParts_weighted {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) {O : Type*} [Fintype O] [DecidableEq O]
    (V : ClassicalVerifier) (x later : Str) (decode : Str → Option O) (weight : O → ℝ) :
    let read (w : O → ℝ) := (nativeSourceCanonicalPristineLowParts P p N hK setupCoins cipher reference anchor t T f
      (protocolGroupedSourceEffect S p V x P decode w later)).2
    read weight = ∑ o : O, weight o * read (fun i => if i = o then 1 else 0) := by
  intro read
  let coins := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins (fun _ _ => Z)) cipher
  let pick := rspIndexedChoice p.calibration p.modes.length p.defect coins
  let windows := rspSourceKeepWindows pick (p.side*p.side) N
  by_cases hFull : windows.before.length = p.side*p.side
  · let hLen := hFull.trans hK.symm
    let order := nativeSourcePristineRetainedOrder pick hFull
    let vertex := (rspTagVertexOrder p.side).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let modes (i : Fin windows.before.length) :=
      if h : Fin.cast hLen i ∈ T then some (f ⟨Fin.cast hLen i,h⟩) else none
    have hMarked (i : Fin windows.before.length) : (modes i).isSome = true ↔ order.symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1 i
    let request (a : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins a) cipher)
    have hRequests (a : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        (nativeSourceOriginalTagSetup_controls setupCoins a (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    let ψ := zeroState P.n
    let input := Matrix.vecMulVec ψ (star ψ)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star ψ).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    have hRead (w : O → ℝ) : read w = (nativeSourcePristineLowParts P S p.security p.depth pick reference marks hFull
        (sourceFirstDecoder p.evalCode) (nativeSourceWindowKeptAnchor windows anchor) request hRequests input hInput t
        (protocolGroupedSourceEffect S p V x P decode w later) modes hMarked initial).2 := by
      unfold read nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_pos hFull]
    simp only [hRead]
    exact protocolNativePristineLowParts_weighted P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
      (nativeSourceWindowKeptAnchor windows anchor) request hRequests input hInput t p V x later decode weight modes hMarked initial
  · have hZero (w : O → ℝ) : read w = 0 := by
      unfold read nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_neg hFull]
    simp only [hZero,mul_zero,Finset.sum_const_zero]

/-- The copied reference on the original checked-label chart of a fixed
canonical marked family and private setup. A source shortage contributes
zero, as in the signed source amplitude. -/
noncomputable def nativeSourceCanonicalPristineReferenceMass {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (right : Bool) : ℝ :=
  withNativeSourceCanonicalPristineChart 0 P p N hK setupCoins cipher anchor T f
    (fun pick marks hFull kept request hRequest input hInput modes hMarked initial =>
      nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept request hRequest modes hMarked initial
        (fun path hKeep => path.scoredSourceReferenceMass hFull hKeep input hInput marks
          p.calibration p.defect p.modes.length right))

/-- The exact private tag law bounds the Bell minority contribution
of a canonical marked family at each setting of the remaining original
setup. The two endpoint payoffs use the physical source-only score. -/
theorem protocolNativePristineLowMarkedTerm
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (hK : K = p.side*p.side) (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K))
      (f : ↥T → SourceDefectFamily), T.card < p.defect →
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let value (axes : Fin N → Fin 8 → Axis) :=
      nativeSourceCanonicalLowPayoffs S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode anchor
        (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher T f effect
    let law (axes : Fin N → Fin 8 → Axis) := ∏ i, sourceDiagnosticExactLaw (axes i)
    let endpoint (right : Bool) := ∑ axes : Fin N → Fin 8 → Axis, law axes * (value axes).2 right
    let parts := nativeSourceCanonicalPristineLowParts P p N hK setupCoins cipher reference anchor t T f effect
    let copiedReference := nativeSourceCanonicalPristineReferenceMass P p N hK setupCoins cipher reference anchor T f
    (∑ axes : Fin N → Fin 8 → Axis, law axes * (value axes).1) = parts.1+parts.2 ∧
      (∀ right, 0 ≤ endpoint right) ∧
      |parts.1| ≤ (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*T.card) *
        Real.sqrt (endpoint false) * Real.sqrt (endpoint true) ∧
      ∀ right, endpoint right = copiedReference right := by
  intro x K N cap later sideInstance advice packetSize data gates reports hPackets hReports hNine hStop hRounds hK
    setupCoins cipher reference anchor t T f hT effect value law endpoint parts copiedReference
  let coins (axes : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher
  let pick := rspIndexedChoice p.calibration K p.defect (coins (fun _ _ => Z))
  let windows := rspSourceKeepWindows pick (p.side*p.side) N
  have hClock (axes : Fin N → Fin 8 → Axis) :
      rspSourceKeepWindows (rspIndexedChoice p.calibration K p.defect (coins axes)) K N = windows := by
    have h := (nativeSourceOriginalTagSetup_controls setupCoins axes (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    change rspIndexedChoice p.calibration K p.defect (coins axes) = pick at h
    rw [h,hK]
  by_cases hFull : windows.before.length = p.side*p.side
  · let hLen := hFull.trans hK.symm
    let order := nativeSourcePristineRetainedOrder pick hFull
    let vertex := (rspTagVertexOrder p.side).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let modes (i : Fin windows.before.length) :=
      if h : Fin.cast hLen i ∈ T then some (f ⟨Fin.cast hLen i,h⟩) else none
    let mode (i : Fin windows.before.length) := (modes i).elim (.inl true) Sum.inr
    have hGraph := nativeSourceLowCanonicalGraphFamily (d := p.defect) pick hK hFull T hT f
    have hCard : marks.card = T.card := hGraph.1
    have hMarked (i : Fin windows.before.length) : (modes i).isSome = true ↔ order.symm i ∈ marks := hGraph.2.1 i
    have hMode (i : Fin windows.before.length) :
        mode i = nativeSourceCanonicalMode p.defect T f (Fin.cast hLen i) := hGraph.2.2 i
    let ψ := zeroState P.n
    have hψ : 0 ≤ Matrix.vecMulVec ψ (star ψ) := (Matrix.posSemidef_vecMulVec_self_star ψ).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
    let request (axes : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes (coins axes)
    let paired (axes : Fin N → Fin 8 → Axis) :=
      nativeSourceMarkedPairWindows P S p.security p.depth windows keptAnchor (sourceFirstDecoder p.evalCode)
        (fun j _ => request axes j)
        (nativeWindowChoice reference (sourceFirstDecoder p.evalCode) keptAnchor (nativeSourceWindowKeptAxes windows (request axes)))
        ψ ψ mode
    let payoff (axes : Fin N → Fin 8 → Axis) := nativeSourceHistoryObservable P.n windows.before.length
      (fun h => effect (nativeSourceGroupedLog K (request axes) h))
      (nativeSourcePairedDensity P.n windows.before.length (paired axes))
    let positive (axes : Fin N → Fin 8 → Axis) (right : Bool) :=
      nativeSourcePairedSideMass (nativeSourcePassEffect P.n K p.calibration p.defect (request axes)) (paired axes) right
    have hValue (axes : Fin N → Fin 8 → Axis) : value axes = (payoff axes,positive axes) :=
      nativeSourceCanonicalLowPayoffs_atWindows S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode
        anchor (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher T f effect
        windows (hClock axes) hLen mode hMode
    have hAvg := protocolNativePristineLowAverage hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base p hP
      advice packetSize data gates reports hPackets hReports hNine hStop hRounds setupCoins cipher pick hK rfl
      hFull marks keptAnchor reference t modes hMarked initial ψ hψ
    have hRequests (a : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        (nativeSourceOriginalTagSetup_controls setupCoins a (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
    have hParts : parts = nativeSourcePristineLowParts P S p.security p.depth pick reference marks hFull
        (sourceFirstDecoder p.evalCode) keptAnchor request hRequests (Matrix.vecMulVec ψ (star ψ)) hψ t effect modes hMarked initial := by
      unfold parts nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_pos hFull]
    have hCopied (right : Bool) : copiedReference right =
        nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
          keptAnchor request hRequests modes hMarked initial
          (fun path hKeep => path.scoredSourceReferenceMass hFull hKeep (Matrix.vecMulVec ψ (star ψ)) hψ marks
            p.calibration p.defect K right) := by
      unfold copiedReference nativeSourceCanonicalPristineReferenceMass withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_pos hFull]
    rw [hParts]
    simp only [endpoint,hValue,← hCard]
    exact ⟨hAvg.1,hAvg.2.1,hAvg.2.2.1,fun right => (hAvg.2.2.2 right).trans (hCopied right).symm⟩
  · have hZero (axes : Fin N → Fin 8 → Axis) : value axes = (0,fun _ => 0) := by
      have hShort : windows.before.length ≠ K := fun he => hFull (he.trans hK)
      change nativeSourceCanonicalLowPayoffs S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode anchor
        (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher T f effect = _
      unfold nativeSourceCanonicalLowPayoffs nativeSourceLowPayoffsAtRequest
      rw [dif_neg (fun h => hShort ((congrArg (fun w : RSPKeepWindows => w.before.length) (hClock axes)).symm.trans h))]
    have hParts : parts = (0,0) := by
      unfold parts nativeSourceCanonicalPristineLowParts withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_neg hFull]
    have hCopied (right : Bool) : copiedReference right = 0 := by
      unfold copiedReference nativeSourceCanonicalPristineReferenceMass withNativeSourceCanonicalPristineChart
      dsimp only
      rw [dif_neg hFull]
    rw [hParts]
    refine ⟨?_,?_,?_,?_⟩
    · simp only [hZero,mul_zero,Finset.sum_const_zero,add_zero]
    · intro right
      simp only [endpoint,hZero,mul_zero,Finset.sum_const_zero,le_refl]
    · simp only [endpoint,hZero,mul_zero,Finset.sum_const_zero,abs_zero,Real.sqrt_zero,le_refl]
    · intro right
      simp only [endpoint,hZero,hCopied,mul_zero,Finset.sum_const_zero]

end QSampVerif.HNTest.NativeMeasurement
