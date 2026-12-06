import Theorems.Lem_QSampVerif_ProtocolNativePristineLiteralRankedRawFold
import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawBound
import Theorems.Lem_QSampVerif_ProtocolOriginalMarkedModeProfile

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 17200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

attribute [local irreducible] protocolNativePristineRankedMarkedSector protocolPreparationPublicSetup
  protocolPreparationGeometry protocolCoinPrecision protocolScale protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- The original encoded exact coins and rank tables start immediately
after the original source, graph pad and sweep-mask coordinates. -/
def protocolNativePristineRankedRosterTape (lam : ℕ) (C : TargetCircuit) (boundary : ℕ)
    (roster : Roster lam C) : Str :=
  List.replicate boundary false ++ List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
    (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)

/-- Use the original source mode at each marked square slot of the
actual exact-coins and rank roster. -/
def protocolNativePristineRankedRosterProfile (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap boundary : ℕ) (T : Finset (Fin (K lam C))) (roster : Roster lam C) : Fin T.card → Bool :=
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let p := protocolPreparationFrontSetup source b lam C suffixCap plans
  originalGraphMarkedModeProfile T p.modes

/-- Choose an actual roster tape from an attained marked mode profile.
For an empty profile fiber the tape supplies only a public source chart. -/
def protocolNativePristineRankedProfileTape (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap boundary : ℕ) (T : Finset (Fin (K lam C))) (profile : Fin T.card → Bool) : Str :=
  if h : ∃ r : Roster lam C, protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile then
    protocolNativePristineRankedRosterTape lam C boundary h.choose
  else []

theorem protocolNativePristineRankedProfileTape_modes (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap boundary : ℕ) (T : Finset (Fin (K lam C))) (profile : Fin T.card → Bool)
    (h : ∃ r : Roster lam C, protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile) :
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T profile
    let plans := protocolRosterPlansFromTape lam C boundary tape
    originalGraphMarkedModeProfile T (protocolPreparationFrontSetup source b lam C suffixCap plans).modes = profile := by
  simp only [protocolNativePristineRankedProfileTape,dif_pos h]
  exact h.choose_spec

/-- Evaluate one actual roster on a common source raw chart. The mode
request book, physical Bell and graph callbacks, and entire suffix
come from the same original encoded roster. -/
def protocolNativePristineRankedRosterRawReader {S : QFHEScheme} (front prior V : ClassicalVerifier)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (P : Prover) (suffixCap boundary : ℕ)
    (p : RSPPublicSetup) [NeZero p.side] (hK : K lam C = p.side*p.side) (hSize : M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : Roster lam C) :
    let N := rspAttemptCount p.calibration (K lam C) p.defect
    NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
      P p N (K lam C) (M lam C) hK hSize (fun _ => default) reference T f := by
  intro N
  let after := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
    (protocolCoinPrecision (protocolScale lam C.encode.length)) roster.1 roster.2)
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup source b lam C suffixCap plans
  let modes := actual.modes
  let qSetup : RSPPublicSetup := {p with modes := modes}
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hs' := (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo).1
  let h := protocolPreparationFrontSetup_valid source b lam C suffixCap plans
  let hMode : modes.length = K lam C := h.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hs').symm
  let hPlaced : mbqcPlanVertices plans ≤ qSetup.side*qSetup.side :=
    (congrArg mbqcVertexCount hGeo).le.trans hSize
  exact fun bg full outside raw outTags unchecked tail s tags o =>
    let physical := protocolNativePristineRankedPhysicalRawReader (S := S) front prior V lam C P qSetup N (M lam C) (K lam C)
      hMode.symm (hMode.trans hK) plans hPlaced after width T f majority q word neg o
    let read := nativeSourcePristineGraphModeCellReader P p N (K lam C) (M lam C) hK hSize modes hMode
      (fun _ => default) reference (fun _ => 0) T f physical
    read bg full outside raw outTags unchecked tail s tags

/-- The original exact-roster mean at a fixed admitted raw cell and
marked mode profile, with the full original roster denominator. -/
def protocolNativePristineRankedProfileRawReader {S : QFHEScheme} (front prior V : ClassicalVerifier)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (P : Prover) (suffixCap boundary : ℕ)
    (p : RSPPublicSetup) [NeZero p.side] (hK : K lam C = p.side*p.side) (hSize : M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (profile : Fin T.card → Bool) :
    let N := rspAttemptCount p.calibration (K lam C) p.defect
    NativeSourcePristineGraphRawReader (S := S) (Y := Qubits width → ℂ)
      P p N (K lam C) (M lam C) hK hSize (fun _ => default) reference T f :=
  fun bg full outside raw outTags unchecked tail s tags =>
    (Fintype.card (Roster lam C) : ℂ)⁻¹ • ∑ r : Roster lam C,
      if protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile then
        protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
          reference width T f majority q word neg r bg full outside raw outTags unchecked tail s tags
      else 0

/-- A profile omitted by the original rosters has zero readout at
every raw cell on its source chart. -/
theorem protocolNativePristineRankedProfileRawReader_empty {S : QFHEScheme} (front prior V : ClassicalVerifier)
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (P : Prover) (suffixCap boundary : ℕ)
    (p : RSPPublicSetup) [NeZero p.side] (hK : K lam C = p.side*p.side) (hSize : M lam C ≤ p.side*p.side)
    (reference : Question 9) (width : ℕ) (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily)
    (majority : Bool) (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (profile : Fin T.card → Bool)
    (hEmpty : ¬ ∃ r : Roster lam C, protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile) :
    protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary p hK hSize
      reference width T f majority q word neg profile = fun _ _ _ _ _ _ _ _ _ => 0 := by
  funext bg full outside raw outTags unchecked tail s tags
  have hNo (r : Roster lam C) : protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r ≠ profile :=
    fun h => hEmpty ⟨r,h⟩
  simp only [protocolNativePristineRankedProfileRawReader,hNo,if_false,Finset.sum_const_zero,smul_zero]

private theorem mean_partition {A B Y : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid Y] [Module ℂ Y] (profile : A → B) (value : A → Y) :
    ((Fintype.card A : ℂ)⁻¹ • ∑ a : A, value a) =
      ∑ b : B, (Fintype.card A : ℂ)⁻¹ • ∑ a : A, if profile a = b then value a else 0 := by
  rw [← Finset.smul_sum,Finset.sum_comm (s := Finset.univ (α := B))]
  apply congrArg ((Fintype.card A : ℂ)⁻¹ • ·)
  exact Finset.sum_congr rfl fun a _ => by simp

/-- Partition the original exact-roster mean into the actual marked
mode profiles. Each term is the original raw physical reader on an
authenticated profile representative, and empty fibers contribute zero. -/
theorem protocolNativePristineRankedMarkedSector_profileReads
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let suffixCap := (suffix x).length
    let source := family lam C
    let tape := protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T
    let plans (i : Fin T.card → Bool) := protocolRosterPlansFromTape lam C boundary (tape i)
    let p (i : Fin T.card → Bool) := protocolPreparationFrontSetup source b lam C suffixCap (plans i)
    let valid (i : Fin T.card → Bool) := protocolPreparationFrontSetup_valid source b lam C suffixCap (plans i)
    let fit (i : Fin T.card → Bool) :=
      (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap (plans i)
        (protocolRosterPlansFromTape_geometry lam C boundary (tape i))).1
    let hK (i : Fin T.card → Bool) : K lam C = (p i).side*(p i).side := congrArg (fun n : ℕ => n*n) (fit i)
    let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := fun i => ⟨(valid i).2.2.2.1.ne'⟩
    let hSize (i : Fin T.card → Bool) : M lam C ≤ (p i).side*(p i).side := hK i ▸ protocolPreparationPublic_fits lam C
    let N (i : Fin T.card → Bool) := rspAttemptCount (p i).calibration (K lam C) (p i).defect
    let read (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    (Fintype.card (Roster lam C) : ℂ)⁻¹ •
        (∑ u : Roster lam C, protocolNativePristineRankedMarkedSector S b front prior V suffix offset family
          lam C P reference width u T f majority q word neg) =
      ∑ i : Fin T.card → Bool, nativeSourcePristineGraphRawFold P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i)
        (fun _ => default) reference (cutoff lam C : ℝ) T f (read i) := by
  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N read
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let profile := protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T
  let value (u : Roster lam C) :=
    protocolNativePristineRankedMarkedSector S b front prior V suffix offset family lam C P reference width u T f majority q word neg
  refine (mean_partition profile value).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hReplay := protocolNativePristineRankedMarkedSector_rosterOnSharedRaw
    (prior := prior) (V := V) hFront lam C P reference width (tape i) (fun r => decide (profile r = i))
    T f majority q word neg (p i) rfl
  simp only [decide_eq_true_eq] at hReplay
  exact hReplay

/-- A finite sum of physical responses commutes with the common raw
source fold and uses exactly the original weight of each raw cell. -/
theorem nativeSourcePristineGraphRawFold_sum {S : QFHEScheme} {A Y : Type*} [Fintype A]
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : A → NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f) :
    (∑ a : A, nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (read a)) =
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          ∑ a : A, read a bg full outside raw outTags unchecked tail s tags) := by
  let data : NativeSourcePristineGraphRawReader (S := S) (Y := A → Y) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags a => read a bg full outside raw outTags unchecked tail s tags
  let total : (A → Y) →ₗ[ℂ] Y := ∑ a : A, LinearMap.proj a
  let fold := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f data
  have hAt (a : A) :
      fold a = nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (read a) :=
    nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data (LinearMap.proj a)
  simp only [← hAt]
  have hSum := nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data total
  change total fold = _ at hSum
  simpa only [total,LinearMap.sum_apply,LinearMap.proj_apply,data] using hSum

/-- A paired physical frame expansion on the admitted original raw
cells transports to the complete source fold. -/
theorem nativeSourcePristineGraphRawFold_pairSum {S : QFHEScheme} {A B Y : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f)
    (pair : A → B → NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f)
    (hPair : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      read bg full outside raw outTags unchecked tail s tags =
        ∑ a : A, ∑ b : B, pair a b bg full outside raw outTags unchecked tail s tags) :
    nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read =
      ∑ a : A, ∑ b : B, nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (pair a b) := by
  let paired (u : A × B) := pair u.1 u.2
  rw [← Fintype.sum_prod_type (fun u : A × B =>
    nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f (paired u))]
  rw [nativeSourcePristineGraphRawFold_sum P p N K m hK hSize cipher reference t T f paired]
  apply nativeSourcePristineGraphRawFold_congr P p N K m hK hSize cipher reference t T f
  intro bg full outside raw outTags unchecked tail s tags marks hs
  simp only [Fintype.sum_prod_type,paired]
  exact hPair bg full outside raw outTags unchecked tail s tags hs

end

end QSampVerif.HNTest.NativeMeasurement
