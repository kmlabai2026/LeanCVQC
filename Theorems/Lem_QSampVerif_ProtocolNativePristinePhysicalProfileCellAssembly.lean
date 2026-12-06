import Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalProfileEstimate
import Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRawCoordinates
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean
import Theorems.Lem_QSampVerif_ProtocolNativePristineReferencePartition

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 15200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

private abbrev K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- The original frame pairs and their two positive reference budgets
at one admitted packed cell of a marked mode profile. -/
structure OriginalPristineProfileCellBounds {O F L : Type*} [Fintype O] [Fintype F] [Fintype L]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ) where
  output : Bool → F × L → F × L → O → ℂ
  left : Bool → F × L → ℝ
  right : Bool → F × L → ℝ
  readout : ∀ neg, literal neg = ∑ a : F × L, ∑ c : F × L, output neg a c
  left_av : ∀ frame, (∑ ν : L, ∑ neg : Bool, left neg (frame,ν)) ≤ refL
  right_av : ∀ frame, (∑ ν : L, ∑ neg : Bool, right neg (frame,ν)) ≤ refR
  left_nonneg : ∀ neg a, 0 ≤ left neg a
  right_nonneg : ∀ neg c, 0 ≤ right neg c
  cross : ∀ neg a c, acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (output neg a c)) ≤
    error * Real.sqrt (left neg a * right neg c)

/-- The physical estimate is needed at the sign read by the original
record. Both the literal reader and its reference allocation vanish
at the other sign. -/
def OriginalPristineProfileCellBounds.of_sign {O F L : Type*} [Fintype O] [Fintype F] [Fintype L]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ) (sign : Bool)
    (out : F × L → F × L → O → ℂ) (left right : F × L → ℝ)
    (hSelected : literal sign = ∑ a : F × L, ∑ c : F × L, out a c)
    (hSkipped : ∀ neg, neg ≠ sign → literal neg = 0)
    (hLeft : ∀ frame, (∑ ν : L, left (frame,ν)) ≤ refL)
    (hRight : ∀ frame, (∑ ν : L, right (frame,ν)) ≤ refR)
    (hPosL : ∀ a, 0 ≤ left a) (hPosR : ∀ c, 0 ≤ right c)
    (hCross : ∀ a c, acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (out a c)) ≤
      error * Real.sqrt (left a * right c)) :
    OriginalPristineProfileCellBounds (F := F) (L := L) literal target error refL refR where
  output neg a c := if neg = sign then out a c else 0
  left neg a := if neg = sign then left a else 0
  right neg c := if neg = sign then right c else 0
  readout neg := by
    by_cases h : neg = sign
    · simpa only [h,if_true] using hSelected
    · simp only [if_neg h,Finset.sum_const_zero,hSkipped neg h]
  left_av frame := by simpa using hLeft frame
  right_av frame := by simpa using hRight frame
  left_nonneg neg a := by split <;> simp only [hPosL,le_refl]
  right_nonneg neg c := by split <;> simp only [hPosR,le_refl]
  cross neg a c := by
    by_cases h : neg = sign
    · simpa only [if_pos h] using hCross a c
    · simp only [if_neg h,map_zero,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,Real.sqrt_zero,
        mul_zero,le_refl]

/-- A rejected original source cell needs no downstream graph
estimate and contributes zero to both signed frame sums. -/
def OriginalPristineProfileCellBounds.of_rejected {O F L : Type*} [Fintype O] [Fintype F] [Fintype L]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ)
    (hZero : ∀ neg, literal neg = 0) (hL : 0 ≤ refL) (hR : 0 ≤ refR) :
    OriginalPristineProfileCellBounds (F := F) (L := L) literal target error refL refR :=
  OriginalPristineProfileCellBounds.of_sign literal target error refL refR false (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
    (by simp only [hZero,Finset.sum_const_zero]) (fun neg _ => hZero neg)
    (fun _ => by simpa only [Finset.sum_const_zero] using hL) (fun _ => by simpa only [Finset.sum_const_zero] using hR)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => by
      simp only [map_zero,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,Real.sqrt_zero,mul_zero,le_refl])

private theorem recordedFrameMean_nonneg {U B I A Q : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q]
    (scale : ℝ) (hScale : 0 ≤ scale) (pass : B → Prop) (value : U → B → I → A → Q → ℝ)
    (hPos : ∀ u a i θ τ, pass a → 0 ≤ value u a i θ τ) :
    0 ≤ graphRecordedFrameMean scale pass value := by
  unfold graphRecordedFrameMean
  apply smul_nonneg hScale
  apply smul_nonneg (by positivity)
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ => ?_
  by_cases h : pass a
  · simp only [if_pos h]
    refine Finset.sum_nonneg fun i _ => smul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ => ?_)
    exact smul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ => hPos u a i θ τ h)
  · simp only [if_neg h,le_refl]

/-- Use the fixed-public signed graph/forest estimate inside the
literal recorded frame mean. The input identity is the exact
profile sum over the full original ranked roster. -/
noncomputable def OriginalPristineProfileCellBounds.of_recordedMeans {O F L U B I A Q : Type*}
    [Fintype O] [Fintype F] [Fintype L] [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q]
    (literal : Bool → O → ℂ) (target : O → ℝ) (error refL refR : ℝ) (sign : Bool) (scale : ℝ)
    (hScale : 0 ≤ scale) (pass : B → Prop) (hError : 0 ≤ error)
    (row : F × L → F × L → U → B → I → A → Q → O → ℂ)
    (left right : F × L → U → B → I → A → Q → ℝ)
    (hRead : literal sign = ∑ a : F × L, ∑ c : F × L, graphRecordedFrameMean scale pass (row a c))
    (hSkipped : ∀ neg, neg ≠ sign → literal neg = 0)
    (hLeft : ∀ frame, (∑ ν : L, graphRecordedFrameMean scale pass (left (frame,ν))) ≤ refL)
    (hRight : ∀ frame, (∑ ν : L, graphRecordedFrameMean scale pass (right (frame,ν))) ≤ refR)
    (hPosL : ∀ f u a i θ τ, pass a → 0 ≤ left f u a i θ τ)
    (hPosR : ∀ f u a i θ τ, pass a → 0 ≤ right f u a i θ τ)
    (hCross : ∀ f g u a i θ τ, pass a → acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (row f g u a i θ τ)) ≤
      error * Real.sqrt (left f u a i θ τ * right g u a i θ τ)) :
    OriginalPristineProfileCellBounds (F := F) (L := L) literal target error refL refR :=
  OriginalPristineProfileCellBounds.of_sign literal target error refL refR sign
    (fun f g => graphRecordedFrameMean scale pass (row f g))
    (fun f => graphRecordedFrameMean scale pass (left f)) (fun g => graphRecordedFrameMean scale pass (right g))
    hRead hSkipped hLeft hRight
    (fun f => recordedFrameMean_nonneg scale hScale pass (left f) (hPosL f))
    (fun g => recordedFrameMean_nonneg scale hScale pass (right g) (hPosR g))
    (fun f g => graphRecordedFrameMean_centered_le scale hScale pass (fun o => (target o : ℂ))
      (row f g) (left f) (right g) error hError (hPosL f) (hPosR g) (hCross f g))

def nativePristineRankedProfileCellRequirements {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ)
    (Result : Prop → Prop → Prop → Prop) : Prop :=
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
    let hModes (i : Fin T.card → Bool) := (valid i).2.2.2.2.trans (hK i).symm
    let hGeo (i : Fin T.card → Bool) := protocolRosterPlansFromTape_geometry lam C boundary (tape i)
    let hPlaced (i : Fin T.card → Bool) : mbqcPlanVertices (plans i) ≤ K lam C :=
      (congrArg mbqcVertexCount (hGeo i)).le.trans (protocolPreparationPublic_fits lam C)
    let eq (i : Fin T.card → Bool) := originalGraphSourceEquator (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let co (i : Fin T.card → Bool) := originalGraphSourceComp (plans i) (hPlaced i) T (originalGraphProfileEquatorial T i)
    let F (i : Fin T.card → Bool) := originalGraphProfileFrames (plans i) (hPlaced i) T i
    let _L (i : Fin T.card → Bool) := F i × Labels (eq i).card (co i).card
    let _read (Y : Type) (i : Fin T.card → Bool) :=
      NativeSourcePristineGraphRawReader (S := S) (Y := Y) P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i)
        (fun _ => default) reference T f
    let ref (i : Fin T.card → Bool) (right : Bool) :=
      nativeSourcePristineGraphReferenceReader (S := S) P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i) (hModes i)
        (fun _ => default) reference (fun _ => 0) T f right
    let literal (neg : Bool) (i : Fin T.card → Bool) :=
      protocolNativePristineRankedProfileRawReader (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i
    let _ : ∀ i, Fintype (F i) := fun _ => inferInstance
    let Cell (i : Fin T.card → Bool) := NativeSourcePristineGraphRawCell (S := S) P (p i) (N i) (K lam C) (M lam C)
      (hK i) (hSize i) (fun _ => default) reference T f
    let Claim (i : Fin T.card → Bool) (cell : Cell i) :=
      OriginalPristineProfileCellBounds (F := F i) (L := Labels (eq i).card (co i).card)
        (fun neg => cell.eval (literal neg i)) target error
        ((2 : ℝ)^T.card * cell.eval (ref i false)) ((2 : ℝ)^T.card * cell.eval (ref i true))
    let occurs (i : Fin T.card → Bool) := ∃ r : Roster lam C,
      protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = i
    Result (∀ (arm : Bool) i setup,
      let marked := nativeSourceCastFamily (hModes i).symm T f
      nativeSourceCanonicalPristineMixedReferenceMass (S := S) P (p i) (N i) ((hModes i).trans (hK i))
        setup (fun _ => default) reference (fun _ => 0) marked.1 marked.2 arm ≤ 1)
    (∀ (i : Fin T.card → Bool) (cell : Cell i), (cell.minority : ℝ) < cutoff lam C → Nonempty (Claim i cell))
    (∀ (i : Fin T.card → Bool), occurs i → ∀ (cell : Cell i), (cell.minority : ℝ) < cutoff lam C → Nonempty (Claim i cell))

/-- The certified physical graph and forest calculation supplies one
local bound at each admitted source cell and original mode profile. -/
def ProtocolNativePristineRankedPhysicalProfileCellWitnesses {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error (fun _ witnesses _ => witnesses)

/-- Only mode profiles that occur in the original ranked roster need
a physical graph and forest certificate. -/
def ProtocolNativePristineRankedAttainedProfileCellWitnesses {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error (fun _ _ witnesses => witnesses)

/-- Both positive source arms obey the original unit budget at each
actual profile tape and each unaveraged source setup. -/
def ProtocolNativePristineRankedPhysicalProfileReferenceNormalized {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error (fun normalized _ _ => normalized)

/-- On each admitted shared source cell, use the actual marked
profile's paired graph estimate together with its original reference
weights, then evaluate the full exact source fold. -/
def ProtocolNativePristineRankedPhysicalProfileCellAssembly {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) : Prop :=
  nativePristineRankedProfileCellRequirements (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error fun normalized witnesses _ =>
      normalized → witnesses →
        ProtocolNativePristineRankedLocalProfileEstimate S b front prior V suffix offset family lam C P reference width
          T f majority q word target error

/-- The original raw source fold accepts a proof on each packed cell.
Its two exact sign sectors use one and the same chosen local estimate. -/
theorem protocolNativePristineRankedLocalProfileEstimate_fromCells {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ)
    (hError : 0 ≤ error) :
    ProtocolNativePristineRankedPhysicalProfileCellAssembly (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error := by
  unfold ProtocolNativePristineRankedPhysicalProfileCellAssembly nativePristineRankedProfileCellRequirements
  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N hModes hGeo hPlaced eq co F L read ref literal
    finite Cell Claim occurs hNorm hCells
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let _ : ∀ i : Fin T.card → Bool, Fintype (F i) := finite
  let select (i : Fin T.card → Bool) (cell : Cell i) :=
    if h : (cell.minority : ℝ) < cutoff lam C then some (hCells i cell h).some else none
  have hChoose (i : Fin T.card → Bool) (cell : Cell i) (small : (cell.minority : ℝ) < cutoff lam C) :
      select i cell = some (hCells i cell small).some := dif_pos small
  let out (neg : Bool) (i : Fin T.card → Bool) (a c : L i) : read (Qubits width → ℂ) i :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ((select i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩).map (fun R => R.output neg a c)).getD 0
  let left (neg : Bool) (i : Fin T.card → Bool) (a : L i) : read ℝ i :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ((select i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩).map (fun R => R.left neg a)).getD 0
  let right (neg : Bool) (i : Fin T.card → Bool) (c : L i) : read ℝ i :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ((select i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩).map (fun R => R.right neg c)).getD 0
  have hGeneral := protocolNativePristineRankedLocalProfileEstimate_of_graphRaw (S := S) (b := b) front prior V suffix offset family
    lam C P reference width T f majority q word target error hError
  unfold ProtocolNativePristineRankedPhysicalProfileBounds at hGeneral
  refine hGeneral out left right hNorm ?_ ?_ ?_ ?_ ?_ ?_
  · intro neg i bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [out,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.readout neg
  · intro i frame bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [left,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.left_av frame
  · intro i frame bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [right,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.right_av frame
  · intro neg i a bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [left,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.left_nonneg neg a
  · intro neg i c bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [right,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.right_nonneg neg c
  · intro neg i a c bg full outside raw outTags unchecked tail s tags marks h
    let cell : Cell i := ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
    have small : (NativeSourcePristineGraphRawCell.minority (⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ : Cell i) : ℝ) < cutoff lam C := h
    have useCell := hChoose i ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩ small
    simpa only [out,left,right,useCell,Option.map_some,Option.getD_some,cell,NativeSourcePristineGraphRawCell.eval] using (hCells i cell small).some.cross neg a c

/-- Profiles absent from the original rank law have zero literal
readout. The attained-profile certificates therefore suffice for
all cells in the exact rank fold. -/
theorem protocolNativePristineRankedProfileCellWitnesses_of_attained {S : QFHEScheme} {b : ℕ}
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (target : Qubits width → ℝ) (error : ℝ) :
    ProtocolNativePristineRankedAttainedProfileCellWitnesses (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error →
    ProtocolNativePristineRankedPhysicalProfileCellWitnesses (S := S) (b := b) front prior V suffix offset family
      lam C P reference width T f majority q word target error := by
  intro attained
  unfold ProtocolNativePristineRankedPhysicalProfileCellWitnesses nativePristineRankedProfileCellRequirements
  intro x boundary suffixCap source tape plans p valid fit hK inst hSize N hModes hGeo hPlaced eq co F L read ref literal
    finite Cell Claim occurs i cell small
  let _ : ∀ i : Fin T.card → Bool, NeZero (p i).side := inst
  let _ : ∀ i : Fin T.card → Bool, Fintype (F i) := finite
  by_cases hOccurs : occurs i
  · exact attained i hOccurs cell small
  · have hZero (neg : Bool) : cell.eval (literal neg i) = 0 := by
      let Reader := read (Qubits width → ℂ) i
      let evaluate (r : Reader) := cell.eval r
      let blank : Reader := fun _ _ _ _ _ _ _ _ _ => 0
      have hNone : literal neg i = blank := protocolNativePristineRankedProfileRawReader_empty (S := S) front prior V source b lam C P suffixCap boundary
        (p i) (hK i) (hSize i) reference width T f majority q word neg i hOccurs
      have hBlank : evaluate blank = 0 := rfl
      exact (congrArg evaluate hNone).trans hBlank
    have hRef (right : Bool) : 0 ≤ (2 : ℝ)^T.card * cell.eval (ref i right) := by
      apply mul_nonneg (by positivity)
      rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
      exact nativeSourcePristineGraphReferenceReader_nonneg (S := S) P (p i) (N i) (K lam C) (M lam C) (hK i) (hSize i)
        (hModes i) (fun _ => default) reference (fun _ => 0) T f right bg full outside raw outTags unchecked tail s tags
    exact ⟨OriginalPristineProfileCellBounds.of_rejected (fun neg => cell.eval (literal neg i)) target error _ _ hZero
      (hRef false) (hRef true)⟩

end QSampVerif.HNTest.NativeMeasurement
