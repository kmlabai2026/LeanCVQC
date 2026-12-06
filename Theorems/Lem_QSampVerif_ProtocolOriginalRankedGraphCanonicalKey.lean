import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonCharge
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphSeedInverse

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical

noncomputable section

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- The inverse key table supplies the same physical axis and reply as
the authenticated source callback on its literal key description. -/
theorem originalCanonicalGraphSourceCoefficient_ofDescription {m : ℕ} {Y L : Type*} [Zero Y]
    (word : (Fin m → Key) → L) (modes : List RSPComputationMode)
    (active : Finset (Fin m)) (decoded : ↥active → Bool)
    (coeff : L → Y) (allow : L → Prop)
    (axisCoeff : (Fin m → Axis) → Y) (actual : (Fin m → Ticket) → Y) :
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let keyData (key : Fin m → Key) (j : Fin m) := nativeSourceComputationKeyAxisReply (mode j) (key j)
    let pass (key : Fin m → Key) := (fun j : ↥active => (keyData key j.val).2) = decoded
    let ticket := originalRSPGraphSeedTickets mode
    let replyPass (key : Fin m → Key) := ∀ j : ↥active, (ticket key j.val).1.2 = decoded j
    (∀ key, (allow (word key) ↔ pass key) ∧ coeff (word key) = if pass key then axisCoeff (fun j => (keyData key j).1) else 0) →
    (∀ t, axisCoeff (fun j => (modes.getD j.val .computational).axis (bitsEquivFin 2 (t j).1.1)) = actual t) →
    ∀ key, (allow (word key) ↔ replyPass key) ∧
      (if allow (word key) then coeff (word key) else 0) = if replyPass key then actual (ticket key) else 0 := by
  intro mode keyData pass ticket replyPass hBook hAxis key
  have hAt (j : Fin m) :
      ((modes.getD j.val .computational).axis (bitsEquivFin 2 (ticket key j).1.1),(ticket key j).1.2) = keyData key j := by
    have hMode : (if mode j then RSPComputationMode.computational else .equatorial) = modes.getD j.val .computational := by
      unfold mode
      cases modes.getD j.val .computational <;> rfl
    have h := originalRSPGraphSeedTickets_axisReply mode key j
    dsimp only at h
    rwa [hMode] at h
  have hGuard : pass key ↔ replyPass key := by
    constructor
    · intro h j
      exact (congrArg Prod.snd (hAt j.val)).trans (congrFun h j)
    · intro h
      funext j
      exact (congrArg Prod.snd (hAt j.val)).symm.trans (h j)
  have hAllow := (hBook key).1.trans hGuard
  refine ⟨hAllow,?_⟩
  by_cases h : replyPass key
  · have hAxes : (fun j => (keyData key j).1) = (fun j => (modes.getD j.val .computational).axis
        (bitsEquivFin 2 (ticket key j).1.1)) := funext (fun j => (congrArg Prod.fst (hAt j)).symm)
    rw [if_pos (hAllow.mpr h),if_pos h,(hBook key).2,if_pos (hGuard.mpr h),hAxes,hAxis]
  · rw [if_neg (fun h' => h (hAllow.mp h')),if_neg h]

/-- Read the exact axis and first-reply guard of a canonical original
source coefficient on its chronological long key. -/
theorem originalCanonicalGraphSourceCoefficient_fromKey {K : ℕ} {Y : Type*} [Zero Y]
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) (marks : Finset (Fin K))
    (equatorial : Fin K → Prop) (modes : List RSPComputationMode)
    (active : Finset (Fin (mbqcPlanVertices plans))) (decoded : ↥active → Bool)
    (coeff : OriginalGraphSourceLabels plans fit marks equatorial → Y)
    (allow : OriginalGraphSourceLabels plans fit marks equatorial → Prop)
    (axisCoeff : (Fin (mbqcPlanVertices plans) → Axis) → Y)
    (actual : (Fin (mbqcPlanVertices plans) → Ticket) → Y) :
    let m := mbqcPlanVertices plans
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let word := originalGraphSourceWord plans fit marks equatorial
    let keyData (key : Fin m → Key) (j : Fin m) := nativeSourceComputationKeyAxisReply (mode j) (key j)
    let pass (key : Fin m → Key) := (fun j : ↥active => (keyData key j.val).2) = decoded
    let ticket := originalRSPGraphSeedTickets mode
    let replyPass (key : Fin m → Key) := ∀ j : ↥active, (ticket key j.val).1.2 = decoded j
    (∀ key, (allow (word key) ↔ pass key) ∧ coeff (word key) = if pass key then axisCoeff (fun j => (keyData key j).1) else 0) →
    (∀ t, axisCoeff (fun j => (modes.getD j.val .computational).axis (bitsEquivFin 2 (t j).1.1)) = actual t) →
    ∀ key, (allow (word key) ↔ replyPass key) ∧
      (if allow (word key) then coeff (word key) else 0) = if replyPass key then actual (ticket key) else 0 :=
  originalCanonicalGraphSourceCoefficient_ofDescription (originalGraphSourceWord plans fit marks equatorial)
    modes active decoded coeff allow axisCoeff actual

end

end QSampVerif.HNTest.NativeMeasurement
