import Theorems.Lem_QSampVerif_CCZNativeRetiredControlledFrame
import Theorems.Lem_QSampVerif_CCZNativeReadoutWeights

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Exact strict compatible-word set for each member of the original
grouped read stream, indexed by the recorded verifier refinement. -/
noncomputable def nativeUseGroupAcceptSet (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    (g : NativeUseGroup) → Finset (Word v g)
  | .hadamard h => strictBellWords v 1 π (fun _ => b.1 h)
  | .controlled c => strictBellWords v 8 π (b.2.1 c)
  | .direct d => strictUseMeasurementWords (if d = 0 then .x else .z) v π (useDecodedBit b.2.2 d)

/-- The physical packet trap decision for a native Fourier group. This
depends on the secret permutation and the Fourier masks, with no inner
compatible outcome or logical amplitude as an input. -/
def nativeUseGroupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (q : Word v g × Word v g) : Prop :=
  ∀ i : g.FaultPacket, (nativeUseFaultBasis g i).undetectedFlip v π (nativeUseFaultPacket v g q i)

theorem nativeHadamard_groupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (h : Fin 4)
    (q : Word v (.hadamard h) × Word v (.hadamard h)) :
    nativeUseGroupPasses v π (.hadamard h) q ↔
      (MeasurementBasis.x).undetectedFlip v π (nativeUseFaultPacket v (.hadamard h) q false) ∧
      (MeasurementBasis.z).undetectedFlip v π (nativeUseFaultPacket v (.hadamard h) q true) := by
  constructor
  · intro h
    exact ⟨h false,h true⟩
  · rintro ⟨hx,hz⟩ i
    cases i <;> assumption

theorem nativeControlled_groupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (c : Fin 3)
    (q : Word v (.controlled c) × Word v (.controlled c)) :
    nativeUseGroupPasses v π (.controlled c) q ↔ bellPairHistoryPasses v 8 π
      (fun j => nativeUseFaultPacket v (.controlled c) q (j,false))
      (fun j => nativeUseFaultPacket v (.controlled c) q (j,true)) := by
  constructor
  · intro h j
    exact ⟨h (j,false),h (j,true)⟩
  · rintro h ⟨j,i⟩
    cases i
    · exact (h j).1
    · exact (h j).2

theorem nativeDirect_groupPasses (v : ℕ) (π : Equiv.Perm (Positions v)) (d : Fin 3)
    (q : Word v (.direct d) × Word v (.direct d)) :
    nativeUseGroupPasses v π (.direct d) q ↔
      (nativeUseFaultBasis (.direct d) ()).undetectedFlip v π (nativeUseFaultPacket v (.direct d) q ()) :=
  ⟨fun h => h (), fun h i => by cases i; exact h⟩

/-- The scalar multiplying the ideal encoded gate at a compatible inner
word. The group, the outer Fourier record, and the classical decoded report
specify the scalar without any dependence on the incoming work register. -/
noncomputable def nativeUseGroupGain (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    (g : NativeUseGroup) → Word v g × Word v g → Word v g → ℂ
  | .hadamard h, q, w =>
    if nativeUseGroupPasses v π (.hadamard h) q then
      let raw := (packBellWords v 1).symm (w+q.1) 0
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 h)
    else 0
  | .controlled c, q, w =>
    if nativeUseGroupPasses v π (.controlled c) q then
      let raw := (packBellWords v 8).symm (w+q.1)
      let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (useDecodedBit b.2.2 c) rd (b.2.1 c)
    else 0
  | .direct d, q, w =>
    if nativeUseGroupPasses v π (.direct d) q then
      directUnpaddedScale (nativeUseFaultBasis (.direct d) ()) v ((useReportWord v).symm (w+q.1))
    else 0

/-- The verifier uses the compatible-word fiber at the original loaded cut. -/
theorem loadedNativeUseRound_acceptSet {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (raw : UseRawRecord v)
    (g : NativeUseGroup) (M : Matrix (Word v g × Out) (Word v g × g.survivingBasis v Ref) ℂ)
    (r : Word v g) :
    (loadedNativeUseRound v split tr π g raw b M).accept r = nativeUseGroupAcceptSet v π b g := by
  cases g <;> rfl

/-- Intrinsic ideal branch weight at one grouped measurement, leaving the
logical direct projector itself in the normalized working evolution. -/
noncomputable def nativeUseGroupIdealWeight : NativeUseGroup → ℝ
  | .hadamard _ => 1/4
  | .controlled _ => ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2
  | .direct _ => 1

set_option backward.isDefEq.respectTransparency false in
/-- Sum the complete compatible hidden-reading fiber in each original
group. On a surviving low-weight history, the exact ideal factor is
unchanged. Any history caught by a trap has zero total weight. -/
theorem nativeUseGroupGain_weight (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (g : NativeUseGroup) (q : Word v g × Word v g) (hLow : nativeUseGroupLowWeight v g q) :
    (∑ w ∈ nativeUseGroupAcceptSet v π b g, ‖nativeUseGroupGain v split tr π b g q w‖ ^ 2) =
      if nativeUseGroupPasses v π g q then nativeUseGroupIdealWeight g else 0 := by
  cases g with
  | hadamard h =>
    by_cases hPass : nativeUseGroupPasses v π (.hadamard h) q
    · simp only [nativeUseGroupAcceptSet, nativeUseGroupGain, hPass, if_true, nativeUseGroupIdealWeight]
      rw [← nativeUseHadamardFaultWord_eq v h q]
      exact nativeHadamardRead_shifted_weight v π _ _ (b.1 h) (hLow false) (hLow true)
        ((nativeHadamard_groupPasses v π h q).1 hPass)
    · simp [nativeUseGroupGain, hPass]
  | controlled c =>
    by_cases hPass : nativeUseGroupPasses v π (.controlled c) q
    · simp only [nativeUseGroupAcceptSet, nativeUseGroupGain, hPass, if_true, nativeUseGroupIdealWeight]
      rw [← nativeUseControlledFaultWord_eq v c q]
      exact nativeControlledBellRawGain_weight v π split tr (useDecodedBit b.2.2 c) _ _ (b.2.1 c)
        (fun j => hLow (j,false)) (fun j => hLow (j,true)) ((nativeControlled_groupPasses v π c q).1 hPass)
    · simp [nativeUseGroupGain, hPass]
  | direct d =>
    by_cases hPass : nativeUseGroupPasses v π (.direct d) q
    · simp only [nativeUseGroupAcceptSet, nativeUseGroupGain, hPass, if_true, nativeUseGroupIdealWeight]
      rw [← nativeUseDirectFaultWord_eq v d q]
      exact nativeDirectRead_shifted_weight v (nativeUseFaultBasis (.direct d) ()) π _ _ (hLow ())
        ((nativeDirect_groupPasses v π d q).1 hPass)
    · simp [nativeUseGroupGain, hPass]

end QSampVerif.CCZInjection
