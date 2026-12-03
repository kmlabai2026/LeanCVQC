import Theorems.Lem_QSampVerif_HNNativeLabelMeasurement
import Theorems.Lem_QSampVerif_HNNativeRetainedLayout
import Theorems.Lem_QSampVerif_NativeSelectorCircuit
import Theorems.Lem_QSampVerif_SourceBankOperators

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

private def rawScratch (n : ℕ) : Fin (regularTagWidth n) :=
  cleanWire (n + 1) regularTagCount 0

private def rawReport (n : ℕ) : Fin 9 ↪ Fin (regularTagWidth n) :=
  (Fin.succEmb 9).trans ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)).trans
    (cleanWire (n + 1) regularTagCount))

private theorem cleanOffFlag (n : ℕ) (i : Fin regularTagCount) :
    cleanWire (n + 1) regularTagCount i ≠ retainedFlagWire n := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = 0 at h
  omega

private theorem cleanOffData (n : ℕ) (i : Fin regularTagCount) (j : Fin 9) :
    cleanWire (n + 1) regularTagCount i ≠ retainedDataEmbedding n j := by
  intro he
  have h := congrArg Fin.val he
  change 58 + (n + 1) + i.val = j.val + 1 + 1 at h
  omega

/-- Ten of the clean regular-selector ancillas serve as the fresh output
bank and reusable controlled-gate scratch. -/
def retainedLabelLayout (n : ℕ) : LabelLayout (regularTagWidth n) where
  rotation := {
    data := retainedDataEmbedding n
    control := retainedFlagWire n
    scratch := rawScratch n
    controlOffData := fun j h => retainedFlagWire_outsideData n ⟨j, h.symm⟩
    scratchOffData := cleanOffData n 0
    distinct := (cleanOffFlag n 0).symm }
  report := rawReport n
  reportOffData := fun i => cleanOffData n ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ)
  reportOffFlag := fun i => cleanOffFlag n ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ)
  reportOffScratch := by
    intro i he
    have h := congrArg Fin.val he
    change 58 + (n + 1) + (i.val + 1) = 58 + (n + 1) + 0 at h
    omega

/-- The signed source amplitudes are zero if any reused auxiliary register
has a nonzero value. This holds for arbitrary input and reference states. -/
theorem retainedSignedDataChart_clean {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ)
    (x : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
    (hx : x (cleanWire (n + 1) regularTagCount j) = true) :
    retainedSignedDataChart n v x = 0 := by
  let c : Layered regularTagCount := [[.h 1], [.s 0], [.h 0]]
  have hFlag : centralFlagBasis n 9 = Steane.embedCircuit (selectorWire (n + 1) regularTagCount) c := rfl
  have hApp (a b : Layered (regularTagWidth n)) (ψ : QState (regularTagWidth n)) :
      runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
  rw [retainedSignedDataChart_apply, retainedDataBasis, hApp, hFlag,
    headedRegularState_eq_regularTagAmplitudes, run_onSelector, run_onSelector, state_apply,
    if_neg (fun h => Bool.false_ne_true ((h j).symm.trans hx))]

private theorem retainedBasis_updateData {n : ℕ} (q : Qubits 9) (b : Bool) (m : RetainedMemory n)
    (i : Fin 9) (z : Bool) :
    Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z =
      (retainedLayoutBasis n).symm (Function.update q i z, b, m) := by
  apply (retainedLayoutBasis n).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_))
  · change Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z
      (retainedDataEmbedding n j) = Function.update q i z j
    by_cases h : j = i
    · subst j
      simp
    · rw [Function.update_of_ne (fun h' => h ((retainedDataEmbedding n).injective h')),
        Function.update_of_ne h, retainedLayoutBasis_symm_data]
  · change Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z
        (retainedFlagWire n) = b
    rw [Function.update_of_ne (fun e => retainedFlagWire_outsideData n ⟨i, e.symm⟩),
      retainedLayoutBasis_symm_flag]
  · change Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z j.val = m j
    rw [Function.update_of_ne (fun e => j.property.1 ⟨i, e.symm⟩), retainedLayoutBasis_symm_memory]

private theorem retainedEffects_projectorProduct {n : ℕ} (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState (regularTagWidth n)) (l : List (Fin 9)) :
    (fun p => applySiteEffects (retainedLabelLayout n).rotation axes v ψ l ((retainedLayoutBasis n).symm p)) =
      projectorProduct (fun i => sourceFlaggedOperator (RetainedMemory n)
          (fun b => sourceSite i (siteEffect (axes i) b (v i)))) l *ᵥ
        (fun p => ψ ((retainedLayoutBasis n).symm p)) := by
  induction l with
  | nil =>
    simp [applySiteEffects, projectorProduct]
  | cons i l ih =>
    funext ⟨q, b, m⟩
    simp only [applySiteEffects, projectorProduct, ← Matrix.mulVec_mulVec,
      sourceFlaggedOperator_mulVec, sourceSite_mulVec, siteMix, apply1]
    change (∑ z : Bool, siteEffect (axes i) (((retainedLayoutBasis n).symm (q, b, m))
        (retainedFlagWire n)) (v i) (((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i)) z *
      applySiteEffects (retainedLabelLayout n).rotation axes v ψ l
        (Function.update ((retainedLayoutBasis n).symm (q, b, m)) (retainedDataEmbedding n i) z)) = _
    simp only [retainedLayoutBasis_symm_flag, retainedLayoutBasis_symm_data, retainedBasis_updateData]
    refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
    exact congrFun ih (Function.update q i z, b, m)

/-- The product of the nine local source effects acts as the paper's
orientation-dependent extraction projector on the full retained memory. -/
theorem retainedSiteEffects_projector {n : ℕ} (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    (fun p => applySiteEffects (retainedLabelLayout n).rotation axes v ψ (List.finRange 9)
      ((retainedLayoutBasis n).symm p)) =
      sourceExtractionProjector axes v (RetainedMemory n) *ᵥ
        (fun p => ψ ((retainedLayoutBasis n).symm p)) := by
  rw [sourceExtractionProjector_eq_flaggedSites]
  exact retainedEffects_projectorProduct axes v ψ _

/-- Measuring the fresh native report gives precisely the Kraus action
of the paper's projector on each orientation, coherently retaining all memory. -/
theorem retainedReconstruction_projector {n : ℕ} (axes : Fin 9 → Axis)
    (ψ : QState (regularTagWidth n)) (v : Qubits 9)
    (hClean : ∀ x j, x (cleanWire (n + 1) regularTagCount j) = true → ψ x = 0) :
    (fun p => reportSlice (retainedLabelLayout n) v
      (runLayered (reconstructionCircuit (retainedLabelLayout n) axes) ψ)
        ((retainedLayoutBasis n).symm p)) =
      sourceExtractionProjector axes v (RetainedMemory n) *ᵥ
        (fun p => reportSlice (retainedLabelLayout n) (fun _ => false) ψ ((retainedLayoutBasis n).symm p)) := by
  rw [reconstructionCircuit_slice _ _ _ (fun x => hClean x 0) (fun j x => hClean x _)]
  exact retainedSiteEffects_projector axes v _

end QSampVerif.HNTest.NativeLabel
