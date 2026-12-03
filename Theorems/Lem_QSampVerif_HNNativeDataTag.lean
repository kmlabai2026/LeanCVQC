import Theorems.Lem_QSampVerif_HNNativeRegularPauliTags

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag ExtendedPauli
open scoped Matrix

private def chartTags (coords : List (Fin 9)) : Layered regularTagCount :=
  (coords.map fun j => (regularTagCoordinate j).dataChart).flatten

/-- The nine retained data bits, with each tag site transformed independently. -/
def retainedDataTagCircuit : Layered regularTagCount := chartTags (List.finRange 9)

private theorem chartTags_X (l : List (Fin 9)) (j : Fin 9) (v : QState regularTagCount) :
    runLayered (chartTags l) (bitFlip (regularTagCoordinate j).x v) =
      bitFlip (regularTagCoordinate j).x (runLayered (chartTags l) v) := by
  apply run_flatten_commutes
  intro w hw u
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
  by_cases h : j = k
  · subst k
    exact TagCoordinate.dataChart_X _ _
  · exact TagCoordinate.dataChart_X_offCoordinate _ _ (regularTag_X_ne j k h)
      (regularTag_cross_XG j k) (regularTag_cross_XZ j k) _

private theorem chartTags_phase_X_off (l : List (Fin 9)) (j : Fin 9) (hj : j ∉ l) (v : QState regularTagCount) :
    runLayered (chartTags l) (bitPhase (regularTagCoordinate j).x v) =
      bitPhase (regularTagCoordinate j).x (runLayered (chartTags l) v) := by
  apply run_flatten_commutes
  intro w hw u
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  have he : j ≠ k := fun he => hj (he.symm ▸ hk)
  exact TagCoordinate.dataChart_phase_offCoordinate _ _
    (regularTag_X_ne j k he) (regularTag_cross_XZ j k) _

private theorem chartTags_Z (l : List (Fin 9)) (hL : l.Nodup) (j : Fin 9) (v : QState regularTagCount) :
    runLayered (chartTags l) ((regularTagCoordinate j).signedZ v) =
      if j ∈ l then bitPhase (regularTagCoordinate j).x (runLayered (chartTags l) v)
      else (regularTagCoordinate j).signedZ (runLayered (chartTags l) v) := by
  induction l generalizing v with
  | nil => rfl
  | cons k l ih =>
    have hRun (a b : Layered regularTagCount) (u : QState regularTagCount) :
        runLayered (a ++ b) u = runLayered b (runLayered a u) := List.foldl_append
    have hL' := List.nodup_cons.mp hL
    change runLayered ((regularTagCoordinate k).dataChart ++ chartTags l) _ =
      if j ∈ k::l then bitPhase _ (runLayered ((regularTagCoordinate k).dataChart ++ chartTags l) v)
      else (regularTagCoordinate j).signedZ (runLayered ((regularTagCoordinate k).dataChart ++ chartTags l) v)
    simp only [hRun]
    by_cases h : j = k
    · subst k
      simp only [List.mem_cons_self, if_true, TagCoordinate.dataChart_Z]
      exact chartTags_phase_X_off l j hL'.1 _
    · rw [TagCoordinate.dataChart_Z_offCoordinate _ _ _ (regularTag_X_ne j k h) (regularTag_cross_XZ j k)
        (regularTag_cross_XG k j).symm (regularTag_cross_GZ j k) (regularTag_cross_XZ k j).symm
        (regularTag_cross_GZ k j).symm (regularTag_Z_ne j k h), ih hL'.2]
      simp only [List.mem_cons, h, false_or]

theorem retainedDataTagCircuit_X (j : Fin 9) (v : QState regularTagCount) :
    runLayered retainedDataTagCircuit (bitFlip (regularTagCoordinate j).x v) =
      bitFlip (regularTagCoordinate j).x (runLayered retainedDataTagCircuit v) :=
  chartTags_X _ _ _

theorem retainedDataTagCircuit_Z (j : Fin 9) (v : QState regularTagCount) :
    runLayered retainedDataTagCircuit ((regularTagCoordinate j).signedZ v) =
      bitPhase (regularTagCoordinate j).x (runLayered retainedDataTagCircuit v) := by
  exact (chartTags_Z (List.finRange 9) (List.nodup_finRange 9) j v).trans (if_pos (List.mem_finRange j))

/-- The retained data occupies the first normal tag's X track after the chart. -/
def retainedDataWire (n : ℕ) (j : Fin 9) : Fin (regularTagWidth n) :=
  selectorWire (n + 1) regularTagCount (regularTagCoordinate j).x

private def runPhaseOnTags : Layered regularTagCount := [[.h 1], [.s 0], [.h 0]]

private theorem centralFlagBasis_as_selector (n : ℕ) :
    centralFlagBasis n 9 = Steane.embedCircuit (selectorWire (n + 1) regularTagCount) runPhaseOnTags := rfl

private theorem low_high_offData (j : Fin 9) (i : Fin regularTagCount) (h : i.val < 2) :
    (regularTagCoordinate j).x ≠ i ∧ (regularTagCoordinate j).g ≠ i ∧ (regularTagCoordinate j).z ≠ i := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h'
  all_goals
    have he := congrArg Fin.val h'
    simp only [regularTagCoordinate] at he
    omega

private theorem phaseOnTags_X (j : Fin 9) (v : QState regularTagCount) :
    runLayered runPhaseOnTags (bitFlip (regularTagCoordinate j).x v) =
      bitFlip (regularTagCoordinate j).x (runLayered runPhaseOnTags v) := by
  change apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 (bitFlip (regularTagCoordinate j).x v))) =
    bitFlip (regularTagCoordinate j).x (apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 v)))
  rw [apply1_bitFlip_offWire _ _ _ (low_high_offData j 1 (by decide)).1,
    apply1_bitFlip_offWire _ _ _ (low_high_offData j 0 (by decide)).1,
    apply1_bitFlip_offWire _ _ _ (low_high_offData j 0 (by decide)).1]

private theorem phaseOnTags_Z (j : Fin 9) (v : QState regularTagCount) :
    runLayered runPhaseOnTags ((regularTagCoordinate j).signedZ v) =
      (regularTagCoordinate j).signedZ (runLayered runPhaseOnTags v) := by
  simp only [TagCoordinate.signedZ_eq]
  change apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 _)) =
    bitPhase _ (bitPhase _ (bitFlip _ (apply1 hMat 0 (apply1 sMat 0 (apply1 hMat 1 v)))))
  have h0 := low_high_offData j 0 (by decide)
  have h1 := low_high_offData j 1 (by decide)
  simp only [apply1_bitPhase_offWire _ _ _ h0.1, apply1_bitPhase_offWire _ _ _ h0.2.1,
    apply1_bitFlip_offWire _ _ _ h0.2.2, apply1_bitPhase_offWire _ _ _ h1.1,
    apply1_bitPhase_offWire _ _ _ h1.2.1, apply1_bitFlip_offWire _ _ _ h1.2.2]

/-- Place the retained data and conjugation flag on literal native wires. -/
def retainedDataBasis (n : ℕ) : Layered (regularTagWidth n) :=
  centralFlagBasis n 9 ++ Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit

private theorem retainedDataBasis_apply {n : ℕ} (v : RegularPauliBasis n → ℂ) :
    runLayered (retainedDataBasis n) (headedRegularState v) =
      state regularTagCount (fun b a => runLayered retainedDataTagCircuit
        (runLayered runPhaseOnTags (fun t => regularTagAmplitudes v t a)) b) := by
  have hRun (u w : Layered (regularTagWidth n)) (x : QState (regularTagWidth n)) :
      runLayered (u ++ w) x = runLayered w (runLayered u x) := List.foldl_append
  simp only [retainedDataBasis, hRun, centralFlagBasis_as_selector, headedRegularState_eq_regularTagAmplitudes, run_onSelector]

/-- The represented Pauli X acts on one chosen retained data wire. -/
theorem retainedDataBasis_X {n : ℕ} (j : Fin 9) (v : RegularPauliBasis n → ℂ) :
    runLayered (retainedDataBasis n) (headedRegularState (groupDilationAction (xWord (coordinateMask j)) *ᵥ v)) =
      runLayered (bitFlipWord (retainedDataWire n j)) (runLayered (retainedDataBasis n) (headedRegularState v)) := by
  simp only [retainedDataBasis_apply, retainedDataWire]
  change _ = runLayered (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) (bitFlipWord (regularTagCoordinate j).x)) _
  rw [run_onSelector]
  apply congrArg (state regularTagCount)
  funext b a
  simp only [regularTagAmplitudes_X, run_bitFlipWord]
  change runLayered retainedDataTagCircuit
      (runLayered runPhaseOnTags (bitFlip (regularTagCoordinate j).x (fun t => regularTagAmplitudes v t a))) b = _
  rw [phaseOnTags_X, retainedDataTagCircuit_X]

/-- The represented Pauli Z acts on one chosen retained data wire in the
physical central-minus sector. -/
theorem retainedDataBasis_Z {n : ℕ} (j : Fin 9) (v : RegularPauliBasis n → ℂ)
    (hV : groupDilationAction (central 9 2) *ᵥ v = -v) :
    runLayered (retainedDataBasis n) (headedRegularState (groupDilationAction (zWord (coordinateMask j)) *ᵥ v)) =
      runLayered (bitPhaseWord (retainedDataWire n j)) (runLayered (retainedDataBasis n) (headedRegularState v)) := by
  simp only [retainedDataBasis_apply, retainedDataWire]
  change _ = runLayered (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) (bitPhaseWord (regularTagCoordinate j).x)) _
  rw [run_onSelector]
  apply congrArg (state regularTagCount)
  funext b a
  simp only [regularTagAmplitudes_Z v hV, phaseOnTags_Z, retainedDataTagCircuit_Z, run_bitPhaseWord]

end QSampVerif.HNTest
