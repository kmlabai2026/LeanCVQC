import Theorems.Lem_QSampVerif_HNNativeLabelRotation

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The new classical answer occupies a clean nine-bit bank outside the data,
flag and common rotation scratch. -/
structure LabelLayout (m : ℕ) where
  rotation : RotationLayout m
  report : Fin 9 ↪ Fin m
  reportOffData : ∀ i j, report i ≠ rotation.data j
  reportOffFlag : ∀ i, report i ≠ rotation.control
  reportOffScratch : ∀ i, report i ≠ rotation.scratch

private theorem run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private def copySite {m : ℕ} (L : LabelLayout m) (i : Fin 9) : Layered m :=
  [[.cnot (L.rotation.data i) (L.report i) (L.reportOffData i i).symm]]

/-- Rotate, copy the computational basis bit, and restore the measured basis.
The gate sequence retains coherence until the fresh answer is measured. -/
def siteInstrument {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis) : Layered m :=
  (siteRotation L.rotation i w ++ copySite L i) ++ inverseNativeCircuit (siteRotation L.rotation i w)

private theorem copySite_run {m : ℕ} (L : LabelLayout m) (i : Fin 9) (ψ : QState m)
    (x : Qubits m) :
    runLayered (copySite L i) ψ x =
      ψ (Function.update x (L.report i) (xor (x (L.report i)) (x (L.rotation.data i)))) := rfl

private theorem copySite_select {m : ℕ} (L : LabelLayout m) (i : Fin 9) (ψ : QState m)
    (hClean : ∀ x, x (L.report i) = true → ψ x = 0) (x : Qubits m) :
    runLayered (copySite L i) ψ x =
      if x (L.report i) = x (L.rotation.data i) then ψ (Function.update x (L.report i) false) else 0 := by
  rw [copySite_run]
  cases x (L.report i) <;> cases x (L.rotation.data i) <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] <;>
    exact hClean _ (Function.update_self _ _ _)

/-- Exact unnormalized amplitude of the coherent one-site instrument, including
the old flag and arbitrary other data or memory wires. -/
theorem siteInstrument_run {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ x, x (L.report i) = true → ψ x = 0) (x : Qubits m) :
    runLayered (siteInstrument L i w) ψ x =
      siteMix L.rotation i (fun b => siteEffect w b (x (L.report i))) ψ
        (Function.update x (L.report i) false) := by
  unfold siteInstrument
  simp only [run_append]
  let φ := runLayered (siteRotation L.rotation i w) ψ
  have hφ : ∀ y, y L.rotation.scratch = true → runLayered (copySite L i) φ y = 0 := by
    intro y hy
    rw [copySite_run]
    exact siteRotation_scratch_clean _ _ _ _ hScratch _
      ((Function.update_of_ne (L.reportOffScratch i).symm _ _).trans hy)
  rw [siteRotation_inverse _ _ _ _ hφ]
  have hφReport : ∀ y, y (L.report i) = true → φ y = 0 := by
    intro y hy
    rw [show φ = siteMix L.rotation i (siteBasisMatrix w) ψ from siteRotation_eq_mix _ _ _ _ hScratch]
    unfold siteMix apply1
    apply Finset.sum_eq_zero
    intro z _
    rw [hReport _ ((Function.update_of_ne (L.reportOffData i i) _ _).trans hy), mul_zero]
  unfold siteMix apply1
  rw [Finset.sum_eq_single (x (L.report i))]
  · rw [copySite_select _ _ _ hφReport, Function.update_of_ne (L.reportOffData i i),
      Function.update_self]
    simp only [if_true]
    rw [show φ = siteMix L.rotation i (siteBasisMatrix w) ψ from siteRotation_eq_mix _ _ _ _ hScratch]
    unfold siteMix apply1
    simp only [Function.update_of_ne (L.reportOffFlag i).symm,
      Function.update_of_ne (L.rotation.controlOffData i),
      Function.update_of_ne (L.reportOffData i i).symm, Function.update_self,
      Matrix.conjTranspose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Function.update_comm (L.reportOffData i i).symm (x (L.report i)) false x,
      Function.update_idem]
    rw [← siteBasisMatrix_dyad]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc]
  · intro z _ hz
    rw [copySite_select _ _ _ hφReport, Function.update_of_ne (L.reportOffData i i),
      Function.update_self, if_neg (Ne.symm hz), mul_zero]
  · simp

private theorem siteInstrument_clean_other {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ x, x (L.report i) = true → ψ x = 0)
    (j : Fin m) (h₁ : j ≠ L.report i) (h₂ : j ≠ L.rotation.data i)
    (hClean : ∀ x, x j = true → ψ x = 0) (x : Qubits m) (hx : x j = true) :
    runLayered (siteInstrument L i w) ψ x = 0 := by
  rw [siteInstrument_run _ _ _ _ hScratch hReport]
  unfold siteMix apply1
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hClean _ ((Function.update_of_ne h₂ b _).trans ((Function.update_of_ne h₁ false x).trans hx)),
    mul_zero]

private def measureSites {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) :
    List (Fin 9) → Layered m
  | [] => []
  | i :: l => measureSites L axes l ++ siteInstrument L i (axes i)

private theorem measureSites_clean {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis)
    (l : List (Fin 9)) (hl : l.Nodup) (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ j x, x (L.report j) = true → ψ x = 0) :
    let v := runLayered (measureSites L axes l) ψ
    (∀ x, x L.rotation.scratch = true → v x = 0) ∧
    (∀ j ∉ l, ∀ x, x (L.report j) = true → v x = 0) := by
  induction l with
  | nil => exact ⟨hScratch, fun j _ => hReport j⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hScratch', hReport'⟩ := ih hl
    dsimp only [measureSites]
    rw [run_append]
    constructor
    · exact siteInstrument_clean_other _ _ _ _ hScratch' (hReport' i hi) _
        (L.reportOffScratch i).symm (L.rotation.scratchOffData i) hScratch'
    · intro j hj
      have hj' : j ∉ l := fun h => hj (List.mem_cons_of_mem i h)
      have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
      exact siteInstrument_clean_other _ _ _ _ hScratch' (hReport' i hi) _
        (fun h => hji (L.report.injective h)) (L.reportOffData j i) (hReport' j hj')

private noncomputable def clearSites (l : List (Fin 9)) (v : Qubits 9) : Qubits 9 :=
  fun i => if i ∈ l then false else v i

noncomputable def reportSlice {m : ℕ} (L : LabelLayout m) (v : Qubits 9) (ψ : QState m) :
    QState m := fun x => ψ (Steane.replaceBits L.report x v)

private theorem outsideReport_control {m : ℕ} (L : LabelLayout m) :
    L.rotation.control ∉ Set.range L.report := fun ⟨i, h⟩ => L.reportOffFlag i h

private theorem outsideReport_data {m : ℕ} (L : LabelLayout m) (i : Fin 9) :
    L.rotation.data i ∉ Set.range L.report := fun ⟨j, h⟩ => L.reportOffData j i h

private theorem replaceReport_update_report {m : ℕ} (L : LabelLayout m) (x : Qubits m)
    (v : Qubits 9) (i : Fin 9) (b : Bool) :
    Function.update (Steane.replaceBits L.report x v) (L.report i) b =
      Steane.replaceBits L.report x (Function.update v i b) := by
  funext y
  by_cases h : y ∈ Set.range L.report
  · obtain ⟨j, rfl⟩ := h
    rw [Steane.replaceBits_inside]
    by_cases hji : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun e => hji (L.report.injective e)), Function.update_of_ne hji,
        Steane.replaceBits_inside]
  · rw [Function.update_of_ne (fun e => h ⟨i, e.symm⟩),
      Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]

private theorem replaceReport_update_data {m : ℕ} (L : LabelLayout m) (x : Qubits m)
    (v : Qubits 9) (i : Fin 9) (b : Bool) :
    Function.update (Steane.replaceBits L.report x v) (L.rotation.data i) b =
      Steane.replaceBits L.report (Function.update x (L.rotation.data i) b) v := by
  funext y
  by_cases h : y ∈ Set.range L.report
  · obtain ⟨j, rfl⟩ := h
    rw [Function.update_of_ne (L.reportOffData j i), Steane.replaceBits_inside, Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ h]
    by_cases hy : y = L.rotation.data i
    · subst y
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hy, Function.update_of_ne hy, Steane.replaceBits_outside _ _ _ _ h]

private theorem instrument_slice {m : ℕ} (L : LabelLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ x, x (L.report i) = true → ψ x = 0) (v : Qubits 9) :
    reportSlice L v (runLayered (siteInstrument L i w) ψ) =
      siteMix L.rotation i (fun b => siteEffect w b (v i))
        (reportSlice L (Function.update v i false) ψ) := by
  funext x
  unfold reportSlice
  rw [siteInstrument_run _ _ _ _ hScratch hReport, Steane.replaceBits_inside, replaceReport_update_report]
  simp only [siteMix, apply1,
    Steane.replaceBits_outside _ _ _ _ (outsideReport_control L),
    Steane.replaceBits_outside _ _ _ _ (outsideReport_data L i), replaceReport_update_data]

/-- Apply the local projectors for a prescribed answer to a physical
amplitude, leaving all coordinates outside the data untouched. -/
noncomputable def applySiteEffects {m : ℕ} (L : RotationLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState m) : List (Fin 9) → QState m
  | [] => ψ
  | i :: l => siteMix L i (fun b => siteEffect (axes i) b (v i)) (applySiteEffects L axes v ψ l)

private theorem applySiteEffects_congr {m : ℕ} (L : RotationLayout m) (axes : Fin 9 → Axis)
    (v u : Qubits 9) (ψ : QState m) (l : List (Fin 9)) (h : ∀ j ∈ l, v j = u j) :
    applySiteEffects L axes v ψ l = applySiteEffects L axes u ψ l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [applySiteEffects, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

private theorem measureSites_slice {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis)
    (l : List (Fin 9)) (hl : l.Nodup) (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ j x, x (L.report j) = true → ψ x = 0) (v : Qubits 9) :
    reportSlice L v (runLayered (measureSites L axes l) ψ) =
      applySiteEffects L.rotation axes v (reportSlice L (clearSites l v) ψ) l := by
  induction l generalizing v with
  | nil =>
    have h : clearSites [] v = v := by funext i; simp [clearSites]
    rw [h]
    rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hScratch', hReport'⟩ := measureSites_clean L axes l hl ψ hScratch hReport
    simp only [measureSites, run_append, applySiteEffects]
    rw [instrument_slice _ _ _ _ hScratch' (hReport' i hi), ih hl]
    have hAgree (j : Fin 9) (hj : j ∈ l) : Function.update v i false j = v j := by
      exact Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _
    rw [applySiteEffects_congr _ _ _ v _ l hAgree]
    congr 3
    funext j
    by_cases hji : j = i
    · subst j
      simp [clearSites]
    · simp [clearSites, hji]

/-- The literal native circuit for the nine-site projective source measurement. -/
def reconstructionCircuit {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) : Layered m :=
  measureSites L axes (List.finRange 9)

/-- The full reconstruction word lifts unchanged when its data, flag,
scratch and report wires retain their roles in a wider history. -/
theorem reconstructionCircuit_place {m n : ℕ} (e : Fin m ↪ Fin n) (A : LabelLayout m) (B : LabelLayout n)
    (hData : ∀ i, e (A.rotation.data i) = B.rotation.data i)
    (hFlag : e A.rotation.control = B.rotation.control) (hScratch : e A.rotation.scratch = B.rotation.scratch)
    (hReport : ∀ i, e (A.report i) = B.report i) (axes : Fin 9 → Axis) :
    reconstructionCircuit B axes = Steane.embedCircuit e (reconstructionCircuit A axes) := by
  have hWord (w : List (Instr 9)) : B.rotation.circuit w = Steane.embedCircuit e (A.rotation.circuit w) := by
    have hIdentity : Steane.embedInstr (Function.Embedding.refl (Fin 9)) = id := by
      funext g
      cases g <;> rfl
    have h := A.rotation.circuit_place B.rotation (Function.Embedding.refl _) e
      (fun i => (hData i).symm) hFlag.symm hScratch.symm w
    simpa only [hIdentity,List.map_id_fun,id] using h
  have hFlip : NativePauliTag.bitFlipWord B.rotation.control =
      Steane.embedCircuit e (NativePauliTag.bitFlipWord A.rotation.control) := by
    change [[Instr.x B.rotation.control]] = [[Instr.x (e A.rotation.control)]]
    rw [hFlag]
  have hSite (i : Fin 9) : siteInstrument B i (axes i) = Steane.embedCircuit e (siteInstrument A i (axes i)) := by
    have hRotate : siteRotation B.rotation i (axes i) = Steane.embedCircuit e (siteRotation A.rotation i (axes i)) := by
      simp only [siteRotation,conditionalRotation,hWord,hFlip,native_embedCircuit_append]
    have hCopy : copySite B i = Steane.embedCircuit e (copySite A i) := by
      simp only [copySite,Steane.embedCircuit,List.map_cons,List.map_nil,Steane.embedInstr,hData,hReport]
    simp only [siteInstrument,hRotate,hCopy,inverseNativeCircuit_embed,native_embedCircuit_append]
  unfold reconstructionCircuit
  induction List.finRange 9 with
  | nil => rfl
  | cons i sites ih =>
    simp only [measureSites,ih,hSite,native_embedCircuit_append]

theorem reconstructionCircuit_valid {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) :
    ∀ l ∈ reconstructionCircuit L axes, LayerOk l := by
  unfold reconstructionCircuit
  generalize List.finRange 9 = sites
  induction sites with
  | nil => simp [measureSites]
  | cons i sites ih =>
    intro l h
    simp only [measureSites, siteInstrument, List.mem_append] at h
    rcases h with h | ((h | h) | h)
    · exact ih l h
    · exact siteRotation_valid _ _ _ _ h
    · have he : l = [.cnot (L.rotation.data i) (L.report i) (L.reportOffData i i).symm] := by
        simpa [copySite] using h
      subst l
      exact singletonLayers_layerOk [[.cnot (L.rotation.data i) (L.report i) (L.reportOffData i i).symm]] _
        (by simp [singletonLayers])
    · exact inverseNativeCircuit_layerOk _ _ h

theorem reconstructionCircuit_size_le {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis) :
    numInstr (reconstructionCircuit L axes) ≤ 48753 := by
  have hApp (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hSite (i : Fin 9) : numInstr (siteInstrument L i (axes i)) ≤ 5417 := by
    have h := siteRotation_size_le L.rotation i (axes i)
    have hInv := inverseNativeCircuit_numInstr_le (siteRotation L.rotation i (axes i))
    have hCopy : numInstr (copySite L i) = 1 := rfl
    simp only [siteInstrument, hApp, hCopy]
    omega
  have hSites (sites : List (Fin 9)) : numInstr (measureSites L axes sites) ≤ 5417 * sites.length := by
    induction sites with
    | nil => simp [measureSites, numInstr]
    | cons i sites h =>
      simp only [measureSites, hApp, List.length_cons]
      have hi := hSite i
      omega
  exact (hSites _).trans (by decide)

/-- Computing and retaining a fresh label produces the exact nine local
projectors on the input slice with all report bits zero. -/
theorem reconstructionCircuit_slice {m : ℕ} (L : LabelLayout m) (axes : Fin 9 → Axis)
    (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hReport : ∀ j x, x (L.report j) = true → ψ x = 0) (v : Qubits 9) :
    reportSlice L v (runLayered (reconstructionCircuit L axes) ψ) =
      applySiteEffects L.rotation axes v (reportSlice L (fun _ => false) ψ) (List.finRange 9) := by
  rw [reconstructionCircuit, measureSites_slice _ _ _ (List.nodup_finRange _) _ hScratch hReport]
  have h : clearSites (List.finRange 9) v = fun _ => false := by
    funext i
    simp [clearSites]
  rw [h]

end QSampVerif.HNTest.NativeLabel
