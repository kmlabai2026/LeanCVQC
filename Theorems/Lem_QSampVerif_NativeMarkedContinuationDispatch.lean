import Theorems.Lem_QSampVerif_NativeMarkedChronological
import Theorems.Lem_QSampVerif_NativeWordRecordLayout
import Theorems.Lem_QSampVerif_HNNativeTwirlSubexponential

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag NativeLiteralMatch

/-- The continuation reads independently sampled fair bits and the
original requested axes, which may differ from the measured forced axes. -/
structure MarkedContinuationSetting where
  policy : SourceSubstitution SourceDefectFamily
  axes : Fin 9 → Axis
  tape : Qubits 19
  phase : Bool
  deriving DecidableEq

private def continuationPolicyEquiv : SourceSubstitution SourceDefectFamily ≃ Fin 3 ⊕ SourceDefectFamily where
  toFun
    | .ideal => .inl 0
    | .real => .inl 1
    | .abort => .inl 2
    | .paired f => .inr f
  invFun
    | .inl i => ![SourceSubstitution.ideal, .real, .abort] i
    | .inr f => .paired f
  left_inv p := by cases p <;> rfl
  right_inv p := by
    cases p with
    | inl i => fin_cases i <;> rfl
    | inr f => rfl

private def continuationSettingEquiv : MarkedContinuationSetting ≃
    (Fin 3 ⊕ SourceDefectFamily) × (Fin 9 → Axis) × Qubits 19 × Bool where
  toFun t := (continuationPolicyEquiv t.policy, t.axes, t.tape, t.phase)
  invFun t := ⟨continuationPolicyEquiv.symm t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := fun ⟨p, a, t, b⟩ => congrArg (fun p' => MarkedContinuationSetting.mk p' a t b)
    (continuationPolicyEquiv.symm_apply_apply p)
  right_inv := fun ⟨p, a, t, b⟩ => congrArg (fun p' => (p', a, t, b))
    (continuationPolicyEquiv.apply_symm_apply p)

private def continuationFamilyEquiv : SourceDefectFamily ≃ Fin 120 :=
  ((Equiv.prodCongr
    (((finSuccEquiv' (0 : Fin 20)).symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)
    (Equiv.refl (Fin 3))).trans finProdFinEquiv)

private def markedContinuationSettingIndex : MarkedContinuationSetting ≃ Fin (123 * 5^9 * 2^20) :=
  let policy := (Equiv.sumCongr (Equiv.refl (Fin 3)) continuationFamilyEquiv).trans finSumFinEquiv
  let tape := (Equiv.prodCongr (bitsEquivFin 19) finTwoEquiv.symm).trans finProdFinEquiv
  let request := (Equiv.prodCongr (finFunctionFinEquiv : (Fin 9 → Axis) ≃ Fin (5^9)) tape).trans finProdFinEquiv
  continuationSettingEquiv.trans ((Equiv.prodCongr policy request).trans finProdFinEquiv)

def markedContinuationSettings : List MarkedContinuationSetting :=
  (List.finRange (123 * 5^9 * 2^20)).map markedContinuationSettingIndex.symm

theorem markedContinuationSettings_nodup : markedContinuationSettings.Nodup :=
  (List.nodup_finRange _).map markedContinuationSettingIndex.symm.injective

theorem mem_markedContinuationSettings (t : MarkedContinuationSetting) : t ∈ markedContinuationSettings :=
  List.mem_map.mpr ⟨markedContinuationSettingIndex t, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

theorem markedContinuationSettings_length : markedContinuationSettings.length = 123 * 5^9 * 2^20 := by
  rw [markedContinuationSettings, List.length_map, List.length_finRange]

/-- Three dedicated policy codes and a disjoint block for the original
family-bank ordering. The latter retains both the sign and side. -/
def markedContinuationPolicyIndex : SourceSubstitution SourceDefectFamily → Fin (2^7)
  | .ideal => 0
  | .real => 1
  | .abort => 2
  | .paired f => ⟨3 + (sourceDefectFamilyIndex (some f)).val, by
      have := (sourceDefectFamilyIndex (some f)).isLt
      omega⟩

private theorem markedContinuationPolicyIndex_injective : Function.Injective markedContinuationPolicyIndex := by
  intro a b h
  have hVal := congrArg Fin.val h
  have hTwo : (2 : Fin (2^7)).val = 2 := rfl
  cases a <;> cases b <;> simp only [markedContinuationPolicyIndex, Fin.val_zero, Fin.val_one, hTwo] at hVal
  all_goals first | rfl | (exfalso; omega) | skip
  have hFamily := sourceDefectFamilyIndex.injective (Fin.ext (Nat.add_left_cancel hVal))
  exact congrArg SourceSubstitution.paired (Option.some.inj hFamily)

def markedContinuationPolicyCode (p : SourceSubstitution SourceDefectFamily) : Qubits 7 :=
  (bitsEquivFin 7).symm (markedContinuationPolicyIndex p)

def markedContinuationRecordIndex : (Fin 7 ⊕ (Fin 27 ⊕ (Fin 19 ⊕ Fin 1))) ≃ Fin 54 :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

private def MarkedContinuationSetting.field (t : MarkedContinuationSetting) : Fin 7 ⊕ (Fin 27 ⊕ (Fin 19 ⊕ Fin 1)) → Bool
  | .inl j => markedContinuationPolicyCode t.policy j
  | .inr (.inl j) => let (site, bit) := markedDefectAxisIndex.symm j; (t.axes site).val.testBit bit.val
  | .inr (.inr (.inl j)) => t.tape j
  | .inr (.inr (.inr _)) => t.phase

def MarkedContinuationSetting.record (t : MarkedContinuationSetting) : Qubits 54 :=
  t.field ∘ markedContinuationRecordIndex.symm

theorem MarkedContinuationSetting.record_read (t : MarkedContinuationSetting) (i : Fin 7 ⊕ (Fin 27 ⊕ (Fin 19 ⊕ Fin 1))) :
    t.record (markedContinuationRecordIndex i) = t.field i := by
  simp only [record, Function.comp_apply, Equiv.symm_apply_apply]

theorem MarkedContinuationSetting.record_asList (t : MarkedContinuationSetting) :
    List.ofFn t.record =
      List.ofFn (markedContinuationPolicyCode t.policy) ++ markedDefectAxesCode t.axes ++ List.ofFn t.tape ++ [t.phase] := by
  let fields := Fin.append (markedContinuationPolicyCode t.policy)
    (Fin.append (fun j : Fin 27 => let (site, bit) := markedDefectAxisIndex.symm j; (t.axes site).val.testBit bit.val)
      (Fin.append t.tape (fun _ : Fin 1 => t.phase)))
  have hFields : t.record = fields := by
    funext i
    refine Fin.addCases (motive := fun j : Fin (7 + 47) => t.record j = fields j) ?_ ?_ i
    · intro j
      have hIndex : Fin.castAdd 47 j = markedContinuationRecordIndex (.inl j) := rfl
      rw [hIndex, t.record_read, ← hIndex]
      simp [fields, Fin.append, field]
    · intro j
      refine Fin.addCases (motive := fun k : Fin (27 + 20) =>
        t.record (Fin.natAdd 7 k) = fields (Fin.natAdd 7 k)) ?_ ?_ j
      · intro k
        have hIndex : Fin.natAdd 7 (Fin.castAdd 20 k) = markedContinuationRecordIndex (.inr (.inl k)) := rfl
        rw [hIndex, t.record_read, ← hIndex]
        simp [fields, Fin.append, field]
      · intro k
        refine Fin.addCases (motive := fun l : Fin (19 + 1) =>
          t.record (Fin.natAdd 7 (Fin.natAdd 27 l)) = fields (Fin.natAdd 7 (Fin.natAdd 27 l))) ?_ ?_ k
        · intro l
          have hIndex : Fin.natAdd 7 (Fin.natAdd 27 (Fin.castAdd 1 l)) = markedContinuationRecordIndex (.inr (.inr (.inl l))) := rfl
          rw [hIndex, t.record_read, ← hIndex]
          simp [fields, Fin.append, field]
        · intro l
          have hIndex : Fin.natAdd 7 (Fin.natAdd 27 (Fin.natAdd 19 l)) = markedContinuationRecordIndex (.inr (.inr (.inr l))) := rfl
          rw [hIndex, t.record_read, ← hIndex]
          simp [fields, Fin.append, field]
  rw [hFields]
  change List.ofFn (n := 7 + (27 + (19 + 1))) fields = _
  simp only [fields, List.ofFn_fin_append, markedDefectAxesCode, List.append_assoc]
  rfl

theorem MarkedContinuationSetting.record_injective : Function.Injective MarkedContinuationSetting.record := by
  intro a b h
  have hField (i) : a.field i = b.field i := by
    rw [← a.record_read i, ← b.record_read i, h]
  have hPolicy : a.policy = b.policy := by
    apply markedContinuationPolicyIndex_injective
    apply (bitsEquivFin 7).symm.injective
    funext j
    exact hField (.inl j)
  have hAxes : a.axes = b.axes := by
    have hDefect : defectRecordBit (a.axes, fun _ => false) = defectRecordBit (b.axes, fun _ => false) := by
      funext i
      rcases i with _ | (⟨site, j⟩ | _)
      · rfl
      · have hAxis := hField (.inr (.inl (markedDefectAxisIndex (site, j))))
        simpa only [field, Equiv.symm_apply_apply, defectRecordBit] using hAxis
      · rfl
    exact congrArg Prod.fst (defectRecordBit_injective hDefect)
  have hTape : a.tape = b.tape := funext (fun j => hField (.inr (.inr (.inl j))))
  have hPhase : a.phase = b.phase := hField (.inr (.inr (.inr 0)))
  cases a
  cases b
  congr

def MarkedContinuationSetting.word (n : ℕ) (t : MarkedContinuationSetting) : Layered (regularTagWidth n) :=
  nativeMarkedContinuationWord n t.policy t.axes t.tape t.phase

private theorem memory_size_le (n : ℕ) (p : SourceSubstitution SourceDefectFamily)
    (w : Qubits 19) (phase : Bool) : numInstr (nativeMarkedMemoryWord n p w phase) ≤ 135 := by
  have hTwirl (i : Fin 19) (b : Bool) : numInstr (nativeTwirlOuterTapeWord n i b w) ≤ 133 :=
    nativeTwirlOuterWord_size _ _ _ _
  cases p with
  | real | abort => exact Nat.zero_le _
  | paired f =>
    unfold nativeMarkedMemoryWord
    cases h : f.1.1 with
    | none => simp [h, numInstr]
    | some j =>
      simpa only [h, Option.elim_some] using (hTwirl j f.1.2).trans (show 133 ≤ 135 by decide)
  | ideal =>
    change numInstr (nativeTwirlOuterTapeWord n 18 false w ++ _) ≤ _
    rw [show ∀ a b : Layered (regularTagWidth n), numInstr (a ++ b) = numInstr a + numInstr b from
      fun a b => by simp [numInstr]]
    cases phase
    · exact (Nat.add_le_add_right (hTwirl 18 false) 0).trans (by decide)
    · exact Nat.add_le_add_right (hTwirl 18 false) 2

theorem MarkedContinuationSetting.word_size_le (n : ℕ) (t : MarkedContinuationSetting) :
    numInstr (t.word n) ≤ 48888 := by
  unfold MarkedContinuationSetting.word nativeMarkedContinuationWord
  rw [show ∀ a b : Layered (regularTagWidth n), numInstr (a ++ b) = numInstr a + numInstr b from
    fun a b => by simp [numInstr]]
  change _ ≤ 135 + 48753
  apply Nat.add_le_add (memory_size_le _ _ _ _)
  split
  · exact reconstructionCircuit_size_le _ _
  · exact Nat.zero_le _

/-- The four continuation variants are selected from an immutable private
record. The full table has size independent of the prover memory width. -/
def markedContinuationDispatch {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m) : Layered m :=
  NativeWordDispatch.circuit L markedContinuationSettings (fun t => (t.word n).flatten)

theorem markedContinuationDispatch_valid {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m) :
    ∀ l ∈ markedContinuationDispatch L, LayerOk l := NativeWordDispatch.circuit_valid _ _ _

theorem markedContinuationDispatch_size_le {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m)
    (recordBound : ℕ) (hRecord : ∀ t, (L.branch t).pattern.length ≤ recordBound) :
    numInstr (markedContinuationDispatch L) ≤
      (123 * 5^9 * 2^20 * 48888) * (2 * (2 + 35 * (126 * (recordBound + 1) + 92)) + 75) := by
  unfold markedContinuationDispatch
  rw [← markedContinuationSettings_length]
  apply NativeWordDispatch.circuit_numInstr_le _ _ _ 48888 recordBound
  · intro t _
    simpa only [numInstr, List.length_flatten] using t.word_size_le n
  · exact fun t _ => hRecord t

private theorem flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit, List.flatten_cons, List.map_append]

/-- Projecting a coherent selected-continuation circuit onto its immutable
selector record is exactly running that branch's native continuation. -/
theorem markedContinuationDispatch_apply {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ t x, dirtySpace x ↔ dirty (L.branch t) x ∨ x (L.branch t).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : MarkedContinuationSetting)
    (hMatch : ∀ t, patternMatches (L.branch t) x = decide (selected = t)) :
    runLayered (markedContinuationDispatch L) ψ x =
      runLayered (Steane.embedCircuit L.data (selected.word n)) ψ x := by
  rw [markedContinuationDispatch, NativeWordDispatch.circuit_apply L _ markedContinuationSettings_nodup
    _ dirtySpace (fun t _ y => hSpace t y) ψ hψ x hx (some selected)]
  · simp only [mem_markedContinuationSettings, if_true, runLayered_eq_runLayer_flatten, flatten_embed]
  · exact fun t _ => by simpa only [Option.some.injEq] using hMatch t

abbrev MarkedContinuationLayout (n m : ℕ) := NativeWordDispatch.RecordLayout (regularTagWidth n) m 54

def MarkedContinuationLayout.circuit {n m : ℕ} (L : MarkedContinuationLayout n m) : Layered m :=
  markedContinuationDispatch (L.dispatch MarkedContinuationSetting.record)

theorem MarkedContinuationLayout.circuit_apply {n m : ℕ} (L : MarkedContinuationLayout n m)
    (ψ : QState m) (hψ : ∀ x, L.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬L.dirtySpace x)
    (selected : MarkedContinuationSetting) (hSelected : x ∘ L.record = selected.record) :
    runLayered L.circuit ψ x = runLayered (Steane.embedCircuit L.data (selected.word n)) ψ x := by
  apply markedContinuationDispatch_apply _ L.dirtySpace (fun t y => L.dirtySpace_case t.record y) ψ hψ x hx selected
  intro t
  apply Bool.eq_iff_iff.mpr
  change patternMatches (L.caseLayout t.record) x = true ↔ decide (selected = t) = true
  rw [L.caseLayout_match, hSelected, decide_eq_true_eq]
  exact MarkedContinuationSetting.record_injective.eq_iff

theorem MarkedContinuationLayout.circuit_valid {n m : ℕ} (L : MarkedContinuationLayout n m) :
    ∀ l ∈ L.circuit, LayerOk l := markedContinuationDispatch_valid _

theorem MarkedContinuationLayout.circuit_size_le {n m : ℕ} (L : MarkedContinuationLayout n m) :
    numInstr L.circuit ≤ (123 * 5^9 * 2^20 * 48888) * (2 * (2 + 35 * (126 * 55 + 92)) + 75) :=
  markedContinuationDispatch_size_le _ 54 (fun t => (L.caseLayout_pattern_length t.record).le)

/-- The chronological kept call followed by the actual selector on the
fresh private continuation record, at a fixed complete history fiber. -/
theorem MarkedKeepLayout.circuit_dispatch_fiber {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (hData : C.data = L.defect.data)
    (B : RoundStep n) (anchor : Fin 9) (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, L.defect.dirtySpace x → ψ x = 0)
    (hHistory : ∀ x, x L.history = true → ψ x = 0)
    (x : Qubits m) (hx : ¬L.defect.dirtySpace x) (hFresh : x L.history = false)
    (hDecoded : x (L.defect.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.defect.record (.inr i)) = defectRecordBit decoded (.inr i))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits L.defect.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (z : Qubits (regularTagWidth n))
    (hCont : ∀ y, C.dirtySpace y → runLayered (L.circuit B anchor settings []) ψ y = 0)
    (hContClean : ¬C.dirtySpace (Steane.replaceBits L.defect.data (L.reportedBasis x b) z))
    (hSelected : Steane.replaceBits L.defect.data (L.reportedBasis x b) z ∘ C.record = selected.record) :
    runLayered (L.circuit B anchor settings [] ++ C.circuit) ψ
      (Steane.replaceBits L.defect.data (L.reportedBasis x b) z) =
      runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x (L.defect.record (.inl 0))) b φ) z := by
  rw [show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append .., C.circuit_apply _ hCont _ hContClean selected hSelected, hData]
  have app : L.circuit B anchor settings [] ++ Steane.embedCircuit L.defect.data (selected.word n) =
      L.circuit B anchor settings (selected.word n) := by
    simp [MarkedKeepLayout.circuit, Steane.embedCircuit, List.append_assoc]
  rw [← (show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append ..), app]
  exact L.circuit_fiber B anchor settings hDistinct decoded hDecodedMember ψ hψ hHistory x hx hFresh hDecoded φ hInput b _ z

end QSampVerif.HNTest.NativeLabel
