import Theorems.Lem_QSampVerif_HNNativeControlledDefectFlag
import Theorems.Lem_QSampVerif_NativeLiteralMatch
import Theorems.Lem_QSampVerif_TicketIntervals

set_option autoImplicit false

namespace QSampVerif.NativeWordDispatch

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch

/-- Every branch reads literal control data outside the shared target
register. The scratch space is restored before the next dispatched gate. -/
structure Layout (A : Type*) (n m : ℕ) where
  data : Fin n ↪ Fin m
  branch : A → NativeLiteralMatch.Layout m
  targetOff : ∀ a, (branch a).target ∉ Set.range data
  zeroOff : ∀ a, (branch a).zero ∉ Set.range data
  flagsOff : ∀ a j, (branch a).flags j ∉ Set.range data
  patternOff : ∀ a t, t ∈ (branch a).pattern → t.1 ∉ Set.range data

private theorem embed_support_off {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n)
    (i : Fin m) (hi : i ∉ Set.range e) : i ∉ (Steane.embedInstr e g).support := by
  rw [show (Steane.embedInstr e g).support = g.support.map e by
    cases g <;> simp [Steane.embedInstr, Instr.support]]
  intro hi'
  obtain ⟨j, _, h⟩ := Finset.mem_map.mp hi'
  exact hi ⟨j, h⟩

private def matchedWord {A : Type*} {n m : ℕ}
    (L : Layout A n m) (a : A) (word : List (Instr n)) : List (MatchedInstruction m) :=
  word.map fun g =>
    { layout := L.branch a
      gate := Steane.embedInstr L.data g
      targetFree := embed_support_off _ _ _ (L.targetOff a)
      zeroFree := embed_support_off _ _ _ (L.zeroOff a)
      flagsFree := fun j => embed_support_off _ _ _ (L.flagsOff a j)
      patternFree := fun t ht => embed_support_off _ _ _ (L.patternOff a t ht) }

private def table {A : Type*} {n m : ℕ}
    (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) : List (MatchedInstruction m) :=
  cases.flatMap fun a => matchedWord L a (words a)

/-- A finite list of possible instructions is looked up on immutable
quantum record wires, using a single shared data register. -/
def circuit {A : Type*} {n m : ℕ}
    (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) : Layered m :=
  tableCircuit (table L cases words)

private theorem selectedGates_matchedWord {A : Type*} {n m : ℕ}
    (L : Layout A n m) (a : A) (word : List (Instr n)) (x : Qubits m) :
    selectedGates (matchedWord L a word) x =
      if patternMatches (L.branch a) x then word.map (Steane.embedInstr L.data) else [] := by
  induction word with
  | nil => simp [selectedGates, matchedWord]
  | cons g gs ih =>
    by_cases h : patternMatches (L.branch a) x <;>
      simp [selectedGates, matchedWord, h] at ih ⊢

private theorem selectedGates_append {m : ℕ} (s t : List (MatchedInstruction m)) (x : Qubits m) :
    selectedGates (s ++ t) x = selectedGates s x ++ selectedGates t x := by
  simp [selectedGates]

private theorem selectedGates_table {A : Type*} [DecidableEq A] {n m : ℕ}
    (L : Layout A n m) (cases : List A) (hDistinct : cases.Nodup)
    (words : A → List (Instr n)) (x : Qubits m) (selected : Option A)
    (hMatch : ∀ a ∈ cases, patternMatches (L.branch a) x = decide (selected = some a)) :
    selectedGates (table L cases words) x =
      selected.elim [] (fun a => if a ∈ cases then (words a).map (Steane.embedInstr L.data) else []) := by
  induction cases with
  | nil => cases selected <;> simp [selectedGates, table]
  | cons k ks ih =>
    obtain ⟨hNot, hNodup⟩ := List.nodup_cons.mp hDistinct
    have hHead := hMatch k List.mem_cons_self
    have hTail := ih hNodup (fun a ha => hMatch a (List.mem_cons_of_mem _ ha))
    change selectedGates (matchedWord L k (words k) ++ table L ks words) x = _
    rw [selectedGates_append, selectedGates_matchedWord, hHead, hTail]
    cases selected with
    | none => rfl
    | some a =>
      by_cases h : a = k
      · subst a
        simp [hNot]
      · simp [h, List.mem_cons]

/-- The native table acts coherently as the unique selected word on the
current record fiber, or as identity for a disabled record. -/
theorem circuit_apply {A : Type*} [DecidableEq A] {n m : ℕ}
    (L : Layout A n m) (cases : List A) (hDistinct : cases.Nodup) (words : A → List (Instr n))
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ cases, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : Option A) (hMatch : ∀ a ∈ cases, patternMatches (L.branch a) x = decide (selected = some a)) :
    runLayered (circuit L cases words) ψ x =
      match selected with
      | none => ψ x
      | some a => if a ∈ cases then runLayer ((words a).map (Steane.embedInstr L.data)) ψ x else ψ x := by
  have mem (g : MatchedInstruction m) (hg : g ∈ table L cases words) :
      ∃ a ∈ cases, ∃ j ∈ words a, g.layout = L.branch a ∧ g.gate = Steane.embedInstr L.data j := by
    obtain ⟨a, ha, hWord⟩ := List.mem_flatMap.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hWord
    exact ⟨a, ha, j, hj, rfl, rfl⟩
  have hSpace' : ∀ g ∈ table L cases words, ∀ y, dirtySpace y ↔ dirty g.layout y ∨ y g.layout.target = true := by
    intro g hg y
    obtain ⟨a, ha, _, _, hSame, _⟩ := mem g hg
    rw [hSame]
    exact hSpace a ha y
  have hData : ∀ a ∈ table L cases words, ∀ b ∈ table L cases words,
      ∀ t ∈ a.layout.pattern, t.1 ∉ b.gate.support := by
    intro a ha b hb t ht
    obtain ⟨i, _, _, _, hA, _⟩ := mem a ha
    obtain ⟨_, _, g, _, _, hB⟩ := mem b hb
    rw [hA] at ht
    rw [hB]
    exact embed_support_off _ g t.1 (L.patternOff i t ht)
  rw [circuit, run_tableCircuit _ dirtySpace hSpace' hData ψ hψ x hx, selectedGates_table L cases hDistinct words x selected hMatch]
  cases selected with
  | none => rfl
  | some a => by_cases ha : a ∈ cases <;> simp [ha, runLayer]

/-- A compiled dispatch restores its shared clean workspace and cannot
produce amplitude outside an incoming spectator fiber, regardless of
the values on its literal control inputs. -/
theorem circuit_support {A : Type*} {n m : ℕ}
    (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ cases, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hInit : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) :
    (dirtySpace x ∨ ∀ y, ψ (Steane.replaceBits L.data x y) = 0) → runLayered (circuit L cases words) ψ x = 0 := by
  have hMem (g : MatchedInstruction m) (hg : g ∈ table L cases words) :
      ∃ a ∈ cases, ∃ j ∈ words a, g.layout = L.branch a ∧ g.gate = Steane.embedInstr L.data j := by
    obtain ⟨a,ha,hWord⟩ := List.mem_flatMap.mp hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hWord
    exact ⟨a,ha,j,hj,rfl,rfl⟩
  have hShared (g : MatchedInstruction m) (hg : g ∈ table L cases words) (y : Qubits m) :
      dirtySpace y ↔ dirty g.layout y ∨ y g.layout.target = true := by
    obtain ⟨a,ha,_,_,hLayout,_⟩ := hMem g hg
    rw [hLayout]
    exact hSpace a ha y
  intro hZero
  by_cases hd : dirtySpace x
  · exact tableCircuit_clean _ dirtySpace hShared ψ hInit x hd
  · have hInput := hZero.resolve_left hd
    have hData (a) (ha : a ∈ table L cases words) (b) (hb : b ∈ table L cases words)
        (t : Fin m × Bool) (ht : t ∈ a.layout.pattern) : t.1 ∉ b.gate.support := by
      obtain ⟨i,_,_,_,hA,_⟩ := hMem a ha
      obtain ⟨_,_,g,_,_,hB⟩ := hMem b hb
      rw [hA] at ht
      rw [hB]
      exact embed_support_off _ g t.1 (L.patternOff i t ht)
    have hSelected (slots : List A) : selectedGates (table L slots words) x =
        (slots.flatMap fun a => if patternMatches (L.branch a) x then words a else []).map (Steane.embedInstr L.data) := by
      induction slots with
      | nil => rfl
      | cons a slots ih =>
        change selectedGates (matchedWord L a (words a) ++ table L slots words) x = _
        rw [selectedGates_append,selectedGates_matchedWord,ih]
        cases h : patternMatches (L.branch a) x <;> simp [h]
    rw [circuit,run_tableCircuit _ dirtySpace hShared hData ψ hInit x hd,hSelected]
    change runLayered (Steane.embedCircuit L.data
      [(cases.flatMap fun a => if patternMatches (L.branch a) x then words a else [])]) ψ x = _
    rw [Steane.runEmbedded_apply,funext hInput,Steane.runLayered_zero]

theorem circuit_valid {A : Type*} {n m : ℕ} (L : Layout A n m) (cases : List A) (words : A → List (Instr n)) :
    ∀ l ∈ circuit L cases words, LayerOk l := tableCircuit_valid _

theorem circuit_numInstr_le {A : Type*} {n m : ℕ} (L : Layout A n m) (cases : List A)
    (words : A → List (Instr n)) (wordBound recordBound : ℕ)
    (hWord : ∀ a ∈ cases, (words a).length ≤ wordBound)
    (hRecord : ∀ a ∈ cases, (L.branch a).pattern.length ≤ recordBound) :
    numInstr (circuit L cases words) ≤
      (cases.length * wordBound) * (2 * (2 + 35 * (126 * (recordBound + 1) + 92)) + 75) := by
  have hTableRecord (g : MatchedInstruction m) (h : g ∈ table L cases words) :
      g.layout.pattern.length ≤ recordBound := by
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
    exact hRecord a ha
  have hSize : (table L cases words).length ≤ cases.length * wordBound := by
    clear hTableRecord hRecord recordBound
    induction cases with
    | nil => simp [table]
    | cons a rest ih =>
      change (matchedWord L a (words a) ++ table L rest words).length ≤ (rest.length + 1) * wordBound
      rw [List.length_append, Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * wordBound) wordBound]
      exact Nat.add_le_add (by simpa only [matchedWord, List.length_map] using hWord a List.mem_cons_self)
        (ih fun q hq => hWord q (List.mem_cons_of_mem _ hq))
  exact (tableCircuit_numInstr_le _ recordBound hTableRecord).trans (Nat.mul_le_mul_right _ hSize)

end QSampVerif.NativeWordDispatch
namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeLiteralMatch

/-- The question axes and decrypted answer determine the physical complete
G/B experiment. Both can be read from a computed private prefix record. -/
abbrev DefectSetting := (Fin 9 → Axis) × Qubits 9

private def defectDispatchWord (n : ℕ) (s : DefectSetting) : List (Instr (regularTagWidth n)) :=
  (defectCircuit (retainedDefectLayout n s.2) s.1).flatten

/-- Runtime selection of a complete retained G/B experiment from immutable
private axes, answer and activation controls. -/
def defectDispatchCircuit {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (settings : List DefectSetting) : Layered m :=
  NativeWordDispatch.circuit L settings (defectDispatchWord n)

theorem defectDispatchCircuit_valid {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) (settings : List DefectSetting) :
    ∀ l ∈ defectDispatchCircuit L settings, LayerOk l :=
  NativeWordDispatch.circuit_valid _ _ _

private theorem defectDispatch_embed_flatten {p m : ℕ} (e : Fin p ↪ Fin m) (c : Layered p) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit, List.flatten_cons, List.map_append]

theorem defectDispatchCircuit_apply {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : Option DefectSetting) (hPresent : ∀ a, selected = some a → a ∈ settings)
    (hMatch : ∀ a ∈ settings, patternMatches (L.branch a) x = decide (selected = some a)) :
    runLayered (defectDispatchCircuit L settings) ψ x =
      match selected with
      | none => ψ x
      | some a => runLayered (Steane.embedCircuit L.data (defectCircuit (retainedDefectLayout n a.2) a.1)) ψ x := by
  rw [defectDispatchCircuit, NativeWordDispatch.circuit_apply L settings hDistinct (defectDispatchWord n) dirtySpace
    hSpace ψ hψ x hx selected hMatch]
  cases selected with
  | none => rfl
  | some a =>
    simp only
    rw [if_pos (hPresent a rfl), runLayered_eq_runLayer_flatten, defectDispatch_embed_flatten]
    rfl

private theorem defectDispatch_match_data_update {A : Type*} {n m : ℕ}
    (L : NativeWordDispatch.Layout A n m) (a : A) (x : Qubits m) (j : Fin n) (b : Bool) :
    patternMatches (L.branch a) (Function.update x (L.data j) b) = patternMatches (L.branch a) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true]
  have hKeep (w : Fin m × Bool) (hw : w ∈ (L.branch a).pattern) :
      Function.update x (L.data j) b w.1 = x w.1 :=
    Function.update_of_ne (fun he => L.patternOff a w hw ⟨j, he.symm⟩) b x
  constructor <;> intro h w hw <;> simpa only [hKeep w hw] using h w hw

private theorem defectDispatch_space_data_update {A : Type*} {n m : ℕ}
    (L : NativeWordDispatch.Layout A n m) (settings : List A) (a : A) (ha : a ∈ settings)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (x : Qubits m) (j : Fin n) (b : Bool) :
    dirtySpace (Function.update x (L.data j) b) ↔ dirtySpace x := by
  rw [hSpace a ha, hSpace a ha]
  have ht : (L.branch a).target ≠ L.data j := fun h => L.targetOff a ⟨j, h.symm⟩
  have hz : (L.branch a).zero ≠ L.data j := fun h => L.zeroOff a ⟨j, h.symm⟩
  have hf (k : Fin (((L.branch a).pattern ++ [((L.branch a).target, true)]).length + 1)) :
      (L.branch a).flags k ≠ L.data j := fun h => L.flagsOff a k ⟨j, h.symm⟩
  simp only [dirty, Function.update_of_ne ht, Function.update_of_ne hz, Function.update_of_ne (hf _)]

/-- On a fixed control fiber, a selected decoded answer performs both
Kraus projections. A disabled round never writes the fresh outcome. -/
theorem defectDispatchCircuit_slice {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup) (hSettings : settings ≠ [])
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : Option DefectSetting) (hPresent : ∀ a, selected = some a → a ∈ settings)
    (hMatch : ∀ a ∈ settings, patternMatches (L.branch a) x = decide (selected = some a))
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits L.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ L.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits L.data x z)
    runLayered (defectDispatchCircuit L settings) ψ (Function.update x (L.data flag) b) =
      match selected with
      | none => if b then 0 else φ (Function.update y flag false)
      | some s =>
        let good := applySiteEffects (retainedDefectLayout n s.2).rotation s.1 s.2 φ (List.finRange 9)
        (if b then good else φ - good) (Function.update y flag false) := by
  let flag := retainedDefectWire n
  let y := x ∘ L.data
  let z := Function.update x (L.data flag) b
  let φ : QState (regularTagWidth n) := fun a => ψ (Steane.replaceBits L.data x a)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil settings hSettings
  have hSafe : ¬dirtySpace z :=
    fun h => hx ((defectDispatch_space_data_update L settings a ha dirtySpace hSpace x flag b).mp h)
  have hMatchZ (s : DefectSetting) (hs : s ∈ settings) :
      patternMatches (L.branch s) z = decide (selected = some s) :=
    (defectDispatch_match_data_update L s x flag b).trans (hMatch s hs)
  have hRead : z ∘ L.data = Function.update y flag b := by
    funext j
    by_cases h : j = flag
    · subst j
      exact (Function.update_self (L.data flag) b x).trans (Function.update_self flag b y).symm
    · exact (Function.update_of_ne (fun he => h (L.data.injective he)) b x).trans
        (Function.update_of_ne h b y).symm
  have hFiber : (fun a => ψ (Steane.replaceBits L.data z a)) = φ := by
    funext a
    apply congrArg ψ
    funext j
    by_cases h : j ∈ Set.range L.data
    · obtain ⟨i, rfl⟩ := h
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]
      exact Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x
  have hReplace : Steane.replaceBits L.data x (z ∘ L.data) = z := by
    funext j
    by_cases h : j ∈ Set.range L.data
    · obtain ⟨i, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ i
    · exact (Steane.replaceBits_outside _ _ _ _ h).trans
        (Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x).symm
  change runLayered (defectDispatchCircuit L settings) ψ z = _
  rw [defectDispatchCircuit_apply L settings hDistinct dirtySpace hSpace ψ hψ z hSafe selected hPresent hMatchZ]
  cases selected with
  | none =>
    simp only
    have hZ : ψ z = φ (Function.update y flag b) := by
      rw [← hRead]
      exact (congrArg ψ hReplace).symm
    rw [hZ]
    cases b
    · rfl
    · exact hClean (Function.update y flag true) _ (Function.update_self flag true y)
  | some s =>
    simp only
    rw [Steane.runEmbedded_apply, hFiber, hRead]
    exact retainedDefectCircuit_slice s.1 s.2 φ hClean b y

/-- The private case pattern reads the activation bit, the three-bit
code of each source axis, and the nine decoded preparation bits. -/
abbrev DefectRecordWire := Fin 1 ⊕ ((Fin 9 × Fin 3) ⊕ Fin 9)

def defectRecordIndex : Fin 37 ≃ DefectRecordWire :=
  let sub : Fin (9 * 3 + 9) ≃ (Fin 9 × Fin 3) ⊕ Fin 9 :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
  (finSumFinEquiv.symm : Fin (1 + (9 * 3 + 9)) ≃ Fin 1 ⊕ Fin (9 * 3 + 9)).trans
    (Equiv.sumCongr (Equiv.refl _) sub)

def defectRecordBit (s : DefectSetting) : DefectRecordWire → Bool
  | .inl _ => true
  | .inr (.inl (j, k)) => (s.1 j).val.testBit k.val
  | .inr (.inr j) => s.2 j

private theorem defectAxisCode_injective : Function.Injective (fun a : Axis => fun j : Fin 3 => a.val.testBit j.val) := by
  intro a b h
  have h₀ := congrFun h (0 : Fin 3)
  have h₁ := congrFun h (1 : Fin 3)
  have h₂ := congrFun h (2 : Fin 3)
  clear h
  revert h₀ h₁ h₂
  fin_cases a <;> fin_cases b <;> decide

theorem defectRecordBit_injective : Function.Injective defectRecordBit := by
  intro s t h
  apply Prod.ext
  · funext j
    apply defectAxisCode_injective
    funext k
    exact congrFun h (.inr (.inl (j, k)))
  · funext j
    exact congrFun h (.inr (.inr j))

structure DefectRecordLayout (n m : ℕ) where
  data : Fin (regularTagWidth n) ↪ Fin m
  record : DefectRecordWire ↪ Fin m
  scratch : Fin 42 ↪ Fin m
  recordOff : ∀ i, record i ∉ Set.range data
  scratchOff : ∀ i, scratch i ∉ Set.range data
  recordScratch : ∀ i k, record i ≠ scratch k

private def DefectRecordLayout.pattern {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting) :
    List (Fin m × Bool) :=
  List.ofFn (fun j => (L.record (defectRecordIndex j), defectRecordBit s (defectRecordIndex j)))

private theorem DefectRecordLayout.pattern_mem {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) (t : Fin m × Bool) (h : t ∈ L.pattern s) :
    ∃ j : DefectRecordWire, L.record j = t.1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨defectRecordIndex i, rfl⟩

private def DefectRecordLayout.flag {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting) :
    Fin (((L.pattern s) ++ [(L.scratch 2, true)]).length + 1) ↪ Fin m where
  toFun j := L.scratch ⟨j.val + 3, by
    have hj := j.isLt
    simp [DefectRecordLayout.pattern] at hj
    omega⟩
  inj' := by
    intro a b e
    apply Fin.ext
    have he := congrArg (fun i : Fin 42 => i.val) (L.scratch.injective e)
    change a.val + 3 = b.val + 3 at he
    omega

private theorem DefectRecordLayout.flag_ne_initial {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting)
    (j : Fin (((L.pattern s) ++ [(L.scratch 2, true)]).length + 1)) (i : Fin 42) (h : i.val < 3) :
    L.flag s j ≠ L.scratch i := by
  intro e
  have he := congrArg (fun k : Fin 42 => k.val) (L.scratch.injective e)
  change j.val + 3 = i.val at he
  omega

def DefectRecordLayout.caseLayout {n m : ℕ} (L : DefectRecordLayout n m) (s : DefectSetting) :
    NativeLiteralMatch.Layout m where
  pattern := L.pattern s
  target := L.scratch 2
  zero := L.scratch 0
  borrow := L.scratch 1
  flags := L.flag s
  zero_ne_borrow := L.scratch.injective.ne (by decide)
  flags_ne_zero j := L.flag_ne_initial s j 0 (by decide)
  flags_ne_borrow j := L.flag_ne_initial s j 1 (by decide)
  data_ne_zero t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i 0
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne (by decide)
  data_ne_borrow t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i 1
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne (by decide)
  data_ne_flags t ht j := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i _
    · rcases List.mem_singleton.mp h with rfl
      exact (L.flag_ne_initial s j 2 (by decide)).symm
  pattern_ne_target t ht := by
    obtain ⟨i, hi⟩ := L.pattern_mem s t ht
    rw [← hi]
    exact L.recordScratch i 2

def DefectRecordLayout.dispatchLayout {n m : ℕ} (L : DefectRecordLayout n m) :
    NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m where
  data := L.data
  branch := L.caseLayout
  targetOff _ := L.scratchOff 2
  zeroOff _ := L.scratchOff 0
  flagsOff _ _ := L.scratchOff _
  patternOff s t ht := by
    obtain ⟨i, hi⟩ := L.pattern_mem s t ht
    rw [← hi]
    exact L.recordOff i

theorem DefectRecordLayout.caseLayout_pattern_length {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) : (L.caseLayout s).pattern.length = 37 := List.length_ofFn


theorem DefectRecordLayout.matches_iff {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) (x : Qubits m) :
    patternMatches (L.caseLayout s) x = true ↔
      ∀ i, x (L.record i) = defectRecordBit s i := by
  change (L.pattern s).all (fun t => x t.1 == t.2) = true ↔ _
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h i
    let t := (L.record i, defectRecordBit s i)
    have ht : t ∈ L.pattern s := by
      apply List.mem_ofFn.mpr
      refine ⟨defectRecordIndex.symm i, ?_⟩
      rw [Equiv.apply_symm_apply]
    exact h t ht
  · intro h t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact h (defectRecordIndex i)

/-- The case table selects exactly the decoded axes and answer whenever the
physical activation bit is set. On inactive fibers every case is disabled. -/
theorem DefectRecordLayout.matches_selected {n m : ℕ} (L : DefectRecordLayout n m)
    (s decoded : DefectSetting) (x : Qubits m)
    (hDecoded : x (L.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.record (.inr i)) = defectRecordBit decoded (.inr i)) :
    patternMatches (L.caseLayout s) x =
      decide ((if x (L.record (.inl 0)) then some decoded else none) = some s) := by
  apply Bool.eq_iff_iff.mpr
  rw [L.matches_iff, decide_eq_true_eq]
  by_cases hActive : x (L.record (.inl 0)) = true
  · simp only [hActive, if_true, Option.some.injEq]
    constructor
    · intro h
      apply defectRecordBit_injective
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact (hDecoded hActive j).symm.trans (h (.inr j))
    · rintro rfl i
      cases i with
      | inl j =>
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact hActive
      | inr j => exact hDecoded hActive j
  · simp only [hActive, if_false, reduceCtorEq]
    exact ⟨fun h => hActive (h (.inl 0)), False.elim⟩

/-- The dispatcher keeps one common set of 39 clean comparison flags,
the clean synthesis wire, and the clean branch indicator. -/
def DefectRecordLayout.dirtySpace {n m : ℕ} (L : DefectRecordLayout n m) (x : Qubits m) : Prop :=
  (x (L.scratch 0) = true ∨ ∃ j : Fin 39, x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch 2) = true

theorem DefectRecordLayout.dirtySpace_case {n m : ℕ} (L : DefectRecordLayout n m)
    (s : DefectSetting) (x : Qubits m) :
    L.dirtySpace x ↔ dirty (L.caseLayout s) x ∨ x (L.caseLayout s).target = true := by
  have hLen : (((L.pattern s) ++ [(L.scratch 2, true)]).length + 1) = 39 := by
    simp [DefectRecordLayout.pattern]
  have hFlags : (∃ j : Fin 39, x (L.scratch ⟨j.val + 3, by omega⟩) = true) ↔
      ∃ j, x (L.flag s j) = true := by
    constructor
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen.symm, ?_⟩
      exact h
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen, ?_⟩
      exact h
  change ((x (L.scratch 0) = true ∨ ∃ j : Fin 39, x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch 2) = true) ↔
      (x (L.scratch 0) = true ∨ ∃ j, x (L.flag s j) = true) ∨ x (L.scratch 2) = true
  rw [hFlags]

def DefectRecordLayout.circuit {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) : Layered m :=
  defectDispatchCircuit L.dispatchLayout settings

theorem DefectRecordLayout.circuit_valid {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) : ∀ l ∈ L.circuit settings, LayerOk l :=
  defectDispatchCircuit_valid _ _

theorem DefectRecordLayout.circuit_occupied {n m : ℕ} (D : DefectRecordLayout n m)
    (settings : List DefectSetting) (ψ : QState m) (hClean : ∀ x, D.dirtySpace x → ψ x = 0)
    (y : Qubits m) (hy : runLayered (D.circuit settings) ψ y ≠ 0) :
    ∃ z : Qubits (regularTagWidth n), ψ (Steane.replaceBits D.data y z) ≠ 0 := by
  by_contra h
  push Not at h
  exact hy (NativeWordDispatch.circuit_support D.dispatchLayout settings (defectDispatchWord n) D.dirtySpace
    (fun s _ x => D.dirtySpace_case s x) ψ hClean y (Or.inr h))

/-- The literal private record controls the actual G/B instrument. On a
live, active branch the question axes and answer are decoded before this
circuit. Its measurement flag contains the complete binary outcome. -/
theorem DefectRecordLayout.circuit_slice {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, L.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬L.dirtySpace x)
    (hDecoded : x (L.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.record (.inr i)) = defectRecordBit decoded (.inr i))
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits L.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ L.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits L.data x z)
    runLayered (L.circuit settings) ψ (Function.update x (L.data flag) b) =
      if x (L.record (.inl 0)) then
        let good := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 φ (List.finRange 9)
        (if b then good else φ - good) (Function.update y flag false)
      else if b then 0 else φ (Function.update y flag false) := by
  have hPresent : settings ≠ [] := by
    intro he
    rw [he] at hDecodedMember
    exact List.not_mem_nil hDecodedMember
  by_cases hActive : x (L.record (.inl 0)) = true
  · have hIn (s : DefectSetting) (h : some decoded = some s) : s ∈ settings :=
      (Option.some.inj h) ▸ hDecodedMember
    have hMatch (s : DefectSetting) (_ : s ∈ settings) :
        patternMatches (L.dispatchLayout.branch s) x = decide (some decoded = some s) := by
      change patternMatches (L.caseLayout s) x = _
      simpa only [hActive, if_true] using L.matches_selected s decoded x hDecoded
    have hs := defectDispatchCircuit_slice L.dispatchLayout settings hDistinct hPresent L.dirtySpace
      (fun s _ y => L.dirtySpace_case s y) ψ hψ x hx (some decoded) hIn hMatch hClean b
    simpa only [hActive, if_true, DefectRecordLayout.circuit, DefectRecordLayout.dispatchLayout] using hs
  · have hIn (s : DefectSetting) (h : none = some s) : s ∈ settings := by contradiction
    have hMatch (s : DefectSetting) (_ : s ∈ settings) :
        patternMatches (L.dispatchLayout.branch s) x = decide (none = some s) := by
      change patternMatches (L.caseLayout s) x = _
      simpa only [hActive, Bool.false_eq_true, if_false] using L.matches_selected s decoded x hDecoded
    have hs := defectDispatchCircuit_slice L.dispatchLayout settings hDistinct hPresent L.dirtySpace
      (fun s _ y => L.dirtySpace_case s y) ψ hψ x hx none hIn hMatch hClean b
    simpa only [hActive, Bool.false_eq_true, if_false, DefectRecordLayout.circuit, DefectRecordLayout.dispatchLayout] using hs

/-- The decoded record has 37 bits and at most a fixed number of gates per
possible case, independently of the prover's private memory width. -/
theorem DefectRecordLayout.circuit_numInstr_le {n m : ℕ} (L : DefectRecordLayout n m)
    (settings : List DefectSetting) :
    numInstr (L.circuit settings) ≤ settings.length * 96066 * (2 * (2 + 35 * (126 * 38 + 92)) + 75) := by
  change numInstr (NativeWordDispatch.circuit L.dispatchLayout settings (defectDispatchWord n)) ≤ _
  apply NativeWordDispatch.circuit_numInstr_le _ _ _ 96066 37
  · intro s _
    simpa only [defectDispatchWord, numInstr, List.length_flatten] using retainedDefectCircuit_numInstr_le n s.1 s.2
  · intro s _
    change (L.pattern s).length ≤ 37
    simp [DefectRecordLayout.pattern]

/-- The concrete list of settings uses mixed-radix indices. No choice
operator is needed to generate gate words for the supported settings. -/
def defectSettingIndex : DefectSetting ≃ Fin (5 ^ 9 * 2 ^ 9) :=
  (Equiv.prodCongr (finFunctionFinEquiv : (Fin 9 → Fin 5) ≃ Fin (5 ^ 9)) (ticketEquiv 9)).trans finProdFinEquiv

def defectDispatchSettings : List DefectSetting :=
  (List.finRange (5 ^ 9 * 2 ^ 9)).map defectSettingIndex.symm

theorem defectDispatchSettings_nodup : defectDispatchSettings.Nodup :=
  (List.nodup_finRange _).map defectSettingIndex.symm.injective

theorem defectDispatchSettings_complete (s : DefectSetting) : s ∈ defectDispatchSettings :=
  List.mem_map.mpr ⟨defectSettingIndex s, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

theorem defectDispatchSettings_length : defectDispatchSettings.length = 5 ^ 9 * 2 ^ 9 := by
  rw [defectDispatchSettings, List.length_map, List.length_finRange]

end QSampVerif.HNTest.NativeLabel
