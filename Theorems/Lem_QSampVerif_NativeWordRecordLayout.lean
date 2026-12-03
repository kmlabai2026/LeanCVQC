import Theorems.Lem_QSampVerif_NativeRetainedDefectDispatch

set_option autoImplicit false

namespace QSampVerif.NativeWordDispatch

open QAlgorithms NativeLiteralMatch

/-- All words in a table can share one immutable binary record and the
same clean workspace. Their data registers are disjoint from both. -/
structure RecordLayout (n m len : ℕ) where
  data : Fin n ↪ Fin m
  record : Fin len ↪ Fin m
  scratch : Fin (len + 5) ↪ Fin m
  recordOff : ∀ i, record i ∉ Set.range data
  scratchOff : ∀ i, scratch i ∉ Set.range data
  recordScratch : ∀ i k, record i ≠ scratch k

private def RecordLayout.pattern {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len) :
    List (Fin m × Bool) :=
  List.ofFn (fun j => (L.record j, s j))

private theorem RecordLayout.pattern_mem {n m len : ℕ} (L : RecordLayout n m len)
    (s : Qubits len) (t : Fin m × Bool) (h : t ∈ L.pattern s) :
    ∃ j : Fin len, L.record j = t.1 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨i, rfl⟩

private def reserved (len : ℕ) (i : Fin 3) : Fin (len + 5) :=
  Fin.castLE (by omega) i

private theorem reserved_injective (len : ℕ) : Function.Injective (reserved len) := fun _ _ h =>
  Fin.ext (congrArg (fun j : Fin (len + 5) => j.val) h)

private def RecordLayout.flag {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len) :
    Fin (((L.pattern s) ++ [(L.scratch (reserved len 2), true)]).length + 1) ↪ Fin m where
  toFun j := L.scratch ⟨j.val + 3, by
    have hj := j.isLt
    simp [RecordLayout.pattern] at hj
    omega⟩
  inj' := by
    intro a b e
    apply Fin.ext
    have he := congrArg (fun i : Fin (len + 5) => i.val) (L.scratch.injective e)
    change a.val + 3 = b.val + 3 at he
    omega

private theorem RecordLayout.flag_ne_initial {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len)
    (j : Fin (((L.pattern s) ++ [(L.scratch (reserved len 2), true)]).length + 1)) (i : Fin (len + 5)) (h : i.val < 3) :
    L.flag s j ≠ L.scratch i := by
  intro e
  have he := congrArg (fun k : Fin (len + 5) => k.val) (L.scratch.injective e)
  change j.val + 3 = i.val at he
  omega

def RecordLayout.caseLayout {n m len : ℕ} (L : RecordLayout n m len) (s : Qubits len) :
    NativeLiteralMatch.Layout m where
  pattern := L.pattern s
  target := L.scratch (reserved len 2)
  zero := L.scratch (reserved len 0)
  borrow := L.scratch (reserved len 1)
  flags := L.flag s
  zero_ne_borrow := L.scratch.injective.ne ((reserved_injective len).ne (by decide))
  flags_ne_zero j := L.flag_ne_initial s j (reserved len 0) (show 0 < 3 by decide)
  flags_ne_borrow j := L.flag_ne_initial s j (reserved len 1) (show 1 < 3 by decide)
  data_ne_zero t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i (reserved len 0)
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne ((reserved_injective len).ne (by decide))
  data_ne_borrow t ht := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i (reserved len 1)
    · rcases List.mem_singleton.mp h with rfl
      exact L.scratch.injective.ne ((reserved_injective len).ne (by decide))
  data_ne_flags t ht j := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨i, hi⟩ := L.pattern_mem s t h
      rw [← hi]
      exact L.recordScratch i _
    · rcases List.mem_singleton.mp h with rfl
      exact (L.flag_ne_initial s j (reserved len 2) (show 2 < 3 by decide)).symm
  pattern_ne_target t ht := by
    obtain ⟨i, hi⟩ := L.pattern_mem s t ht
    rw [← hi]
    exact L.recordScratch i (reserved len 2)

def RecordLayout.dispatch {A : Type*} {n m len : ℕ} (L : RecordLayout n m len) (code : A → Qubits len) :
    NativeWordDispatch.Layout A n m where
  data := L.data
  branch a := L.caseLayout (code a)
  targetOff _ := L.scratchOff (reserved len 2)
  zeroOff _ := L.scratchOff (reserved len 0)
  flagsOff _ _ := L.scratchOff _
  patternOff s t ht := by
    obtain ⟨i, hi⟩ := L.pattern_mem (code s) t ht
    rw [← hi]
    exact L.recordOff i

/-- All cases share the same clean comparison and synthesis wires. -/
def RecordLayout.dirtySpace {n m len : ℕ} (L : RecordLayout n m len) (x : Qubits m) : Prop :=
  (x (L.scratch (reserved len 0)) = true ∨ ∃ j : Fin (len + 2), x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch (reserved len 2)) = true

theorem RecordLayout.dirtySpace_case {n m len : ℕ} (L : RecordLayout n m len)
    (s : Qubits len) (x : Qubits m) :
    L.dirtySpace x ↔ dirty (L.caseLayout s) x ∨ x (L.caseLayout s).target = true := by
  have hLen : (((L.pattern s) ++ [(L.scratch (reserved len 2), true)]).length + 1) = len + 2 := by
    simp [RecordLayout.pattern]
  have hFlags : (∃ j : Fin (len + 2), x (L.scratch ⟨j.val + 3, by omega⟩) = true) ↔
      ∃ j, x (L.flag s j) = true := by
    constructor
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen.symm, ?_⟩
      exact h
    · rintro ⟨j, h⟩
      refine ⟨j.cast hLen, ?_⟩
      exact h
  change ((x (L.scratch (reserved len 0)) = true ∨ ∃ j : Fin (len + 2), x (L.scratch ⟨j.val + 3, by omega⟩) = true) ∨
    x (L.scratch (reserved len 2)) = true) ↔
      (x (L.scratch (reserved len 0)) = true ∨ ∃ j, x (L.flag s j) = true) ∨ x (L.scratch (reserved len 2)) = true
  rw [hFlags]

theorem RecordLayout.caseLayout_pattern_length {n m len : ℕ} (L : RecordLayout n m len)
    (code : Qubits len) : (L.caseLayout code).pattern.length = len := by
  simp [RecordLayout.caseLayout, RecordLayout.pattern]

theorem RecordLayout.caseLayout_match {n m len : ℕ} (L : RecordLayout n m len) (code : Qubits len) (x : Qubits m) :
    patternMatches (L.caseLayout code) x = true ↔ x ∘ L.record = code := by
  change (L.pattern code).all (fun t => x t.1 == t.2) = true ↔ _
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    funext j
    exact h (L.record j, code j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact congrFun h j

end QSampVerif.NativeWordDispatch
