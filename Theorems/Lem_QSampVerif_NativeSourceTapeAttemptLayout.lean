import Theorems.Lem_QSampVerif_NativeSourceTapeSlices

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open NativeTapeTemplate
open scoped Classical

/-- The local attempt uses the original two reply sizes, one label
row, one active selector, and the actual native formatter workspace. -/
def nativeSourceAttemptSlices (first second work : ℕ) : Fin 6 → ℕ := ![first,second,9,1,42,work]

abbrev nativeSourceAttemptTapeWidth (first second work : ℕ) :=
  Fintype.card (NativeSourceTapeCells (nativeSourceAttemptSlices first second work))

theorem nativeSourceAttemptTapeWidth_eq (first second work : ℕ) :
    nativeSourceAttemptTapeWidth first second work = first+second+work+52 := by
  rw [show nativeSourceAttemptTapeWidth first second work = ∑ i, nativeSourceAttemptSlices first second work i from
    nativeSourceTapeSlices_width (nativeSourceAttemptSlices first second work)]
  simp [Fin.sum_univ_succ,nativeSourceAttemptSlices]
  omega

noncomputable def nativeSourceAttemptFirstRaw (first second work : ℕ) :
    Fin first ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 0

noncomputable def nativeSourceAttemptSecondRaw (first second work : ℕ) :
    Fin second ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 1

noncomputable def nativeSourceAttemptAnswer (first second work : ℕ) :
    Fin 9 ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 2

noncomputable def nativeSourceAttemptActive (first second work : ℕ) :
    Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 3 ⟨0,by change 0 < 1; omega⟩

noncomputable def nativeSourceAttemptScratch (first second work : ℕ) :
    Fin 42 ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 4

noncomputable def nativeSourceAttemptWork (first second work : ℕ) :
    Fin work ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
  nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) 5

/-- Raw replies and work start blank. The actual phase selector is
written once when the fixed advice tape is prepared. -/
noncomputable def nativeSourceAttemptSeed (first second work : ℕ) :
    Qubits (nativeSourceAttemptTapeWidth first second work) :=
  fun i => decide (i = nativeSourceAttemptActive first second work)

theorem nativeSourceAttemptSeed_read (first second work : ℕ) :
    nativeSourceAttemptSeed first second work (nativeSourceAttemptActive first second work) = true := by
  simp [nativeSourceAttemptSeed]

theorem nativeSourceAttemptSeed_blank (first second work : ℕ) (stage : Fin 6) (h : stage ≠ 3)
    (j : Fin (nativeSourceAttemptSlices first second work stage)) :
    nativeSourceAttemptSeed first second work (nativeSourceTapeSlice (nativeSourceAttemptSlices first second work) stage j) = false := by
  apply decide_eq_false
  intro he
  exact nativeSourceTapeSlice_off (nativeSourceAttemptSlices first second work) h j
    ⟨⟨0,by change 0 < 1; omega⟩,he.symm⟩

/-- The formatter reads the original two raw rows and uses only its
own separately allocated workspace. -/
noncomputable def nativeSourceAttemptProgramLayout (first second work : ℕ) :
    ProgramLayout (nativeSourceAttemptTapeWidth first second work) (first+second) work :=
  let width := nativeSourceAttemptSlices first second work
  let left := nativeSourceAttemptFirstRaw first second work
  let right := nativeSourceAttemptSecondRaw first second work
  let e : (Fin first ⊕ Fin second) ↪ Fin (nativeSourceAttemptTapeWidth first second work) :=
    ⟨Sum.elim left right,by
      intro i j h
      cases i with
      | inl a =>
        cases j with
        | inl b => exact congrArg Sum.inl (left.injective h)
        | inr b => exact (nativeSourceTapeSlice_off width (by decide : (0 : Fin 6) ≠ 1) a ⟨b,h.symm⟩).elim
      | inr a =>
        cases j with
        | inl b => exact (nativeSourceTapeSlice_off width (by decide : (1 : Fin 6) ≠ 0) a ⟨b,h.symm⟩).elim
        | inr b => exact congrArg Sum.inr (right.injective h)⟩
  { source := finSumFinEquiv.symm.toEmbedding.trans e
    work := nativeSourceAttemptWork first second work
    disjoint := by
      intro i j h
      change e (finSumFinEquiv.symm i) = _ at h
      revert h
      cases finSumFinEquiv.symm i with
      | inl a =>
        intro h
        exact nativeSourceTapeSlice_off width (by decide : (0 : Fin 6) ≠ 5) a ⟨j,h.symm⟩
      | inr a =>
        intro h
        exact nativeSourceTapeSlice_off width (by decide : (1 : Fin 6) ≠ 5) a ⟨j,h.symm⟩ }

def nativeSourceAttemptFirstTemplate (first second : ℕ) : Template (first+second) :=
  List.ofFn fun i : Fin first => Sum.inr (Fin.castAdd second i)

def nativeSourceAttemptSecondTemplate (first second : ℕ) : Template (first+second) :=
  List.ofFn fun i : Fin second => Sum.inr (Fin.natAdd first i)

theorem nativeSourceAttemptFirstTemplate_value (first second work : ℕ)
    (a : Qubits (nativeSourceAttemptTapeWidth first second work)) :
    instantiate (a ∘ (nativeSourceAttemptProgramLayout first second work).source)
      (nativeSourceAttemptFirstTemplate first second) = List.ofFn (a ∘ nativeSourceAttemptFirstRaw first second work) := by
  simp only [instantiate,nativeSourceAttemptFirstTemplate,List.map_ofFn,Function.comp_def,Sum.elim_inr]
  congr 1
  funext j
  simp only [nativeSourceAttemptProgramLayout,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem nativeSourceAttemptSecondTemplate_value (first second work : ℕ)
    (a : Qubits (nativeSourceAttemptTapeWidth first second work)) :
    instantiate (a ∘ (nativeSourceAttemptProgramLayout first second work).source)
      (nativeSourceAttemptSecondTemplate first second) = List.ofFn (a ∘ nativeSourceAttemptSecondRaw first second work) := by
  simp only [instantiate,nativeSourceAttemptSecondTemplate,List.map_ofFn,Function.comp_def,Sum.elim_inr]
  congr 1
  funext j
  simp only [nativeSourceAttemptProgramLayout,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The original raw pair is installed before the private formatter. -/
noncomputable def nativeSourceAttemptRawPair {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) : Qubits (nativeSourceAttemptTapeWidth first second work) :=
  Steane.replaceBits (nativeSourceAttemptSecondRaw first second work)
    (Steane.replaceBits (nativeSourceAttemptFirstRaw first second work)
      (nativeSourceAttemptSeed first second work) u) v

theorem nativeSourceAttemptRawPair_first {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) :
    nativeSourceAttemptRawPair work u v ∘ nativeSourceAttemptFirstRaw first second work = u := by
  funext j
  exact (Steane.replaceBits_outside (nativeSourceAttemptSecondRaw first second work) _ v _
    (nativeSourceTapeSlice_off (nativeSourceAttemptSlices first second work) (by decide : (0 : Fin 6) ≠ 1) j)).trans
    (Steane.replaceBits_inside _ _ _ j)

theorem nativeSourceAttemptRawPair_second {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) :
    nativeSourceAttemptRawPair work u v ∘ nativeSourceAttemptSecondRaw first second work = v :=
  funext (Steane.replaceBits_inside _ _ _)

theorem nativeSourceAttemptRawPair_outside {first second : ℕ} (work : ℕ)
    (u : Qubits first) (v : Qubits second) (stage : Fin 6) (hFirst : stage ≠ 0) (hSecond : stage ≠ 1)
    (j : Fin (nativeSourceAttemptSlices first second work stage)) :
    let w := nativeSourceAttemptSlices first second work
    let i := nativeSourceTapeSlice w stage j
    nativeSourceAttemptRawPair work u v i = nativeSourceAttemptSeed first second work i := by
  intro w i
  exact (Steane.replaceBits_outside (nativeSourceAttemptSecondRaw first second work) _ v i
    (nativeSourceTapeSlice_off w hSecond j)).trans
    (Steane.replaceBits_outside (nativeSourceAttemptFirstRaw first second work) _ u i
      (nativeSourceTapeSlice_off w hFirst j))

end QSampVerif.HNTest.NativeLabel
