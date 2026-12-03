import Theorems.Lem_QSampVerif_HNNativePreparationInstrument

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 180000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder

private theorem outputReindex_gram {A B C : Type*} [Fintype B] [Fintype C]
    (M : Matrix B A ℂ) (e : C ≃ B) : (M.submatrix e id)ᴴ * M.submatrix e id = Mᴴ * M := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private noncomputable def reindexSourceOutput {A B C I : Type*} [Fintype B] [Fintype C] [Fintype I]
    [DecidableEq A] (e : C ≃ B) (M : SourceBranchInstrument A B I) : SourceBranchInstrument A C I where
  op r := (M.op r).submatrix e id
  gram_le := by simpa only [outputReindex_gram] using M.gram_le

/-- The retained request and branch selection at a specific point in the
chronological experiment. A strategy can choose it from the preceding record. -/
structure NativeSourceChoice where
  ideal : Bool
  anchor : Fin 9
  axes : Fin 9 → Axis
  reference : Question 9
  decode : RSPFirstDecoder

/-- The complete native source call, retaining all private answer bits and
incoherent first-response records on the physical computational-basis layout. -/
noncomputable def nativeCompleteSourceCall {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) :
    SourceBranchInstrument (Qubits n) (Qubits (regularTagWidth n)) (Qubits 9 × NativePreparationRecord S κ L first) :=
  reindexSourceOutput (retainedLayoutBasis n) ⟨(fun p => nativePreparationOperator S κ L first next choose.anchor
    choose.axes choose.reference choose.decode choose.ideal p.1 p.2),
    (nativePreparationOperator_krausFamily S κ L first next choose.anchor choose.axes choose.reference
      choose.decode choose.ideal).le⟩

theorem nativeCompleteSourceCall_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) :
    IsKrausFamily (nativeCompleteSourceCall S κ L first next choose).op := by
  unfold IsKrausFamily nativeCompleteSourceCall reindexSourceOutput
  simp only [outputReindex_gram]
  exact nativePreparationOperator_krausFamily S κ L first next choose.anchor choose.axes choose.reference
    choose.decode choose.ideal

/-- Allocating the extracted data, flag and work registers of a native call
produces the physical memory on which the next packet acts. -/
abbrev nativeSourceWidth (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => regularTagWidth (nativeSourceWidth n i)

/-- The coherent packet operators refine the actual raw sequence by all
nine private answers and all records of the chosen real or ideal source. -/
abbrev NativeSourceHistory {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i)) : ℕ → Type
  | 0 => Unit
  | i + 1 => NativeSourceHistory S κ L first i × (Qubits 9 × NativePreparationRecord S κ L (first i))

noncomputable instance nativeSourceHistoryFintype {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : (i : ℕ) → RoundStep (nativeSourceWidth n i)) :
    (i : ℕ) → Fintype (NativeSourceHistory S κ L first i)
  | 0 => inferInstanceAs (Fintype Unit)
  | i + 1 =>
    @instFintypeProd (NativeSourceHistory S κ L first i) (Qubits 9 × NativePreparationRecord S κ L (first i))
      (nativeSourceHistoryFintype S κ L first i) inferInstance

/-- The literal chronological product of the chosen native source call
operators. Each new physical packet sees the preceding survivor register. -/
noncomputable def nativeSourceChronology {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice) :
    (i : ℕ) → SourceBranchInstrument (Qubits n) (Qubits (nativeSourceWidth n i)) (NativeSourceHistory S κ L first i)
  | 0 => by
    change SourceBranchInstrument (Qubits n) (Qubits n) Unit
    exact ⟨fun _ => 1, by simp only [Matrix.conjTranspose_one, Matrix.one_mul, Fintype.sum_unique, le_refl]⟩
  | i + 1 => (nativeSourceChronology S κ L first next choose i).thenBranch fun h =>
      nativeCompleteSourceCall S κ L (first i) (next i) (choose i h)

/-- The retained mixed output is the exactly conditioned chronological
composition with the next request selected from the previous real record. -/
theorem nativeSourceChronology_succ_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice)
    (i : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let previous := nativeSourceChronology S κ L first next choose i
    krausApply (nativeSourceChronology S κ L first next choose (i + 1)).op ρ =
      ∑ h : NativeSourceHistory S κ L first i,
        krausApply (nativeCompleteSourceCall S κ L (first i) (next i) (choose i h)).op
          (previous.op h * ρ * (previous.op h)ᴴ) :=
  SourceBranchInstrument.thenBranch_apply (nativeSourceChronology S κ L first next choose i) _ ρ

private theorem thenBranch_normalized {A B C R U : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype R] [Fintype U] [DecidableEq A] [DecidableEq B]
    (K : SourceBranchInstrument A B R) (L' : R → SourceBranchInstrument B C U)
    (hK : IsKrausFamily K.op) (hL : ∀ r, IsKrausFamily (L' r).op) :
    IsKrausFamily (K.thenBranch L').op := by
  unfold IsKrausFamily at hK hL ⊢
  rw [Fintype.sum_prod_type, ← hK]
  apply Finset.sum_congr rfl
  intro r _
  let T := K.op r
  let D u := (L' r).op u
  change (∑ u, (D u * T)ᴴ * (D u * T)) = Tᴴ * T
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc (D _)ᴴ (D _) T]
  rw [← Matrix.sum_mul]
  have h : ∑ u, (D u)ᴴ * D u = 1 := hL r
  rw [h, Matrix.one_mul]

/-- Every chronological answer trajectory contributes its actual trace, and
retaining all trajectories preserves the incoming trace, for every strategy. -/
theorem nativeSourceChronology_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice)
    (i : ℕ) : IsKrausFamily (nativeSourceChronology S κ L first next choose i).op := by
  induction i with
  | zero =>
    change (∑ _ : Unit, (1 : Matrix (Qubits n) (Qubits n) ℂ)ᴴ * 1) = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Fintype.sum_unique]
  | succ i ih =>
    exact thenBranch_normalized (nativeSourceChronology S κ L first next choose i) _ ih
      (fun h => nativeCompleteSourceCall_krausFamily S κ L _ _ (choose i h))

end QSampVerif.HNTest.NativeLabel
