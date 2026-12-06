import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCleanColumns

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev I (p : List MBQCCopyPlan) := Fin p.length
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : I p, Fin p[i].shape.rows
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Selected (v d : ℕ) (jobs : List PreparationTreeKind) := Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v d bits π jobs tapes

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private theorem terminalPad_unit {A O : Type*} [Fintype A] [DecidableEq A]
    (p : A → ZMod 2 × ZMod 2) (G : Matrix O (A → Bool) ℂ) (u : (A → Bool) → ℂ) :
    G.submatrix id (Prod.fst : ((A → Bool) × Unit) → (A → Bool)) *ᵥ
        (mbqcOriginalTerminalBankPauli p (1 : Matrix Unit Unit ℂ) *ᵥ fun x => u x.1) =
      G *ᵥ (rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val) *ᵥ u) := by
  let K : Matrix (A → Bool) (A → Bool) ℂ := rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val)
  have hPad : (K ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ (fun x : (A → Bool) × Unit => u x.1) =
      fun x : (A → Bool) × Unit => (K *ᵥ u) x.1 := by
    ext ⟨x,⟨⟩⟩
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_unique,Matrix.kronecker_apply,
      Matrix.one_apply,if_true,mul_one]
  change _ *ᵥ ((K ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ _) = _
  rw [hPad]
  ext o
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_unique,Matrix.submatrix_apply,id_eq]
  rfl

/-- One exact positive tensor branch enters the original Four and CCZ
continuation on the actual selected leaf columns and the scalar from
its unselected clear terminal records. -/
theorem originalRosterGraphRecordedPositiveKet {P : Prover} {S J Q : Type*}
    [Fintype S] [DecidableEq S] [Fintype J] {cap start : ℕ} :
    let plans := Plans v d bits π jobs tapes
    ∀ (r : MBQCOriginalRankedGraphRecord P plans S cap start) (copies : J ≃ I plans)
      (cipher : (Rows plans → Bool) → Q)
      (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (N : Matrix (Qubits P.n) Q ℂ)
      (dec : NativeFramedOutcomes r.width r.accepts 0 r.count)
      (pad : Selected v d jobs → ZMod 2 × ZMod 2)
      (z a : Drop R.originalRosterTerminalByLeaf → Bool),
    let selected := R.originalRosterTerminalByLeaf
    let physical := copies.piCongr (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
      (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u
    let factor (i : I plans) (x : Fin plans[i].shape.rows → Bool) :=
      (physical i).ofLp (r.decodedCopies dec i,x)
    let columns := R.originalRosterGraphRecordColumns factor a
    let scalar := R.originalRosterGraphRecordSpectator factor a (fun _ : Unit => 1)
    let G := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    let ψ (y : Selected v d jobs → Bool) :=
      ∏ i : J, (u i).ofLp (r.decodedCopies dec (copies i),fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    G *ᵥ (rowTensor (fun i => pauliX ^ (pad i).1.val * pauliZ ^ (pad i).2.val) *ᵥ ψ) =
      G.submatrix id Prod.fst *ᵥ (mbqcOriginalTerminalBankPauli pad (1 : Matrix Unit Unit ℂ) *ᵥ originalRosterGraphColumnVector columns scalar) := by
  intro plans r copies cipher u N dec pad z a selected physical factor columns scalar G ψ
  have hψ (y : Selected v d jobs → Bool) : ψ y = originalRosterGraphColumnVector columns scalar (y,()) := by
    let f (i : I plans) := factor i (fun j => mbqcOriginalTerminalMergedWord selected a y ⟨i,j⟩)
    have hFactor (i : J) : (u i).ofLp (r.decodedCopies dec (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩) = f (copies i) := by
      have hPhysical : physical (copies i) = u i := by
        unfold physical
        exact copies.piCongr_apply_apply
          (W := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
          (Z := fun i => EuclideanSpace ℂ (r.RecordedCopyBasis i))
          (fun i => Equiv.refl (EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))) u i
      simp only [f,factor,hPhysical]
    calc
      ψ y = ∏ i : J, f (copies i) := Finset.prod_congr rfl fun i _ => hFactor i
      _ = ∏ i : I plans, f i := copies.prod_comp f
      _ = _ := R.originalRosterGraphRecordSelectedProduct factor a y
  have hVector : (fun x : (Selected v d jobs → Bool) × Unit => ψ x.1) = originalRosterGraphColumnVector columns scalar := by
    funext ⟨y,⟨⟩⟩
    exact hψ y
  rw [← hVector]
  exact (terminalPad_unit pad G ψ).symm

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
