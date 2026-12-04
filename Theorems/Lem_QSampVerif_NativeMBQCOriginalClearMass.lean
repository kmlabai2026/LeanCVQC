import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep
import Theorems.Lem_QSampVerif_CompiledRSPRigidity

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev Bit := NativeMeasuredWord 1

/-- The original physical address equivalences preserve the norm before
and after each local plaintext move. -/
theorem mbqcBornWeight_reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (ψ : B → ℂ) :
    bornWeight (ψ ∘ e) = bornWeight ψ :=
  e.sum_comp (fun z => ‖ψ z‖ ^ 2)

private theorem bornWeight_of_decodedCopyVector {A D : Type*} [Fintype A] [Fintype D]
    (pass : D → Bool) (u : D → A → ℂ) :
    bornWeight (decodedCopyVector pass u) = ∑ d ∈ Finset.univ.filter (fun d => pass d), bornWeight (u d) := by
  rw [bornWeight,Fintype.sum_prod_type,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  cases h : pass d <;> simp [decodedCopyVector,bornWeight,h]

/-- For a fixed measured Pauli, the original accepted horizontal clear
rows have total mass at most their arbitrary joint input. This bound
uses both native modes and retains every arbitrary spectator. -/
theorem nativeMBQCOriginalHorizontalClearRow_mass_le {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (ψ : Bit × (Bool × R) → ℂ) (q : Bit × Bit) :
    (∑ d ∈ Finset.univ.filter (fun d => nativeMBQCOriginalHorizontalPass mode d),
      bornWeight (nativeMBQCOriginalHorizontalClearRow mode ψ q d)) ≤ bornWeight ψ := by
  let e := nativeMBQCMeasuredChart R
  let N := mbqcHorizontalKnownTransform mode.angle
  let U := (N ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e
  have hN : Nᴴ * N = 1 := mul_eq_one_comm.mp (mbqcHorizontalKnownTransform_rightGram mode.angle)
  have hU : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hN,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  rw [← bornWeight_of_decodedCopyVector,← bornWeight_isometry U hU ψ]
  cases mode with
  | real γ =>
    exact bornWeight_teleportCopyRecord_le q (U *ᵥ ψ) (nativeMBQCOriginalHorizontalPass (.real γ))
  | trap checked =>
    exact TrapCopy.bornWeight_trapDecodedPauliRecord_le q (U *ᵥ ψ) (nativeMBQCOriginalHorizontalPass (.trap checked))

/-- Summing the accepted private native outcomes at one original copy
cut is contractive, with the exact actual measured Pauli fixed. -/
theorem mbqcOriginalCopyPlainAdvance_mass_le {rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (ψ : MBQCOriginalCopyBasis rows cols S k → ℂ) (q : W rows cols k × W rows cols k) :
    (∑ d ∈ mbqcOriginalCopyAccept rows cols mode k,
      bornWeight (mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d)) ≤ bornWeight ψ := by
  let a := (brickworkEdges rows cols)[k]
  have hEdge : (brickworkEdges rows cols)[k]? = some a := List.getElem?_eq_getElem hk
  cases hA : a with
  | horizontal r c =>
    have h := hEdge.trans (congrArg some hA)
    let E := mbqcOriginalHorizontalInputChart h S
    let F := mbqcOriginalHorizontalOutputChart h S
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let word := mbqcOriginalCopyHorizontalWord h
    have hMass (d : W rows cols k) :
        bornWeight (mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d) =
          bornWeight (nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ E.symm) (word q.1,word q.2) (word d)) := by
      rw [mbqcOriginalCopyPlainAdvance_horizontal h]
      exact mbqcBornWeight_reindex F _
    rw [mbqcOriginalCopyAccept_horizontal h,Finset.sum_filter]
    simp_rw [hMass]
    let g (d : Bit) := if nativeMBQCOriginalHorizontalPass (mode r c) d then
      bornWeight (nativeMBQCOriginalHorizontalClearRow (mode r c) (ψ ∘ E.symm) (word q.1,word q.2) d) else 0
    change (∑ d : W rows cols k, g (word d)) ≤ _
    rw [Equiv.sum_comp word g,← Finset.sum_filter]
    have hBound := nativeMBQCOriginalHorizontalClearRow_mass_le (mode r c) (ψ ∘ E.symm) (word q.1,word q.2)
    rw [mbqcBornWeight_reindex E.symm] at hBound
    exact hBound
  | vertical r c =>
    have h := hEdge.trans (congrArg some hA)
    let E := mbqcOriginalCopyVerticalEquiv S h
    let U := mbqcOriginalVerticalPlacedUndo h S
    let e : W rows cols k ≃ NativeMeasuredWord 0 := Equiv.cast (congrArg NativeMeasuredWord (by simp [mbqcOriginalCopyMeasuredWidth,h]))
    let _ : Subsingleton (W rows cols k) := e.injective.subsingleton
    have hIso : Uᴴ * U = 1 := by
      have hRaw := mbqcOriginalVerticalPlacedUndo_isometry h S
      ext p q
      have hEntry := congrArg (fun M : Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ => M p q) hRaw
      by_cases hp : p = q
      · simpa only [Matrix.one_apply,if_pos hp] using hEntry
      · simpa only [Matrix.one_apply,if_neg hp] using hEntry
    have hMass (d : W rows cols k) :
        bornWeight (mbqcOriginalCopyPlainAdvance rows cols S mode k ψ q d) = bornWeight ψ := by
      rw [mbqcOriginalCopyPlainAdvance_vertical h,mbqcBornWeight_reindex E]
      exact bornWeight_isometry U hIso ψ
    rw [mbqcOriginalCopyAccept_vertical h]
    have hCard : Fintype.card (W rows cols k) = 1 := (Fintype.card_congr e).trans (by simp [NativeMeasuredWord])
    simp only [hMass,Finset.sum_const,Finset.card_univ,hCard,one_nsmul,le_refl]

end

end QSampVerif
