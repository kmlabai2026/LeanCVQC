import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCoherentStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterMass
import Theorems.Lem_QSampVerif_NativeMBQCJointReference

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := NativeMeasuredWord 1

/-- For every fixed source Fourier choice, one original horizontal step
preserves the full pulled-back ciphertext reference after summing its
actual complete raw replies and the measured Pauli. The reference is
independent of the decoded row and of the incoming source charges. -/
theorem MBQCOriginalCopyCoherentSide.horizontal_reference
    {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (cap : ℕ) (s : RoundStep n)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (d : W) (b : Bool)
    (Ω : Matrix (MBQCOriginalCopyBasis rows cols S (k+1)) (MBQCOriginalCopyBasis rows cols S (k+1)) ℂ) :
    let layout : NativeMBQCReferenceLayout (MBQCOriginalCopyBasis rows cols S k)
      (MBQCOriginalCopyBasis rows cols S (k+1)) := .measured (mbqcOriginalCopyMeasuredEquiv S h).symm
    let inverse := mbqcOriginalHorizontalPlacedUndo h S δ
    (∑ raw : Qubits s.outW.length, ∑ q : W × W,
      refMass Ω (u.horizontal h cap s raw mode δ q d b).cipher) =
        refMass (inverse * layout.prior Ω * inverseᴴ) u.cipher := by
  intro layout inverse
  let R := MBQCOriginalHorizontalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalHorizontalInputChart h S
  let F := mbqcOriginalHorizontalOutputChart h S
  let f := u.charge (mbqcOriginalHorizontalLeft h)
  let g := u.charge (mbqcOriginalHorizontalSurvivors h (mbqcOriginalHorizontalRight h)).val
  let ρ := Ω.submatrix F.symm F.symm
  let M := u.cipher.submatrix id E.symm
  have hOuter (raw : Qubits s.outW.length) (q : W × W) :
      refMass Ω (u.horizontal h cap s raw mode δ q d b).cipher =
        refMass ρ (mbqcOriginalHorizontalCharacterOuter s cap δ M raw f g b q) :=
    refMass_reindex_columns _ Ω F
  simp only [hOuter]
  let lifted : Matrix (W × (Bool × R)) (W × (Bool × R)) ℂ :=
    (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ ρ
  let H := nativeMBQCMeasuredChart R
  let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix H H
  have hSum : (∑ raw : Qubits s.outW.length, ∑ q : W × W,
      refMass ρ (mbqcOriginalHorizontalCharacterOuter s cap δ M raw f g b q)) = refMass lifted (M*V) :=
    mbqcOriginalHorizontalCharacterOuter_reference s cap δ f g b ρ (M*V)
  have hRef : lifted.submatrix E E = layout.prior Ω := by
    ext ⟨a,w⟩ ⟨b',z⟩
    let D := mbqcOriginalCopyMeasuredEquiv S h
    change ((Fintype.card W : ℂ)⁻¹ • (1 : Matrix W W ℂ)) (D (a,w)).1 (D (b',z)).1 *
        Ω (F.symm (F (D (a,w)).2)) (F.symm (F (D (b',z)).2)) =
      ((Fintype.card W : ℂ)⁻¹ • (1 : Matrix W W ℂ)) (D (a,w)).1 (D (b',z)).1 *
        Ω (D (a,w)).2 (D (b',z)).2
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hUndo : V.submatrix E E = inverse := by
    ext p q
    simp only [V,H,E,inverse,mbqcOriginalHorizontalPlacedUndo,Matrix.submatrix_apply,
      Equiv.trans_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,R]
    split <;> simp_all
  have hCompose : M*V = (u.cipher*inverse).submatrix id E.symm := by
    rw [← hUndo, ← Matrix.submatrix_mul_equiv _ _ id E.symm E.symm]
    simp only [M,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  calc
    _ = refMass lifted (M*V) := hSum
    _ = refMass (layout.prior Ω) (u.cipher*inverse) := by
      rw [hCompose,refMass_reindex_columns,Equiv.symm_symm,hRef]
    _ = _ := by simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- At an exact original vertical command, the same reference pulls
back across the public CZ inverse and all complete native replies. -/
theorem MBQCOriginalCopyCoherentSide.vertical_reference
    {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (s : RoundStep n) (b : Bool)
    (Ω : Matrix (MBQCOriginalCopyBasis rows cols S (k+1)) (MBQCOriginalCopyBasis rows cols S (k+1)) ℂ) :
    let layout : NativeMBQCReferenceLayout (MBQCOriginalCopyBasis rows cols S k)
      (MBQCOriginalCopyBasis rows cols S (k+1)) := .raw (mbqcOriginalCopyVerticalEquiv S h)
    let inverse := mbqcOriginalVerticalPlacedUndo h S
    (∑ raw : Qubits s.outW.length, refMass Ω (u.vertical h s raw b).cipher) =
      refMass (inverse * layout.prior Ω * inverseᴴ) u.cipher := by
  intro layout inverse
  have hRef := layout.directBranch_reference s 0 [] u.cipher inverse Ω
  change (∑ _ : Unit, ∑ raw : Qubits s.outW.length, refMass Ω (u.vertical h s raw b).cipher) = _ at hRef
  rw [Fintype.sum_unique] at hRef
  exact hRef

end

end QSampVerif
