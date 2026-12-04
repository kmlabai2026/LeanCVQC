import Theorems.Lem_QSampVerif_NativeSourceCoherentOrientationBanks
import Theorems.Lem_QSampVerif_NativeSourceCoherentPathOperators

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev SourceBankBasis (n K i : ℕ) :=
  Qubits (nativeSourceWidth n i) × (NativeSourceUnreadBank K i → Qubits 9)

private abbrev SourceEndBasis (n K : ℕ) := Qubits (nativeSourceWidth n K)

private abbrev SourcePathRecord {K : ℕ} (I : Fin K → Type*) :=
  ∀ i : Fin K, Qubits 9 ⊕ (I i × Qubits 9)

private abbrev SourceRetiredBits (n K : ℕ) :=
  {j : Fin (nativeSourceWidth n K) // j ∉ Set.range (nativeSourceLiveCore n K)} → Bool

private def sourceDropEmptyBank (n K : ℕ) (v : SourceEndBasis n K) : SourceBankBasis n K K :=
  (v,fun _ _ => false)

/-- The original source operator at each full paired record keeps
every response, then applies the actual trailing response and takes
the prescribed output branch on the retired source workspace. -/
def nativeSourceOrientationPathOperator {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type) [∀ i, Fintype (I i)]
    (KOp : ∀ i : Fin K, I i → Matrix (SourceEndBasis n (i.val+1)) (SourceEndBasis n i.val) ℂ)
    (s : Fin K → Bool) (trailing : Matrix (SourceEndBasis n K) (SourceEndBasis n K) ℂ)
    (p : SourcePathRecord I × SourceRetiredBits n K) : Matrix (Qubits n) (SourceBankBasis n K 0) ℂ :=
  let stage i j := nativeSourceTagTapeOperator (nativeSourceTagTapeSplit (Qubits 9) i)
    (nativeSourceFixedTagHistoryKraus J D I KOp s i j)
  let path := nativeSourceCrossPathOperator (A := SourceBankBasis n K) K _ stage p.1
  let result := trailing * path.submatrix (sourceDropEmptyBank n K) id
  result.submatrix (fun v => (wireSubsetBasisEquiv (nativeSourceLiveCore n K)).symm (v,p.2)) id

/-- A single common raw and retired source record indexes both actual
arms of the signed source density. The matrices are fixed while the
private labels vary on the input bank. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_filledPathOperators
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (SourceEndBasis n (i.val+1)) (SourceEndBasis n i.val) ℂ)
    (trailing : Matrix (SourceEndBasis n (r*r)) (SourceEndBasis n (r*r)) ℂ)
    (bank : Fin (r*r) → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hTrace : ∀ i ∈ marks.map (rspTagVertexOrder r).toEmbedding, (bank i).trace = 1)
    (hPristine : ∀ i ∉ marks.map (rspTagVertexOrder r).toEmbedding, bank i = x.physicalBank marks a i) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let left := nativeSourceOrientationPathOperator x.calls D I x.defect x.copied trailing
    let adj := nativeSourceOrientationPathOperator x.calls D I right x.copied trailing
    x.signedCoreDensity marks a right trailing = nativeSourceCrossLinear left adj
      (x.input ⊗ₖ nativeSourceUnreadBankInput bank 0) := by
  intro D left adj
  let K i := nativeSourceFixedTagHistoryKraus x.calls D I x.defect x.copied i
  let L i := nativeSourceFixedTagHistoryKraus x.calls D I right x.copied i
  let split (i : Fin (r*r)) := nativeSourceTagTapeSplit (Qubits 9) i
  let K' i j := nativeSourceTagTapeOperator (split i) (K i j)
  let L' i j := nativeSourceTagTapeOperator (split i) (L i j)
  let ρ := x.input ⊗ₖ nativeSourceUnreadBankInput bank 0
  let step := fun i => nativeSourceTagTapeCrossStage (split i) (K i) (L i)
  let step' := fun i => nativeSourceCrossLinear (K' i) (L' i)
  have hStage : step = step' := by
    funext i
    ext M : 1
    exact nativeSourceTagTapeCrossStage_operators (split i) (K i) (L i) M
  have hBank := x.signedCoreDensity_filledBanks marks a right trailing bank hTrace hPristine
  change x.signedCoreDensity marks a right trailing =
      referenceMarginal (nativeSourceLiveCore n (r*r))
        (trailing * (dependentChronologicalApply (fun i =>
          Matrix (SourceBankBasis n (r*r) i) (SourceBankBasis n (r*r) i) ℂ) ρ (r*r) step).submatrix
          (sourceDropEmptyBank n (r*r)) (sourceDropEmptyBank n (r*r)) * trailingᴴ) at hBank
  rw [hBank,hStage,nativeSourceCrossChronological_operators,nativeSourceCrossLinear_postcompose,
    nativeSourceReferenceMarginal_cross]
  rfl

/-- Use the original trace-one dummy at each marked source position. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_pathOperators
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (SourceEndBasis n (i.val+1)) (SourceEndBasis n i.val) ℂ)
    (trailing : Matrix (SourceEndBasis n (r*r)) (SourceEndBasis n (r*r)) ℂ) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let left := nativeSourceOrientationPathOperator x.calls D I x.defect x.copied trailing
    let adj := nativeSourceOrientationPathOperator x.calls D I right x.copied trailing
    x.signedCoreDensity marks a right trailing = nativeSourceCrossLinear left adj
      (x.input ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) 0) := by
  refine x.signedCoreDensity_filledPathOperators marks a right trailing (x.physicalBank marks a) ?_ (fun _ _ => rfl)
  intro i hi
  change Matrix.trace (if i ∈ marks.map (rspTagVertexOrder r).toEmbedding then _ else _ :
    Matrix (Qubits 9) (Qubits 9) ℂ) = 1
  rw [if_pos hi]
  exact sourceBankState_trace _ _

end

end QSampVerif.HNTest.NativeLabel
