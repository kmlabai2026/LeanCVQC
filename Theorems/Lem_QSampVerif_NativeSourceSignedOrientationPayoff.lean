import Theorems.Lem_QSampVerif_NativeSourceSignedOrientationFactors
import Theorems.Lem_QSampVerif_NativeSourceSignedOrientationDiagonal
import Theorems.Lem_QSampVerif_NativeSourceOrientationFinish

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private noncomputable def sourceFactorCore {n k : ℕ} {T : Type} (e : Fin k ↪ Fin n)
    (L : Matrix (Qubits n) T ℂ) : Matrix (Qubits k) (({i : Fin n // i ∉ Set.range e} → Bool) × T) ℂ :=
  Matrix.of fun x p => L ((wireSubsetBasisEquiv e).symm (x,p.1)) p.2

private theorem sourceFactorCore_marginal {n k : ℕ} {T : Type} [Fintype T] (e : Fin k ↪ Fin n)
    (L R : Matrix (Qubits n) T ℂ) :
    referenceMarginal e (L*Rᴴ) = sourceFactorCore e L * (sourceFactorCore e R)ᴴ := by
  ext x y
  simp only [referenceMarginal,sourceFactorCore,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type]

private theorem sourceFactor_sandwich {A B T : Type} [Fintype A] [Fintype T]
    (M : Matrix B A ℂ) (L R : Matrix A T ℂ) : M * (L * Rᴴ) * Mᴴ = (M*L)*(M*R)ᴴ := by
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- The same original trailing raw response and adaptive core test
bound the signed payoff by the geometric mean of the physical positive
payoffs. Every carried spectator and common outcome remains in the factors. -/
theorem NativeSourcePairedFactors.observable_le {n k : ℕ}
    {ρ σ ξ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ}
    (h : NativeSourcePairedFactors ρ σ ξ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (history : List NativeSourcePublicRecord) (hEffect : (effect history).PosSemidef)
    (trailing : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let test (X : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :=
      nativeSourceHistoryObservable n k effect (Finsupp.single history (trailing * X * trailingᴴ))
    0 ≤ test ρ ∧ 0 ≤ test σ ∧ |test ξ| ≤ Real.sqrt (test ρ) * Real.sqrt (test σ) := by
  obtain ⟨T,hT,L,R,rfl,rfl,rfl⟩ := h
  let _ : Fintype T := hT
  let _ : DecidableEq T := Classical.decEq T
  let e := nativeSourceLiveCore n k
  let E := effect history
  let L' := sourceFactorCore e (trailing * L)
  let R' := sourceFactorCore e (trailing * R)
  let Id : Matrix (({i : Fin (nativeSourceWidth n k) // i ∉ Set.range e} → Bool) × T)
      (({i : Fin (nativeSourceWidth n k) // i ∉ Set.range e} → Bool) × T) ℂ := 1
  have hId : Id.PosSemidef := Matrix.PosSemidef.one
  intro test
  have hTest (F G : Matrix (Qubits (nativeSourceWidth n k)) T ℂ) : test (F*Gᴴ) =
      (E * (sourceFactorCore e (trailing * F) * Id * (sourceFactorCore e (trailing * G))ᴴ)).trace.re := by
    simp only [test,nativeSourceHistoryObservable,Finsupp.lsum_single,LinearMap.coe_mk,AddHom.coe_mk,Id,Matrix.mul_one,E]
    rw [sourceFactor_sandwich trailing F G, sourceFactorCore_marginal]
  rw [hTest L L,hTest R R,hTest L R]
  exact ⟨physicalCrossTerm_self_nonneg E Id hEffect hId L',
    physicalCrossTerm_self_nonneg E Id hEffect hId R',
    (Complex.abs_re_le_norm _).trans (physicalCrossTerm_norm_le E Id hEffect hId L' R')⟩

/-- A fixed signed orientation term has the exact positive physical tag
histories on its diagonal. They use one original copied flag tape,
one original Bell label table, and the same adaptive terminal effect. -/
theorem NativeSourceOrientationHistory.signedTerm_le {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
    {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (history : List NativeSourcePublicRecord) (hEffect : (effect history).PosSemidef)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (hFinish : ∀ Y, x.finish (Y ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r)) =
      nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Y * trailingᴴ))) :
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
    let F := nativeSourceSignedOrientationStep J D I x.defect right (some x.copied)
    let Y := dependentChronologicalApply V x.input (r*r) F
    let leftMass := x.physicalMass marks a
    let rightMass := ({x with defect := right} : NativeSourceOrientationHistory S κ L n r I).physicalMass marks a
    0 ≤ leftMass ∧ 0 ≤ rightMass ∧
    |x.finish (Y ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r))| ≤
      Real.sqrt leftMass * Real.sqrt rightMass := by
  intro V D J F Y leftMass rightMass
  let xRight : NativeSourceOrientationHistory S κ L n r I := {x with defect := right}
  let YL := dependentChronologicalApply V x.input (r*r) (nativeSourceSignedOrientationStep J D I x.defect x.defect (some x.copied))
  let YR := dependentChronologicalApply V x.input (r*r) (nativeSourceSignedOrientationStep J D I right right (some x.copied))
  let test (Z : V (r*r)) := nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Z * trailingᴴ))
  have hInput : NativeSourcePairedFactors x.input x.input x.input := by
    obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp x.input_nonneg
    exact ⟨Qubits n,inferInstance,Aᴴ,Aᴴ,by simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using hA,
      by simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using hA,
      by simpa only [Matrix.conjTranspose_conjTranspose,Matrix.star_eq_conjTranspose] using hA⟩
  have hFactors : NativeSourcePairedFactors YL YR Y :=
    nativeSourceSignedOrientation_factors J D I x.defect right x.copied x.input x.input x.input hInput
  have hLeft : leftMass = test YL := (x.physicalMass_signedDiagonal marks a).trans (hFinish YL)
  have hRight : rightMass = test YR := (xRight.physicalMass_signedDiagonal marks a).trans (hFinish YR)
  rw [hLeft,hRight,hFinish Y]
  exact hFactors.observable_le effect history hEffect trailing

end QSampVerif.HNTest.NativeLabel
