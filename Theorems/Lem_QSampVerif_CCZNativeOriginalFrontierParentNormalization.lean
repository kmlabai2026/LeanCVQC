import Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideBellRow
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierBellRow
import Theorems.Lem_QSampVerif_CCZNativeOriginalNormalizedParent

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) := ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
    (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v

private theorem density_smul {A : Type*} (c : ℂ) (u : A → ℂ) :
    amplitudeDensity (c • u) = (↑(‖c‖ ^ 2) : ℂ) • amplitudeDensity u := by
  ext a b
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul,Matrix.smul_apply]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

/-- Scalar factors of an original retained parent pass through the
same restored physical chart and ciphertext operation. -/
theorem originalNodeFrontierParentRow_smul {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (i : Inactive v) (l : SyndromeRetiredBank v) (parent : RegisterBasis v 3 → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) {done future : List (CCZTreeNode depth)}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (c : ℂ) :
    P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l
      (c • parent) column done future ρ external =
    (↑(‖c‖ ^ 2) : ℂ) • P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l
      parent column done future ρ external := by
  let ket (a : RegisterBasis v 3 → ℂ) := P.originalArbitraryFrontier member gates reports hDigits hSlots
    (Function.update column (.inr node) a) (done ++ [node]) future ρ external
  have hKet : ket (c • parent) = c • ket parent := by
    have hA := (P.originalArbitraryFrontier_advance member gates reports hDigits hSlots column parent hOrder ρ 1 external hρ
      (fun _ _ _ => rfl)).2
    have hB := (P.originalArbitraryFrontier_advance member gates reports hDigits hSlots column (c • parent) hOrder ρ 1 external hρ
      (fun _ _ _ => rfl)).2
    funext a
    have ha := hA a
    have hb := hB a
    simp only [Pi.one_apply,one_mul,Pi.smul_apply,smul_eq_mul] at ha hb
    change ket (c • parent) a = c * ket parent a
    rw [show ket (c • parent) a = _ from hb,show ket parent a = _ from ha,mul_assoc]
  let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
  let M := P.originalNodeRetiredParentAmbient node member split tr (records,tail,i,l) K
  let D (a : Alt v) := P.originalNodeRetiredParentInactiveDiagonal node member split tr (records,tail,i,l)
    (normalizedBasisForFrontier a)
  change (∑ a : Alt v, amplitudeDensity ((M * D a) *ᵥ ket (c • parent))) =
    _ • ∑ a : Alt v, amplitudeDensity ((M * D a) *ᵥ ket parent)
  simp only [hKet,Matrix.mulVec_smul,density_smul,Finset.smul_sum]

/-- A multi-bad branch keeps a unit clear parent on its actual
retained pad and places its previous Born norm in its scalar weight. -/
theorem originalNodeFrontierParentRow_normalize {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (i : Inactive v) (l : SyndromeRetiredBank v) (parent fallback : RegisterBasis v 3 → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) {done future : List (CCZTreeNode depth)}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ)
    (π : Equiv.Perm (Positions v)) (live : RegisterKeys v 3) (hFallback : nativePlainMass fallback = 1) :
    let pad := packetBankPadMatrix π live
    let φ := originalUnitParent parent fallback
    nativePlainMass φ = 1 ∧
      P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l
        (pad *ᵥ parent) column done future ρ external =
      ((nativePlainMass parent : ℝ) : ℂ) • P.originalNodeFrontierParentRow node member gates reports hDigits hSlots
        split tr records tail Q i l (pad *ᵥ φ) column done future ρ external := by
  intro pad φ
  obtain ⟨hParent,hMass,hUnit⟩ := originalUnitParent_factor parent fallback hFallback
  refine ⟨hUnit,?_⟩
  have hPad : pad *ᵥ parent = (↑(Real.sqrt (nativePlainMass parent)) : ℂ) • (pad *ᵥ φ) := by
    nth_rewrite 1 [hParent]
    exact Matrix.mulVec_smul ..
  rw [hPad,P.originalNodeFrontierParentRow_smul node member gates reports hDigits hSlots split tr records tail Q i l _ column
    hOrder ρ external hρ,hMass]

/-- Scaling the retained parent leaves the same original outside amplitude. -/
theorem originalNodeOutsideParentRow_smul {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (i : Inactive v) (l : SyndromeRetiredBank v) (parent : RegisterBasis v 3 → ℂ)
    (out : QState ambient) (c : ℂ) :
    P.originalNodeOutsideParentRow node member split tr records tail Q i l (c • parent) out =
      (↑(‖c‖ ^ 2) : ℂ) • P.originalNodeOutsideParentRow node member split tr records tail Q i l parent out := by
  unfold originalNodeOutsideParentRow
  have h : (fun x : Qubits ambient => (c • parent) (fun r => P.decoderPacketReport x (node.retainedPacket member r)) * out x) =
      c • (fun x : Qubits ambient => parent (fun r => P.decoderPacketReport x (node.retainedPacket member r)) * out x) := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  simp only [h,Matrix.mulVec_smul,density_smul,Finset.smul_sum]

/-- Normalize an arbitrary retained parent after its initial mass is charged. -/
theorem originalNodeOutsideParentRow_normalize {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (i : Inactive v) (l : SyndromeRetiredBank v) (parent fallback : RegisterBasis v 3 → ℂ)
    (out : QState ambient)
    (π : Equiv.Perm (Positions v)) (live : RegisterKeys v 3) (hFallback : nativePlainMass fallback = 1) :
    let pad := packetBankPadMatrix π live
    let φ := originalUnitParent parent fallback
    nativePlainMass φ = 1 ∧
      P.originalNodeOutsideParentRow node member split tr records tail Q i l
        (pad *ᵥ parent) out =
      ((nativePlainMass parent : ℝ) : ℂ) • P.originalNodeOutsideParentRow node member
        split tr records tail Q i l (pad *ᵥ φ) out := by
  intro pad φ
  obtain ⟨hParent,hMass,hUnit⟩ := originalUnitParent_factor parent fallback hFallback
  refine ⟨hUnit,?_⟩
  have hPad : pad *ᵥ parent = (↑(Real.sqrt (nativePlainMass parent)) : ℂ) • (pad *ᵥ φ) := by
    nth_rewrite 1 [hParent]
    exact Matrix.mulVec_smul ..
  rw [hPad,P.originalNodeOutsideParentRow_smul node member split tr records tail Q i l _ out _,hMass]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
