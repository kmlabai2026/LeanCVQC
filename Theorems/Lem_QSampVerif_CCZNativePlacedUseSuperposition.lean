import Theorems.Lem_QSampVerif_CCZNativePlacedUseProduct
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped BigOperators Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private noncomputable def projectBasis (keep : Qubits ambient → Prop) : QState ambient →ₗ[ℂ] QState ambient where
  toFun ψ x := if keep x then ψ x else 0
  map_add' φ ψ := by
    funext x
    by_cases hx : keep x <;> simp [hx]
  map_smul' c φ := by
    funext x
    by_cases hx : keep x <;> simp [hx]

private noncomputable def projectNodeUseLinear (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) :
    QState ambient →ₗ[ℂ] QState ambient :=
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let h := P.roundEval_wires split tracks node member (useNodeRound i s)
  let keep (x : Qubits ambient) := ∀ r,
    nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) (h.symm ▸ x)) r = raw i s r
  (projectBasis keep).comp (nativeCircuitLinear (EvalCircuit.restrictWires E h).1)

private theorem projectNodeUseLinear_apply (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) (ψ : QState ambient) :
    P.projectNodeUseLinear node member split tracks raw i s ψ = P.projectNodeUse node member split tracks raw i s ψ := by
  unfold projectNodeUseLinear projectNodeUse
  rw [LinearMap.comp_apply,nativeCircuitLinear_apply]
  funext x
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let h := P.roundEval_wires split tracks node member (useNodeRound i s)
  let keep (x : Qubits ambient) := ∀ r,
    nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) (h.symm ▸ x)) r = raw i s r
  unfold projectBasis
  by_cases hx : keep x
  · dsimp only [keep,E] at hx
    simp only [LinearMap.coe_mk,AddHom.coe_mk,if_pos hx]
  · dsimp only [keep,E] at hx
    simp only [LinearMap.coe_mk,AddHom.coe_mk,if_neg hx]

private noncomputable def projectOneUseLinear (raw : Fin 14 → UseBankReports v) (i : Fin 14) :
    QState ambient →ₗ[ℂ] QState ambient :=
  Fin.induction LinearMap.id (fun s F => (P.projectNodeUseLinear node member split tracks raw i s).comp F) (10 : Fin 11)

private theorem projectOneUseLinear_apply (raw : Fin 14 → UseBankReports v) (i : Fin 14) (ψ : QState ambient) :
    P.projectOneUseLinear node member split tracks raw i ψ =
      Fin.induction ψ (fun s χ => P.projectNodeUse node member split tracks raw i s χ) (10 : Fin 11) := by
  unfold projectOneUseLinear
  suffices ∀ j : Fin 11, (Fin.induction (motive := fun _ => QState ambient →ₗ[ℂ] QState ambient) LinearMap.id
      (fun s F => (P.projectNodeUseLinear node member split tracks raw i s).comp F) j) ψ =
      Fin.induction (motive := fun _ => QState ambient) ψ
        (fun s χ => P.projectNodeUse node member split tracks raw i s χ) j from this 10
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [Fin.induction_succ,LinearMap.comp_apply,ih,projectNodeUseLinear_apply]

/-- Fixed original reports define a complex-linear map on the shared core. -/
noncomputable def projectNodeUseLayerLinear (raw : Fin 14 → UseBankReports v) : QState ambient →ₗ[ℂ] QState ambient :=
  (List.finRange 14).foldr (fun i F => F.comp (P.projectOneUseLinear node member split tracks raw i)) LinearMap.id

theorem projectNodeUseLayerLinear_apply (raw : Fin 14 → UseBankReports v) (ψ : QState ambient) :
    P.projectNodeUseLayerLinear node member split tracks raw ψ = P.projectNodeUseLayer node member split tracks raw ψ := by
  unfold projectNodeUseLayerLinear projectNodeUseLayer
  generalize List.finRange 14 = L
  induction L generalizing ψ with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons, List.foldl_cons, LinearMap.comp_apply, ih, projectOneUseLinear_apply]

/-- The exact tensor formula also holds for a coherent superposition of
product inputs, including the entangled encoded outer data. Every term
uses the same chronological physical report projectors. -/
theorem projectNodeUseLayer_superposition {A : Fin 14 → Type*} [∀ i, Fintype (A i)]
    (raw : Fin 14 → UseBankReports v) (f : ∀ i, A i → RegisterBasis v (Fintype.card UseBankPacket) → ℂ)
    (c : (∀ i, A i) → ℂ) (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) :
    P.projectNodeUseLayer node member split tracks raw
        (∑ a, c a • P.useBankProduct node member (fun i => f i (a i)) η) =
      ∑ a, c a • P.useBankProduct node member
        (fun i => useBankBranch node member split tracks raw i (f i (a i))) η := by
  rw [← P.projectNodeUseLayerLinear_apply]
  simp only [map_sum,map_smul,projectNodeUseLayerLinear_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [P.projectNodeUseLayer_product node member split tracks raw (fun i => f i (a i)) η hη]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
