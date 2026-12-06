import Theorems.Lem_QSampVerif_CCZNativeOriginalParentRetiredCoordinates
import Theorems.Lem_QSampVerif_CCZNativeNodePreparedBasis

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Inactive (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Reports (v : ℕ) := (Fin 14 → UseBankReports v) ×
  (((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)) ×
    (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v

/-- Contract the previous node's report and unused prepared alternatives
using only the outside coordinates of a still unopened packet bank. -/
def originalNodeRetiredParentOutsideDiagonal {k : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (q : Fin k × Fin (3*7^v) ↪ Fin ambient)
    (raw : Reports v) (inactive : Inactive v → ℂ) :
    Matrix (AmbientPacketReference q) (AmbientPacketReference q) ℂ :=
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let B := ambientPacketBasis q
  Matrix.diagonal fun r =>
    let x := B.symm (0,r)
    if (E x).2 = raw then inactive (E x).1.2.1 else 0

/-- Past reports and unused prepared columns act diagonally on the
outside factor, with the entire later physical packet bank intact. -/
theorem originalNodeRetiredParentInactiveDiagonal_outside {k : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (q : Fin k × Fin (3*7^v) ↪ Fin ambient)
    (hApart : ∀ a ∈ node.retiredNodePackets member, ∀ u, P.place (a,u) ∉ Set.range q)
    (raw : Reports v) (inactive : Inactive v → ℂ) :
    let B := ambientPacketBasis q
    let F := P.originalNodeRetiredParentOutsideDiagonal node member split tr q raw inactive
    P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive =
      ((1 : Matrix (RegisterBasis v k) _ ℂ) ⊗ₖ F).submatrix B B := by
  intro B F
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let f (r : AmbientPacketReference q) :=
    let y := B.symm (0,r)
    if (E y).2 = raw then inactive (E y).1.2.1 else 0
  change Matrix.diagonal _ = ((1 : Matrix (RegisterBasis v k) _ ℂ) ⊗ₖ Matrix.diagonal f).submatrix B B
  rw [identity_kronecker_diagonal_submatrix]
  apply congrArg Matrix.diagonal
  funext x
  let y := B.symm (0,(B x).2)
  have hFiber : B y = (0,(B x).2) := B.apply_symm_apply (0,(B x).2)
  have hy := congrArg Prod.snd hFiber
  have hSame : P.RetiredAgree node member y x := by
    intro a u ha
    let w : {z : Fin ambient // z ∉ Set.range q} := ⟨P.place (a,u),hApart a ha u⟩
    exact (ambientPacketBasis_unused q y w).symm.trans
      ((congrFun hy w).trans (ambientPacketBasis_unused q x w))
  have hReport := P.originalNodeRetiredParentPlacement_reports_congr node member split tr hSame
  have hInactive := P.originalNodeRetiredParentPlacement_unused_congr node member split tr hSame
  change (if (E x).2 = raw then inactive (E x).1.2.1 else 0) =
    (if (E y).2 = raw then inactive (E y).1.2.1 else 0)
  rw [hReport,hInactive]

/-- Absorbing a previous branch contracts the later outside matrix but
keeps the exact normalized mixed reference of its untouched physical
bank. The outside matrix may hold a joint spectator state. -/
theorem originalNodeRetiredParentInactiveDiagonal_liveReference {k : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (q : Fin k × Fin (3*7^v) ↪ Fin ambient)
    (hApart : ∀ a ∈ node.retiredNodePackets member, ∀ u, P.place (a,u) ∉ Set.range q)
    (raw : Reports v) (inactive : Inactive v → ℂ)
    (Ω : Matrix (AmbientPacketReference q) (AmbientPacketReference q) ℂ) :
    let B := ambientPacketBasis q
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    let F := P.originalNodeRetiredParentOutsideDiagonal node member split tr q raw inactive
    let R (X : Matrix (AmbientPacketReference q) (AmbientPacketReference q) ℂ) :=
      (liveReference (RegisterBasis v k) X).submatrix B B
    D * R Ω * Dᴴ = R (F * Ω * Fᴴ) := by
  intro B D F R
  have hD := P.originalNodeRetiredParentInactiveDiagonal_outside node member split tr q hApart raw inactive
  dsimp only at hD
  let I : Matrix (RegisterBasis v k) (RegisterBasis v k) ℂ := 1
  let U : Matrix (RegisterBasis v k) (RegisterBasis v k) ℂ :=
    (Fintype.card (RegisterBasis v k) : ℂ)⁻¹ • I
  have hCore : (I ⊗ₖ F) * (U ⊗ₖ Ω) * (I ⊗ₖ F)ᴴ =
      U ⊗ₖ (F * Ω * Fᴴ) := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp only [I,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hD' : D = (I ⊗ₖ F).submatrix B B := hD
  change D * (U ⊗ₖ Ω).submatrix B B * Dᴴ = (U ⊗ₖ (F * Ω * Fᴴ)).submatrix B B
  rw [hD',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  exact congrArg (fun T => T.submatrix B B) hCore

private theorem refMass_fixedColumnFiber {U A R : Type*}
    [Fintype U] [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (r : R) (G : Matrix U A ℂ) (Ω : Matrix (A × R) (A × R) ℂ) :
    let f (a : A) := (a,r)
    let K : Matrix U (A × R) ℂ := Matrix.of fun b x => if x.2 = r then G b x.1 else 0
    refMass Ω K = refMass (Ω.submatrix f f) G := by
  intro f K
  let T : Matrix A (A × R) ℂ := Matrix.of fun a x => if x = f a then 1 else 0
  have hK : K = G*T := by
    ext b x
    change (if x.2 = r then G b x.1 else 0) = ∑ a, G b a * (if x = (a,r) then 1 else 0)
    by_cases h : x.2 = r
    · have k (a : A) : x = (a,r) ↔ a = x.1 :=
        ⟨fun e => (congrArg Prod.fst e).symm,fun e => Prod.ext e.symm h⟩
      simp only [h,if_true,k,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ]
    · have k (a : A) : x ≠ (a,r) := fun e => h (congrArg Prod.snd e)
      simp only [h,if_false,k,mul_zero,Finset.sum_const_zero]
  have hT : T * Ω * Tᴴ = Ω.submatrix f f := by
    have hLeft (a : A) (x : A × R) : (T * Ω) a x = Ω (f a) x := by
      change (∑ y, (if y = f a then (1 : ℂ) else 0) * Ω y x) = _
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hRight (x : A × R) (b : A) : Tᴴ x b = if x = f b then 1 else 0 := by
      change star (if x = f b then (1 : ℂ) else 0) = _
      by_cases h : x = f b <;> simp only [h,if_true,if_false,star_one,star_zero]
    ext a b
    rw [Matrix.mul_apply]
    simp only [hLeft,hRight,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Matrix.submatrix_apply]
  rw [hK]
  change ((G*T*Ω*(G*T)ᴴ).trace).re = ((G*(Ω.submatrix f f)*Gᴴ).trace).re
  rw [← hT,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- An arbitrary prospective reference on the physical ambient bank
is read back on the exact saved previous branch, at the same literal
raw word. -/
theorem originalNodeRetiredParentAmbient_referencePullback {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) ℂ)
    (Ω : Matrix (Qubits ambient) (Qubits ambient) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let f (a : RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) := E.symm (a,raw)
    refMass Ω (P.originalNodeRetiredParentAmbient node member split tr raw G) =
      refMass (Ω.submatrix f f) G := by
  intro E f
  let K : Matrix (Qubits n) ((RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) × Reports v) ℂ :=
    Matrix.of fun b x => if x.2 = raw then G b x.1 else 0
  change refMass Ω (K.submatrix id E) = _
  rw [refMass_reindex_columns]
  exact refMass_fixedColumnFiber raw G (Ω.submatrix E.symm E.symm)

/-- The next physical budget can be pulled back to the saved parent
operator after contracting the previous prepared alternatives in its
outside reference. This is exact for every joint outside matrix. -/
theorem originalNodeRetiredParentAmbient_nextReference {n k : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (q : Fin k × Fin (3*7^v) ↪ Fin ambient)
    (hApart : ∀ a ∈ node.retiredNodePackets member, ∀ u, P.place (a,u) ∉ Set.range q)
    (raw : Reports v) (inactive : Inactive v → ℂ)
    (G : Matrix (Qubits n) (RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) ℂ)
    (Ω : Matrix (AmbientPacketReference q) (AmbientPacketReference q) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let B := ambientPacketBasis q
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    let F := P.originalNodeRetiredParentOutsideDiagonal node member split tr q raw inactive
    let R (X : Matrix (AmbientPacketReference q) (AmbientPacketReference q) ℂ) :=
      (liveReference (RegisterBasis v k) X).submatrix B B
    let f (a : RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) := E.symm (a,raw)
    refMass (R Ω) (M * D) = refMass ((R (F * Ω * Fᴴ)).submatrix f f) G := by
  intro E B M D F R f
  calc
    _ = refMass (D * R Ω * Dᴴ) M := by
      simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = refMass (R (F * Ω * Fᴴ)) M :=
      congrArg (fun X => refMass X M)
        (P.originalNodeRetiredParentInactiveDiagonal_liveReference node member split tr q hApart raw inactive Ω)
    _ = _ := P.originalNodeRetiredParentAmbient_referencePullback node member split tr raw G _

/-- In original bottom-up order, each earlier retired coordinate is
outside the next entire node bank, including its unopened alternatives. -/
theorem originalNodeRetiredPackets_awayFromLaterBank
    {done future : List (CCZTreeNode depth)} (later : CCZTreeNode depth)
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) (hLater : later ∈ future) :
    ∀ a ∈ node.retiredNodePackets member, ∀ u,
      P.place (a,u) ∉ Set.range (P.fullBankPlace later member) := by
  have hPair := CCZTreeNode.cczTreeNodeOrder_retired_disjoint member
  rw [hOrder,List.pairwise_append,List.pairwise_cons] at hPair
  have hDisjoint := hPair.2.1.1 later hLater
  intro a ha u hw
  exact P.place_retired_outside_later member hDisjoint ha u
    (P.fullBankPlace_subset_honestNodeWires later member hw)

end
end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
