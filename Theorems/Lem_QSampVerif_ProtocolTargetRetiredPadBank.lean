import Theorems.Lem_QSampVerif_ProtocolTargetGatePadOperators
import Theorems.Lem_QSampVerif_ProtocolTargetPacketPadProducts

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix Kronecker

private def retiredIndex {n : ℕ} : Option (RealInstr n) → Type
  | some (.ccz _ _ _) => Fin 6 ⊕ (Fin 3 × GadgetMemberEndpoint 2)
  | _ => Empty

private noncomputable instance retiredIndexFintype {n : ℕ} (g : Option (RealInstr n)) : Fintype (retiredIndex g) := by
  unfold retiredIndex
  split <;> infer_instance

theorem packetBankPadMatrix_sum {I J : Type} [Fintype I] [Fintype J] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (q : J → Pad (Positions v)) :
    let E := (Equiv.sumArrowEquivProdArrow I J (Report v)).symm
    (packetBankPadMatrix π (Sum.elim p q)).submatrix E E = packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q := by
  intro E
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,packetBankPadMatrix_entry_prod,Fintype.prod_sum_type]
  rfl

private def targetRetiredBankBasis (v : ℕ) {n : ℕ} :
    (g : Option (RealInstr n)) → targetGateRetiredBasisAt v g ≃ (retiredIndex g → Report v)
  | some (.ccz _ _ _) =>
    ((Equiv.refl _).prodCongr (Equiv.curry _ _ _).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  | some (.h _) => Equiv.ofUnique Unit (Empty → Report v)
  | none => Equiv.ofUnique Unit (Empty → Report v)

private def targetRetiredBankPads (v : ℕ) {n : ℕ} :
    (g : Option (RealInstr n)) → targetGateRetiredKeysAt v g ≃ (retiredIndex g → Pad (Positions v))
  | some (.ccz _ _ _) =>
    let lower := (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (padComponents _))
    let inactive := Equiv.arrowCongr (Equiv.refl _) (padComponents _)
    (lower.prodCongr ((Equiv.curry _ _ _).symm.trans inactive)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  | some (.h _) => Equiv.ofUnique Unit (Empty → Pad (Positions v))
  | none => Equiv.ofUnique Unit (Empty → Pad (Positions v))

private theorem targetRetiredBank_padAt {v n : ℕ} (π : Equiv.Perm (Positions v)) (g : Option (RealInstr n))
    (p : targetGateRetiredKeysAt v g) :
    let E := targetRetiredBankBasis v g
    targetGateRetiredPadAt π g p = (packetBankPadMatrix π (targetRetiredBankPads v g p)).submatrix E E := by
  cases g with
  | none =>
    intro E
    ext x y
    cases x
    cases y
    simp [targetGateRetiredPadAt,packetBankPadMatrix_entry_prod,retiredIndex]
  | some g =>
    cases g with
    | h _ =>
      intro E
      ext x y
      cases x
      cases y
      simp [targetGateRetiredPadAt,packetBankPadMatrix_entry_prod,retiredIndex]
    | ccz a d e =>
      intro E
      let lo (j : Fin 6) := let s := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm j
        padComponents (Positions v) (p.1 s.1 s.2)
      let ac (s : Fin 3 × GadgetMemberEndpoint 2) := padComponents (Positions v) (p.2 s.1 s.2)
      let F := (Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 3 × GadgetMemberEndpoint 2) (Report v)).symm
      let M := packetBankPadMatrix π (Sum.elim lo ac)
      have hBank := packetBankPadMatrix_sum π lo ac
      ext x y
      let H := (Equiv.curry (Fin 3) (GadgetMemberEndpoint 2) (Report v)).symm
      change packetBankPadMatrix π lo x.1 y.1 * packetBankPadMatrix π ac (H x.2) (H y.2) =
        M (F (x.1,H x.2)) (F (y.1,H y.2))
      exact (congrArg (fun D => D (x.1,H x.2) (y.1,H y.2)) hBank).symm

/-- Every already retired packet keeps a distinct original coordinate.
Hadamard retires no packets at the whole-gate boundary. -/
def targetGatePastPacketIndex (lam : ℕ) (C : TargetCircuit) : ℕ → Type
  | 0 => Empty
  | i+1 => retiredIndex (compiledTargetWord lam C)[i]? ⊕ targetGatePastPacketIndex lam C i

noncomputable instance targetGatePastPacketIndexFintype (lam : ℕ) (C : TargetCircuit) :
    ∀ i, Fintype (targetGatePastPacketIndex lam C i)
  | 0 => inferInstanceAs (Fintype Empty)
  | i+1 => @instFintypeSum _ _ inferInstance (targetGatePastPacketIndexFintype lam C i)

def targetGatePastPacketBasis (v lam : ℕ) (C : TargetCircuit) (R : Type) :
    ∀ i, targetGatePastBasis v lam C R i ≃ (targetGatePastPacketIndex lam C i → Report v) × R
  | 0 => (Equiv.uniqueProd R (Empty → Report v)).symm
  | i+1 => ((targetRetiredBankBasis v (compiledTargetWord lam C)[i]?).prodCongr
      (targetGatePastPacketBasis v lam C R i)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.sumArrowEquivProdArrow _ _ _).symm.prodCongr (Equiv.refl _)))

def targetGatePastPacketPads (v lam : ℕ) (C : TargetCircuit) :
    ∀ i, targetGatePastKeys v lam C i ≃ (targetGatePastPacketIndex lam C i → Pad (Positions v))
  | 0 => Equiv.ofUnique Unit (Empty → Pad (Positions v))
  | i+1 =>
    let head := (Equiv.cast (targetGateRetiredKeysAt_actual v lam C i)).trans
      (targetRetiredBankPads v (compiledTargetWord lam C)[i]?)
    (head.prodCongr (targetGatePastPacketPads v lam C i)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The original retained pads are independent packet masks on the
entire retired bank. The outside reference operator remains arbitrary. -/
theorem targetGatePastPad_packetBank {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (π : Equiv.Perm (Positions v)) (T : Matrix R R ℂ) (i : ℕ) (p : targetGatePastKeys v lam C i) :
    let E := targetGatePastPacketBasis v lam C R i
    targetGatePastPad π T i p =
      (packetBankPadMatrix π (targetGatePastPacketPads v lam C i p) ⊗ₖ T).submatrix E E := by
  intro E
  induction i with
  | zero =>
    ext x y
    change T x y = packetBankPadMatrix (I := Empty) π (targetGatePastPacketPads v lam C 0 p) (E x).1 (E y).1 *
      T (E x).2 (E y).2
    rw [packetBankPadMatrix_entry_prod,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    rfl
  | succ i ih =>
    unfold targetGatePastPad
    rw [ih p.2]
    unfold targetGateRetiredPad
    rw [targetRetiredBank_padAt]
    ext x y
    let F := targetRetiredBankBasis v (compiledTargetWord lam C)[i]?
    let E₀ := targetGatePastPacketBasis v lam C R i
    let po := targetRetiredBankPads v (compiledTargetWord lam C)[i]? (cast (targetGateRetiredKeysAt_actual v lam C i) p.1)
    let qo := targetGatePastPacketPads v lam C i p.2
    let G := (Equiv.sumArrowEquivProdArrow (retiredIndex (compiledTargetWord lam C)[i]?)
      (targetGatePastPacketIndex lam C i) (Report v)).symm
    let M := packetBankPadMatrix π (Sum.elim po qo)
    change packetBankPadMatrix π po (F x.1) (F y.1) *
      (packetBankPadMatrix π qo (E₀ x.2).1 (E₀ y.2).1 * T (E₀ x.2).2 (E₀ y.2).2) =
      M (G (F x.1,(E₀ x.2).1)) (G (F y.1,(E₀ y.2).1)) * T (E₀ x.2).2 (E₀ y.2).2
    rw [← mul_assoc]
    congr 1
    exact (congrArg (fun D => D (F x.1,(E₀ x.2).1) (F y.1,(E₀ y.2).1)) (packetBankPadMatrix_sum π po qo)).symm

end QSampVerif
