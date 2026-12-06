import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOutputReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalActiveLowerAverage

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation CCZInjection
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Keep := RegisterBasis v 3 × P.Rest node member
private abbrev Raw (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The two complete original read banks and the two retired packet
banks are separated from the exact physical parent and its live
outside reference. -/
noncomputable def originalNodeRetiredTerminalBasis :
    Qubits ambient ≃ P.Keep node member × (Raw v × Inactive v × SyndromeRetiredBank v) :=
  let E := P.originalNodeDecoderTerminalBasis node member
  let D := originalDecoderActiveBasis v (P.Ext node member)
  let L := P.originalDecoderActiveLowerBasis node member
  let A : Inactive v × (SyndromeRetiredBank v × P.Keep node member) ≃
      P.Keep node member × (Inactive v × SyndromeRetiredBank v) :=
    ⟨fun a => (a.2.2,a.1,a.2.1),fun a => (a.2.1,a.2.2,a.1),fun _ => rfl,fun _ => rfl⟩
  let B : (P.Keep node member × (Inactive v × SyndromeRetiredBank v)) × Raw v ≃
      P.Keep node member × (Raw v × Inactive v × SyndromeRetiredBank v) :=
    ⟨fun a => (a.1.1,a.2,a.1.2),fun a => ((a.1,a.2.2),a.2.1),fun _ => rfl,fun _ => rfl⟩
  E.trans (((D.trans (((Equiv.refl _).prodCongr L).trans A)).prodCongr (Equiv.refl _)).trans B)

/-- The surviving triple in the fully retired chart is located at the
same original packet addresses consumed by the next tree node. -/
theorem originalNodeRetiredTerminalBasis_active (z : Qubits ambient) :
    (P.originalNodeRetiredTerminalBasis node member z).1.1 =
      (ambientPacketBasis (P.originalNodeDecoderActivePlace node member) z).1 := by
  exact P.originalNodeDecoderTerminalBasis_active node member z

/-- A residual matrix on the fully retired parent chart is installed
on the original ambient wires by fixing the consumed and retired
directions to one chosen basis word. -/
noncomputable def originalNodeRetiredTerminalOuter {n : ℕ}
    (raw : Raw v × Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.Keep node member) ℂ) : Matrix (Qubits n) (Qubits ambient) ℂ :=
  let E := P.originalNodeRetiredTerminalBasis node member
  Matrix.of fun x y => if (E y).2 = raw then G x (E y).1 else 0

theorem originalNodeRetiredTerminalOuter_mulVec {n : ℕ} (raw : Raw v × Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.Keep node member) ℂ) (ξ : Qubits ambient → ℂ) :
    let E := P.originalNodeRetiredTerminalBasis node member
    P.originalNodeRetiredTerminalOuter node member raw G *ᵥ ξ =
      G *ᵥ fun x => ξ (E.symm (x,raw)) := by
  intro E
  funext x
  let f (y : Qubits ambient) := if (E y).2 = raw then G x (E y).1 * ξ y else 0
  change (∑ y, (if (E y).2 = raw then G x (E y).1 else 0) * ξ y) = ∑ a, G x a * ξ (E.symm (a,raw))
  simp only [ite_mul,zero_mul]
  change (∑ y, f y) = _
  rw [← E.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f,Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Install the live clear amplitude on the original surviving wires
with fixed values on every retired or previously measured direction. -/
noncomputable def originalNodeRetiredTerminalColumn
    (raw : Raw v × Inactive v × SyndromeRetiredBank v)
    (ψ : P.Keep node member → ℂ) : QState ambient :=
  let E := P.originalNodeRetiredTerminalBasis node member
  fun x => if (E x).2 = raw then ψ (E x).1 else 0

theorem originalNodeRetiredTerminalOuter_column {n : ℕ} (raw : Raw v × Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.Keep node member) ℂ) (ψ : P.Keep node member → ℂ) :
    P.originalNodeRetiredTerminalOuter node member raw G *ᵥ
      P.originalNodeRetiredTerminalColumn node member raw ψ = G *ᵥ ψ := by
  let E := P.originalNodeRetiredTerminalBasis node member
  let x := P.originalNodeRetiredTerminalColumn node member raw ψ
  have hψ : (fun a => x (E.symm (a,raw))) = ψ := by
    funext a
    change (if (E (E.symm (a,raw))).2 = raw then ψ (E (E.symm (a,raw))).1 else 0) = ψ a
    rw [E.apply_symm_apply,if_pos rfl]
  have h := P.originalNodeRetiredTerminalOuter_mulVec node member raw G x
  dsimp only at h
  exact h.trans (congrArg (G *ᵥ ·) hψ)

/-- Reinstating the separated physical packet directions as a fixed
basis word preserves the full joint ciphertext reference budget. -/
theorem originalNodeRetiredTerminalOuter_reference {n : ℕ}
    (raw : Raw v × Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.Keep node member) ℂ)
    (Ω : Matrix (P.Keep node member) (P.Keep node member) ℂ) :
    let E := P.originalNodeRetiredTerminalBasis node member
    let R := Raw v × Inactive v × SyndromeRetiredBank v
    let ρ : Matrix (P.Keep node member × R) (P.Keep node member × R) ℂ := Ω ⊗ₖ
      Matrix.of fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0
    refMass (ρ.submatrix E E) (P.originalNodeRetiredTerminalOuter node member raw G) = refMass Ω G := by
  intro E R ρ
  let K : Matrix (Qubits n) (P.Keep node member × R) ℂ := Matrix.of fun x y => if y.2 = raw then G x y.1 else 0
  have hK : P.originalNodeRetiredTerminalOuter node member raw G = K.submatrix id E := rfl
  unfold refMass
  rw [hK,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,fixedReportLift_mul raw G Ω]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
