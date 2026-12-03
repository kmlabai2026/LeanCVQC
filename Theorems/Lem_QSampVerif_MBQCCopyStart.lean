import Theorems.Lem_QSampVerif_MBQCNativeOutputFactor

set_option autoImplicit false

namespace QSampVerif.MBQCRecordedCopy

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The logical input to a real preparation copy is all plus. Any
logical zeros are produced by the first gates of the preparation word. -/
def plusRows (rows : ℕ) : QState rows := fun x => ∏ r, equatorialState 0 (x r)

theorem plusRows_normalized (rows : ℕ) : bornWeight (plusRows rows) = 1 := by
  have h : (∑ b : Bool, ‖equatorialState 0 b‖ ^ 2) = 1 := by
    rw [Fintype.sum_bool]
    simp only [equatorialState,Bool.false_eq_true,if_false,if_true,ZMod.val_zero,pow_zero,mul_one,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hSq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    rw [inv_pow,hSq]
    norm_num
  unfold bornWeight plusRows
  simp only [Complex.norm_prod,← Finset.prod_pow]
  calc
    _ = ∏ _ : Fin rows, ∑ b : Bool, ‖equatorialState 0 b‖ ^ 2 :=
      (Fintype.prod_sum (fun (_ : Fin rows) b => ‖equatorialState 0 b‖ ^ 2)).symm
    _ = 1 := by simp only [h,Finset.prod_const_one]

private theorem input_row_pad {rows : ℕ} (B : MBQCCopyReplay) (x : Qubits rows) :
    (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ plusRows rows) x =
      ∏ r : Fin rows, ((padXT (B.initial r.val 0).1 (B.initial r.val 0).2) *ᵥ equatorialState 0) (x r) := by
  simp only [realCopyRowPad,realCopyWirePad,rowTensor,plusRows,Matrix.mulVec_apply,dotProduct,Matrix.row_apply,Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (r : Fin rows) b => padXT (B.initial r.val 0).1 (B.initial r.val 0).2 (x r) b *
    equatorialState 0 b)).symm

/-- Put the first column into the live-register form used by the real
trajectory. All physical graph and workspace coordinates are kept. -/
theorem real_start {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hCols : 0 < cols)
    (ket : Fin n → Bool → ℂ) (hData : ∀ r c, ket (L.data (r,c)) = MBQCRealTrajectory.freshKet B r c)
    (hWork : ∀ r c j, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ)) :
    let first : Fin cols := ⟨0,hCols⟩
    MBQCRealTrajectory.Ready L B first ket ∧
      TrapCopy.wireProduct ket = MBQCRegister.state (MBQCNativeTerminal.address L first)
        (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ plusRows rows) ket := by
  let first : Fin cols := ⟨0,hCols⟩
  let e := MBQCNativeTerminal.address L first
  refine ⟨⟨fun r c _ => hData r c,fun r c j _ => hWork r c j⟩,?_⟩
  funext x
  let used := (Finset.univ : Finset (Fin rows)).map e
  have hOutside : MBQCRegister.outside e = Finset.univ \ used := by
    ext q
    rw [MBQCRegister.mem_outside]
    simp [used,Finset.mem_map,Set.mem_range]
  have hFactor := Finset.prod_sdiff (Finset.subset_univ used) (f := fun i => ket i (x i))
  change (∏ i ∈ Finset.univ \ used, ket i (x i)) * (∏ q ∈ used, ket q (x q)) = _ at hFactor
  unfold TrapCopy.wireProduct MBQCRegister.state
  change _ = (realCopyRowPad _ *ᵥ plusRows rows) (x ∘ e) * ∏ q ∈ MBQCRegister.outside e, ket q (x q)
  rw [hOutside,← hFactor,mul_comm,input_row_pad]
  congr 1
  rw [show (∏ q ∈ used, ket q (x q)) = ∏ r, ket (e r) (x (e r)) from Finset.prod_map _ _ _]
  exact Finset.prod_congr rfl (fun r _ => congrFun (hData r first) (x (e r)))

end

end QSampVerif.MBQCRecordedCopy
