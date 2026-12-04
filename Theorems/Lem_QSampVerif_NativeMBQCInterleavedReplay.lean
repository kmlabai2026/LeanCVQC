import Theorems.Lem_QSampVerif_MBQCEdgeRuntime
import Theorems.Lem_QSampVerif_PadDowngrade
import Theorems.Lem_QSampVerif_RealCopySweep

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

/-- The same scalar phase on both sides leaves a native cross term unchanged. -/
theorem nativeMBQCCross_of_common_phase {A B C : Type*} [Fintype A] [Fintype B]
    (M N : Matrix C B ℂ) (ρ : Matrix A A ℂ) (X Y : Matrix B A ℂ) (phase : ℂ)
    (hPhase : ‖phase‖ = 1) (h : X = phase • Y) :
    (M * X) * ρ * (N * X)ᴴ = (M * Y) * ρ * (N * Y)ᴴ := by
  have hUnit : star phase * phase = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hPhase,one_pow,Complex.ofReal_one]
  rw [h]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_smul,smul_smul,hUnit,one_smul]

private theorem controlledZ_square : controlled pauliZ * controlled pauliZ =
    (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled,pauliZ,Matrix.mul_apply,Fintype.sum_prod_type]

/-- For arbitrary physical cross-side operators, an unmeasured CZ can
be pulled into the plaintext while the verifier updates the two pads.
The inverse ciphertext CZ is retained in the physical attack operator. -/
theorem nativeMBQCCZ_replay_cross {R B : Type*} [Fintype R] [DecidableEq R]
    (M N : Matrix B ((Bool × Bool) × R) ℂ) (ρ : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ)
    (left right : MBQCPadWord.Key) (rest : Matrix R R ℂ) :
    let key := mbqcCZKeys left right
    let U := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
    let old := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest
    let new := (padXT key.1.1 key.1.2 ⊗ₖ padXT key.2.1 key.2.2) ⊗ₖ rest
    (M * old) * ρ * (N * old)ᴴ = (M * U * new * U) * ρ * (N * U * new * U)ᴴ := by
  intro key U old new
  have hU : U * U = 1 := by
    dsimp only [U]
    rw [← Matrix.mul_kronecker_mul,controlledZ_square,Matrix.one_mul,Matrix.one_kronecker_one]
  obtain ⟨c,hc,hT⟩ := encryptedVerticalCZ_transport left.1 right.1 left.2 right.2 rest
  change U * old = c • (new * U) at hT
  have hOld : old = c • (U * new * U) := by
    calc
      old = U * (U * old) := by rw [← Matrix.mul_assoc,hU,Matrix.one_mul]
      _ = _ := by rw [hT,Matrix.mul_smul,Matrix.mul_assoc]
  rw [nativeMBQCCross_of_common_phase M N ρ old (U * new * U) c hc hOld]
  simp only [Matrix.mul_assoc]

private theorem gateT_undo_downgrade (τ : ZMod 4) :
    gateT ^ (-(τ.val : ZMod 8)).val * gateT ^ τ.val = (1 : Matrix Bool Bool ℂ) := by
  have h : ((τ.val : ZMod 8)).val = τ.val := ZMod.val_natCast_of_lt (τ.isLt.trans (by decide))
  calc
    _ = gateT ^ (-(τ.val : ZMod 8)).val * gateT ^ ((τ.val : ZMod 8)).val := by rw [h]
    _ = gateT ^ (-(τ.val : ZMod 8) + (τ.val : ZMod 8)).val := (gateT_pow_add _ _).symm
    _ = _ := by simp

/-- Removing the published terminal correction leaves the old pad,
up to the one common phase, from its binary replacement. -/
theorem nativeMBQCDowngrade_inverse (key : MBQCPadWord.Key) :
    let τ := downgradeCommand key.1 key.2
    ∃ c : ℂ, ‖c‖ = 1 ∧ padXT key.1 key.2 = c • (gateT ^ (-(τ.val : ZMod 8)).val *
      (pauliX ^ key.1.val * pauliZ ^ (downgradePhase key.1 key.2).val)) := by
  intro τ
  obtain ⟨c,hc,hT⟩ := padDowngrade key.1 key.2
  refine ⟨c,hc,?_⟩
  calc
    _ = gateT ^ (-(τ.val : ZMod 8)).val * (gateT ^ τ.val * padXT key.1 key.2) := by
      rw [← Matrix.mul_assoc,gateT_undo_downgrade,Matrix.one_mul]
    _ = _ := by rw [hT,Matrix.mul_smul]

/-- The original public downgrade correction changes only the pad.
An arbitrary physical response is composed with the inverse published
correction and both private ciphertext phases cancel in the cross term. -/
theorem nativeMBQCDowngrade_replay_cross {R B : Type*} [Fintype R]
    (M N : Matrix B (Bool × R) ℂ) (ρ : Matrix (Bool × R) (Bool × R) ℂ)
    (key : MBQCPadWord.Key) (rest : Matrix R R ℂ) :
    let τ := downgradeCommand key.1 key.2
    let U := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
    let old := padXT key.1 key.2 ⊗ₖ rest
    let new := (pauliX ^ key.1.val * pauliZ ^ (downgradePhase key.1 key.2).val) ⊗ₖ rest
    (M * old) * ρ * (N * old)ᴴ = (M * U * new) * ρ * (N * U * new)ᴴ := by
  intro τ U old new
  obtain ⟨c,hc,hLocal⟩ := nativeMBQCDowngrade_inverse key
  have hOld : old = c • (U * new) := by
    dsimp only [old,new,U]
    rw [hLocal,Matrix.smul_kronecker,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [nativeMBQCCross_of_common_phase M N ρ old (U * new) c hc hOld]
  simp only [Matrix.mul_assoc]

/-- The prescribed basis update on a horizontal edge. The displayed angle
is public so the inverse can be included in a raw-prefix-dependent attack. -/
def mbqcHorizontalKnownTransform (angle : ZMod 8) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ((hadamard * gateT ^ angle.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ

def mbqcHorizontalKnownUndo (angle : ZMod 8) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  controlled pauliZ * ((gateT ^ (-angle).val * hadamard) ⊗ₖ (1 : Matrix Bool Bool ℂ))

theorem mbqcHorizontalKnownUndo_mul (angle : ZMod 8) :
    mbqcHorizontalKnownUndo angle * mbqcHorizontalKnownTransform angle = 1 := by
  unfold mbqcHorizontalKnownUndo mbqcHorizontalKnownTransform
  rw [Matrix.mul_assoc,← Matrix.mul_assoc _ _ (controlled pauliZ),← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc hadamard hadamard (gateT ^ angle.val),
    hadamard_mul_self,Matrix.one_mul,← gateT_pow_add,neg_add_cancel,ZMod.val_zero,pow_zero,
    Matrix.one_kronecker_one,Matrix.one_mul,controlledZ_square]

private theorem horizontalKnownTransport (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) :
    let k := mbqcCZKeys left right
    let δ := mbqcHorizontalInstruction mode left right mask
    let P := measurementPauliPad (mask.toNat : ZMod 2) k.1.1 ⊗ₖ padXT k.2.1 k.2.2
    ∃ c : ℂ, ‖c‖ = 1 ∧
      mbqcHorizontalKnownTransform δ * (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) =
        c • (P * mbqcHorizontalKnownTransform mode.angle) := by
  intro k δ P
  obtain ⟨c,hc,hCZ⟩ := encryptedCZ_pad_order left.1 right.1 left.2 right.2
  obtain ⟨d,hd,hM⟩ := teleportInstruction_pad mode.angle k.1.2 k.1.1 (mask.toNat : ZMod 2)
  change controlled pauliZ * (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) =
    c • ((padXT k.1.1 k.1.2 ⊗ₖ padXT k.2.1 k.2.2) * controlled pauliZ) at hCZ
  have hLocal : (hadamard * gateT ^ δ.val) * padXT k.1.1 k.1.2 =
      d • (measurementPauliPad (mask.toNat : ZMod 2) k.1.1 * (hadamard * gateT ^ mode.angle.val)) := by
    simpa only [δ, mbqcHorizontalInstruction,measurementPauliPad,Matrix.mul_assoc] using hM
  refine ⟨c*d,by simp [hc,hd],?_⟩
  unfold mbqcHorizontalKnownTransform
  rw [Matrix.mul_assoc,hCZ,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    hLocal,Matrix.smul_kronecker,Matrix.smul_mul,smul_smul]
  change _ = (c*d) • (P * (((hadamard * gateT ^ mode.angle.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ))
  rw [← Matrix.mul_assoc P,← Matrix.mul_kronecker_mul,Matrix.mul_one]

/-- Transport the original horizontal pad through its published
instruction with the same phase for every spectator coordinate. -/
theorem nativeMBQCHorizontal_replay {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let key := mbqcCZKeys left right
    let V := mbqcHorizontalKnownUndo (mbqcHorizontalInstruction mode left right mask) ⊗ₖ (1 : Matrix R R ℂ)
    let U := mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)
    let old := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest
    let new := (measurementPauliPad (mask.toNat : ZMod 2) key.1.1 ⊗ₖ padXT key.2.1 key.2.2) ⊗ₖ rest
    ∃ c : ℂ, ‖c‖ = 1 ∧ old = c • (V * new * U) := by
  intro key V U old new
  let T := mbqcHorizontalKnownTransform (mbqcHorizontalInstruction mode left right mask) ⊗ₖ (1 : Matrix R R ℂ)
  have hV : V*T = 1 := by
    dsimp only [V,T]
    rw [← Matrix.mul_kronecker_mul,mbqcHorizontalKnownUndo_mul,Matrix.one_mul,Matrix.one_kronecker_one]
  obtain ⟨c,hc,hT⟩ := horizontalKnownTransport mode left right mask
  have hTrans : T*old = c • (new * U) := by
    dsimp only [T,old,new,U]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,hT,Matrix.smul_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hOld : old = c • (V * new * U) := calc
    _ = V*(T*old) := by rw [← Matrix.mul_assoc,hV,Matrix.one_mul]
    _ = _ := by rw [hTrans,Matrix.mul_smul, Matrix.mul_assoc]
  exact ⟨c,hc,hOld⟩

/-- A horizontal edge's actual pre-read ciphertext with X/T keys can be
reindexed as a measured Pauli and one surviving X/T key for arbitrary
faulty or entangled data and any next raw response operator. -/
theorem nativeMBQCHorizontal_replay_cross {R B : Type*} [Fintype R] [DecidableEq R]
    (M N : Matrix B ((Bool × Bool) × R) ℂ) (ρ : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ)
    (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let key := mbqcCZKeys left right
    let V := mbqcHorizontalKnownUndo (mbqcHorizontalInstruction mode left right mask) ⊗ₖ (1 : Matrix R R ℂ)
    let U := mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)
    let old := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest
    let new := (measurementPauliPad (mask.toNat : ZMod 2) key.1.1 ⊗ₖ padXT key.2.1 key.2.2) ⊗ₖ rest
    (M * old) * ρ * (N * old)ᴴ = (M * V * new * U) * ρ * (N * V * new * U)ᴴ := by
  intro key V U old new
  obtain ⟨c,hc,hOld⟩ := nativeMBQCHorizontal_replay mode left right mask rest
  rw [nativeMBQCCross_of_common_phase M N ρ old (V * new * U) c hc hOld]
  simp only [Matrix.mul_assoc]

end

end QSampVerif.NativeFixedTranscript
