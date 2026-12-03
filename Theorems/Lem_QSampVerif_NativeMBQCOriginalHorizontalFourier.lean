import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalTwirl
import Theorems.Lem_QSampVerif_NativeMBQCMeasuredFourier

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- Recover the actual private equatorial label immediately after the
horizontal CZ transport from the original-key opening. -/
def mbqcOriginalMeasuredAngle (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : W × W) (d : W) : ZMod 8 :=
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  let left := (mbqcCZKeys o.left o.right).1
  equatorPadExponent left.1 left.2

theorem mbqcOriginalMeasuredAngle_character (mode : MBQCHorizontalMode) (ν δ : ZMod 8)
    (key : Key) (p : W × W) (d : W) :
    equatorCharacter ν (mbqcOriginalMeasuredAngle mode δ key p d) =
      nativeMBQCReindexedAngleCharacter ν mode.angle δ p := by
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  let a := (mbqcCZKeys o.left o.right).1
  have h := mbqcOriginalHorizontalOpening_data mode δ key p d
  rcases h with ⟨hCommand,hPads,_⟩
  have hMask : (o.mask.toNat : ZMod 2) = p.1 0 := congrFun (congrArg Prod.fst hPads) 0
  have hLeft : a.1 = p.2 0 := congrFun (congrArg Prod.snd hPads) 0
  have hCmd : δ = teleportInstruction mode.angle (p.2 0) a.2 (p.1 0) := by
    have h : teleportInstruction mode.angle a.1 a.2 (o.mask.toNat : ZMod 2) = δ := hCommand
    rw [hMask,hLeft] at h
    exact h.symm
  change equatorCharacter ν (equatorPadExponent a.1 a.2) = _
  rw [hLeft]
  exact (nativeMBQCReindexedAngleCharacter_eq ν mode.angle δ a.2 p hCmd).symm

private theorem carriedRaw_angleComp {n : ℕ} {A R : Type*} [Fintype A] [Fintype R]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n) (a : Qubits s.outW.length)
    (K : Matrix (Qubits n) (W × R) ℂ) (Q : Matrix (W × R) (W × R) ℂ) :
    nativeMBQCCarriedRound s cap msg physical K a * Q =
      nativeMBQCCarriedRound s cap msg physical (K * Q) a :=
  (nativeMBQCCarriedRound_comp s cap msg physical K Q a).symm

/-- For one literal raw response, Fourier-weighted original X/T branches
split into two private angle components on each side and one common
measured Pauli. The same native response and the same surviving-key
update appear in every term. -/
theorem nativeMBQCOriginalHorizontal_angleTwirl_cross {n : ℕ} {A R : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] (s : RoundStep n) (cap : ℕ) (physical : W × A ≃ Qubits n)
    (a : Qubits s.outW.length) (mode : MBQCHorizontalMode) (ν μ δ : ZMod 8) (key : Key)
    (K L : Matrix (Qubits n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ρ : Matrix (W × (Bool × R)) (W × (Bool × R)) ℂ) (passed : Finset W) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let msg := List.ofFn (phaseBits δ)
    let F (d : W) := (match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest
    let Wt (freq : ZMod 8) (p : W × W) (d : W) :=
      equatorCharacter freq (mbqcOriginalMeasuredAngle mode δ key p d)
    let oldL (p : W × W) (d : W) := Wt ν p d • nativeMBQCOriginalHorizontalBranch s cap physical K a mode δ key p d rest
    let oldR (p : W × W) (d : W) := Wt μ p d • nativeMBQCOriginalHorizontalBranch s cap physical L a mode δ key p d rest
    let Q (freq : ZMod 8) (e : Bool) := nativeMBQCAnglePauli freq e ⊗ₖ (1 : Matrix (Bool × R) (Bool × R) ℂ)
    let G (freq : ZMod 8) (e : Bool) := nativeMBQCAngleCoefficient freq mode.angle δ e • (Q freq e * U)
    let lift (d : W) := (1 : Matrix W W ℂ) ⊗ₖ F d
    let A (e : Bool) := (fun q => nativeMBQCPauliRawBranch s cap msg physical (K * V * Q ν e) q a)
    let B (f : Bool) := (fun q => nativeMBQCPauliRawBranch s cap msg physical (L * V * Q μ f) q a)
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, ∑ d ∈ passed, oldL p d * ρ * (oldR p d)ᴴ) =
      ∑ e : Bool, ∑ f : Bool, ∑ q : W × W, ∑ d ∈ passed,
        (retainedDecodedPauliBranch (A e) d q * lift d) *
          (G ν e * ρ * (G μ f)ᴴ) * (retainedDecodedPauliBranch (B f) d q * lift d)ᴴ := by
  intro chart V U msg F Wt oldL oldR Q G lift A B
  let M := nativeMBQCCarriedRound s cap msg physical (K * V) a
  let N := nativeMBQCCarriedRound s cap msg physical (L * V) a
  let rawL (p : W × W) d := nativeMBQCReindexedAngleCharacter ν mode.angle δ p • (retainedPaddedBranch M d p * lift d)
  let rawR (p : W × W) d := nativeMBQCReindexedAngleCharacter μ mode.angle δ p • (retainedPaddedBranch N d p * lift d)
  let τ := U * ρ * Uᴴ
  have hCross (p : W × W) (d : W) : oldL p d * ρ * (oldR p d)ᴴ = rawL p d * τ * (rawR p d)ᴴ := by
    obtain ⟨c,hc,h⟩ := nativeMBQCOriginalHorizontalBranch_factor s cap physical a mode δ key p d rest
    have hL : oldL p d = c • (rawL p d * U) := by
      unfold oldL Wt rawL
      rw [mbqcOriginalMeasuredAngle_character,h K,smul_comm,Matrix.smul_mul]
      rfl
    have hR : oldR p d = c • (rawR p d * U) := by
      unfold oldR Wt rawR
      rw [mbqcOriginalMeasuredAngle_character,h L,smul_comm,Matrix.smul_mul]
      rfl
    have hUnit : star c * c = 1 := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
    rw [hL,hR]
    simp only [Matrix.smul_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,smul_smul,hUnit,one_smul,
      Matrix.conjTranspose_mul,Matrix.mul_assoc,τ]
  simp_rw [hCross]
  have h := nativeMBQCMeasuredAngle_twirl_cross M N τ F passed ν μ mode.angle δ
  dsimp only at h
  rw [h]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro d _
  change (retainedDecodedPauliBranch (measuredPauliCoeff (M * Q ν e)) d q * lift d) *
    ((nativeMBQCAngleCoefficient ν mode.angle δ e • Q ν e) * τ *
      (nativeMBQCAngleCoefficient μ mode.angle δ f • Q μ f)ᴴ) *
    (retainedDecodedPauliBranch (measuredPauliCoeff (N * Q μ f)) d q * lift d)ᴴ = _
  have hcL : measuredPauliCoeff (M * Q ν e) = A e := funext fun q => by
    exact (congrArg (fun X => measuredPauliCoeff X q)
      (carriedRaw_angleComp s cap msg physical a (K * V) (Q ν e))).trans
      (nativeMBQCCarriedRound_measuredPauliCoeff s cap msg physical _ a q)
  have hcR : measuredPauliCoeff (N * Q μ f) = B f := funext fun q => by
    exact (congrArg (fun X => measuredPauliCoeff X q)
      (carriedRaw_angleComp s cap msg physical a (L * V) (Q μ f))).trans
      (nativeMBQCCarriedRound_measuredPauliCoeff s cap msg physical _ a q)
  rw [hcL,hcR]
  simp only [G,τ, Matrix.conjTranspose_mul,← Matrix.smul_mul,Matrix.mul_assoc]

/-- The source character before the physical horizontal CZ has the same
measured-angle split, with one extra binary character on the successor's
unchanged X key. The extra character does not create another angle choice. -/
theorem mbqcOriginalHorizontalPreCZ_character (mode : MBQCHorizontalMode) (ν δ : ZMod 8)
    (key : Key) (p : W × W) (d : W) :
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    equatorCharacter ν (equatorPadExponent o.left.1 o.left.2) =
      nativeMBQCReindexedAngleCharacter ν mode.angle δ p * PauliBinary.sign (equatorParity ν * o.right.1) := by
  intro o
  rw [equatorCharacter_CZ_update]
  congr 1
  exact mbqcOriginalMeasuredAngle_character mode ν δ key p d

end

end QSampVerif.NativeFixedTranscript
