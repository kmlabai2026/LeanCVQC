import Theorems.Lem_QSampVerif_NativeSourceMarkedSideDensity
import Theorems.Lem_QSampVerif_NativeSourceSignedOrientation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private theorem crossLinear_ext_dyads {A : Type*} [Fintype A] [DecidableEq A]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (F G : Matrix A A ℂ →ₗ[ℝ] Y)
    (h : ∀ u v : A → ℂ, F (Matrix.vecMulVec u (star v)) = G (Matrix.vecMulVec u (star v))) : F = G := by
  ext ρ : 1
  induction ρ using Matrix.induction_on' with
  | h_zero => simp only [map_zero]
  | h_add x y hx hy => simp only [map_add,hx,hy]
  | h_std_basis i j z =>
    have hd : Matrix.vecMulVec (Pi.single i z) (star (Pi.single j (1 : ℂ))) = Matrix.single i j z := by
      ext x y
      by_cases hx : x = i
      · subst x
        by_cases hy : y = j
        · subst y
          simp [Matrix.vecMulVec_apply]
        · simp [Matrix.vecMulVec_apply,hy,Ne.symm hy]
      · simp [Matrix.vecMulVec_apply,hx,Ne.symm hx]
    rw [← hd]
    exact h _ _

/-- The original selected signed family transform is the cross term
of the same two grouped native marked Kraus families on any incoming
operator, including when it is entangled with earlier banks. -/
theorem nativeSourceMarkedFamilyRecorded_cross {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (r : NativeSourcePublicRecord)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let e := (retainedLayoutBasis n).symm
    let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
    Matrix.reindex e e (nativeSourceFilteredFamilyMap S κ L first next c.anchor c.axes c.decode select f ρ r.2.2) =
      nativeSourceCrossLinear (nativeSourceMarkedSidePacketKraus S κ L first next c f false r)
        (nativeSourceMarkedSidePacketKraus S κ L first next c f true r) ρ := by
  intro e select
  let F := (Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap.comp
    ((LinearMap.proj r.2.2).comp (nativeSourceFilteredFamilyMap S κ L first next c.anchor c.axes c.decode select f))
  let G := nativeSourceCrossLinear (nativeSourceMarkedSidePacketKraus S κ L first next c f false r)
    (nativeSourceMarkedSidePacketKraus S κ L first next c f true r)
  change F ρ = G ρ
  suffices h : F = G from DFunLike.congr_fun h ρ
  apply crossLinear_ext_dyads
  intro ψ φ
  have hOriginal := nativeSourceMarkedPairPacketPaths_density (n := n) 0 S κ L first next c f [] r ψ φ
  have hCross := nativeSourceMarkedPairPacketPaths_cross (n := n) 0 S κ L first next c f [] r ψ φ
  have h := hOriginal.symm.trans hCross
  have hEval := congrArg (fun x : NativeSourcePublicState n 1 => x [r]) h
  simp only [Finsupp.single_eq_same,List.nil_append] at hEval
  simpa only [F,G,LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv,
    nativeSourceFilteredFamilyMap_apply,nativeSourceCrossLinear_apply] using hEval

/-- Resolve the original signed marked packet through the literal
reserved raw reply. The two sides use the same preceding original
window and the same physical second response operator. -/
theorem nativeSourceMarkedCrossFixedRawCall_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i)) (anchor : Fin 9)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily)
    (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose k history
    let M (second : Qubits (next k).outW.length) := (nativeMarkedSecondLinear (next k) anchor [] second).toMatrix'
    nativeRetainedSecondTransform k (next k) anchor
      (nativeSourceFamilyTransform S κ L first next choose k f (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L (first k) c.reference, ∑ second : Qubits (next k).outW.length,
        let K (right : Bool) (s : NativeSourceMarkedSideKrausIndex S κ L (first k)) :=
          M second * nativeSourceMarkedSidePacketKraus S κ L (first k) (next k) c f right r s * before
        Finsupp.single (history++[(r.1,tup [r.2.1,List.ofFn second],r.2.2)]) (nativeSourceCrossLinear (K false) (K true) ρ) := by
  intro c M
  rw [nativeSourceFamilyTransform_single,map_sum]
  apply Finset.sum_congr rfl
  intro packet _
  have hPacket := nativeSourceMarkedFamilyRecorded_cross S κ L (first k) (next k) (choose k history) f packet
    (before * ρ * beforeᴴ)
  dsimp only at hPacket ⊢
  rw [hPacket,nativeRetainedSecondTransform_single]
  apply Finset.sum_congr rfl
  intro second _
  apply congrArg (Finsupp.single _)
  simp only [nativeSourceCrossLinear_apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,M,c]

end QSampVerif.HNTest.NativeLabel
