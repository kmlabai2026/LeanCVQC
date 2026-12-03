import Theorems.Lem_QSampVerif_CCZNativeLayerCCZ
import Theorems.Lem_QSampVerif_CCZNativeLayerHistoryMass
import Theorems.Lem_QSampVerif_CCZNativeRawIndependence

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev B (s : Fin 11) := Qubits (nativeUseWorkingCount s)

private theorem finalClearKernel_independent (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b₁ b₂ : UseDecodedRecord)
    (s : Fin 11) (h : s = 10) (a : B s) (x : NativeUseRegister v split tr s Unit) :
    nativeUseClearKernel v split tr b₁ s a x = nativeUseClearKernel v split tr b₂ s a x := by
  subst s
  rfl

/-- After the fourteen invocations the encoded ideal layer has no unopened
native resources. Its remaining state depends only on the ideal data and
retired lower tracks, so changing the decoded reports has no effect. -/
theorem nativeUseClearLayerEncode_terminal_independent {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b₁ b₂ : Fin 14 → UseDecodedRecord) (φ : NativeUseLayerLogical (14*10) → Ref → ℂ) :
    nativeUseClearLayerEncode v split tr b₁ (14*10) φ =
      nativeUseClearLayerEncode v split tr b₂ (14*10) φ := by
  funext x
  unfold nativeUseClearLayerEncode
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (· * φ a x.2)
  apply Finset.prod_congr rfl
  intro i _
  exact finalClearKernel_independent v split tr (b₁ i) (b₂ i) (nativeUseLayerStage (14*10) i)
    (nativeUseLayerStage_terminal i) (a i) (x.1 i)

private theorem nativeUseClearLayerEncode_smul {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ)
    (c : ℂ) (φ : NativeUseLayerLogical k → Ref → ℂ) :
    nativeUseClearLayerEncode v split tr b k (c • φ) = c • nativeUseClearLayerEncode v split tr b k φ := by
  funext x
  unfold nativeUseClearLayerEncode
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem density_smul_real {A : Type*} (c : ℝ) (ψ : A → ℂ) :
    amplitudeDensity ((c : ℂ) • ψ) = (↑(c^2) : ℂ) • amplitudeDensity ψ := by
  ext i j
  simp only [amplitudeDensity, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, star_mul, Complex.ofReal_pow]
  have hc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [hc]
  ring

private theorem intrinsic_branch_weight : branchScale ^ 2 = (1/8 : ℝ) := by
  unfold branchScale
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  norm_num

set_option maxHeartbeats 1100000 in
/-- The exact low-weight physical density at one complete outer history,
after all original strict raw-word refinements have been summed. The
outer operator and final pad are allowed arbitrary action on the entire
live register and are applied to the common ideal fourteen-CCZ state.
The remaining scalar preserves the literal packetwise trap decisions. -/
theorem nativeUseLayerLowWeight_idealCCZ_density {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b b₀ : Fin 14 → UseDecodedRecord) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (φ : NativeUseLayerData → Ref → ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (hGood : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = none)
    (G : Matrix Out (NativeUseLayerRegister v split tr (physicalReadPathEnd 0 (14*10)) Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let ψ := nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ)
    let ideal := nativeUseClearLayerEncode v split tr b₀ (14*10)
      (fun x r => nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r)
    (∑ y : FutureUseOutcomes m R A 0 (14*10),
      amplitudeDensity (G *ᵥ loadedSuffixPlain m V U R A 0 (14*10) q y ψ)) =
      ((nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14 : ℝ) : ℂ) •
        amplitudeDensity (G *ᵥ ideal) := by
  dsimp only
  have h := nativeUseLayerPlain_sum_lowWeight_density v split tr π raw b (nativeUseLayerLoadMagic φ) q
    ((nativeUseLayerGoodTape_iff_firstHigh_none v split q).2 hGood) G
  let ideal (x : NativeUseLayerLogical (14*10)) (r : Ref) := nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r
  have hTrajectory : nativeUseLayerLogicalTrajectory b (nativeUseLayerLoadMagic φ) (physicalReadPathEnd 0 (14*10)) =
      (branchScale : ℂ)^14 • ideal := by
    funext x r
    exact nativeUseLayerLogicalTrajectory_ccz split tr π aux b φ x r
  have hEncode := nativeUseClearLayerEncode_terminal_independent v split tr b b₀ ideal
  change nativeUseClearLayerEncode v split tr b (physicalReadPathEnd 0 (14*10)) ideal =
    nativeUseClearLayerEncode v split tr b₀ (14*10) ideal at hEncode
  rw [h, hTrajectory, nativeUseClearLayerEncode_smul, hEncode,
    Matrix.mulVec_smul, ← Complex.ofReal_pow, density_smul_real, smul_smul, ← Complex.ofReal_mul,
    ← pow_mul, mul_comm 14 2, pow_mul, intrinsic_branch_weight]

end QSampVerif.CCZInjection
