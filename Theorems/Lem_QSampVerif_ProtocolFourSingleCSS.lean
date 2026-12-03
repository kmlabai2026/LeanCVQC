import Theorems.Lem_QSampVerif_ProtocolFourPlainResource
import Theorems.Lem_QSampVerif_NativeDistillationDecodedReport
import Theorems.Lem_QSampVerif_ProtocolPreparationBasicSeeds
import Theorems.Lem_QSampVerif_GadgetNativeResourceChart
import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndrome

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode CSS PreparationTreeKind PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev Block (v : ℕ) := 3*7^v
private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The actual single-block roster order after the one-element
logical index is discarded. -/
def singleFourBlockEquiv (v : ℕ) : Fin (Block v) ≃ Fin (1*Block v) :=
  (finCongr (Nat.one_mul _).symm)

theorem singleFourBlockEquiv_at (v : ℕ) (i : Fin (Block v)) :
    singleFourBlockEquiv v i = finProdFinEquiv ((0 : Fin 1),i) := by
  apply Fin.ext
  rfl

private def swapSingleTraps (v : ℕ) : Equiv.Perm (Positions v) :=
  (Equiv.swap (1 : Fin 3) 2).prodCongr (Equiv.refl _)

/-- Pull the physical single-block word back to the common CSS frame.
In the X frame the two trap slots exchange their roles. -/
def singleFourPullback (v : ℕ) (π : Equiv.Perm (Positions v)) (inX : Bool) :
    Word (1*Block v) ≃+ Word (Block v) :=
  let τ := if inX then swapSingleTraps v else Equiv.refl _
  let E := (flatTrapPermutation (τ.trans π)).trans (singleFourBlockEquiv v)
  { toFun := fun x => x ∘ E
    invFun := fun x => x ∘ E.symm
    left_inv := by intro x; funext j; simp [Function.comp_def]
    right_inv := by intro x; funext j; simp [Function.comp_def]
    map_add' := by intro _ _; rfl }

private theorem singleFourPullback_block (v : ℕ) (π : Equiv.Perm (Positions v)) (inX : Bool)
    (r : Fin 3 → Word (1*Block v)) (i : Fin 3) (j : Fin 3) :
    trapBlock (singleFourPullback v π inX (r i)) j =
      trapBlock (distillationPlainBlock π r i (0 : Fin 1)) (if inX then (Equiv.swap (1 : Fin 3) 2) j else j) := by
  funext l
  change r i (singleFourBlockEquiv v (flatTrapPermutation
      ((if inX then swapSingleTraps v else Equiv.refl _).trans π) (finProdFinEquiv (j,l)))) =
    r i (finProdFinEquiv ((0 : Fin 1),flatTrapPermutation π
      (finProdFinEquiv ((if inX then (Equiv.swap (1 : Fin 3) 2) j else j),l))))
  rw [singleFourBlockEquiv_at]
  cases inX <;> simp [flatTrapPermutation,swapSingleTraps,Prod.map]

private theorem singleFourPullback_phase (v : ℕ) (π : Equiv.Perm (Positions v)) (inX : Bool)
    (x : Word (1*Block v)) :
    let E := singleFourPullback v π inX
    let V := trapZeroSpace v
    x ∈ cssPhaseStabilizers (V.comap E.toAddMonoidHom) ↔ E x ∈ cssPhaseStabilizers V := by
  intro E V
  have hDot (x y : Word (1*Block v)) : E x ⬝ᵥ E y = x ⬝ᵥ y :=
    Equiv.sum_comp _ (fun j => x j*y j)
  constructor
  · intro h z hz
    obtain ⟨y,rfl⟩ := E.surjective z
    rw [hDot]
    exact h y hz
  · intro h y hy
    rw [← hDot]
    exact h _ hy

private theorem singleFourChecks_css (v : ℕ) (π : Equiv.Perm (Positions v)) (inX : Bool)
    (r : Fin 3 → Word (1*Block v)) :
    let E := singleFourPullback v π inX
    let V := (trapZeroSpace v).comap E.toAddMonoidHom
    acceptSingleDistillation (fun i => distillationDecodedBlock (fun _ : Fin 1 => inX) π r i 0) ↔
      r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := by
  intro E V
  have hZ (i : Fin 3) : r i ∈ V ↔ trapZeroAcceptZ v (E (r i)) := (trapZeroAcceptZ_iff _ _).symm
  have hX (i : Fin 3) : r i ∈ cssPhaseStabilizers V ↔ trapZeroAcceptX v (E (r i)) :=
    (singleFourPullback_phase v π inX _).trans (trapZeroAcceptX_iff _ _).symm
  rw [hZ 0,hX 1,hZ 2]
  cases h : inX
  · rw [distillationDecodedZero_plain _ π r 0 (by rfl)]
    unfold trapZeroAcceptZ trapZeroAcceptX
    simp only [E,h,singleFourPullback_block,if_false,Bool.false_eq_true]
  · have hPlain := distillationDecodedPlus_plain (fun _ : Fin 1 => true) π r 0 rfl
    dsimp only at hPlain
    rw [hPlain]
    unfold trapZeroAcceptZ trapZeroAcceptX
    simp only [E,h,singleFourPullback_block,if_true]
    have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [h0,h1,h2]
    rfl

/-- The original zero resource uses the strict native Z/X/Z checks. -/
theorem preparationDistillationDecodedChecks_zeroCSS (v : ℕ) (π : Equiv.Perm (Positions v))
    (secret : Bool) (r : Fin 3 → Word (PreparationTreeKind.zero.resourceRows v)) :
    let V := (trapZeroSpace v).comap (singleFourPullback v π false).toAddMonoidHom
    preparationDistillationDecodedChecks .zero secret π r ↔
      r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := by
  intro V
  simp only [preparationDistillationDecodedChecks,distillationChecks,List.mem_singleton,
    forall_eq,distillationDecodedCheck]
  exact singleFourChecks_css v π false r

/-- The original plus resource uses the strict native X/Z/X checks. -/
theorem preparationDistillationDecodedChecks_plusCSS (v : ℕ) (π : Equiv.Perm (Positions v))
    (secret : Bool) (r : Fin 3 → Word (PreparationTreeKind.plus.resourceRows v)) :
    let V := (trapZeroSpace v).comap (singleFourPullback v π true).toAddMonoidHom
    preparationDistillationDecodedChecks .plus secret π r ↔
      r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := by
  intro V
  simp only [preparationDistillationDecodedChecks,distillationChecks,List.mem_singleton,
    forall_eq,distillationDecodedCheck]
  exact singleFourChecks_css v π true r

/-- The original padded logical zero preparation has the unpadded CSS
amplitude with the native within-block trap permutation. -/
theorem preparationDistillation_zeroFrame (v : ℕ) (π : Equiv.Perm (Positions v)) (secret : Bool) :
    let V := (trapZeroSpace v).comap (singleFourPullback v π false).toAddMonoidHom
    let physical := PreparationTreeKind.zero.plainResourceColumn v secret (flatTrapPermutation π)
    mixedSingleWalsh (publicFrameSplit (PreparationTreeKind.zero.distillationOrientation v)) physical =
      cssAmplitudes V (logicalNormalization v * plusTrapAmplitude (7^v)) := by
  intro V physical
  change mixedSingleWalsh (publicFrameSplit (fun _ : Fin (1*Block v) => false)) physical = _
  rw [mixedSingleWalsh_allFalse]
  funext x
  change PreparationTreeKind.zero.plainResourceColumn v secret (flatTrapPermutation π) x = _
  rw [plainResourceColumn_zeroPads,terminalResourceState_zero,terminalRegisterPads_zero,cipherBasis_frame_flat]
  simp only [zero_dotProduct,sign_zero,one_mul,rawZIndex,add_zero]
  have hWord : flatTrapReport (PreparationTreeKind.zero.resourceReportEquiv v (bitsEquiv _ x) (0 : Fin 1) ∘
      reportPerm v (flatTrapPermutation π)) = singleFourPullback v π false x := by
    funext i
    simp only [flatTrapReport,Function.comp_apply,resourceReportEquiv_bits,reportPerm,Equiv.trans_apply,
      Equiv.apply_symm_apply]
    change x (finProdFinEquiv ((0 : Fin 1),finProdFinEquiv (finProdFinEquiv.symm (flatTrapPermutation π i)))) = _
    rw [Equiv.apply_symm_apply]
    exact congrArg x (singleFourBlockEquiv_at v (flatTrapPermutation π i)).symm
  rw [hWord]
  change trapZeroAmplitudes v (singleFourPullback v π false x) = _
  rw [trapZeroAmplitudes_css]
  rfl

/-- The scalar for each unpadded logical plus report in the X frame. -/
def singleFourPlusScale (v : ℕ) : ℂ := xBranchScale v ⟨0,0⟩ 0

private theorem binaryWalsh_wireFourier {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (E : ι ≃ Fin n) (ψ : Word n → ℂ) (x : Word n) :
    binaryWalsh ψ x = TrapCode.fourier (fun y (_ : Unit) => ψ (y ∘ E.symm)) (x ∘ E) () := by
  unfold binaryWalsh TrapCode.fourier
  have hSize : Fintype.card ι = n := (Fintype.card_congr E).trans (Fintype.card_fin n)
  have hScale : plusTrapScale ι = plusTrapAmplitude n := by simp [plusTrapScale,plusTrapAmplitude,hSize]
  rw [hScale]
  congr 1
  let R : Word n ≃ BinaryWord ι := Equiv.arrowCongr E.symm (Equiv.refl _)
  rw [← Equiv.sum_comp R (fun y : BinaryWord ι => sign ((x ∘ E) ⬝ᵥ y) * ψ (y ∘ E.symm))]
  apply Finset.sum_congr rfl
  intro y _
  have hDot : (x ∘ E) ⬝ᵥ (y ∘ E) = x ⬝ᵥ y := Equiv.sum_comp E (fun j => x j * y j)
  change sign (x ⬝ᵥ y) * ψ y = sign ((x ∘ E) ⬝ᵥ (y ∘ E)) * ψ ((y ∘ E) ∘ E.symm)
  rw [hDot]
  apply congrArg (fun u => sign (x ⬝ᵥ y) * ψ u)
  funext j
  simp [Function.comp_def]

/-- The plus leaf's native reversed-control frame is the CSS zero
support with the two trap roles exchanged. -/
theorem preparationDistillation_plusFrame (v : ℕ) (π : Equiv.Perm (Positions v)) (secret : Bool) :
    let V := (trapZeroSpace v).comap (singleFourPullback v π true).toAddMonoidHom
    let physical := PreparationTreeKind.plus.plainResourceColumn v secret (flatTrapPermutation π)
    mixedSingleWalsh (publicFrameSplit (PreparationTreeKind.plus.distillationOrientation v)) physical =
      cssAmplitudes V (singleFourPlusScale v) := by
  intro V physical
  change mixedSingleWalsh (publicFrameSplit (fun _ : Fin (1*Block v) => true)) physical = _
  rw [mixedSingleWalsh_allTrue]
  funext x
  let E : Positions v ≃ Fin (1*Block v) := finProdFinEquiv.trans (singleFourBlockEquiv v)
  rw [binaryWalsh_wireFourier E]
  have hPlain (a : Report v) : physical (a ∘ E.symm) =
      encrypt π ⟨0,0⟩ (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)) a () := by
    change PreparationTreeKind.plus.plainResourceColumn v secret (flatTrapPermutation π) (a ∘ E.symm) = _
    rw [plainResourceColumn_zeroPads,terminalResourceState_plus,terminalRegisterPads_zero]
    have hPerm : reportPerm v (flatTrapPermutation π) = π := by
      apply Equiv.ext
      intro q
      let e : Positions v ≃ Fin (Block v) := finProdFinEquiv
      change e.symm (e (π (e.symm (e q)))) = π q
      simp only [Equiv.symm_apply_apply]
    rw [hPerm]
    congr 1
    funext q
    rw [resourceReportEquiv_bits]
    have hE : PreparationTreeKind.plus.flattenedResource v ((0 : Fin 1),q) = E q := by
      change finProdFinEquiv ((0 : Fin 1),finProdFinEquiv q) = singleFourBlockEquiv v (finProdFinEquiv q)
      rw [singleFourBlockEquiv_at]
    rw [hE]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [show (fun y (_ : Unit) => physical (y ∘ E.symm)) =
      encrypt π ⟨0,0⟩ (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)) from
    funext (fun y => funext (fun _ => hPlain y))]
  rw [TriorthogonalCCZ.plusState_readX]
  unfold TriorthogonalCCZ.strictXZeroScale
  have hScale : xBranchScale v ⟨0,0⟩ (x ∘ E) = singleFourPlusScale v := by
    unfold singleFourPlusScale xBranchScale
    simp only [dotProduct_zero,PauliBinary.sign_zero]
  rw [hScale]
  have hSupport : decodeRawX (strictDecX (Steane.checks v)) π ⟨0,0⟩ (x ∘ E) = some false ↔ x ∈ V := by
    rw [show x ∈ V ↔ trapZeroAcceptZ v (singleFourPullback v π true x) from (trapZeroAcceptZ_iff _ _).symm]
    unfold decodeRawX trapZeroAcceptZ
    have hCoordinate (j : Fin 3) (l : Fin (7^v)) :
        trapBlock (singleFourPullback v π true x) j l = x (E (π ((Equiv.swap (1 : Fin 3) 2) j,l))) := by
      change x (singleFourBlockEquiv v (flatTrapPermutation ((swapSingleTraps v).trans π)
        (finProdFinEquiv (j,l)))) = _
      simp only [E,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    have hTraps : plusPart (rawXIndex π ⟨0,0⟩ (x ∘ E)) = trapBlock (singleFourPullback v π true x) 1 := by
      funext l
      rw [hCoordinate,show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]
      simp only [rawXIndex,plusPart,add_zero,Function.comp_apply]
    have hData : dataPart (rawXIndex π ⟨0,0⟩ (x ∘ E)) = trapBlock (singleFourPullback v π true x) 0 := by
      funext l
      rw [hCoordinate,show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
      simp only [rawXIndex,dataPart,add_zero,Function.comp_apply]
    dsimp only
    rw [hTraps,hData]
    by_cases h : trapBlock (singleFourPullback v π true x) 1 = 0 <;> simp [h,strictDecX,strictDecZ]
  unfold cssAmplitudes
  exact if_congr hSupport rfl rfl

end

end QSampVerif.Distillation
