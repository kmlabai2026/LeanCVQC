import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderChart
import Theorems.Lem_QSampVerif_NativePacketDirectResponse

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

private def cnotPacketPull {v n : ℕ} (address : Fin 2 ↪ Fin n) (a : RegisterBasis v n) : RegisterBasis v n :=
  Function.update a (address 1) (a (address 1)+a (address 0))

private def cnotPacketPullEquiv {v n : ℕ} (address : Fin 2 ↪ Fin n) : Equiv.Perm (RegisterBasis v n) :=
  Function.Involutive.toPerm (cnotPacketPull address) (by
    intro a
    have hNe : address 0 ≠ address 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (address.injective h)
    funext j
    unfold cnotPacketPull
    by_cases h : j = address 1
    · subst j
      simp only [Function.update_self,Function.update_of_ne hNe,add_assoc]
      have hZero : a (address 0)+a (address 0) = 0 :=
        funext fun i => (by decide : ∀ t : ZMod 2, t+t = 0) (a (address 0) i)
      rw [hZero,add_zero]
    · simp only [Function.update_of_ne h])

private def cnotPacketWordPullEquiv {v n : ℕ} : List (Fin 2 ↪ Fin n) → Equiv.Perm (RegisterBasis v n)
  | [] => Equiv.refl _
  | g::gs => (cnotPacketWordPullEquiv gs).trans (cnotPacketPullEquiv g)

private theorem cnotPacketWordPullEquiv_apply {v n : ℕ} {Ref : Type*} (gs : List (Fin 2 ↪ Fin n))
    (φ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    runAddressedCnotCipher id gs φ a r = φ (cnotPacketWordPullEquiv gs a) r := by
  induction gs generalizing φ a with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher id gs (physicalCNOTAt g φ) a r = _
    rw [ih]
    rfl

/-- The bare 42-packet basis permutation of the original inverse CNOT
decoder, independent of any packet in its carried reference. -/
def originalDecoderDataPullback (v : ℕ) : Equiv.Perm (RegisterBasis v 42) :=
  cnotPacketWordPullEquiv (threeBlockCNOTWord outerDecoderGates)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Before := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)
private abbrev After := OriginalDecoderBasis v (P.OriginalDecoderSyndromeReference node member) 0

private noncomputable def originalDecoderSyndromePull : P.After node member ≃ P.Before node member :=
  (P.originalDecoderSyndromeBasis node member).symm.trans
    ((cnotPacketWordPullEquiv (threeBlockCNOTWord outerDecoderGates)).prodCongr (Equiv.refl _))

/-- The literal inverse CNOT decoder on the syndrome's carried input,
reindexed into the original eleven-Bell measured packet chart. -/
noncomputable def originalDecoderSyndromePrepare : Matrix (P.After node member) (P.Before node member) ℂ :=
  (1 : Matrix (P.Before node member) (P.Before node member) ℂ).submatrix (P.originalDecoderSyndromePull node member) id

/-- The original inverse CNOT matrix permutes the exact input basis.
Its pullback changes the data word and preserves every other original
wire in the syndrome decoder chart. -/
noncomputable def originalDecoderSyndromeInputPull : P.After node member ≃ P.Before node member :=
  P.originalDecoderSyndromePull node member

theorem originalDecoderSyndromePrepare_eq_submatrix :
    P.originalDecoderSyndromePrepare node member =
      (1 : Matrix (P.Before node member) (P.Before node member) ℂ).submatrix
        (P.originalDecoderSyndromeInputPull node member) id := rfl

theorem originalDecoderSyndromeInputPull_reference (x : P.After node member) :
    (P.originalDecoderSyndromeInputPull node member x).2 =
      ((P.originalDecoderSyndromeBasis node member).symm x).2 := rfl

theorem originalDecoderSyndromeInputPull_symm (a : P.Before node member) :
    (P.originalDecoderSyndromeInputPull node member).symm a =
      P.originalDecoderSyndromeBasis node member ((originalDecoderDataPullback v).symm a.1,a.2) := rfl

theorem originalDecoderSyndromePrepare_isometry :
    (P.originalDecoderSyndromePrepare node member)ᴴ * P.originalDecoderSyndromePrepare node member = 1 := by
  let O : Matrix (P.Before node member) (P.Before node member) ℂ := 1
  let E := P.originalDecoderSyndromePull node member
  change (O.submatrix E (Equiv.refl _))ᴴ * O.submatrix E (Equiv.refl _) = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  simp only [O,Matrix.conjTranspose_one,Matrix.one_mul]
  rfl

theorem originalDecoderSyndromePrepare_apply
    (φ : RegisterBasis v 42 → AmbientPacketReference (P.syndromePlace node member) → ℂ)
    (x : P.After node member) :
    (P.originalDecoderSyndromePrepare node member *ᵥ (fun a => φ a.1 a.2)) x =
      let a := (P.originalDecoderSyndromeBasis node member).symm x
      runThreeBlockCnot outerDecoderGates φ a.1 a.2 := by
  let A := P.Before node member
  let E := P.originalDecoderSyndromePull node member
  let ξ : A → ℂ := fun r => φ r.1 r.2
  change (((1 : Matrix A A ℂ) *ᵥ ξ) (E x)) = _
  rw [Matrix.one_mulVec,runThreeBlockCnot_eq_word,cnotPacketWordPullEquiv_apply]
  rfl

/-- Preserve the prover's exact complete reply at the public inverse
CNOT round while moving the literal decoder into the intact clear
syndrome residual chart. -/
theorem originalDecoderSyndromeResponse_factor {n : ℕ} (step : RoundStep n)
    (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.Before node member) ℂ) (ξ : P.Before node member → ℂ) :
    let W := P.originalDecoderSyndromePrepare node member
    let K := answerOperator step msg raw
    K *ᵥ (G *ᵥ ξ) = (K * G * Wᴴ) *ᵥ (W *ᵥ ξ) := by
  intro W K
  have hW : Wᴴ*W = 1 := P.originalDecoderSyndromePrepare_isometry node member
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,show K*G*Wᴴ*W = K*G by rw [Matrix.mul_assoc (K*G),hW,Matrix.mul_one]]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
