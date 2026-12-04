import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedPads
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderOperator

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode NativeFixedTranscript CCZInjection
open scoped Classical Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)
private abbrev Output := OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0

noncomputable instance originalDecoderRetainedBasis_fintype : Fintype (P.OriginalDecoderRetainedBasis node member) :=
  Fintype.ofEquiv (P.OriginalDecoderSyndromeReference node member) (P.originalDecoderRetainedBasis node member)

private noncomputable def decoderFullReferenceChange :
    OriginalDecoderBasis v (P.OriginalDecoderSyndromeReference node member) 0 ≃ P.Output node member :=
  (Equiv.refl _).prodCongr (P.originalDecoderRetainedBasis node member)

/-- The actual 177 original decoder CNOTs on exactly the still active
data coordinates. Reindex the outside wires into original old data,
original fresh receivers and untouched external reference. -/
noncomputable def originalDecoderFullSyndromePrepare : Matrix (P.Output node member) (P.Input node member) ℂ :=
  (P.originalDecoderSyndromePrepare node member).submatrix (P.decoderFullReferenceChange node member).symm id

theorem originalDecoderFullSyndromePrepare_isometry :
    (P.originalDecoderFullSyndromePrepare node member)ᴴ * P.originalDecoderFullSyndromePrepare node member = 1 := by
  let W := P.originalDecoderSyndromePrepare node member
  let E := P.decoderFullReferenceChange node member
  change (W.submatrix E.symm (Equiv.refl _))ᴴ * W.submatrix E.symm (Equiv.refl _) = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  exact P.originalDecoderSyndromePrepare_isometry node member

theorem originalDecoderFullSyndromePrepare_apply
    (φ : RegisterBasis v 42 → AmbientPacketReference (P.syndromePlace node member) → ℂ)
    (a : RegisterBasis v 42) (r : AmbientPacketReference (P.syndromePlace node member)) :
    (P.originalDecoderFullSyndromePrepare node member *ᵥ (fun x => φ x.1 x.2))
        (P.originalDecoderFullInputBasis node member (a,r)) =
      runThreeBlockCnot outerDecoderGates φ a r := by
  let W := P.originalDecoderSyndromePrepare node member
  let e := P.originalDecoderSyndromeBasis node member
  let E := P.decoderFullReferenceChange node member
  let ξ (x : P.Input node member) := φ x.1 x.2
  change ((W.submatrix E.symm (Equiv.refl _)) *ᵥ (ξ ∘ Equiv.refl _)) (E (e (a,r))) =
    runThreeBlockCnot outerDecoderGates φ a r
  rw [Matrix.submatrix_mulVec_equiv]
  change (W *ᵥ ξ) (E.symm (E (e (a,r)))) = _
  rw [Equiv.symm_apply_apply]
  have h := P.originalDecoderSyndromePrepare_apply node member φ (e (a,r))
  dsimp only at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Rejoin the exact data and both actual original fresh endpoints
from the decoder's packed input chart. -/
theorem originalDecoderFullInputBasis_packed
    (φ : RegisterBasis v 42 → (Fin 11 → BellRecord v) → P.OriginalDecoderExternalReference node member → ℂ)
    (a : RegisterBasis v 42) (r : AmbientPacketReference (P.syndromePlace node member)) :
    let x := P.originalDecoderFullInputBasis node member (a,r)
    let first (j : Fin 11) (u : Positions v) :=
      packetBit (r (P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv u)))
    let second (j : Fin 11) (u : Positions v) :=
      packetBit (r (P.originalDecoderSecondFreshPlace node member (j,finProdFinEquiv u)).val)
    originalDecoderPackedInput φ x = φ a (fun j => (first j,second j)) x.2.2.2 := by
  intro x first second
  have hPair (j : Fin 11) (u : Positions v) :
      (x.1 ⟨j,Nat.zero_le _⟩).1 = a (decoderHData j) ∧ (x.1 ⟨j,Nat.zero_le _⟩).2 u = first j u :=
    P.originalDecoderSyndromeBasis_selectedPair node member a r j u
  have hOutside : x.2.1 = fun i => a i.val := rfl
  have hFirst (j : Fin 11) : (x.1 ⟨j,Nat.zero_le _⟩).2 = first j := funext fun u => (hPair j u).2
  have hSecond (j : Fin 11) : x.2.2.1 j = second j := by
    funext u
    exact P.originalDecoderRetainedBasis_secondFresh node member (P.originalDecoderSyndromeBasis node member (a,r)).2 j u
  have hData : (fun j : Fin 11 => (x.1 ⟨j,Nat.zero_le _⟩).1) = a ∘ originalDecoderDataSlots :=
    funext fun j => (hPair j ⟨0,0⟩).1
  have hJoin := (selectedRegister originalDecoderDataSlots (Report v)).symm_apply_apply a
  change (selectedRegister originalDecoderDataSlots (Report v)).symm (a ∘ originalDecoderDataSlots,fun i => a i.val) = a at hJoin
  have hPack : (fun j : Fin 11 => ((x.1 ⟨j,Nat.zero_le _⟩).2,x.2.2.1 j)) = fun j => (first j,second j) :=
    funext fun j => Prod.ext (hFirst j) (hSecond j)
  unfold originalDecoderPackedInput
  dsimp only
  rw [hPack,hData,hOutside]
  exact congrArg (fun data => φ data (fun j => (first j,second j)) x.2.2.2) hJoin

/-- The arbitrary prover receives the exact original inverse decoder
command on its complete reply space. The original physical CNOT can
be acted out in the explicit clear chart without changing that reply. -/
theorem originalDecoderFullSyndromeResponse_factor {n : ℕ} (step : RoundStep n)
    (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.Input node member) ℂ) (ξ : P.Input node member → ℂ) :
    let W := P.originalDecoderFullSyndromePrepare node member
    let K := answerOperator step msg raw
    K *ᵥ (G *ᵥ ξ) = (K * G * Wᴴ) *ᵥ (W *ᵥ ξ) := by
  intro W K
  have hW : Wᴴ*W = 1 := P.originalDecoderFullSyndromePrepare_isometry node member
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    show K*G*Wᴴ*W = K*G by rw [Matrix.mul_assoc (K*G),hW,Matrix.mul_one]]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
