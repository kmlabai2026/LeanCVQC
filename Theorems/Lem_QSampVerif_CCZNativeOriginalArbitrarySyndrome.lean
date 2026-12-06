import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeBorn

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Resolve one arbitrary clear syndrome row on the retained data. All
original decoder H pairs remain unopened until their own native calls. -/
noncomputable def originalSyndromeArbitraryClearRow (π : Equiv.Perm (Positions v))
    (s : Word v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ :=
  let raw := nativeOriginalSyndromeWord v s
  physicalSyndromeRead (runSyndromeCipher (syndromeReadProduct ψ (clearSyndromeAncillas v)))
    (fun j c => raw.1 j c ∘ π,fun j c => raw.2 j c ∘ π)

/-- One accepted original syndrome Pauli row on arbitrary clear data
is the identical unnormalized logical-reference amplitude for every
retained decoder key, followed by that original live key and the actual
padded fresh H pairs. -/
theorem originalNodeArbitrarySyndrome_retainedDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (K : Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ)
    (y : Word v) (q : Word v × Word v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) :
    let basis (r : P.Ref node member) := P.originalDecoderFullInputBasis node member (0,r)
    let D (a : RegisterBasis v 42) (r : P.Ref node member) :=
      ψ a (basis r).2.2.2 * ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2
        ((basis r).1 ⟨j,Nat.zero_le _⟩).2 ((basis r).2.2.1 j)
    let ξ := nativeOriginalSyndromeRetainedInput (P.syndromePlace node member) π k
      (syndromeReadProduct D (clearSyndromeAncillas v))
    let row := P.originalSyndromeArbitraryClearRow node member π (y+q.1) ψ
    amplitudeDensity (retainedDecodedPauliBranch K y q *ᵥ ξ) =
      amplitudeDensity (K q *ᵥ P.originalDecoderArbitrarySyndromeInput node member π k fresh row) := by
  intro basis D ξ row
  let f (r : P.Ref node member) := ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2
    ((basis r).1 ⟨j,Nat.zero_le _⟩).2 ((basis r).2.2.1 j)
  let e (r : P.Ref node member) := (basis r).2.2.2
  let B := syndromeReadProduct ψ (clearSyndromeAncillas v)
  have hB : syndromeReadProduct D (clearSyndromeAncillas v) =
      fun a r => B a (e r)*f r := by
    funext a r
    simp only [syndromeReadProduct,D,B,e,f,mul_assoc]
  have hCnot : runSyndromeCipher (fun a r => B a (e r)*f r) =
      fun a r => runSyndromeCipher B a (e r)*f r := by
    simp only [runSyndromeCipher_eq_word]
    exact runAddressedCnotCipher_carryReference syndromeCNOTWord B e f
  have hSlice : (fun c => ξ (y+q.1,c)) =
      P.originalDecoderArbitrarySyndromeInput node member π k fresh row := by
    funext ⟨a,r⟩
    let raw := nativeOriginalSyndromeWord v (y+q.1)
    let w := (fun j c => raw.1 j c ∘ π,fun j c => raw.2 j c ∘ π)
    let t (j : Fin 42) := rawZIndex π (k j) (a j)
    let p : ℂ := ∏ j : Fin 42, sign ((k j).z ⬝ᵥ (a j+(k j).x))
    change p * physicalSyndromeRead (runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v))) w t r =
      applyRegisterPads π k (fun a r => row a (e r)*f r) a r
    rw [hB,hCnot,registerPads_explicit]
    change p * physicalSyndromeRead (fun a r => runSyndromeCipher B a (e r)*f r) w t r =
      p * (physicalSyndromeRead (runSyndromeCipher B) w t (e r)*f r)
    congr 1
    unfold physicalSyndromeRead
    simp only [Finset.sum_mul,mul_assoc]
  rw [nativePacketDecodedPauliBranch_apply,amplitudeDensity_sign,hSlice]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
