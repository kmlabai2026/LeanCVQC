import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualDensity

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderPadMatrix
  originalDecoderPackedInput originalDecoderLiteralReadPath

/-- A physical CNOT word acts on the packet coordinates and preserves
an independently carried function of its reference. -/
theorem runAddressedCnotCipher_carryReference {v m : ℕ} {A R : Type*} (gs : List (Fin 2 ↪ Fin m))
    (f : RegisterBasis v m → R → ℂ) (e : A → R) (g : A → ℂ) :
    runAddressedCnotCipher id gs (fun a r => f a (e r)*g r) =
      fun a r => runAddressedCnotCipher id gs f a (e r)*g r := by
  induction gs generalizing f with
  | nil => rfl
  | cons q gs ih => exact ih (physicalCNOTAt q f)

/-- The arbitrary clear data on the original decoder physically follows
the inverse CNOTs, with the eleven original Hadamard pairs carried as a
separate tensor factor and the entire outside amplitude retained. -/
noncomputable def originalDecoderClearPacked {v : ℕ} {R : Type*}
    (ψ : RegisterBasis v 42 → R → ℂ) :
    OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0 → ℂ :=
  originalDecoderPackedInput fun a b r =>
    runThreeBlockCnot outerDecoderGates ψ a r *
      ∏ j : Fin 11, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)

/-- The arbitrary input after original syndrome contraction and before
the literal inverse-CNOT command. The input need not lie in any
code or trap subspace. -/
noncomputable def originalDecoderArbitrarySyndromeInput
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) : P.Input node member → ℂ :=
  let basis (r : AmbientPacketReference (P.syndromePlace node member)) :=
    P.originalDecoderFullInputBasis node member (0,r)
  let t a r := ψ a (basis r).2.2.2 *
    ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2
      ((basis r).1 ⟨j,Nat.zero_le _⟩).2 ((basis r).2.2.1 j)
  fun x => applyRegisterPads π k t x.1 x.2

/-- On the original inverse-CNOT chart, arbitrary coherent data and
its eleven original Hadamard pairs have the literal padded packed
amplitude on the unchanged original external reference. -/
theorem originalDecoderFullSyndromePrepare_arbitraryPacked
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) :
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let D := runThreeBlockCnot outerDecoderGates ψ
    let θ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : P.OriginalDecoderExternalReference node member) :=
      applyRegisterPads π k' D a r *
        ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2 (b j).1 (b j).2
    P.originalDecoderFullSyndromePrepare node member *ᵥ
        P.originalDecoderArbitrarySyndromeInput node member π k fresh ψ = originalDecoderPackedInput θ := by
  intro k' D θ
  let E := P.originalDecoderFullInputBasis node member
  let lift (r : AmbientPacketReference (P.syndromePlace node member)) := E (0,r)
  let f (r : AmbientPacketReference (P.syndromePlace node member)) := ∏ j : Fin 11,
    encryptedHadamardResource v π (fresh j).1 (fresh j).2 ((lift r).1 ⟨j,Nat.zero_le _⟩).2 ((lift r).2.2.1 j)
  funext x
  obtain ⟨⟨a,r⟩,rfl⟩ := E.surjective x
  have hCarry : runThreeBlockCnot outerDecoderGates (fun a r => ψ a (lift r).2.2.2 * f r) =
      fun a r => D a (lift r).2.2.2 * f r := by
    simp only [D,runThreeBlockCnot_eq_word]
    exact runAddressedCnotCipher_carryReference (threeBlockCNOTWord outerDecoderGates) ψ
      (fun r => (lift r).2.2.2) f
  change (P.originalDecoderFullSyndromePrepare node member *ᵥ
    (fun x => applyRegisterPads π k (fun a r => ψ a (lift r).2.2.2 * f r) x.1 x.2)) (E (a,r)) = _
  rw [P.originalDecoderFullSyndromePrepare_apply,originalDecoderInverseCNOT_applyRegisterPads,hCarry]
  let b₁ (j : Fin 11) (u : Positions v) :=
    packetBit (r (P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv u)))
  let b₂ (j : Fin 11) (u : Positions v) :=
    packetBit (r (P.originalDecoderSecondFreshPlace node member (j,finProdFinEquiv u)).val)
  have hFirst (j : Fin 11) : ((lift r).1 ⟨j,Nat.zero_le _⟩).2 = b₁ j := by
    funext u
    exact (P.originalDecoderSyndromeBasis_selectedPair node member 0 r j u).2
  have hSecond (j : Fin 11) : (lift r).2.2.1 j = b₂ j := by
    funext u
    exact P.originalDecoderRetainedBasis_secondFresh node member (P.originalDecoderSyndromeBasis node member (0,r)).2 j u
  have hExt : (lift r).2.2.2 = (E (a,r)).2.2.2 := rfl
  rw [P.originalDecoderFullInputBasis_packed]
  simp only [registerPads_explicit,θ,f,hFirst,hSecond,hExt,← mul_assoc]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
