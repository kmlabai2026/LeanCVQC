import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryUseSyndrome
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitrarySyndrome
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCipherInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPassiveFactor
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRefinementBudget

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private noncomputable def clearSyndromeContract {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (s : SynWord v) (ψ : RegisterBasis v 42 → R → ℂ) : RegisterBasis v 42 → R → ℂ :=
  let raw := nativeOriginalSyndromeWord v s
  physicalSyndromeRead (runSyndromeCipher (syndromeReadProduct ψ (clearSyndromeAncillas v)))
    (fun j c => raw.1 j c ∘ π,fun j c => raw.2 j c ∘ π)

private theorem clearSyndromeContract_mulRef {v : ℕ} {R S : Type*}
    (π : Equiv.Perm (Positions v)) (s : SynWord v) (f : R → S) (g : R → ℂ)
    (ψ : RegisterBasis v 42 → S → ℂ) (a : RegisterBasis v 42) (r : R) :
    clearSyndromeContract π s (fun a r => ψ a (f r) * g r) a r =
      clearSyndromeContract π s ψ a (f r) * g r := by
  let B := syndromeReadProduct ψ (clearSyndromeAncillas v)
  have hB : syndromeReadProduct (fun a r => ψ a (f r) * g r) (clearSyndromeAncillas v) = fun a r => B a (f r) * g r := by
    funext a r
    simp only [syndromeReadProduct,B,mul_assoc]
  unfold clearSyndromeContract
  rw [hB]
  simp only [runSyndromeCipher_eq_word,runAddressedCnotCipher_carryReference,physicalSyndromeRead,Finset.sum_mul,mul_assoc]
  rfl

private theorem clearPacked_mulRef {v : ℕ} {R S : Type*}
    (f : R → S) (g : R → ℂ) (ψ : RegisterBasis v 42 → S → ℂ)
    (w : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v R) :
    originalDecoderClearPacked (fun a r => ψ a (f r) * g r) (w ∘ Subtype.val,r) =
      originalDecoderClearPacked ψ (w ∘ Subtype.val,(r.1,r.2.1,f r.2.2)) * g r.2.2 := by
  unfold originalDecoderClearPacked originalDecoderPackedInput
  dsimp only
  simp only [runThreeBlockCnot_eq_word,runAddressedCnotCipher_carryReference]
  ring

/-- The local clear data and all original lower output words after the
fourteen uses. The children may be completely arbitrary. -/
noncomputable def originalNodeLocalDecoderData
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (ψ : Children v → ℂ)
    (a : RegisterBasis v 42) (l : SyndromeRetiredBank v) : ℂ :=
  let T := nativeUseLayerTerminalEquiv v split tr Unit
  let ξ := originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)
  nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ
    (T.symm (((fun i j => a (transversalAddress i j)),(fun i j => l (i,j))),()))

/-- The thirty-six original syndrome rows, inverse-CNOT program and
fresh H pairs carry the prepared local amplitude independently of the
untouched coherent input on the physical exterior. -/
noncomputable def originalNodeLocalBellInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v) (ψ : Children v → ℂ)
    (w : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v (SyndromeRetiredBank v)) : ℂ :=
  originalDecoderClearPacked (clearSyndromeContract π s (originalNodeLocalDecoderData split tr π raw b q y ψ))
    (w ∘ Subtype.val,r)

/-- At every weight and for the actual original strict use history,
the original Bell input carries the same untouched amplitude as the
first physical 140-use input. -/
theorem originalNodeArbitraryBellInput_factor
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v) (ψ : Children v → ℂ)
    (c : P.Passive node member → ℂ) :
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ := P.originalNodeClearWorkingInput node member (fun u r => ψ u * c r)
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let L := P.originalDecoderLowerBasis node member
    let E := P.originalNodeDecoderPassiveSpectators node member split tr
    ∀ w (r : OriginalDecoderPadReference v (P.Ext node member)),
      P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π s D) w r =
        originalNodeLocalBellInput split tr π raw b q y s ψ w (r.1,r.2.1,(L r.2.2).1) * c (E r.2.2) := by
  intro T ξ D L E w r
  let f : P.Passive node member → Unit := fun _ => ()
  let ζ := originalNodeBareWorkingColumn v (fun u (_ : Unit) => ψ u)
  have hξ : ξ = fun x => c x.2 * ζ (nativeUseLayerBareMapRef v 0 f x) := by
    funext x
    unfold ξ ζ originalNodeClearWorkingInput originalNodeBareWorkingColumn nativeUseLayerBareMapRef
    dsimp only
    ring
  let T₀ := nativeUseLayerTerminalEquiv v split tr Unit
  have hTerminal (a : NativeUseLayerRegister v split tr N (P.Passive node member)) :
      T₀ (nativeUseLayerMapRef v split tr N f a) = ((T a).1,()) := rfl
  have hRead (w : (Fin 14 → RegisterBasis v 3) × (Fin 14 → RegisterBasis v 6)) (t : P.Passive node member) :
      nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,t)) =
        nativeUseLayerPhysicalClearRead v split tr π raw b q y ζ (T₀.symm (w,())) * c t := by
    rw [hξ,nativeUseLayerPhysical_futureTensor_mulRef]
    let a := T.symm (w,t)
    have h := hTerminal a
    rw [show T a = (w,t) from T.apply_symm_apply _] at h
    have hz : nativeUseLayerMapRef v split tr N f a = T₀.symm (w,()) := T₀.eq_symm_apply.mpr h
    change c a.2 * nativeUseLayerPhysicalClearRead v split tr π raw b q y ζ
      (nativeUseLayerMapRef v split tr N f a) = _
    rw [hz,mul_comm]
    rfl
  let A := originalNodeLocalDecoderData split tr π raw b q y ψ
  have hD : D = fun a r => A a (L r).1 * c (E r) := by
    funext a r
    unfold D originalNodeArbitraryDecoderData
    dsimp only
    rw [hRead]
    have hLower : P.originalUseDecoderLowerBank node member r = fun i j => (L r).1 (i,j) := by
      funext i j
      exact (P.originalDecoderLowerBasis_at node member r i j).symm
    unfold A originalNodeLocalDecoderData
    rw [hLower]
  change originalDecoderClearPacked (clearSyndromeContract π s D) (w ∘ Subtype.val,r) = _
  rw [hD]
  have hS : clearSyndromeContract π s (fun a r => A a (L r).1 * c (E r)) =
      fun a r => clearSyndromeContract π s A a (L r).1 * c (E r) :=
    funext fun a => funext fun r => clearSyndromeContract_mulRef π s (fun r => (L r).1) (fun r => c (E r)) A a r
  rw [hS]
  exact clearPacked_mulRef (fun r => (L r).1) (fun r => c (E r)) (clearSyndromeContract π s A) w r

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
