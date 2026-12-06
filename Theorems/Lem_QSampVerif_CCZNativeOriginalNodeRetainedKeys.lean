import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePauliTape
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActivePads

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

attribute [local irreducible] originalNodeSyndromeKeys originalDecoderInputPadTape nativeCCZOriginalLayerTapeEquiv

variable {v depth : ℕ}

private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellTape (v : ℕ) := FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11
private abbrev UseTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev OriginalKeys (v : ℕ) :=
  (Fin 14 → OriginalUsePads v) × (SyndromeRegisters (Pad (Positions v)) × DecoderPairKeys v)

/-- The whole original node pad tape, retaining the next node's actual
three output keys and exposing the independent discarded key bank. -/
noncomputable def originalNodeRetainedTapeEquiv (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) :
    OriginalKeys v ≃ UseTape v × ((Word v × Word v) × (BellTape v ×
      (Lower v × ((OriginalDecoderInactiveSlot → Pad (Positions v)) × RegisterKeys v 3)))) :=
  (originalNodePauliTapeEquiv π split tr b).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
      ((Equiv.refl _).prodCongr (originalDecoderFinalActivePadTape π bell)))))

theorem originalNodeRetainedTapeEquiv_active (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (p : OriginalKeys v) :
    (originalNodeRetainedTapeEquiv π split tr b bell p).2.2.2.2.2 =
      (originalDecoderFinalActivePadTape π bell (originalNodePauliTapeEquiv π split tr b p).2.2.2.2).2 := by
  rfl

/-- The final pad split leaves all three consumed read tables in place. -/
theorem originalNodeRetainedTape_readMasks (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (p : OriginalKeys v) :
    let t := originalNodeRetainedTapeEquiv π split tr b bell p
    let s := originalNodePauliTapeEquiv π split tr b p
    t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ t.2.2.1 = s.2.2.1 :=
  ⟨rfl,rfl,rfl⟩

/-- Recover the original inputs from independent chronological fibers
by reversing the decoder, syndrome and use key updates. -/
theorem originalNodeRetainedTapeEquiv_symm (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (u : UseTape v) (s : Word v × Word v) (d : BellTape v) (r : Lower v)
    (i : OriginalDecoderInactiveSlot → Pad (Positions v)) (p : RegisterKeys v 3) :
    let last := (originalDecoderFinalActivePadTape π bell).symm (i,p)
    let pair := (originalDecoderInputPadTape v).symm (d,last)
    let syn := (nativeOriginalSyndromePadTape v).symm (s,pair.1)
    let use := (nodeSyndromeInputKeyEquiv v).symm syn
    let old := (nativeCCZOriginalLayerTapeEquiv π split tr b).symm (u,use.1,r)
    (originalNodeRetainedTapeEquiv π split tr b bell).symm (u,s,d,r,i,p) = (old,use.2,pair.2) := by
  intro last pair syn use old
  let E := nativeCCZOriginalLayerTapeEquiv π split tr b
  let C := originalDecoderInputPadTape v
  let L := originalDecoderFinalActivePadTape π bell
  let T := originalNodeRetainedTapeEquiv π split tr b bell
  have hUse : E old = (u,use.1,r) := E.apply_symm_apply _
  have hKey : interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v use.1) use.2 = syn :=
    (nodeSyndromeInputKeyEquiv_apply use.1 use.2).symm.trans
      ((nodeSyndromeInputKeyEquiv v).apply_symm_apply syn)
  have hSyn := nativeOriginalSyndromePadTape_symm (v := v) (s,pair.1)
  change (nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys syn)),
      syndromeDataKeys (runSyndromeKeys syn)) = (s,pair.1) at hSyn
  have hBell : C pair = (d,last) := C.apply_symm_apply _
  have hLast : L last = (i,p) := L.apply_symm_apply _
  have hTape := originalNodePauliTapeEquiv_apply π split tr b old use.2 pair.2
  dsimp only at hTape
  change originalNodePauliTapeEquiv π split tr b (old,use.2,pair.2) =
    ((E old).1,
      nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys
        (interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v (E old).2.1) use.2))),
      (C (syndromeDataKeys (runSyndromeKeys (interleaveSyndromeKeys
        (nativeUseLayerSyndromeKeys v (E old).2.1) use.2)),pair.2)).1,
      (E old).2.2,
      (C (syndromeDataKeys (runSyndromeKeys (interleaveSyndromeKeys
        (nativeUseLayerSyndromeKeys v (E old).2.1) use.2)),pair.2)).2) at hTape
  have hs₁ : nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys syn)) = s := congrArg Prod.fst hSyn
  have hs₂ : syndromeDataKeys (runSyndromeKeys syn) = pair.1 := congrArg Prod.snd hSyn
  rw [hUse,hKey,hs₁,hs₂,Prod.eta pair,hBell] at hTape
  apply T.injective
  rw [T.apply_symm_apply]
  unfold T originalNodeRetainedTapeEquiv
  simp only [Equiv.trans_apply,hTape,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]
  change (u,s,d,r,i,p) = (u,s,d,r,L last)
  rw [hLast]

/-- Average the original joint pad tape with all guards still in the
integrand. The new coordinates expose the three chronological read
histories, everything retired at this node, and the original live
three-packet key supplied to its parent. -/
theorem originalNodeRetainedTape_average {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (f : OriginalKeys v → A) :
    let E := originalNodeRetainedTapeEquiv π split tr b bell
    let U := UseTape v
    let S := Word v × Word v
    let D := BellTape v
    let R := Lower v
    let I := OriginalDecoderInactiveSlot → Pad (Positions v)
    let L := RegisterKeys v 3
    (Fintype.card (OriginalKeys v) : ℂ)⁻¹ • (∑ p : OriginalKeys v, f p) =
      ((Fintype.card U : ℂ) * (Fintype.card S : ℂ) * (Fintype.card D : ℂ) * (Fintype.card R : ℂ) *
        (Fintype.card I : ℂ) * (Fintype.card L : ℂ))⁻¹ •
        ∑ u : U, ∑ s : S, ∑ d : D, ∑ r : R, ∑ i : I, ∑ l : L, f (E.symm (u,s,d,r,i,l)) := by
  intro E U S D R I L
  have h := Equiv.sum_comp E.symm f
  rw [← h,Fintype.card_congr E]
  dsimp only [U,S,D,R,I,L]
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_assoc]

attribute [local irreducible] originalNodeRetainedTapeEquiv originalDecoderFinalActivePadTape
  originalNodePauliTapeEquiv originalDecoderFinalKeys decoderFramePrefix

/-- The actual strict original terminal decoder table uses the same
parent input key extracted by the whole native node tape. -/
theorem originalNodeRetainedTape_decrypt (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3)
    (raw : Fin 11 → BellRecord v) (bell : Fin 11 → BellLabel) :
    let key := runThreeBlockCnotKeys outerDecoderGates
      (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child b)))
    let aux := originalNodeDecoderKeys K
    let tape := originalNodeRetainedTapeEquiv π split tr b bell
      (originalNodeUsePads node member tr K child,originalNodeCheckKeys K,aux)
    decodeBellPairs v 11 π (fun j => key (decoderHData j)) (fun j => (aux j).1) raw = some bell →
    ∃ (final : RegisterKeys v 42) (s : ℂ), decoderFramePrefix π aux raw key 11 = some (final,s) ∧
      tape.2.2.2.2.2 = final ∘ firstCandidateAddress := by
  intro key aux tape hDecode
  obtain ⟨s,hs⟩ := decoderFramePrefix_originalDecoderFinalKeys π key aux raw bell hDecode
  refine ⟨originalDecoderFinalKeys π (fun j => key j.val,fun j => (aux j).2) bell,s,hs,?_⟩
  let p := originalNodeUsePads node member tr K child
  let v₀ := nativeCCZOriginalLayerTapeEquiv π split tr b p
  let e := originalNodePauliTapeEquiv π split tr b
  let k := runSyndromeKeys (interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v v₀.2.1) (originalNodeCheckKeys K))
  let out := originalDecoderInputPadTape v (syndromeDataKeys k,aux)
  have hTape := originalNodePauliTapeEquiv_apply π split tr b p (originalNodeCheckKeys K) aux
  change e (p,originalNodeCheckKeys K,aux) =
    (v₀.1,nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys k),out.1,v₀.2.2,out.2) at hTape
  have hAux : (e (p,originalNodeCheckKeys K,aux)).2.2.2.2 = out.2 :=
    congrArg (fun x => x.2.2.2.2) hTape
  have hActive := originalNodeRetainedTapeEquiv_active π split tr b bell (p,originalNodeCheckKeys K,aux)
  change tape.2.2.2.2.2 =
    (originalDecoderFinalActivePadTape π bell (e (p,originalNodeCheckKeys K,aux)).2.2.2.2).2 at hActive
  have hk : k = runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child b) :=
    congrArg runSyndromeKeys (originalNodePauliTape_syndromeKeys node member π split tr b K child)
  have h := congrArg (fun a => (originalDecoderInputPadTape v (syndromeDataKeys a,aux)).2) hk
  change out.2 =
    (originalDecoderInputPadTape v (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child b)),aux)).2 at h
  rw [originalDecoderInputPadTape_apply] at h
  change out.2 = (fun j => key j.val,fun j => (aux j).2) at h
  calc
    tape.2.2.2.2.2 = (originalDecoderFinalActivePadTape π bell (e (p,originalNodeCheckKeys K,aux)).2.2.2.2).2 := hActive
    _ = (originalDecoderFinalActivePadTape π bell out.2).2 := congrArg (fun a => (originalDecoderFinalActivePadTape π bell a).2) hAux
    _ = originalDecoderFinalKeys π out.2 bell ∘ firstCandidateAddress := originalDecoderFinalActivePadTape_key π out.2 bell
    _ = _ := congrArg (fun a => originalDecoderFinalKeys π a bell ∘ firstCandidateAddress) h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
