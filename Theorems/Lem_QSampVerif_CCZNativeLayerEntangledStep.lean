import Theorems.Lem_QSampVerif_CCZNativeLayerEntangledCanon
import Theorems.Lem_QSampVerif_CCZNativeGroupedLogicalLinearity
import Theorems.Lem_QSampVerif_CCZNativeLayerClearTransition

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 500000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev LogicalAt (s : Fin 11) := Qubits (nativeUseWorkingCount s)
private abbrev Off (k : Fin (14*10)) := {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1}
private abbrev BeforeLogical (k : Fin (14*10)) := ∀ j : Off k, LogicalAt (nativeUseLayerStage k j.1)
private abbrev AfterLogical (k : Fin (14*10)) := ∀ j : Off k, LogicalAt (nativeUseLayerStage (k.val+1) j.1)
private abbrev AfterPhysical (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : Fin (14*10)) := ∀ j : Off k, NativeUseRegister v split tr (nativeUseLayerStage (k.val+1) j.1) Unit

private def otherLogicalPorts (k : Fin (14*10)) : AfterLogical k ≃ BeforeLogical k :=
  Equiv.piCongrRight fun j => Equiv.cast (congrArg LogicalAt (nativeUseLayerStage_other k j.1 j.2))

private def otherPhysicalPorts (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : Fin (14*10)) (x : AfterPhysical v split tr k) :
    ∀ j : Off k, NativeUseRegister v split tr (nativeUseLayerStage k j.1) Unit :=
  fun j => cast (congrArg (fun s => NativeUseRegister v split tr s Unit)
    (nativeUseLayerStage_other k j.1 j.2)) (x j)

/-- The output focus keeps the prior spectator types and transports only
the addressed invocation to the later local cut. -/
theorem nativeUseLayerOutputEquiv_focus_apply {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : Fin (14*10)) (x : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    let i := (nativeUseLayerAddress k).1
    let y := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) (nativeUseLayerStage_after k)) (x.1 i)
    nativeUseLayerOutputEquiv v split tr Ref k x =
      (y.1,y.2.1,y.2.2.1,otherPhysicalPorts v split tr k (fun j => x.1 j.1),x.2) := rfl

private def activeBeforeLogical (k : Fin (14*10)) (a : LogicalAt (nativeUseLayerAddress k).2.castSucc) :
    LogicalAt (nativeUseLayerStage k (nativeUseLayerAddress k).1) :=
  cast (congrArg LogicalAt (nativeUseLayerStage_before k).symm) a

private def activeAfterLogical (k : Fin (14*10))
    (a : LogicalAt (nativeUseLayerStage (k.val+1) (nativeUseLayerAddress k).1)) :
    LogicalAt (nativeUseLayerAddress k).2.succ :=
  cast (congrArg LogicalAt (nativeUseLayerStage_after k)) a

private noncomputable def physicalKernelAfter (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (x : AfterPhysical v split tr k) (f : AfterLogical k) :=
  ∏ j : Off k, nativeUseClearKernel v split tr (b j.1) (nativeUseLayerStage (k.val+1) j.1) (f j) (x j)

private noncomputable def otherKernelBefore (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (x : AfterPhysical v split tr k) (f : BeforeLogical k) :=
  ∏ j : Off k, nativeUseClearKernel v split tr (b j.1) (nativeUseLayerStage k j.1)
    (f j) (otherPhysicalPorts v split tr k x j)

private theorem transportKernel (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) {s t : Fin 11} (h : s = t)
    (f : LogicalAt s) (x : NativeUseRegister v split tr s Unit) :
    nativeUseClearKernel v split tr b s f x = nativeUseClearKernel v split tr b t
      (cast (congrArg LogicalAt h) f) (cast (congrArg (fun s => NativeUseRegister v split tr s Unit) h) x) := by
  cases h
  rfl

private theorem otherKernel_transport (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (x : AfterPhysical v split tr k) (f : BeforeLogical k) :
    physicalKernelAfter v split tr b k x ((otherLogicalPorts k).symm f) =
      otherKernelBefore v split tr b k x f := by
  unfold physicalKernelAfter otherKernelBefore
  apply Finset.prod_congr rfl
  intro j _
  have hh := congrFun ((otherLogicalPorts k).apply_symm_apply f) j
  change cast (congrArg LogicalAt (nativeUseLayerStage_other k j.1 j.2)) (((otherLogicalPorts k).symm f) j) =
    f j at hh
  exact (transportKernel v split tr (b j.1) (nativeUseLayerStage_other k j.1 j.2) _ _).trans
    (congrArg (fun z => nativeUseClearKernel v split tr (b j.1) (nativeUseLayerStage k j.1) z
      (otherPhysicalPorts v split tr k x j)) hh)

/-- The logical action of the addressed group on the arbitrary jointly
entangled layer. Only its own logical coordinate is sent through the
ten-group program, with the remaining registers carried as spectators. -/
noncomputable def nativeUseLayerGroupedLogicalStep {Ref : Type*}
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (φ : NativeUseLayerLogical k → Ref → ℂ) (z : NativeUseLayerLogical (k.val+1)) (r : Ref) : ℂ :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let rest := otherLogicalPorts k (fun j => z j.1)
  let ψ a := φ ((Equiv.piSplitAt i (fun j => LogicalAt (nativeUseLayerStage k j))).symm (activeBeforeLogical k a,rest))
  nativeUseGroupedLogicalStep (b i) s ψ (activeAfterLogical k (z i)) r

private theorem nativeUseClearLayerFocus_after {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) (φ : NativeUseLayerLogical k → Ref → ℂ)
    (a : LogicalAt (nativeUseLayerStage (k.val+1) (nativeUseLayerAddress k).1))
    (x : AfterPhysical v split tr k) (r : Ref) :
    nativeUseClearLayerFocus v split tr b (k.val+1) (nativeUseLayerAddress k).1
        (nativeUseLayerGroupedLogicalStep b k φ) a (x,r) =
      nativeUseGroupedLogicalStep (b (nativeUseLayerAddress k).1) (nativeUseLayerAddress k).2
        (nativeUseClearLayerInputFocus v split tr b k φ) (activeAfterLogical k a)
        (otherPhysicalPorts v split tr k x,r) := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := Equiv.piSplitAt i (fun j => LogicalAt (nativeUseLayerStage (k.val+1) j))
  let D := Equiv.piSplitAt i (fun j => LogicalAt (nativeUseLayerStage k j))
  let F := otherLogicalPorts k
  let data := activeAfterLogical k a
  let ψ (f : BeforeLogical k) (z : LogicalAt s.castSucc) := φ (D.symm (activeBeforeLogical k z,f))
  let g (f : BeforeLogical k) (y : NativeUseLayerSpectators v split tr k Ref) :=
    ∏ j : Off k, nativeUseClearKernel v split tr (b j.1) (nativeUseLayerStage k j.1) (f j) (y.1 j)
  have hMove (f : BeforeLogical k) :
      nativeUseLayerGroupedLogicalStep b k φ (E.symm (a,F.symm f)) r =
        nativeUseGroupedLogicalStep (b i) s (ψ f) data r := by
    let z := E.symm (a,F.symm f)
    have hZ := E.apply_symm_apply (a,F.symm f)
    have hAct : z i = a := congrArg Prod.fst hZ
    have hRest : (fun j : Off k => z j.1) = F.symm f := congrArg Prod.snd hZ
    change nativeUseGroupedLogicalStep (b i) s
      (ψ (F (fun j : Off k => z j.1))) (activeAfterLogical k (z i)) r = _
    rw [hAct,hRest,Equiv.apply_symm_apply]
  change (∑ f : AfterLogical k,
    physicalKernelAfter v split tr b k x f * nativeUseLayerGroupedLogicalStep b k φ (E.symm (a,f)) r) = _
  rw [← Equiv.sum_comp F.symm]
  have hTransport (f : BeforeLogical k) : physicalKernelAfter v split tr b k x (F.symm f) =
      otherKernelBefore v split tr b k x f := otherKernel_transport v split tr b k x f
  simp only [hMove, hTransport]
  exact (congrFun (congrFun (nativeUseGroupedLogicalStep_weightedSum (b i) s ψ Prod.snd g)
    data) (otherPhysicalPorts v split tr k x,r)).symm

/-- Reassembly in the actual output coordinate map agrees with the canonical
jointly entangled next boundary, with no change to the other thirteen encoders. -/
theorem nativeUseClearLayerEncode_outputEquiv {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) (φ : NativeUseLayerLogical k → Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    nativeUseClearLayerEncode v split tr b (k.val+1) (nativeUseLayerGroupedLogicalStep b k φ) =
      (nativeUseClearBoundary v split tr (b i) s.succ
        (nativeUseGroupedLogicalStep (b i) s (nativeUseClearLayerInputFocus v split tr b k φ))) ∘ E := by
  dsimp only
  funext x
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerOutputEquiv v split tr Ref k
  let tail := fun j : Off k => x.1 j.1
  let rest := otherPhysicalPorts v split tr k tail
  let F := nativeUseGroupedLogicalStep (b i) s (nativeUseClearLayerInputFocus v split tr b k φ)
  rw [nativeUseClearLayerEncode_focus v split tr b (k.val+1) i]
  rw [nativeUseClearBoundary_cast v split tr _ (nativeUseLayerStage_after k)]
  rw [nativeRegister_cast_attach v split tr (nativeUseLayerStage_after k)]
  let y := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) (nativeUseLayerStage_after k)) (x.1 i)
  have hX : E x = (y.1,y.2.1,y.2.2.1,rest,x.2) := nativeUseLayerOutputEquiv_focus_apply v split tr k x
  simp only [Function.comp_apply]
  rw [show nativeUseLayerOutputEquiv v split tr Ref k x = (y.1,y.2.1,y.2.2.1,rest,x.2) from hX]
  unfold nativeUseClearBoundary encodeRegister
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have ha : activeAfterLogical k (cast (congrArg LogicalAt (nativeUseLayerStage_after k).symm) a) = a := by
    have e := (Equiv.cast (congrArg LogicalAt (nativeUseLayerStage_after k))).apply_symm_apply a
    exact e
  have hFocus := (nativeUseClearLayerFocus_after v split tr b k φ
    (cast (congrArg LogicalAt (nativeUseLayerStage_after k).symm) a) tail x.2).trans
      (congrArg (fun z => F z (rest,x.2)) ha)
  rw [hFocus]

private abbrev NativeWord (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The full entangled initialized layer is closed under each original
low-weight decoded physical transition. The actual grouped logical step
changes only its addressed invocation. -/
theorem nativeUseLayerEntangledStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (q : NativeWord v k × NativeWord v k) (w : NativeWord v k)
    (φ : NativeUseLayerLogical k → Ref → ℂ)
    (hW : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let K := nativeUseLayerWordEquiv v k
    let q' := (K.prodCongr K) q
    let gain := nativeUseGroupGain v split tr π (b i) (nativeUseLayerGroup s) q' (K w)
    measuredWordSlice (w+q.1) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ
      nativeUseClearLayerEncode v split tr b k φ) =
      gain • nativeUseClearLayerEncode v split tr b (k.val+1) (nativeUseLayerGroupedLogicalStep b k φ) := by
  dsimp only
  rw [nativeUseClearLayerEncode_inputEquiv v split tr b k φ]
  have h := nativeUseLayerClearStep v split tr π raw b k q w
    (nativeUseClearLayerInputFocus v split tr b k φ) hW hLow
  exact h.trans (congrArg (fun x => _ • x) (nativeUseClearLayerEncode_outputEquiv v split tr b k φ).symm)

end QSampVerif.CCZInjection
