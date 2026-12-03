import Theorems.Lem_QSampVerif_CCZNativeClearTrajectory

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

/-- Section 10's clear boundary on one invocation, evaluated on a
logical computational-basis vector. -/
noncomputable def nativeUseClearKernel
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (a : Qubits (nativeUseWorkingCount s)) :
    NativeUseRegister v split tr s Unit → ℂ :=
  nativeUseClearBoundary v split tr b s (fun x _ => if x = a then 1 else 0)

theorem nativeUseClearBoundary_sumKernel {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (φ : Qubits (nativeUseWorkingCount s) → Ref → ℂ)
    (x : NativeUseRegister v split tr s Ref) :
    nativeUseClearBoundary v split tr b s φ x =
      ∑ a, nativeUseClearKernel v split tr b s a (x.1,x.2.1,x.2.2.1,()) * φ a x.2.2.2 := by
  simp only [nativeUseClearBoundary, nativeUseClearKernel, encodeRegister, Finset.mul_sum,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The logical registers of all fourteen invocations at a given global
cut, including outputs of the earlier invocations and inputs of later ones. -/
abbrev NativeUseLayerLogical (k : ℕ) := ∀ i : Fin 14, Qubits (nativeUseWorkingCount (nativeUseLayerStage k i))

/-- Load all fourteen canonical encoders on an arbitrary jointly entangled
logical state, with their actual independent resource and retired factors. -/
noncomputable def nativeUseClearLayerEncode {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) (φ : NativeUseLayerLogical k → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr k Ref) : ℂ :=
  ∑ a : NativeUseLayerLogical k, (∏ j, nativeUseClearKernel v split tr (b j) (nativeUseLayerStage k j) (a j) (x.1 j)) *
    φ a x.2

private abbrev LogicalCoord (k : ℕ) (j : Fin 14) :=
  Qubits (nativeUseWorkingCount (nativeUseLayerStage k j))

private abbrev PhysicalCoord (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (j : Fin 14) :=
  NativeUseRegister v split tr (nativeUseLayerStage k j) Unit

/-- Contract the spectators with their own clear encoders, leaving exactly
the addressed logical coordinate unencoded in the conditional reference. -/
noncomputable def nativeUseClearLayerFocus {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) (i : Fin 14)
    (φ : NativeUseLayerLogical k → Ref → ℂ)
    (a : LogicalCoord k i) (x : (∀ j : {j : Fin 14 // j ≠ i}, PhysicalCoord v split tr k j.1) × Ref) : ℂ :=
  ∑ others : ∀ j : {j : Fin 14 // j ≠ i}, LogicalCoord k j.1,
    (∏ j : {j : Fin 14 // j ≠ i},
      nativeUseClearKernel v split tr (b j.1) (nativeUseLayerStage k j.1) (others j) (x.1 j)) *
        φ ((Equiv.piSplitAt i (LogicalCoord k)).symm (a,others)) x.2

/-- Selecting a working invocation from a jointly encoded layer leaves all
the other resource and working registers intact in its coherent reference. -/
theorem nativeUseClearLayerEncode_focus {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) (i : Fin 14)
    (φ : NativeUseLayerLogical k → Ref → ℂ) (x : NativeUseLayerRegister v split tr k Ref) :
    nativeUseClearLayerEncode v split tr b k φ x =
      nativeUseClearBoundary v split tr (b i) (nativeUseLayerStage k i)
        (nativeUseClearLayerFocus v split tr b k i φ)
        ((x.1 i).1,(x.1 i).2.1,(x.1 i).2.2.1,(fun j : {j : Fin 14 // j ≠ i} => x.1 j.1),x.2) := by
  rw [nativeUseClearBoundary_sumKernel]
  unfold nativeUseClearLayerEncode nativeUseClearLayerFocus
  let E := Equiv.piSplitAt i (LogicalCoord k)
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro rest _
  let keys := E.symm (a,rest)
  let f (j : Fin 14) := nativeUseClearKernel v split tr (b j) (nativeUseLayerStage k j) (keys j) (x.1 j)
  have hf : (∏ j, f j) = f i * ∏ j : {j : Fin 14 // j ≠ i}, f j.1 := by
    rw [Fintype.prod_eq_mul_prod_compl i]
    congr 1
    exact Finset.prod_subtype _ (by simp) f
  change (∏ j, f j) * φ keys x.2 = _
  rw [hf]
  have hE := E.apply_symm_apply (a,rest)
  have head : keys i = a := congrArg Prod.fst hE
  have tail (j : {j : Fin 14 // j ≠ i}) : keys j.1 = rest j := congrFun (congrArg Prod.snd hE) j
  simp only [f, head, tail, mul_assoc]
  rfl

/-- Transport the working and physical boundary types along the same
chronological stage equality. -/
theorem nativeUseClearBoundary_cast {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) {s t : Fin 11} (h : s = t)
    (φ : Qubits (nativeUseWorkingCount s) → Ref → ℂ) (x : NativeUseRegister v split tr s Ref) :
    nativeUseClearBoundary v split tr b s φ x =
      nativeUseClearBoundary v split tr b t
        (fun z r => φ (cast (congrArg (fun j => Qubits (nativeUseWorkingCount j)) h.symm) z) r)
        (cast (congrArg (fun j => NativeUseRegister v split tr j Ref) h) x) := by
  cases h
  rfl

/-- Adding the unmodified private reference commutes with a stage cast. -/
theorem nativeRegister_cast_attach {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    {s t : Fin 11} (h : s = t) (x : NativeUseRegister v split tr s Unit) (r : Ref) :
    cast (congrArg (fun j => NativeUseRegister v split tr j Ref) h) (x.1,x.2.1,x.2.2.1,r) =
      let y := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) x
      (y.1,y.2.1,y.2.2.1,r) := by
  cases h
  rfl

/-- The literal scheduled focus preserves the physical register of every
spectator and transports just the addressed invocation to the cut type. -/
theorem nativeUseLayerInputEquiv_focus_apply {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : Fin (14*10)) (x : NativeUseLayerRegister v split tr k Ref) :
    let i := (nativeUseLayerAddress k).1
    let y := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) (nativeUseLayerStage_before k)) (x.1 i)
    nativeUseLayerInputEquiv v split tr Ref k x =
      (y.1,y.2.1,y.2.2.1,(fun j : {j : Fin 14 // j ≠ i} => x.1 j.1),x.2) := rfl

/-- Address-specific ideal working state with all other invocations
contracted into its private reference, in the actual loaded basis. -/
noncomputable def nativeUseClearLayerInputFocus {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) (φ : NativeUseLayerLogical k → Ref → ℂ)
    (a : Qubits (nativeUseWorkingCount (nativeUseLayerAddress k).2.castSucc))
    (x : NativeUseLayerSpectators v split tr k Ref) : ℂ :=
  nativeUseClearLayerFocus v split tr b k (nativeUseLayerAddress k).1 φ
    (cast (congrArg (fun j => Qubits (nativeUseWorkingCount j)) (nativeUseLayerStage_before k).symm) a) x

/-- The actual globally initialized encoding supplies the local canonical
working state at any selected chronological native boundary. -/
theorem nativeUseClearLayerEncode_inputEquiv {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) (φ : NativeUseLayerLogical k → Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let D := nativeUseLayerInputEquiv v split tr Ref k
    nativeUseClearLayerEncode v split tr b k φ =
      (nativeUseClearBoundary v split tr (b i) s.castSucc (nativeUseClearLayerInputFocus v split tr b k φ)) ∘ D := by
  dsimp only
  funext x
  rw [nativeUseClearLayerEncode_focus v split tr b k (nativeUseLayerAddress k).1 φ x]
  rw [nativeUseClearBoundary_cast v split tr _ (nativeUseLayerStage_before k)]
  rw [nativeRegister_cast_attach v split tr (nativeUseLayerStage_before k)]
  exact congrArg (nativeUseClearBoundary v split tr (b (nativeUseLayerAddress k).1) _
    (nativeUseClearLayerInputFocus v split tr b k φ)) (nativeUseLayerInputEquiv_focus_apply v split tr k x).symm

end QSampVerif.CCZInjection
