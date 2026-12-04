import Theorems.Lem_QSampVerif_CCZNativeOriginalLoadedInitialPad
import Theorems.Lem_QSampVerif_CCZNativeLayerEntangledCanon

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix Kronecker

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

/-- Put the logical six-bit input of each of the original fourteen
invocations in its common row type, in original chronological order. -/
def nativeUseLayerInitialLogicalEquiv :
    NativeUseLayerLogical 0 ≃ (Fin 14 → Qubits 6) :=
  Equiv.piCongrRight fun i =>
    Equiv.cast (congrArg (fun s : Fin 11 => Qubits (nativeUseWorkingCount s)) (nativeUseLayerStage_initial i))

private theorem nativeUseClearInitialKernel {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (s : Fin 11) (hs : s = 0) (a : Qubits (nativeUseWorkingCount s))
    (x : NativeUseRegister v split tr s Unit) :
    let y := Equiv.cast (congrArg (fun j => NativeUseRegister v split tr j Unit) hs) x
    let d := Equiv.cast (congrArg (fun j : Fin 11 => Qubits (nativeUseWorkingCount j)) hs) a
    nativeUseClearKernel v split tr b s a x =
      nativeUseClearResourceTail v split tr b 0 10 y.2.1 *
        ∏ j : Fin 6, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (d j) (y.1 j) := by
  subst s
  change nativeUseClearResourceTail v split tr b 0 10 x.2.1 * 1 *
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun z (_ : Unit) => if z = a then 1 else 0) x.1 () =
    nativeUseClearResourceTail v split tr b 0 10 x.2.1 *
      ∏ j : Fin 6, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (a j) (x.1 j)
  simp only [mul_one,encodeRegister,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- One loaded input column in the original physical resource chart,
with the original groupwise resource product and all six clear operands. -/
noncomputable def nativeUseLayerInitialClearColumn (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (a : Qubits 6)
    (x : RegisterBasis v 6 × Tail v split tr) : ℂ :=
  nativeUseClearResourceTail v split tr b 0 10 x.2 *
    ∏ j : Fin 6, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (a j) (x.1 j)

/-- The exact all-use clear initialization is a coherent sum over the
independent physical columns with the same arbitrary joint reference. -/
theorem nativeUseClearLayerEncode_initial {v : ℕ} {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (φ : (Fin 14 → Qubits 6) → Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    nativeUseClearLayerEncode v split tr b 0 (fun a r => φ (nativeUseLayerInitialLogicalEquiv a) r) x =
      ∑ a : Fin 14 → Qubits 6, (∏ i, nativeUseLayerInitialClearColumn v split tr (b i) (a i) ((E x).1 i)) *
        φ a (E x).2 := by
  intro E
  let L := nativeUseLayerInitialLogicalEquiv
  unfold nativeUseClearLayerEncode
  have hAt (a : NativeUseLayerLogical 0) (i : Fin 14) :
      nativeUseClearKernel v split tr (b i) (nativeUseLayerStage 0 i) (a i) (x.1 i) =
        nativeUseLayerInitialClearColumn v split tr (b i) (L a i) ((E x).1 i) :=
    nativeUseClearInitialKernel split tr (b i) (nativeUseLayerStage 0 i) (nativeUseLayerStage_initial i) (a i) (x.1 i)
  simp only [hAt]
  change (∑ a, (∏ i, nativeUseLayerInitialClearColumn v split tr (b i) (L a i) ((E x).1 i)) * φ (L a) (E x).2) = _
  exact L.sum_comp (fun a => (∏ i, nativeUseLayerInitialClearColumn v split tr (b i) (a i) ((E x).1 i)) * φ a (E x).2)

end QSampVerif.CCZInjection
