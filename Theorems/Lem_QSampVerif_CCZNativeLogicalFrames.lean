import Theorems.Lem_QSampVerif_CCZNativeClearFrames
import Theorems.Lem_QSampVerif_CCZNativePlacedReadFactor

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

/-- Apply physical packet pads to the clear, coherently encoded working
register, carrying an arbitrary spectator without tracing it out. -/
theorem packetBankPadMatrix_tensor_encodeRegister {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n)
    (φ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    ((packetBankPadMatrix π key ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ
      (fun x : RegisterBasis v n × Ref => encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2)) (a,r) =
      encodeRegister v n π key φ a r := by
  let P := packetBankPadMatrix π key
  let ψ (a : RegisterBasis v n) (r : Ref × Unit) :=
    encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r.1
  exact (mulVec_tensoredIdentity P ψ a r ()).trans
    ((packetBankPadMatrix_mulVec π key (fun a => ψ a (r,())) a).trans
      (applyRegisterPads_encodeRegister π key φ a r))

/-- Undo the working-register frame by its adjoint even when the encoded
working register is coherently entangled with another register. -/
theorem packetBankPadMatrix_adj_tensor_decodeFrame {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n)
    (φ : Qubits n → Ref → ℂ) :
    ((packetBankPadMatrix π key)ᴴ ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ
      (fun x : RegisterBasis v n × Ref => encodeRegister v n π key φ x.1 x.2) =
      (fun x : RegisterBasis v n × Ref => encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2) := by
  let P := packetBankPadMatrix π key
  let ψ (x : RegisterBasis v n × Ref) := encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
  have h : (fun x : RegisterBasis v n × Ref => encodeRegister v n π key φ x.1 x.2) =
      (P ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ ψ := by
    funext x
    exact (packetBankPadMatrix_tensor_encodeRegister v n π key φ x.1 x.2).symm
  rw [h, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hP : Pᴴ * P = 1 := mul_eq_one_comm.mp (packetBankPadMatrix_mul_conjTranspose π key)
  rw [hP, Matrix.one_kronecker_one, Matrix.one_mulVec]

private theorem encodeRegister_logicalCNOT_clear {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (φ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    physicalCNOTAt select (encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ) a r =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalCNOTAt select φ) a r := by
  rw [physicalCNOTAt_factor]
  have hk : registerCNOTKeys select (fun _ => (⟨0,0⟩ : Pad (Positions v))) = fun _ => ⟨0,0⟩ := by
    funext j
    by_cases h : j ∈ Set.range select
    · obtain ⟨k,rfl⟩ := h
      fin_cases k <;> simp [registerCNOTKeys, cnotPadUpdate]
    · exact selectedRegister_symm_unused select _ _ ⟨j,h⟩
  rw [hk]

/-- The clear logical prelude obeys the same first two CNOT address lists
as the native six-wire physical prelude. Later cuts have empty preludes. -/
noncomputable def nativeUseClearLogicalPrelude {Ref : Type*} (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ :=
  if h₀ : s = 0 then by
    subst s
    exact logicalCNOTAt (useAddressPair 1 4 (n := 6) (by decide))
      (logicalCNOTAt (useAddressPair 0 3 (n := 6) (by decide)) φ)
  else if h₁ : s = 1 then by
    subst s
    exact logicalCNOTAt (useAddressPair 5 2 (n := 6) (by decide)) φ
  else φ

private theorem nativeUseCutPrelude_other {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (h₀ : s ≠ 0) (h₁ : s ≠ 1) : nativeUseCutPrelude v split tr s Ref = Equiv.refl _ := by
  fin_cases s
  · exact False.elim (h₀ rfl)
  · exact False.elim (h₁ rfl)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The clear physical cut prelude is the encoded logical prelude, on the
actual working wire addresses and with an arbitrary coherent resource tail. -/
theorem nativeUseCutPreludeMatrix_encoded {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) →
      (NativeUseResourceTail v split tr s (10-s) × (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref)) → ℂ) :
    let n := nativeUseWorkingCount s.castSucc
    let ψ := fun x : NativeUseRegister v split tr s.castSucc Ref =>
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
    nativeUseCutPreludeMatrix v split tr s *ᵥ ψ =
      (fun x : NativeUseRegister v split tr s.castSucc Ref =>
        encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseClearLogicalPrelude s φ) x.1 x.2) := by
  dsimp only
  funext x
  rw [nativeUseCutPreludeMatrix]
  simp only [Matrix.permMatrix_mulVec]
  by_cases h₀ : s = 0
  · subst s
    let p := useAddressPair 0 3 (n := 6) (by decide)
    let q := useAddressPair 1 4 (n := 6) (by decide)
    let A := NativeUseResourceTail v split tr (0 : Fin 10) (10-(0 : Fin 10).val) ×
      (RegisterBasis v (nativeUseLowerCount (0 : Fin 10).castSucc) × Ref)
    let enc := encodeRegister (Ref := A) v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    change physicalCNOTAt q (physicalCNOTAt p (enc φ)) x.1 x.2 = enc (logicalCNOTAt q (logicalCNOTAt p φ)) x.1 x.2
    have hp : physicalCNOTAt p (enc φ) = enc (logicalCNOTAt p φ) := by
      funext a r
      exact encodeRegister_logicalCNOT_clear p φ a r
    rw [hp]
    exact encodeRegister_logicalCNOT_clear q (logicalCNOTAt p φ) x.1 x.2
  by_cases h₁ : s = 1
  · subst s
    let q := useAddressPair 5 2 (n := 6) (by decide)
    let A := NativeUseResourceTail v split tr (1 : Fin 10) (10-(1 : Fin 10).val) ×
      (RegisterBasis v (nativeUseLowerCount (1 : Fin 10).castSucc) × Ref)
    let enc := encodeRegister (Ref := A) v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    change physicalCNOTAt q (enc φ) x.1 x.2 = enc (logicalCNOTAt q φ) x.1 x.2
    exact encodeRegister_logicalCNOT_clear q φ x.1 x.2
  rw [nativeUseCutPrelude_other v split tr s h₀ h₁]
  simp only [Equiv.coe_refl, Function.comp_id, nativeUseClearLogicalPrelude, dif_neg h₀, dif_neg h₁]

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Apply the actual clear physical read to the exact prelude-amended
state, using the original dependent input and output routing equivalences. -/
theorem nativeUsePlacedClearPrepare_route_mulVec {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (w : Fin ((nativeUseLayerGroup s).width v) → ZMod 2) (out : NativeUseRegister v split tr s.succ Ref) :
    let E := nativeUseCutLoadEquiv v split tr s Ref
    let S := nativeUseCutSurvivorEquiv v split tr s Ref
    let g := nativeUseLayerGroup s
    let a := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
      v split tr (Equiv.refl _) g default default 0
    (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (w,out) =
      (a.prepare *ᵥ ((nativeUseCutPreludeMatrix v split tr s *ᵥ ψ) ∘ E.symm))
        (nativeUseGroupClearWordEquiv v π g w,S.symm out) := by
  dsimp only
  rw [nativeUsePlacedClearPrepare_eq_routed_mul_prelude, ← Matrix.mulVec_mulVec]
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := nativeUseCutSurvivorEquiv v split tr s Ref
  let T := nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)
  let a := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr (Equiv.refl _) (nativeUseLayerGroup s) default default 0
  let χ := nativeUseCutPreludeMatrix v split tr s *ᵥ ψ
  change ((a.prepare.submatrix (T.prodCongr S.symm) E) *ᵥ χ) (w,out) = _
  rw [Matrix.submatrix_mulVec_equiv]
  rfl

end QSampVerif.CCZInjection
