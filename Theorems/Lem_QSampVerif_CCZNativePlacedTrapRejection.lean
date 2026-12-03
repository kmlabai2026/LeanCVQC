import Theorems.Lem_QSampVerif_CCZNativeLoadedTrapRejection
import Theorems.Lem_QSampVerif_CCZNativeClearSteps

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private theorem lowerWidth (s : Fin 11) : (nativeUseLowerCount s / 2) * 2 = nativeUseLowerCount s := by
  fin_cases s <;> decide

private theorem loadedWidth (s : Fin 10) : nativeUseWorkingCount s.castSucc =
    nativeUseLoadedWorkingCount (nativeUseLayerGroup s) := by
  fin_cases s <;> rfl

private theorem prelude_mulRef {A B : Type*} (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → B → ℂ) (proj : A → B) (g : A → ℂ) :
    nativeUseClearLogicalPrelude s (fun a r => g r * φ a (proj r)) =
      fun a r => g r * nativeUseClearLogicalPrelude s φ a (proj r) := by
  fin_cases s <;> rfl

private theorem nativeUseClearBoundary_prelude {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    nativeUseCutPreludeMatrix (Ref := Ref) v split tr s *ᵥ nativeUseClearBoundary v split tr b s.castSucc φ =
      nativeUseClearBoundary v split tr b s.castSucc (nativeUseClearLogicalPrelude s φ) := by
  let n := nativeUseWorkingCount s.castSucc
  let A := NativeUseResourceTail v split tr s (10-s) ×
    (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref)
  let p (x : A) := x.2.2
  let g (x : A) := nativeUseClearResourceTail v split tr b s (10-s) x.1 *
    nativeUseClearLower v tr (nativeUseLowerCount s.castSucc / 2)
      (x.2.1 ∘ (finCongr (lowerWidth s.castSucc)))
  let lift (ψ : Qubits n → Ref → ℂ) (a : Qubits n) (r : A) := g r * ψ a (p r)
  have hEnc (ψ : Qubits n → Ref → ℂ) :
      nativeUseClearBoundary v split tr b s.castSucc ψ =
        fun x : NativeUseRegister v split tr s.castSucc Ref =>
          encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (lift ψ) x.1 x.2 := by
    funext x
    exact (encodeRegister_mulRef v n (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ p g x.1 x.2).symm
  rw [hEnc φ, nativeUseCutPreludeMatrix_encoded, hEnc]
  have h := prelude_mulRef s φ p g
  change nativeUseClearLogicalPrelude s (lift φ) = lift (nativeUseClearLogicalPrelude s φ) at h
  rw [h]

private theorem loadedBankFactor {A Ref : Type*} (v n : ℕ) (φ : Qubits n → Ref → ℂ)
    (p : A → Ref) (g : A → ℂ) (a : RegisterBasis v n) (r : A)
    (fresh tail lower : ℂ) (h : g r = tail*lower) :
    (fresh*tail)*lower*encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a (p r) =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun d z => g z * φ d (p z)) a r * fresh := by
  rw [encodeRegister_mulRef, h]
  ring

private noncomputable def nativeUseCutFocusedLogical {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (a : Qubits (nativeUseLoadedWorkingCount (nativeUseLayerGroup s))) (r : NativeUseCutSpectators v split tr s Ref) : ℂ :=
  nativeUseCutSpectatorCoeff v split tr b s r * φ (cast (congrArg Qubits (loadedWidth s).symm) a) r.2.2

/-- Moving the clear canonical branch through the loading addresses preserves
the exact factorization into the next resource and coherent working state. -/
theorem nativeUseClearBoundary_loaded {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    nativeUseClearBoundary v split tr b s.castSucc φ ∘ (nativeUseCutLoadEquiv v split tr s Ref).symm =
      nativeUseLoadedClearState v split tr b (nativeUseLayerGroup s)
        (nativeUseCutFocusedLogical v split tr b s φ) := by
  funext x
  fin_cases s
  · exact loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (0 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (0 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · have h := loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (1 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (1 : Fin 10)) x.1 x.2 (1:ℂ) _ _ rfl
    exact h.trans (mul_one _)
  · exact loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (2 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (2 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · exact loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (3 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (3 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · exact loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (4 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (4 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · have h := loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (5 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (5 : Fin 10)) x.1 x.2 (1:ℂ) _ _ rfl
    exact h.trans (mul_one _)
  · exact loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (6 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (6 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · have h := loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (7 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (7 : Fin 10)) x.1 x.2 (1:ℂ) _ _ rfl
    exact h.trans (mul_one _)
  · exact loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (8 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (8 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · exact loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (9 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (9 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl

/-- The original addressed physical cut gives zero on the clear encoded
input whenever the shifted compatible row hits any measured trap. -/
theorem nativeUseClearStep_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (q : W v s × W v s) (w : W v s)
    (hW : w ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ
      nativeUseClearBoundary v split tr b s.castSucc φ) = 0 := by
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) (w+q.1)
  let ψ := nativeUseClearBoundary v split tr b s.castSucc φ
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  have hSlice : T * U = Fᴴ * (T * C) := nativeUsePlacedDecodedPrepare_slice v split tr π s b (w+q.1)
  have hZero : T *ᵥ (C *ᵥ ψ) = 0 := by
    funext x
    change (measuredWordSlice (w+q.1) *ᵥ (C *ᵥ ψ)) x = 0
    rw [nativeMeasuredWordSlice_mulVec]
    unfold C ψ
    rw [nativeUsePlacedClearPrepare_route_mulVec, nativeUseClearBoundary_prelude, nativeUseClearBoundary_loaded]
    exact nativeUseLoaded_trap_zero v split tr π b (nativeUseLayerGroup s)
      (nativeUseCutFocusedLogical v split tr b s (nativeUseClearLogicalPrelude s φ)) w q hW hTrap
      ((nativeUseCutSurvivorEquiv v split tr s Ref).symm x)
  change T *ᵥ (U *ᵥ ψ) = 0
  rw [Matrix.mulVec_mulVec, hSlice, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZero, Matrix.mulVec_zero]

end QSampVerif.CCZInjection
