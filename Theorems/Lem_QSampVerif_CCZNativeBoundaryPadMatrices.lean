import Theorems.Lem_QSampVerif_CCZNativeBoundaryKeys
import Theorems.Lem_QSampVerif_CCZNativeLoadedPadMatrices

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

/-- The physical resource endpoints of a controlled read carry the same
pads for any current data frame. Only its two selected data sites depend on
the working keys. -/
theorem nativeControlledReadKeys_resource_independent {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (p q : NativeUseKeys v)
    (a b : Fin 6) (s : BellResourceSite (controlledInputSites split tr)) :
    let P := nativeControlledReadKeys split tr aux p a b
    let Q := nativeControlledReadKeys split tr aux q a b
    packetData P.1 P.2 s.1 = packetData Q.1 Q.2 s.1 := by
  obtain ⟨⟨word,side⟩,h⟩ := s
  cases side
  · cases hs : split word with
    | inr j => simp [packetData, nativeControlledReadKeys, hs]
    | inl j =>
      cases hj : (tr j).1
      · exfalso
        apply h
        refine ⟨(tr j).2,Prod.ext ?_ rfl⟩
        change split.symm (.inl (tr.symm (false,(tr j).2))) = word
        apply split.injective
        rw [Equiv.apply_symm_apply, hs]
        congr 1
        apply tr.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hj.symm rfl
      · simp [packetData, nativeControlledReadKeys, hs, hj]
  · rfl

/-- The already loaded, currently unopened resource bank has the original
keys of all its actual physical endpoints. The selected data inputs to a
controlled read are excluded from its auxiliary resource bank. -/
noncomputable def nativeUseResourcePadMatrix (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) :
    (g : NativeUseGroup) → Matrix (g.resources v split tr) (g.resources v split tr) ℂ
  | .hadamard h => packetPairPadMatrix v π (originalNativeUseAux p |>.1 h)
      (originalNativeUseKeys p (useHadamardEndpoint h))
  | .controlled c =>
      let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 c)
        (originalNativeUseKeys p) (![0,0,1] c) (![1,2,2] c)
      let site := controlledInputSites split tr
      let front (j : BellResourceSite site) := packetData q.1 q.2 j.1
      let out := fun j => originalNativeUseKeys p (useControlledEndpoint c j)
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out
  | .direct _ => 1

/-- Apply the original independent pads to all unopened resources in their
literal remaining order. -/
noncomputable def nativeUseResourceTailPadMatrix (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) :
    (s h : ℕ) → Matrix (NativeUseResourceTail v split tr s h) (NativeUseResourceTail v split tr s h) ℂ
  | _, 0 => 1
  | s, h+1 => nativeUseResourcePadMatrix v split tr π p (nativeUseLayerGroup s) ⊗ₖ
      nativeUseResourceTailPadMatrix v split tr π p (s+1) h

/-- The original verifier's working keys on any physical cut boundary. -/
def nativeUseBoundaryWorkingKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 11) :
    RegisterKeys v (nativeUseWorkingCount s) :=
  fun j => nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s (useWire (Fin.ofNat 6 j.val))

/-- The original verifier's retained audit keys on the lower outputs
already retired at this physical cut boundary. -/
def nativeUseBoundaryLowerKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 11) :
    RegisterKeys v (nativeUseLowerCount s) :=
  fun j => nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s (nativeUseLowerSlot tr j)

/-- Original encryption at an arbitrary boundary. It acts on the working
packets, the actual auxiliary suffix and all retired lower outputs. -/
noncomputable def nativeUseBoundaryPadMatrix {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 11)
    (T : Matrix Ref Ref ℂ) :
    Matrix (NativeUseRegister v split tr s Ref) (NativeUseRegister v split tr s Ref) ℂ :=
  packetBankPadMatrix π (nativeUseBoundaryWorkingKeys split tr π p b s) ⊗ₖ
    (nativeUseResourceTailPadMatrix v split tr π p s (10-s) ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b s) ⊗ₖ T))

/-- The physical joint pad at a global cut acts independently from the
workspace, with the correct chronological boundary of each invocation. -/
noncomputable def nativeUseLayerOriginalPadMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : ℕ) :
    Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ :=
  let Q := fun i => nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage k i)
    (1 : Matrix Unit Unit ℂ)
  (Matrix.of fun x y => ∏ i : Fin 14, Q i (x i) (y i)) ⊗ₖ (1 : Matrix Ref Ref ℂ)

end QSampVerif.CCZInjection
