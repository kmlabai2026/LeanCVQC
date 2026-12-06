import Theorems.Lem_QSampVerif_CCZNativeLayerPhysicalMass
import Theorems.Lem_QSampVerif_CCZNativeLayerReference

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 750000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev T := physicalReadPathEnd 0 (14*10)

/-- The reference of the original physical layer is a separate tensor
coordinate throughout its decoded plaintext controller. -/
def nativeUseLayerMapRef {R S : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (p : R → S) (x : NativeUseLayerRegister v split tr k R) : NativeUseLayerRegister v split tr k S :=
  (x.1,p x.2)

private theorem bare_magic_mulRef {R S : Type*} (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerData → S → ℂ) :
    nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic (fun a r => f r * φ a (p r))) =
      fun (x : NativeUseLayerBareRegister v 0 R) => f x.2 *
        nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ) (nativeUseLayerBareMapRef v 0 p x) := by
  funext x
  rcases x with ⟨z,r⟩
  simp only [nativeUseLayerBareEncode,nativeUseLayerBareMapRef,nativeUseLayerLoadMagic,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Reattaching unopened resources does not interact with amplitudes on
the additional reference coordinate. -/
theorem nativeUseLayerFutureTensor_mulRef {R S : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : ℕ) (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v k S → ℂ)
    (x : NativeUseLayerRegister v split tr k R) :
    nativeUseLayerFutureTensor v split tr b k
      (fun z => f z.2 * φ (nativeUseLayerBareMapRef v k p z)) x =
      f x.2 * nativeUseLayerFutureTensor v split tr b k φ (nativeUseLayerMapRef v split tr k p x) := by
  rcases x with ⟨z,r⟩
  simp only [nativeUseLayerFutureTensor,nativeUseLayerMapRef,nativeUseLayerBareMapRef,
    nativeUseLayerForgetFuture]
  exact mul_left_comm _ _ _

/-- The complete physical clear row for a fixed original use history
and a jointly loaded bare input. -/
noncomputable def nativeUseLayerPhysicalClearRead {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10))
    (φ : NativeUseLayerBareRegister v 0 R → ℂ) : NativeUseLayerRegister v split tr (14*10) R → ℂ :=
  loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k R)
    (nativeUseLayerDecodedPrepareAt v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10) q y (nativeUseLayerFutureTensor v split tr b 0 φ)

/-- The same physical histories carry any jointly loaded clear input,
including multi-bad inputs, while the fresh syndrome and decoder
amplitudes stay on their own original reference coordinates. -/
theorem nativeUseLayerPhysical_futureTensor_mulRef {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v 0 S → ℂ)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)) :
    nativeUseLayerPhysicalClearRead v split tr π raw b q y (fun x => f x.2 * φ (nativeUseLayerBareMapRef v 0 p x)) =
      fun x => f x.2 * nativeUseLayerPhysicalClearRead v split tr π raw b q y φ
        (nativeUseLayerMapRef v split tr (14*10) p x) := by
  unfold nativeUseLayerPhysicalClearRead
  let mask := nativeUseLayerTapeMask v q
  have hMask : nativeUseLayerTapeFlipMatches v mask 0 (14*10) q := nativeUseLayerTapeMask_matches v q
  rw [nativeUseLayerPlain_futureTensor v split tr π raw b mask 0 (14*10) (by decide) q hMask,
    nativeUseLayerPlain_futureTensor v split tr π raw b mask 0 (14*10) (by decide) q hMask]
  rw [nativeUseLayerBareSuffix_mulRef]
  funext x
  exact nativeUseLayerFutureTensor_mulRef v split tr b T p f _ x

/-- Physical accepted histories preserve arbitrary spectator amplitudes
beyond the logical data, for every Fourier tape and accepted hidden word. -/
theorem nativeUseLayerPhysical_canonical_mulRef {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerData → S → ℂ)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)) :
    let m := nativeUseLayerGroupWidth v
    let U := nativeUseLayerDecodedPrepareAt v split tr π b
    let D := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let ψ := loadedSuffixPlain m (fun k => NativeUseLayerRegister v split tr k S) U D A 0 (14*10) q y
      (nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ))
    loadedSuffixPlain m (fun k => NativeUseLayerRegister v split tr k R)
      (nativeUseLayerDecodedPrepareAt v split tr π b) D A 0 (14*10) q y
      (nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic (fun a r => f r * φ a (p r)))) =
      fun x => f x.2 * ψ (nativeUseLayerMapRef v split tr T p x) := by
  dsimp only
  rw [nativeUseClearLayerEncode_futureTensor, nativeUseClearLayerEncode_futureTensor]
  rw [bare_magic_mulRef]
  exact nativeUseLayerPhysical_futureTensor_mulRef v split tr π raw b q p f
    (nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ)) y

end QSampVerif.CCZInjection
