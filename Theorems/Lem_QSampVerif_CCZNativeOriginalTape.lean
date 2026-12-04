import Theorems.Lem_QSampVerif_CCZNativeGlobalPadTransport
import Theorems.Lem_QSampVerif_CCZNativeTerminalBoundary
import Theorems.Lem_QSampVerif_CCZLoadedPadTape

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev WordAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev KeyAt (v k : ℕ) := WordAt v k × WordAt v k

/-- The actual grouped original pad table in chronological order. Its out
of range value is unused once the full layer ends. -/
noncomputable def nativeUseOriginalWordPadAt {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (p : Fin 14 → OriginalUsePads v) (k : ℕ) : KeyAt v k :=
  if hk : k < 14*10 then
    (originalUseGroupedPadEquiv split tr π (fun i => (b i).1) (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1
      ⟨k,hk⟩
  else 0

private theorem wordPadAt_reindex {v : ℕ} (f : ∀ k, KeyAt v k) {i j : ℕ} (h : i = j) :
    (Equiv.cast (congrArg (KeyAt v) h)) (f i) = f j := by
  cases h
  rfl

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The local table indexed by actual global stages is the same mask tape
used by the complete original-pad average. -/
theorem originalUseSuffixPadEquiv_eq_wordPadAt {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (p : Fin 14 → OriginalUsePads v) :
    (originalUseSuffixPadEquiv split tr π b p).2.1 =
      futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
        (fun i => nativeUseOriginalWordPadAt split tr π b p (0+i)) := by
  let table := (originalUseGroupedPadEquiv split tr π (fun i => (b i).1)
    (fun i => (b i).2.1) (fun i => (b i).2.2) p).2.1
  let key := nativeUseOriginalWordPadAt split tr π b p
  change futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
      (fun i => (Equiv.cast (congrArg (KeyAt v) (Nat.zero_add i).symm)) (table i)) =
    futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10) (fun i => key (0+i))
  apply congrArg (futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10))
  funext i
  have hi : key i = table i := by
    unfold key nativeUseOriginalWordPadAt table
    exact dif_pos i.isLt
  rw [← hi]
  exact wordPadAt_reindex key (Nat.zero_add i).symm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original physical keys transport along every cut of the
complete fourteen-use layer, with their original residual keys. -/
theorem nativeUseLayer_padTransport_of_groups {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (hGroup : ∀ k : Fin (14*10), let i := (nativeUseLayerAddress k).1
      let s := (nativeUseLayerAddress k).2
      let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
      let Q := nativeUseLayerWordEquiv v k
      let g := nativeUseOriginalWordPadAt split tr π b p k
      let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
      let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
      let W := nativeUsePlacedPrepare v split tr s
      let U := nativeUsePlacedDecodedPrepare v split tr π s (b i)
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U)) :
    let q := originalUseSuffixPadEquiv split tr π b p
    let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
    loadedPadTransportAlong (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
      P (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 := by
  have (k : Fin (14*10)) : Fintype (NativeUseLayerSpectators v split tr k Ref) := by
    unfold NativeUseLayerSpectators
    infer_instance
  let q := originalUseSuffixPadEquiv split tr π b p
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
  let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π q.1 q.2.2
  let key := nativeUseOriginalWordPadAt split tr π b p
  change loadedPadTransportAlong (nativeUseLayerGroupWidth v) V W U P terminal 0 (14*10) q.2.1
  rw [originalUseSuffixPadEquiv_eq_wordPadAt]
  apply loadedPadTransportAlong_of_table (key := key)
  · have hT := nativeUseLayerOriginalPadMatrix_terminal (Ref := Ref) v split tr π b p
    change P (14*10) = terminal (14*10)
    calc
      _ = nativeUseLayerTerminalPadMatrix v split tr π q.1 q.2.2 := hT
      _ = _ := by
        symm
        unfold terminal nativeUseLayerTerminalPadAt
        exact dif_pos rfl
  · intro k _ hk
    let j : Fin (14*10) := ⟨k,hk⟩
    have hW : W k = nativeUseLayerPrepare v split tr j := by
      unfold W nativeUseLayerPrepareAt
      exact dif_pos hk
    have hU : U k = nativeUseLayerDecodedPrepare v split tr π j b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos hk
    rw [hW,hU]
    exact nativeUseLayerPadTransport_of_local v split tr π p b j (key k) (hGroup j)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual group-wise transport implies the full original layer pad
identification for an arbitrary entangled clear input and private workspace. -/
theorem nativeUseLayer_initialPad_of_group_transports {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (hGroup : ∀ k : Fin (14*10), let i := (nativeUseLayerAddress k).1
      let s := (nativeUseLayerAddress k).2
      let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
      let Q := nativeUseLayerWordEquiv v k
      let g := nativeUseOriginalWordPadAt split tr π b p k
      let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
      let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
      let W := nativeUsePlacedPrepare v split tr s
      let U := nativeUsePlacedDecodedPrepare v split tr π s (b i)
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U)) :
    let q := originalUseSuffixPadEquiv split tr π b p
    let P := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b
    ∃ phase : ZMod 2, P 0 *ᵥ ψ = PauliBinary.sign phase •
      (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
        (nativeUseLayerPrepareAt v split tr) (nativeUseLayerDecodedPrepareAt v split tr π b)
        (nativeUseLayerTerminalPadAt v split tr π q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ) :=
  nativeUseLayer_initialPad_identify v split tr π b p _ ψ (nativeUseLayer_padTransport_of_groups v split tr π b p hGroup)

end QSampVerif.CCZInjection
