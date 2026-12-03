import Theorems.Lem_QSampVerif_CCZNativeBarePlacedBranch
import Theorems.Lem_QSampVerif_CCZOneBadBranchOperator
import Theorems.Lem_QSampVerif_CCZOneBadWorkingKraus

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev N := 14*10
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

/-- Extend the original local physical mask table outside the ten
addressed native cuts, where it is never read by the instrument. -/
noncomputable def nativeUseOneBadLocalMask (v : ℕ) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N) (k : ℕ) : W v k :=
  if hk : k < 10 then nativeUseLocalMaskTable v bad q ⟨k,hk⟩ else 0

/-- The exact strict local compatible word obtained by restricting the
original complete physical branch to the flagged invocation. -/
noncomputable def nativeUseOneBadLocalWords (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N) : NativeUseBareBranchWords v π (b bad) 0 10 :=
  nativeUseBareBranchOfTable v π (b bad) (nativeUseLocalOutcomeTable v split tr π raw b bad y) 0 10 (by decide)

/-- Supply the flagged physical magic to this data column and restore
exactly the unopened original resource bank. -/
noncomputable def nativeUseOneBadMagicColumn (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (d : CoordinateTriple v) : P v split tr (nativeUseLayerStage 0 bad) → ℂ :=
  nativeUseFutureTensor v split tr b 0 (fun x => nativeUseBadMagicSupply v magic x d) ∘
    cast (congrArg (P v split tr) (nativeUseLayerStage_initial bad))

private theorem local_trajectory_cast {v : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tr : Fin 4 ≃ Bool × Fin 2}
    (ζ : ∀ s : Fin 11, P v split tr s → ℂ) {s t : Fin 11} (e : s = t) :
    ζ t ∘ cast (congrArg (P v split tr) e) = ζ s := by cases e; rfl

/-- The physical exceptional-column matrix is exactly the local
working-triple Kraus instrument on its original hidden words and masks.
Its six retired endpoints remain as the outcome of the sliced matrix. -/
theorem nativeUseOneBadBranchMatrix_eq_workingKraus (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N) (magic : CoordinateTriple v → ℂ)
    (d x : CoordinateTriple v) (retired : RegisterBasis v 6) :
    let row := cast (congrArg (P v split tr) (nativeUseLayerStage_terminal bad).symm)
      (show P v split tr (Fin.last 10) from (x,(),retired,()))
    nativeUseOneBadBranchMatrix v split tr π raw b bad q y
      (nativeUseOneBadMagicColumn v split tr (b bad) bad magic) row d =
      nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
        (nativeUseOneBadLocalWords v split tr π raw b bad y) retired x d := by
  dsimp only
  let table := nativeUseLocalOutcomeTable v split tr π raw b bad y
  let mask := nativeUseOneBadLocalMask v bad q
  let word (s : Fin 10) := (table s).val + mask s
  let ψ : NativeUseBareTime v 0 Unit → ℂ := fun z => nativeUseBadMagicSupply v magic z d
  let τ := nativeUseBareLocalTrajectory v split tr π (b bad) word ψ
  let ζ (s : Fin 11) := nativeUseFutureTensor v split tr (b bad) s (τ s)
  let z : NativeUseLayerLocalAmplitudes v split tr 0 :=
    Function.update (fun _ _ => 0) bad (nativeUseOneBadMagicColumn v split tr (b bad) bad magic d)
  have hStep (s : Fin 10) : measuredWordSlice (word s) *ᵥ
      (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b bad) *ᵥ ζ s.castSucc) = ζ s.succ :=
    nativeUseBareLocalTrajectory_placed_succ v split tr π (b bad) word ψ s
  have hInput : z bad = ζ (nativeUseLayerStage 0 bad) := by
    unfold z
    rw [Function.update_self]
    exact local_trajectory_cast ζ (nativeUseLayerStage_initial bad)
  have hWords : (fun s : Fin 10 => (table s).val + nativeUseLocalMaskTable v bad q s) = word := by
    funext s
    unfold word mask nativeUseOneBadLocalMask
    rw [dif_pos s.isLt]
  have hRow := nativeUseLocalRowMatches_tables v split tr π raw b bad q y
  dsimp only at hRow
  rw [hWords] at hRow
  have hOut := nativeUseLayerProductSuffix_ownRows v split tr π raw b bad word ζ hStep 0 N (by decide) q y z hInput hRow
  change nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y z bad =
    ζ (nativeUseLayerStage N bad) at hOut
  let e := nativeUseLayerStage_terminal bad
  let row : P v split tr (Fin.last 10) := (x,(),retired,())
  have hEnd : ζ (nativeUseLayerStage N bad) (cast (congrArg (P v split tr) e.symm) row) = ζ (Fin.last 10) row :=
    congrFun (local_trajectory_cast ζ e.symm) row
  have hPath := nativeUseBareBranchMatrix_trajectory v split tr π (b bad) mask table ψ 0 10 (by decide)
  dsimp only at hPath
  change (nativeUseBareBranchMatrix (Ref := Unit) v split tr π (b bad) mask 0 10 (by decide)
    (nativeUseOneBadLocalWords v split tr π raw b bad y) *ᵥ ψ) = τ (Fin.last 10) at hPath
  unfold nativeUseOneBadBranchMatrix
  change nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y z bad
    (cast (congrArg (P v split tr) e.symm) row) = _
  rw [hOut,hEnd]
  change (1 : ℂ) * τ (Fin.last 10) (x,retired,()) = _
  rw [one_mul]
  exact (congrFun hPath.symm (x,retired,())).trans rfl

end QSampVerif.CCZInjection
