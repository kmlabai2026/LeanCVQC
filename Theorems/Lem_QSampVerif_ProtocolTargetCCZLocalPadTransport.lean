import Theorems.Lem_QSampVerif_ProtocolTargetOriginalPadTape
import Theorems.Lem_QSampVerif_CCZNativePlacedPadTransport

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Matrix Kronecker Classical

private abbrev PadPair (v : ℕ) := Report v × Report v
private abbrev LocalCCZWord (v : ℕ) (s : Fin 10) :=
  NativeFixedTranscript.NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- Reindex the actual selected CCZ bank into its surviving data pads,
the ten measured masks, and the retired lower-track pads. -/
noncomputable def targetCCZLocalPadTableEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    OriginalUsePads v ≃ ((Fin 3 → PadPair v) ×
      (∀ s : Fin 10, LocalCCZWord v s × LocalCCZWord v s) × UseDiscardedPads (PadPair v)) :=
  (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2).trans
    ((Equiv.refl _).prodCongr ((targetCCZMeasuredPadTableEquiv v).prodCongr (Equiv.refl _)))

/-- The final physical encryption on the actual surviving data and retired
lower packets is indexed by their independent reindexed pads. -/
noncomputable def targetCCZLocalFinalPad {R : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (live : Fin 3 → PadPair v) (retired : UseDiscardedPads (PadPair v))
    (T : Matrix R R ℂ) :
    Matrix (NativeUseRegister v split tracks 10 R) (NativeUseRegister v split tracks 10 R) ℂ :=
  packetBankPadMatrix π (padComponents _ ∘ live) ⊗ₖ ((1 : Matrix Unit Unit ℂ) ⊗ₖ
    (packetBankPadMatrix π (fun i : Fin 6 =>
      let j : Fin 3 × Fin 2 := finProdFinEquiv.symm i
      padComponents _ (retired j.1 j.2)) ⊗ₖ T))

/-- At the physical terminal boundary, the ten consumed masks no longer
appear. Both independent retained key fields are actual original keys. -/
theorem targetCCZLocalOriginalPad_final {R : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (T : Matrix R R ℂ) :
    let pads := targetCCZLocalPadTableEquiv split tracks π b p
    nativeUseBoundaryPadMatrix v split tracks π p b 10 T =
      targetCCZLocalFinalPad split tracks π pads.1 pads.2.2 T := by
  intro pads
  let live := padComponents (Positions v) ∘ pads.1
  let retired (i : Fin 6) :=
    let j : Fin 3 × Fin 2 := finProdFinEquiv.symm i
    padComponents (Positions v) (pads.2.2 j.1 j.2)
  let trajectory := useKeyTrajectory split tracks π b.1 b.2.1 b.2.2 (originalNativeUseKeys p)
  have hLive : nativeUseBoundaryWorkingKeys split tracks π p b 10 = live := by
    funext j
    change trajectory (useWire (Fin.ofNat 6 j.val)) = _
    have hj : Fin.ofNat 6 j.val = j.castAdd 3 := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by have hj : j.val < 3 := j.isLt; omega)
    rw [hj]
    exact (useKeyTables_live split tracks π b.1 b.2.1 b.2.2 p.1 j).symm
  have hRetired : nativeUseBoundaryLowerKeys split tracks π p b 10 = retired := by
    funext i
    let j : Fin 3 × Fin 2 := finProdFinEquiv.symm i
    have hSlot : nativeUseLowerSlot (s := 10) tracks i = useControlledEndpoint j.1 (tracks.symm (true,j.2)) := by
      fin_cases i <;> rfl
    change trajectory (nativeUseLowerSlot (s := 10) tracks i) = _
    rw [hSlot]
    change trajectory (useControlledEndpoint j.1 (tracks.symm (true,j.2))) =
      (padComponents _) ((padComponents _).symm (trajectory (useControlledEndpoint j.1 (tracks.symm (true,j.2)))))
    exact ((padComponents _).apply_symm_apply _).symm
  unfold nativeUseBoundaryPadMatrix
  rw [hLive,hRetired]
  change (packetBankPadMatrix π live ⊗ₖ (nativeUseResourceTailPadMatrix v split tracks π p 10 0 ⊗ₖ
    (packetBankPadMatrix π retired ⊗ₖ T))) = _
  rw [nativeUseResourceTailPadMatrix.eq_1]
  ext a c
  have h : a.2.1 = c.2.1 := Subsingleton.elim (α := Unit) _ _
  simp only [targetCCZLocalFinalPad,Matrix.kroneckerMap_apply,Matrix.one_apply,h,if_true,live,retired]

/-- At each of the ten original native cuts, transport exposes exactly
the measured pad retained by the original selected CCZ bank reindexing.
Untouched state, including the unopened member, stays in the reference. -/
theorem targetCCZLocalOriginalPad_transport {R : Type*} [Fintype R] [DecidableEq R] {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (T : Matrix R R ℂ)
    (s : Fin 10) :
    let pads := targetCCZLocalPadTableEquiv split tracks π b p
    let W := nativeUsePlacedPrepare (Ref := R) v split tracks s
    let U := nativeUsePlacedDecodedPrepare (Ref := R) v split tracks π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tracks π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tracks π p b s.succ T
    ∃ phase : ZMod 2, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix (pads.2.1 s) ⊗ₖ P₁) * U) := by
  intro pads W U P₀ P₁
  let k (s : Fin 10) := (nativeUseLayerGroup s).physicalWordPad v
    (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p)
      (nativeUseLayerGroup s))
  have hData : ∀ j, p.1 (targetCCZIncomingPadSlots j) =
      (fun j => p.1 (targetCCZIncomingPadSlots j)) j := fun _ => rfl
  have hPad : pads.2.1 s = k s := by
    let select : Fin 3 ↪ Fin 3 := Function.Embedding.refl _
    let keys := fun j => p.1 (targetCCZIncomingPadSlots j)
    have h := targetCCZPadCut_measured select split tracks π b keys p hData s
    change targetCCZMeasuredPadTableEquiv v
      (targetCCZOriginalPadEquiv v select split tracks π b (keys,(fun j => p.1 j.val),p.2)).2.1 s = k s at h
    rw [targetCCZOriginalPadEquiv_spent v select split tracks π b keys p hData] at h
    exact h
  rw [hPad]
  exact nativeUsePlaced_pad_transport v split tracks π p b T s

end QSampVerif
