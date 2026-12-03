import Theorems.Lem_QSampVerif_CCZOneBadInjectionTrap
import Theorems.Lem_QSampVerif_CCZNativeLayerLocalTrajectory
import Theorems.Lem_QSampVerif_CCZNativeLayerCCZ

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Q (v k : ℕ) := W v k × W v k
private abbrev L (s : Fin 11) := Qubits (nativeUseWorkingCount s)
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

private def GoodCut (v : ℕ) (i : Fin 14) (k : ℕ) (q : Q v k) : Prop :=
  ∀ hk : k < N, (nativeUseLayerAddress ⟨k,hk⟩).1 = i →
    nativeUseGroupLowWeight v (nativeUseLayerGroup k) q

private theorem good_cut_cast (v : ℕ) (i : Fin 14) {k k' : ℕ} (e : k = k') (q : Q v k) :
    GoodCut v i k' (cast (congrArg (Q v) e) q) ↔ GoodCut v i k q := by
  cases e
  rfl

/-- The local low-weight test on a chronological replay and the
physical addressed Fourier table agree exactly. -/
theorem nativeUseLayerLocallyLow_equiv (v : ℕ) (i : Fin 14) (k h : ℕ) (f : ∀ j : Fin h, Q v (k+j)) :
    nativeUseLayerLocallyLow v i k h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h f) ↔
      ∀ j : Fin h, GoodCut v i (k+j) (f j) := by
  induction h generalizing k with
  | zero => exact ⟨fun _ j => j.elim0, fun _ => trivial⟩
  | succ h ih =>
    let e (j : Fin h) : k + (j.succ : ℕ) = (k+1) + (j : ℕ) := by
      simp only [Fin.val_succ]
      omega
    let tail (j : Fin h) : Q v ((k+1)+j) := cast (congrArg (Q v) (e j)) (f j.succ)
    change (GoodCut v i k (f 0) ∧ nativeUseLayerLocallyLow v i (k+1) h
      (futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h tail)) ↔ _
    rw [ih (k+1) tail,Fin.forall_fin_succ]
    exact and_congr Iff.rfl (forall_congr' fun j => good_cut_cast v i (e j) (f j.succ))

/-- A first-high decoder history certifies a low-weight prefix for
each of the thirteen unflagged original injection invocations. -/
theorem firstOneBadHighRead_decoder_locallyLow (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (bad i : Fin 14) (hi : i ≠ bad) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (syndrome : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : Fin 11 × Fin 2)
    (h : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syndrome decoder = some (.inr j)) :
    nativeUseLayerLocallyLow v i 0 N q := by
  let E := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 N
  have hTable := nativeUseLayerLocallyLow_equiv v i 0 N (E.symm q)
  rw [E.apply_symm_apply] at hTable
  apply hTable.2
  intro t
  apply (good_cut_cast v i (Nat.zero_add (t : ℕ)) (E.symm q t)).1
  intro ht hI
  exact nativeUseLayerGroup_low_of_invocationPackets v split (nativeUseLayerTapeTable v q) i t hI
    (fun k hk => firstOneBadHighRead_decoder_priorInjections v split bad _ syndrome decoder j h k (hk ▸ hi))

private theorem terminalColumn (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (b : UseDecodedRecord)
    (d : Qubits 3) (s : Fin 11) (hs : s = Fin.last 10) :
    let phase : ℂ := if d 0 && d 1 && d 2 then -1 else 1
    nativeUseLocalTrajectoryColumn v split tr b (nativeUseMagicDataColumn d) s =
      ((branchScale : ℂ) * phase) • nativeUseClearKernel v split tr b s
        (cast (congrArg L hs.symm) d) := by
  subst s
  dsimp only
  funext x
  rw [nativeUseLocalTrajectoryColumn,nativeUseClearBoundary_sumKernel]
  have hMag (z : Qubits 3) := nativeUseMagicDataColumn_final split tr π aux b d z
  change (∑ z : Qubits 3, nativeUseClearKernel v split tr b (Fin.last 10) z x *
    nativeUseGroupedLogicalTrajectory b (nativeUseMagicDataColumn d) 10 z ()) = _
  simp only [hMag,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases hSign : (d 0 && d 1 && d 2) = true
  · simp only [hSign,if_true,Pi.smul_apply,smul_eq_mul]
    exact mul_comm (nativeUseClearKernel v split tr b (Fin.last 10) d x) ((branchScale : ℂ) * -1)
  · simp only [hSign,Pi.smul_apply,smul_eq_mul]
    exact mul_comm (nativeUseClearKernel v split tr b (Fin.last 10) d x) (branchScale : ℂ)

/-- The terminal factor of any invocation with low local weight is its
ideal encoded CCZ column times the original branch gain. -/
theorem nativeUseLayerOneBad_goodTerminalFactors_of_locallyLow (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (hLow : nativeUseLayerLocallyLow v i 0 N q)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (d : Qubits 3)
    (z : NativeUseLayerLocalAmplitudes v split tr 0)
    (hColumn : z i = nativeUseLocalTrajectoryColumn v split tr (b i) (nativeUseMagicDataColumn d) (nativeUseLayerStage 0 i)) :
    let s := nativeUseLayerStage N i
    let phase : ℂ := if d 0 && d 1 && d 2 then -1 else 1
    let d' := cast (congrArg L (nativeUseLayerStage_terminal i).symm) d
    let c := nativeUseLayerInvocationGain v split tr π raw b i 0 N (by decide) q y
    nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y z i =
      (c * (branchScale : ℂ) * phase) • nativeUseClearKernel v split tr (b i) s d' := by
  dsimp only
  have hx : z i = (1 : ℂ) • nativeUseLocalTrajectoryColumn v split tr (b i) (nativeUseMagicDataColumn d)
    (nativeUseLayerStage 0 i) := by rw [hColumn,one_smul]
  rw [nativeUseLayerProduct_localTrajectory_exact _ _ _ _ _ _ _ 0 N (by decide) q y z _ 1 hx hLow,one_mul]
  let c := nativeUseLayerInvocationGain v split tr π raw b i 0 N (by decide) q y
  have hf := terminalColumn v split tr π aux (b i) d _ (nativeUseLayerStage_terminal i)
  dsimp only at hf
  change c • nativeUseLocalTrajectoryColumn v split tr (b i) (nativeUseMagicDataColumn d)
    (nativeUseLayerStage N i) = _
  rw [hf,smul_smul,mul_assoc]

/-- At a decoder-first high history each of the other thirteen actual
physical injection factors encodes its ideal CCZ column. The exceptional
local factor remains arbitrary and is unaffected by this extraction. -/
theorem nativeUseLayerOneBad_goodTerminalFactors (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad i : Fin 14) (hi : i ≠ bad)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (syndrome : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : Fin 11 × Fin 2)
    (h : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syndrome decoder = some (.inr j))
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (d : Qubits 3)
    (z : NativeUseLayerLocalAmplitudes v split tr 0)
    (hColumn : z i = nativeUseLocalTrajectoryColumn v split tr (b i) (nativeUseMagicDataColumn d) (nativeUseLayerStage 0 i)) :
    let s := nativeUseLayerStage N i
    let phase : ℂ := if d 0 && d 1 && d 2 then -1 else 1
    let d' := cast (congrArg L (nativeUseLayerStage_terminal i).symm) d
    let c := nativeUseLayerInvocationGain v split tr π raw b i 0 N (by decide) q y
    nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y z i =
      (c * (branchScale : ℂ) * phase) • nativeUseClearKernel v split tr (b i) s d' :=
  nativeUseLayerOneBad_goodTerminalFactors_of_locallyLow v split tr π raw b i q
    (firstOneBadHighRead_decoder_locallyLow v split bad i hi q syndrome decoder j h) y aux d z hColumn

end QSampVerif.CCZInjection
