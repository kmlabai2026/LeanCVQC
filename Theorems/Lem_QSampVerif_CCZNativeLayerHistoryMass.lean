import Theorems.Lem_QSampVerif_CCZNativeLayerHistoryFactor
import Theorems.Lem_QSampVerif_CCZNativeRecordWeights
import Theorems.Lem_QSampVerif_CCZNativeContinuationPartition

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Q (v k : ℕ) := W v k × W v k

private theorem goodCut_cast (v : ℕ) {j k : ℕ} (e : j = k) (q : Q v j) :
    nativeUseLayerGoodCut v k (cast (congrArg (Q v) e) q) ↔ nativeUseLayerGoodCut v j q := by
  cases e
  rfl

/-- The recursive Fourier tape checks exactly the physical rows indexed by
the same tape's finite coordinate table. -/
theorem nativeUseLayerGoodTape_equiv (v k h : ℕ) (f : ∀ i : Fin h, Q v (k+i)) :
    nativeUseLayerGoodTape v k h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h f) ↔
      ∀ i : Fin h, nativeUseLayerGoodCut v (k+i) (f i) := by
  induction h generalizing k with
  | zero =>
    exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ h ih =>
    let e (i : Fin h) : k + (i.succ : ℕ) = (k+1) + (i : ℕ) := by
      simp only [Fin.val_succ]
      omega
    let tail (i : Fin h) : Q v ((k+1)+i) := cast (congrArg (Q v) (e i)) (f i.succ)
    change (nativeUseLayerGoodCut v k (f 0) ∧ nativeUseLayerGoodTape v (k+1) h
      (futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h tail)) ↔ _
    rw [ih (k+1) tail, Fin.forall_fin_succ]
    exact and_congr Iff.rfl (forall_congr' fun i => goodCut_cast v (e i) (f i.succ))

/-- Read a complete outer history in the original chronological group
coordinates used to find the earliest high-weight physical packet. -/
noncomputable def nativeUseLayerTapeTable (v : ℕ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    ∀ i : Fin (14*10), Q v i :=
  fun i => cast (congrArg (Q v) (Nat.zero_add (i : ℕ)))
    ((futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)).symm q i)

theorem nativeUseLayerGoodTape_iff_firstHigh_none (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    nativeUseLayerGoodTape v 0 (14*10) q ↔ nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = none := by
  let e := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
  rw [← e.apply_symm_apply q, nativeUseLayerGoodTape_equiv, e.apply_symm_apply q,
    nativeUseFirstHighPacket_none]
  apply forall_congr'
  intro i
  have h := goodCut_cast v (Nat.zero_add (i : ℕ)) (e.symm q i)
  refine h.symm.trans ?_
  exact ⟨fun a => a.2, fun a => ⟨i.isLt,a⟩⟩

/-- Exact hidden-word weight of an actual placed low-weight cut under the
original strict accepted-word fiber. -/
theorem nativeUseLayerGainAt_weight (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (q : Q v k) (r : W v k) (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) :
    let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
    let E := nativeUseLayerWordEquiv v k
    let q' := (E.prodCongr E) q
    (∑ w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k r,
      ‖nativeUseLayerGainAt v split tr π b k q w‖ ^ 2) =
      if nativeUseGroupPasses v π g q' then nativeUseGroupIdealWeight g else 0 := by
  dsimp only
  simp only [nativeUseLayerGainAt, dif_pos k.isLt]
  let i := (nativeUseLayerAddress k).1
  let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let q' := (E.prodCongr E) q
  let s := nativeUseLayerOriginalAcceptAt v split tr π raw b k r
  let t := nativeUseGroupAcceptSet v π (b i) g
  have hSum : (∑ w ∈ s, ‖nativeUseGroupGain v split tr π (b i) g q' (E w)‖ ^ 2) =
      ∑ w ∈ t, ‖nativeUseGroupGain v split tr π (b i) g q' w‖ ^ 2 := by
    refine Finset.sum_bij' (fun w _ => E w) (fun w _ => E.symm w) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      exact (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k r w).1 hw
    · intro w hw
      apply (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k r (E.symm w)).2
      exact (E.apply_symm_apply w).symm ▸ hw
    · intro w _
      exact E.symm_apply_apply w
    · intro w _
      exact E.apply_symm_apply w
    · intros
      rfl
  exact hSum.trans (nativeUseGroupGain_weight v split tr π (b i) g q'
    ((nativeUseLayerWordEquiv_lowWeight v k q).2 hLow))

/-- Raw reports and decoded decisions are absent from the total inner mass
on a fixed packetwise low-weight outer history. This product retains the
actual permutation-dependent trap tests. -/
noncomputable def nativeUseLayerIdealTapeWeight (v : ℕ) (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → ℝ
  | _, 0, _ => 1
  | k, h+1, q =>
    if hk : k < 14*10 then
      let j : Fin (14*10) := ⟨k,hk⟩
      let E := nativeUseLayerWordEquiv v j
      let g := nativeUseLayerGroup (nativeUseLayerAddress j).2
      (if nativeUseGroupPasses v π g ((E.prodCongr E) q.1) then nativeUseGroupIdealWeight g else 0) *
        nativeUseLayerIdealTapeWeight v π (k+1) h q.2
    else 0

theorem nativeUseLayerRecordWeight_eq (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k h : ℕ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h) (hGood : nativeUseLayerGoodTape v k h q) :
    loadedRecordWeight (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) (nativeUseLayerGainAt v split tr π b) k h q =
      nativeUseLayerIdealTapeWeight v π k h q := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change nativeUseLayerGoodCut v k q.1 ∧ nativeUseLayerGoodTape v (k+1) h q.2 at hGood
    obtain ⟨⟨hk,hLow⟩,tail⟩ := hGood
    let j : Fin (14*10) := ⟨k,hk⟩
    rw [loadedRecordWeight, nativeUseLayerIdealTapeWeight, dif_pos hk, ih (k+1) q.2 tail]
    exact congrArg (· * nativeUseLayerIdealTapeWeight v π (k+1) h q.2)
      (nativeUseLayerGainAt_weight v split tr π raw b j q.1 _ hLow)

set_option maxHeartbeats 800000 in
/-- For any retained residual, all original strict report refinements at a
fixed low-weight outer history give one ideal joint output density with
the exact product mass independent of the raw record. -/
theorem nativeUseLayerPlain_sum_lowWeight_density {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (hGood : nativeUseLayerGoodTape v 0 (14*10) q)
    (G : Matrix Out (NativeUseLayerRegister v split tr (physicalReadPathEnd 0 (14*10)) Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let finish := physicalReadPathEnd 0 (14*10)
    let ψ := nativeUseClearLayerEncode v split tr b 0 φ
    let η := nativeUseClearLayerEncode v split tr b finish (nativeUseLayerLogicalTrajectory b φ finish)
    (∑ y : FutureUseOutcomes m R A 0 (14*10),
      amplitudeDensity (G *ᵥ loadedSuffixPlain m V U R A 0 (14*10) q y ψ)) =
      (nativeUseLayerIdealTapeWeight v π 0 (14*10) q : ℂ) • amplitudeDensity (G *ᵥ η) := by
  dsimp only
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let gain := nativeUseLayerGainAt v split tr π b
  let finish := physicalReadPathEnd 0 (14*10)
  let ψ := nativeUseClearLayerEncode v split tr b 0 φ
  let η := nativeUseClearLayerEncode v split tr b finish (nativeUseLayerLogicalTrajectory b φ finish)
  have h := loadedSuffixPlain_sum_recordDensity m V U R A gain 0 (14*10) q ψ η
    (fun y => nativeUseLayerPlain_lowWeight v split tr π raw b φ q hGood y) G
  have hWeight := (loadedRecordFactor_total_weight m R A gain 0 (14*10) q).trans
    (nativeUseLayerRecordWeight_eq v split tr π raw b 0 (14*10) q hGood)
  have hCoeff :
      (∑ y : FutureUseOutcomes m R A 0 (14*10),
        let c := loadedRecordFactor m R A gain 0 (14*10) q y
        c * star c) = (nativeUseLayerIdealTapeWeight v π 0 (14*10) q : ℂ) := by
    rw [← hWeight, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro y _
    let c := loadedRecordFactor m R A gain 0 (14*10) q y
    change c * star c = (‖c‖ ^ 2 : ℝ)
    exact (Complex.mul_conj c).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq c))
  exact h.trans (congrArg (· • amplitudeDensity (G *ᵥ η)) hCoeff)

end QSampVerif.CCZInjection
