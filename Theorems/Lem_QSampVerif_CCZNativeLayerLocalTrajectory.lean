import Theorems.Lem_QSampVerif_CCZNativeLayerLocalCanonical
import Theorems.Lem_QSampVerif_CCZNativeGroupedLogical

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

/-- The exact encoded logical trajectory of one invocation from its
original six data and magic qubit wires. -/
noncomputable def nativeUseLocalTrajectoryColumn (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) (s : Fin 11) : P v split tr s → ℂ :=
  nativeUseClearBoundary v split tr b s (nativeUseGroupedLogicalTrajectory b φ s)

/-- The physical invocation follows its ideal logical trajectory up to
its own accumulated scalar. This relation does not constrain other
invocations, including the arbitrary flagged coordinate. -/
def NativeUseMatchesLocalTrajectory (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) (s : Fin 11) (z : P v split tr s → ℂ) : Prop :=
  ∃ c : ℂ, z = c • nativeUseLocalTrajectoryColumn v split tr b φ s

private theorem trajectory_cast (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) {s t : Fin 11} (e : s = t) (z : P v split tr s → ℂ)
    (hz : NativeUseMatchesLocalTrajectory v split tr b φ s z) :
    NativeUseMatchesLocalTrajectory v split tr b φ t (z ∘ cast (congrArg (P v split tr) e.symm)) := by
  cases e
  exact hz

private theorem matches_idle (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (w : W v k) (i : Fin 14)
    (hOther : i ≠ (nativeUseLayerAddress k).1) (φ : Qubits 6 → Unit → ℂ)
    (hState : NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage k i) (z i)) :
    NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (k.val+1) i)
      (nativeUseLayerProductAdvance v split tr π b k z w i) := by
  have hNext :
      nativeUseLayerProductAdvance v split tr π b k z w i =
        z i ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_other k i hOther)) := by
    funext x
    unfold nativeUseLayerProductAdvance
    rw [dif_neg hOther]
    rfl
  rw [hNext]
  exact trajectory_cast v split tr (b i) φ (nativeUseLayerStage_other k i hOther).symm (z i) hState

private theorem scaledTrajectory_cast (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) {s t : Fin 11} (e : s = t) (c : ℂ) :
    (c • nativeUseLocalTrajectoryColumn v split tr b φ s) ∘ cast (congrArg (P v split tr) e.symm) =
      c • nativeUseLocalTrajectoryColumn v split tr b φ t := by
  cases e
  rfl

private theorem trajectory_active_eq (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (q : W v k × W v k) (w : W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) (φ : Qubits 6 → Unit → ℂ) (c : ℂ)
    (hState : let i := (nativeUseLayerAddress k).1
      z i = c • nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage k i)) :
    let i := (nativeUseLayerAddress k).1
    nativeUseLayerProductAdvance v split tr π b k z (w+q.1) i =
      (c * nativeUseLayerGainAt v split tr π b k q w) •
        nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage (k.val+1) i) := by
  dsimp only at hState ⊢
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let q' := (E.prodCongr E) q
  let input := z i ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_before k).symm)
  have hφ : input = c • nativeUseLocalTrajectoryColumn v split tr (b i) φ s.castSucc := by
    unfold input
    rw [hState]
    exact scaledTrajectory_cast v split tr (b i) φ (nativeUseLayerStage_before k) c
  have hWord := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hw
  have hLow' := (nativeUseLayerWordEquiv_lowWeight v k q).2 hLow
  have hs := nativeUseClearStep v split tr π (b i) s (nativeUseGroupedLogicalTrajectory (b i) φ s.castSucc)
    q' (E w) hWord hLow'
  let F := measuredWordSlice (E (w+q.1)) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ input)
  have hF : F = (c * nativeUseLayerGainAt v split tr π b k q w) •
      nativeUseLocalTrajectoryColumn v split tr (b i) φ s.succ := by
    unfold F
    rw [hφ,Matrix.mulVec_smul,Matrix.mulVec_smul]
    have hShift : E (w+q.1) = E w + q'.1 := nativeUseLayerWordEquiv_shift v k w q.1
    unfold nativeUseLocalTrajectoryColumn
    rw [hShift,hs,smul_smul,nativeUseGroupedLogicalTrajectory_succ]
    simp only [nativeUseLayerGainAt,dif_pos k.isLt]
    rfl
  rw [nativeUseLayerProductAdvance_active]
  change F ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_after k)) = _
  rw [hF]
  exact scaledTrajectory_cast v split tr (b i) φ (nativeUseLayerStage_after k).symm _

private theorem matches_active (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (q : W v k × W v k) (w : W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) (φ : Qubits 6 → Unit → ℂ)
    (hState : NativeUseMatchesLocalTrajectory v split tr (b (nativeUseLayerAddress k).1) φ
      (nativeUseLayerStage k (nativeUseLayerAddress k).1) (z (nativeUseLayerAddress k).1)) :
    let i := (nativeUseLayerAddress k).1
    NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (k.val+1) i)
      (nativeUseLayerProductAdvance v split tr π b k z (w+q.1) i) := by
  obtain ⟨c,hc⟩ := hState
  exact ⟨_,trajectory_active_eq v split tr π raw b k z q w hw hLow φ c hc⟩

/-- The designated invocation has low weight at each of its own cuts.
No condition is imposed when another invocation is addressed. -/
def nativeUseLayerLocallyLow (v : ℕ) (i : Fin 14) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => True
  | k, h+1, q =>
    (∀ hk : k < 14*10, (nativeUseLayerAddress ⟨k,hk⟩).1 = i →
      nativeUseGroupLowWeight v (nativeUseLayerGroup k) q.1) ∧
    nativeUseLayerLocallyLow v i (k+1) h q.2

/-- A good invocation's terminal factor is its literal encoded ideal
logical trajectory, independent of the exceptional invocation's input
or any of its shifted reads. -/
theorem nativeUseLayerProduct_matchesLocalTrajectory (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (φ : Qubits 6 → Unit → ℂ)
    (hState : NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage k i) (z i))
    (hLow : nativeUseLayerLocallyLow v i k h q) :
    NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (physicalReadPathEnd k h) i)
      (nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i) := by
  induction h generalizing k with
  | zero => exact hState
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let reported : W v k := y.1
    let w : W v k := reported+q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    change NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (physicalReadPathEnd (k+1) h) i)
      (nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i)
    apply ih (k+1) (by omega) q.2 y.2 next
    · by_cases hi : (nativeUseLayerAddress j).1 = i
      · subst i
        have hWord : reported ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
            (nativeUseLayerOriginalRawAt v split tr π raw b k) := y.1.property
        exact matches_active v split tr π raw b j z q.1 reported hWord (hLow.1 j.isLt rfl) φ hState
      · exact matches_idle v split tr π b j z w i (Ne.symm hi) φ hState
    · exact hLow.2

private theorem advance_congr_at (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (j : Fin (14*10))
    (z z' : NativeUseLayerLocalAmplitudes v split tr j) (w : W v j) (i : Fin 14) (hi : z i = z' i) :
    nativeUseLayerProductAdvance v split tr π b j z w i = nativeUseLayerProductAdvance v split tr π b j z' w i := by
  by_cases h : i = (nativeUseLayerAddress j).1
  · subst i
    rw [nativeUseLayerProductAdvance_active,nativeUseLayerProductAdvance_active,hi]
  · funext x
    unfold nativeUseLayerProductAdvance
    rw [dif_neg h,dif_neg h,hi]

/-- A local outgoing kernel depends only on the matching local input
column. This includes the faulty invocation even when its initial map
is arbitrary and the other thirteen input coordinates change. -/
theorem nativeUseLayerProductSuffix_congr_at (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z z' : NativeUseLayerLocalAmplitudes v split tr k) (hInput : z i = z' i) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i =
      nativeUseLayerProductSuffix v split tr π raw b k h hK q y z' i := by
  induction h generalizing k with
  | zero => exact hInput
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k)+q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    let next' := nativeUseLayerProductAdvance v split tr π b j z' w
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i =
      nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next' i
    exact ih (k+1) (by omega) q.2 y.2 next next' (advance_congr_at v split tr π b j z z' w i hInput)

/-- The exact product of the original physical branch gains of one
invocation. It depends only on the raw/Fourier record and local settings. -/
noncomputable def nativeUseLayerInvocationGain (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (i : Fin 14) :
    (k h : ℕ) → k+h ≤ 14*10 → FutureUseMasks (nativeUseLayerGroupWidth v) k h →
      FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h → ℂ
  | _, 0, _, _, _ => 1
  | k, h+1, hk, q, y =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    (if (nativeUseLayerAddress j).1 = i then nativeUseLayerGainAt v split tr π b k q.1 y.1 else 1) *
      nativeUseLayerInvocationGain v split tr π raw b i (k+1) h (by omega) q.2 y.2

/-- A good invocation's exact branch scalar is independent of its
logical data column and of every other invocation's input state. -/
theorem nativeUseLayerProduct_localTrajectory_exact (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (φ : Qubits 6 → Unit → ℂ) (c : ℂ)
    (hState : z i = c • nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage k i))
    (hLow : nativeUseLayerLocallyLow v i k h q) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i =
      (c * nativeUseLayerInvocationGain v split tr π raw b i k h hK q y) •
        nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage (physicalReadPathEnd k h) i) := by
  induction h generalizing k c with
  | zero =>
    change z i = (c * 1) • nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage k i)
    simpa only [mul_one] using hState
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := y.1
    let next := nativeUseLayerProductAdvance v split tr π b j z (w+q.1.1)
    let g := if (nativeUseLayerAddress j).1 = i then nativeUseLayerGainAt v split tr π b k q.1 w else 1
    let remainder := nativeUseLayerInvocationGain v split tr π raw b i (k+1) h (by omega) q.2 y.2
    have hNext : next i = (c*g) • nativeUseLocalTrajectoryColumn v split tr (b i) φ
        (nativeUseLayerStage (k+1) i) := by
      by_cases hi : (nativeUseLayerAddress j).1 = i
      · subst i
        have hWord : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
            (nativeUseLayerOriginalRawAt v split tr π raw b k) := y.1.property
        have ha := trajectory_active_eq v split tr π raw b j z q.1 w hWord (hLow.1 j.isLt rfl) φ c hState
        dsimp only at ha
        simpa only [g,if_true] using ha
      · have hNext : next i =
            z i ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_other j i (Ne.symm hi))) := by
          funext x
          unfold next nativeUseLayerProductAdvance
          rw [dif_neg (Ne.symm hi)]
          rfl
        rw [hNext,hState]
        simp only [g,hi,if_false,mul_one]
        exact scaledTrajectory_cast v split tr (b i) φ (nativeUseLayerStage_other j i (Ne.symm hi)).symm c
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i =
      (c * (g * remainder)) • nativeUseLocalTrajectoryColumn v split tr (b i) φ
        (nativeUseLayerStage (physicalReadPathEnd (k+1) h) i)
    rw [← mul_assoc]
    exact ih (k+1) (by omega) q.2 y.2 next (c*g) hNext hLow.2

end QSampVerif.CCZInjection
