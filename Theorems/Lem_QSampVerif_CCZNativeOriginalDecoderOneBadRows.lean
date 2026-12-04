import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLowBell

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation PauliBinary
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)

def clearDecoderDataFault {v : ℕ} (π : Equiv.Perm (Positions v)) (d : Fin 11 → Pad (Positions v)) :=
  fun j => (⟨(d j).x ∘ π,(d j).z ∘ π⟩ : Pad (Positions v))

/-- The exact effective measured Pauli time series after an incoming
physical data fault is routed through the decoder's Bell CNOTs. -/
def originalDecoderEffectiveHistory {v : ℕ} (q : ℕ → Word v × Word v)
    (d : Fin 11 → Pad (Positions v)) (k : ℕ) : Word v × Word v :=
  if hk : k < 11 then
    let j : Fin 11 := ⟨k,hk⟩
    let p := originalDecoderHistoryPads q j
    bellFaultWord v 1 (fun _ => addPhysicalPads p.1 (d j)) (fun _ => addPhysicalPads p.2 ⟨(d j).x,0⟩)
  else q k

theorem originalDecoderEffectiveHistory_at {v : ℕ} (q : ℕ → Word v × Word v)
    (d : Fin 11 → Pad (Positions v)) (j : Fin 11) :
    let p := originalDecoderHistoryPads q j
    originalDecoderHistoryPads (originalDecoderEffectiveHistory q d) j =
      (addPhysicalPads p.1 (d j),addPhysicalPads p.2 ⟨(d j).x,0⟩) := by
  intro p
  let e := fun _ : Fin 1 => addPhysicalPads p.1 (d j)
  let f := fun _ : Fin 1 => addPhysicalPads p.2 ⟨(d j).x,0⟩
  let E := bellFaultWordEquiv v 1
  change ((E.symm (originalDecoderEffectiveHistory q d j)).1 0,
    (E.symm (originalDecoderEffectiveHistory q d j)).2 0) = _
  unfold originalDecoderEffectiveHistory
  rw [dif_pos j.isLt]
  change ((E.symm (E (e,f))).1 0,(E.symm (E (e,f))).2 0) = _
  rw [Equiv.symm_apply_apply]

private theorem originalDecoderEffectiveHistory_shift {v : ℕ} (q : ℕ → Word v × Word v)
    (d : Fin 11 → Pad (Positions v)) (j : Fin 11) :
    (originalDecoderEffectiveHistory q d j).1 =
      (q j).1+packBellWords v 1 (fun _ => ((d j).z,(d j).x)) := by
  let p := originalDecoderHistoryPads q j
  unfold originalDecoderEffectiveHistory
  rw [dif_pos j.isLt,← originalDecoderHistoryPads_word q j]
  unfold bellFaultWord addPhysicalPads
  rw [← packBellWords_add]
  rfl

private theorem decoderClearBell_shiftData {v : ℕ} (π : Equiv.Perm (Positions v))
    (w : Word v) (d : Pad (Positions v)) :
    originalDecoderClearBell π (w+packBellWords v 1 (fun _ => (d.z,d.x))) =
      originalDecoderClearBell π w + (d.z ∘ π,d.x ∘ π) := by
  obtain ⟨b,rfl⟩ := (packBellWords v 1).surjective w
  unfold originalDecoderClearBell
  rw [← packBellWords_add,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

private theorem decoderReadBellBank_eq_physical {v n : ℕ} {Ref : Type*}
    (e f : Fin n → Pad (Positions v)) (φ : (Fin n → BellRecord v) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) :
    readAttackedBellPairBank v n e f φ raw r = attackedPhysicalBellPackets v n e f φ raw r := by
  rw [attackedPhysicalBellPackets,bellReadMatrix_apply]
  rfl

private theorem decoderMeasureRawPairs_dataFault {v n : ℕ} {Ref : Type*}
    (d : Fin n → Pad (Positions v)) (φ : (Fin n → BellRecord v) → Ref → ℂ)
    (raw : Fin n → BellRecord v) :
    let f j : Pad (Positions v) := ⟨(d j).x,0⟩
    let s := ∏ j, sign ((raw j).1 ⬝ᵥ (d j).x) * sign (0 : ZMod 2)
    measureRawPairs v n (bellPairBankDataFault v n d φ) raw = s •
      measureRawPairs v n φ (shiftBellFaultReports d f raw) := by
  intro f s
  funext r
  have h := readAttackedBellPairBank_dataFault v n d (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ raw r
  simp only [zero_dotProduct,zero_add,sign_zero,Finset.prod_const_one,one_mul,
    decoderReadBellBank_eq_physical,attackedPhysicalBellPackets,bellReadMatrix_clean] at h
  change measureRawPairs v n (bellPairBankDataFault v n d φ) raw r =
    (s • measureRawPairs v n φ (shiftBellFaultReports d f raw)) r
  change _ = attackedPhysicalBellPackets v n d f φ raw r at h
  rw [h,attackedPhysicalBellPackets_shiftReports]
  simp only [f,s,zero_dotProduct,Pi.smul_apply,smul_eq_mul]

/-- Carry the incoming reconstructed data-control fault through every
exact original clear Bell row while keeping the same outer operator
that came from the actual native Pauli history. -/
theorem originalDecoderLiteralClearDensity_dataFault {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (d : Fin 11 → Pad (Positions v))
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) (G : Matrix Out Ref ℂ) :
    originalDecoderLiteralClearDensity π cap F decoded q
      (bellPairBankDataFault v 11 (clearDecoderDataFault π d) φ) G =
      originalDecoderLiteralClearDensity π cap F decoded (originalDecoderEffectiveHistory q d) φ G := by
  let Q := originalDecoderEffectiveHistory q d
  let m : ℕ → ℕ := fun _ => Width v
  let C := OriginalDecoderBasis v Ref
  let U := originalDecoderPrepareAt v Ref π
  let path := originalDecoderLiteralReadPath cap F π decoded
  let w k := path.select k (path.raw k)
  let accept (k : ℕ) (_ : Word v) := path.accept k
  let read (q' : ℕ → Word v × Word v) (a : (Fin 11 → BellRecord v) → Ref → ℂ)
      (y : FutureUseOutcomes m w accept 0 11) :=
    (loadedSuffixPlain m C U w accept 0 11 (futureUseMasksEquiv m 0 11 (fun j => q' j)) y
      (fun x => a (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) ∘ (originalDecoderFinalBasis v Ref).symm
  let d₀ := clearDecoderDataFault π d
  let φ₁ := bellPairBankDataFault v 11 d₀ φ
  change (∑ y : FutureUseOutcomes m w accept 0 11, amplitudeDensity (G *ᵥ read q φ₁ y)) =
    ∑ y : FutureUseOutcomes m w accept 0 11, amplitudeDensity (G *ᵥ read Q φ y)
  apply Finset.sum_congr rfl
  intro y _
  let report (q' : ℕ → Word v × Word v) (j : Fin 11) :=
    originalDecoderClearBell π (nativePacketAbsoluteOutcomes w accept 11 y j+(q' j).1)
  have hRead (q' : ℕ → Word v × Word v) (a : (Fin 11 → BellRecord v) → Ref → ℂ) :
      read q' a y = measureRawPairs v 11 a (report q') := by
    funext r
    exact originalDecoderLoadedSuffixPlain_eq_measureRawPairs π w accept q' y
      (fun x => a (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2) ((originalDecoderFinalBasis v Ref).symm r)
  have hShift : report Q = shiftBellFaultReports d₀ (fun j => ⟨(d₀ j).x,0⟩) (report q) := by
    funext j
    unfold report Q
    rw [originalDecoderEffectiveHistory_shift,← add_assoc,decoderClearBell_shiftData]
    rfl
  rw [hRead,hRead]
  have hd := decoderMeasureRawPairs_dataFault d₀ φ (report q)
  dsimp only at hd
  rw [hd,← hShift]
  apply originalDecoderBell_conjugatePhase
  exact originalDecoderBell_pairPhase _ _

/-- Apply the original one-bad effective cut tests to the actual
decoder clear history, retaining its original separate outer operator. -/
theorem originalDecoderLiteralClearDensity_oneBad_lowWeight {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (G : Matrix Out Ref ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads q)) :
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) (originalDecoderHistoryPads q) j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) (originalDecoderHistoryPads q) j).2
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    originalDecoderLiteralClearDensity π cap F decoded q
        (bellPairBankDataFault v 11 (clearDecoderDataFault π (decoderMeasuredControlPads bad syn)) φ) G =
      if bellPairHistoryPasses v 11 π e f then
        originalDecoderLiteralClearDensity π cap F decoded (fun _ => (0,0)) φ G else 0 := by
  intro e f φ
  rw [originalDecoderLiteralClearDensity_dataFault]
  let Q := originalDecoderEffectiveHistory q (decoderMeasuredControlPads bad syn)
  have hEff (j : Fin 11) : originalDecoderHistoryPads Q j =
      decoderEffectiveFaults (reconstructedDecoderInput bad syn) (originalDecoderHistoryPads q) j := by
    rw [originalDecoderEffectiveHistory_at,decoderMeasuredControlPads_formula]
    rfl
  have h := originalDecoderLiteralClearDensity_lowWeight π cap F decoded Q ψ G hWidth
    (fun j => by rw [hEff]; exact (hLow j).1) (fun j => by rw [hEff]; exact (hLow j).2)
  dsimp only at h
  simp only [hEff] at h
  exact h

/-- The stopped one-bad history carries exactly the effective native
decoder trap test for either endpoint of any of its eleven Bell cuts. -/
theorem originalDecoderLiteralClearDensity_oneBad_trapZero {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (useTape : ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
      (Fin ((nativeUseLayerGroup k).width v) → ZMod 2))
    (syn : SyndromeRegisters (Pad (Positions v)))
    (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (G : Matrix Out Ref ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2)
    (hTrap : ¬ (oneBadReadSupport v split bad useTape syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked) :
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    originalDecoderLiteralClearDensity π cap F decoded q
        (bellPairBankDataFault v 11 (clearDecoderDataFault π (decoderMeasuredControlPads bad syn)) φ) G = 0 := by
  intro φ
  rw [originalDecoderLiteralClearDensity_dataFault]
  let Q := originalDecoderEffectiveHistory q (decoderMeasuredControlPads bad syn)
  have hEff : originalDecoderHistoryPads Q j.1 =
      decoderEffectiveFaults (reconstructedDecoderInput bad syn) (originalDecoderHistoryPads q) j.1 := by
    rw [originalDecoderEffectiveHistory_at,decoderMeasuredControlPads_formula]
    rfl
  apply originalDecoderLiteralClearDensity_trapZero π cap F decoded Q ψ G hWidth j.1
  rw [hEff]
  by_cases hx : j.2 = 0
  · left
    simpa only [oneBadReadSupport,oneBadReadBasis,hx,if_true] using hTrap
  · right
    simpa only [oneBadReadSupport,oneBadReadBasis,hx,if_false] using hTrap

end QSampVerif.TriorthogonalCCZ
