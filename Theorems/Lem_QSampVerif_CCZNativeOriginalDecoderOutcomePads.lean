import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderBellDensity

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)
private abbrev PadTable (v : ℕ) := Fin 11 → PairPad v
private abbrev WordTable (v : ℕ) := Fin 11 → Word v
private abbrev Outcomes {v : ℕ} (w : ℕ → Word v) (accept : ℕ → Word v → Finset (Word v)) :=
  FutureUseOutcomes (fun _ => Width v) w accept 0 11

private abbrev decoderLiteralMasks {v : ℕ} (p : PadTable v) (j : Fin 11) :=
  physicalBellWordPad v 1 (fun _ => (p j).1) (fun _ => (p j).2)

private abbrev DecoderPadsAccepted {v : ℕ} (w : ℕ → Word v) (accept : ℕ → Word v → Finset (Word v))
    (p : PadTable v) := ∀ j : Fin 11, w (0+j.val)+(decoderLiteralMasks p j).1 ∈ accept (0+j.val) (w (0+j.val))

private noncomputable def decoderOutcomePadTable {v : ℕ} (w : ℕ → Word v) :
    PadTable v ≃ WordTable v × WordTable v :=
  let m : ℕ → ℕ := fun _ => Width v
  (originalDecoderPadTape v).trans (((futureUseMasksEquiv m 0 11).symm).trans
    ((Equiv.arrowProdEquivProdArrow (Fin 11) (fun _ => Word v) (fun _ => Word v)).trans
      ((Equiv.addLeft (fun j : Fin 11 => w (0+j.val))).prodCongr (Equiv.refl _))))

private theorem decoderOutcomePadTable_apply {v : ℕ} (w : ℕ → Word v) (p : PadTable v) :
    decoderOutcomePadTable w p = (fun j => w (0+j.val)+(decoderLiteralMasks p j).1, fun j => (decoderLiteralMasks p j).2) := by
  unfold decoderOutcomePadTable
  simp only [Equiv.trans_apply,originalDecoderPadTape_table,Equiv.symm_apply_apply]
  rfl

/-- The accepted original consumed keys are in bijection with their
strict native outcome tape and the independent complete phase-mask table. -/
noncomputable def originalDecoderOutcomePadsEquiv {v : ℕ} (w : ℕ → Word v)
    (accept : ℕ → Word v → Finset (Word v)) :
    {p : PadTable v // DecoderPadsAccepted w accept p} ≃ Outcomes w accept × WordTable v :=
  let good (x : WordTable v × WordTable v) := ∀ j : Fin 11, x.1 j ∈ accept (0+j.val) (w (0+j.val))
  let split : {x : WordTable v × WordTable v // good x} ≃
      (∀ j : Fin 11, ↥(accept (0+j.val) (w (0+j.val)))) × WordTable v :=
    ⟨fun x => (fun j => ⟨x.1.1 j,x.2 j⟩,x.1.2),fun y => ⟨(fun j => (y.1 j).val,y.2),fun j => (y.1 j).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  ((decoderOutcomePadTable w).subtypeEquiv (q := good) (by
    intro p
    rw [decoderOutcomePadTable_apply])).trans (split.trans ((terminalReadOutcomesEquiv w accept 0 11).prodCongr (Equiv.refl _)))

theorem originalDecoderOutcomePadsEquiv_word {v : ℕ} (w : ℕ → Word v)
    (accept : ℕ → Word v → Finset (Word v))
    (p : {p : PadTable v // DecoderPadsAccepted w accept p}) (j : Fin 11) :
    nativePacketAbsoluteOutcomes w accept 11 (originalDecoderOutcomePadsEquiv w accept p).1 j =
      w j+(decoderLiteralMasks p.1 j).1 := by
  have h := nativePacketAbsoluteOutcomes_fin w accept 11 (originalDecoderOutcomePadsEquiv w accept p).1 j
  have hAt := congrArg (nativePacketAbsoluteOutcomes w accept 11 (originalDecoderOutcomePadsEquiv w accept p).1)
    (Nat.zero_add j.val).symm
  rw [hAt.trans h]
  unfold originalDecoderOutcomePadsEquiv
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,Equiv.symm_apply_apply]
  change (decoderOutcomePadTable w p.1).1 j = _
  rw [decoderOutcomePadTable_apply]
  change w (0+j.val)+(decoderLiteralMasks p.1 j).1 = _
  rw [Nat.zero_add]

/-- Fix the actual native decoder history and carry its common outer
operator through the accepted clear outcome sum. This is exactly the
original consumed key sum, averaged over its independent phase masks. -/
theorem originalDecoderOutcomeSum_eq_bellDensity {v : ℕ} {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (w : ℕ → Word v) (accept : ℕ → Word v → Finset (Word v))
    (q : ℕ → Word v × Word v) (raw : Fin 11 → BellRecord v)
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) (G : Matrix Out Ref ℂ)
    (hRaw : ∀ j : Fin 11, w j = packBellWords v 1 (fun _ => raw j)) :
    let m : ℕ → ℕ := fun _ => Width v
    let U := originalDecoderPrepareAt v Ref π
    let ξ (x : OriginalDecoderBasis v Ref 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
    let e j := (originalDecoderHistoryPads q j).1
    let f j := (originalDecoderHistoryPads q j).2
    let branch (p : PadTable v) := amplitudeDensity (G *ᵥ
      attackedPhysicalBellPackets v 11 e f
        (encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2) φ) raw)
    let clear (y : Outcomes w accept) :=
      let row := loadedSuffixPlain m (OriginalDecoderBasis v Ref) U w accept 0 11
        (futureUseMasksEquiv m 0 11 fun i => q i) y ξ
      amplitudeDensity (G *ᵥ (row ∘ (originalDecoderFinalBasis v Ref).symm))
    (∑ p : PadTable v, if DecoderPadsAccepted w accept p then branch p else 0) =
      (Fintype.card (WordTable v) : ℂ) • ∑ y : Outcomes w accept, clear y := by
  intro m U ξ e f branch clear
  let good : PadTable v → Prop := DecoderPadsAccepted w accept
  let E := originalDecoderOutcomePadsEquiv w accept
  have hBranch (p : {p : PadTable v // good p}) : branch p.1 = clear (E p).1 := by
    symm
    apply originalDecoderLoadedSuffixPlain_bellDensity π w accept q (E p).1
    intro j
    rw [originalDecoderOutcomePadsEquiv_word w accept p j,hRaw j]
  have hEq : (∑ p : {p : PadTable v // good p}, branch p.1) =
      ∑ yz : Outcomes w accept × WordTable v, clear yz.1 :=
    Fintype.sum_equiv E _ _ hBranch
  change (∑ p : PadTable v, if good p then branch p else 0) = _
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ,hEq,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul,Finset.smul_sum]

end QSampVerif.TriorthogonalCCZ
