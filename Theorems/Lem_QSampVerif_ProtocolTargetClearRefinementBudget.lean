import Theorems.Lem_QSampVerif_ProtocolTargetClearFineHistoryTimeline
import Theorems.Lem_QSampVerif_ProtocolTargetStrictRefinement

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 5400000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev Label (m : ℕ → ℕ) (j : ℕ) := Word m j × Word m j

/-- The original complete clear row weights over strict decoded
refinements share a single incoming mass budget, even when the
private gadget orders are reindexed separately for each refinement. -/
theorem targetChronologicalClearRefinements_mass_le {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (order : TargetStrictDecodedTape lam C → (TargetCCZIndex lam C × Fin 3) → Bool)
    (raw : ∀ j, Word (targetReadPadWidth v lam C) j)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length)
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let n := (targetReadRounds lam C).length
    let D := TargetStrictDecodedTape lam C
    let b (d : D) := d.padRefinement (order d)
    let orders (d : D) (j : ℕ) := if h : j < Last lam C then (b d).order ⟨j,h⟩ else fun _ => false
    let χ (d : D) : B 0 → ℂ := targetClearLoadedGate (orders d) 0 ψ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let U (d : D) := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember (b d)) (some (π,b d))
    let accept (d : D) (j : ℕ) (_ : Word m j) :=
      targetRoundNativeAccept π (b d) d.2.2 ((targetReadRounds lam C)[j]?)
    (∑ d : D, ∑ y : FutureUseOutcomes m raw (accept d) 0 n,
      nativePlainMass (loadedSuffixPlain m B (U d) raw (accept d) 0 n q y (χ d))) ≤ nativePlainMass ψ := by
  intro B m n D b orders χ U accept
  let Y (d : D) := FutureUseOutcomes m raw (accept d) 0 n
  let Hist := Σ d : D, Y d
  let Fine := TargetClearFineHistory v lam C π
  let qAt := nativePacketAbsoluteWords (D := Label m) ((futureUseMasksEquiv m 0 n).symm q)
  let word (r : Hist) := nativePacketAbsoluteOutcomes raw (accept r.1) n r.2
  have hWord (r : Hist) (j : ℕ) (hj : j < n) :
      word r j ∈ targetRoundNativeAccept π (b r.1) r.1.2.2 ((targetReadRounds lam C)[j]?) :=
    nativePacketAbsoluteOutcomes_mem raw (accept r.1) n r.2 j hj
  let gather (r : Hist) : Fine :=
    targetClearFineHistoryOfAbsoluteWords π (b r.1) r.1.2.2 (word r) (hWord r)
  let value := targetClearFineHistoryMass R hOut π split tracks (fun j => (qAt j).1) ψ
  have hGather : Function.Injective gather := by
    intro x x' he
    have hSame (j : Fin n) : word x j.val = word x' j.val :=
      targetClearFineHistoryOfAbsoluteWords_recover π (b x.1) (b x'.1) x.1.2.2 x'.1.2.2
        (word x) (word x') (hWord x) (hWord x') he j
    obtain ⟨d,y⟩ := x
    obtain ⟨d',y'⟩ := x'
    have hDecode : d = d' :=
      targetStrictDecodedTape_eq_of_words π d d' (order d) (order d') (word ⟨d,y⟩)
        (hWord ⟨d,y⟩) (fun j hj => (hSame ⟨j,hj⟩).symm ▸ hWord ⟨d',y'⟩ j hj)
    subst d'
    have hOutcomes : y = y' := by
      apply (terminalReadOutcomesEquiv raw (accept d) 0 n).symm.injective
      funext j
      apply Subtype.ext
      have h : word ⟨d,y⟩ (0+j.val) = word ⟨d,y'⟩ (0+j.val) :=
        (Nat.zero_add j.val).symm ▸ hSame j
      change nativePacketAbsoluteOutcomes raw (accept d) n y (0+j.val) =
        nativePacketAbsoluteOutcomes raw (accept d) n y' (0+j.val) at h
      rwa [nativePacketAbsoluteOutcomes_fin,nativePacketAbsoluteOutcomes_fin] at h
    rw [hOutcomes]
  have hRow (r : Hist) :
      nativePlainMass (loadedSuffixPlain m B (U r.1) raw (accept r.1) 0 n q r.2 (χ r.1)) = value (gather r) := by
    have hq : futureUseMasksEquiv m 0 n (fun j => qAt (0+j.val)) = q :=
      nativePacketAbsoluteLabels_roundtrip m n q
    have hTimeline := loadedSuffixPlain_absoluteOutcomes m (U r.1) raw (accept r.1) n qAt r.2 (χ r.1)
    have hOrder (i : Fin (Last lam C)) : orders r.1 i = (b r.1).order i := dif_pos i.isLt
    rw [hq] at hTimeline
    exact (congrArg nativePlainMass hTimeline).trans
      (targetClearFineHistoryMass_eq_actual R hOut π split tracks (b r.1) r.1.2.2
        (orders r.1) hOrder qAt (word r) (hWord r) ψ)
  let e : Hist ↪ Fine := ⟨gather,hGather⟩
  let f (r : Hist) := nativePlainMass (loadedSuffixPlain m B (U r.1) raw (accept r.1) 0 n q r.2 (χ r.1))
  change (∑ d : D, ∑ y : Y d, f ⟨d,y⟩) ≤ _
  calc
    _ = ∑ r : Hist, f r := (Fintype.sum_sigma f).symm
    _ = ∑ r : Hist, value (gather r) := Finset.sum_congr rfl (fun r _ => hRow r)
    _ = ∑ r ∈ Finset.univ.map e, value r := (Finset.sum_map _ e value).symm
    _ ≤ ∑ r : Fine, value r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := targetClearFineHistoryMass_sum_le R hOut π split tracks (fun j => (qAt j).1) ψ

end QSampVerif
