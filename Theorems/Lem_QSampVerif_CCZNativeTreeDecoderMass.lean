import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderOutput

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical

private theorem decoderHData_injective : Function.Injective decoderHData :=
  fun _ _ h => decoderHadamardWire.injective (finProdFinEquiv.injective h)

/-- Each original decoder read preserves the key on every later data packet. -/
theorem decoderFramePrefix_pending {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42) (n : Fin 12)
    (z : RegisterKeys v 42 × ℂ) (h : decoderFramePrefix π keys raw k n = some z)
    (g : Fin 11) (hg : n.val ≤ g.val) : z.1 (decoderHData g) = k (decoderHData g) := by
  induction n using Fin.induction generalizing z with
  | zero =>
    change some (k,1) = some z at h
    exact congrArg (fun p : RegisterKeys v 42 × ℂ => p.1 (decoderHData g)) (Option.some.inj h).symm
  | succ j ih =>
    have hjg : j.val < g.val := Nat.lt_of_succ_le hg
    have hNe : decoderHData g ≠ decoderHData j := fun he =>
      (Nat.ne_of_gt hjg) (congrArg Fin.val (decoderHData_injective he))
    simp only [decoderFramePrefix,Fin.induction_succ] at h
    change ((decoderFramePrefix π keys raw k j.castSucc).bind (decoderFrameStep π keys raw j)) = some z at h
    cases hPrev : decoderFramePrefix π keys raw k j.castSucc with
    | none => simp [hPrev] at h
    | some old =>
      simp only [hPrev,Option.bind_some,decoderFrameStep] at h
      cases hd : decodeBell v π (old.1 (decoderHData j)) (keys j).1 (raw j) with
      | none => simp [hd] at h
      | some b =>
        simp only [hd,Option.pure_def] at h
        rw [← Option.some.inj h]
        dsimp only
        rw [Function.update_of_ne hNe]
        exact ih old hPrev hjg.le

private theorem decoderFrameStep_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (g : Fin 11) (p : RegisterKeys v 42 × ℂ) :
    acceptedTraceWeight (decoderFrameStep π keys raw g p) =
      ‖p.2‖^2 * ‖authenticatedHadamardScale v π (p.1 (decoderHData g)) (keys g).1 (keys g).2 (raw g)‖^2 := by
  unfold decoderFrameStep authenticatedHadamardScale
  cases he : decodeBell v π (p.1 (decoderHData g)) (keys g).1 (raw g) <;>
    simp [he,acceptedTraceWeight,mul_pow]

/-- The raw decoder coefficients factor exactly over the eleven original
physical Bell records. No other decoder measurement can change the key on
a still-open decoder input. -/
theorem decoderFramePrefix_weight_product {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42) (n : Fin 12) :
    acceptedTraceWeight (decoderFramePrefix π keys raw k n) =
      ∏ g ∈ Finset.univ.filter (fun g : Fin 11 => g.val < n.val),
        ‖authenticatedHadamardScale v π (k (decoderHData g)) (keys g).1 (keys g).2 (raw g)‖^2 := by
  induction n using Fin.induction with
  | zero => simp [decoderFramePrefix,acceptedTraceWeight]
  | succ j ih =>
    let prev := Finset.univ.filter (fun g : Fin 11 => g.val < j.val)
    have hNew : Finset.univ.filter (fun g : Fin 11 => g.val < j.succ.val) = insert j prev := by
      ext g
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_succ,Finset.mem_insert,prev]
      constructor
      · intro h
        by_cases he : g = j
        · exact Or.inl he
        · exact Or.inr (by have hne : g.val ≠ j.val := fun e => he (Fin.ext e); omega)
      · rintro (rfl | h) <;> omega
    rw [hNew,Finset.prod_insert (by simp [prev])]
    change acceptedTraceWeight ((decoderFramePrefix π keys raw k j.castSucc).bind (decoderFrameStep π keys raw j)) =
      ‖authenticatedHadamardScale v π (k (decoderHData j)) (keys j).1 (keys j).2 (raw j)‖^2 * _
    change acceptedTraceWeight (decoderFramePrefix π keys raw k j.castSucc) =
      ∏ g ∈ prev, ‖authenticatedHadamardScale v π (k (decoderHData g)) (keys g).1 (keys g).2 (raw g)‖^2 at ih
    rw [← ih]
    cases hPrev : decoderFramePrefix π keys raw k j.castSucc with
    | none => simp [acceptedTraceWeight]
    | some p =>
      simp only [Option.bind_some,decoderFrameStep_weight]
      rw [decoderFramePrefix_pending π keys raw k j.castSucc p hPrev j (by rfl)]
      exact mul_comm _ _

/-- Over all original eleven-packet records, the decoder accepts with
total coefficient weight one for arbitrary incoming and fresh pair keys. -/
theorem decoderFramePrefix_totalWeight {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : DecoderPairKeys v) (k : RegisterKeys v 42) :
    ∑ raw, acceptedTraceWeight (decoderFramePrefix π keys raw k 11) = 1 := by
  let f (g : Fin 11) (r : BellRecord v) :=
    ‖authenticatedHadamardScale v π (k (decoderHData g)) (keys g).1 (keys g).2 r‖^2
  simp only [decoderFramePrefix_weight_product]
  have he : Finset.univ.filter (fun g : Fin 11 => g.val < (11 : Fin 12).val) = Finset.univ :=
    Finset.filter_true_of_mem fun g _ => g.isLt
  rw [he]
  change (∑ raw : Fin 11 → BellRecord v, ∏ g, f g (raw g)) = 1
  rw [← Fintype.prod_sum f]
  simp only [f,authenticatedHadamardScale_weight,Finset.prod_const_one]

end QSampVerif.TriorthogonalCCZ
