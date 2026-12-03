import Theorems.Lem_QSampVerif_RSPHonestTagProduct
import Theorems.Lem_QSampVerif_SourceBank

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The exact source vector for a nine-qubit preparation, in its published
basis and label order. -/
def sourceBankAmplitude (axes : Fin 9 → Axis) (label : Qubits 9) : QState 9 :=
  fun x => ∏ i : Fin 9, sourceTagAmplitude (axes i, label i) (x i)

theorem sourceBankAmplitude_density (axes : Fin 9 → Axis) (label : Qubits 9) :
    Matrix.vecMulVec (sourceBankAmplitude axes label) (star (sourceBankAmplitude axes label)) =
      sourceBankState axes label := by
  ext x y
  simp only [sourceBankAmplitude, Matrix.vecMulVec_apply, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib,
    sourceBankState, Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (congrFun (sourceTagAmplitude_density (axes i, label i)) (x i)) (y i)

variable (r : ℕ) [NeZero r]

/-- Place the complete retained preparations in their original, globally
disjoint attempt banks. The first bit of each bank remains computational. -/
def chronologicalBankInput {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n) : QState n :=
  let choose := rspTagChosenAttempts r log hKeep hb hn
  fun x =>
    (∏ v : RSPTagVertex r,
      sourceBankAmplitude (keptAtTagVertex r log hKeep v).axes (keptAtTagVertex r log hKeep v).label
        (fun j => x (bank (choose v, j)))) * unused x

theorem chronologicalBankInput_factor {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x) :
    let choose := rspTagChosenAttempts r log hKeep hb hn
    let ports := rspTagIncidenceWire r bank choose
    let rest : QState n := fun x =>
      (∏ v : RSPTagVertex r,
        sourceTagAmplitude ((keptAtTagVertex r log hKeep v).axes 0, (keptAtTagVertex r log hKeep v).label 0)
          (x (bank (choose v, 0)))) * unused x
    (∀ x p b, rest (Function.update x (ports p) b) = rest x) ∧
      chronologicalBankInput r log hKeep hb hn bank unused =
        honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest := by
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let ports := rspTagIncidenceWire r bank keep
  let L (v : RSPTagVertex r) (j : Fin 9) :=
    ((keptAtTagVertex r log hKeep v).axes j, (keptAtTagVertex r log hKeep v).label j)
  let rest (x : Qubits n) := (∏ v : RSPTagVertex r, sourceTagAmplitude (L v 0) (x (bank (keep v, 0)))) * unused x
  refine ⟨?_, ?_⟩
  · intro x p b
    change rest (Function.update x (ports p) b) = rest x
    let q := rspTagPort r p
    have hWire : ports p = bank (keep q.1, q.2.succ) := rfl
    have hOff (v : RSPTagVertex r) : bank (keep v, 0) ≠ ports p := by
      intro h
      rw [hWire] at h
      have he := congrArg (fun t : Fin log.attempts × Fin 9 => t.2.val) (bank.injective h)
      change 0 = q.2.val + 1 at he
      omega
    unfold rest
    rw [hWire, hUnused x q.1 q.2.succ b]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [← hWire, Function.update_of_ne (hOff v)]
  · funext x
    change chronologicalBankInput r log hKeep hb hn bank unused x =
      honestTagInput r ports _ rest x
    unfold chronologicalBankInput honestTagInput sourceBankAmplitude rest
    change (∏ v : RSPTagVertex r, ∏ i : Fin 9, sourceTagAmplitude (L v i) (x (bank (keep v, i)))) *
      unused x = _
    have hSplit (v : RSPTagVertex r) :
        (∏ i : Fin 9, sourceTagAmplitude (L v i) (x (bank (keep v, i)))) =
          sourceTagAmplitude (L v 0) (x (bank (keep v, 0))) *
            ∏ j : Fin 8, sourceTagAmplitude (L v j.succ) (x (bank (keep v, j.succ))) :=
      Fin.prod_univ_succ _
    simp_rw [hSplit]
    rw [Finset.prod_mul_distrib]
    have hTags :
        (∏ v : RSPTagVertex r, ∏ j : Fin 8, sourceTagAmplitude (L v j.succ) (x (bank (keep v, j.succ)))) =
          ∏ p : RSPTagEdge r × Bool, sourceTagAmplitude (rspTagPrivateLabel r log (rspTagPort r p)) (x (ports p)) := by
      rw [← Fintype.prod_prod_type (fun p : RSPTagVertex r × Fin 8 =>
        sourceTagAmplitude (L p.1 p.2.succ) (x (bank (keep p.1, p.2.succ))))]
      refine ((rspTagPort r).prod_comp (fun p : RSPTagVertex r × Fin 8 =>
        sourceTagAmplitude (L p.1 p.2.succ) (x (bank (keep p.1, p.2.succ))))).symm.trans ?_
      apply Finset.prod_congr rfl
      intro p _
      rw [rspTagPrivateLabel_kept r log hKeep]
      rfl
    change (∏ v : RSPTagVertex r, sourceTagAmplitude (L v 0) (x (bank (keep v, 0)))) *
        (∏ v : RSPTagVertex r, ∏ j : Fin 8, sourceTagAmplitude (L v j.succ) (x (bank (keep v, j.succ)))) *
        unused x = _
    rw [hTags]
    ring

/-- All physically possible Bell reports of the chronological honest banks
pass the complete degree-eight check. -/
theorem chronologicalTagReport_accepted {n : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (x : Qubits n) :
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    runLayered (rspTagNativeStep r ports).circ (chronologicalBankInput r log hKeep hb hn bank unused) x ≠ 0 →
      rspTagReplyAccepted r log ((rspTagNativeStep r ports).outW.map x) = true := by
  obtain ⟨hRest, hInput⟩ := chronologicalBankInput_factor r log hKeep hb hn bank unused hUnused
  dsimp only
  intro hx
  rw [hInput] at hx
  exact rspTagNativeStep_accepted r _ log _ hRest x hx

private theorem checked_retention {C₀ d K : ℕ} {log : RSPAttemptLog}
    (hCheck : rspAttemptChecks C₀ d K log = true) : K ≤ log.retained.length := by
  simp only [rspAttemptChecks, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  exact hCheck.1

/-- The final report uses the original acceptance predicate once the literal
prefix has completed its source checks. -/
theorem rspVerifierAccepted_of_tagCheck {S : QFHEScheme} (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length d)
    (hCheck : rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) = true)
    (reply : Str)
    (hTag : rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) reply = true) :
    rspVerifierAccepted S κ L bits C₀ d r modes decode coins (raw ++ [reply]) = true := by
  let N := rspAttemptCount C₀ modes.length d
  have hTake : (raw ++ [reply]).take (2 * N) = raw := by rw [← hRound, List.take_left]
  have hGet : (raw ++ [reply]).getD (2 * N) [] = reply := by
    rw [← hRound, List.getD_append_right raw [reply] [] raw.length (le_refl _), Nat.sub_self]
    rfl
  have hLen : (raw ++ [reply]).length = 2 * N + 1 := by simp [hRound, N]
  unfold rspVerifierAccepted
  dsimp only
  rw [show 2 * rspAttemptCount C₀ modes.length d = 2 * N from rfl, hTake, hGet, hLen, hCheck, hTag]
  simp

/-- Completeness at the exact verifier prefix boundary, after the source
checks and with enough chronological preparations for the tag graph. -/
theorem rspVerifierAccepted_of_chronologicalTagReport {n : ℕ} {S : QFHEScheme} (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length d)
    (hGrid : r * r ≤ modes.length)
    (hCheck : rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) = true) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    let hKeep : r * r ≤ log.retained.length := hGrid.trans (checked_retention hCheck)
    let hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ d modes decode coins raw
    ∀ (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
      (_hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
        unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2) v, j)) b) = unused x)
      (x : Qubits n),
      let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
      runLayered (rspTagNativeStep r ports).circ
        (chronologicalBankInput r log hKeep hHistory.1 hHistory.2 bank unused) x ≠ 0 →
      rspVerifierAccepted S κ L bits C₀ d r modes decode coins
        (raw ++ [(rspTagNativeStep r ports).outW.map x]) = true := by
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
  have hKeep : r * r ≤ log.retained.length := hGrid.trans (checked_retention hCheck)
  have hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ d modes decode coins raw
  dsimp only
  intro bank unused hUnused x
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
  intro hx
  let reply := (rspTagNativeStep r ports).outW.map x
  have hTag : rspTagReplyAccepted r log reply = true :=
    chronologicalTagReport_accepted r log hKeep hHistory.1 hHistory.2 bank unused hUnused x hx
  exact rspVerifierAccepted_of_tagCheck r κ L bits C₀ d modes decode coins raw hRound hCheck reply hTag

end

end QSampVerif.HNTest.NativeMeasurement
