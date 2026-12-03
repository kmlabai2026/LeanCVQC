import Theorems.Lem_QSampVerif_RSPHonestTagBell
import Theorems.Lem_QSampVerif_RSPVerifierPrefix

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

private theorem retained_empty :
    (∀ p ∈ RSPAttemptLog.empty.retained, p.attempt < RSPAttemptLog.empty.attempts) ∧
      (RSPAttemptLog.empty.retained.map RSPRetainedPreparation.attempt).Nodup := by
  simp [RSPAttemptLog.empty]

private theorem retention_record (K : ℕ) (log : RSPAttemptLog) (A : RSPAttemptRequest) (decoded second : Str)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let out := rspRecordAttempt K log A decoded second
    (∀ p ∈ out.retained, p.attempt < out.attempts) ∧
      (out.retained.map RSPRetainedPreparation.attempt).Nodup := by
  cases A with
  | test trial =>
    exact ⟨fun p hp => (hb p hp).trans (Nat.lt_succ_self _), hn⟩
  | prepare axes =>
    dsimp only [rspRecordAttempt]
    split
    · constructor
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Nat.lt_succ_self _
        · exact (hb p hp).trans (Nat.lt_succ_self _)
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hn⟩
        rintro h
        obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        exact (Nat.ne_of_lt (hb p hp)) he
    · exact ⟨fun p hp => (hb p hp).trans (Nat.lt_succ_self _), hn⟩

private theorem retention_replay {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (log : RSPAttemptLog) (rows : List (RSPAttemptCoins S κ L bits × (Str × Str)))
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let out := rspReplayAttempts decode C₀ d modes log rows
    (∀ p ∈ out.retained, p.attempt < out.attempts) ∧
      (out.retained.map RSPRetainedPreparation.attempt).Nodup := by
  induction rows generalizing log with
  | nil => exact ⟨hb, hn⟩
  | cons row rows ih =>
    let next := rspReplayAttempt decode C₀ d modes log row.1 row.2
    have h : (∀ p ∈ next.retained, p.attempt < next.attempts) ∧
        (next.retained.map RSPRetainedPreparation.attempt).Nodup :=
      retention_record modes.length log _ _ _ hb hn
    exact ih next h.1 h.2

/-- The actual replay never retains the same physical attempt twice. -/
theorem rspVerifierPrefixLog_retained_banks (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw
    (∀ p ∈ log.retained, p.attempt < log.attempts) ∧
      (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
  unfold rspVerifierPrefixLog
  exact retention_replay decode C₀ d modes RSPAttemptLog.empty _ retained_empty.1 retained_empty.2

variable (r : ℕ) [NeZero r]

/-- Row-major ordering of retained vertices. -/
def rspTagVertexOrder : RSPTagVertex r ≃ Fin (r * r) :=
  (Equiv.prodCongr (ZMod.finEquiv r).toEquiv.symm (ZMod.finEquiv r).toEquiv.symm).trans finProdFinEquiv

private theorem finEquiv_index (x : ZMod r) : ((ZMod.finEquiv r).symm x).val = x.val := by
  cases r with
  | zero => exact (by have h := NeZero.ne 0; contradiction)
  | succ t => rfl

theorem rspTagVertexOrder_index (v : RSPTagVertex r) :
    (rspTagVertexOrder r v).val = v.1.val * r + v.2.val := by
  change ((ZMod.finEquiv r).symm v.2).val + r * ((ZMod.finEquiv r).symm v.1).val = _
  rw [finEquiv_index, finEquiv_index]
  ac_rfl

/-- Four edge records per vertex, with consecutive XX and ZZ slots. -/
def rspTagEdgeOrder : RSPTagEdge r ≃ Fin (r * r * 4) :=
  (Equiv.prodCongr (rspTagVertexOrder r) (Equiv.refl _)).trans finProdFinEquiv

def rspTagReportOrder : (RSPTagEdge r × Bool) ≃ Fin (r * r * 4 * 2) :=
  (Equiv.prodCongr (rspTagEdgeOrder r) finTwoEquiv.symm).trans finProdFinEquiv

theorem rspTagReportOrder_index (e : RSPTagEdge r) (b : Bool) :
    (rspTagReportOrder r (e, b)).val = rspTagEdgeReportIndex r e + b.toNat := by
  change (finTwoEquiv.symm b).val + 2 * (e.2.val + 4 * (rspTagVertexOrder r e.1).val) = _
  have hb : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [hb, rspTagVertexOrder_index, rspTagEdgeReportIndex]
  omega

def keptAtTagVertex (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (v : RSPTagVertex r) : RSPRetainedPreparation :=
  log.retained.reverse.get ⟨(rspTagVertexOrder r v).val, by
    rw [List.length_reverse]
    exact (rspTagVertexOrder r v).isLt.trans_le hKeep⟩

/-- Recover the physical attempt index from the verifier's chronological
retention order. Its injectivity uses only the replay invariants. -/
def rspTagChosenAttempts (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) : RSPTagVertex r ↪ Fin log.attempts where
  toFun v := ⟨(keptAtTagVertex r log hKeep v).attempt, hb _ (List.mem_reverse.mp (List.get_mem ..))⟩
  inj' v w h := by
    let a : List ℕ := log.retained.reverse.map RSPRetainedPreparation.attempt
    have ha : a.Nodup := by simpa [a, List.map_reverse] using hn
    let i : Fin a.length := ⟨(rspTagVertexOrder r v).val, by
      simpa [a] using (rspTagVertexOrder r v).isLt.trans_le hKeep⟩
    let j : Fin a.length := ⟨(rspTagVertexOrder r w).val, by
      simpa [a] using (rspTagVertexOrder r w).isLt.trans_le hKeep⟩
    have hget : a.get i = a.get j := by
      change (log.retained.reverse.map RSPRetainedPreparation.attempt)[i.val]'i.isLt =
        (log.retained.reverse.map RSPRetainedPreparation.attempt)[j.val]'j.isLt
      rw [List.getElem_map, List.getElem_map]
      exact congrArg Fin.val h
    have he := congrArg Fin.val ((List.nodup_iff_injective_get.mp ha) hget)
    exact (rspTagVertexOrder r).injective (Fin.ext he)

theorem rspTagPrivateLabel_kept (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (p : RSPTagVertex r × Fin 8) :
    rspTagPrivateLabel r log p =
      ((keptAtTagVertex r log hKeep p.1).axes p.2.succ, (keptAtTagVertex r log hKeep p.1).label p.2.succ) := by
  have h : p.1.1.val * r + p.1.2.val < log.retained.reverse.length := by
    rw [← rspTagVertexOrder_index r p.1, List.length_reverse]
    exact (rspTagVertexOrder r p.1).isLt.trans_le hKeep
  unfold rspTagPrivateLabel
  dsimp only
  rw [List.getElem?_eq_getElem h]
  have he : log.retained.reverse[p.1.1.val * r + p.1.2.val] = keptAtTagVertex r log hKeep p.1 := by
    apply congrArg log.retained.reverse.get
    exact Fin.ext (rspTagVertexOrder_index r p.1).symm
  rw [he]

/-- Interpret the graph incidences as actual, distinct physical qubits in the
retained attempt banks. The computation coordinate zero is never selected. -/
def rspTagIncidenceWire {n N : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N) :
    (RSPTagEdge r × Bool) ↪ Fin n :=
  ((rspTagPort r).toEmbedding.trans
    (Function.Embedding.prodMap keep ⟨Fin.succ, Fin.succ_injective _⟩)).trans bank

def rspTagNativeWord {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (e : RSPTagEdge r) : List (Instr n) :=
  pairBellWord (ports (e, false)) (ports (e, true)) (fun h => Bool.noConfusion (congrArg Prod.snd (ports.injective h)))

def rspTagNativeStep {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) : RoundStep n where
  inW := []
  circ := singletonLayers [(List.finRange (r * r * 4)).flatMap fun i => rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)]
  outW := List.ofFn (ports ∘ (rspTagReportOrder r).symm)

theorem rspTagNativeStep_valid {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    (rspTagNativeStep r ports).inW.Nodup ∧ (rspTagNativeStep r ports).outW.Nodup ∧
      ∀ l ∈ (rspTagNativeStep r ports).circ, LayerOk l :=
  ⟨List.nodup_nil, List.nodup_ofFn_ofInjective (ports.injective.comp (rspTagReportOrder r).symm.injective),
    singletonLayers_layerOk _⟩

theorem rspTagNativeStep_report_length {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    (rspTagNativeStep r ports).outW.length = 8 * r ^ 2 := by
  change (List.ofFn (ports ∘ (rspTagReportOrder r).symm)).length = _
  rw [List.length_ofFn]
  ring

theorem rspTagNativeStep_getD {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) (x : Qubits n)
    (e : RSPTagEdge r) (b : Bool) :
    ((rspTagNativeStep r ports).outW.map x).getD (rspTagEdgeReportIndex r e + b.toNat) false = x (ports (e, b)) := by
  let i := rspTagReportOrder r (e, b)
  rw [← rspTagReportOrder_index r e b]
  change ((List.ofFn (ports ∘ (rspTagReportOrder r).symm)).map x).getD i.val false = _
  rw [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  change x (ports ((rspTagReportOrder r).symm (rspTagReportOrder r (e, b)))) = _
  rw [Equiv.symm_apply_apply]

end QSampVerif.HNTest.NativeMeasurement
