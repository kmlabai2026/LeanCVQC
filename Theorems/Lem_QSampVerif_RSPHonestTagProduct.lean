import Theorems.Lem_QSampVerif_RSPHonestTagPlacement
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

variable (r : ℕ) [NeZero r]

private def tagEdgeFactor {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (done : Finset (RSPTagEdge r))
    (j : RSPTagEdge r) (x : Qubits n) : ℂ :=
  let a := x (ports (j, false))
  let b := x (ports (j, true))
  if j ∈ done then tagBellAmplitude (lab (j, false)) (lab (j, true)) a b
  else sourceTagAmplitude (lab (j, false)) a * sourceTagAmplitude (lab (j, true)) b

private def tagPayload {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (done : Finset (RSPTagEdge r)) (rest : QState n) : QState n :=
  fun x => (∏ j : RSPTagEdge r, tagEdgeFactor r ports lab done j x) * rest x

private theorem tagPayload_insert {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (done : Finset (RSPTagEdge r)) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (j : RSPTagEdge r) (hDone : j ∉ done) :
    runLayer (rspTagNativeWord r ports j) (tagPayload r ports lab done rest) =
      tagPayload r ports lab (insert j done) rest := by
  let residual (x : Qubits n) :=
    (∏ k ∈ (Finset.univ : Finset (RSPTagEdge r)).erase j, tagEdgeFactor r ports lab done k x) * rest x
  have hIn : tagPayload r ports lab done rest = fun x =>
      sourceTagAmplitude (lab (j, false)) (x (ports (j, false))) *
      sourceTagAmplitude (lab (j, true)) (x (ports (j, true))) * residual x := by
    funext x
    unfold tagPayload residual
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), tagEdgeFactor, if_neg hDone]
    ring
  have hKeep (x : Qubits n) (u v : Bool) :
      residual (Function.update (Function.update x (ports (j, false)) u) (ports (j, true)) v) = residual x := by
    unfold residual
    rw [hRest, hRest]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hn : k ≠ j := (Finset.mem_erase.mp hk).1
    have hOff (c d : Bool) : ports (k, c) ≠ ports (j, d) := fun h => hn (congrArg Prod.fst (ports.injective h))
    simp only [tagEdgeFactor, Function.update_of_ne (hOff _ _)]
  funext x
  rw [hIn, rspTagNativeWord, tagBellWord_on_factors _ _ _ _ _ _ hKeep]
  unfold tagPayload residual
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hHere : tagEdgeFactor r ports lab (insert j done) j x =
      tagBellAmplitude (lab (j, false)) (lab (j, true)) (x (ports (j, false))) (x (ports (j, true))) := by
    simp [tagEdgeFactor]
  rw [hHere, mul_assoc]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hn := (Finset.mem_erase.mp hk).1
  simp only [tagEdgeFactor, Finset.mem_insert, hn, false_or]

private theorem tagPayload_word {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (jobs : List (RSPTagEdge r)) (hn : jobs.Nodup)
    (done : Finset (RSPTagEdge r)) (hFresh : ∀ j ∈ jobs, j ∉ done) :
    runLayer (jobs.flatMap (rspTagNativeWord r ports)) (tagPayload r ports lab done rest) =
      tagPayload r ports lab (done ∪ jobs.toFinset) rest := by
  induction jobs generalizing done with
  | nil => simp [runLayer]
  | cons j jobs ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, show ∀ U V : List (Instr n), ∀ ψ : QState n,
      runLayer (U ++ V) ψ = runLayer V (runLayer U ψ) from fun _ _ _ => List.foldl_append ..,
      tagPayload_insert r ports lab done rest hRest j (hFresh _ (List.mem_cons_self ..))]
    rw [ih hn (insert j done)]
    · have hUnion : insert j done ∪ jobs.toFinset = done ∪ (j :: jobs).toFinset := by
        ext k
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      rw [hUnion]
    · intro k hk
      have hne : k ≠ j := fun h => hj (h ▸ hk)
      simp only [Finset.mem_insert, hne, false_or]
      exact hFresh k (List.mem_cons_of_mem _ hk)

/-- An honest input is the product of the source tags placed at all eight
incidences, times the unchanged state of the remaining wires. -/
def honestTagInput {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (rest : QState n) : QState n :=
  fun x => (∏ j : RSPTagEdge r × Bool, sourceTagAmplitude (lab j) (x (ports j))) * rest x

/-- The physical Bell rotation acts on every placed pair, preserving the
unmeasured computation wires and the other memory. -/
theorem rspTagNativeStep_run_product {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (lab : RSPTagEdge r × Bool → Axis × Bool) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (x : Qubits n) :
    runLayered (rspTagNativeStep r ports).circ (honestTagInput r ports lab rest) x =
      (∏ j : RSPTagEdge r,
        tagBellAmplitude (lab (j, false)) (lab (j, true)) (x (ports (j, false))) (x (ports (j, true)))) * rest x := by
  let jobs := (List.finRange (r * r * 4)).map (rspTagEdgeOrder r).symm
  have hn : jobs.Nodup := (List.nodup_finRange _).map (rspTagEdgeOrder r).symm.injective
  have hAll : jobs.toFinset = Finset.univ := by
    ext j
    simp only [jobs, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ, iff_true]
    exact ⟨rspTagEdgeOrder r j, (rspTagEdgeOrder r).symm_apply_apply j⟩
  have hInput : honestTagInput r ports lab rest = tagPayload r ports lab ∅ rest := by
    funext x
    unfold honestTagInput tagPayload
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, tagEdgeFactor, Finset.notMem_empty, if_false]
    simp_rw [mul_comm]
  unfold rspTagNativeStep
  rw [singletonLayers_run, hInput]
  have hJobs : jobs.flatMap (rspTagNativeWord r ports) =
      (List.finRange (r * r * 4)).flatMap (fun i => rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)) :=
    List.flatMap_map _ _ _
  rw [← hJobs]
  change runLayer (jobs.flatMap (rspTagNativeWord r ports)) (tagPayload r ports lab ∅ rest) x = _
  rw [tagPayload_word r ports lab rest hRest jobs hn ∅ (fun j _ => Finset.notMem_empty j), hAll]
  simp [tagPayload, tagEdgeFactor]

private theorem rspTagReplyAccepted_of_edges (log : RSPAttemptLog) (raw : Str)
    (hLen : 8 * r ^ 2 ≤ raw.length)
    (hEdge : ∀ e : RSPTagEdge r,
      rspTagEdgeAccepted (rspTagPrivateLabel r log (rspTagPort r (e, false)))
        (rspTagPrivateLabel r log (rspTagPort r (e, true)))
        (raw.getD (rspTagEdgeReportIndex r e) false) (raw.getD (rspTagEdgeReportIndex r e + 1) false) = true) :
    rspTagReplyAccepted r log raw = true := by
  unfold rspTagReplyAccepted
  simp only [decide_eq_true_eq.mpr hLen, Bool.true_and]
  apply List.all_eq_true.mpr
  intro x _
  apply List.all_eq_true.mpr
  intro y _
  apply List.all_eq_true.mpr
  intro j _
  exact hEdge ((x.val, y.val), j)

/-- Every nonzero physical outcome on honest source tags passes the literal
verifier check, including both independently placed ends of any loop. -/
theorem rspTagNativeStep_accepted {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (log : RSPAttemptLog) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x)
    (x : Qubits n)
    (hx : runLayered (rspTagNativeStep r ports).circ
      (honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest) x ≠ 0) :
    rspTagReplyAccepted r log ((rspTagNativeStep r ports).outW.map x) = true := by
  let raw := (rspTagNativeStep r ports).outW.map x
  have hLen : 8 * r ^ 2 ≤ raw.length := by simp [raw, rspTagNativeStep_report_length]
  refine rspTagReplyAccepted_of_edges r log raw hLen fun e => ?_
  have hX : raw.getD (rspTagEdgeReportIndex r e) false = x (ports (e, false)) := by
    simpa only [Bool.toNat_false, Nat.add_zero] using rspTagNativeStep_getD r ports x e false
  have hZ : raw.getD (rspTagEdgeReportIndex r e + 1) false = x (ports (e, true)) :=
    rspTagNativeStep_getD r ports x e true
  rw [hX, hZ]
  by_contra hn
  have hReject := Bool.eq_false_of_not_eq_true hn
  have hZero := tagBellAmplitude_rejected_zero _ _ _ _ hReject
  apply hx
  rw [rspTagNativeStep_run_product r ports _ rest hRest x]
  rw [Finset.prod_eq_zero (Finset.mem_univ e) hZero, zero_mul]


/-- The actual report projectors put all Born weight on reports accepted by
the verifier's tag predicate. -/
theorem rspTagNativeStep_pass_mass {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n)
    (log : RSPAttemptLog) (rest : QState n)
    (hRest : ∀ x p b, rest (Function.update x (ports p) b) = rest x) :
    let P := rspTagNativeStep r ports
    let input := honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest
    let output := runLayered P.circ input
    (∑ a : Qubits P.outW.length, if rspTagReplyAccepted r log (List.ofFn a) then
      bornWeight (project P.outW a output) else 0) = bornWeight input := by
  let P := rspTagNativeStep r ports
  let input := honestTagInput r ports (fun p => rspTagPrivateLabel r log (rspTagPort r p)) rest
  let output := runLayered P.circ input
  have hTerm (a : Qubits P.outW.length) :
      (if rspTagReplyAccepted r log (List.ofFn a) then bornWeight (project P.outW a output) else 0) =
        bornWeight (project P.outW a output) := by
    by_cases hPass : rspTagReplyAccepted r log (List.ofFn a) = true
    · rw [if_pos hPass]
    · rw [if_neg hPass]
      have hz : project P.outW a output = 0 := by
        funext x
        unfold project
        split
        · rename_i hProj
          have hFun : a = fun i => x (P.outW.get i) := (funext hProj).symm
          have hReport : List.ofFn a = P.outW.map x := by
            rw [hFun]
            change List.ofFn (x ∘ P.outW.get) = _
            rw [← List.map_ofFn (f := P.outW.get) (g := x)]
            congr 1
            exact List.ofFn_getElem
          by_contra hNonzero
          apply hPass
          rw [hReport]
          exact rspTagNativeStep_accepted r ports log rest hRest x hNonzero
        · rfl
      simp [hz, bornWeight]
  change (∑ a : Qubits P.outW.length, if rspTagReplyAccepted r log (List.ofFn a) then
    bornWeight (project P.outW a output) else 0) = bornWeight input
  simp_rw [hTerm]
  rw [bornWeight_sum_project]
  exact runLayered_preserves_born_weight _ _

end

end QSampVerif.HNTest.NativeMeasurement
