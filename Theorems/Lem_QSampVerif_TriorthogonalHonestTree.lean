import Theorems.Lem_QSampVerif_TriorthogonalHonestNode

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Classical

/-- The honest typed assignment for a complete 14-ary resource preparation
tree, including the actual CNOT, syndrome and decoder resources of each node. -/
inductive HonestCCZTree (v : ℕ) : ℕ → Type
  | leaf (pad : RegisterKeys v 3) : HonestCCZTree v 0
  | node {d : ℕ} (children : Fin 14 → HonestCCZTree v d) (outerKeys : RegisterKeys v 42)
      (fresh : HonestNodeResources v) : HonestCCZTree v (d+1)

/-- All original resource, internal Kraus, and syndrome reports, indexed by
the actual node ordering of the protocol. -/
abbrev HonestCCZTreeReports (v : ℕ) : ℕ → Type
  | 0 => Unit
  | d+1 => (Fin 14 → HonestCCZTreeReports v d) × HonestNodeReports v

noncomputable instance honestCCZTreeReportsFintype (v d : ℕ) : Fintype (HonestCCZTreeReports v d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((Fin 14 → HonestCCZTreeReports v d) × HonestNodeReports v))

/-- Use the actual first retained pad of each honest child for the three
magic-side slots of its parent's corresponding coordinate injection. -/
def useChildMagicKeys {v : ℕ} (S : HonestNodeResources v) (children : Fin 14 → RegisterKeys v 3) :
    HonestNodeResources v :=
  { S with transversal :=
    { S.transversal with pads := fun i s => match s with
      | .inl wire => if h : wire.val < 3 then children i ⟨wire.val,h⟩ else S.transversal.pads i s
      | .inr _ => S.transversal.pads i s } }

theorem useChildMagicKeys_at {v : ℕ} (S : HonestNodeResources v) (children : Fin 14 → RegisterKeys v 3)
    (i : Fin 14) (j : Fin 3) :
    (useChildMagicKeys S children).transversal.pads i (useWire (Fin.castAdd 3 j)) = children i j := by
  exact dif_pos j.isLt

/-- Collect the branch results only when every child accepted. -/
noncomputable def collectPresent {I A : Type*} (f : I → Option A) : Option (I → A) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

/-- Exact chronological report trace of the honest iterative schedule.
Each parent's input key table is built from the actual accepted child keys. -/
noncomputable def honestCCZTreeTrace {v : ℕ} (π : Equiv.Perm (Positions v)) :
    {d : ℕ} → HonestCCZTree v d → HonestCCZTreeReports v d → Option (RegisterKeys v 3 × ℂ)
  | _, .leaf k, _ => some (k,1)
  | _+1, .node children outerKeys fresh, raw => do
    let cs ← collectPresent (fun i => honestCCZTreeTrace π (children i) (raw.1 i))
    let out ← honestNodeTrace Unit π (useChildMagicKeys fresh (fun i => (cs i).1)) outerKeys raw.2
    return (out.1 ∘ firstCandidateAddress, (∏ i, (cs i).2) * out.2)

universe u

private theorem bindSome {A B : Type u} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl

private theorem bindNone {A B : Type u} (f : A → Option B) : (none >>= f) = none := rfl

private theorem weightedNodeTrace {v : ℕ} (π : Equiv.Perm (Positions v)) (S : HonestNodeResources v)
    (k : RegisterKeys v 42) (c : ℂ) :
    (∑ raw, acceptedTraceWeight
      (do
        let out ← honestNodeTrace Unit π S k raw
        return (out.1 ∘ firstCandidateAddress,c * out.2))) = ‖c‖ ^ 2 := by
  have h (raw : HonestNodeReports v) :
      acceptedTraceWeight (do let out ← honestNodeTrace Unit π S k raw
                              pure (out.1 ∘ firstCandidateAddress,c * out.2)) =
        ‖c‖ ^ 2 * acceptedTraceWeight (honestNodeTrace Unit π S k raw) := by
    cases honestNodeTrace Unit π S k raw <;> simp [acceptedTraceWeight, mul_pow]
  rw [Finset.sum_congr rfl (fun raw _ => h raw), ← Finset.mul_sum, honestNodeTrace_totalWeight, mul_one]

private theorem acceptedTraceWeight_get {K : Type*} (t : Option (K × ℂ)) (h : t.isSome) :
    acceptedTraceWeight t = ‖(t.get h).2‖ ^ 2 := by
  cases t with
  | none => cases h
  | some x => rfl

/-- Iterating the actual normalized local node certificates on the source
tree retains total accepted weight one at every depth. -/
theorem honestCCZTreeTrace_totalWeight {v d : ℕ} (π : Equiv.Perm (Positions v))
    (T : HonestCCZTree v d) : (∑ raw, acceptedTraceWeight (honestCCZTreeTrace π T raw)) = 1 := by
  induction T with
  | leaf k =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | @node d children outerKeys fresh ih =>
    rw [Fintype.sum_prod_type]
    let C i (r : HonestCCZTreeReports v d) := honestCCZTreeTrace π (children i) r
    have h (raw : Fin 14 → HonestCCZTreeReports v d) :
        (∑ r : HonestNodeReports v, acceptedTraceWeight
          (honestCCZTreeTrace π (.node children outerKeys fresh) (raw,r))) =
          ∏ i, acceptedTraceWeight (C i (raw i)) := by
      let outcomes := fun i => C i (raw i)
      by_cases he : ∀ i, (outcomes i).isSome
      · let cs := fun i => (outcomes i).get (he i)
        have hc : collectPresent outcomes = some cs := dif_pos he
        simp only [honestCCZTreeTrace]
        change (∑ r : HonestNodeReports v, acceptedTraceWeight
          (do
            let tr ← collectPresent outcomes
            let out ← honestNodeTrace Unit π (useChildMagicKeys fresh (fun i => (tr i).1)) outerKeys r
            pure (out.1 ∘ firstCandidateAddress, (∏ i, (tr i).2) * out.2))) = _
        rw [hc]
        simp only [bindSome]
        rw [weightedNodeTrace, norm_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl (fun i _ => (acceptedTraceWeight_get (outcomes i) (he i)).symm)
      · have hc : collectPresent outcomes = none := dif_neg he
        have hZero : ∃ i, outcomes i = none := by
          obtain ⟨i,hi⟩ := not_forall.mp he
          refine ⟨i,?_⟩
          cases ht : outcomes i
          · rfl
          · exact (hi (by rw [ht]; rfl)).elim
        obtain ⟨i,hi⟩ := hZero
        simp only [honestCCZTreeTrace]
        change (∑ r : HonestNodeReports v, acceptedTraceWeight
          (do
            let tr ← collectPresent outcomes
            let out ← honestNodeTrace Unit π (useChildMagicKeys fresh (fun i => (tr i).1)) outerKeys r
            pure (out.1 ∘ firstCandidateAddress, (∏ i, (tr i).2) * out.2))) = _
        rw [hc]
        simp only [bindNone, acceptedTraceWeight, Finset.sum_const_zero]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        change acceptedTraceWeight (outcomes i) = 0
        rw [hi]
        rfl
    rw [Finset.sum_congr rfl (fun raw _ => h raw)]
    rw [← Fintype.prod_sum (fun i r => acceptedTraceWeight (C i r))]
    simp only [C, ih, Finset.prod_const_one]

end QSampVerif.TriorthogonalCCZ
