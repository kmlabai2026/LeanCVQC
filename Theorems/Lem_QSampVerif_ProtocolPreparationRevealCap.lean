import Theorems.Lem_QSampVerif_ProtocolPreparationReveal

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem framedWord_length (w : Str) : (selfDelim w).length = 2*w.length+1 := by
  simp [selfDelim,Nat.two_mul]
  omega

private theorem framedPositions_length (n : ℕ) (is : List ℕ) (h : ∀ i ∈ is,i < n) :
    (tup (is.map unary)).length ≤ is.length*(2*n+1) := by
  induction is with
  | nil => simp [tup]
  | cons i is ih =>
    have hi : i < n := h i List.mem_cons_self
    have hs : ∀ j ∈ is,j < n := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [show tup ((i::is).map unary) = selfDelim (unary i) ++ tup (is.map unary) from rfl,
      List.length_append,framedWord_length,List.length_cons,Nat.add_mul]
    simp only [unary,List.length_replicate]
    have ht := ih hs
    omega

private theorem framedRunReveal_le (needed : ℕ) (plans : List MBQCCopyPlan) :
    (selfDelim (mbqcRunReveal needed plans)).length ≤ 8*(1+plans.length*(2*plans.length)+plans.length) := by
  let mask := mbqcRealMask plans
  let ps := (mbqcRealPositions plans).take needed
  have hMask : mask.length = plans.length := List.length_map ..
  have hPositions : ∀ i ∈ ps,i < plans.length := by
    intro i hi
    have h := List.mem_of_mem_take hi
    exact List.mem_range.mp (List.mem_filter.mp h).1
  have hCount : ps.length ≤ plans.length := by
    have h := (List.length_take_le' needed (mbqcRealPositions plans)).trans
      (List.length_filter_le (fun i => (mbqcRealMask plans).getD i false) (List.range plans.length))
    simpa only [ps,List.length_range] using h
  have hBound := (framedPositions_length plans.length ps hPositions).trans
    (Nat.mul_le_mul_right (2*plans.length+1) hCount)
  change (selfDelim (tup [mask,tup (ps.map unary)])).length ≤ _
  rw [framedWord_length,show tup [mask,tup (ps.map unary)] = selfDelim mask ++ selfDelim (tup (ps.map unary)) by simp [tup],
    List.length_append,framedWord_length,framedWord_length,hMask]
  calc
    _ ≤ 2*((2*plans.length+1)+(2*(plans.length*(2*plans.length+1))+1))+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hBound) 1) _)) 1
    _ ≤ _ := by
      let n := plans.length
      have h : 2*((2*n+1)+(2*(n*(2*n+1))+1))+1 = 8*n*n+8*n+5 := by ring
      have h' : 8*(1+n*(2*n)+n) = 16*n*n+8*n+8 := by ring
      change _ ≤ 8*(1+n*(2*n)+n)
      rw [show plans.length = n from rfl,h,h']
      nlinarith

private theorem preparationRosterReveal_length_le (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hlen : jobs.length = tapes.length) :
    (tup (preparationRosterReveals v ell bits π jobs tapes)).length ≤
      8*(jobs.map fun k => preparationRunCoinWidth k ell bits).sum := by
  induction jobs generalizing tapes with
  | nil => simp [tup,preparationRosterReveals]
  | cons k ks ih =>
    cases tapes with
    | nil => simp at hlen
    | cons raw rest =>
      let p := preparationRunPlans v π (preparationRunTapeFromWord k ell bits raw)
      let w := mbqcRunReveal (k.realCopies ell) p
      have hLength : p.length = k.copies ell := List.length_ofFn
      have hTail : ks.length = rest.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using hlen
      have hHead := framedRunReveal_le (k.realCopies ell) p
      rw [hLength] at hHead
      have hWidth : 1 + k.copies ell*(2*k.copies ell) + k.copies ell ≤ preparationRunCoinWidth k ell bits := by
        let n := k.copies ell
        change 1+n*(2*n)+n ≤ 1+n*(2*n+bits)+n
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.le_add_right _ _)) 1) n
      change (selfDelim w ++ tup (preparationRosterReveals v ell bits π ks rest)).length ≤
        8*(preparationRunCoinWidth k ell bits + (ks.map fun k => preparationRunCoinWidth k ell bits).sum)
      rw [List.length_append,Nat.mul_add]
      exact Nat.add_le_add (hHead.trans (Nat.mul_le_mul_left 8 hWidth)) (ih rest hTail)

/-- A public allowance that covers the complete reveal for every private
permutation, trap subset, and tape, including out-of-range transcript inputs. -/
def protocolPreparationRevealCap (lam : ℕ) (C : TargetCircuit) : ℕ :=
  8*(protocolPreparationCoinWidths lam C).sum

theorem protocolPreparationReveal_length_le (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolPreparationReveal lam C first raw).length ≤ protocolPreparationRevealCap lam C := by
  unfold protocolPreparationReveal protocolPreparationRevealCap
  dsimp only
  apply (preparationRosterReveal_length_le _ _ _ _ _ _ (protocolPreparationRunTapes_length lam C first raw).symm).trans
  apply Nat.mul_le_mul_left
  unfold protocolPreparationCoinWidths
  rw [List.sum_cons]
  exact Nat.le_add_left _ _

/-- The reveal allowance depends only on the public coin-width roster. -/
theorem protocolPreparationRevealCap_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolPreparationRevealCap lam C) := by
  obtain ⟨width,hWidth,hw⟩ := protocolPreparationCoinLen_polytime
  obtain ⟨scale,hScale,hs⟩ := mul (constant 8) (argument (0 : Fin 1))
  have hScaleAt (n : ℕ) : scale (selfDelim (unary n)) = unary (8*n) := by
    simpa only [input,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using hs ![n]
  refine ⟨scale ∘ selfDelim ∘ width,hScale.comp (StringTransducers.selfDelim_polytime.comp hWidth),?_⟩
  intro lam C
  change scale (selfDelim (width (commonInput lam C))) = _
  rw [hw,hScaleAt]
  rfl

end QSampVerif
