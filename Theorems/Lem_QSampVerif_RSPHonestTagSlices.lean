import Theorems.Lem_QSampVerif_RSPHonestBankMass
import Theorems.Lem_QSampVerif_RSPTagReferenceEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

abbrev Outside {I J : Type*} (e : J ↪ I) := {i : I // i ∉ Set.range e}

/-- Separate an indexed array into the entries of an embedded subset and
all remaining entries, preserving each original index. -/
def splitAlong {I J X : Type*} (e : J ↪ I) :
    (I → X) ≃ (J → X) × (Outside e → X) where
  toFun f := (f ∘ e, fun j => f j.val)
  invFun p i := if h : i ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    change (if h : i ∈ Set.range e then f (e (Classical.choose h)) else f i) = f i
    split
    · exact congrArg f (Classical.choose_spec ‹i ∈ Set.range e›)
    · rfl
  right_inv p := by
    apply Prod.ext <;> funext i
    · have h : e i ∈ Set.range e := ⟨i, rfl⟩
      change (if h : e i ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨e i, h⟩) = p.1 i
      rw [dif_pos h]
      exact congrArg p.1 (e.injective (Classical.choose_spec h))
    · change (if h : i.val ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨i.val, h⟩) = p.2 i
      rw [dif_neg i.2]

theorem splitAlong_selected {I J X : Type*} (e : J ↪ I)
    (a : (J → X) × (Outside e → X)) (i : J) :
    (splitAlong e).symm a (e i) = a.1 i :=
  congrFun (congrArg Prod.fst ((splitAlong e).apply_symm_apply a)) i

theorem splitAlong_unselected {I J X : Type*} (e : J ↪ I)
    (a : (J → X) × (Outside e → X)) (i : Outside e) :
    (splitAlong e).symm a i.val = a.2 i :=
  congrFun (congrArg Prod.snd ((splitAlong e).apply_symm_apply a)) i

/-- Sum over the retained and unselected coordinates independently once the
acceptance predicate and local apparatus weights have been factored. -/
theorem sum_splitAlong {I J X : Type*} [Fintype I] [Fintype J] [Fintype X] (e : J ↪ I)
    (unselected : (Outside e → X) → ℝ) (retained : (J → X) → ℝ) :
    (∑ a : I → X, unselected (fun i => a i.val) * retained (a ∘ e)) =
      (∑ a, unselected a) * ∑ a, retained a := by
  let split : (I → X) ≃ (J → X) × (Outside e → X) := splitAlong e
  let w (a : (J → X) × (Outside e → X)) := unselected a.2 * retained a.1
  change (∑ a, w (split a)) = _
  rw [split.sum_comp, Fintype.sum_prod_type]
  simp_rw [w, ← Finset.sum_mul, ← Finset.mul_sum]

private def splitBanks {J Y Z V : Type*} (e : Y ≃ Z × V) :
    (J → Y) ≃ (J → Z) × (J → V) where
  toFun a := (fun i => (e (a i)).1, fun i => (e (a i)).2)
  invFun p i := e.symm (p.1 i, p.2 i)
  left_inv f := funext fun i => e.symm_apply_apply (f i)
  right_inv p := Prod.ext (funext fun i => congrArg Prod.fst (e.apply_symm_apply (p.1 i, p.2 i)))
    (funext fun i => congrArg Prod.snd (e.apply_symm_apply (p.1 i, p.2 i)))

/-- Splittings of the same embedded register identify spectator assignments
in a way that is independent of the live register contents. -/
def wireSubsetSpectatorEquiv {m n : ℕ} {R : Type*} (e : Fin n ↪ Fin m)
    (split : Qubits m ≃ Qubits n × R) (hFirst : ∀ x, (split x).1 = x ∘ e) :
    (Outside e → Bool) ≃ R where
  toFun s := (split ((wireSubsetBasisEquiv e).symm (fun _ => false, s))).2
  invFun s := ((wireSubsetBasisEquiv e) (split.symm (fun _ => false, s))).2
  left_inv s := by
    let old := wireSubsetBasisEquiv e
    let z : Qubits n := fun _ => false
    let x := old.symm (z, s)
    have h : split x = (z, (split x).2) := Prod.ext
      ((hFirst x).trans (congrArg Prod.fst (old.apply_symm_apply (z, s)))) rfl
    change (old (split.symm (z, (split x).2))).2 = s
    rw [← h, Equiv.symm_apply_apply]
    exact congrArg Prod.snd (old.apply_symm_apply (z, s))
  right_inv s := by
    let old := wireSubsetBasisEquiv e
    let z : Qubits n := fun _ => false
    let x := split.symm (z, s)
    have h : old x = (z, (old x).2) := Prod.ext
      ((hFirst x).symm.trans (congrArg Prod.fst (split.apply_symm_apply (z, s)))) rfl
    change (split (old.symm (z, (old x).2))).2 = s
    rw [← h, Equiv.symm_apply_apply]
    exact congrArg Prod.snd (split.apply_symm_apply (z, s))

theorem wireSubsetSpectatorEquiv_slice {m n : ℕ} {R : Type*} (e : Fin n ↪ Fin m)
    (split : Qubits m ≃ Qubits n × R) (hFirst : ∀ x, (split x).1 = x ∘ e)
    (hReplace : ∀ x u, (split (Steane.replaceBits e x u)).2 = (split x).2) (u : Qubits n)
    (s : Outside e → Bool) :
    (wireSubsetBasisEquiv e).symm (u, s) = split.symm (u, wireSubsetSpectatorEquiv e split hFirst s) := by
  let old := wireSubsetBasisEquiv e
  let x := old.symm (fun _ => false, s)
  have hNew : Steane.replaceBits e x u = old.symm (u, s) := by
    apply old.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact funext fun j => Steane.replaceBits_inside _ _ _ _
    · funext j
      exact (Steane.replaceBits_outside _ _ _ _ j.2).trans
        (congrFun (congrArg Prod.snd (old.apply_symm_apply (fun _ => false, s))) j)
  rw [← hNew]
  apply split.injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (by rw [hFirst]; exact funext fun j => Steane.replaceBits_inside _ _ _ _)
    (hReplace x u)

private theorem nativeRoundEffect_customSlice {m n : ℕ} {R : Type*} [Fintype R]
    (e : Fin n ↪ Fin m) (c : Layered n) (report : List (Fin n)) (accept : Str → Bool) (ψ : QState m)
    (split : Qubits m ≃ Qubits n × R)
    (hFirst : ∀ x, (split x).1 = x ∘ e)
    (hReplace : ∀ x u, (split (Steane.replaceBits e x u)).2 = (split x).2) :
    (quad (nativeRoundEffect ⟨[], Steane.embedCircuit e c, report.map e⟩ [] accept) ψ).re =
      ∑ s : R, (quad (nativeRoundEffect ⟨[], c, report⟩ [] accept) (fun u => ψ (split.symm (u, s)))).re := by
  simp_rw [nativeRoundEffect_evaluate, project_summed_reports]
  have hEmpty {w : ℕ} (ζ : QState w) : loadX ([] : List (Fin w)) (padEnc []) ζ = ζ := by
    funext x
    change ζ (fun j => xor (x j) (xmask [] (padEnc []) j)) = ζ x
    exact congrArg ζ (funext fun j => by simp [xmask])
  simp only [hEmpty, List.map_map]
  rw [← split.symm.sum_comp (fun x => if accept (report.map (x ∘ e)) then
    ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  let x := split.symm (u, s)
  have hData : x ∘ e = u := (hFirst x).symm.trans (congrArg Prod.fst (split.apply_symm_apply (u, s)))
  have hRest (v : Qubits n) : Steane.replaceBits e x v = split.symm (v, s) := by
    apply split.injective
    rw [split.apply_symm_apply]
    apply Prod.ext
    · rw [hFirst]
      exact funext fun i => Steane.replaceBits_inside _ _ _ _
    · rw [hReplace]
      have h := split.apply_symm_apply (u, s)
      have hTail := congrArg (fun p : Qubits n × R => p.2) h
      exact hTail
  change (if accept (report.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0) = _
  rw [Steane.runEmbedded_apply, hData]
  simp only [hRest]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)

/-- The bank slices outside the nine retained source coordinates. -/
abbrev HonestRSPSchedule.AttemptSpectator := Outside d.reference → Bool

abbrev HonestRSPSchedule.TagSpectators (keep : RSPTagVertex r ↪ Fin d.attempts) :=
  (RSPTagVertex r → d.AttemptSpectator) ×
    (Outside keep → Qubits d.attempt.n) × (Outside (d.allAttemptWires A) → Bool)

private def referenceCoordinates : (RSPTagVertex r → Qubits 9) ≃ Qubits (r * r * 9) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr (rspTagReferenceOrder r) (Equiv.refl Bool))

/-- All physical source reference wires, before choosing the kept attempts. -/
def HonestRSPSchedule.attemptReferences : (Fin d.attempts × Fin 9) ↪ Fin (d.tag.width A) where
  toFun p := d.attemptWire A p.1 (d.reference p.2)
  inj' p q h := by
    have hBank : p.1 = q.1 := by
      by_contra hn
      exact d.attemptWire_disjoint A p.1 q.1 hn (d.reference p.2) (d.reference q.2) h
    apply Prod.ext hBank
    apply d.reference.injective
    apply (d.attemptWire A p.1).injective
    exact h.trans (congrArg (fun i => d.attemptWire A i (d.reference q.2)) hBank).symm

/-- Separate the retained reference qubits and all discarded basis variables
in the full honest prover register. -/
def HonestRSPSchedule.tagBasis (keep : RSPTagVertex r ↪ Fin d.attempts) :
    Qubits (d.tag.width A) ≃ Qubits (r * r * 9) × d.TagSpectators A keep :=
  let e₀ := d.attemptBasis A
  let e₁ := (splitAlong keep).prodCongr (Equiv.refl _)
  let e₂ := ((splitBanks (J := RSPTagVertex r) (wireSubsetBasisEquiv d.reference)).prodCongr (Equiv.refl _)).prodCongr
    (Equiv.refl _)
  let e₃ := Equiv.prodAssoc _ _ _
  let e₄ := Equiv.prodAssoc _ _ _
  let e₅ := (referenceCoordinates (r := r)).prodCongr (Equiv.refl _)
  e₀.trans (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅))))

private theorem tagBasis_first (keep : RSPTagVertex r ↪ Fin d.attempts) (x : Qubits (d.tag.width A)) :
    (d.tagBasis A keep x).1 = x ∘ rspTagReferenceBank r (d.attemptReferences A) keep := by
  funext j
  obtain ⟨⟨v, i⟩, rfl⟩ := (rspTagReferenceOrder r).surjective j
  change (referenceCoordinates (r := r)
      (fun v j => (d.attemptBasis A x).1 (keep v) (d.reference j))) (rspTagReferenceOrder r (v, i)) =
      x (rspTagReferenceBank r (d.attemptReferences A) keep (rspTagReferenceOrder r (v, i)))
  rw [rspTagReferenceBank_at]
  unfold referenceCoordinates
  change (fun p : RSPTagVertex r × Fin 9 => (d.attemptBasis A x).1 (keep p.1) (d.reference p.2))
    ((rspTagReferenceOrder r).symm (rspTagReferenceOrder r (v, i))) = _
  rw [Equiv.symm_apply_apply, HonestRSPSchedule.attemptBasis_apply A d x]
  rfl

private theorem tagBasis_second (keep : RSPTagVertex r ↪ Fin d.attempts) (x : Qubits (d.tag.width A)) :
    (d.tagBasis A keep x).2 =
      ((fun v j => x (d.attemptWire A (keep v) j.val)),
        (fun i j => x (d.attemptWire A i.val j)),
        (fun j => x j.val)) := by
  change ((fun v (j : Outside d.reference) => (d.attemptBasis A x).1 (keep v) j.val),
    (fun (i : Outside keep) j => (d.attemptBasis A x).1 i.val j),
    (fun (j : Outside (d.allAttemptWires A)) => x j.val)) = _
  rw [HonestRSPSchedule.attemptBasis_apply A d x]
  rfl

private theorem tagBasis_replace (keep : RSPTagVertex r ↪ Fin d.attempts) (x : Qubits (d.tag.width A))
    (u : Qubits (r * r * 9)) :
    let e := rspTagReferenceBank r (d.attemptReferences A) keep
    (d.tagBasis A keep (Steane.replaceBits e x u)).2 = (d.tagBasis A keep x).2 := by
  let e := rspTagReferenceBank r (d.attemptReferences A) keep
  have hMem (q : Fin (d.tag.width A)) (h : q ∈ Set.range e) :
      ∃ (v : RSPTagVertex r) (j : Fin 9), d.attemptWire A (keep v) (d.reference j) = q := by
    obtain ⟨k, hk⟩ := h
    obtain ⟨⟨v, j⟩, rfl⟩ := (rspTagReferenceOrder r).surjective k
    rw [rspTagReferenceBank_at] at hk
    exact ⟨v, j, hk⟩
  change (d.tagBasis A keep (Steane.replaceBits e x u)).2 = (d.tagBasis A keep x).2
  rw [tagBasis_second, tagBasis_second]
  refine Prod.ext (funext fun v => funext fun j => ?_) (Prod.ext (funext fun i => funext fun j => ?_)
    (funext fun j => ?_))
  · apply Steane.replaceBits_outside
    rintro h
    obtain ⟨w, k, hk⟩ := hMem _ h
    have hV : keep w = keep v := by
      by_contra hn
      exact d.attemptWire_disjoint A (keep w) (keep v) hn (d.reference k) j.val hk
    exact j.2 ⟨k, (d.attemptWire A (keep v)).injective (hV ▸ hk)⟩
  · apply Steane.replaceBits_outside
    rintro h
    obtain ⟨v, k, hk⟩ := hMem _ h
    have hV : keep v = i.val := by
      by_contra hn
      exact d.attemptWire_disjoint A (keep v) i.val hn (d.reference k) j hk
    exact i.2 ⟨v, hV⟩
  · apply Steane.replaceBits_outside
    rintro h
    obtain ⟨v, k, hk⟩ := hMem _ h
    apply j.2
    refine ⟨finProdFinEquiv (keep v, d.reference k), ?_⟩
    simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply]
    exact hk

/-- The reference vector is the product of the chosen, separately sliced
attempt states in chronological order. -/
def HonestRSPSchedule.retainedProduct (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n) (s : RSPTagVertex r → d.AttemptSpectator) :
    QState (r * r * 9) := fun u => ∏ v : RSPTagVertex r,
      states (keep v) ((wireSubsetBasisEquiv d.reference).symm (fun j => u (rspTagReferenceOrder r (v, j)), s v))

private theorem bankState_tagBasis (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n) (s : d.TagSpectators A keep)
    (u : Qubits (r * r * 9)) :
    d.bankState A states ((d.tagBasis A keep).symm (u, s)) =
      if s.2.2 = (fun _ => false)
      then (∏ i : Outside keep, states i.val (s.2.1 i)) * d.retainedProduct keep states s.1 u else 0 := by
  let split := d.tagBasis A keep
  let x := split.symm (u, s)
  let e := rspTagReferenceBank r (d.attemptReferences A) keep
  have hFirst : x ∘ e = u := (tagBasis_first A d keep x).symm.trans
    (congrArg Prod.fst (split.apply_symm_apply (u, s)))
  have hSecond : ((fun v j => x (d.attemptWire A (keep v) j.val)),
      (fun i j => x (d.attemptWire A i.val j)), (fun j => x j.val)) = s :=
    (tagBasis_second A d keep x).symm.trans (congrArg Prod.snd (split.apply_symm_apply (u, s)))
  have hChosen (v : RSPTagVertex r) :
      x ∘ d.attemptWire A (keep v) =
        (wireSubsetBasisEquiv d.reference).symm (fun j => u (rspTagReferenceOrder r (v, j)), s.1 v) := by
    apply (wireSubsetBasisEquiv d.reference).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j
      have h := congrFun hFirst (rspTagReferenceOrder r (v, j))
      change x (e (rspTagReferenceOrder r (v, j))) = _ at h
      rw [show e = rspTagReferenceBank r (d.attemptReferences A) keep from rfl, rspTagReferenceBank_at] at h
      exact h
    · exact congrFun (congrArg Prod.fst hSecond) v
  have hUnchosen (i : Outside keep) : x ∘ d.attemptWire A i.val = s.2.1 i :=
    congrFun (congrArg (fun y => y.2.1) hSecond) i
  have hElsewhere : (∀ j, (¬∃ i k, d.attemptWire A i k = j) → x j = false) ↔ s.2.2 = (fun _ => false) := by
    have hOutside (j : Fin (d.tag.width A)) :
        j ∈ Set.range (d.allAttemptWires A) ↔ ∃ i k, d.attemptWire A i k = j := by
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective u
        refine ⟨i, k, ?_⟩
        simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.symm_apply_apply] at hu
        exact hu
      · rintro ⟨i, k, hk⟩
        refine ⟨finProdFinEquiv (i, k), ?_⟩
        simp only [HonestRSPSchedule.allAttemptWires, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.symm_apply_apply]
        exact hk
    have hLast := congrArg (fun y => y.2.2) hSecond
    constructor
    · intro h
      funext j
      rw [← hLast]
      exact h j.val (fun hn => j.2 ((hOutside j.val).mpr hn))
    · intro h j hj
      let q : Outside (d.allAttemptWires A) := ⟨j, fun hm => hj ((hOutside j).mp hm)⟩
      exact (congrFun hLast q).trans (congrFun h q)
  have hSplit (f : Fin d.attempts → ℂ) :
      ∏ i, f i = (∏ i : Outside keep, f i.val) * ∏ v : RSPTagVertex r, f (keep v) := by
    let _ : Fintype (Set.range keep) := Subtype.fintype (· ∈ Set.range keep)
    let reindex := Equiv.ofInjective keep keep.injective
    have hChosenProd : (∏ v : RSPTagVertex r, f (keep v)) = ∏ i : Set.range keep, f i.val :=
      reindex.prod_comp (fun i => f i.val)
    rw [mul_comm, hChosenProd]
    exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range keep) f).symm
  change d.bankState A states x = _
  unfold HonestRSPSchedule.bankState
  rw [if_congr hElsewhere rfl rfl]
  split
  · rw [hSplit (fun i => states i (x ∘ d.attemptWire A i))]
    simp only [hChosen, hUnchosen, HonestRSPSchedule.retainedProduct, mul_one]
  · rw [mul_zero]

/-- The same exact branch factorization applies to any later effect
on the retained references, including the routed Bell and MBQC tail. -/
theorem HonestRSPSchedule.bankState_retainedEffectSlices (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n)
    (effect : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ) :
    let ψ := d.bankState A states
    let split := d.tagBasis A keep
    (∑ s : d.TagSpectators A keep, (quad effect (fun u => ψ (split.symm (u,s)))).re) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator, (quad effect (d.retainedProduct keep states s)).re := by
  intro ψ split
  let tagMass (s : RSPTagVertex r → d.AttemptSpectator) := (quad effect (d.retainedProduct keep states s)).re
  have hSlice (s : d.TagSpectators A keep) :
      (quad effect (fun u => ψ (split.symm (u, s)))).re =
      if s.2.2 = (fun _ => false) then (∏ i : Outside keep, ‖states i.val (s.2.1 i)‖ ^ 2) * tagMass s.1 else 0 := by
    by_cases h : s.2.2 = (fun _ => false)
    · have hF : (fun u => ψ (split.symm (u, s))) =
          (∏ i : Outside keep, states i.val (s.2.1 i)) • d.retainedProduct keep states s.1 := by
        funext u
        exact (bankState_tagBasis A d keep states s u).trans (if_pos h)
      rw [if_pos h, hF, quad_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Complex.sq_norm, norm_prod, Finset.prod_pow]
    · have hF : (fun u => ψ (split.symm (u, s))) = 0 := by
        funext u
        exact (bankState_tagBasis A d keep states s u).trans (if_neg h)
      simp [hF, h, quad]
  simp only [hSlice, Fintype.sum_prod_type]
  have hOutside (s : RSPTagVertex r → d.AttemptSpectator) (u : Outside keep → Qubits d.attempt.n) :
      (∑ v : Outside (d.allAttemptWires A) → Bool,
        if v = (fun _ => false) then (∏ i : Outside keep, ‖states i.val (u i)‖ ^ 2) * tagMass s else 0) =
        (∏ i : Outside keep, ‖states i.val (u i)‖ ^ 2) * tagMass s := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  simp only [hOutside, ← Finset.sum_mul]
  have hProd : (∑ u : Outside keep → Qubits d.attempt.n, ∏ i : Outside keep, ‖states i.val (u i)‖ ^ 2) =
      ∏ i : Outside keep, bornWeight (states i.val) :=
    (Fintype.prod_sum (fun (i : Outside keep) (x : Qubits d.attempt.n) => ‖states i.val x‖ ^ 2)).symm
  simp_rw [hProd]
  simp only [bornWeight, Finset.mul_sum, tagMass]

/-- Apply the branch factorization in the standard physical wire split. -/
theorem HonestRSPSchedule.bankState_retainedEffectFibers (keep : RSPTagVertex r ↪ Fin d.attempts)
    (states : Fin d.attempts → QState d.attempt.n)
    (effect : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ) :
    let e := rspTagReferenceBank r (d.attemptReferences A) keep
    let ψ := d.bankState A states
    (∑ s : Outside e → Bool, (quad effect (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,s)))).re) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator, (quad effect (d.retainedProduct keep states s)).re := by
  intro e ψ
  let b := d.tagBasis A keep
  let π := wireSubsetSpectatorEquiv e b (tagBasis_first A d keep)
  simp_rw [wireSubsetSpectatorEquiv_slice e b (tagBasis_first A d keep) (tagBasis_replace A d keep)]
  exact (π.sum_comp (fun s => (quad effect (fun u => ψ (b.symm (u,s)))).re)).trans
    (d.bankState_retainedEffectSlices A keep states effect)

/-- Exact factorization of the physical Bell acceptance on an independent
honest attempt bank. Unselected attempts contribute their full Born mass. -/
theorem HonestRSPSchedule.bankState_tagEffect (keep : RSPTagVertex r ↪ Fin d.attempts)
    (log : RSPAttemptLog) (states : Fin d.attempts → QState d.attempt.n) :
    let ports := rspTagIncidenceWire r (d.attemptReferences A) keep
    (quad (nativeRoundEffect (rspTagNativeStep r ports) [] (rspTagReplyAccepted r log)) (d.bankState A states)).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re := by
  let e := rspTagReferenceBank r (d.attemptReferences A) keep
  let ports := rspTagReferencePorts r
  let step := rspTagNativeStep r ports
  let split := d.tagBasis A keep
  let ψ := d.bankState A states
  let effect := rspRetainedTagEffect r log
  have hEmbedded : (quad (nativeRoundEffect (rspTagNativeStep r (ports.trans e)) [] (rspTagReplyAccepted r log)) ψ).re =
      ∑ s : d.TagSpectators A keep, (quad effect (fun u => ψ (split.symm (u, s)))).re := by
    rw [rspTagNativeStep_embed]
    exact nativeRoundEffect_customSlice e step.circ step.outW (rspTagReplyAccepted r log) ψ split
      (tagBasis_first A d keep) (tagBasis_replace A d keep)
  change (quad (nativeRoundEffect (rspTagNativeStep r (rspTagIncidenceWire r (d.attemptReferences A) keep)) []
    (rspTagReplyAccepted r log)) ψ).re = _
  rw [← rspTagReferencePorts_placement r (d.attemptReferences A) keep, hEmbedded]
  exact d.bankState_retainedEffectSlices A keep states effect

end

end QSampVerif.HNTest.NativeMeasurement
