import Theorems.Lem_QSampVerif_NativeFourOriginalKeyTape
import Theorems.Lem_QSampVerif_NativeFourMixedClearTree

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

namespace QSampVerif.Distillation

open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n

noncomputable instance {depth : ℕ} (before : List (FourTreeNode depth)) (node : FourTreeNode depth) :
    Fintype (FourOriginalUntouched before node) := Fintype.ofFinite _

/-- The original live plaintext factors, including a scalar in every
refined row. Support marks carry no dependence on private reports. -/
structure FourOriginalClearFrontier {depth n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (before : List (FourTreeNode depth)) where
  columns : FourOriginalLiveLeaf before → Word n → ℂ
  bad : FourOriginalLiveLeaf before → Bool
  clean : ∀ l, bad l = false → ∃ c : ℂ,
    mixedSingleWalsh (publicFrameSplit pattern) (columns l) = fun x => cssAmplitudes V s x * c

namespace FourOriginalClearFrontier

variable {depth n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
  {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}

/-- The physical clear input enjoys exactly the local Four CSS condition
on its good children, regardless of the untouched encrypted spectators. -/
theorem children_clean (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    ∀ j : Fin 4, F.bad (fourOriginalNodeLiveEmbedding hOrder j) = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (F.columns (fourOriginalNodeLiveEmbedding hOrder j)) =
        fun x => cssAmplitudes V s x * c :=
  fun j => F.clean (fourOriginalNodeLiveEmbedding hOrder j)

/-- Update exactly the first live child word and the support mark of the
node. All other live words retain the original padded registers. -/
noncomputable def advance (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q : Key (3*n)) (r : Reports n) :
    FourOriginalClearFrontier pattern V s (before ++ [node]) := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  let body := nativeFourMixedClearBody pattern V s (fun j => F.bad (E j)) (fun j => F.columns (E j)) q r
  let b := parentBad (fun j => F.bad (E j))
  refine ⟨fun l => Sum.elim (fun _ => body) (fun a => F.columns a.val) (A.symm l),
    fun l => Sum.elim (fun _ => b) (fun a => F.bad a.val) (A.symm l),?_⟩
  intro l hl
  cases h : A.symm l with
  | inl one =>
    rw [h] at hl
    change b = false at hl
    obtain ⟨c,hC⟩ := nativeFourMixedClearBody_clean pattern V s (fun j => F.bad (E j)) (fun j => F.columns (E j)) hl q r
    change body = _ at hC
    refine ⟨c,?_⟩
    change mixedSingleWalsh (publicFrameSplit pattern) body = _
    have he : body = c • mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s) := by
      rw [hC]
      funext i
      exact mul_comm _ _
    rw [he,mixedSingleWalsh_smul,mixedSingleWalsh_involutive]
    funext i
    exact mul_comm _ _
  | inr a =>
    rw [h] at hl
    exact F.clean a.val hl

/-- The supported parent and untouched marks depend only on previous
support, even when the code, Pauli label, and report all change. -/
theorem advance_bad_eq {V' : AddSubgroup (Word n)} {s' : ℂ}
    (F : FourOriginalClearFrontier pattern V s before) (F' : FourOriginalClearFrontier pattern V' s' before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q q' : Key (3*n)) (r r' : Reports n)
    (hBad : F.bad = F'.bad) : (F.advance hOrder q r).bad = (F'.advance hOrder q' r').bad := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  change (fun l => Sum.elim (fun _ => parentBad (fun j => F.bad (E j))) (fun a => F.bad a.val) (A.symm l)) =
    (fun l => Sum.elim (fun _ => parentBad (fun j => F'.bad (E j))) (fun a => F'.bad a.val) (A.symm l))
  rw [hBad]

/-- The live column table has the physical original pad on every word. -/
noncomputable def padded (F : FourOriginalClearFrontier pattern V s before)
    (p : FourOriginalLiveLeaf before → Key n) {S : Type*} (aux : S → ℂ) :
    ((FourOriginalLiveLeaf before → Word n) × S) → ℂ :=
  fun x => (∏ l : FourOriginalLiveLeaf before, (wordPadMatrix (p l) *ᵥ F.columns l) (x.1 l)) * aux x.2

private theorem before_prod {A : Type*} [CommMonoid A] (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    (f : FourOriginalLiveLeaf before → A) :
    (∏ l, f l) = (∏ j : Fin 4, f (fourOriginalNodeLiveEmbedding hOrder j)) *
      ∏ u : FourOriginalUntouched before node, f u.val := by
  rw [← (fourOriginalBeforeSplit hOrder).symm.prod_comp f,Fintype.prod_sum_type]
  rfl

private theorem after_prod {A : Type*} [CommMonoid A] (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    (f : FourOriginalLiveLeaf (before ++ [node]) → A) :
    (∏ l, f l) = f (fourOriginalAfterSplit hOrder (.inl ())) *
      ∏ u : FourOriginalUntouched before node, f (fourOriginalAfterSplit hOrder (.inr u)) := by
  rw [← (fourOriginalAfterSplit hOrder).prod_comp f,Fintype.prod_sum_type,Fintype.prod_unique]

/-- The squared norm of the tensor of all live plaintext words. -/
noncomputable def weight (F : FourOriginalClearFrontier pattern V s before) : ℝ :=
  ∏ l : FourOriginalLiveLeaf before, vectorWeight (F.columns l)

/-- The original accepted refinement of one node contracts the entire
plaintext bank's mass while leaving the ciphertext reference separate. -/
theorem advance_weight_sum_le (F : FourOriginalClearFrontier pattern V s before) (hs : s ≠ 0)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q : Key (3*n)) :
    (∑ r : Reports n, (F.advance hOrder q r).weight) ≤ F.weight := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  let children := fun j => F.columns (E j)
  let bad := fun j => F.bad (E j)
  let aux := ∏ u : FourOriginalUntouched before node, vectorWeight (F.columns u.val)
  have hAux : 0 ≤ aux := Finset.prod_nonneg (fun _ _ => vectorWeight_nonneg _)
  have hWeight (r : Reports n) : (F.advance hOrder q r).weight =
      vectorWeight (nativeFourMixedClearBody pattern V s bad children q r) * aux := by
    let g := (F.advance hOrder q r).columns
    unfold weight
    rw [after_prod hOrder]
    let body := nativeFourMixedClearBody pattern V s bad children q r
    have hFirst : g (A (.inl ())) = body := by
      change Sum.elim (fun _ : Unit => body) (fun a : FourOriginalUntouched before node => F.columns a.val)
        (A.symm (A (.inl ()))) = body
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    have hOther (u : FourOriginalUntouched before node) : g (A (.inr u)) = F.columns u.val := by
      change Sum.elim (fun _ : Unit => body) (fun a : FourOriginalUntouched before node => F.columns a.val)
        (A.symm (A (.inr u))) = F.columns u.val
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    change vectorWeight (g (A (.inl ()))) * (∏ u, vectorWeight (g (A (.inr u)))) = _
    simpa only [hFirst,hOther] using (show
      vectorWeight body * (∏ u : FourOriginalUntouched before node, vectorWeight (F.columns u.val)) =
        vectorWeight (nativeFourMixedClearBody pattern V s bad children q r) * aux from rfl)
  simp only [hWeight]
  unfold weight
  rw [before_prod hOrder,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (nativeFourMixedClearBody_weight_le pattern V s hs bad children
    (F.children_clean hOrder) q) hAux

/-- The exact padded original frontier factor at a node consists of
its ordered padded children and the remaining original joint spectator. -/
theorem padded_before (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after)
    (p : FourOriginalLiveLeaf before → Key n) {S : Type*} (aux : S → ℂ) :
    let E := fourOriginalNodeLiveEmbedding hOrder
    let child := fun j => F.columns (E j)
    let k := fun j => p (E j)
    let spectator (x : (FourOriginalUntouched before node → Word n) × S) :=
      (∏ l : FourOriginalUntouched before node, (wordPadMatrix (p l.val) *ᵥ F.columns l.val) (x.1 l)) * aux x.2
    F.padded p aux = commonNodePhysicalSeed child spectator ((fun j => (k j).1),(fun j => (k j).2)) ∘
      nativeFourLiveCoordinates (fourOriginalBeforeWords hOrder n) := by
  intro E child k spectator
  funext ⟨x,a⟩
  change (∏ l, (wordPadMatrix (p l) *ᵥ F.columns l) (x l)) * aux a = _
  rw [before_prod hOrder]
  change (∏ j : Fin 4, (wordPadMatrix (k j) *ᵥ child j) (x (E j))) * _ * _ =
    (∏ j : Fin 4, PauliBinary.sign ((k j).2 ⬝ᵥ (x (E j)+(k j).1))) *
      (∏ j : Fin 4, child j (x (E j)+(k j).1)) * _
  simp only [wordPadMatrix_apply,Finset.prod_mul_distrib,spectator,mul_assoc]
  rfl

/-- After one clear refinement the original surviving word carries exactly
the propagated live pad, and the other padded words are unchanged. -/
theorem padded_after (F : FourOriginalClearFrontier pattern V s before)
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) (q : Key (3*n)) (r : Reports n)
    (p : FourOriginalLiveLeaf before → Key n) {S : Type*} (aux : S → ℂ) :
    let E := fourOriginalNodeLiveEmbedding hOrder
    let body := nativeFourMixedClearBody pattern V s (fun j => F.bad (E j)) (fun j => F.columns (E j)) q r
    let survivor := (distillationMixedKeySplit pattern (fun j => p (E j))).1
    let spectator (x : (FourOriginalUntouched before node → Word n) × S) :=
      (∏ l : FourOriginalUntouched before node, (wordPadMatrix (p l.val) *ᵥ F.columns l.val) (x.1 l)) * aux x.2
    (F.advance hOrder q r).padded (fourOriginalKeyCut hOrder pattern p).1 aux =
      rootPad survivor (fun x : Word n × ((FourOriginalUntouched before node → Word n) × S) => body x.1 * spectator x.2) ∘
        nativeFourLiveCoordinates (fourOriginalAfterWords hOrder n) := by
  intro E body survivor spectator
  let A := fourOriginalAfterSplit hOrder
  let columns := (F.advance hOrder q r).columns
  let keys := (fourOriginalKeyCut hOrder pattern p).1
  have hc₀ : columns (A (.inl ())) = body := by
    unfold columns advance
    change Sum.elim (fun _ => body) (fun u => F.columns u.val) (A.symm (A (.inl ()))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hc₁ (u : FourOriginalUntouched before node) : columns (A (.inr u)) = F.columns u.val := by
    unfold columns advance
    change Sum.elim (fun _ => body) (fun u => F.columns u.val) (A.symm (A (.inr u))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hp₀ : keys (A (.inl ())) = survivor := by
    have h := fourOriginalKeyCut_at hOrder pattern p (A (.inl ()))
    change keys (A (.inl ())) = if node.childLeaf 0 = node.childLeaf 0 then survivor else _ at h
    exact h.trans (if_pos rfl)
  have hp₁ (u : FourOriginalUntouched before node) : keys (A (.inr u)) = p u.val := by
    have h := fourOriginalKeyCut_at hOrder pattern p (A (.inr u))
    change keys (A (.inr u)) = if node.childLeaf 0 = u.val.val then survivor else p u.val at h
    rw [if_neg (fun he => u.property ⟨0,he⟩)] at h
    exact h
  funext ⟨x,a⟩
  change (∏ l, (wordPadMatrix (keys l) *ᵥ columns l) (x l)) * aux a = _
  rw [after_prod hOrder]
  change (wordPadMatrix (keys (A (.inl ()))) *ᵥ columns (A (.inl ()))) (x (A (.inl ()))) *
    (∏ u, (wordPadMatrix (keys (A (.inr u))) *ᵥ columns (A (.inr u))) (x (A (.inr u)))) * aux a = _
  rw [hp₀,hc₀]
  simp_rw [hp₁,hc₁]
  change (wordPadMatrix survivor *ᵥ body) (x (A (.inl ()))) * _ * _ =
    rootPad survivor (fun y => body y.1 * spectator y.2) (x (A (.inl ())),fun u => x (A (.inr u)),a)
  rw [wordPadMatrix_apply]
  simp only [rootPad,spectator,mul_assoc]

end FourOriginalClearFrontier

end QSampVerif.Distillation
