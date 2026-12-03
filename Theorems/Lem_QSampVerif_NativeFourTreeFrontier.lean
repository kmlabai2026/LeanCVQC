import Theorems.Lem_QSampVerif_NativeFourTreeLeafReplay

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity
open CSS
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

private theorem fourTreeLevel_mem_height {depth : ℕ} {h : Fin depth} {p : FourTreeNode depth}
    (hp : p ∈ (List.finRange (4^(depth-(h.val+1)))).map (fun i => ⟨h,i⟩)) : p.1 = h := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rfl

/-- The native order visits each node once and never returns to a
completed height. -/
theorem fourTreeNodeOrder_pairwise {depth : ℕ} :
    (fourTreeNodeOrder depth).Pairwise (fun a b => a ≠ b ∧ a.1 ≤ b.1) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro h _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange (4^(depth-(h.val+1)))).imp (fun {a b} hab => ⟨
      fun he => hab (Fin.ext (congrArg (fun p : FourTreeNode depth => p.2.val) he)),le_rfl⟩)
  · apply (List.pairwise_lt_finRange depth).imp
    intro a b hab x hx y hy
    have hX := fourTreeLevel_mem_height hx
    have hY := fourTreeLevel_mem_height hy
    refine ⟨fun he => hab.ne (hX.symm.trans ((congrArg Sigma.fst he).trans hY)),?_⟩
    rw [hX,hY]
    exact hab.le

/-- Different nodes at a fixed height share no physical child word. -/
theorem FourTreeNode.childLeaf_disjoint_level {depth : ℕ} {a b : FourTreeNode depth}
    (hLevel : a.1 = b.1) (hNe : a ≠ b) : Disjoint (Set.range a.childLeaf) (Set.range b.childLeaf) := by
  rcases a with ⟨a,j⟩
  rcases b with ⟨b,k⟩
  change a = b at hLevel
  subst b
  rw [Set.disjoint_left]
  rintro u ⟨i,hi⟩ ⟨s,hs⟩
  have h : (j.val*4+i.val)*4^a.val = (k.val*4+s.val)*4^a.val := by
    have he := congrArg Fin.val (hi.trans hs.symm)
    change j.val*4^(a.val+1)+i.val*4^a.val = k.val*4^(a.val+1)+s.val*4^a.val at he
    rw [pow_succ',← Nat.mul_assoc,← Nat.add_mul,← Nat.mul_assoc,← Nat.add_mul] at he
    exact he
  have hIndex := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h
  have hEqual : j = k := Fin.ext (by have := i.isLt; have := s.isLt; omega)
  exact hNe (congrArg (Sigma.mk a) hEqual)

/-- After a node reports a child word, no higher node touches it.
The sole possible intersection is the lower node's first child. -/
theorem FourTreeNode.childLeaf_survivor_of_higher {depth : ℕ} {a b : FourTreeNode depth}
    (hHeight : a.1 < b.1) (i j : Fin 4) (he : a.childLeaf i = b.childLeaf j) : i = 0 := by
  have hMul : (a.childLeaf i).val = (a.2.val*4+i.val)*4^a.1.val := by
    change a.2.val*4^(a.1.val+1)+i.val*4^a.1.val = _
    rw [pow_succ',← Nat.mul_assoc,← Nat.add_mul]
  have hDvd : 4^b.1.val ∣ (b.childLeaf j).val := by
    change 4^b.1.val ∣ b.2.val*4^(b.1.val+1)+j.val*4^b.1.val
    rw [pow_succ',← Nat.mul_assoc,← Nat.add_mul]
    exact dvd_mul_left _ _
  have hHeight' : a.1.val+1 ≤ b.1.val := hHeight
  obtain ⟨c,hc⟩ := (Nat.pow_dvd_pow 4 hHeight').trans hDvd
  rw [← he,hMul,pow_succ'] at hc
  have hCancel : a.2.val*4+i.val = 4*c :=
    Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 4)) (hc.trans (by ac_rfl))
  exact Fin.ext (by have := i.isLt; omega)

/-- At the end of a node its first leaf carries exactly the verifier's
one-level-higher replayed key. -/
theorem FourTreeNode.updateColumns_liveKey {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (leaves : ℕ → Key n) :
    (distillationMixedKeySplit p (node.replayedKeys p leaves)).1 =
      distillationReplayKey p leaves (node.childLeaf 0).val (node.1.val+1) :=
  node.replayedKeys_merge p leaves

/-- A leaf column outside a node is unchanged by its classical replay
on the exact physical wire bank. -/
theorem FourTreeNode.updateColumns_other {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (check : Reports n → Prop) (keys : Fin 4 → Key n) (r : Reports n)
    (columns : Fin (4^depth) → Word n → ℂ) (l : Fin (4^depth))
    (h : l ∉ Set.range node.childLeaf) : node.updateColumns p check keys r columns l = columns l := by
  unfold FourTreeNode.updateColumns
  exact Function.extend_apply' _ _ _ h

/-- The surviving original leaf is the accepted mixed-basis ciphertext,
including its unnormalized report amplitude. -/
theorem FourTreeNode.updateColumns_survivor {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (check : Reports n → Prop) (keys : Fin 4 → Key n) (r : Reports n)
    (columns : Fin (4^depth) → Word n → ℂ) :
    node.updateColumns p check keys r columns (node.childLeaf 0) =
      acceptedDistillationPadded p check keys (fun x => ∏ j, columns (node.childLeaf j) (x j)) r := by
  unfold FourTreeNode.updateColumns
  rw [node.childLeaf.injective.extend_apply]
  rfl

/-- The column replay at a boundary of the literal bottom-up schedule. -/
def fourTreeColumns {depth n : ℕ} (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n)
    (done : List (FourTreeNode depth)) (columns : Fin (4^depth) → Word n → ℂ) :
    Fin (4^depth) → Word n → ℂ :=
  done.foldl (fun bank node => node.updateColumns p check (node.replayedKeys p keys) (report node) bank) columns

theorem fourTreeColumns_append {depth n : ℕ} (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n)
    (a b : List (FourTreeNode depth)) (columns : Fin (4^depth) → Word n → ℂ) :
    fourTreeColumns p check keys report (a++b) columns =
      fourTreeColumns p check keys report b (fourTreeColumns p check keys report a columns) := List.foldl_append

theorem fourTreeColumns_other {depth n : ℕ} (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n)
    (done : List (FourTreeNode depth)) (columns : Fin (4^depth) → Word n → ℂ) (l : Fin (4^depth))
    (h : ∀ node ∈ done, l ∉ Set.range node.childLeaf) :
    fourTreeColumns p check keys report done columns l = columns l := by
  induction done generalizing columns with
  | nil => rfl
  | cons node rest ih =>
    change fourTreeColumns p check keys report rest
      (node.updateColumns p check (node.replayedKeys p keys) (report node) columns) l = columns l
    rw [ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht)),
      node.updateColumns_other _ _ _ _ _ _ (h node List.mem_cons_self)]

/-- The immediate prior owner of an internal child occurs earlier in
the original order, and the intervening nodes leave that word intact. -/
theorem fourTreeChild_previous {depth : ℕ} {done future : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = done ++ node::future)
    (j : Fin 4) (hLevel : 0 < node.1.val) :
    ∃ before between : List (FourTreeNode depth), ∃ prior : FourTreeNode depth,
      done = before ++ prior::between ∧ prior.1.val+1 = node.1.val ∧
      prior.childLeaf 0 = node.childLeaf j ∧
      ∀ other ∈ between, node.childLeaf j ∉ Set.range other.childLeaf := by
  obtain ⟨prior,hHeight,hLeaf⟩ := fourTreeChild_root node j hLevel
  have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := depth)))
  have hMem := fourTreeNodeOrder_mem prior
  rw [hOrder,List.mem_append,List.mem_cons] at hMem
  have hDone : prior ∈ done := by
    rcases hMem with h | h | h
    · exact h
    · subst prior
      omega
    · have hAfter : node.1 ≤ prior.1 := ((List.pairwise_cons.mp hPair.2.1).1 prior h).2
      change node.1.val ≤ prior.1.val at hAfter
      omega
  obtain ⟨a,b,hDone⟩ := List.mem_iff_append.mp hDone
  refine ⟨a,b,prior,hDone,hHeight,hLeaf,?_⟩
  have hBetween := List.pairwise_cons.mp (List.pairwise_append.mp (hDone ▸ hPair.1)).2.1
  intro other hOther hRange
  have hp := hBetween.1 other hOther
  have ho := hPair.2.2 other (hDone.symm ▸ List.mem_append_right a (List.mem_cons_of_mem _ hOther)) node (by simp)
  have hEither : other.1 = prior.1 ∨ other.1 = node.1 := by
    have hLow : prior.1.val ≤ other.1.val := hp.2
    have hHigh : other.1.val ≤ node.1.val := ho.2
    by_cases h : other.1.val = prior.1.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  rcases hEither with h | h
  · exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level h.symm hp.1) ⟨0,hLeaf⟩ hRange
  · exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level h ho.1) hRange ⟨j,rfl⟩

/-- At every literal node boundary, the original child columns and the
updated survivor carry their exact ciphertexts, up to their accumulated
raw subtree amplitudes. -/
theorem fourTreeColumns_honestBoundary {depth n : ℕ} (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    {done future : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = done ++ node::future) :
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    (∀ j : Fin 4, ∃ d : ℂ, fourTreeColumns p check keys report done initial (node.childLeaf j) =
      d • (wordPadMatrix (node.replayedKeys p keys j) *ᵥ physical)) ∧ ∃ c : ℂ,
      fourTreeColumns p check keys report (done ++ [node]) initial (node.childLeaf 0) =
        c • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf 0).val (node.1.val+1)) *ᵥ physical) := by
  let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
  suffices hAll : ∀ k (done future : List (FourTreeNode depth)) (node : FourTreeNode depth),
      done.length = k → fourTreeNodeOrder depth = done ++ node::future →
      (∀ j : Fin 4, ∃ d : ℂ, fourTreeColumns p check keys report done initial (node.childLeaf j) =
        d • (wordPadMatrix (node.replayedKeys p keys j) *ᵥ physical)) ∧
      ∃ c : ℂ, fourTreeColumns p check keys report (done ++ [node]) initial (node.childLeaf 0) =
        c • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf 0).val (node.1.val+1)) *ᵥ physical) by
    exact hAll done.length done future node rfl hOrder
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro done future node hLen hOrder
    let columns := fourTreeColumns p check keys report done initial
    let live := node.replayedKeys p keys
    have hChild (j : Fin 4) : ∃ d : ℂ, columns (node.childLeaf j) =
        d • (wordPadMatrix (live j) *ᵥ physical) := by
      by_cases hPositive : 0 < node.1.val
      · obtain ⟨before,between,prior,hBefore,hHeight,hLeaf,hBetween⟩ :=
          fourTreeChild_previous hOrder j hPositive
        have hShort : before.length < k := by
          rw [← hLen,hBefore,List.length_append,List.length_cons]
          omega
        have hPrior : fourTreeNodeOrder depth = before ++ prior::(between ++ node::future) := by
          rw [hOrder,hBefore,List.append_assoc,List.cons_append]
        obtain ⟨d,hd⟩ := (ih before.length hShort before (between ++ node::future) prior rfl hPrior).2
        refine ⟨d,?_⟩
        have hReplay : columns (node.childLeaf j) =
            fourTreeColumns p check keys report (before ++ [prior]) initial (prior.childLeaf 0) := by
          change fourTreeColumns p check keys report done initial (node.childLeaf j) = _
          rw [show done = (before ++ [prior]) ++ between by rw [hBefore,List.append_assoc]; rfl,
            fourTreeColumns_append]
          rw [fourTreeColumns_other p check keys report between _ (node.childLeaf j) hBetween,hLeaf]
        rw [hReplay,hd,hHeight,hLeaf]
        rfl
      · have hZero : node.1.val = 0 := by omega
        have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := depth)))
        have hUntouched (other : FourTreeNode depth) (hOther : other ∈ done) :
            node.childLeaf j ∉ Set.range other.childLeaf := by
          obtain ⟨hNe,hHeight⟩ := hPair.2.2 other hOther node (by simp)
          have hSame : other.1 = node.1 := Fin.ext (by change other.1.val ≤ node.1.val at hHeight; omega)
          intro hRange
          exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level hSame hNe) hRange ⟨j,rfl⟩
        refine ⟨1,?_⟩
        change fourTreeColumns p check keys report done initial (node.childLeaf j) =
          (1 : ℂ) • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf j).val node.1.val) *ᵥ physical)
        rw [fourTreeColumns_other p check keys report done _ _ hUntouched,one_smul,hZero,distillationReplayKey_leaf]
    refine ⟨hChild,?_⟩
    choose d hd using hChild
    let seed (x : Fin 4 → Word n) := ∏ j : Fin 4, (wordPadMatrix (live j) *ᵥ physical) (x j)
    have hSeed : (fun x : Fin 4 → Word n => ∏ j : Fin 4, columns (node.childLeaf j) (x j)) =
        (∏ j, d j) • seed := by
      funext x
      simp only [hd,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,seed]
    obtain ⟨c,_,hc⟩ := honestMixedNode_factor p check V a physical hFrame hCheck live (report node)
    refine ⟨(∏ j,d j) * (c * honestReportAmplitude V a
      (decodeGadgetReport (distillationMixedKeySplit p live).2 (report node))),?_⟩
    rw [fourTreeColumns_append]
    change node.updateColumns p check live (report node) columns (node.childLeaf 0) = _
    rw [node.updateColumns_survivor,hSeed,acceptedDistillationPadded_smul,hc,smul_smul]
    rw [node.updateColumns_liveKey p keys]

/-- At every native node boundary the original live first leaf carries
the intended pure ciphertext with the verifier's replayed survivor key.
The complex coefficient includes the entire accepted raw subtree. -/
theorem fourTreeColumns_honestSurvivor {depth n : ℕ} (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    {done future : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = done ++ node::future) :
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    ∃ c : ℂ,
      fourTreeColumns p check keys report (done ++ [node]) initial (node.childLeaf 0) =
        c • (wordPadMatrix (distillationReplayKey p keys (node.childLeaf 0).val (node.1.val+1)) *ᵥ physical) :=
  (fourTreeColumns_honestBoundary p check keys report V a physical hFrame hCheck hOrder).2

/-- The last native node retains the first original selected leaf. -/
theorem fourTreeColumns_honestRoot {depth n : ℕ} (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    let first : Fin (4^depth) := ⟨0,Nat.pow_pos (by decide)⟩
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    ∃ c : ℂ, fourTreeColumns p check keys report (fourTreeNodeOrder depth) initial first =
      c • (wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) := by
  intro first initial
  cases depth with
  | zero =>
    refine ⟨1,?_⟩
    change initial first = _
    rw [distillationReplayKey_leaf,one_smul]
  | succ d =>
    let level : Fin (d+1) := ⟨d,Nat.lt_succ_self d⟩
    let root : FourTreeNode (d+1) := ⟨level,⟨0,Nat.pow_pos (by decide)⟩⟩
    have hRoot : root.1.val+1 = d+1 := rfl
    obtain ⟨done,future,hOrder⟩ := List.mem_iff_append.mp (fourTreeNodeOrder_mem root)
    have hLast : future = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := d+1)))
      have hq' := (List.pairwise_cons.mp hPair.2.1).1 q hq
      have hLevel : q.1 = root.1 := Fin.ext (by
        have hGe : root.1.val ≤ q.1.val := hq'.2
        have := q.1.isLt
        omega)
      apply hq'.1
      rcases q with ⟨l,j⟩
      dsimp only at hLevel
      subst l
      have hj : j.val < 1 := by simpa [root,level] using j.isLt
      exact congrArg (Sigma.mk level) (Fin.ext (by change 0 = j.val; omega))
    obtain ⟨c,hc⟩ := fourTreeColumns_honestSurvivor p check keys report V a physical hFrame hCheck hOrder
    have hFirst : root.childLeaf 0 = first := Fin.ext (root.root_leaf_zero hRoot)
    refine ⟨c,?_⟩
    rw [hLast] at hOrder
    rw [hOrder]
    simpa only [hFirst,hRoot] using hc

end

end QSampVerif.Distillation
