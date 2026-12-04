import Theorems.Lem_QSampVerif_NativeFourOriginalSupport
import Theorems.Lem_QSampVerif_NativeFourOriginalFixedRawPath

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Clear {d n : ℕ} (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((fourTreeNodeOrder d).take k)

private theorem FourOriginalClearFrontier.weight_cast {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} {a b : List (FourTreeNode d)} (e : a = b)
    (F : FourOriginalClearFrontier pattern V s a) :
    (cast (congrArg (FourOriginalClearFrontier pattern V s) e) F).weight = F.weight := by
  subst b
  rfl

private theorem FourOriginalClearFrontier.supportBound_cast {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} {a b : List (FourTreeNode d)} (e : a = b)
    (F : FourOriginalClearFrontier pattern V s a) (fault : Fin (4^d) → Bool) :
    (cast (congrArg (FourOriginalClearFrontier pattern V s) e) F).SupportBound fault ↔ F.SupportBound fault := by
  subst b
  rfl

/-- The clear refinement follows the literal unreordered Four clock. -/
noncomputable def fourOriginalClearPath {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
    (F : Clear (d := d) pattern V s 0) (q : ℕ → Key (3*n)) :
    (k : ℕ) → (Fin k → Word (3*n)) → Clear (d := d) pattern V s k
  | 0,_ => F
  | k+1,y => fourOriginalClearAdvance pattern V s k
      (fourOriginalClearPath F q k (Fin.init y)) (q k) (y (Fin.last k))

private theorem fourOriginalClearAdvance_support {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} {k : ℕ} (hk : k < (fourTreeNodeOrder d).length)
    (F : Clear (d := d) pattern V s k) (q : Key (3*n)) (r : Word (3*n)) (fault : Fin (4^d) → Bool)
    (h : F.SupportBound fault) : (fourOriginalClearAdvance pattern V s k F q r).SupportBound fault := by
  rw [fourOriginalClearAdvance,dif_pos hk]
  let e := (List.take_succ_eq_append_getElem hk).symm
  let A := fourOriginalTree_prefix hk
  exact (supportBound_cast e (F.advance A q (fourReportWordEquiv n r)) fault).2
    (F.supportBound_advance A q (fourReportWordEquiv n r) fault h)

private theorem fourOriginalClearAdvance_weight_sum_le {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} (hs : s ≠ 0) {k : ℕ} (hk : k < (fourTreeNodeOrder d).length)
    (F : Clear (d := d) pattern V s k) (q : Key (3*n)) :
    (∑ r : Word (3*n), (fourOriginalClearAdvance pattern V s k F q r).weight) ≤ F.weight := by
  let A := fourOriginalTree_prefix hk
  let e := (List.take_succ_eq_append_getElem hk).symm
  have hStep (r : Word (3*n)) :
      (fourOriginalClearAdvance pattern V s k F q r).weight = (F.advance A q (fourReportWordEquiv n r)).weight := by
    rw [fourOriginalClearAdvance,dif_pos hk]
    exact weight_cast e (F.advance A q (fourReportWordEquiv n r))
  simp only [hStep]
  let f (r : Fin 3 → Word n) := (F.advance A q r).weight
  change (∑ r : Word (3*n), f (fourReportWordEquiv n r)) ≤ _
  rw [Equiv.sum_comp]
  exact F.advance_weight_sum_le hs A q

/-- Support is charged to the actual original leaf intervals at all cuts,
uniformly over the complete clear and Pauli records. -/
theorem fourOriginalClearPath_support {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
    (F : Clear (d := d) pattern V s 0) (q : ℕ → Key (3*n))
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder d).length)
    (y : Fin k → Word (3*n)) : (fourOriginalClearPath F q k y).SupportBound fault := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    exact fourOriginalClearAdvance_support (by omega) _ _ _ fault (ih (by omega) (Fin.init y))

/-- The aggregate clear weight of a fixed complete Pauli path contracts,
even before removing clear records that fail the literal CSS checks. -/
theorem fourOriginalClearPath_weight_sum_le {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} (hs : s ≠ 0) (F : Clear (d := d) pattern V s 0)
    (q : ℕ → Key (3*n)) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder d).length) :
    (∑ y : Fin k → Word (3*n), (fourOriginalClearPath F q k y).weight) ≤ F.weight := by
  induction k with
  | zero =>
    change (∑ _ : Fin 0 → Word (3*n), F.weight) ≤ _
    simp
  | succ k ih =>
    let E := (Equiv.prodComm (Fin k → Word (3*n)) (Word (3*n))).trans
      (Fin.snocEquiv (fun _ : Fin (k+1) => Word (3*n)))
    rw [← E.sum_comp,Fintype.sum_prod_type]
    have hStep (v : Fin k → Word (3*n)) (r : Word (3*n)) :
        (fourOriginalClearPath F q (k+1) (E (v,r))).weight =
          (fourOriginalClearAdvance pattern V s k (fourOriginalClearPath F q k v) (q k) r).weight := by
      have hArg : E (v,r) = Fin.snoc (α := fun _ : Fin (k+1) => Word (3*n)) v r := rfl
      rw [hArg]
      simp only [fourOriginalClearPath,Fin.init_snoc,Fin.snoc_last]
    simp only [hStep]
    exact (Finset.sum_le_sum (fun y _ => fourOriginalClearAdvance_weight_sum_le hs (by omega)
      (fourOriginalClearPath F q k y) (q k))).trans (ih (by omega))

/-- The unique original live word in the completed tree. -/
noncomputable def fourOriginalClearTerminalRoot (d : ℕ) :
    FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourTreeNodeOrder d).length) ≃ Unit :=
  (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l) (List.take_length (l := fourTreeNodeOrder d)))).trans
    (fourOriginalLiveLeaf_done d)

private theorem fourOriginalClearTerminal_clean {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} (F : Clear (d := d) pattern V s (fourTreeNodeOrder d).length)
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (l : FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourTreeNodeOrder d).length)) :
    ∃ c : ℂ, F.columns l = c • mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s) := by
  have terminal {a : List (FourTreeNode d)} (e : a = fourTreeNodeOrder d)
      (G : FourOriginalClearFrontier pattern V s a) (hG : G.SupportBound fault)
      (l' : FourOriginalLiveLeaf a) : G.bad l' = false := by
    subst a
    exact G.supportBound_terminal fault hG hLow l'
  have hb : F.bad l = false := terminal (List.take_length (l := fourTreeNodeOrder d)) F hF l
  obtain ⟨c,hc⟩ := F.clean l hb
  have he : mixedSingleWalsh (publicFrameSplit pattern) (F.columns l) = c • cssAmplitudes V s := by
    rw [hc]
    funext i
    exact mul_comm _ _
  exact ⟨c,by
    have h := congrArg (mixedSingleWalsh (publicFrameSplit pattern)) he
    rwa [mixedSingleWalsh_involutive,mixedSingleWalsh_smul] at h⟩

/-- Below the original defect threshold, all clear refinements on each
fixed Pauli path share the ideal physical root. Their total scalar mass
is bounded by the incoming plaintext mass on the same original tree. -/
theorem fourOriginalClearPath_terminal {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
    (hs : s ≠ 0) (F : Clear (d := d) pattern V s 0) (q : ℕ → Key (3*n))
    (fault : Fin (4^d) → Bool) (hF : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (hUnit : vectorWeight (mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)) = 1) :
    let N := (fourTreeNodeOrder d).length
    let root := (fourOriginalClearTerminalRoot d).symm ()
    let ideal := mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)
    ∃ c : (Fin N → Word (3*n)) → ℂ,
      (∀ y, (fourOriginalClearPath F q N y).columns root = c y • ideal) ∧
      (∑ y, ‖c y‖^2) ≤ F.weight := by
  intro N root ideal
  have hClean (y : Fin N → Word (3*n)) : ∃ c : ℂ,
      (fourOriginalClearPath F q N y).columns root = c • ideal :=
    fourOriginalClearTerminal_clean _ fault (fourOriginalClearPath_support F q fault hF N le_rfl y) hLow root
  choose c hc using hClean
  refine ⟨c,hc,?_⟩
  have hWeight (y : Fin N → Word (3*n)) : (fourOriginalClearPath F q N y).weight = ‖c y‖^2 := by
    unfold weight
    rw [← (fourOriginalClearTerminalRoot d).symm.prod_comp,Fintype.prod_unique]
    change vectorWeight ((fourOriginalClearPath F q N y).columns root) = _
    rw [hc]
    simp only [vectorWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
    change ‖c y‖^2 * vectorWeight ideal = _
    rw [hUnit,mul_one]
  exact (Finset.sum_congr rfl (fun y _ => (hWeight y).symm)).le.trans
    (fourOriginalClearPath_weight_sum_le hs F q N le_rfl)

end QSampVerif.Distillation
