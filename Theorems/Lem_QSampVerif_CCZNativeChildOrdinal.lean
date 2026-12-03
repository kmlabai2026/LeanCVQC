import Theorems.Lem_QSampVerif_CCZNativeTreeJobIndex
import Theorems.Lem_QSampVerif_UnaryCeilingPower

set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity UnaryTupleArithmetic

theorem cczTreeNodeOrdinal_value {depth : ℕ} (node : CCZTreeNode depth) :
    (cczTreeNodeOrdinal node).val = cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)+node.2.val := by
  simpa only [cczTreeNodeOrdinal,cczTreeNodeOrder_length,cczDistillationNodes] using cczTreeNodeOrder_ordinal node

private theorem nodeCount_pow (depth : ℕ) : 13*cczDistillationNodes depth+1 = 14^depth := by
  simpa only [cczTreeNodeOrder_length,cczDistillationNodes] using cczTreeNodeOrder_nodes depth

private theorem nodeCount_strictMono : StrictMono cczDistillationNodes := by
  intro a b h
  have h1 := nodeCount_pow a
  have h2 := nodeCount_pow b
  have h3 : 14^a < 14^b := Nat.pow_lt_pow_right (by decide) h
  omega

private theorem nodeCount_succ (depth : ℕ) :
    cczDistillationNodes (depth+1) = cczDistillationNodes depth+14^depth := by
  have h1 := nodeCount_pow depth
  have h2 := nodeCount_pow (depth+1)
  rw [pow_succ] at h2
  omega

private def throughLevelPower (total ordinal : ℕ) : ℕ := 14^Nat.clog 14 (13*(total-ordinal)+1)

private def earlier (total ordinal : ℕ) : ℕ := total-(throughLevelPower total ordinal-1)/13

/-- Public child address from the chronological bottom-up node ordinal.
The tag is zero for an original selected leaf and one for an earlier
internal node. The second field is the index in that respective bank. -/
def cczChildOrdinal (total ordinal child : ℕ) : ℕ × ℕ :=
  let first := earlier total ordinal
  let suffix := 14*(ordinal-first)+child
  if first = 0 then (0,suffix) else (1,first-throughLevelPower total ordinal+suffix)

private theorem throughLevelPower_at {depth : ℕ} (node : CCZTreeNode depth) :
    throughLevelPower (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val = 14^(node.1.val+1) := by
  let h := node.1.val
  let p := node.2.val
  let T := cczDistillationNodes depth
  let S := cczDistillationNodes (h+1)
  have hSmall : p < 14^h := node.2.isLt
  have hST : S ≤ T := nodeCount_strictMono.monotone (Nat.succ_le_of_lt node.1.isLt)
  have hPow := nodeCount_pow (h+1)
  have hPow' := hPow
  rw [pow_succ] at hPow'
  have hOrd : (cczTreeNodeOrdinal node).val = T-S+p := cczTreeNodeOrdinal_value node
  have hA : 13*(T-(cczTreeNodeOrdinal node).val)+1 ≤ 14^(h+1) := by
    change 13*S+1 = 14^(h+1) at hPow
    omega
  have hB : 14^h < 13*(T-(cczTreeNodeOrdinal node).val)+1 := by
    change 13*S+1 = 14^h*14 at hPow'
    omega
  have hl := (Nat.clog_le_iff_le_pow (by decide : 1 < 14)).mpr hA
  have hs := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 14)).mpr hB
  unfold throughLevelPower
  rw [show Nat.clog 14 (13*(T-(cczTreeNodeOrdinal node).val)+1) = h+1 by omega]

private theorem earlier_at {depth : ℕ} (node : CCZTreeNode depth) :
    earlier (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val =
      cczDistillationNodes depth-cczDistillationNodes (node.1.val+1) := by
  unfold earlier
  rw [throughLevelPower_at]
  rfl

theorem cczChildOrdinal_node {depth : ℕ} (node : CCZTreeNode depth) (i : Fin 14) (h : node.1.val+1 < depth) :
    cczChildOrdinal (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val i.val =
      (1,(cczTreeNodeOrdinal (node.childNode i h)).val) := by
  have hFirst := nodeCount_strictMono h
  unfold cczChildOrdinal
  simp only [earlier_at,throughLevelPower_at,if_neg (show cczDistillationNodes depth-
    cczDistillationNodes (node.1.val+1) ≠ 0 by omega)]
  rw [cczTreeNodeOrdinal_value node,cczTreeNodeOrdinal_value (node.childNode i h)]
  change (1,cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)-14^(node.1.val+1)+
    (14*(cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)+node.2.val-
      (cczDistillationNodes depth-cczDistillationNodes (node.1.val+1)))+i.val)) =
    (1,cczDistillationNodes depth-cczDistillationNodes ((node.1.val+1)+1)+(node.childPosition i).val)
  rw [nodeCount_succ (node.1.val+1),node.childPosition_val]
  apply congrArg (fun n : ℕ => (1,n))
  omega

theorem cczChildOrdinal_leaf {depth : ℕ} (node : CCZTreeNode depth) (i : Fin 14) (h : node.1.val+1 = depth) :
    cczChildOrdinal (cczDistillationNodes depth) (cczTreeNodeOrdinal node).val i.val = (0,(node.childLeaf i h).val) := by
  unfold cczChildOrdinal
  simp only [earlier_at,h,Nat.sub_self,Nat.sub_zero]
  rw [cczTreeNodeOrdinal_value,h,Nat.sub_self,Nat.zero_add]
  change (0,14*node.2.val+i.val) = (0,(node.childPosition i).val)
  rw [node.childPosition_val,Nat.mul_comm 14]

/-- Every retained child endpoint was created at an earlier ordinal of
the same bottom-up tree. -/
theorem cczTreeChildOrdinal_lt {depth : ℕ} (node : CCZTreeNode depth) (i : Fin 14) (h : node.1.val+1 < depth) :
    (cczTreeNodeOrdinal (node.childNode i h)).val < (cczTreeNodeOrdinal node).val := by
  rw [cczTreeNodeOrdinal_value (node.childNode i h),cczTreeNodeOrdinal_value node]
  let g := node.1.val+1
  have hMono : cczDistillationNodes (g+1) ≤ cczDistillationNodes depth :=
    nodeCount_strictMono.monotone (Nat.succ_le_of_lt h)
  have hLevel := nodeCount_succ g
  have hPos : (node.childPosition i).val < 14^g := (node.childPosition i).isLt
  change cczDistillationNodes depth-cczDistillationNodes (g+1)+(node.childPosition i).val <
    cczDistillationNodes depth-cczDistillationNodes g+node.2.val
  omega

/-- Polynomial-time public 14-ary lookup using only the node count,
the current chronological ordinal, and a child digit. -/
theorem cczChildOrdinal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ total ordinal child, f (tup [unary total,unary ordinal,unary child]) =
      tup [unary (cczChildOrdinal total ordinal child).1,unary (cczChildOrdinal total ordinal child).2] := by
  let total := argument (0 : Fin 3)
  let ordinal := argument (1 : Fin 3)
  let digit := argument (2 : Fin 3)
  obtain ⟨q,hq,hQ⟩ := add (mul (constant 13) (sub total ordinal)) (constant 1)
  obtain ⟨power,hPower,hP⟩ := UnaryCeilingPower.polytime 14 14 1 (by decide) (by decide) (by decide)
  have hp : HasProgram (fun a : Fin 3 → ℕ => throughLevelPower (a 0) (a 1)) := by
    refine ⟨power ∘ q,hPower.comp hq,?_⟩
    intro a
    rw [Function.comp_apply,hQ,hP]
    rfl
  let direct := sub total (UnaryVariableDivision.div (sub hp (constant 1)) (constant 13))
  let loc := add (mul (constant 14) (sub ordinal direct)) digit
  obtain ⟨b,hb,hB⟩ := ifLt direct (constant 1) (constant 0) (constant 1)
  obtain ⟨j,hj,hJ⟩ := ifLt direct (constant 1) loc (add (sub direct hp) loc)
  refine ⟨fun w => tup [b w,j w],hb.tup2 hj,?_⟩
  intro n o i
  let a : Fin 3 → ℕ := ![n,o,i]
  change tup [b (input a),j (input a)] = _
  rw [hB,hJ]
  change tup [unary (if earlier n o < 1 then 0 else 1),
    unary (if earlier n o < 1 then 14*(o-earlier n o)+i
      else earlier n o-throughLevelPower n o+(14*(o-earlier n o)+i))] = _
  unfold cczChildOrdinal
  by_cases h : earlier n o = 0
  · simp only [if_pos (show earlier n o < 1 by omega),if_pos h]
  · simp only [if_neg (show ¬ earlier n o < 1 by omega),if_neg h]

end QSampVerif.TriorthogonalCCZ
