import Theorems.Lem_QSampVerif_MBQCTrapPauliFactor
import Theorems.Lem_QSampVerif_MBQCTrapColumn

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private theorem wireProduct_eq_prod_erase_mul {n : ℕ} (ket : Fin n → Bool → ℂ)
    (q : Fin n) (x : Qubits n) :
    wireProduct ket x = (∏ i ∈ Finset.univ.erase q, ket i (x i)) * ket q (x q) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ q)).symm

private theorem apply1_wireProduct {n : ℕ} (H : Matrix Bool Bool ℂ) (q : Fin n) (ket : Fin n → Bool → ℂ) :
    apply1 H q (wireProduct ket) = wireProduct (Function.update ket q (H *ᵥ ket q)) := by
  funext x
  simp only [apply1,wireProduct_eq_prod_erase_mul ket q,Function.update_self]
  have hOff (b : Bool) :
      (∏ i ∈ Finset.univ.erase q, ket i (Function.update x q b i)) = ∏ i ∈ Finset.univ.erase q, ket i (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [hOff]
  rw [wireProduct_eq_prod_erase_mul _ q]
  have hRest : (∏ i ∈ Finset.univ.erase q, (Function.update ket q (H *ᵥ ket q)) i (x i)) =
      ∏ i ∈ Finset.univ.erase q, ket i (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [hRest,Function.update_self,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem wireProduct_trapDummy_zero {n : ℕ} (ket : Fin n → Bool → ℂ)
    (q : Fin n) (hKet : ket q = vertexKet false) (x : Qubits n) (hq : x q = true) : wireProduct ket x = 0 := by
  rw [wireProduct_eq_prod_erase_mul ket q,hKet,hq]
  simp [vertexKet]

/-- A plaintext trap graph edge between opposite colors leaves its entire
product state unchanged, including earlier measured wires carried along
as private record coordinates. -/
theorem controlledZ_trapWireProduct {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (ket : Fin n → Bool → ℂ) (checked : Bool)
    (ha : ket a = vertexKet checked) (hb : ket b = vertexKet (!checked)) :
    runLayer (controlledZ a b hab) (wireProduct ket) = wireProduct ket := by
  funext x
  rw [run_controlledZ]
  split_ifs with h
  · obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    cases checked
    · rw [wireProduct_trapDummy_zero ket a ha x hx,neg_zero]
    · rw [wireProduct_trapDummy_zero ket b hb x hy,neg_zero]
  · rfl

/-- The chronological horizontal operation on the plaintext trap factors
applies the isolated Pauli on the just-consumed vertex. Its fresh neighbor
and every earlier private decoded coordinate keep their old amplitudes. -/
theorem horizontalPauli_trapWireProduct {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (ket : Fin n → Bool → ℂ) (checked flip sign : Bool)
    (ha : ket a = vertexKet checked) (hb : ket b = vertexKet (!checked)) :
    apply1 (measuredTrapPauli flip sign * hadamard) a (runLayer (controlledZ a b hab) (wireProduct ket)) =
      wireProduct (Function.update ket a (trapMeasuredKet checked flip sign)) := by
  rw [controlledZ_trapWireProduct a b hab ket checked ha hb,apply1_wireProduct]
  simp only [ha, trapMeasuredKet, Matrix.mulVec_mulVec]

variable {rows cols n : ℕ}

/-- The plaintext horizontal operations of one native brickwork column,
keeping measured wires as the common private outcome register. -/
def trapPauliHorizontalResponse (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (hc : c.val+1 < cols)
    (flip sign : Fin rows → Bool) (ψ : QState n) (r : Fin rows) : QState n :=
  let P := HorizontalSweep.ports L c hc r
  apply1 (measuredTrapPauli (flip r) (sign r) * hadamard) P.left
    (runLayer (controlledZ P.left P.right P.leftRight) ψ)

def trapPauliHorizontalKets (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (color : Bool) (flip sign : Fin rows → Bool) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Fin n → Bool → ℂ :=
  Function.update ket (L.data (r,c)) (trapMeasuredKet (brickColor (r,c) == color) (flip r) (sign r))

private theorem brickColor_horizontal_flip (r : Fin rows) (c : Fin cols) (hc : c.val+1 < cols) (color : Bool) :
    (brickColor (r,HorizontalSweep.successor c hc) == color) = !(brickColor (r,c) == color) := by
  have h := brickColor_neighbor (m := rows) (L := cols) (r,c) (r,HorizontalSweep.successor c hc)
  have hne : brickColor (r,c) ≠ brickColor (r,HorizontalSweep.successor c hc) := by
    apply h
    exact Or.inl ⟨rfl,rfl⟩
  cases h₁ : brickColor (r,c) <;> cases h₂ : brickColor (r,HorizontalSweep.successor c hc) <;>
    cases color <;> simp_all

/-- The actual row order in a column gives the product of the measured
factors on precisely those rows. The next column remains in its original
trap/dummy product, and every earlier outcome register is untouched. -/
theorem trapPauliHorizontalSweep_product (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (hc : c.val+1 < cols) (color : Bool) (flip sign : Fin rows → Bool) (rs : List (Fin rows)) (hRows : rs.Nodup)
    (ket : Fin n → Bool → ℂ)
    (hActive : ∀ r ∈ rs, ket (L.data (r,c)) = vertexKet (brickColor (r,c) == color) ∧
      ket (L.data (r,HorizontalSweep.successor c hc)) = vertexKet (brickColor (r,HorizontalSweep.successor c hc) == color)) :
    let out := rs.foldl (trapPauliHorizontalKets L c color flip sign) ket
    rs.foldl (trapPauliHorizontalResponse L c hc flip sign) (wireProduct ket) = wireProduct out ∧
      (∀ r ∈ rs, out (L.data (r,c)) = trapMeasuredKet (brickColor (r,c) == color) (flip r) (sign r)) ∧
      (∀ q, (∀ r ∈ rs, q ≠ L.data (r,c)) → out q = ket q) := by
  induction rs generalizing ket with
  | nil => simp
  | cons r rs ih =>
    let next := trapPauliHorizontalKets L c color flip sign ket r
    have hNodup := List.nodup_cons.mp hRows
    obtain ⟨ha,hb⟩ := hActive r List.mem_cons_self
    let P := HorizontalSweep.ports L c hc r
    have hAlong : trapPauliHorizontalResponse L c hc flip sign (wireProduct ket) r = wireProduct next := by
      change apply1 _ P.left (runLayer (controlledZ P.left P.right P.leftRight) (wireProduct ket)) = _
      apply horizontalPauli_trapWireProduct _ _ _ _ _ _ _ ha
      rw [← brickColor_horizontal_flip r c hc color]
      exact hb
    have hActiveNext : ∀ j ∈ rs, next (L.data (j,c)) = vertexKet (brickColor (j,c) == color) ∧
        next (L.data (j,HorizontalSweep.successor c hc)) = vertexKet (brickColor (j,HorizontalSweep.successor c hc) == color) := by
      intro j hj
      have hOff (c' : Fin cols) : L.data (j,c') ≠ L.data (r,c) := by
        intro he
        have he' : j = r := congrArg Prod.fst (L.data.injective he)
        exact hNodup.1 (he' ▸ hj)
      simp only [next, trapPauliHorizontalKets, Function.update_of_ne (hOff c),
        Function.update_of_ne (hOff (HorizontalSweep.successor c hc))]
      exact hActive j (List.mem_cons_of_mem _ hj)
    obtain ⟨hExec,hMeasured,hOther⟩ := ih hNodup.2 next hActiveNext
    simp only [List.foldl_cons,hAlong]
    refine ⟨hExec,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with he | hj
      · subst j
        rw [hOther]
        · simp [next,trapPauliHorizontalKets]
        · intro j hj he
          have hEq : r = j := congrArg Prod.fst (L.data.injective he)
          exact hNodup.1 (hEq.symm ▸ hj)
      · exact hMeasured j hj
    · intro q hq
      rw [hOther q (fun j hj => hq j (List.mem_cons_of_mem _ hj))]
      simp [next,trapPauliHorizontalKets,hq r List.mem_cons_self]

/-- Each actual vertical matching of the column acts trivially on the
plaintext checkerboard product. Prior measured wires are spectators. -/
theorem trapPauliVerticalSweep_product (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (color : Bool) (ps : List (VerticalSweep.Pair rows c.val)) (ket : Fin n → Bool → ℂ)
    (hCurrent : ∀ r : Fin rows, ket (L.data (r,c)) = vertexKet (brickColor (r,c) == color)) :
    ps.foldl (VerticalSweep.response L c) (wireProduct ket) = wireProduct ket := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    let a := VerticalSweep.upper p
    let b := VerticalSweep.lower p
    have hab : L.data (a,c) ≠ L.data (b,c) := by
      intro he
      have hVal := congrArg (fun v : Fin rows × Fin cols => v.1.val) (L.data.injective he)
      change p.val = p.val+1 at hVal
      omega
    have hColor : (brickColor (b,c) == color) = !(brickColor (a,c) == color) := by
      have hne := brickColor_neighbor (a,c) (b,c) (Or.inr ⟨rfl,rfl⟩)
      cases h₁ : brickColor (a,c) <;> cases h₂ : brickColor (b,c) <;> cases color <;> simp_all
    have hStep : VerticalSweep.response L c (wireProduct ket) p = wireProduct ket := by
      change runLayer (controlledZ (L.data (a,c)) (L.data (b,c)) hab) (wireProduct ket) = _
      apply controlledZ_trapWireProduct _ _ _ _ _ (hCurrent a)
      rw [← hColor]
      exact hCurrent b
    simp only [List.foldl_cons,hStep,ih]

/-- The actual plaintext operations follow the vertical matching and then
horizontal row order of `brickworkColumnEdges`. The final column has no
horizontal measurements. -/
def trapPauliColumnResponse (L : MBQCQuantumGrid rows cols n) (flip sign : Fin rows → ℕ → Bool)
    (ψ : QState n) (j : ℕ) : QState n :=
  if h : j < cols then
    let c : Fin cols := ⟨j,h⟩
    let afterCZ := (Column.pairs rows j).foldl (VerticalSweep.response L c) ψ
    if hc : j+1 < cols then (List.finRange rows).foldl
      (trapPauliHorizontalResponse L c hc (flip · j) (sign · j)) afterCZ else afterCZ
  else ψ

/-- The literal native edge list with its plaintext, fixed-Pauli local
operator at each measured response. -/
def trapPauliEdgeResponse (L : MBQCQuantumGrid rows cols n) (flip sign : Fin rows → ℕ → Bool)
    (ψ : QState n) (edge : BrickworkEdge) : QState n :=
  match edge with
  | .vertical r c =>
    if h : (BrickworkEdge.vertical r c).inGrid rows cols then runLayered (L.edgeStep (.vertical r c) h).circ ψ else ψ
  | .horizontal r c =>
    if h : (BrickworkEdge.horizontal r c).inGrid rows cols then
      trapPauliHorizontalResponse L ⟨c,h.2.1⟩ h.2.2.2 (flip · c) (sign · c) ψ ⟨r,h.1⟩
    else ψ

private theorem map_finRange_value (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The column recursion uses the exact published `brickworkEdges` order
and its original measured addresses. -/
theorem trapPauliBrickwork_eq_edgeList (L : MBQCQuantumGrid rows cols n) (flip sign : Fin rows → ℕ → Bool)
    (ψ : QState n) :
    (brickworkEdges rows cols).foldl (trapPauliEdgeResponse L flip sign) ψ =
      (List.range cols).foldl (trapPauliColumnResponse L flip sign) ψ := by
  rw [brickworkEdges,← map_finRange_value cols,List.foldl_flatMap,List.foldl_map,List.foldl_map]
  congr 1
  funext φ c
  unfold brickworkColumnEdges trapPauliColumnResponse
  rw [dif_pos c.isLt]
  have hV : (((List.range (rows-1)).filter fun r => brickworkVertical r c.val).map
      fun r => BrickworkEdge.vertical r c.val).foldl (trapPauliEdgeResponse L flip sign) φ =
      (Column.pairs rows c.val).foldl (VerticalSweep.response L c) φ := by
    rw [← Column.pairs_values rows c.val,List.map_map,List.foldl_map]
    congr 1
    funext state p
    have hp : (BrickworkEdge.vertical p.val c.val).inGrid rows cols :=
      ⟨Nat.lt_of_succ_lt p.property.1,c.isLt,p.property.1,c.isLt⟩
    simp only [Function.comp_def,trapPauliEdgeResponse,dif_pos hp,VerticalSweep.response,VerticalSweep.round]
  rw [List.foldl_append,hV]
  by_cases hc : c.val+1 < cols
  · rw [if_pos hc,dif_pos hc,← map_finRange_value rows,List.map_map,List.foldl_map]
    congr 1
    funext state r
    have hr : (BrickworkEdge.horizontal r.val c.val).inGrid rows cols := ⟨r.isLt,c.isLt,r.isLt,hc⟩
    simp only [Function.comp_def,trapPauliEdgeResponse,dif_pos hr]
  · simp only [if_neg hc,dif_neg hc,List.foldl_nil]

/-- After the first `k` measured columns, every consumed coordinate stores
its true decoded Pauli-modified local amplitude and all remaining columns
retain their original trap/dummy kets. -/
theorem trapPauliBrickworkPrefix_product (L : MBQCQuantumGrid rows cols n) (color : Bool)
    (flip sign : Fin rows → ℕ → Bool) (initial : Fin n → Bool → ℂ)
    (hInitial : ∀ r c, initial (L.data (r,c)) = vertexKet (brickColor (r,c) == color))
    (k : ℕ) (hk : k ≤ cols-1) :
    ∃ ket : Fin n → Bool → ℂ,
      (List.range k).foldl (trapPauliColumnResponse L flip sign) (wireProduct initial) = wireProduct ket ∧
      (∀ r (c : Fin cols), ket (L.data (r,c)) =
        if c.val < k then trapMeasuredKet (brickColor (r,c) == color) (flip r c.val) (sign r c.val)
        else vertexKet (brickColor (r,c) == color)) ∧
      (∀ q ∉ Set.range L.data, ket q = initial q) := by
  induction k with
  | zero => exact ⟨initial,rfl,by simpa using hInitial,fun q _ => rfl⟩
  | succ k ih =>
    obtain ⟨before,hBefore,hData,hOther⟩ := ih (by omega)
    have hc₀ : k < cols := by omega
    let c : Fin cols := ⟨k,hc₀⟩
    have hc : c.val+1 < cols := by change k+1 < cols; omega
    have hCurrent (r : Fin rows) : before (L.data (r,c)) = vertexKet (brickColor (r,c) == color) := by
      simpa only [c,lt_irrefl,if_false] using hData r c
    have hNext (r : Fin rows) : before (L.data (r,HorizontalSweep.successor c hc)) =
        vertexKet (brickColor (r,HorizontalSweep.successor c hc) == color) := by
      have h : ¬ (HorizontalSweep.successor c hc).val < k := by change ¬ k+1 < k; omega
      rw [hData,if_neg h]
    obtain ⟨hExec,hMeasured,hOutside⟩ := trapPauliHorizontalSweep_product L c hc color (flip · k) (sign · k)
      (List.finRange rows) (List.nodup_finRange rows) before (fun r _ => ⟨hCurrent r,hNext r⟩)
    let out := (List.finRange rows).foldl (trapPauliHorizontalKets L c color (flip · k) (sign · k)) before
    refine ⟨out,?_,?_,?_⟩
    · rw [List.range_succ,List.foldl_append,hBefore,List.foldl_cons,List.foldl_nil,
        trapPauliColumnResponse,dif_pos hc₀,dif_pos hc]
      rw [trapPauliVerticalSweep_product L c color _ before hCurrent]
      exact hExec
    · intro r c'
      by_cases he : c' = c
      · subst c'
        rw [if_pos (show c.val < k+1 by change k < k+1; omega)]
        exact hMeasured r (List.mem_finRange r)
      · have hd (j : Fin rows) (_ : j ∈ List.finRange rows) : L.data (r,c') ≠ L.data (j,c) := by
          intro h
          exact he (congrArg Prod.snd (L.data.injective h))
        rw [show out (L.data (r,c')) = before (L.data (r,c')) from hOutside _ hd,hData]
        have hne : c'.val ≠ k := fun h => he (Fin.ext h)
        have hLt : c'.val < k+1 ↔ c'.val < k := by omega
        simp only [hLt]
    · intro q hq
      exact (hOutside q (fun j _ he => hq ⟨(j,c),he.symm⟩)).trans (hOther q hq)

/-- The complete trap plaintext brickwork, with every isolated measured
Pauli, splits exactly into the chronological decoded-record vector and
untouched work coordinates. -/
theorem trapPauliBrickwork_complete_factor {last : ℕ} (L : MBQCQuantumGrid rows (last+1) n) (color : Bool)
    (flip sign : Fin rows → ℕ → Bool) (initial : Fin n → Bool → ℂ)
    (hInitial : ∀ r c, initial (L.data (r,c)) = vertexKet (brickColor (r,c) == color)) (x : Qubits n) :
    let decoded (v : Fin rows × Fin ((last+1)-1)) := x (L.data (v.1,Fin.castLE (by omega) v.2))
    let out (r : Fin rows) := x (L.data (r,Fin.last last))
    ((brickworkEdges rows (last+1)).foldl (trapPauliEdgeResponse L flip sign) (wireProduct initial)) x =
      trapPauliCopyBranch rows (last+1) color (fun v => flip v.1 v.2.val) (fun v => sign v.1 v.2.val) decoded out *
        ∏ q ∈ (Finset.univ.map L.data)ᶜ, initial q (x q) := by
  intro decoded out
  rw [trapPauliBrickwork_eq_edgeList]
  obtain ⟨ket,hRun,hData,hOther⟩ := trapPauliBrickworkPrefix_product L color flip sign initial hInitial
    last (by omega)
  have hLast (r : Fin rows) : ket (L.data (r,Fin.last last)) = vertexKet (brickColor (r,Fin.last last) == color) := by
    simp only [hData,Fin.val_last,lt_irrefl,if_false]
  have hEnd : trapPauliColumnResponse L flip sign (wireProduct ket) last = wireProduct ket := by
    rw [trapPauliColumnResponse,dif_pos (Nat.lt_succ_self last),dif_neg (Nat.lt_irrefl (last+1))]
    exact trapPauliVerticalSweep_product L (Fin.last last) color _ ket hLast
  rw [List.range_succ,List.foldl_append,hRun,List.foldl_cons,List.foldl_nil,hEnd]
  unfold wireProduct
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map L.data), Finset.prod_map]
  have hOff : (∏ q ∈ (Finset.univ.map L.data)ᶜ, ket q (x q)) =
      ∏ q ∈ (Finset.univ.map L.data)ᶜ, initial q (x q) := by
    apply Finset.prod_congr rfl
    intro q hq
    apply congrArg (fun u : Bool → ℂ => u (x q))
    apply hOther
    intro h
    obtain ⟨v,rfl⟩ := h
    exact (Finset.mem_compl.mp hq) (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  rw [hOff]
  congr 1
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_castSucc, Finset.prod_mul_distrib, trapPauliCopyBranch]
  rw [Fintype.prod_prod_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro r _
    apply Finset.prod_congr rfl
    intro c _
    have h := hData r c.castSucc
    simp only [Fin.val_castSucc,if_pos c.isLt] at h
    rw [h]
    rfl
  · apply Finset.prod_congr rfl
    intro r _
    rw [hLast]
    rfl

/-- If a fixed measured Pauli history attacks this trap color, the complete
native plaintext brickwork contribution filtered by the verifier's actual
raw replay is zero on every private decoded outcome. -/
theorem trapPauliBrickwork_checked_color_zero {last : ℕ} (L : MBQCQuantumGrid rows (last+1) n) (color : Bool)
    (flip sign : Fin rows → ℕ → Bool) (initial : Fin n → Bool → ℂ)
    (hInitial : ∀ r c, initial (L.data (r,c)) = vertexKet (brickColor (r,c) == color))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (hTrap : B.choice = .trap color)
    (hReject : ¬ acceptsTrapColor (V := Fin rows × Fin ((last+1)-1)) Finset.univ brickColor (fun v => flip v.1 v.2.val) color) :
    (fun x : Qubits n =>
      let decoded (v : Fin rows × Fin ((last+1)-1)) := x (L.data (v.1,Fin.castLE (by omega) v.2))
      if (trapReplayReport B decoded).accepts (last+1) then
        ((brickworkEdges rows (last+1)).foldl (trapPauliEdgeResponse L flip sign) (wireProduct initial)) x
      else 0) = 0 := by
  funext x
  let decoded (v : Fin rows × Fin ((last+1)-1)) := x (L.data (v.1,Fin.castLE (by omega) v.2))
  let out (r : Fin rows) := x (L.data (r,Fin.last last))
  let residual := ∏ q ∈ (Finset.univ.map L.data)ᶜ, initial q (x q)
  have hFactor : ((brickworkEdges rows (last+1)).foldl (trapPauliEdgeResponse L flip sign) (wireProduct initial)) x =
      trapPauliCopyBranch rows (last+1) color (fun v => flip v.1 v.2.val) (fun v => sign v.1 v.2.val) decoded out * residual :=
    trapPauliBrickwork_complete_factor L color flip sign initial hInitial x
  have hZero : trapPauliCopyVector rows (last+1) color B (fun v => flip v.1 v.2.val) (fun v => sign v.1 v.2.val) (decoded,out) = 0 :=
    congrFun (trapPauliCopyVector_color_zero B hRows color hTrap _ _ hReject) (decoded,out)
  change (if (trapReplayReport B decoded).accepts (last+1) then _ else 0) = 0
  rw [hFactor]
  by_cases h : (trapReplayReport B decoded).accepts (last+1) = true
  · simp [trapPauliCopyVector,decodedCopyVector,h] at hZero
    rw [if_pos h,hZero,zero_mul]
  · rw [if_neg h]

end

end QSampVerif.TrapCopy
