import Theorems.Lem_QSampVerif_NativeDistillationHonestNode
import Theorems.Lem_QSampVerif_NativeDistillationTreePlacement
import Theorems.Lem_QSampVerif_NativeDistillationKeyReplay

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- The ordered binary word on a selected leaf's original physical wires. -/
def fourLeafWord {depth n ambient : ℕ} (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (l : Fin (4^depth)) : Word n :=
  (bitsEquiv n).symm (fun i => x (leaves (l,i)))

/-- A physical product over the original leaf bank, with the unused
ambient wires allowed to contain an arbitrary joint amplitude. -/
def fourLeafBankState {depth n ambient : ℕ} (leaves : Fin (4^depth) × Fin n ↪ Fin ambient)
    (columns : Fin (4^depth) → Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) : QState ambient :=
  fun x => (∏ l, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val)

theorem FourTreeNode.chart_leafWord {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (x : Qubits ambient) (j : Fin 4) :
    (distillationBasisChart (node.placement leaves) x).1 j = fourLeafWord leaves x (node.childLeaf j) := by
  apply (bitsEquiv n).injective
  rw [distillationBasisChart_copy]
  exact ((bitsEquiv n).apply_symm_apply _).symm

private theorem fourLeafProduct_split {depth : ℕ} (node : FourTreeNode depth) (f : Fin (4^depth) → ℂ) :
    (∏ l, f l) = (∏ l ∈ Finset.univ \ Finset.univ.map node.childLeaf, f l) * ∏ j, f (node.childLeaf j) := by
  rw [← Finset.prod_map]
  exact (Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map node.childLeaf))).symm

private theorem fourLeafComplement_dependsOff {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (columns : Fin (4^depth) → Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ)
    {x y : Qubits ambient}
    (h : (distillationBasisChart (node.placement leaves) x).2 = (distillationBasisChart (node.placement leaves) y).2) :
    let other := Finset.univ \ Finset.univ.map node.childLeaf
    (∏ l ∈ other, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val) =
      (∏ l ∈ other, columns l (fourLeafWord leaves y l)) * ref (fun j => y j.val) := by
  intro other
  have hWire {i : Fin ambient} (hi : i ∉ Set.range (node.placement leaves)) : x i = y i := congrFun h ⟨i,hi⟩
  have hLeaf (l : Fin (4^depth)) (hl : l ∈ other) : fourLeafWord leaves x l = fourLeafWord leaves y l := by
    unfold fourLeafWord
    apply congrArg (bitsEquiv n).symm
    funext i
    apply hWire
    rintro ⟨⟨j,q⟩,he⟩
    have hChild : node.childLeaf j = l := congrArg Prod.fst (leaves.injective he)
    exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,hChild⟩)
  congr 1
  · exact Finset.prod_congr rfl (fun l hl => congrArg (columns l) (hLeaf l hl))
  · apply congrArg ref
    funext i
    apply hWire
    rintro ⟨⟨j,q⟩,he⟩
    exact i.property ⟨(node.childLeaf j,q),he⟩

/-- Split a physical leaf product into the four currently addressed
child columns and the unchanged joint spectator amplitude. -/
theorem FourTreeNode.leafBank_fiberFactor {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (columns : Fin (4^depth) → Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    let C := distillationBasisChart (node.placement leaves)
    ∃ background : DistillationReference (node.placement leaves) → ℂ,
      ∀ x, fourLeafBankState leaves columns ref x =
        (∏ j : Fin 4, columns (node.childLeaf j) ((C x).1 j)) * background (C x).2 := by
  intro C
  let other := Finset.univ \ Finset.univ.map node.childLeaf
  let part (x : Qubits ambient) := (∏ l ∈ other, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val)
  let rest (s : DistillationReference (node.placement leaves)) := part (C.symm (0,s))
  refine ⟨rest,fun x => ?_⟩
  have he : (C (C.symm (0,(C x).2))).2 = (C x).2 := by rw [Equiv.apply_symm_apply]
  have hPart : rest (C x).2 = part x := fourLeafComplement_dependsOff node leaves columns ref he
  rw [hPart]
  unfold fourLeafBankState part
  rw [fourLeafProduct_split node]
  simp only [C,FourTreeNode.chart_leafWord]
  ac_rfl

/-- Replace the four aligned child columns with the surviving amplitude
and three basis indicators, leaving all other leaf columns intact. -/
def FourTreeNode.updateColumns {depth n : ℕ} (node : FourTreeNode depth)
    (p : Fin n → Bool) (check : Reports n → Prop) (keys : Fin 4 → Key n)
    (r : Reports n) (columns : Fin (4^depth) → Word n → ℂ) :
    Fin (4^depth) → Word n → ℂ :=
  let seed (x : Copies n) := ∏ j, columns (node.childLeaf j) (x j)
  let next := Fin.cons (acceptedDistillationPadded p check keys seed r) (fun j x => if x = r j then 1 else 0)
  Function.extend node.childLeaf next columns

/-- Each physical node updates only its four original leaf registers.
The retained column and all three report indicators match the exact
abstract mixed-basis node on the same ordered child columns. -/
theorem FourTreeNode.acceptedLeafBank {depth n ambient : ℕ} (node : FourTreeNode depth)
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool)
    (check : Reports n → Prop) (keys : Fin 4 → Key n) (r : Reports n) (msg : Str)
    (columns : Fin (4^depth) → Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    nativeDistillationAccepted p (node.placement leaves) check keys r msg (fourLeafBankState leaves columns ref) =
      fourLeafBankState leaves (node.updateColumns p check keys r columns) ref := by
  let C := distillationBasisChart (node.placement leaves)
  let children : Finset (Fin (4^depth)) := Finset.univ.map node.childLeaf
  let other := Finset.univ \ children
  let seed (a : Copies n) := ∏ j, columns (node.childLeaf j) (a j)
  let next : Fin 4 → Word n → ℂ :=
    Fin.cons (acceptedDistillationPadded p check keys seed r) (fun j x => if x = r j then 1 else 0)
  let remainder (x : Qubits ambient) := (∏ l ∈ other, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val)
  have hChart (x : Qubits ambient) (j : Fin 4) : (C x).1 j = fourLeafWord leaves x (node.childLeaf j) :=
    node.chart_leafWord leaves x j
  have hOutside {x y : Qubits ambient} (h : (C x).2 = (C y).2) : remainder x = remainder y :=
    fourLeafComplement_dependsOff node leaves columns ref h
  have hSplit (f : Fin (4^depth) → ℂ) : (∏ l, f l) = (∏ l ∈ other, f l) * ∏ j, f (node.childLeaf j) :=
    fourLeafProduct_split node f
  have hBefore (x : Qubits ambient) :
      fourLeafBankState leaves columns ref x = remainder x * seed (C x).1 := by
    unfold fourLeafBankState
    rw [hSplit]
    simp only [seed,hChart,remainder]
    ac_rfl
  funext x
  rw [nativeDistillationAccepted_fiber]
  change (if (fun j : Fin 3 => (C x).1 j.succ) = r then
    acceptedDistillationPadded p check keys (fun y => fourLeafBankState leaves columns ref (C.symm (y,(C x).2)))
      r ((C x).1 0) else 0) = _
  have hFiber : (fun y => fourLeafBankState leaves columns ref (C.symm (y,(C x).2))) = remainder x • seed := by
    funext y
    rw [hBefore]
    have he := C.apply_symm_apply (y,(C x).2)
    have hSame : (C (C.symm (y,(C x).2))).2 = (C x).2 := by rw [he]
    rw [he,hOutside hSame]
    rfl
  have hAfter : fourLeafBankState leaves (node.updateColumns p check keys r columns) ref x =
      remainder x * ∏ j : Fin 4, next j ((C x).1 j) := by
    change (∏ l, Function.extend node.childLeaf next columns l (fourLeafWord leaves x l)) *
      ref (fun j => x j.val) = _
    rw [hSplit]
    have hUnchanged (l : Fin (4^depth)) (hl : l ∈ other) : Function.extend node.childLeaf next columns l = columns l := by
      apply Function.extend_apply'
      rintro ⟨j,hj⟩
      exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,hj⟩)
    rw [Finset.prod_congr rfl (fun l hl => congrFun (hUnchanged l hl) _)]
    simp only [Function.Injective.extend_apply node.childLeaf.injective,← hChart,remainder]
    ac_rfl
  rw [hFiber,acceptedDistillationPadded_smul,hAfter,Fin.prod_univ_succ]
  have hReports :
      (∏ j : Fin 3, next j.succ ((C x).1 j.succ)) = if (fun j : Fin 3 => (C x).1 j.succ) = r then 1 else 0 := by
    change (∏ j : Fin 3, if (C x).1 j.succ = r j then 1 else 0) = _
    simp only [Finset.prod_ite_zero,Finset.mem_univ,true_implies,funext_iff,Finset.prod_const,one_pow]
  rw [hReports]
  change (if (fun j : Fin 3 => (C x).1 j.succ) = r then
    remainder x * acceptedDistillationPadded p check keys seed r ((C x).1 0) else 0) = _
  split <;> simp [next]

/-- Folding the native checked rounds through any chronological report
prefix is exactly the corresponding fold on the original leaf bank.
Each round uses the verifier's own child-key replay. -/
theorem fourTreeLeafReplay {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (records : List (FourTreeNode depth × (Str × Reports n)))
    (columns : Fin (4^depth) → Word n → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    let physical (ψ : QState ambient) (row : FourTreeNode depth × (Str × Reports n)) :=
      nativeDistillationAccepted p (row.1.placement leaves) check (row.1.replayedKeys p keys)
        row.2.2 row.2.1 ψ
    let update (bank : Fin (4^depth) → Word n → ℂ) (row : FourTreeNode depth × (Str × Reports n)) :=
      row.1.updateColumns p check (row.1.replayedKeys p keys) row.2.2 bank
    records.foldl physical (fourLeafBankState leaves columns ref) =
      fourLeafBankState leaves (records.foldl update columns) ref := by
  dsimp only
  induction records generalizing columns with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.foldl_cons]
    rw [row.1.acceptedLeafBank leaves p check (row.1.replayedKeys p keys) row.2.2 row.2.1 columns ref]
    exact ih _

end

end QSampVerif.Distillation
