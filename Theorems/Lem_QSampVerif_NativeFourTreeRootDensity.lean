import Theorems.Lem_QSampVerif_NativeFourTreeFrontier
import Theorems.Lem_QSampVerif_RSPIdealRoutedComputation

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest.NativeMeasurement CSS PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- The retained root occupies the original first selected leaf. -/
def firstFourLeafPlacement {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) : Fin n ↪ Fin ambient where
  toFun i := leaves (⟨0,Nat.pow_pos (by decide)⟩,i)
  inj' _ _ h := congrArg Prod.snd (leaves.injective h)

/-- In a complete native four-ary report branch, the first selected leaf
has the exact authenticated root density weighted by the physical
branch probability. The formula also applies to depth-zero jobs. -/
theorem nativeFourTree_honestRootDensity {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n) (send : FourTreeNode depth → Str)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    let e := firstFourLeafPlacement leaves
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    let output := (fourTreeNodeOrder depth).foldl (fun ψ node =>
      nativeDistillationAccepted p (node.placement leaves) check (node.replayedKeys p keys) (report node) (send node) ψ)
      (fourLeafBankState leaves initial ref)
    let root := (wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) ∘ (bitsEquiv n).symm
    referenceMarginal e (Matrix.vecMulVec output (star output)) =
      (bornWeight output : ℂ) • Matrix.vecMulVec root (star root) := by
  intro e initial output root
  let first : Fin (4^depth) := ⟨0,Nat.pow_pos (by decide)⟩
  let records := (fourTreeNodeOrder depth).map (fun node => (node,(send node,report node)))
  let columns := fourTreeColumns p check keys report (fourTreeNodeOrder depth) initial
  have hOutput : output = fourLeafBankState leaves columns ref := by
    simpa only [records,List.foldl_map,fourTreeColumns,output,columns] using
      (fourTreeLeafReplay leaves p check keys records initial ref)
  obtain ⟨c,hFirst⟩ := fourTreeColumns_honestRoot p check keys report V a physical hFrame hCheck
  have hKey : columns first = c • (wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) := hFirst
  let rest (x : Qubits ambient) :=
    c * ((∏ l ∈ Finset.univ.erase first, columns l (fourLeafWord leaves x l)) * ref (fun j => x j.val))
  have hRest (x : Qubits ambient) (i : Fin n) (b : Bool) : rest (Function.update x (e i) b) = rest x := by
    have hColumn (l : Fin (4^depth)) (hl : l ∈ Finset.univ.erase first) :
        fourLeafWord leaves (Function.update x (e i) b) l = fourLeafWord leaves x l := by
      unfold fourLeafWord
      apply congrArg (bitsEquiv n).symm
      funext j
      apply Function.update_of_ne
      intro h
      exact (Finset.mem_erase.mp hl).1 (congrArg Prod.fst (leaves.injective h))
    have hRef (q : {j : Fin ambient // j ∉ Set.range leaves}) :
        Function.update x (e i) b q.val = x q.val := by
      apply Function.update_of_ne
      intro h
      exact q.property ⟨(first,i),h.symm⟩
    unfold rest
    simp only [hRef]
    congr 2
    exact Finset.prod_congr rfl (fun l hl => congrArg (columns l) (hColumn l hl))
  have hNormRoot : bornWeight root = 1 := by
    let f (u : Word n) := ‖(wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) u‖ ^ 2
    change (∑ u, f ((bitsEquiv n).symm u)) = 1
    rw [Equiv.sum_comp (bitsEquiv n).symm f]
    exact (wordPad_weight _ _).trans hNorm
  apply referenceMarginal_of_product e root rest output ?_ hRest hNormRoot
  intro x
  rw [hOutput]
  unfold fourLeafBankState
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ first),hKey]
  change (∏ l ∈ Finset.univ.erase first, columns l (fourLeafWord leaves x l)) *
    (c * root (x ∘ e)) * ref (fun j => x j.val) = _
  unfold rest
  ac_rfl

/-- At any actual bottom-up node, summing its strict physical branch
weights gives exactly the incoming mass of the previously replayed
native tree prefix. -/
theorem nativeFourTree_nodePreservesMass {depth n ambient : ℕ}
    (leaves : Fin (4^depth) × Fin n ↪ Fin ambient) (p : Fin n → Bool) (check : Reports n → Prop)
    (keys : ℕ → Key n) (report : FourTreeNode depth → Reports n) (send : Str)
    (V : AddSubgroup (Word n)) (a : ℂ) (physical : Word n → ℂ)
    (hFrame : mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a)
    (hCheck : ∀ r, check r ↔ r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V)
    (hNorm : vectorWeight physical = 1)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ)
    {done future : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = done ++ node::future) :
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    let ψ := fourLeafBankState leaves (fourTreeColumns p check keys report done initial) ref
    (∑ r : Qubits (3*n), bornWeight
      (nativeDistillationAccepted p (node.placement leaves) check (node.replayedKeys p keys)
        ((distillationRawEquiv n).symm r) send ψ)) = bornWeight ψ := by
  intro initial ψ
  let columns := fourTreeColumns p check keys report done initial
  let C := distillationBasisChart (node.placement leaves)
  let live := node.replayedKeys p keys
  obtain ⟨background,hFactor⟩ := node.leafBank_fiberFactor leaves columns ref
  have hChildren : ∀ j : Fin 4, ∃ d : ℂ, columns (node.childLeaf j) =
      d • (wordPadMatrix (live j) *ᵥ physical) :=
    (fourTreeColumns_honestBoundary p check keys report V a physical hFrame hCheck hOrder).1
  choose d hd using hChildren
  let rest (t : DistillationReference (node.placement leaves)) := (∏ j, d j) * background t
  have hInput (x : Qubits ambient) :
      ψ x = (∏ j : Fin 4, (wordPadMatrix (live j) *ᵥ physical) ((C x).1 j)) * rest (C x).2 := by
    change fourLeafBankState leaves columns ref x = _
    rw [hFactor]
    simp only [hd,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,rest]
    ac_rfl
  exact nativeDistillationAccepted_preservesMass p (node.placement leaves) check live V a physical
    hFrame hCheck hNorm rest ψ hInput send

end

end QSampVerif.Distillation
