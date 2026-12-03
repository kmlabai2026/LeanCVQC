import Theorems.Lem_QSampVerif_NativeAdaptiveCopyProduct
import Theorems.Lem_QSampVerif_RSPIdealRoutedComputation

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest.NativeMeasurement
open scoped Matrix Classical

noncomputable section

namespace MBQCCopyOutputMarginal

variable {I : Type*} [Fintype I] {T K N : ℕ} {width : I → ℕ} {rows : Fin K → ℕ}

/-- Put each revealed copy's terminal rows in the verifier's specified
combined order. This also covers disjoint blocks of different widths. -/
def outputWires (bank : ∀ i, Fin (width i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b) (take : Fin K ↪ I)
    (output : ∀ j, Fin (rows j) ↪ Fin (width (take j))) (order : Fin T ≃ (j : Fin K) × Fin (rows j)) :
    Fin T ↪ Fin N where
  toFun q := bank (take (order q).1) (output (order q).1 (order q).2)
  inj' := by
    intro x y he
    apply order.injective
    change bank (take (order x).1) (output (order x).1 (order x).2) =
      bank (take (order y).1) (output (order y).1 (order y).2) at he
    generalize hX : order x = ox at he ⊢
    generalize hY : order y = oy at he ⊢
    obtain ⟨i,a⟩ := ox
    obtain ⟨j,b⟩ := oy
    change bank (take i) (output i a) = bank (take j) (output j b) at he
    have hij : i = j := by
      by_contra hd
      exact hSep _ _ (fun hh => hd (take.injective hh)) _ _ he
    subst j
    have hab : a = b := (output i).injective ((bank (take i)).injective he)
    subst b
    rfl

def outputBasis (order : Fin T ≃ (j : Fin K) × Fin (rows j)) : Qubits T ≃ (∀ j, Qubits (rows j)) where
  toFun x j r := x (order.symm ⟨j,r⟩)
  invFun y j := y (order j).1 (order j).2
  left_inv x := by funext i; simp
  right_inv y := by
    funext i r
    change (fun s : (j : Fin K) × Fin (rows j) => y s.1 s.2) (order (order.symm ⟨i,r⟩)) = y i r
    rw [Equiv.apply_symm_apply]

def outputProduct (order : Fin T ≃ (j : Fin K) × Fin (rows j)) (out : ∀ i, QState (rows i)) : QState T :=
  fun x => ∏ i, out i (outputBasis order x i)

theorem outputProduct_normalized (order : Fin T ≃ (j : Fin K) × Fin (rows j)) (out : ∀ i, QState (rows i))
    (hu : ∀ i, bornWeight (out i) = 1) : bornWeight (outputProduct order out) = 1 := by
  unfold bornWeight outputProduct
  simp only [Complex.norm_prod, ← Finset.prod_pow]
  let f (v : ∀ i, Qubits (rows i)) := ∏ i, ‖out i (v i)‖ ^ 2
  rw [show (∑ x : Qubits T, f (outputBasis order x)) = ∑ v, f v from (outputBasis order).sum_comp f]
  change (∑ v : ∀ i, Qubits (rows i), ∏ i, ‖out i (v i)‖ ^ 2) = _
  calc
    _ = ∏ i, bornWeight (out i) := (Fintype.prod_sum (fun i x => ‖out i x‖ ^ 2)).symm
    _ = 1 := Finset.prod_eq_one (fun i _ => hu i)

private theorem product_split (take : Fin K ↪ I) (f : I → ℂ) :
    (∏ i, f i) = (∏ j : Fin K, f (take j)) * ∏ i : {i : I // i ∉ Set.range take}, f i.val := by
  let _ : Fintype (Set.range take) := Subtype.fintype (· ∈ Set.range take)
  have eh := (Equiv.ofInjective take take.injective).prod_comp (fun i => f i.val)
  change (∏ j : Fin K, f (take j)) = _ at eh
  rw [eh]
  exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range take) f).symm

/-- The actual joint selected-bank marginal is a single keyed product
dyad on these branches. The other copies and all workspaces appear
only through the full branch Born mass. -/
theorem copyProduct_outputMarginal (bank : ∀ i, Fin (width i) ↪ Fin N)
    (hSep : ∀ i j, i ≠ j → ∀ a b, bank i a ≠ bank j b) (take : Fin K ↪ I)
    (output : ∀ j, Fin (rows j) ↪ Fin (width (take j))) (order : Fin T ≃ (j : Fin K) × Fin (rows j))
    (v : ∀ i, QState (width i)) (passive : QState N)
    (hPassive : ∀ i (x y : Qubits N), (∀ q, q ∉ Set.range (bank i) → x q = y q) → passive x = passive y)
    (out : ∀ i, QState (rows i)) (hNorm : ∀ i, bornWeight (out i) = 1)
    (discard : ∀ i, QState (width (take i)))
    (hV : ∀ i x, v (take i) x = out i (x ∘ output i) * discard i x)
    (hDiscard : ∀ i (x y : Qubits (width (take i))),
      (∀ q, q ∉ Set.range (output i) → x q = y q) → discard i x = discard i y) :
    let e := outputWires bank hSep take output order
    let ψ := copyProduct bank v passive
    let target := outputProduct order out
    referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec target (star target) := by
  let e := outputWires bank hSep take output order
  let ψ := copyProduct bank v passive
  let target := outputProduct order out
  let rest (x : Qubits N) :=
    (passive x * ∏ i : {i : I // i ∉ Set.range take}, v i.val (x ∘ bank i.val)) *
      ∏ i, discard i (x ∘ bank (take i))
  have hState (x : Qubits N) : ψ x = target (x ∘ e) * rest x := by
    change passive x * (∏ i, v i (x ∘ bank i)) = target (x ∘ e) * rest x
    rw [product_split take]
    simp only [hV, Finset.prod_mul_distrib]
    unfold target outputProduct rest
    have hProd : (∏ i, out i (x ∘ bank (take i) ∘ output i)) =
        ∏ j, out j (outputBasis order (x ∘ ⇑e) j) := by
      apply Finset.prod_congr rfl
      intro j _
      congr 1
      funext q
      change x (bank (take j) (output j q)) =
        (fun s : (j : Fin K) × Fin (rows j) => x (bank (take s.1) (output s.1 s.2))) (order (order.symm ⟨j,q⟩))
      rw [Equiv.apply_symm_apply]
    rw [← hProd]
    simp only [Function.comp_assoc]
    ring
  have hRest (x : Qubits N) (k : Fin T) (b : Bool) : rest (Function.update x (e k) b) = rest x := by
    let j := (order k).1
    let sn := (order k).2
    let p := output j sn
    have he : e k = bank (take j) p := rfl
    let y := Function.update x (e k) b
    have hPassive' : passive y = passive x := by
      apply hPassive (take j)
      intro q hq
      exact Function.update_of_ne (fun h => hq ⟨p,he.trans h.symm⟩) _ _
    have hOther (i : I) (hi : i ≠ take j) : y ∘ bank i = x ∘ bank i := by
      funext r
      exact Function.update_of_ne (fun h => hSep i (take j) hi r p (h.trans he)) _ _
    have hOtherProd :
        (∏ i : {i : I // i ∉ Set.range take}, v i.val (y ∘ bank i.val)) =
        ∏ i : {i : I // i ∉ Set.range take}, v i.val (x ∘ bank i.val) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hOther _ (fun ht => i.property ⟨j,ht.symm⟩)]
    have hDiscardProd : (∏ i, discard i (y ∘ bank (take i))) = ∏ i, discard i (x ∘ bank (take i)) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hai : i = j
      · subst i
        apply hDiscard j
        intro q hq
        exact Function.update_of_ne (fun h => hq ⟨sn,(bank (take j)).injective (he.trans h.symm)⟩) _ _
      · rw [hOther _ (fun h => hai (take.injective h))]
    change (passive y * _) * _ = _
    rw [hPassive',hOtherProd,hDiscardProd]
  exact referenceMarginal_of_product e target rest ψ hState hRest (outputProduct_normalized order out hNorm)

end MBQCCopyOutputMarginal

end

end QSampVerif
