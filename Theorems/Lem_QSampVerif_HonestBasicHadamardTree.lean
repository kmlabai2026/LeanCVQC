import Theorems.Lem_QSampVerif_HonestMixedDistillationTree
import Theorems.Lem_QSampVerif_HonestAuthenticatedHadamard

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.Distillation

open TrapCode PauliBinary
open scoped Classical Matrix

private abbrev Block (v : ℕ) := 3 * 7 ^ v
private abbrev Word (w : ℕ) := Fin w → ZMod 2

/-- The basic Hadamard pair distillation reverses physical controls and
measurement bases just on its original second encoded block. -/
def basicHadamardPattern (v : ℕ) (i : Fin (2 * Block v)) : Bool :=
  decide (((finProdFinEquiv : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v)).symm i).1 = 1)

private def activePairCoordinates (v : ℕ) : {i // basicHadamardPattern v i = true} ≃ Fin (Block v) where
  toFun i := ((finProdFinEquiv : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v)).symm i.1).2
  invFun i := ⟨finProdFinEquiv (1,i),by simp [basicHadamardPattern]⟩
  left_inv i := by
    apply Subtype.ext
    let e : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v) := finProdFinEquiv
    have h : (e.symm i.1).1 = 1 := of_decide_eq_true i.2
    change e (1,(e.symm i.1).2) = i.1
    rw [← h,Prod.eta,Equiv.apply_symm_apply]
  right_inv i := by simp

private noncomputable def activePairIndex (v : ℕ) :
    Fin (Fintype.card {i // basicHadamardPattern v i = true}) ≃ Fin (Block v) :=
  (Fintype.equivFin _).symm.trans (activePairCoordinates v)

private theorem basicHadamard_second (v : ℕ) (x : Word (2 * Block v)) :
    (publicFrameSplit (basicHadamardPattern v) x).2 = pairBlock x 1 ∘ activePairIndex v := by
  funext i
  let p := basicHadamardPattern v
  let z := (Fintype.equivFin {j // p j = true}).symm i
  let e : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v) := finProdFinEquiv
  have h : (e.symm z.1).1 = 1 := of_decide_eq_true z.2
  change x z.1 = x (e (1,(e.symm z.1).2))
  rw [← h,Prod.eta,Equiv.apply_symm_apply]

private theorem basicHadamard_replaceSecond (v : ℕ) (x : Word (2 * Block v)) (y : Word (Block v)) :
    let e := publicFrameSplit (basicHadamardPattern v)
    e.symm ((e x).1,y ∘ activePairIndex v) = pairJoin ![pairBlock x 0,y] := by
  dsimp only
  funext k
  let f : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v) := finProdFinEquiv
  obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective k
  let e := publicFrameSplit (basicHadamardPattern v)
  have h := congrFun (pairBlock_pairJoin (![pairBlock x 0,y] : Fin 2 → Word (Block v)) i) j
  change e.symm ((e x).1,y ∘ activePairIndex v) (f (i,j)) = pairBlock (pairJoin ![pairBlock x 0,y]) i j
  rw [h]
  fin_cases i
  · have hp : basicHadamardPattern v (f (0,j)) = false := by simp [basicHadamardPattern,f]
    simp [e,publicFrameSplit,hp,pairBlock,f]
  · have hp : basicHadamardPattern v (f (1,j)) = true := by simp [basicHadamardPattern,f]
    simp [e,publicFrameSplit,hp,activePairIndex,activePairCoordinates,f]
    change y (f.symm (f (1,j))).2 = y j
    rw [Equiv.symm_apply_apply]

/-- The public physical mixed basis for one actual H pair is the previously
checked two-half CSS frame, at the exact standalone endpoint addresses. -/
theorem basicHadamard_to_commonFrame (v : ℕ) :
    mixedSingleWalsh (publicFrameSplit (basicHadamardPattern v)) (trapHadamardAmplitudes v) =
      trapHadamardCommonFrame v := by
  funext x
  let p := basicHadamardPattern v
  let e := publicFrameSplit p
  let I := Fintype.card {j // p j = true}
  let J := Block v
  let F := activePairIndex v
  let R : Word J ≃ Word I := Equiv.arrowCongr F.symm (Equiv.refl (ZMod 2))
  unfold mixedSingleWalsh trapHadamardCommonFrame binaryWalsh
  change plusTrapAmplitude I * (∑ y : Word I, sign ((e x).2 ⬝ᵥ y) * trapHadamardAmplitudes v (e.symm ((e x).1,y))) = _
  rw [← Equiv.sum_comp R (fun y => sign ((e x).2 ⬝ᵥ y) * trapHadamardAmplitudes v (e.symm ((e x).1,y)))]
  have hCard : I = J := by simpa only [Fintype.card_fin] using Fintype.card_congr F
  rw [show plusTrapAmplitude I = plusTrapAmplitude J from congrArg plusTrapAmplitude hCard]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  have hR : R y = y ∘ F := rfl
  rw [hR,show (e x).2 = pairBlock x 1 ∘ F from basicHadamard_second v x,show F = activePairIndex v from rfl,
    show e.symm ((e x).1,y ∘ activePairIndex v) = pairJoin ![pairBlock x 0,y] from basicHadamard_replaceSecond v x y]
  have hDot : (pairBlock x 1 ∘ F) ⬝ᵥ (y ∘ F) = pairBlock x 1 ⬝ᵥ y :=
    Equiv.sum_comp F (fun j => pairBlock x 1 j * y j)
  rw [hDot]

/-- The original three strict checks of the basic H pair. -/
def basicHadamardAccept (v : ℕ) (r : Fin 3 → Word (2 * Block v)) : Prop :=
  trapPairAccept v true false (r 0) ∧ trapPairAccept v true true (r 1) ∧ trapPairAccept v true false (r 2)

/-- The physically prepared basic Hadamard pair, in one standalone four-ary
resource tree with the original strict reports and root pads. -/
noncomputable def honestBasicHadamardTree (v h : ℕ) (k : LeafPads (2 * Block v) h) :
    TreeReports (2 * Block v) h → Word (2 * Block v) → ℂ :=
  honestMixedDistillationTree (basicHadamardPattern v) (basicHadamardAccept v) (trapHadamardAmplitudes v) h k

/-- Each basic physical H tree accepts surely and outputs the intended
trap-code-masked Hadamard magic pair. -/
theorem honestBasicHadamardTree_output (v h : ℕ) (k : LeafPads (2 * Block v) h) :
    let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
    let out := honestBasicHadamardTree v h k
    let target := wordPadMatrix key *ᵥ trapHadamardAmplitudes v
    (∑ r, vectorWeight (out r)) = 1 ∧
      ∀ x y, (∑ r, out r x * star (out r y)) = target x * star (target y) := by
  refine honestMixedDistillationTree_output (basicHadamardPattern v) (basicHadamardAccept v)
    (trapPairSpace v true) (trapHadamardCommonScale v) (trapHadamardAmplitudes v) ?_ ?_ ?_ h k
  · exact (basicHadamard_to_commonFrame v).trans (trapHadamardCommonFrame_css v)
  · intro r
    simp only [basicHadamardAccept,trapPairAcceptZ_iff,trapPairAcceptX_iff]
  · exact gadgetSlotPhysical_normalized v true

end QSampVerif.Distillation
