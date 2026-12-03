import Theorems.Lem_QSampVerif_NativeFourForest

set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 2700000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical

noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {copies width : J → ℕ} {ambient : ℕ}

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The original wire embedding of one selected leaf of one job. -/
def fourForestLeaf (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (l : Fin (copies j)) : Fin (width j) ↪ Fin ambient where
  toFun q := place ⟨j,(l,q)⟩
  inj' {a b} h := congrArg Prod.snd
    ((Function.Embedding.sigmaMk (β := fun k => Fin (copies k) × Fin (width k)) j).injective (place.injective h))

private theorem otherLeaf_wire {place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient}
    {j k : J} {p : Fin (copies j)} {l : Fin (copies k)}
    (h : (⟨k,l⟩ : Σ q, Fin (copies q)) ≠ ⟨j,p⟩) (u : Fin (width k)) :
    place ⟨k,(l,u)⟩ ∉ Set.range (fourForestLeaf place j p) := by
  rintro ⟨q,hq⟩
  apply h
  exact (congrArg (fun a : Σ k, Fin (copies k) × Fin (width k) => (⟨a.1,a.2.1⟩ : Σ k, Fin (copies k)))
    (place.injective hq)).symm

/-- Replacing the word on a single forest leaf changes exactly that
leaf's amplitude factor. All other original jobs, leaves and unknown
spectator coordinates are evaluated exactly as before. -/
theorem fourForestState_replaceLeaf (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (p : Fin (copies j)) (columns : ∀ k, Fin (copies k) → Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (pull : Word (width j) → Word (width j)) (x : Qubits ambient) :
    let e := fourForestLeaf place j p
    let put := (bitsEquiv (width j)) (pull ((bitsEquiv (width j)).symm (x ∘ e)))
    let new := Function.update columns j (Function.update (columns j) p (columns j p ∘ pull))
    fourForestState place columns ref (Steane.replaceBits e x put) = fourForestState place new ref x := by
  intro e put new
  let y := Steane.replaceBits e x put
  let get (k : J) (l : Fin (copies k)) (u : Qubits ambient) :=
    (bitsEquiv (width k)).symm (fun q => u (place ⟨k,(l,q)⟩))
  have hSame : get j p y = pull (get j p x) := by
    change (bitsEquiv (width j)).symm (y ∘ e) = pull ((bitsEquiv (width j)).symm (x ∘ e))
    have hy : y ∘ e = put := by
      funext q
      exact Steane.replaceBits_inside e x put q
    rw [hy]
    exact (bitsEquiv (width j)).symm_apply_apply _
  have hOther {k : J} {l : Fin (copies k)} (h : (⟨k,l⟩ : Σ q, Fin (copies q)) ≠ ⟨j,p⟩) :
      get k l y = get k l x := by
    apply congrArg (bitsEquiv (width k)).symm
    funext q
    exact Steane.replaceBits_outside e x put _ (otherLeaf_wire h q)
  have hRef : (fun i : {i : Fin ambient // i ∉ Set.range place} => y i.val) = fun i => x i.val := by
    funext i
    apply Steane.replaceBits_outside e x put
    rintro ⟨q,hq⟩
    exact i.property ⟨⟨j,(p,q)⟩,hq⟩
  change (∏ k, ∏ l, columns k l (get k l y)) * ref (fun i => y i.val) =
    (∏ k, ∏ l, new k l (get k l x)) * ref (fun i => x i.val)
  rw [hRef]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = j
  · subst k
    change (∏ l, columns j l (get j l y)) = ∏ l, Function.update columns j _ j l (get j l x)
    rw [Function.update_self]
    apply Finset.prod_congr rfl
    intro l _
    by_cases hl : l = p
    · subst l
      rw [hSame,Function.update_self]
      rfl
    · have he : (⟨j,l⟩ : Σ q, Fin (copies q)) ≠ ⟨j,p⟩ :=
        fun he => hl ((Function.Embedding.sigmaMk (β := fun k => Fin (copies k)) j).injective he)
      rw [hOther he,Function.update_of_ne hl]
  · change (∏ l, columns k l (get k l y)) = ∏ l, Function.update columns j _ k l (get k l x)
    rw [Function.update_of_ne hk]
    apply Finset.prod_congr rfl
    intro l _
    rw [hOther (fun h => hk (congrArg Sigma.fst h))]

end

end QSampVerif.Distillation
