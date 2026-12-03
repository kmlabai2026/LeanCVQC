import Theorems.Lem_QSampVerif_ProtocolPreparationLogicalState
import Theorems.Lem_QSampVerif_ProverNormalization

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCopy
open scoped Classical

noncomputable section

def blockProduct {ι : Type*} [Fintype ι] {n m : ℕ}
    (e : ι → Fin n ↪ Fin m) (φ : ι → QState n) (spectator : QState m) : QState m :=
  fun x => (∏ j, φ j (x ∘ e j)) * spectator x

private theorem runEmbedded_blockProduct {ι : Type*} [Fintype ι] {n m : ℕ}
    (e : ι → Fin n ↪ Fin m) (c : Layered n) (φ : ι → QState n) (spectator : QState m) (j : ι)
    (hDisjoint : ∀ i ≠ j, Disjoint (Set.range (e j)) (Set.range (e i)))
    (hSpectator : ∀ x y, spectator (Steane.replaceBits (e j) x y) = spectator x) :
    runLayered (Steane.embedCircuit (e j) c) (blockProduct e φ spectator) =
      blockProduct e (Function.update φ j (runLayered c (φ j))) spectator := by
  funext x
  let untouched := (∏ i ∈ Finset.univ.erase j, φ i (x ∘ e i)) * spectator x
  have hOn (y : Qubits n) : Steane.replaceBits (e j) x y ∘ e j = y := by
    funext t
    exact Steane.replaceBits_inside (e j) x y t
  have hOff (y : Qubits n) (i : ι) (hi : i ≠ j) : Steane.replaceBits (e j) x y ∘ e i = x ∘ e i := by
    funext t
    exact Steane.replaceBits_outside (e j) x y _ (fun h => Set.disjoint_left.mp (hDisjoint i hi) h ⟨_,rfl⟩)
  have hFiber : (fun y => blockProduct e φ spectator (Steane.replaceBits (e j) x y)) = untouched • φ j := by
    funext y
    unfold blockProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),hOn,hSpectator]
    have hProd : (∏ i ∈ Finset.univ.erase j, φ i (Steane.replaceBits (e j) x y ∘ e i)) =
        ∏ i ∈ Finset.univ.erase j, φ i (x ∘ e i) :=
      Finset.prod_congr rfl (fun i hi => congrArg (φ i) (hOff y i (Finset.ne_of_mem_erase hi)))
    rw [hProd]
    change _ = untouched * φ j y
    unfold untouched
    ac_rfl
  rw [Steane.runEmbedded_apply,hFiber,Steane.runLayered_smul]
  unfold blockProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  have hProd : (∏ i ∈ Finset.univ.erase j, (Function.update φ j (runLayered c (φ j))) i (x ∘ e i)) =
      ∏ i ∈ Finset.univ.erase j, φ i (x ∘ e i) :=
    Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [hProd]
  change untouched * _ = _
  unfold untouched
  ac_rfl

/-- A chronological list of disjoint embedded copies acts separately on its
block factors and preserves the entire untouched spectator amplitude. -/
theorem runLayer_blockProduct {ι : Type*} [Fintype ι] {n m : ℕ}
    (e : ι → Fin n ↪ Fin m) (c : Layered n) (spectator : QState m)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (Set.range (e j)) (Set.range (e i)))
    (hSpectator : ∀ j x y, spectator (Steane.replaceBits (e j) x y) = spectator x)
    (js : List ι) (hDistinct : js.Nodup) (φ : ι → QState n) :
    runLayer (js.flatMap fun j => (Steane.embedCircuit (e j) c).flatten) (blockProduct e φ spectator) =
      blockProduct e (fun j => if j ∈ js then runLayered c (φ j) else φ j) spectator := by
  induction js generalizing φ with
  | nil => simp [runLayer]
  | cons j js ih =>
    rw [List.flatMap_cons,show runLayer (_ ++ _) _ = runLayer (js.flatMap fun j => (Steane.embedCircuit (e j) c).flatten)
      (runLayer (Steane.embedCircuit (e j) c).flatten (blockProduct e φ spectator)) from List.foldl_append ..,
      ← runLayered_eq_runLayer_flatten,runEmbedded_blockProduct e c φ spectator j (fun i => hDisjoint i j) (hSpectator j),
      ih (List.nodup_cons.mp hDistinct).2]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simp [(List.nodup_cons.mp hDistinct).1]
    · simp [hi]

end

end QSampVerif
