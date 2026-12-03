import Theorems.Lem_QSampVerif_TriorthogonalHonestCNOT

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary CCZInjection

/-- A binary row update matching one selected ciphertext CNOT. -/
def addressCnotBinary {n : ℕ} (address : Fin 2 ↪ Fin n) (a : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update a (address 1) (a (address 1) + a (address 0))

private theorem logicalCnotBits {Ref : Type*} {n : ℕ} (address : Fin 2 ↪ Fin n)
    (ψ : Qubits n → Ref → ℂ) (a : Fin n → ZMod 2) (r : Ref) :
    logicalCNOTAt address ψ (bitsEquiv n a) r = ψ (bitsEquiv n (addressCnotBinary address a)) r := by
  apply congrArg (fun x => ψ x r)
  funext i
  change Function.update (bitsEquiv n a) (address 1)
      (xor (bitsEquiv n a (address 0)) (bitsEquiv n a (address 1))) i =
      bitsEquiv n (Function.update a (address 1) (a (address 1) + a (address 0))) i
  by_cases h : i = address 1
  · subst i
    rw [Function.update_self]
    change xor (decide (a (address 0) = 1)) (decide (a (address 1) = 1)) =
      decide (Function.update a (address 1) (a (address 1) + a (address 0)) (address 1) = 1)
    rw [Function.update_self]
    exact (by decide : ∀ x y : ZMod 2, xor (decide (x=1)) (decide (y=1)) = decide (y+x=1)) _ _
  rw [Function.update_of_ne h]
  change decide (a i = 1) = decide (Function.update a (address 1) (a (address 1) + a (address 0)) i = 1)
  rw [Function.update_of_ne h]

/-- Pullback through a literal addressed CNOT word uses its binary updates in reverse order. -/
theorem addressedCnot_logical_pullback {G Ref : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (ψ : Qubits n → Ref → ℂ) (a : Fin n → ZMod 2) (r : Ref) :
    TriorthogonalCCZ.runAddressedCnotLogical address gates ψ (bitsEquiv n a) r =
      ψ (bitsEquiv n (gates.reverse.foldl (fun x g => addressCnotBinary (address g) x) a)) r := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have h : TriorthogonalCCZ.runAddressedCnotLogical address (g::gs) ψ =
        TriorthogonalCCZ.runAddressedCnotLogical address gs (logicalCNOTAt (address g) ψ) := rfl
    rw [h, ih, logicalCnotBits, List.reverse_cons, List.foldl_append]
    rfl

/-- If no control is ever a target, the literal addressed CNOT word accumulates
exactly the specified source values at each destination. A destination may
receive many distinct or repeated edges. -/
theorem addressedCnot_binary_bipartite {G : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (hd : ∀ g ∈ gates, ∀ h ∈ gates, address g 0 ≠ address h 1)
    (a : Fin n → ZMod 2) (i : Fin n) :
    gates.foldl (fun x g => addressCnotBinary (address g) x) a i =
      a i + (gates.map (fun g => if i = address g 1 then a (address g 0) else 0)).sum := by
  induction gates generalizing a with
  | nil => simp
  | cons g gs ih =>
    let next := addressCnotBinary (address g) a
    have hs : ∀ u ∈ gs, ∀ w ∈ gs, address u 0 ≠ address w 1 :=
      fun u hu w hw => hd u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw)
    have ha : (gs.map (fun h => if i = address h 1 then next (address h 0) else 0)) =
        gs.map (fun h => if i = address h 1 then a (address h 0) else 0) := by
      apply List.map_congr_left
      intro h hh
      have hw : next (address h 0) = a (address h 0) :=
        Function.update_of_ne (hd h (List.mem_cons_of_mem _ hh) g List.mem_cons_self) _ a
      rw [hw]
    change gs.foldl (fun x g => addressCnotBinary (address g) x) next i = _
    rw [ih hs next, ha, List.map_cons, List.sum_cons]
    have hi : next i = a i + if i = address g 1 then a (address g 0) else 0 := by
      by_cases he : i = address g 1
      · subst i
        simp only [next, addressCnotBinary, Function.update_self, if_true]
      · simp only [next, addressCnotBinary, Function.update_of_ne he, if_neg he, add_zero]
    rw [hi, add_assoc]

/-- The same parity rule describes the amplitude pullback for a bipartite
network, independent of the written execution order within that network. -/
theorem addressedCnot_logical_bipartite {G Ref : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (hd : ∀ g ∈ gates, ∀ h ∈ gates, address g 0 ≠ address h 1)
    (ψ : Qubits n → Ref → ℂ) (a : Fin n → ZMod 2) (r : Ref) :
    TriorthogonalCCZ.runAddressedCnotLogical address gates ψ (bitsEquiv n a) r =
      ψ (bitsEquiv n (fun i => a i + (gates.map (fun g => if i = address g 1 then a (address g 0) else 0)).sum)) r := by
  rw [addressedCnot_logical_pullback]
  apply congrArg (fun x => ψ (bitsEquiv n x) r)
  funext i
  have hrev : ∀ g ∈ gates.reverse, ∀ h ∈ gates.reverse, address g 0 ≠ address h 1 :=
    fun g hg h hh => hd g (List.mem_reverse.mp hg) h (List.mem_reverse.mp hh)
  rw [addressedCnot_binary_bipartite address gates.reverse hrev, List.map_reverse, List.sum_reverse]

end QSampVerif.TrapCode
