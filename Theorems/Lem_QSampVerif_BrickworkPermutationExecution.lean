import Theorems.Lem_QSampVerif_BrickworkPermutationSlots

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private theorem adjacentSwitch_eq_set {α : Type*} (xs : List α) (i : ℕ) (h : i+1 < xs.length) :
    adjacentSwitch i xs = (xs.set i xs[i+1]).set (i+1) (xs[i]'(by omega)) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      cases xs with
      | nil => simp at h
      | cons b xs => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      have ht : i+1 < xs.length := by simp only [List.length_cons] at h; omega
      change a :: adjacentSwitch i xs = a :: (xs.set i xs[i+1]).set (i+1) (xs[i]'(by omega))
      rw [ih xs ht]

private def neighboringBasis {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) : Qubits (n+1) :=
  secretSwapBasis (Fin.castSucc ⟨s.1,by omega⟩) (Fin.castSucc ⟨s.1+1,h⟩) s.2 x

private theorem neighboringBasis_involutive {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) :
    neighboringBasis s h (neighboringBasis s h x) = x := by
  let a : Fin (n+1) := Fin.castSucc ⟨s.1,by omega⟩
  let b : Fin (n+1) := Fin.castSucc ⟨s.1+1,h⟩
  have hab : a ≠ b := by intro he; have hv := congrArg Fin.val he; change s.1 = s.1+1 at hv; omega
  have hSwap (y : Qubits (n+1)) : secretSwapBasis a b true y = y ∘ Equiv.swap a b := by
    funext j
    by_cases ha : j = a
    · subst j
      simp [secretSwapBasis,Function.update_of_ne hab]
    · by_cases hb : j = b
      · subst j
        simp [secretSwapBasis]
      · simp [secretSwapBasis,Function.update_of_ne ha,Function.update_of_ne hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  change secretSwapBasis a b s.2 (secretSwapBasis a b s.2 x) = x
  cases hb : s.2
  · rfl
  · rw [hSwap,hSwap]
    exact funext fun j => congrArg x (Equiv.swap_apply_self a b j)

private theorem neighboringBasis_last {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) :
    neighboringBasis s h x (Fin.last n) = x (Fin.last n) := by
  have ha : Fin.last n ≠ (⟨s.1,by omega⟩ : Fin n).castSucc := (Fin.castSucc_lt_last _).ne.symm
  have hb : Fin.last n ≠ (⟨s.1+1,h⟩ : Fin n).castSucc := (Fin.castSucc_lt_last _).ne.symm
  unfold neighboringBasis secretSwapBasis
  cases he : s.2
  · rfl
  · rw [if_pos rfl,Function.update_of_ne hb,Function.update_of_ne ha]

private theorem neighboringBasis_rows {n : ℕ} (s : ℕ × Bool) (h : s.1+1 < n) (x : Qubits (n+1)) :
    List.ofFn (neighboringBasis s h x ∘ Fin.castSucc) =
      if s.2 then adjacentSwitch s.1 (List.ofFn (x ∘ Fin.castSucc)) else List.ofFn (x ∘ Fin.castSucc) := by
  cases he : s.2
  · simp [neighboringBasis,secretSwapBasis,he]
  · simp only [if_true]
    rw [adjacentSwitch_eq_set _ _ (by simpa only [List.length_ofFn] using h)]
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_set]
    · intro j hj _
      simp only [List.getElem_set,List.getElem_ofFn,neighboringBasis,secretSwapBasis,he,if_true,Function.comp_apply]
      have hj' : j < n := by simpa only [List.length_ofFn] using hj
      let target := (⟨j,hj'⟩ : Fin n).castSucc
      let a := (⟨s.1,by omega⟩ : Fin n).castSucc
      let b := (⟨s.1+1,h⟩ : Fin n).castSucc
      change Function.update (Function.update x a (x b)) b (x a) target = _
      by_cases hc : s.1+1 = j
      · have hb : target = b := Fin.ext hc.symm
        simp [hb,hc]
        rfl
      · have hb : target ≠ b := fun e => hc (congrArg Fin.val e).symm
        rw [Function.update_of_ne hb,if_neg hc]
        by_cases hd : s.1 = j
        · have ha : target = a := Fin.ext hd.symm
          simp [ha,hd]
          exact congrArg x (Fin.ext (by change s.1+1 = j+1; omega))
        · have ha : target ≠ a := fun e => hd (congrArg Fin.val e).symm
          rw [Function.update_of_ne ha,if_neg hd]

/-- The literal fixed quantum permutation moves data position `i` to
`π i` and restores its shared plus control. The data may be coherent. -/
theorem runFixedSecretPermutationSlots {n : ℕ} (π : Equiv.Perm (Fin n)) (ψ : QState (n+1))
    (hPlus : ∀ x bit, ψ (Function.update x (Fin.last n) bit) = ψ x) (x : Qubits (n+1)) :
    runLayer ((fixedSecretPermutationSlots π).filterMap id) ψ x =
      ψ (Fin.lastCases (x (Fin.last n)) (fun i => x ((π i).castSucc))) := by
  let S := {s // s ∈ fixedAdjacentSwitches (List.ofFn π)}
  let specs : List S := (fixedAdjacentSwitches (List.ofFn π)).attach
  let legal (s : S) := neighboringSlot_inBounds π s.val s.property
  let move (x : Qubits (n+1)) (s : S) := neighboringBasis s.val (legal s) x
  let word (s : S) := (expandPermutationSwitch s.val (legal s)).filterMap id
  have hMove (s : S) (φ : QState (n+1)) (hf : ∀ y bit, φ (Function.update y (Fin.last n) bit) = φ y)
      (y : Qubits (n+1)) : runLayer (word s) φ y = φ (move y s) :=
    runFixedSecretControlledSwap _ _ _ _ _ _ _ _ hf y
  have hRest (s : S) (φ : QState (n+1)) (hf : ∀ y bit, φ (Function.update y (Fin.last n) bit) = φ y)
      (y : Qubits (n+1)) (bit : Bool) : runLayer (word s) φ (Function.update y (Fin.last n) bit) = runLayer (word s) φ y := by
    rw [hMove s φ hf,hMove s φ hf]
    show φ (neighboringBasis s.val (legal s) (Function.update y (Fin.last n) bit)) = _
    unfold neighboringBasis
    rw [secretSwapBasis_update_control _ _ _ (Fin.castSucc_lt_last _).ne.symm (Fin.castSucc_lt_last _).ne.symm,hf]
    rfl
  have hRun (ss : List S) (φ : QState (n+1)) (hf : ∀ y bit, φ (Function.update y (Fin.last n) bit) = φ y)
      (y : Qubits (n+1)) : runLayer (ss.flatMap word) φ (ss.foldl move y) = φ y := by
    induction ss generalizing φ y with
    | nil => rfl
    | cons s ss ih =>
      rw [List.flatMap_cons,List.foldl_cons,show runLayer (word s ++ ss.flatMap word) φ =
        runLayer (ss.flatMap word) (runLayer (word s) φ) from List.foldl_append ..,ih _ (hRest s φ hf),hMove s φ hf]
      exact congrArg φ (neighboringBasis_involutive s.val (legal s) y)
  have hRows (ss : List S) (y : Qubits (n+1)) :
      List.ofFn (ss.foldl move y ∘ Fin.castSucc) = runAdjacentSwitches (ss.map Subtype.val) (List.ofFn (y ∘ Fin.castSucc)) := by
    induction ss generalizing y with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.foldl_cons,List.map_cons,runAdjacentSwitches]
      rw [ih,neighboringBasis_rows]
      rfl
  have hControl (ss : List S) (y : Qubits (n+1)) : (ss.foldl move y) (Fin.last n) = y (Fin.last n) := by
    induction ss generalizing y with
    | nil => rfl
    | cons s ss ih => exact (ih (move y s)).trans (neighboringBasis_last s.val (legal s) y)
  let y : Qubits (n+1) := Fin.lastCases (x (Fin.last n)) (fun i => x ((π i).castSucc))
  have hData : List.ofFn (specs.foldl move y ∘ Fin.castSucc) = List.ofFn (x ∘ Fin.castSucc) := by
    have hSpecs : specs.map Subtype.val = fixedAdjacentSwitches (List.ofFn π) := by
      simpa only [specs,id_eq,List.map_id] using (List.attach_map_val (l := fixedAdjacentSwitches (List.ofFn π)) (f := id))
    rw [hRows,hSpecs]
    have hSource : List.ofFn (y ∘ Fin.castSucc) = (List.finRange n).map (y ∘ Fin.castSucc) := List.ofFn_eq_map
    rw [hSource,← runAdjacentSwitches_map,runFixedAdjacentPermutation,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply,y,Fin.lastCases_castSucc,Equiv.apply_symm_apply]
  have hy : specs.foldl move y = x := by
    funext j
    induction j using Fin.lastCases with
    | last => rw [hControl]; exact Fin.lastCases_last
    | cast i => exact congrFun (List.ofFn_injective hData) i
  have hWord : (fixedSecretPermutationSlots π).filterMap id = specs.flatMap word := by
    unfold fixedSecretPermutationSlots
    simp only [List.filterMap_flatMap,word,specs]
    rfl
  rw [hWord]
  exact (congrArg (runLayer (specs.flatMap word) ψ) hy.symm).trans (hRun specs ψ hPlus y)

/-- The inverse basis action of the real private permutation on one
embedded bank. All wires outside the bank are left untouched. -/
noncomputable def permutedBankBasis {n m : ℕ} (e : Fin (n+1) ↪ Fin m) (π : Equiv.Perm (Fin n)) (x : Qubits m) : Qubits m :=
  Steane.replaceBits e x (Fin.lastCases (x (e (Fin.last n))) (fun i => x (e (π i).castSucc)))

private theorem permutedBankBasis_update_control {n m : ℕ} (e : Fin (n+1) ↪ Fin m)
    (π : Equiv.Perm (Fin n)) (x : Qubits m) (bit : Bool) :
    permutedBankBasis e π (Function.update x (e (Fin.last n)) bit) =
      Function.update (permutedBankBasis e π x) (e (Fin.last n)) bit := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    unfold permutedBankBasis
    rw [Steane.replaceBits_inside]
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last,Function.update_self,Function.update_self]
    | cast i =>
      rw [Fin.lastCases_castSucc,Function.update_of_ne (e.injective.ne (Fin.castSucc_lt_last _).ne),
        Function.update_of_ne (e.injective.ne (Fin.castSucc_lt_last _).ne),Steane.replaceBits_inside,Fin.lastCases_castSucc]
  · have hOff : j ≠ e (Fin.last n) := fun h => hj ⟨Fin.last n,h.symm⟩
    simp only [permutedBankBasis,Function.update_of_ne hOff,Steane.replaceBits_outside _ _ _ _ hj]

private theorem replaceBits_update {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n)
    (i : Fin n) (bit : Bool) : Steane.replaceBits e x (Function.update y i bit) =
      Function.update (Steane.replaceBits e x y) (e i) bit := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hj
    by_cases h : k = i
    · subst k; rw [Steane.replaceBits_inside,Function.update_self,Function.update_self]
    · rw [Steane.replaceBits_inside,Function.update_of_ne h,Function.update_of_ne (e.injective.ne h),Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hj,Function.update_of_ne (fun h => hj ⟨i,h.symm⟩),Steane.replaceBits_outside _ _ _ _ hj]

/-- An actual placed private permutation acts on its bank, even with
arbitrarily entangled data and a common control shared by many blocks. -/
theorem runEmbeddedFixedSecretPermutationSlots {n m : ℕ} (e : Fin (n+1) ↪ Fin m)
    (π : Equiv.Perm (Fin n)) (ψ : QState m) (hPlus : ∀ x bit, ψ (Function.update x (e (Fin.last n)) bit) = ψ x) :
    let placed := ((fixedSecretPermutationSlots π).filterMap id).map (Steane.embedInstr e)
    (∀ x, runLayer placed ψ x = ψ (permutedBankBasis e π x)) ∧
    (∀ x bit, runLayer placed ψ (Function.update x (e (Fin.last n)) bit) = runLayer placed ψ x) := by
  let instrs := (fixedSecretPermutationSlots π).filterMap id
  have hCore (x : Qubits m) : runLayer (instrs.map (Steane.embedInstr e)) ψ x = ψ (permutedBankBasis e π x) := by
    change runLayered (Steane.embedCircuit e [instrs]) ψ x = _
    rw [Steane.runEmbedded_apply]
    have hFiber (y : Qubits (n+1)) (bit : Bool) :
        ψ (Steane.replaceBits e x (Function.update y (Fin.last n) bit)) = ψ (Steane.replaceBits e x y) := by
      rw [replaceBits_update,hPlus]
    exact runFixedSecretPermutationSlots π (fun y => ψ (Steane.replaceBits e x y)) hFiber (x ∘ e)
  exact ⟨hCore,fun x bit => by rw [hCore,hCore,permutedBankBasis_update_control,hPlus]⟩

end QSampVerif
