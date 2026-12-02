import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.StackMachineComposition

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (A B : FinTM2)

private abbrev Stack := A.K ⊕ (B.K ⊕ Unit)
private abbrev Label := A.Λ ⊕ (B.Λ ⊕ Bool)
private abbrev State := (A.σ × B.σ) × Option Bool

private abbrev Alphabet : Stack A B → Type
  | .inl k => A.Γ k
  | .inr (.inl k) => B.Γ k
  | .inr (.inr _) => Bool

private abbrev Stacks := (k : Stack A B) → List (Alphabet A B k)
private abbrev Config := TM2.Cfg (Alphabet A B) (Label A B) (State A B)
private abbrev Cmd := TM2.Stmt (Alphabet A B) (Label A B) (State A B)

private def joined (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k)) (middle : List Bool) :
    Stacks A B
  | .inl k => S k
  | .inr (.inl k) => T k
  | .inr (.inr _) => middle

private theorem joined_update_left (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k))
    (middle : List Bool) (k : A.K) (v : List (A.Γ k)) :
    Function.update (joined A B S T middle) (.inl k) v =
      joined A B (Function.update S k v) T middle := by
  funext j
  cases j with
  | inr j => cases j <;> simp [joined]
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [joined]
    · rw [Function.update_of_ne (by exact Sum.inl_injective.ne h)]
      simp [joined, Function.update_of_ne h]

private theorem joined_update_right (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k))
    (middle : List Bool) (k : B.K) (v : List (B.Γ k)) :
    Function.update (joined A B S T middle) (.inr (.inl k)) v =
      joined A B S (Function.update T k v) middle := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    cases j with
    | inr j => rfl
    | inl j =>
      by_cases h : j = k
      · subst j
        simp [joined]
      · rw [Function.update_of_ne (by exact Sum.inr_injective.ne (Sum.inl_injective.ne h))]
        simp [joined, Function.update_of_ne h]

private theorem joined_update_middle (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k))
    (middle v : List Bool) :
    Function.update (joined A B S T middle) (.inr (.inr ())) v = joined A B S T v := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    cases j with
    | inl j => rfl
    | inr j =>
      cases j
      simp [joined]

private def liftLeft : A.Stmt → Cmd A B
  | .push k f q => .push (.inl k) (fun s => f s.1.1) (liftLeft q)
  | .peek k f q => .peek (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (liftLeft q)
  | .pop k f q => .pop (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (liftLeft q)
  | .load f q => .load (fun s => ((f s.1.1, s.1.2), s.2)) (liftLeft q)
  | .branch f q r => .branch (fun s => f s.1.1) (liftLeft q) (liftLeft r)
  | .goto f => .goto (fun s => .inl (f s.1.1))
  | .halt => .goto (fun _ => .inr (.inr false))

private def liftRight : B.Stmt → Cmd A B
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.1.2) (liftRight q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (liftRight q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (liftRight q)
  | .load f q => .load (fun s => ((s.1.1, f s.1.2), s.2)) (liftRight q)
  | .branch f q r => .branch (fun s => f s.1.2) (liftRight q) (liftRight r)
  | .goto f => .goto (fun s => .inr (.inl (f s.1.2)))
  | .halt => .halt

private def leftConfig (c : A.Cfg) : Config A B :=
  ⟨some (c.l.elim (.inr (.inr false)) Sum.inl), ((c.var, B.initialState), none),
    joined A B c.stk (fun _ => []) []⟩

private def rightConfig (c : B.Cfg) : Config A B :=
  ⟨c.l.map (fun l => .inr (.inl l)), ((A.initialState, c.var), none),
    joined A B (fun _ => []) c.stk []⟩

private theorem stepAux_left (q : A.Stmt) (s : A.σ) (S : ∀ k, List (A.Γ k)) :
    stepAux (liftLeft A B q) ((s, B.initialState), none) (joined A B S (fun _ => []) []) =
      leftConfig A B (stepAux q s S) := by
  induction q generalizing s S with
  | push k f q ih =>
    rw [liftLeft, stepAux, joined_update_left]
    exact ih s (Function.update S k (f s :: S k))
  | peek k f q ih => exact ih (f s (S k).head?) S
  | pop k f q ih =>
    rw [liftLeft, stepAux, joined_update_left]
    exact ih (f s (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => exact ih (f s) S
  | branch f q r ihQ ihR =>
    cases h : f s <;> simp [liftLeft, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

private theorem stepAux_right (q : B.Stmt) (s : B.σ) (T : ∀ k, List (B.Γ k)) :
    stepAux (liftRight A B q) ((A.initialState, s), none) (joined A B (fun _ => []) T []) =
      rightConfig A B (stepAux q s T) := by
  induction q generalizing s T with
  | push k f q ih =>
    rw [liftRight, stepAux, joined_update_right]
    exact ih s (Function.update T k (f s :: T k))
  | peek k f q ih => exact ih (f s (T k).head?) T
  | pop k f q ih =>
    rw [liftRight, stepAux, joined_update_right]
    exact ih (f s (T k).head?) (Function.update T k (T k).tail)
  | load f q ih => exact ih (f s) T
  | branch f q r ihQ ihR =>
    cases h : f s <;> simp [liftRight, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

private theorem simulate_iter {X Y : Type} {f : X → Option X} {g : Y → Option Y}
    (lift : X → Y) (hLift : ∀ x x', f x = some x' → g (lift x) = some (lift x'))
    (steps : ℕ) (x x' : X) (hRun : (flip bind f)^[steps] (some x) = some x') :
    (flip bind g)^[steps] (some (lift x)) = some (lift x') := by
  induction steps generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id, Option.some.injEq] at hRun
    subst x'
    rfl
  | succ n ih =>
    rw [E261Clock.iter_some] at hRun ⊢
    cases hStep : f x with
    | none =>
      rw [hStep, E261Clock.iter_none] at hRun
      cases hRun
    | some y =>
      rw [hLift x y hStep]
      exact ih y (hStep ▸ hRun)

private def simulate {X Y : Type} {f : X → Option X} {g : Y → Option Y}
    (lift : X → Y) (hLift : ∀ x x', f x = some x' → g (lift x) = some (lift x'))
    {x x' : X} {cap : ℕ} (hRun : EvalsToInTime f x (some x') cap) :
    EvalsToInTime g (lift x) (some (lift x')) cap where
  steps := hRun.steps
  evals_in_steps := simulate_iter lift hLift _ _ _ hRun.evals_in_steps
  steps_le_m := hRun.steps_le_m

private def singleStep {X : Type} {f : X → Option X} {a b : X} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

private def appendRun {X : Type} {f : X → Option X} {a b c : X} {u v : ℕ}
    (r₁ : EvalsToInTime f a (some b) u) (r₂ : EvalsToInTime f b (some c) v) :
    EvalsToInTime f a (some c) (u + v) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ r₁ r₂

section Move

variable {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}

private abbrev MoveStmt := TM2.Stmt Γ Λ (σ × Option Bool)

private def moveCmd (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst)
    (again done : Λ) : MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ) :=
  .pop src (fun s b => (s.1, b.map toBit))
    (.branch (fun s => s.2.isSome)
      (.push dst (fun s => fromBit (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => again)))
      (.goto fun _ => done))

private def moveCfg (label : Λ) (v : σ) (data : ∀ k, List (Γ k)) :
    TM2.Cfg Γ Λ (σ × Option Bool) := ⟨some label, (v, none), data⟩

private theorem move_step (program : Λ → MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ))
    (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst) (again done : Λ)
    (hProg : program again = moveCmd src dst toBit fromBit again done) (hNe : dst ≠ src)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.step program (moveCfg again v S) =
      some (match S src with
        | [] => moveCfg done v S
        | x :: xs => moveCfg again v (Function.update (Function.update S src xs) dst
            (fromBit (toBit x) :: S dst))) := by
  change some (stepAux (program again) (v, none) S) = _
  rw [hProg]
  cases h : S src with
  | nil =>
    have hUpdate : Function.update S src [] = S := by rw [← h, Function.update_eq_self]
    simp [moveCmd, h, hUpdate, moveCfg]
  | cons x xs => simp [moveCmd, h, Function.update_of_ne hNe, moveCfg]

private def moveRunAux (program : Λ → MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ))
    (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst) (again done : Λ)
    (hProg : program again = moveCmd src dst toBit fromBit again done) (hNe : dst ≠ src)
    (v : σ) (xs : List (Γ src)) (S : ∀ k, List (Γ k)) (hS : S src = xs) :
    EvalsToInTime (TM2.step program) (moveCfg again v S)
      (some (moveCfg done v (Function.update (Function.update S src []) dst
        ((xs.map (fromBit ∘ toBit)).reverse ++ S dst)))) (xs.length + 1) := by
  induction xs generalizing S with
  | nil =>
    apply singleStep
    rw [move_step program src dst toBit fromBit again done hProg hNe, hS]
    have hUpdate : Function.update S src [] = S := by rw [← hS, Function.update_eq_self]
    simp [hUpdate, Function.update_eq_self]
  | cons x xs ih =>
    let bit := fromBit (toBit x)
    let S' := Function.update (Function.update S src xs) dst (bit :: S dst)
    have hSrc : S' src = xs := by
      simp [S', Function.update_of_ne hNe.symm]
    have hDst : S' dst = bit :: S dst := by simp [S']
    have hStep : TM2.step program (moveCfg again v S) = some (moveCfg again v S') := by
      rw [move_step program src dst toBit fromBit again done hProg hNe, hS]
    have hTail := ih S' hSrc
    have hClear : Function.update S' src [] =
        Function.update (Function.update S src []) dst (bit :: S dst) := by
      dsimp only [S']
      rw [Function.update_comm hNe, Function.update_idem]
    rw [hClear, hDst, Function.update_idem] at hTail
    have hRun := appendRun (singleStep hStep) hTail
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Function.comp_apply, bit, List.length_cons, Nat.add_comm 1] using hRun

private def moveRun (program : Λ → MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ))
    (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst) (again done : Λ)
    (hProg : program again = moveCmd src dst toBit fromBit again done) (hNe : dst ≠ src)
    (v : σ) (S : ∀ k, List (Γ k)) :
    EvalsToInTime (TM2.step program) (moveCfg again v S)
      (some (moveCfg done v (Function.update (Function.update S src []) dst
        (((S src).map (fromBit ∘ toBit)).reverse ++ S dst)))) ((S src).length + 1) :=
  moveRunAux program src dst toBit fromBit again done hProg hNe v (S src) S rfl

end Move

variable (out : A.Γ A.k₁ ≃ Bool) (inp : B.Γ B.k₀ ≃ Bool)

private def program : Label A B → Cmd A B
  | .inl l => liftLeft A B (A.m l)
  | .inr (.inl l) => liftRight A B (B.m l)
  | .inr (.inr false) => moveCmd (.inl A.k₁) (.inr (.inr ())) out id
      (.inr (.inr false)) (.inr (.inr true))
  | .inr (.inr true) => moveCmd (.inr (.inr ())) (.inr (.inl B.k₀)) id inp.symm
      (.inr (.inr true)) (.inr (.inl B.main))

private theorem step_left (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (program A B out inp) (leftConfig A B c) = some (leftConfig A B c') := by
  rcases c with ⟨(_ | l), s, S⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s S) = _ at hc
    obtain rfl := Option.some.inj hc
    change some (stepAux (liftLeft A B (A.m l)) ((s, B.initialState), none)
      (joined A B S (fun _ => []) [])) = _
    exact congrArg some (stepAux_left A B (A.m l) s S)

private theorem step_right (c c' : B.Cfg) (hc : B.step c = some c') :
    TM2.step (program A B out inp) (rightConfig A B c) = some (rightConfig A B c') := by
  rcases c with ⟨(_ | l), s, S⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (B.m l) s S) = _ at hc
    obtain rfl := Option.some.inj hc
    change some (stepAux (liftRight A B (B.m l)) ((A.initialState, s), none)
      (joined A B (fun _ => []) S [])) = _
    exact congrArg some (stepAux_right A B (B.m l) s S)

private theorem init_stacks (m : FinTM2) (word : List (m.Γ m.k₀)) :
    (initList m word).stk = Function.update (fun _ => []) m.k₀ word := by
  funext k
  by_cases h : k = m.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

private theorem halt_stacks (m : FinTM2) (word : List (m.Γ m.k₁)) :
    (haltList m word).stk = Function.update (fun _ => []) m.k₁ word := by
  funext k
  by_cases h : k = m.k₁
  · subst k
    simp [haltList]
  · simp [haltList, h]

private def between (bits : Str) :
    EvalsToInTime (TM2.step (program A B out inp))
      (leftConfig A B (haltList A (bits.map out.symm)))
      (some (rightConfig A B (initList B (bits.map inp.symm)))) (2 * (bits.length + 1)) := by
  let L : ∀ k, List (A.Γ k) := fun _ => []
  let R : ∀ k, List (B.Γ k) := fun _ => []
  let L' := Function.update L A.k₁ (bits.map out.symm)
  let S := joined A B L' R []
  let T := joined A B L R bits.reverse
  let v := (A.initialState, B.initialState)
  let tmp : Stack A B := .inr (.inr ())
  let src : Stack A B := .inl A.k₁
  let dst : Stack A B := .inr (.inl B.k₀)
  let start : Label A B := .inr (.inr false)
  let next : Label A B := .inr (.inr true)
  let done : Label A B := .inr (.inl B.main)
  have hF := moveRun (program A B out inp) src tmp out id start next rfl
    (by simp [tmp, src]) v S
  have hSrc : S src = bits.map out.symm := by
    change L' A.k₁ = _
    rw [show L' = Function.update L A.k₁ (bits.map out.symm) from rfl, Function.update_self]
  have hTmp : S tmp = [] := rfl
  rw [hSrc, hTmp, List.append_nil, List.length_map] at hF
  have hRecode : (List.map (id ∘ ⇑out) (List.map (⇑out.symm) bits)) = bits := by
    simp [List.map_map, Function.comp_def]
  rw [hRecode] at hF
  have hStore : Function.update (Function.update S src []) tmp bits.reverse = T := by
    dsimp only [S, src, tmp, T, L']
    rw [joined_update_left, joined_update_middle, Function.update_idem]
    have hClear : Function.update L A.k₁ [] = L := Function.update_eq_self A.k₁ L
    rw [hClear]
  rw [hStore] at hF
  have hS := moveRun (program A B out inp) tmp dst id inp.symm next done rfl
    (by simp [tmp, dst]) v T
  have hTmp' : T tmp = bits.reverse := rfl
  have hDst : T dst = [] := rfl
  rw [hTmp', hDst, List.append_nil, List.length_reverse, List.map_reverse, List.reverse_reverse] at hS
  have hMap : ⇑inp.symm ∘ id = ⇑inp.symm := rfl
  rw [hMap] at hS
  have hTransfer : Function.update (Function.update T tmp []) dst (bits.map inp.symm) =
      joined A B L (Function.update R B.k₀ (bits.map inp.symm)) [] := by
    simp only [T, tmp, dst, joined_update_middle, joined_update_right]
  rw [hTransfer] at hS
  have hStart : leftConfig A B (haltList A (bits.map out.symm)) = moveCfg start v S := by
    unfold leftConfig
    rw [halt_stacks]
    rfl
  have hEnd : rightConfig A B (initList B (bits.map inp.symm)) =
      moveCfg done v (joined A B L (Function.update R B.k₀ (bits.map inp.symm)) []) := by
    unfold rightConfig
    rw [init_stacks]
    rfl
  rw [hStart, hEnd, two_mul]
  exact appendRun hF hS

private def composedMachine : FinTM2 where
  K := Stack A B
  k₀ := .inl A.k₀
  k₁ := .inr (.inl B.k₁)
  Γ := Alphabet A B
  Λ := Label A B
  main := .inl A.main
  σ := State A B
  initialState := ((A.initialState, B.initialState), none)
  m := program A B out inp

private theorem joined_empty :
    joined A B (fun _ => []) (fun _ => []) [] = (fun _ => []) := by
  funext k
  rcases k with k | k | k <;> rfl

private theorem init_composed (bits : List (A.Γ A.k₀)) :
    initList (composedMachine A B out inp) bits = leftConfig A B (initList A bits) := by
  change (⟨some (.inl A.main), ((A.initialState, B.initialState), none),
      (initList (composedMachine A B out inp) bits).stk⟩ : Config A B) =
    ⟨some (.inl A.main), ((A.initialState, B.initialState), none),
      joined A B (initList A bits).stk (fun _ => []) []⟩
  congr 1
  calc
    _ = Function.update (fun k : Stack A B => ([] : List (Alphabet A B k))) (.inl A.k₀) bits :=
      init_stacks (composedMachine A B out inp) bits
    _ = joined A B (initList A bits).stk (fun _ => []) [] := by
      rw [init_stacks, ← joined_update_left, joined_empty]

private theorem halt_composed (bits : List (B.Γ B.k₁)) :
    haltList (composedMachine A B out inp) bits = rightConfig A B (haltList B bits) := by
  change (⟨none, ((A.initialState, B.initialState), none),
      (haltList (composedMachine A B out inp) bits).stk⟩ : Config A B) =
    ⟨none, ((A.initialState, B.initialState), none),
      joined A B (fun _ => []) (haltList B bits).stk []⟩
  congr 1
  calc
    _ = Function.update (fun k : Stack A B => ([] : List (Alphabet A B k))) (.inr (.inl B.k₁)) bits :=
      halt_stacks (composedMachine A B out inp) bits
    _ = joined A B (fun _ => []) (haltList B bits).stk [] := by
      rw [halt_stacks, ← joined_update_right, joined_empty]

private theorem total_updated_empty (m : FinTM2) (k : m.K) (bits : List (m.Γ k)) :
    E261Clock.tot (Function.update (fun j => ([] : List (m.Γ j))) k bits) = bits.length := by
  have h := E261Clock.tot_update (fun j => ([] : List (m.Γ j))) k bits
  have hEmpty : E261Clock.tot (fun j => ([] : List (m.Γ j))) = 0 := by simp [E261Clock.tot]
  simpa only [hEmpty, List.length_nil, Nat.add_zero, Nat.zero_add] using h

private theorem output_length_bound (m : FinTM2) (initial : List (m.Γ m.k₀))
    (final : List (m.Γ m.k₁)) (t : ℕ)
    (run : EvalsToInTime m.step (initList m initial) (some (haltList m final)) t) :
    final.length ≤ initial.length + E261Clock.pushMax m.m * t := by
  have h := E261Clock.tot_iter m.m run.steps _ _ run.evals_in_steps
  rw [init_stacks, halt_stacks, total_updated_empty, total_updated_empty] at h
  rw [Nat.mul_comm]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ run.steps_le_m) _)

private theorem eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- A concrete witness for sequential composition of two binary string machines.
The intermediate string uses the first machine's output alphabet equivalence and
the second machine's input alphabet equivalence. -/
noncomputable def computation {f g : Str → Str}
    (hF : TM2ComputableInPolyTime (id : Str → Str) id f)
    (hG : TM2ComputableInPolyTime (id : Str → Str) id g) :
    TM2ComputableInPolyTime (id : Str → Str) id (g ∘ f) := by
  let M := hF.tm
  let N := hG.tm
  let out := hF.outputAlphabet
  let inp := hG.inputAlphabet
  let middleLength := Polynomial.X + Polynomial.C (E261Clock.pushMax M.m) * hF.time
  refine {
    tm := composedMachine M N out inp
    inputAlphabet := hF.inputAlphabet
    outputAlphabet := hG.outputAlphabet
    time := hF.time + 2 * (middleLength + 1) + hG.time.comp middleLength
    outputsFun := ?_
  }
  intro w
  let inner := f w
  let y := (g ∘ f) w
  let I := w.map hF.inputAlphabet.symm
  let O := y.map hG.outputAlphabet.symm
  have h₁ : EvalsToInTime M.step (initList M I) (some (haltList M (inner.map out.symm)))
      (hF.time.eval w.length) := hF.outputsFun w
  have h₂ : EvalsToInTime N.step (initList N (inner.map inp.symm)) (some (haltList N O))
      (hG.time.eval inner.length) := hG.outputsFun inner
  have hFirst := simulate (leftConfig M N) (step_left M N out inp) h₁
  have hTransfer := between M N out inp inner
  have hLast := simulate (rightConfig M N) (step_right M N out inp) h₂
  have hOut := appendRun (appendRun hFirst hTransfer) hLast
  have hLength : inner.length ≤ middleLength.eval w.length := by
    have hBound := output_length_bound M I (inner.map out.symm) _ h₁
    simpa [I, middleLength] using hBound
  have hLastTime := eval_monotone hG.time hLength
  change hG.time.eval inner.length ≤ hG.time.eval (middleLength.eval w.length) at hLastTime
  change EvalsToInTime (TM2.step (program M N out inp)) (initList (composedMachine M N out inp) I)
    (some (haltList (composedMachine M N out inp) O)) _
  rw [init_composed, halt_composed]
  refine ⟨hOut.toEvalsTo, hOut.steps_le_m.trans ?_⟩
  simp only [id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_comp]
  omega

end QSampVerif.StackMachineComposition

namespace QAlgorithms.Complexity

open Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- Polynomial-time binary string functions are closed under sequential composition. -/
theorem PolyTimeComputable.comp {f g : Str → Str} (hG : PolyTimeComputable g)
    (hF : PolyTimeComputable f) : PolyTimeComputable (g ∘ f) := by
  obtain ⟨F⟩ := hF
  obtain ⟨G⟩ := hG
  exact ⟨QSampVerif.StackMachineComposition.computation F G⟩

/-- The binary output of a finite-stack computation is bounded by its input size
and the maximum number of symbols written in all scheduled steps. -/
theorem PolyTimeComputable.output_length_polynomial {f : Str → Str} (hF : PolyTimeComputable f) :
    ∃ p : Polynomial ℕ, ∀ w, (f w).length ≤ p.eval w.length := by
  obtain ⟨F⟩ := hF
  refine ⟨Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * F.time, fun w => ?_⟩
  have h := QSampVerif.StackMachineComposition.output_length_bound F.tm
    (w.map F.inputAlphabet.symm) ((f w).map F.outputAlphabet.symm) _ (F.outputsFun w)
  simpa using h

end QAlgorithms.Complexity
