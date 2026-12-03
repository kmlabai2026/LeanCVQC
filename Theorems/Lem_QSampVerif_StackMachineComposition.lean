import Definitions.Def_QSampVerif_tup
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

namespace Parallel

private inductive Stage where
  | reverseInput | splitInput | frameLeft | frameRight | output
  deriving DecidableEq

private instance : Fintype Stage where
  elems := {.reverseInput, .splitInput, .frameLeft, .frameRight, .output}
  complete k := by cases k <;> decide

private abbrev PLabel := A.Λ ⊕ (B.Λ ⊕ Stage)
private abbrev PConfig := TM2.Cfg (Alphabet A B) (PLabel A B) (State A B)
private abbrev PCmd := TM2.Stmt (Alphabet A B) (PLabel A B) (State A B)

private abbrev temp : Stack A B := .inr (.inr ())
private def stage (s : Stage) : PLabel A B := .inr (.inr s)
private def first (s : A.Λ) : PLabel A B := .inl s
private def second (s : B.Λ) : PLabel A B := .inr (.inl s)

private def liftF : A.Stmt → PCmd A B
  | .push k f q => .push (.inl k) (fun s => f s.1.1) (liftF q)
  | .peek k f q => .peek (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (liftF q)
  | .pop k f q => .pop (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (liftF q)
  | .load f q => .load (fun s => ((f s.1.1, s.1.2), s.2)) (liftF q)
  | .branch f q r => .branch (fun s => f s.1.1) (liftF q) (liftF r)
  | .goto f => .goto (fun s => first A B (f s.1.1))
  | .halt => .goto (fun _ => second A B B.main)

private def liftG : B.Stmt → PCmd A B
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.1.2) (liftG q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (liftG q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (liftG q)
  | .load f q => .load (fun s => ((s.1.1, f s.1.2), s.2)) (liftG q)
  | .branch f q r => .branch (fun s => f s.1.2) (liftG q) (liftG r)
  | .goto f => .goto (fun s => second A B (f s.1.2))
  | .halt => .goto (fun _ => stage A B .frameLeft)

private def fConfig (T : ∀ k, List (B.Γ k)) (c : A.Cfg) : PConfig A B :=
  ⟨some (c.l.elim (second A B B.main) (first A B)), ((c.var, B.initialState), none),
    joined A B c.stk T []⟩

private def gConfig (S : ∀ k, List (A.Γ k)) (c : B.Cfg) : PConfig A B :=
  ⟨some (c.l.elim (stage A B .frameLeft) (second A B)), ((A.initialState, c.var), none),
    joined A B S c.stk []⟩

private theorem stepAux_f (q : A.Stmt) (s : A.σ) (S : ∀ k, List (A.Γ k))
    (T : ∀ k, List (B.Γ k)) :
    stepAux (liftF A B q) ((s, B.initialState), none) (joined A B S T []) =
      fConfig A B T (stepAux q s S) := by
  induction q generalizing s S with
  | push k f q ih =>
    rw [liftF, stepAux, joined_update_left]
    exact ih s (Function.update S k (f s :: S k))
  | peek k f q ih => exact ih (f s (S k).head?) S
  | pop k f q ih =>
    rw [liftF, stepAux, joined_update_left]
    exact ih (f s (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => exact ih (f s) S
  | branch f q r ihQ ihR => cases h : f s <;> simp [liftF, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

private theorem stepAux_g (q : B.Stmt) (s : B.σ) (S : ∀ k, List (A.Γ k))
    (T : ∀ k, List (B.Γ k)) :
    stepAux (liftG A B q) ((A.initialState, s), none) (joined A B S T []) =
      gConfig A B S (stepAux q s T) := by
  induction q generalizing s T with
  | push k f q ih =>
    rw [liftG, stepAux, joined_update_right]
    exact ih s (Function.update T k (f s :: T k))
  | peek k f q ih => exact ih (f s (T k).head?) T
  | pop k f q ih =>
    rw [liftG, stepAux, joined_update_right]
    exact ih (f s (T k).head?) (Function.update T k (T k).tail)
  | load f q ih => exact ih (f s) T
  | branch f q r ihQ ihR => cases h : f s <;> simp [liftG, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

variable (aIn : A.Γ A.k₀ ≃ Bool) (bIn : B.Γ B.k₀ ≃ Bool)
variable (aOut : A.Γ A.k₁ ≃ Bool) (bOut : B.Γ B.k₁ ≃ Bool)

private def splitCmd : PCmd A B :=
  .pop (temp A B) (fun s b => (s.1, b))
    (.branch (fun s => s.2.isSome)
      (.push (.inl A.k₀) (fun s => aIn.symm (s.2.getD false))
        (.push (.inr (.inl B.k₀)) (fun s => bIn.symm (s.2.getD false))
          (.load (fun s => (s.1, none)) (.goto fun _ => stage A B .splitInput))))
      (.goto fun _ => first A B A.main))

private def frameCmd (src : Stack A B) (readBit : Alphabet A B src → Bool)
    (again done : Stage) : PCmd A B :=
  .pop src (fun s b => (s.1, b.map readBit))
    (.branch (fun s => s.2.isSome)
      (.push (temp A B) (fun _ => true)
        (.push (temp A B) (fun s => s.2.getD false)
          (.load (fun s => (s.1, none)) (.goto fun _ => stage A B again))))
      (.push (temp A B) (fun _ => false) (.goto fun _ => stage A B done)))

private def program : PLabel A B → PCmd A B
  | .inl l => liftF A B (A.m l)
  | .inr (.inl l) => liftG A B (B.m l)
  | .inr (.inr .reverseInput) => moveCmd (.inl A.k₀) (temp A B) aIn id
      (stage A B .reverseInput) (stage A B .splitInput)
  | .inr (.inr .splitInput) => splitCmd A B aIn bIn
  | .inr (.inr .frameLeft) => frameCmd A B (.inl A.k₁) aOut .frameLeft .frameRight
  | .inr (.inr .frameRight) => frameCmd A B (.inr (.inl B.k₁)) bOut .frameRight .output
  | .inr (.inr .output) => .pop (temp A B) (fun s b => (s.1, b))
      (.branch (fun s => s.2.isSome)
        (.push (.inr (.inl B.k₁)) (fun s => bOut.symm (s.2.getD false))
          (.load (fun s => (s.1, none)) (.goto fun _ => stage A B .output))) .halt)

private abbrev PRun (a b : PConfig A B) (n : ℕ) :=
  EvalsToInTime (TM2.step (program A B aIn bIn aOut bOut)) a (some b) n

private def reset := (A.initialState, B.initialState)

private theorem step_f (T : ∀ k, List (B.Γ k)) (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (program A B aIn bIn aOut bOut) (fConfig A B T c) = some (fConfig A B T c') := by
  rcases c with ⟨(_ | l), s, S⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s S) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (stepAux_f A B (A.m l) s S T)

private theorem step_g (S : ∀ k, List (A.Γ k)) (c c' : B.Cfg) (hc : B.step c = some c') :
    TM2.step (program A B aIn bIn aOut bOut) (gConfig A B S c) = some (gConfig A B S c') := by
  rcases c with ⟨(_ | l), s, T⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (B.m l) s T) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (stepAux_g A B (B.m l) s S T)

private def splitRun (xs : Str) (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k)) :
    PRun A B aIn bIn aOut bOut
      (moveCfg (stage A B .splitInput) (reset A B) (joined A B S T xs))
      (moveCfg (first A B A.main) (reset A B) (joined A B
        (Function.update S A.k₀ ((xs.map aIn.symm).reverse ++ S A.k₀))
        (Function.update T B.k₀ ((xs.map bIn.symm).reverse ++ T B.k₀)) [])) (xs.length + 1) := by
  induction xs generalizing S T with
  | nil =>
    apply singleStep
    change some (stepAux (splitCmd A B aIn bIn) _ _) = _
    simp [splitCmd, temp, joined_update_middle, joined, Function.update_eq_self, moveCfg]
  | cons bit xs ih =>
    let S' := Function.update S A.k₀ (aIn.symm bit :: S A.k₀)
    let T' := Function.update T B.k₀ (bIn.symm bit :: T B.k₀)
    have h : PRun A B aIn bIn aOut bOut
        (moveCfg (stage A B .splitInput) (reset A B) (joined A B S T (bit :: xs)))
        (moveCfg (stage A B .splitInput) (reset A B) (joined A B S' T' xs)) 1 := by
      apply singleStep
      change some (stepAux (splitCmd A B aIn bIn) _ _) = _
      simp [splitCmd, temp, joined_update_middle, joined_update_left, joined_update_right,
        joined, S', T', moveCfg]
    have hTail := ih S' T'
    have hRun := appendRun h hTail
    simpa [S', T', List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hRun

private def frameRun (src : Stack A B) (readBit : Alphabet A B src → Bool) (again done : Stage)
    (hProg : program A B aIn bIn aOut bOut (stage A B again) = frameCmd A B src readBit again done)
    (hNe : temp A B ≠ src) (xs : List (Alphabet A B src)) (S : Stacks A B) (hS : S src = xs) :
    PRun A B aIn bIn aOut bOut (moveCfg (stage A B again) (reset A B) S)
      (moveCfg (stage A B done) (reset A B) (Function.update (Function.update S src []) (temp A B)
        ((selfDelim (xs.map readBit)).reverse ++ S (temp A B)))) (xs.length + 1) := by
  induction xs generalizing S with
  | nil =>
    apply singleStep
    change some (stepAux (program A B aIn bIn aOut bOut (stage A B again)) _ _) = _
    rw [hProg]
    simp [frameCmd, stepAux, hS, selfDelim, moveCfg, Function.update_of_ne hNe]
  | cons x xs ih =>
    let tmp := temp A B
    let b := readBit x
    let U := Function.update (Function.update S src xs) tmp (b :: true :: S tmp)
    have hStep : PRun A B aIn bIn aOut bOut (moveCfg (stage A B again) (reset A B) S)
        (moveCfg (stage A B again) (reset A B) U) 1 := by
      apply singleStep
      change some (stepAux (program A B aIn bIn aOut bOut (stage A B again)) _ _) = _
      rw [hProg]
      simp [frameCmd, stepAux, U, tmp, b, hS, moveCfg, Function.update_of_ne hNe, Function.update_idem]
    have hSrc : U src = xs := by simp [U, tmp, Function.update_of_ne hNe.symm]
    have hTmp : U tmp = b :: true :: S tmp := Function.update_self tmp _ _
    have hTail := ih U hSrc
    have hErase : Function.update U src [] =
        Function.update (Function.update S src []) tmp (b :: true :: S tmp) := by
      dsimp only [U]
      rw [Function.update_comm hNe, Function.update_idem]
    rw [hErase, hTmp, Function.update_idem] at hTail
    have h := appendRun hStep hTail
    simpa [selfDelim, List.flatMap_cons, List.reverse_append, List.append_assoc, Nat.add_comm 1, b, tmp] using h

private def outputRun (xs : Str) (T : ∀ k, List (B.Γ k)) :
    PRun A B aIn bIn aOut bOut
      (moveCfg (stage A B .output) (reset A B) (joined A B (fun _ => []) T xs))
      ⟨none, (reset A B, none), joined A B (fun _ => [])
        (Function.update T B.k₁ ((xs.map bOut.symm).reverse ++ T B.k₁)) []⟩ (xs.length + 1) := by
  induction xs generalizing T with
  | nil =>
    apply singleStep
    change some (stepAux (program A B aIn bIn aOut bOut (stage A B .output)) _ _) = _
    simp [program, stage, temp, joined_update_middle, joined, Function.update_eq_self]
  | cons bit xs ih =>
    let T' := Function.update T B.k₁ (bOut.symm bit :: T B.k₁)
    have hStep : PRun A B aIn bIn aOut bOut
        (moveCfg (stage A B .output) (reset A B) (joined A B (fun _ => []) T (bit :: xs)))
        (moveCfg (stage A B .output) (reset A B) (joined A B (fun _ => []) T' xs)) 1 := by
      apply singleStep
      change some (stepAux (program A B aIn bIn aOut bOut (stage A B .output)) _ _) = _
      simp [program, stage, temp, joined_update_middle, joined_update_right, joined, moveCfg, T']
    have h := appendRun hStep (ih T')
    simpa [T', List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h

private def pairedMachine : FinTM2 where
  K := Stack A B
  k₀ := .inl A.k₀
  k₁ := .inr (.inl B.k₁)
  Γ := Alphabet A B
  Λ := PLabel A B
  main := stage A B .reverseInput
  σ := State A B
  initialState := (reset A B, none)
  m := program A B aIn bIn aOut bOut

private def inputRun (w : Str) :
    PRun A B aIn bIn aOut bOut (initList (pairedMachine A B aIn bIn aOut bOut) (w.map aIn.symm))
      (fConfig A B (initList B (w.map bIn.symm)).stk (initList A (w.map aIn.symm)))
      (2 * (w.length + 1)) := by
  let S := (initList A (w.map aIn.symm)).stk
  let T := (initList B (w.map bIn.symm)).stk
  let L : ∀ k, List (A.Γ k) := fun _ => []
  let R : ∀ k, List (B.Γ k) := fun _ => []
  have hStart : initList (pairedMachine A B aIn bIn aOut bOut) (w.map aIn.symm) =
      moveCfg (stage A B .reverseInput) (reset A B) (joined A B S R []) := by
    have hStores : (initList (pairedMachine A B aIn bIn aOut bOut) (w.map aIn.symm)).stk =
        joined A B S R [] := by
      rw [init_stacks]
      change Function.update (fun k : Stack A B => ([] : List (Alphabet A B k))) (.inl A.k₀) (w.map aIn.symm) = _
      rw [show S = Function.update L A.k₀ (w.map aIn.symm) from init_stacks ..,
        ← joined_update_left, joined_empty]
    simp only [initList, pairedMachine] at hStores ⊢
    rw [moveCfg, hStores]
  let src : Stack A B := .inl A.k₀
  let tmp : Stack A B := .inr (.inr ())
  have hRev := moveRun (program A B aIn bIn aOut bOut) src tmp aIn id
    (stage A B .reverseInput) (stage A B .splitInput) rfl (by simp [src, tmp])
    (reset A B) (joined A B S R [])
  have hSrc : joined A B S R [] src = w.map aIn.symm := by
    change S A.k₀ = _
    rw [show S = Function.update L A.k₀ (w.map aIn.symm) from init_stacks .., Function.update_self]
  have hTmp : joined A B S R [] tmp = [] := rfl
  rw [hSrc, hTmp, List.length_map, List.append_nil] at hRev
  have hBits : (w.map aIn.symm).map (id ∘ aIn) = w := by simp [List.map_map, Function.comp_def]
  dsimp only [src, tmp] at hRev
  rw [hBits] at hRev
  have hReverse : Function.update (Function.update (joined A B S R []) src []) tmp w.reverse =
      joined A B L R w.reverse := by
    rw [show S = Function.update L A.k₀ (w.map aIn.symm) from init_stacks ..]
    simp only [src, tmp, joined_update_left, joined_update_middle, Function.update_idem]
    rw [Function.update_eq_self]
  rw [hReverse] at hRev
  have hSplit := splitRun A B aIn bIn aOut bOut w.reverse L R
  simp only [List.length_reverse, List.map_reverse, List.reverse_reverse, L, R, List.append_nil] at hSplit
  have hEnd : fConfig A B (initList B (w.map bIn.symm)).stk (initList A (w.map aIn.symm)) =
      moveCfg (first A B A.main) (reset A B) (joined A B
        (Function.update L A.k₀ (w.map aIn.symm)) (Function.update R B.k₀ (w.map bIn.symm)) []) := by
    unfold fConfig
    rw [init_stacks, init_stacks]
    rfl
  rw [hStart, hEnd, two_mul]
  exact appendRun hRev hSplit

private def outputFinish (left right : Str) :
    PRun A B aIn bIn aOut bOut
      (gConfig A B (haltList A (left.map aOut.symm)).stk (haltList B (right.map bOut.symm)))
      (haltList (pairedMachine A B aIn bIn aOut bOut) ((tup [left, right]).map bOut.symm))
      (3 * (left.length + right.length) + 5) := by
  let L : ∀ k, List (A.Γ k) := fun _ => []
  let R : ∀ k, List (B.Γ k) := fun _ => []
  let S := (haltList A (left.map aOut.symm)).stk
  let T := (haltList B (right.map bOut.symm)).stk
  let fleft := selfDelim left
  let fright := selfDelim right
  let ls : Stack A B := .inl A.k₁
  let rs : Stack A B := .inr (.inl B.k₁)
  have hL : joined A B S T [] ls = left.map aOut.symm := by
    change S A.k₁ = _
    rw [show S = Function.update L A.k₁ (left.map aOut.symm) from halt_stacks .., Function.update_self]
  have hR : joined A B L T fleft.reverse rs = right.map bOut.symm := by
    change T B.k₁ = _
    rw [show T = Function.update R B.k₁ (right.map bOut.symm) from halt_stacks .., Function.update_self]
  have hFirst := frameRun A B aIn bIn aOut bOut ls aOut .frameLeft .frameRight rfl
    (by simp [ls, temp]) (left.map aOut.symm) (joined A B S T []) hL
  have hSecond := frameRun A B aIn bIn aOut bOut rs bOut .frameRight .output rfl
    (by simp [rs, temp]) (right.map bOut.symm) (joined A B L T fleft.reverse) hR
  have hLeftBits : (left.map aOut.symm).map aOut = left := by simp [List.map_map, Function.comp_def]
  have hRightBits : (right.map bOut.symm).map bOut = right := by simp [List.map_map, Function.comp_def]
  have hClearL : Function.update (joined A B S T []) ls [] = joined A B L T [] := by
    rw [show S = Function.update L A.k₁ (left.map aOut.symm) from halt_stacks ..]
    simp only [ls, joined_update_left, Function.update_idem]
    rw [Function.update_eq_self]
  have hClearR : Function.update (joined A B L T fleft.reverse) rs [] =
      joined A B L R fleft.reverse := by
    rw [show T = Function.update R B.k₁ (right.map bOut.symm) from halt_stacks ..]
    simp only [rs, joined_update_right, Function.update_idem]
    rw [Function.update_eq_self]
  rw [hLeftBits, hClearL, List.length_map] at hFirst
  rw [hRightBits, hClearR, List.length_map] at hSecond
  have hTmpL : joined A B S T [] (temp A B) = [] := rfl
  have hTmpR : joined A B L T fleft.reverse (temp A B) = fleft.reverse := rfl
  rw [hTmpL, List.append_nil] at hFirst
  rw [hTmpR] at hSecond
  simp only [temp, joined_update_middle] at hFirst hSecond
  have hFinish := outputRun A B aIn bIn aOut bOut (fright.reverse ++ fleft.reverse) R
  have hEnd : haltList (pairedMachine A B aIn bIn aOut bOut) ((tup [left, right]).map bOut.symm) =
      ⟨none, (reset A B, none), joined A B L
        (Function.update R B.k₁ ((tup [left, right]).map bOut.symm)) []⟩ := by
    have hStores : (haltList (pairedMachine A B aIn bIn aOut bOut)
        ((tup [left, right]).map bOut.symm)).stk =
        joined A B L (Function.update R B.k₁ ((tup [left, right]).map bOut.symm)) [] := by
      calc
        _ = Function.update (fun k : Stack A B => ([] : List (Alphabet A B k)))
              (.inr (.inl B.k₁)) ((tup [left, right]).map bOut.symm) :=
          halt_stacks (pairedMachine A B aIn bIn aOut bOut) _
        _ = _ := by rw [← joined_update_right, joined_empty]
    simp only [haltList, pairedMachine] at hStores ⊢
    rw [hStores]
  have hFinal := appendRun (appendRun hFirst hSecond) hFinish
  have hLength (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [selfDelim, List.flatMap_cons] at ih ⊢; omega
  have hTime : left.length + 1 + (right.length + 1) +
      ((fright.reverse ++ fleft.reverse).length + 1) = 3 * (left.length + right.length) + 5 := by
    simp only [List.length_append, List.length_reverse, fleft, fright, hLength]
    omega
  have hBytes : ((List.map bOut.symm (fright.reverse ++ fleft.reverse)).reverse ++ R B.k₁) =
      (tup [left, right]).map bOut.symm := by
    simp only [R, fleft, fright, tup, List.flatMap_cons, List.flatMap_nil, List.map_append,
      List.map_reverse, List.reverse_append, List.reverse_reverse, List.append_nil]
  rw [hBytes] at hFinal
  rw [hEnd, ← hTime]
  exact hFinal

/-- Pair two binary string computations on the same input. The output uses the
published self-delimiting encoding of a two-field tuple. -/
noncomputable def computation {f g : Str → Str}
    (hF : TM2ComputableInPolyTime (id : Str → Str) id f)
    (hG : TM2ComputableInPolyTime (id : Str → Str) id g) :
    TM2ComputableInPolyTime (id : Str → Str) id (fun w => tup [f w, g w]) := by
  let A := hF.tm
  let B := hG.tm
  let aIn := hF.inputAlphabet
  let bIn := hG.inputAlphabet
  let aOut := hF.outputAlphabet
  let bOut := hG.outputAlphabet
  let lBound := Polynomial.X + Polynomial.C (E261Clock.pushMax A.m) * hF.time
  let rBound := Polynomial.X + Polynomial.C (E261Clock.pushMax B.m) * hG.time
  refine {
    tm := pairedMachine A B aIn bIn aOut bOut
    inputAlphabet := aIn
    outputAlphabet := bOut
    time := 2 * (Polynomial.X + 1) + hF.time + hG.time + (3 * (lBound + rBound) + 5)
    outputsFun := ?_
  }
  intro w
  let initA := w.map aIn.symm
  let initB := w.map bIn.symm
  let finalA := (f w).map aOut.symm
  let finalB := (g w).map bOut.symm
  let T := (initList B initB).stk
  let S := (haltList A finalA).stk
  have r₁ : EvalsToInTime A.step (initList A initA) (some (haltList A finalA))
      (hF.time.eval w.length) := hF.outputsFun w
  have r₂ : EvalsToInTime B.step (initList B initB) (some (haltList B finalB))
      (hG.time.eval w.length) := hG.outputsFun w
  have hBegin := inputRun A B aIn bIn aOut bOut w
  have hFirst := simulate (fConfig A B T) (step_f A B aIn bIn aOut bOut T) r₁
  have hSecond := simulate (gConfig A B S) (step_g A B aIn bIn aOut bOut S) r₂
  have hEnd := outputFinish A B aIn bIn aOut bOut (f w) (g w)
  have hMiddle : fConfig A B T (haltList A finalA) = gConfig A B S (initList B initB) := rfl
  rw [hMiddle] at hFirst
  have hRun := appendRun (appendRun (appendRun hBegin hFirst) hSecond) hEnd
  have hLeft : (f w).length ≤ lBound.eval w.length := by
    simpa [initA, finalA, lBound] using output_length_bound A initA finalA _ r₁
  have hRight : (g w).length ≤ rBound.eval w.length := by
    simpa [initB, finalB, rBound] using output_length_bound B initB finalB _ r₂
  change EvalsToInTime (TM2.step (program A B aIn bIn aOut bOut))
    (initList (pairedMachine A B aIn bIn aOut bOut) initA)
    (some (haltList (pairedMachine A B aIn bIn aOut bOut) ((tup [f w, g w]).map bOut.symm))) _
  refine ⟨hRun.toEvalsTo, hRun.steps_le_m.trans ?_⟩
  simp only [id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  omega

end Parallel

namespace TupleMap

private inductive Tape where
  | source | field | reversed | output
  deriving DecidableEq

private instance : Fintype Tape where
  elems := {.source, .field, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Stage where
  | read | prepare | collect | finish | halt | frameState | separator | frameRecord
  deriving DecidableEq

private instance : Fintype Stage where
  elems := {.read, .prepare, .collect, .finish, .halt, .frameState, .separator, .frameRecord}
  complete k := by cases k <;> decide

private abbrev MStack := A.K ⊕ Tape
private abbrev MLabel := A.Λ ⊕ Stage
private abbrev MAlphabet : MStack A → Type
  | .inl k => A.Γ k
  | .inr _ => Bool

private abbrev MStore := (k : MStack A) → List (MAlphabet A k)
private abbrev MState := A.σ × Option Bool
private abbrev MConfig := TM2.Cfg (MAlphabet A) (MLabel A) (MState A)
private abbrev MCmd := TM2.Stmt (MAlphabet A) (MLabel A) (MState A)

private def store (F : ∀ k, List (A.Γ k)) (source field rev out : Str) : MStore A
  | .inl k => F k
  | .inr .source => source
  | .inr .field => field
  | .inr .reversed => rev
  | .inr .output => out

private theorem update_inner (F : ∀ k, List (A.Γ k)) (source field rev out : Str)
    (i : A.K) (v : List (A.Γ i)) : Function.update (store A F source field rev out) (.inl i) v =
      store A (Function.update F i v) source field rev out := by
  funext k
  cases k with
  | inr k => cases k <;> rfl
  | inl k =>
    by_cases h : k = i
    · subst k
      simp [store]
    · rw [Function.update_of_ne (Sum.inl_injective.ne h)]
      simp [store, Function.update_of_ne h]

private theorem update_source (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (store A F source field rev out) (.inr .source) s = store A F s field rev out := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private theorem update_field (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (store A F source field rev out) (.inr .field) s = store A F source s rev out := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private theorem update_reversed (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (store A F source field rev out) (.inr .reversed) s = store A F source field s out := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private theorem update_output (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (store A F source field rev out) (.inr .output) s = store A F source field rev s := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private def lift : A.Stmt → MCmd A
  | .push k f q => .push (.inl k) (fun s => f s.1) (lift q)
  | .peek k f q => .peek (.inl k) (fun s b => (f s.1 b, s.2)) (lift q)
  | .pop k f q => .pop (.inl k) (fun s b => (f s.1 b, s.2)) (lift q)
  | .load f q => .load (fun s => (f s.1, s.2)) (lift q)
  | .branch f q r => .branch (fun s => f s.1) (lift q) (lift r)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .collect)

private def subconfig (source rev : Str) (c : A.Cfg) : MConfig A :=
  ⟨some (c.l.elim (.inr .collect) (fun l => .inl l)), (c.var, none), store A c.stk source [] rev []⟩

private theorem stepAux_lift (q : A.Stmt) (s : A.σ) (F : ∀ k, List (A.Γ k)) (source rev : Str) :
    stepAux (lift A q) (s, none) (store A F source [] rev []) =
      subconfig A source rev (stepAux q s F) := by
  induction q generalizing s F with
  | push k f q ih =>
    rw [lift, stepAux, update_inner]
    exact ih s (Function.update F k (f s :: F k))
  | peek k f q ih => exact ih (f s (F k).head?) F
  | pop k f q ih =>
    rw [lift, stepAux, update_inner]
    exact ih (f s (F k).head?) (Function.update F k (F k).tail)
  | load f q ih => exact ih (f s) F
  | branch f q r ihQ ihR => cases h : f s <;> simp [lift, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

variable (inEq : A.Γ A.k₀ ≃ Bool) (outEq : A.Γ A.k₁ ≃ Bool)

private def readCommand : MCmd A :=
  .pop (.inr .source) (fun s b => (s.1, b))
    (.branch (fun s => s.2.isSome)
      (.branch (fun s => s.2.getD false)
        (.pop (.inr .source) (fun s b => (s.1, b))
          (.push (.inr .field) (fun s => s.2.getD false)
            (.load (fun s => (s.1, none)) (.goto (fun _ => .inr .read)))))
        (.load (fun s => (s.1, none)) (.goto (fun _ => .inr .prepare))))
      (.goto (fun _ => .inr .finish)))

private def program : MLabel A → MCmd A
  | .inl l => lift A (A.m l)
  | .inr .read => readCommand A
  | .inr .prepare => moveCmd (.inr Tape.field) (.inl A.k₀) id inEq.symm (.inr .prepare) (.inl A.main)
  | .inr .collect => moveCmd (.inl A.k₁) (.inr Tape.reversed) outEq id (.inr .collect) (.inr .read)
  | .inr .finish => moveCmd (.inr Tape.reversed) (.inr Tape.output) id id (.inr .finish) (.inr .halt)
  | .inr .halt | .inr .frameState | .inr .separator | .inr .frameRecord => .halt

private abbrev MRun (a b : MConfig A) (n : ℕ) :=
  EvalsToInTime (TM2.step (program A inEq outEq)) a (some b) n

private def cfg (l : Stage) (F : ∀ k, List (A.Γ k)) (source field rev out : Str) : MConfig A :=
  moveCfg (.inr l) A.initialState (store A F source field rev out)

private def live (l : Stage) (source field rev : Str) : MConfig A := cfg A l (fun _ => []) source field rev []

private def final (out : Str) : MConfig A := ⟨none, (A.initialState, none), store A (fun _ => []) [] [] [] out⟩

private theorem step_lift (source rev : Str) (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (program A inEq outEq) (subconfig A source rev c) = some (subconfig A source rev c') := by
  rcases c with ⟨(_ | l), s, F⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s F) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (stepAux_lift A (A.m l) s F source rev)

private abbrev RunWith (machine : MLabel A → MCmd A) (p q : MConfig A) (time : ℕ) :=
  EvalsToInTime (TM2.step machine) p (some q) time

private def readOneWith (machine : MLabel A → MCmd A)
    (hRead : machine (.inr .read) = readCommand A) (w source field rev : Str) :
    RunWith A machine (live A .read (selfDelim w ++ source) field rev)
      (live A .prepare source (w.reverse ++ field) rev) (w.length + 1) := by
  induction w generalizing field with
  | nil =>
    apply singleStep
    change some (stepAux (machine (.inr .read)) (A.initialState, none)
      (store A (fun _ => []) (false :: source) field rev [])) = _
    rw [hRead]
    simp [readCommand, stepAux, store, update_source, live, cfg, moveCfg]
  | cons b w ih =>
    let tail := selfDelim w ++ source
    have hStep : RunWith A machine (live A .read (selfDelim (b :: w) ++ source) field rev)
        (live A .read tail (b :: field) rev) 1 := by
      apply singleStep
      change some (stepAux (machine (.inr .read)) (A.initialState, none)
        (store A (fun _ => []) (true :: b :: tail) field rev [])) = _
      rw [hRead]
      simp [readCommand, stepAux, store, update_source, update_field, live, cfg, moveCfg]
    have h := appendRun hStep (ih (b :: field))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1] using h

private def readOne (w source field rev : Str) :
    MRun A inEq outEq (live A .read (selfDelim w ++ source) field rev)
      (live A .prepare source (w.reverse ++ field) rev) (w.length + 1) :=
  readOneWith A (program A inEq outEq) rfl w source field rev

private def prepareRun (w source rev : Str) :
    MRun A inEq outEq (live A .prepare source w.reverse rev)
      (subconfig A source rev (initList A (w.map inEq.symm))) (w.length + 1) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let S := store A empty source w.reverse rev []
  let src : MStack A := .inr .field
  let dst : MStack A := .inl A.k₀
  have h := moveRun (program A inEq outEq) src dst id inEq.symm (.inr .prepare) (.inl A.main) rfl
    (by simp [src, dst]) A.initialState S
  have hSource : S src = w.reverse := rfl
  have hTarget : S dst = [] := rfl
  rw [hSource, hTarget, List.length_reverse, List.append_nil, List.map_reverse, List.reverse_reverse] at h
  have hMove : Function.update (Function.update S src []) dst (w.map (inEq.symm ∘ id)) =
      store A (initList A (w.map inEq.symm)).stk source [] rev [] := by
    dsimp only [S, src, dst]
    rw [update_field, update_inner, init_stacks]
    rfl
  rw [hMove] at h
  exact h

private def collectRunWith (machine : MLabel A → MCmd A)
    (hCollect : machine (.inr .collect) = moveCmd (.inl A.k₁) (.inr Tape.reversed) outEq id
      (.inr .collect) (.inr .read)) (w source rev : Str) :
    RunWith A machine (subconfig A source rev (haltList A (w.map outEq.symm)))
      (live A .read source [] (w.reverse ++ rev)) (w.length + 1) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let C := (haltList A (w.map outEq.symm)).stk
  let S := store A C source [] rev []
  let src : MStack A := .inl A.k₁
  let dst : MStack A := .inr .reversed
  have h := moveRun machine src dst outEq id (.inr .collect) (.inr .read) hCollect
    (by simp [src, dst]) A.initialState S
  have hSource : S src = w.map outEq.symm := by
    change C A.k₁ = _
    rw [show C = Function.update empty A.k₁ (w.map outEq.symm) from halt_stacks .., Function.update_self]
  have hTarget : S dst = rev := rfl
  rw [hSource, hTarget, List.length_map] at h
  dsimp only [src, dst] at h
  have hBits : (w.map outEq.symm).map (id ∘ outEq) = w := by simp [List.map_map, Function.comp_def]
  rw [hBits] at h
  have hMove : Function.update (Function.update S src []) dst (w.reverse ++ rev) =
      store A empty source [] (w.reverse ++ rev) [] := by
    dsimp only [S, src, dst]
    rw [update_inner, update_reversed,
      show C = Function.update empty A.k₁ (w.map outEq.symm) from halt_stacks ..,
      Function.update_idem, Function.update_eq_self]
  rwa [hMove] at h

private def collectRun (w source rev : Str) :
    MRun A inEq outEq (subconfig A source rev (haltList A (w.map outEq.symm)))
      (live A .read source [] (w.reverse ++ rev)) (w.length + 1) :=
  collectRunWith A outEq (program A inEq outEq) rfl w source rev

private def finishRunWith (machine : MLabel A → MCmd A)
    (hRead : machine (.inr .read) = readCommand A)
    (hFinish : machine (.inr .finish) = moveCmd (.inr Tape.reversed) (.inr Tape.output) id id
      (.inr .finish) (.inr .halt))
    (hHalt : machine (.inr .halt) = .halt) (out : Str) :
    RunWith A machine (live A .read [] [] out.reverse) (final A out) (out.length + 3) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let S := store A empty [] [] out.reverse []
  let src : MStack A := .inr .reversed
  let dst : MStack A := .inr .output
  have hStart : RunWith A machine (live A .read [] [] out.reverse)
      (live A .finish [] [] out.reverse) 1 := by
    apply singleStep
    change some (stepAux (machine (.inr .read)) _ _) = _
    rw [hRead]
    simp [readCommand, stepAux, store, update_source, live, cfg, moveCfg]
  have h := moveRun machine src dst id id (.inr .finish) (.inr .halt) hFinish
    (by simp [src, dst]) A.initialState S
  have hSource : S src = out.reverse := rfl
  have hTarget : S dst = [] := rfl
  rw [hSource, hTarget, List.length_reverse, List.append_nil] at h
  dsimp only [src, dst] at h
  have hBits : (out.reverse.map (id ∘ id)).reverse = out := by simp
  rw [hBits] at h
  have hMove : Function.update (Function.update S src []) dst out = store A empty [] [] [] out := by
    dsimp only [S, src, dst]
    rw [update_reversed, update_output]
  rw [hMove] at h
  have hStop : RunWith A machine (cfg A .halt empty [] [] [] out) (final A out) 1 := by
    apply singleStep
    change some (stepAux (machine (.inr .halt)) _ _) = _
    rw [hHalt]
    rfl
  have hRun := appendRun (appendRun hStart h) hStop
  have hTime : 1 + (out.length + 1) + 1 = out.length + 3 := by omega
  rwa [hTime] at hRun

private def finishRun (out : Str) :
    MRun A inEq outEq (live A .read [] [] out.reverse) (final A out) (out.length + 3) :=
  finishRunWith A (program A inEq outEq) rfl rfl rfl out

private def recordBudget (p q : Polynomial ℕ) (L : ℕ) : ℕ := 2 * (L + 1) + p.eval L + (q.eval L + 1)

private noncomputable def recordRun {f : Str → Str} (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (w source rev : Str) (L : ℕ) (hLen : w.length ≤ L) :
    let p := F.time
    let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * p
    MRun F.tm F.inputAlphabet F.outputAlphabet
      (live F.tm .read (selfDelim w ++ source) [] rev)
      (live F.tm .read source [] ((f w).reverse ++ rev)) (recordBudget p q L) := by
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let p := F.time
  let q := Polynomial.X + Polynomial.C (E261Clock.pushMax A.m) * p
  let wIn := w.map a.symm
  let wOut := (f w).map b.symm
  have hEval : EvalsToInTime A.step (initList A wIn) (some (haltList A wOut)) (p.eval w.length) := F.outputsFun w
  have hMain := simulate (subconfig A source rev) (step_lift A a b source rev) hEval
  have hRead := readOne A a b w source [] rev
  rw [List.append_nil] at hRead
  have h := appendRun (appendRun (appendRun hRead (prepareRun A a b w source rev)) hMain)
    (collectRun A a b (f w) source rev)
  have hTime : p.eval w.length ≤ p.eval L := eval_monotone p hLen
  have hOut : (f w).length ≤ q.eval w.length := by
    simpa [q, wIn, wOut] using output_length_bound A wIn wOut _ hEval
  have hOut' : (f w).length ≤ q.eval L := hOut.trans (eval_monotone q hLen)
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  unfold recordBudget
  change w.length + 1 + (w.length + 1) + p.eval w.length + ((f w).length + 1) ≤
    2 * (L + 1) + p.eval L + (q.eval L + 1)
  omega

private noncomputable def recordsRun {f : Str → Str} (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (fields : List Str) (rev : Str) (L : ℕ) (hLen : ∀ w ∈ fields, w.length ≤ L) :
    let p := F.time
    let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * p
    MRun F.tm F.inputAlphabet F.outputAlphabet (live F.tm .read (tup fields) [] rev)
      (live F.tm .read [] [] ((fields.flatMap f).reverse ++ rev)) (fields.length * recordBudget p q L) := by
  induction fields generalizing rev with
  | nil =>
    simp only [tup, List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons w fields ih =>
    have hFirst := recordRun F w (tup fields) rev L (hLen w List.mem_cons_self)
    have hTail := ih ((f w).reverse ++ rev) (fun x hx => hLen x (List.mem_cons_of_mem _ hx))
    have h := appendRun hFirst hTail
    simp only [tup, List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    rwa [Nat.add_comm (fields.length * _)]

private theorem polynomial_clock (p : Polynomial ℕ) :
    ∃ k d : ℕ, ∀ L : ℕ, p.eval L ≤ (L + k) ^ d := by
  let c := ∑ j ∈ p.support, p.coeff j
  refine ⟨c + 1, p.natDegree + 1, fun L => ?_⟩
  calc
    p.eval L = ∑ j ∈ p.support, p.coeff j * L ^ j := by
      rw [Polynomial.eval_eq_sum]
      rfl
    _ ≤ ∑ j ∈ p.support, p.coeff j * (L + 1) ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro j hj
      apply Nat.mul_le_mul_left
      have hDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
      exact (Nat.pow_le_pow_left (by omega : L ≤ L + 1) _).trans
        (Nat.pow_le_pow_right (by omega) hDegree)
    _ = c * (L + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
    _ ≤ (L + (c + 1)) ^ (p.natDegree + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

private theorem framed_length (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [selfDelim, List.flatMap_cons] at ih ⊢; omega

private theorem tuple_length_bounds (fields : List Str) :
    fields.length ≤ (tup fields).length ∧ (∀ w ∈ fields, w.length ≤ (tup fields).length) := by
  induction fields with
  | nil => simp [tup]
  | cons w fields ih =>
    have hLen : (tup (w :: fields)).length = 2 * w.length + 1 + (tup fields).length := by
      simp [tup, framed_length]
    constructor
    · rw [hLen, List.length_cons]
      have := ih.1
      omega
    · intro v hv
      rw [hLen]
      rcases List.mem_cons.mp hv with rfl | hV
      · omega
      · have := ih.2 v hV
        omega

private theorem output_size {f : Str → Str} (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (fields : List Str) (L : ℕ) (hLen : ∀ w ∈ fields, w.length ≤ L) :
    let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * F.time
    (fields.flatMap f).length ≤ fields.length * q.eval L := by
  let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * F.time
  induction fields with
  | nil => simp
  | cons w fields ih =>
    have hWord : (f w).length ≤ q.eval w.length := by
      have h := output_length_bound F.tm (w.map F.inputAlphabet.symm) ((f w).map F.outputAlphabet.symm)
        _ (F.outputsFun w)
      simpa [q] using h
    have hBound : (f w).length ≤ q.eval L := hWord.trans (eval_monotone q (hLen w List.mem_cons_self))
    have hTail : (fields.flatMap f).length ≤ fields.length * q.eval L :=
      ih (fun x hx => hLen x (List.mem_cons_of_mem _ hx))
    change (f w ++ fields.flatMap f).length ≤ (fields.length + 1) * q.eval L
    simp only [List.length_append, Nat.add_mul, Nat.one_mul]
    omega

/-- Apply one certified string machine to every field of a framed tuple, in order,
and concatenate its outputs. The runtime accounts for all input and output symbols. -/
theorem map_polytime {f : Str → Str} (hF : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ fields : List Str, g (tup fields) = fields.flatMap f := by
  obtain ⟨F⟩ := hF
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let p := F.time
  let q := Polynomial.X + Polynomial.C (E261Clock.pushMax A.m) * p
  let time := Polynomial.X * (2 * (Polynomial.X + 1) + p + (q + 1)) + (Polynomial.X * q + 3)
  obtain ⟨k, d, hClockBound⟩ := polynomial_clock time
  let inp := tup
  let out := fun fields : List Str => fields.flatMap f
  have hClock (fields : List Str) :
      ∃ t ≤ ((inp fields).length + k) ^ d, ∃ c : MConfig A,
        (flip bind (TM2.step (program A a b)))^[t + 1] (some (live A .read (inp fields) [] [])) = some c ∧
          c.l = none ∧ c.stk (.inr .output) = out fields := by
    let L := (inp fields).length
    obtain ⟨hNum, hSizes⟩ := tuple_length_bounds fields
    have hRecords := recordsRun F fields [] L hSizes
    rw [List.append_nil] at hRecords
    have hRun := appendRun hRecords (finishRun A a b (out fields))
    have hOut : (out fields).length ≤ L * q.eval L :=
      (output_size F fields L hSizes).trans (Nat.mul_le_mul_right _ hNum)
    have hRecordsBound := Nat.mul_le_mul_right (recordBudget p q L) hNum
    have hTime : fields.length * recordBudget p q L + ((out fields).length + 3) ≤ time.eval L := by
      simp only [time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact Nat.add_le_add hRecordsBound (Nat.add_le_add_right hOut 3)
    have hPos : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := hRun.evals_in_steps
    rw [ht] at he
    have hBound : hRun.steps ≤ ((inp fields).length + k) ^ d :=
      hRun.steps_le_m.trans (hTime.trans (hClockBound L))
    exact ⟨t, by omega, final A (out fields), he, rfl, rfl⟩
  obtain ⟨g, hg, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := MStack A) (Γ := MAlphabet A) (.inr .source) (.inr .output)
    (program A a b) (.inr .read) k d (A.initialState, none) (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro fields
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun k : MStack A => ([] : List (MAlphabet A k)))
          (.inr .source) (inp fields) = store A (fun _ => []) (inp fields) [] [] [] := by
        funext key
        rcases key with key | key
        · rfl
        · cases key <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, moveCfg, hInit] using hClock fields)
  exact ⟨g, hg, hs⟩

private def foldFrame (src : Tape) (again done : MLabel A) : MCmd A :=
  .pop (.inr src) (fun s b => (s.1,b))
    (.branch (fun s => s.2.isSome)
      (.push (.inl A.k₀) (fun s => inEq.symm (s.2.getD false))
        (.push (.inl A.k₀) (fun _ => inEq.symm true)
          (.load (fun s => (s.1,none)) (.goto fun _ => again))))
      (.goto fun _ => done))

private def foldDelimiter (done : Stage) : MCmd A :=
  .push (.inl A.k₀) (fun _ => inEq.symm false) (.goto fun _ => .inr done)

private def foldProgram : MLabel A → MCmd A
  | .inr .prepare => foldDelimiter A inEq .frameState
  | .inr .frameState => foldFrame A inEq .reversed (.inr .frameState) (.inr .separator)
  | .inr .separator => foldDelimiter A inEq .frameRecord
  | .inr .frameRecord => foldFrame A inEq .field (.inr .frameRecord) (.inl A.main)
  | l => program A inEq outEq l

private abbrev FRun (a b : MConfig A) (n : ℕ) :=
  EvalsToInTime (TM2.step (foldProgram A inEq outEq)) a (some b) n

private def framePairs (w : Str) : Str := w.flatMap fun b => [true,b]

private theorem foldFrame_step (src : Tape) (again done : MLabel A)
    (hProg : foldProgram A inEq outEq again = foldFrame A inEq src again done)
    (S : MStore A) :
    TM2.step (foldProgram A inEq outEq) (moveCfg again A.initialState S) =
      some (match S (.inr src) with
        | [] => moveCfg done A.initialState S
        | b :: bs => moveCfg again A.initialState
          (Function.update (Function.update S (.inr src) bs) (.inl A.k₀)
            (inEq.symm true :: inEq.symm b :: S (.inl A.k₀)))) := by
  change some (stepAux (foldProgram A inEq outEq again) (A.initialState,none) S) = _
  rw [hProg]
  cases h : S (.inr src) with
  | nil =>
    have hClear : Function.update S (.inr src) [] = S := by rw [← h,Function.update_eq_self]
    simp [foldFrame,stepAux,h,hClear,moveCfg]
  | cons b bs =>
    simp [foldFrame,stepAux,h,Function.update_idem,moveCfg]

private def foldFrame_run (src : Tape) (again done : MLabel A)
    (hProg : foldProgram A inEq outEq again = foldFrame A inEq src again done)
    (bits : Str) (S : MStore A) (hBits : S (.inr src) = bits) :
    FRun A inEq outEq (moveCfg again A.initialState S)
      (moveCfg done A.initialState
        (Function.update (Function.update S (.inr src) []) (.inl A.k₀)
          ((framePairs bits.reverse).map inEq.symm ++ S (.inl A.k₀)))) (bits.length+1) := by
  let src' : MStack A := .inr src
  let dst : MStack A := .inl A.k₀
  have hNe : dst ≠ src' := by simp [src',dst]
  change S src' = bits at hBits
  change FRun A inEq outEq (moveCfg again A.initialState S)
    (moveCfg done A.initialState
      (Function.update (Function.update S src' []) dst
        ((framePairs bits.reverse).map inEq.symm ++ S dst))) (bits.length+1)
  induction bits generalizing S with
  | nil =>
    apply singleStep
    rw [foldFrame_step A inEq outEq src again done hProg]
    change (some (match S src' with | [] => _ | b :: bs => _)) = _
    rw [hBits]
    have hClear : Function.update S src' [] = S := by rw [← hBits,Function.update_eq_self]
    simp [framePairs,hClear,Function.update_eq_self]
  | cons b bits ih =>
    let U := Function.update (Function.update S src' bits) dst (inEq.symm true :: inEq.symm b :: S dst)
    have hStep : FRun A inEq outEq (moveCfg again A.initialState S) (moveCfg again A.initialState U) 1 := by
      apply singleStep
      rw [foldFrame_step A inEq outEq src again done hProg]
      change (some (match S src' with | [] => _ | b :: bs => _)) = _
      rw [hBits]
    have hSrc : U src' = bits := by simp [U]
    have hDst : U dst = inEq.symm true :: inEq.symm b :: S dst := Function.update_self dst _ _
    have hTail := ih U hSrc
    have hClear : Function.update U src' [] =
        Function.update (Function.update S src' []) dst (inEq.symm true :: inEq.symm b :: S dst) := by
      dsimp only [U]
      rw [Function.update_comm hNe,Function.update_idem]
    rw [hClear,hDst,Function.update_idem] at hTail
    simpa [framePairs,List.flatMap_append,List.map_append,List.reverse_cons,List.append_assoc,Nat.add_comm 1]
      using appendRun hStep hTail

private def foldPrepareRun (record state source : Str) :
    FRun A inEq outEq (live A .prepare source record.reverse state.reverse)
      (subconfig A source [] (initList A ((tup [record,state]).map inEq.symm))) (state.length+record.length+4) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let worker (w : Str) : ∀ k, List (A.Γ k) := Function.update empty A.k₀ (w.map inEq.symm)
  let cd (l : Stage) (w recordCodes stateCodes : Str) := cfg A l (worker w) source recordCodes stateCodes []
  let stateCode := selfDelim state
  have hStart : FRun A inEq outEq (live A .prepare source record.reverse state.reverse)
      (cd .frameState [false] record.reverse state.reverse) 1 := by
    apply singleStep
    change some (stepAux (foldDelimiter A inEq .frameState) (A.initialState,none)
      (store A empty source record.reverse state.reverse [])) = _
    simp [foldDelimiter,stepAux,update_inner,store,cd,worker,empty,cfg,moveCfg]
  have hState : FRun A inEq outEq (cd .frameState [false] record.reverse state.reverse)
      (cd .separator stateCode record.reverse []) (state.length+1) := by
    let S := store A (worker [false]) source record.reverse state.reverse []
    have hRun := foldFrame_run A inEq outEq .reversed (.inr .frameState) (.inr .separator)
      rfl state.reverse S rfl
    have hStore : Function.update (Function.update S (.inr .reversed) []) (.inl A.k₀)
        ((framePairs state.reverse.reverse).map inEq.symm ++ S (.inl A.k₀)) =
        store A (worker stateCode) source record.reverse [] [] := by
      dsimp only [S]
      rw [update_reversed,update_inner]
      simp only [List.reverse_reverse,worker,store,Function.update_self,Function.update_idem,stateCode,
        framePairs,selfDelim,List.map_append,List.map_cons,List.map_nil]
    simpa only [hStore,S,cd,cfg,List.length_reverse] using hRun
  have hSeparator : FRun A inEq outEq (cd .separator stateCode record.reverse [])
      (cd .frameRecord (false :: stateCode) record.reverse []) 1 := by
    apply singleStep
    change some (stepAux (foldDelimiter A inEq .frameRecord) (A.initialState,none)
      (store A (worker stateCode) source record.reverse [] [])) = _
    simp [foldDelimiter,stepAux,update_inner,store,cd,worker,empty,cfg,moveCfg,Function.update_idem]
  have hRecord : FRun A inEq outEq (cd .frameRecord (false :: stateCode) record.reverse [])
      (subconfig A source [] (initList A ((tup [record,state]).map inEq.symm))) (record.length+1) := by
    let S := store A (worker (false :: stateCode)) source record.reverse [] []
    have hRun := foldFrame_run A inEq outEq .field (.inr .frameRecord) (.inl A.main)
      rfl record.reverse S rfl
    have hStore : Function.update (Function.update S (.inr .field) []) (.inl A.k₀)
        ((framePairs record.reverse.reverse).map inEq.symm ++ S (.inl A.k₀)) =
        store A (initList A ((tup [record,state]).map inEq.symm)).stk source [] [] [] := by
      dsimp only [S]
      rw [update_field,update_inner,init_stacks]
      simp only [List.reverse_reverse,worker,store,Function.update_self,Function.update_idem,stateCode,
        framePairs,selfDelim,tup,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_cons,List.map_nil,
        List.append_nil,List.append_assoc,List.singleton_append]
      rfl
    simpa only [hStore,S,cd,cfg,List.length_reverse,subconfig,moveCfg,initList,Option.elim] using hRun
  have h := appendRun (appendRun (appendRun hStart hState) hSeparator) hRecord
  have hTime : 1+(state.length+1)+1+(record.length+1) = state.length+record.length+4 := by omega
  rwa [hTime] at h

private def foldReadOne (w source field rev : Str) :
    FRun A inEq outEq (live A .read (selfDelim w ++ source) field rev)
      (live A .prepare source (w.reverse ++ field) rev) (w.length+1) :=
  readOneWith A (foldProgram A inEq outEq) rfl w source field rev

private def foldCollectRun (w source : Str) :
    FRun A inEq outEq (subconfig A source [] (haltList A (w.map outEq.symm)))
      (live A .read source [] w.reverse) (w.length+1) := by
  simpa only [List.append_nil] using collectRunWith A outEq (foldProgram A inEq outEq) rfl w source []

private def foldFinishRun (out : Str) :
    FRun A inEq outEq (live A .read [] [] out.reverse) (final A out) (out.length+3) :=
  finishRunWith A (foldProgram A inEq outEq) rfl rfl rfl out

private theorem foldStep_lift (source : Str) (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (foldProgram A inEq outEq) (subconfig A source [] c) =
      some (subconfig A source [] c') := by
  rcases c with ⟨(_ | l),s,F⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s F) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (stepAux_lift A (A.m l) s F source [])

private def foldBudget (p : Polynomial ℕ) (L B : ℕ) : ℕ :=
  2*L+2*B+6+p.eval (2*(L+B)+2)

private noncomputable def foldRecordRun {f : Str → Str}
    (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (record state source : Str) (L B : ℕ)
    (hRecord : record.length ≤ L) (hState : state.length ≤ B)
    (hOut : (f (tup [record,state])).length ≤ B) :
    FRun F.tm F.inputAlphabet F.outputAlphabet
      (live F.tm .read (selfDelim record ++ source) [] state.reverse)
      (live F.tm .read source [] (f (tup [record,state])).reverse) (foldBudget F.time L B) := by
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let input := tup [record,state]
  let out := f input
  have hEval := F.outputsFun input
  have hMain := simulate (subconfig A source []) (foldStep_lift A a b source) hEval
  have hRead := foldReadOne A a b record source [] state.reverse
  rw [List.append_nil] at hRead
  have hCollect := foldCollectRun A a b out source
  have h := appendRun (appendRun (appendRun hRead (foldPrepareRun A a b record state source)) hMain) hCollect
  have hInput : input.length ≤ 2*(L+B)+2 := by
    simp only [input,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,framed_length]
    omega
  have hTime : F.time.eval input.length ≤ F.time.eval (2*(L+B)+2) := eval_monotone F.time hInput
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  unfold foldBudget
  change record.length+1+(state.length+record.length+4)+F.time.eval input.length+(out.length+1) ≤ _
  change out.length ≤ B at hOut
  omega

private def nextState (f : Str → Str) (state record : Str) : Str := f (tup [record,state])

private noncomputable def foldRecordsRun {f : Str → Str}
    (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (records : List Str) (state : Str) (L B : ℕ)
    (hRecord : ∀ w ∈ records, w.length ≤ L)
    (hStates : ∀ i ≤ records.length, ((records.take i).foldl (nextState f) state).length ≤ B) :
    FRun F.tm F.inputAlphabet F.outputAlphabet
      (live F.tm .read (tup records) [] state.reverse)
      (live F.tm .read [] [] (records.foldl (nextState f) state).reverse)
      (records.length*foldBudget F.time L B) := by
  induction records generalizing state with
  | nil =>
    simp only [tup,List.flatMap_nil,List.length_nil,Nat.zero_mul,List.foldl_nil]
    exact EvalsToInTime.refl _ _
  | cons r tail ih =>
    have hState : state.length ≤ B := hStates 0 (Nat.zero_le _)
    have hOut : (nextState f state r).length ≤ B := hStates 1 (by simp)
    have hFirst := foldRecordRun F r state (tup tail) L B (hRecord r List.mem_cons_self) hState hOut
    have hTail := ih (nextState f state r) (fun w hw => hRecord w (List.mem_cons_of_mem r hw))
      (fun i hi => hStates (i+1) (Nat.succ_le_succ hi))
    change FRun F.tm F.inputAlphabet F.outputAlphabet
      (live F.tm .read (selfDelim r ++ tup tail) [] state.reverse)
      (live F.tm .read [] [] (tail.foldl (nextState f) (nextState f state r)).reverse)
      ((tail.length+1)*foldBudget F.time L B)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact appendRun hFirst hTail

/-- Iterate a polynomial-time string transition over a framed tuple.
A polynomial bound on the states of each modeled prefix suffices. The
clocked wrapper gives a total polynomial-time string program even on
inputs outside the modeled family. -/
theorem boundedFoldl_polytime {D : Type} {f : Str → Str} (hF : PolyTimeComputable f)
    (records : D → List Str) (bound : Polynomial ℕ)
    (hBound : ∀ (d : D) (i : ℕ), i ≤ (records d).length →
      (((records d).take i).foldl (fun s r => f (tup [r,s])) []).length ≤
        bound.eval (tup (records d)).length) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ d : D,
      g (tup (records d)) = (records d).foldl (fun s r => f (tup [r,s])) [] := by
  obtain ⟨F⟩ := hF
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let p := F.time
  let input (d : D) := tup (records d)
  let output (d : D) := (records d).foldl (nextState f) []
  let size := Polynomial.X + bound
  let time := Polynomial.X*(2*size+6+p.comp (2*size+2))+bound+3
  obtain ⟨k,degree,hClockBound⟩ := polynomial_clock time
  have hClock (d : D) :
      ∃ t ≤ ((input d).length+k)^degree, ∃ c : MConfig A,
        (flip bind (TM2.step (foldProgram A a b)))^[t+1] (some (live A .read (input d) [] [])) = some c ∧
          c.l = none ∧ c.stk (.inr .output) = output d := by
    let L := (input d).length
    let B := bound.eval L
    obtain ⟨hNum,hRecords⟩ := tuple_length_bounds (records d)
    have hRun := foldRecordsRun F (records d) [] L B hRecords (hBound d)
    change FRun A a b (live A .read (input d) [] [])
      (live A .read [] [] (output d).reverse) ((records d).length*foldBudget p L B) at hRun
    have hDone := appendRun hRun (foldFinishRun A a b (output d))
    have hOut : (output d).length ≤ B := by
      have h := hBound d (records d).length le_rfl
      rw [List.take_length] at h
      exact h
    have hTime : (records d).length*foldBudget p L B + ((output d).length+3) ≤ time.eval L := by
      simp only [time,size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat,Polynomial.eval_comp]
      change _ ≤ L*(2*(L+B)+6+p.eval (2*(L+B)+2))+B+3
      have hBudget : 2*(L+B)+6+p.eval (2*(L+B)+2) = foldBudget p L B := by
        unfold foldBudget
        omega
      rw [hBudget, Nat.add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right (foldBudget p L B) hNum) (Nat.add_le_add_right hOut 3)
    have hPositive : hDone.steps ≠ 0 := by
      intro hz
      have he := hDone.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hPositive
    have he := hDone.evals_in_steps
    rw [ht] at he
    have hSteps : hDone.steps ≤ ((input d).length+k)^degree :=
      hDone.steps_le_m.trans (hTime.trans (hClockBound L))
    rw [ht] at hSteps
    exact ⟨t,(Nat.le_succ t).trans hSteps,final A (output d),he,rfl,rfl⟩
  obtain ⟨g,hg,hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := MStack A) (Γ := MAlphabet A) (.inr .source) (.inr .output)
    (foldProgram A a b) (.inr .read) k degree (A.initialState,none) (Equiv.refl Bool) (Equiv.refl Bool)
    input output (by
      intro d
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun k : MStack A => ([] : List (MAlphabet A k)))
          (.inr .source) (input d) = store A (fun _ => []) (input d) [] [] [] := by
        funext key
        rcases key with key | key
        · rfl
        · cases key <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,live,cfg,moveCfg,hInit] using hClock d)
  exact ⟨g,hg,hs⟩

end TupleMap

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

/-- Polynomial-time binary string functions are closed under self-delimiting tuple pairing. -/
theorem PolyTimeComputable.tup2 {f g : Str → Str} (hF : PolyTimeComputable f)
    (hG : PolyTimeComputable g) : PolyTimeComputable (fun w => QSampVerif.tup [f w, g w]) := by
  obtain ⟨F⟩ := hF
  obtain ⟨G⟩ := hG
  exact ⟨QSampVerif.StackMachineComposition.Parallel.computation F G⟩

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
