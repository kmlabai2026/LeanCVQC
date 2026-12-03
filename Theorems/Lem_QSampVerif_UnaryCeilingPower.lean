import Theorems.Lem_QSampVerif_UnaryVariableDivision
import Theorems.Lem_QSampVerif_StringTransducers

set_option autoImplicit false

namespace QSampVerif.UnaryCeilingPower

open QAlgorithms.Complexity StateTransition Turing Turing.TM2 Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive Stack
  | input | quotient | output | grown
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input,.quotient,.output,.grown}
  complete s := by cases s <;> decide

private inductive Label
  | start | check | divide | restore | multiply | restorePower
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.start,.check,.divide,.restore,.multiply,.restorePower}
  complete l := by cases l <;> decide

private def program (base growth : ℕ) : Label → Stmt Stack Label
  | .start => onPop .input (fun _ => write [(.output,true)] (jump .check)) (write [(.output,true)] .halt)
  | .check => onPop .input (fun _ => write [(.input,true)] (jump .divide)) .halt
  | .divide => Steane.UnaryTM2.divide .input base [(.quotient,true)] .divide (jump .restore)
  | .restore => sweep .quotient (fun b => [(.input,b)]) .restore (jump .multiply)
  | .multiply => sweep .output (fun _ => List.replicate growth (.grown,true)) .multiply (jump .restorePower)
  | .restorePower => sweep .grown (fun b => [(.output,b)]) .restorePower (jump .check)

private abbrev Config := Cfg Stack Label
private abbrev Run (base growth : ℕ) (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step (program base growth)) a (some b) t

private def store (inp quotient out grown : ℕ) : Stacks Stack
  | .input => unary inp
  | .quotient => unary quotient
  | .output => unary out
  | .grown => unary grown

private def live (label : Label) (inp out : ℕ) : Config := cfg label (store inp 0 out 0)

private def final (out : ℕ) : Config := ⟨none,none,store 0 0 out 0⟩

private def divideRun (base growth n out : ℕ) (hBase : 1 < base) :
    Run base growth (live .divide n out) (live .multiply (n/base) out) (2*(n/base+1)) := by
  let S := store n 0 out 0
  let T := store 0 (n/base) out 0
  have h := divideExecution (program base growth) Stack.input base [(Stack.quotient,true)] .divide (jump .restore)
    rfl (by omega) (by simp) S
  rw [show (S Stack.input).length = n by simp [S,store,unary],stepAux_jump] at h
  have hStore : deposit (List.replicate (n/base) [(Stack.quotient,true)]).flatten
      (Function.update S .input []) = T := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S,T,store,unary]
  rw [hStore] at h
  have hR := transferExecution (program base growth) Stack.quotient .input .restore (jump .multiply) rfl (by decide) T
  have hRestore : Function.update (Function.update T .quotient []) Stack.input
      ((T .quotient).reverse ++ T .input) = store (n/base) 0 out 0 := by
    funext k
    cases k <;> simp [T,store,unary]
  rw [hRestore,stepAux_jump] at hR
  simpa [S,T,live,store,unary,two_mul] using thenRun h hR

private def multiplyRun (base growth n out : ℕ) :
    Run base growth (live .multiply n out) (live .check n (growth*out)) ((out+1)+(growth*out+1)) := by
  let S := store n 0 out 0
  let T := store n 0 0 (growth*out)
  let payload := List.replicate growth (Stack.grown,true)
  have h := sweepExecution (program base growth) Stack.output (fun _ => payload) .multiply (jump .restorePower)
    rfl (by intro b x hx; have hx' : x = (Stack.grown,true) := List.eq_of_mem_replicate hx; rw [hx']; decide) S
  rw [show S Stack.output = List.replicate out true from rfl,List.flatMap_replicate,stepAux_jump] at h
  have hStore : deposit (List.replicate out payload).flatten (Function.update S .output []) = T := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S,T,store,unary,payload,List.flatten_replicate_replicate,Nat.mul_comm]
  rw [hStore] at h
  have hR := transferExecution (program base growth) Stack.grown .output .restorePower (jump .check) rfl (by decide) T
  have hRestore : Function.update (Function.update T .grown []) Stack.output
      ((T .grown).reverse ++ T .output) = store n 0 (growth*out) 0 := by
    funext k
    cases k <;> simp [T,store,unary]
  rw [hRestore,stepAux_jump] at hR
  simpa [S,T,live,store,unary] using thenRun h hR

private def checkPositiveRun (base growth n out : ℕ) :
    Run base growth (live .check (n+1) out) (live .divide (n+1) out) 1 := by
  apply oneStep
  change some (stepAux (program base growth .check) none _) = _
  rw [program,stepAux_onPop]
  change some (stepAux (write [(Stack.input,true)] (jump Label.divide)) (some true)
    (Function.update (store (n+1) 0 out 0) .input (unary n))) = _
  rw [stepAux_write,stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private theorem clog_step (base n : ℕ) (hBase : 1 < base) (hn : 0 < n) :
    Nat.clog base (n+1) = Nat.clog base (n/base+1)+1 := by
  rw [Nat.clog_of_one_lt hBase (show 1 < n+1 by omega)]
  rw [show n+1+base-1 = n+base by omega,Nat.add_div_right n (by omega)]

private def budget (n answer : ℕ) : ℕ := (n+1)*(2*(n+1)+2*(answer+1)+4)

private def checkRun (base growth : ℕ) (hBase : 1 < base) (hGrowth : 1 ≤ growth) (n out : ℕ) :
    let answer := out*growth^(Nat.clog base (n+1))
    Run base growth (live .check n out) (final answer) (budget n answer) := by
  cases n with
  | zero =>
    have hStop : Run base growth (live .check 0 out) (final out) 1 := by
      apply oneStep
      change some (stepAux (program base growth .check) none _) = _
      rw [program,stepAux_onPop]
      rfl
    have hOne : 1 ≤ budget 0 out := by simp [budget]
    simpa using weaken hStop hOne
  | succ n =>
    let q := (n+1)/base
    let answer := out*growth^(Nat.clog base (n+1+1))
    have hQ : q < n+1 := Nat.div_lt_self (by omega) hBase
    have hAnswer : answer = (growth*out)*growth^(Nat.clog base (q+1)) := by
      dsimp only [answer,q]
      rw [clog_step base (n+1) hBase (by omega),pow_succ]
      ac_rfl
    have hLarge : growth*out ≤ answer := by
      rw [hAnswer]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hOld : out ≤ answer := (Nat.le_mul_of_pos_left _ (by omega : 0 < growth)).trans hLarge
    have hSmallBudget : budget q answer ≤ (n+1)*(2*(n+1+1)+2*(answer+1)+4) := by
      apply Nat.mul_le_mul <;> omega
    have hCost : 1+2*(q+1)+(out+1+(growth*out+1)) ≤ 2*(n+1+1)+2*(answer+1)+4 := by omega
    have hRun := thenRun (thenRun (thenRun (checkPositiveRun base growth n out)
      (divideRun base growth (n+1) out hBase)) (multiplyRun base growth q out)) (checkRun base growth hBase hGrowth q (growth*out))
    rw [← hAnswer] at hRun
    change Run base growth (live .check (n+1) out) (final answer) (budget (n+1) answer)
    apply weaken hRun
    have hTotal := Nat.add_le_add hCost hSmallBudget
    exact hTotal.trans_eq (by unfold budget; ring)
termination_by n
decreasing_by omega

private theorem ceilBasePower_bound (base n : ℕ) (hBase : 1 < base) :
    base^(Nat.clog base n) ≤ base*(n+1) := by
  by_cases hn : n ≤ 1
  · have hc : Nat.clog base n = 0 := Nat.clog_of_right_le_one hn base
    rw [hc,pow_zero]
    exact Nat.mul_pos (by omega) (by omega)
  · have hc : 0 < Nat.clog base n := Nat.clog_pos hBase (by omega)
    have hp : base^(Nat.clog base n-1) < n := Nat.pow_pred_clog_lt_self hBase (by omega)
    conv_lhs => rw [show Nat.clog base n = Nat.clog base n-1+1 by omega,pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

private def fullRun (base growth n : ℕ) (hBase : 1 < base) (hGrowth : 1 ≤ growth) :
    Run base growth (live .start n 0) (final (growth^Nat.clog base n))
      (1+budget n (growth^Nat.clog base n)) := by
  cases n with
  | zero =>
    have h : Run base growth (live .start 0 0) (final 1) 1 := by
      apply oneStep
      change some (stepAux (program base growth .start) none _) = _
      rw [program,stepAux_onPop]
      change some (stepAux (write [(Stack.output,true)] .halt) none (store 0 0 0 0)) = _
      rw [stepAux_write]
      have hStore : deposit [(Stack.output,true)] (store 0 0 0 0) = store 0 0 1 0 := by
        funext k
        cases k <;> rfl
      rw [hStore]
      rfl
    simpa only [Nat.clog_zero_right,pow_zero] using weaken h (show 1 ≤ 1+budget 0 1 by omega)
  | succ n =>
    have hStart : Run base growth (live .start (n+1) 0) (live .check n 1) 1 := by
      apply oneStep
      change some (stepAux (program base growth .start) none _) = _
      rw [program,stepAux_onPop]
      change some (stepAux (write [(Stack.output,true)] (jump Label.check)) (some true)
        (Function.update (store (n+1) 0 0 0) .input (unary n))) = _
      rw [stepAux_write,stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have h := thenRun hStart (checkRun base growth hBase hGrowth n 1)
    simp only [one_mul] at h
    apply weaken h
    apply Nat.add_le_add_left
    unfold budget
    apply Nat.mul_le_mul <;> omega

/-- Use repeated division to take a ceiling logarithm, while multiplying
by a fixed integer on a second unary stack. A fixed polynomial relation
between the two bases keeps the unary output and the clock polynomial. -/
theorem polytime (base growth degree : ℕ) (hBase : 1 < base) (hGrowth : 1 ≤ growth) (hDegree : growth ≤ base^degree) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n : ℕ, f (unary n) = unary (growth^Nat.clog base n) := by
  let offset := base+10
  let exponent := 2*(degree+3)
  let out (n : ℕ) := unary (growth^Nat.clog base n)
  have hClock (n : ℕ) : ∃ t ≤ ((unary n).length+offset)^exponent, ∃ cf : Config,
      (flip bind (TM2.step (program base growth)))^[t+1] (some (live .start n 0)) = some cf ∧
        cf.l = none ∧ cf.stk .output = out n := by
    let answer := growth^Nat.clog base n
    let factor := (base+10)*(n+1)
    have hf : 10 ≤ factor := Nat.le_mul_of_pos_right _ (by omega) |>.trans' (by omega)
    have hN : n+1 ≤ factor := Nat.le_mul_of_pos_left _ (by omega)
    have hAnswer : answer ≤ factor^degree := by
      calc
        _ ≤ (base^degree)^(Nat.clog base n) := Nat.pow_le_pow_left hDegree _
        _ = (base^Nat.clog base n)^degree := by rw [← pow_mul,← pow_mul,Nat.mul_comm degree]
        _ ≤ factor^degree := by
          apply Nat.pow_le_pow_left _ _
          exact (ceilBasePower_bound base n hBase).trans (Nat.mul_le_mul_right _ (by omega))
    have hPow : 1 ≤ factor^degree := Nat.one_le_pow _ _ (by omega)
    have hProd : factor ≤ factor*(factor^degree) := Nat.le_mul_of_pos_right _ (by omega)
    have hPow' : factor^degree ≤ factor*(factor^degree) := Nat.le_mul_of_pos_left _ (by omega)
    have hExtra : 1 ≤ factor*(factor^degree) := hPow.trans hPow'
    have hLinear : 2*(n+1)+2*(answer+1)+4+1 ≤ factor^(degree+2) := by
      calc
        _ ≤ 10*(factor*(factor^degree)) := by omega
        _ ≤ factor^(degree+2) := by
          rw [pow_add,pow_two]
          calc
            _ ≤ factor*(factor*(factor^degree)) := Nat.mul_le_mul_right _ hf
            _ = _ := by ac_rfl
    have hBudget : 1+budget n answer ≤ factor^(degree+3) := by
      calc
        _ ≤ budget n answer+(n+1) := by omega
        _ = (n+1)*(2*(n+1)+2*(answer+1)+4+1) := by unfold budget; ring
        _ ≤ factor*factor^(degree+2) := Nat.mul_le_mul hN hLinear
        _ = _ := (pow_succ' _ _).symm
    have hBound : 1+budget n answer ≤ ((unary n).length+offset)^exponent := by
      apply hBudget.trans
      rw [show (unary n).length = n by simp [unary],show exponent = 2*(degree+3) from rfl,pow_mul]
      apply Nat.pow_le_pow_left _ _
      rw [pow_two]
      exact Nat.mul_le_mul (by dsimp [offset]; omega) (by dsimp [offset]; omega)
    let h := weaken (fullRun base growth n hBase hGrowth) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime := h.steps_le_m
    exact ⟨t,by omega,final answer,he,rfl,rfl⟩
  obtain ⟨f,hf,hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output (program base growth) .start
    offset exponent none (Equiv.refl Bool) (Equiv.refl Bool) unary out (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (unary n) = store n 0 0 0 := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,live,cfg,hInit] using hClock n)
  exact ⟨f,hf,hs⟩

end QSampVerif.UnaryCeilingPower
