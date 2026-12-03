import Theorems.Lem_QSampVerif_TriorthogonalHonestPhysicalTreeMass

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.TrapCode

open QAlgorithms CCZInjection TriorthogonalCCZ
open scoped Classical

/-- Positions in the actual circuit that consume a distilled CCZ triple.
Hadamards retain their own directly supplied two-block resources. -/
abbrev CCZGateSlot (A : Type) {n : ℕ} : RealInstr n → Type
  | .h _ => Unit
  | .ccz _ _ _ => A

abbrev CCZGateSlots (A : Type) {n : ℕ} : List (RealInstr n) → Type
  | [] => Unit
  | g :: gs => CCZGateSlot A g × CCZGateSlots A gs

noncomputable instance cczGateSlotsFintype {A : Type} [Fintype A] {n : ℕ}
    (gs : List (RealInstr n)) : Fintype (CCZGateSlots A gs) := by
  induction gs with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons g gs ih =>
    letI := ih
    cases g
    · exact inferInstanceAs (Fintype (Unit × CCZGateSlots A gs))
    · exact inferInstanceAs (Fintype (A × CCZGateSlots A gs))

private def replaceMagicKeys {v : ℕ} (resource : NativeUseKeys v) (k : RegisterKeys v 3) : NativeUseKeys v
  | .inl i => if h : i.val < 3 then k ⟨i.val,h⟩ else resource (useWire i)
  | .inr s => resource (.inr s)

private theorem replaceMagicKeys_magic {v : ℕ} (resource : NativeUseKeys v) (k : RegisterKeys v 3) :
    replaceMagicKeys resource k ∘ useWire ∘ Fin.castAdd 3 = k := by
  funext i
  exact dif_pos i.isLt

/-- Prepare all assigned magic trees from their actual raw outcomes and
physical trace coordinates, then install the resulting endpoint keys and
ciphertext columns in the original evaluator. -/
noncomputable def loadNativeMagicTrees {v n d : ℕ} (π : Equiv.Perm (Positions v)) :
    {gs : List (RealInstr n)} → HonestCircuitResources v n gs → CCZGateSlots (HonestCCZTree v d) gs →
      CCZGateSlots (HonestCCZTreeReports v d) gs → CCZGateSlots (HonestCCZTreeDiscarded v d) gs →
      Option (HonestCircuitResources v n gs × NativeMagicColumns v gs)
  | _, .nil, _, _, _ => some (.nil,())
  | _, .cons (.hadamard i p q) rest, trees, raw, e => do
    let tail ← loadNativeMagicTrees π rest trees.2 raw.2 e.2
    return (.cons (.hadamard i p q) tail.1, ((),tail.2))
  | _, .cons (.ccz a b c ab ac bc split tr aux pads) rest, trees, raw, e => do
    let head ← honestCCZTreePhysical π trees.1 raw.1 e.1
    let tail ← loadNativeMagicTrees π rest trees.2 raw.2 e.2
    return (.cons (.ccz a b c ab ac bc split tr aux (replaceMagicKeys pads head.1)) tail.1, (head.2,tail.2))

/-- The verifier's actual classical preparation trace and amplitude
coefficients, on the same raw tuples as `loadNativeMagicTrees`. -/
noncomputable def loadNativeMagicTrace {v n d : ℕ} (π : Equiv.Perm (Positions v)) :
    {gs : List (RealInstr n)} → HonestCircuitResources v n gs → CCZGateSlots (HonestCCZTree v d) gs →
      CCZGateSlots (HonestCCZTreeReports v d) gs → Option (HonestCircuitResources v n gs × NativeMagicWeights gs)
  | _, .nil, _, _ => some (.nil,())
  | _, .cons (.hadamard i p q) rest, trees, raw => do
    let tail ← loadNativeMagicTrace π rest trees.2 raw.2
    return (.cons (.hadamard i p q) tail.1, ((),tail.2))
  | _, .cons (.ccz a b c ab ac bc split tr aux pads) rest, trees, raw => do
    let head ← honestCCZTreeTrace π trees.1 raw.1
    let tail ← loadNativeMagicTrace π rest trees.2 raw.2
    return (.cons (.ccz a b c ab ac bc split tr aux (replaceMagicKeys pads head.1)) tail.1, (head.2,tail.2))

universe u

private theorem bindSome {A B : Type u} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl
private theorem bindNone {A B : Type u} (f : A → Option B) : (none >>= f) = none := rfl

private theorem productEnv_weight {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℂ) (g : B → ℂ) (hf : (∑ a, ‖f a‖ ^ 2) = 1) (hg : (∑ b, ‖g b‖ ^ 2) = 1) :
    (∑ z : A × B, ‖f z.1 * g z.2‖ ^ 2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, hf, hg, mul_one]

/-- At a fixed original preparation history, the literal loaded columns have
exactly the traced preparation coefficients and an independent normalized
physical environment. The loaded native circuit has the original gate order
and uses the resulting three keys at each controlled-controlled-Z site. -/
theorem loadNativeMagicTrees_factor {v n d : ℕ} (π : Equiv.Perm (Positions v))
    {gs : List (RealInstr n)} (P : HonestCircuitResources v n gs)
    (trees : CCZGateSlots (HonestCCZTree v d) gs) (raw : CCZGateSlots (HonestCCZTreeReports v d) gs) :
    match loadNativeMagicTrace π P trees raw with
    | none => ∀ e, loadNativeMagicTrees π P trees raw e = none
    | some out => ∃ env : CCZGateSlots (HonestCCZTreeDiscarded v d) gs → ℂ,
      (∑ e, ‖env e‖ ^ 2) = 1 ∧
      ∀ e, ∃ weights : NativeMagicWeights gs,
        nativeMagicWeight gs weights = nativeMagicWeight gs out.2 * env e ∧
        loadNativeMagicTrees π P trees raw e = some (out.1,out.1.scaledMagic π weights) := by
  induction P with
  | nil =>
    refine ⟨fun _ => 1, by simp, fun e => ⟨(), by simp [nativeMagicWeight], rfl⟩⟩
  | @cons g gs S rest ih =>
    have hRest := ih trees.2 raw.2
    cases hTail : loadNativeMagicTrace π rest trees.2 raw.2 with
    | none =>
      rw [hTail] at hRest
      cases S with
      | hadamard i p q =>
        simp only [loadNativeMagicTrace, hTail,bindNone]
        intro e
        simp only [loadNativeMagicTrees,hRest e.2,bindNone]
      | ccz a b c ab ac bc split tr aux pads =>
        cases hh : honestCCZTreeTrace π trees.1 raw.1
        · simp only [loadNativeMagicTrace,hh,bindNone]
          have hHead := honestCCZTreePhysical_certificate π trees.1 raw.1
          rw [hh] at hHead
          intro e
          simp only [loadNativeMagicTrees,hHead e.1,bindNone]
        · simp only [loadNativeMagicTrace,hh,hTail,bindSome,bindNone]
          intro e
          simp only [loadNativeMagicTrees,hRest e.2,bindNone]
          cases honestCCZTreePhysical π trees.1 raw.1 e.1 <;> rfl
    | some tail =>
      rw [hTail] at hRest
      obtain ⟨tailEnv,hTailNorm,hTailPhysical⟩ := hRest
      cases S with
      | hadamard i p q =>
        simp only [loadNativeMagicTrace,hTail,bindSome]
        refine ⟨fun e => tailEnv e.2,?_,?_⟩
        · change (∑ e : Unit × CCZGateSlots (HonestCCZTreeDiscarded v d) gs, ‖tailEnv e.2‖ ^ 2) = 1
          rw [Fintype.sum_prod_type]
          simp only [hTailNorm,Fintype.sum_unique]
        · intro e
          obtain ⟨w,hw,hp⟩ := hTailPhysical e.2
          refine ⟨((),w),?_,?_⟩
          · change 1 * nativeMagicWeight gs w = (1 * nativeMagicWeight gs tail.2) * tailEnv e.2
            simpa only [one_mul] using hw
          · simp only [loadNativeMagicTrees,hp,bindSome]
            rfl
      | ccz a b c ab ac bc split tr aux pads =>
        have hHead := honestCCZTreePhysical_certificate π trees.1 raw.1
        cases hh : honestCCZTreeTrace π trees.1 raw.1 with
        | none =>
          simp only [loadNativeMagicTrace,hh,bindNone]
          rw [hh] at hHead
          intro e
          simp only [loadNativeMagicTrees,hHead e.1,bindNone]
        | some head =>
          rw [hh] at hHead
          obtain ⟨headEnv,hHeadNorm,hHeadPhysical⟩ := hHead
          simp only [loadNativeMagicTrace,hh,hTail,bindSome]
          refine ⟨fun e => headEnv e.1 * tailEnv e.2,productEnv_weight headEnv tailEnv hHeadNorm hTailNorm,?_⟩
          intro e
          obtain ⟨w,hw,hp⟩ := hTailPhysical e.2
          refine ⟨(head.2 * headEnv e.1,w),?_,?_⟩
          · change (head.2 * headEnv e.1) * nativeMagicWeight gs w =
              (head.2 * nativeMagicWeight gs tail.2) * (headEnv e.1 * tailEnv e.2)
            rw [hw]
            ring
          · simp only [loadNativeMagicTrees,hHeadPhysical e.1,hp,bindSome]
            change some (_,( (head.2 * headEnv e.1) • authenticatedMagicColumn π head.1,
              tail.1.scaledMagic π w)) = some (_,( (head.2 * headEnv e.1) •
                authenticatedMagicColumn π (replaceMagicKeys pads head.1 ∘ useWire ∘ Fin.castAdd 3),
                tail.1.scaledMagic π w))
            rw [replaceMagicKeys_magic]

/-- The physical accepted weight of one preparation history before
running the evaluator. -/
noncomputable def nativeMagicTraceWeight {v n : ℕ} {gs : List (RealInstr n)}
    (trace : Option (HonestCircuitResources v n gs × NativeMagicWeights gs)) : ℝ :=
  trace.elim 0 (fun out => ‖nativeMagicWeight gs out.2‖ ^ 2)

/-- Every disjoint magic resource tree was prepared with its actual reports.
Combining them preserves accepted mass one. -/
theorem loadNativeMagicTrace_totalWeight {v n d : ℕ} (π : Equiv.Perm (Positions v))
    {gs : List (RealInstr n)} (P : HonestCircuitResources v n gs)
    (trees : CCZGateSlots (HonestCCZTree v d) gs) :
    (∑ raw, nativeMagicTraceWeight (loadNativeMagicTrace π P trees raw)) = 1 := by
  induction P with
  | nil =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | @cons g gs S rest ih =>
    cases S with
    | hadamard a p q =>
      rw [Fintype.sum_prod_type]
      have h (u : Unit) (r : CCZGateSlots (HonestCCZTreeReports v d) gs) :
          nativeMagicTraceWeight (loadNativeMagicTrace π (.cons (.hadamard a p q) rest) trees (u,r)) =
            nativeMagicTraceWeight (loadNativeMagicTrace π rest trees.2 r) := by
        cases hr : loadNativeMagicTrace π rest trees.2 r
        · simp only [loadNativeMagicTrace, hr, bindNone]
          rfl
        · simp only [loadNativeMagicTrace, hr, bindSome, nativeMagicTraceWeight, Option.elim_some]
          change ‖(1 : ℂ) * _‖ ^ 2 = _
          rw [one_mul]
      simp only [h, ih, Fintype.sum_unique]
    | ccz a b c ab ac bc split tr aux pads =>
      rw [Fintype.sum_prod_type]
      have h (s : HonestCCZTreeReports v d) (r : CCZGateSlots (HonestCCZTreeReports v d) gs) :
          nativeMagicTraceWeight
              (loadNativeMagicTrace π (.cons (.ccz a b c ab ac bc split tr aux pads) rest) trees (s,r)) =
            acceptedTraceWeight (honestCCZTreeTrace π trees.1 s) *
              nativeMagicTraceWeight (loadNativeMagicTrace π rest trees.2 r) := by
        cases hh : honestCCZTreeTrace π trees.1 s <;> cases ht : loadNativeMagicTrace π rest trees.2 r <;>
          simp only [loadNativeMagicTrace,hh,ht,bindNone,bindSome,nativeMagicTraceWeight,
            acceptedTraceWeight, Option.elim_some,Option.elim_none, zero_mul,mul_zero]
        change ‖(_ : ℂ) * _‖ ^ 2 = _
        rw [norm_mul, mul_pow]
        rfl
      simp only [h, ← Finset.mul_sum, ih, mul_one, honestCCZTreeTrace_totalWeight]

end QSampVerif.TrapCode
