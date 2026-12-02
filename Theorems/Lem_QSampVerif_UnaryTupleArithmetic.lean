import Theorems.Lem_QSampVerif_UnaryClippedDifference
import Theorems.Lem_QSampVerif_RepeatEmitter

set_option autoImplicit false

namespace QSampVerif.UnaryTupleArithmetic

open QAlgorithms.Complexity

/-- Common input convention for the wire arithmetic of a circuit generator. -/
def input {k : ℕ} (a : Fin k → ℕ) : Str :=
  tup (List.ofFn (fun i => unary (a i)))

/-- A polynomial-time string program presenting a number in unary on the
specified tuple inputs. -/
def HasProgram {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ a, p (input a) = unary (f a)

theorem constant {k : ℕ} (n : ℕ) : HasProgram (fun _ : Fin k → ℕ => n) := by
  refine ⟨StringTransducers.rewriteBits (unary n) [] (fun _ => []),
    StringTransducers.rewriteBits_polytime _ _ _, fun a => ?_⟩
  simp [StringTransducers.rewriteBits]

theorem argument {k : ℕ} (i : Fin k) : HasProgram (fun a => a i) := by
  obtain ⟨p, hp, hSpec⟩ := TupleFieldEmitter.extractField_polytime i.val
  refine ⟨p, hp, fun a => ?_⟩
  let fields := List.ofFn (fun j => unary (a j))
  have hi : i.val < fields.length := by simp [fields]
  have hBefore : (fields.take i.val).length = i.val := by simp [Nat.min_eq_left hi.le]
  have hSplit : fields = fields.take i.val ++ fields[i.val] :: fields.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  change p (tup fields) = _
  conv_lhs => rw [hSplit]
  rw [tup, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  change p (tup (fields.take i.val) ++ selfDelim fields[i.val] ++ tup (fields.drop (i.val + 1))) = _
  rw [hSpec (fields.take i.val) hBefore]
  simp [fields]

theorem add {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => f a + g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  refine ⟨fun w => p w ++ q w, hp.append hq, fun a => ?_⟩
  change p (input a) ++ q (input a) = _
  rw [hpSpec, hqSpec]
  exact (List.replicate_add (f a) (g a) true).symm

private theorem countSeparator_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    PolyTimeComputable (fun w => f w ++ [false]) := by
  have he : StringTransducers.rewriteBits [] [false] (fun b => [b]) ∘ f = fun w => f w ++ [false] := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← he]
  exact (StringTransducers.rewriteBits_polytime ..).comp hf

theorem sub {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => f a - g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  obtain ⟨op, hOp, hSpec⟩ := UnaryClippedDifference.subtract_polytime true
  refine ⟨op ∘ (fun w => (p w ++ [false]) ++ q w), hOp.comp ((countSeparator_polytime hp).append hq),
    fun a => ?_⟩
  simp only [Function.comp_apply, hpSpec, hqSpec]
  exact hSpec (f a) (g a)

private theorem repeatUnary (a b : ℕ) :
    RepeatEmitter.repeatPayload a (unary b) = unary (a * b) := by
  exact List.flatten_replicate_replicate

theorem mul {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => f a * g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  obtain ⟨op, hOp, hSpec⟩ := RepeatEmitter.repeatPayload_polytime
  refine ⟨op ∘ (fun w => (p w ++ [false]) ++ q w), hOp.comp ((countSeparator_polytime hp).append hq),
    fun a => ?_⟩
  simp only [Function.comp_apply, hpSpec, hqSpec]
  exact (hSpec (f a) (unary (g a))).trans (repeatUnary _ _)

theorem min {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g) :
    HasProgram (fun a => Min.min (f a) (g a)) := by
  have h : (fun a => f a - (f a - g a)) = fun a => Min.min (f a) (g a) := by
    funext a
    omega
  rw [← h]
  exact sub hf (sub hf hg)

theorem ifLt {k : ℕ} {f g u v : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g)
    (hu : HasProgram u) (hv : HasProgram v) : HasProgram (fun a => if f a < g a then u a else v a) := by
  let mask := fun a => Min.min 1 (g a - f a)
  have hm : HasProgram mask := min (constant 1) (sub hg hf)
  have h : (fun a => mask a * u a + (1 - mask a) * v a) = fun a => if f a < g a then u a else v a := by
    funext a
    by_cases ha : f a < g a
    · have h1 : mask a = 1 := by dsimp [mask]; omega
      simp [ha, h1]
    · have h0 : mask a = 0 := by dsimp [mask]; omega
      simp [ha, h0]
  rw [← h]
  exact add (mul hm hu) (mul (sub (constant 1) hm) hv)

/-- A fixed number of polynomial-time field encoders can be paired into a
self-delimiting tuple without changing the input. -/
theorem tuple_polytime (fs : List (Str → Str)) (hf : ∀ f ∈ fs, PolyTimeComputable f) :
    PolyTimeComputable (fun w => tup (fs.map (fun f => f w))) := by
  induction fs with
  | nil =>
    have he : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ => [] := by
      funext w
      simp [StringTransducers.rewriteBits]
    change PolyTimeComputable (fun _ => [])
    rw [← he]
    exact StringTransducers.rewriteBits_polytime ..
  | cons f fs ih =>
    have hHead := StringTransducers.selfDelim_polytime.comp (hf f (List.mem_cons_self ..))
    have hTail := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    exact hHead.append hTail

/-- Repack a fixed tuple by evaluating one certified unary program per field. -/
theorem repack_polytime {k l : ℕ}
    (fields : Fin k → (Fin l → ℕ) → ℕ) (hFields : ∀ i, HasProgram (fields i)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ a, f (input a) = input (fun i => fields i a) := by
  choose p hp hs using hFields
  let emit := fun w => tup ((List.ofFn p).map (fun g => g w))
  have hEmit : PolyTimeComputable emit := by
    apply tuple_polytime
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact hp i
  refine ⟨emit, hEmit, fun a => ?_⟩
  change tup ((List.ofFn p).map (fun g => g (input a))) =
    tup (List.ofFn (fun i => unary (fields i a)))
  simp [List.map_ofFn, Function.comp_def, hs]

theorem reindex {k l : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : HasProgram f)
    (fields : Fin k → (Fin l → ℕ) → ℕ) (hFields : ∀ i, HasProgram (fields i)) :
    HasProgram (fun a => f (fun i => fields i a)) := by
  obtain ⟨body, hBody, hSpec⟩ := hf
  obtain ⟨emit, hEmit, he⟩ := repack_polytime fields hFields
  refine ⟨body ∘ emit, hBody.comp hEmit, fun a => ?_⟩
  change body (emit (input a)) = _
  rw [he, hSpec]

end QSampVerif.UnaryTupleArithmetic
