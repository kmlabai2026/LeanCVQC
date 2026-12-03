import Theorems.Lem_QSampVerif_CCZNativeLayerHistoryFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode
open scoped Classical

private abbrev B (s : Fin 11) := Qubits (nativeUseWorkingCount s)
private abbrev F (k : ℕ) := ∀ i : Fin 14, B (nativeUseLayerStage k i)

private theorem groupedTrajectory_transport (b : UseDecodedRecord) (φ : Qubits 6 → Unit → ℂ)
    {s t : Fin 11} (h : s = t) (z : B s) :
    nativeUseGroupedLogicalTrajectory b φ s z () =
      nativeUseGroupedLogicalTrajectory b φ t (cast (congrArg B h) z) () := by
  cases h
  rfl

private theorem prod_at (i : Fin 14) (f : Fin 14 → ℂ) :
    (∏ j, f j) = (∏ j : {j : Fin 14 // j ≠ i}, f j.1) * f i := by
  rw [Fintype.prod_eq_prod_compl_mul i]
  exact congrArg (· * f i) (Finset.prod_subtype ({i}ᶜ) (fun j => by simp) f)

/-- A chosen set of local starting amplitudes runs through ten logical
cuts in each addressed coordinate, keeping all other coordinates fixed. -/
private theorem nativeUseLayerGroupedLogicalStep_product {Ref : Type*}
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (φ : Fin 14 → Qubits 6 → Unit → ℂ) (c : Ref → ℂ) :
    nativeUseLayerGroupedLogicalStep b k
      (fun x r => c r * ∏ i, nativeUseGroupedLogicalTrajectory (b i) (φ i) (nativeUseLayerStage k i) (x i) ()) =
      fun x r => c r * ∏ i, nativeUseGroupedLogicalTrajectory (b i) (φ i) (nativeUseLayerStage (k.val+1) i) (x i) () := by
  funext x r
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let A := {j : Fin 14 // j ≠ i}
  let active (a : B s.castSucc) : B (nativeUseLayerStage k i) :=
    cast (congrArg B (nativeUseLayerStage_before k).symm) a
  let out : B s.succ := cast (congrArg B (nativeUseLayerStage_after k)) (x i)
  let rest (j : A) : B (nativeUseLayerStage k j.1) :=
    cast (congrArg B (nativeUseLayerStage_other k j.1 j.2)) (x j.1)
  let E := Equiv.piSplitAt i (fun j => B (nativeUseLayerStage k j))
  let input (a : B s.castSucc) := E.symm (active a,rest)
  let φactive (a : B s.castSucc) := nativeUseGroupedLogicalTrajectory (b i) (φ i) s.castSucc a
  let C := c r * ∏ j : A,
    nativeUseGroupedLogicalTrajectory (b j.1) (φ j.1) (nativeUseLayerStage (k.val+1) j.1) (x j.1) ()
  have hIn (a : B s.castSucc) :
      (c r * ∏ j, nativeUseGroupedLogicalTrajectory (b j) (φ j) (nativeUseLayerStage k j) (input a j) ()) =
        C * φactive a () := by
    have hactive : input a i = active a := congrArg Prod.fst (E.apply_symm_apply (active a,rest))
    have hrest := congrArg Prod.snd (E.apply_symm_apply (active a,rest))
    rw [prod_at i, hactive]
    have hn : (∏ j : A, nativeUseGroupedLogicalTrajectory (b j.1) (φ j.1)
          (nativeUseLayerStage k j.1) (input a j.1) ()) =
        ∏ j : A, nativeUseGroupedLogicalTrajectory (b j.1) (φ j.1)
          (nativeUseLayerStage (k.val+1) j.1) (x j.1) () := by
      apply Finset.prod_congr rfl
      intro j _
      have hAt : input a j.1 = rest j := congrFun hrest j
      rw [hAt]
      exact (groupedTrajectory_transport (b j.1) (φ j.1) (nativeUseLayerStage_other k j.1 j.2) (x j.1)).symm
    rw [hn]
    have ha := groupedTrajectory_transport (b i) (φ i) (nativeUseLayerStage_before k).symm a
    rw [← ha]
    exact (mul_assoc _ _ _).symm
  have hInput : (fun (a : B s.castSucc) (t : Unit) =>
      c r * ∏ j, nativeUseGroupedLogicalTrajectory (b j) (φ j) (nativeUseLayerStage k j) (input a j) ()) =
        fun a (_ : Unit) => C * φactive a () := by
    funext a t
    exact hIn a
  rw [prod_at i]
  have hWhen := nativeUseGroupedLogicalStep_mulRef (b i) s
    (fun a t => c t * ∏ j, nativeUseGroupedLogicalTrajectory (b j) (φ j) (nativeUseLayerStage k j) (input a j) ())
    (fun _ : Unit => r) (fun _ => 1)
  have hAtR := congrFun (congrFun hWhen out) ()
  simp only [one_mul] at hAtR
  change nativeUseGroupedLogicalStep (b i) s
      (fun a t => c t * ∏ j, nativeUseGroupedLogicalTrajectory (b j) (φ j) (nativeUseLayerStage k j) (input a j) ())
      out r = _
  rw [← hAtR, hInput]
  have hStep := congrFun (congrFun (nativeUseGroupedLogicalStep_mulRef (b i) s φactive
    (fun _ : Unit => ()) (fun _ => C)) out) ()
  rw [hStep, ← nativeUseGroupedLogicalTrajectory_succ]
  have hOutput := groupedTrajectory_transport (b i) (φ i) (nativeUseLayerStage_after k) (x i)
  rw [← hOutput]
  exact mul_assoc _ _ _

private theorem nativeUseLayerGroupedLogicalStep_sum {Ref T : Type*} [Fintype T]
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) (φ : T → F k → Ref → ℂ) :
    nativeUseLayerGroupedLogicalStep b k (fun x r => ∑ t, φ t x r) =
      fun x r => ∑ t, nativeUseLayerGroupedLogicalStep b k (φ t) x r := by
  funext x r
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := Equiv.piSplitAt i (fun j => B (nativeUseLayerStage k j))
  let rest (j : {j : Fin 14 // j ≠ i}) : B (nativeUseLayerStage k j.1) :=
    cast (congrArg B (nativeUseLayerStage_other k j.1 j.2)) (x j.1)
  let out : B s.succ := cast (congrArg B (nativeUseLayerStage_after k)) (x i)
  let input (a : B s.castSucc) :=
    E.symm (cast (congrArg B (nativeUseLayerStage_before k).symm) a,rest)
  let f (t : T) (a : B s.castSucc) := φ t (input a)
  have h := nativeUseGroupedLogicalStep_weightedSum (b i) s f (id : Ref → Ref) (fun _ _ => 1)
  change nativeUseGroupedLogicalStep (b i) s (fun a r => ∑ t, f t a r) out r =
    ∑ t, nativeUseGroupedLogicalStep (b i) s (f t) out r
  simpa only [id_eq,one_mul] using congrFun (congrFun h out) r

/-- Linear combinations of independently supplied local inputs propagate
coherently, so the chronological fourteen-invocation action permits an
entangled input with arbitrary complex amplitude across the data rows. -/
theorem nativeUseLayerLogicalTrajectory_sum_product {Ref T : Type*} [Fintype T]
    (b : Fin 14 → UseDecodedRecord) (φ : T → Fin 14 → Qubits 6 → Unit → ℂ)
    (c : T → Ref → ℂ) (k : ℕ) (hk : k ≤ 14*10) :
    nativeUseLayerLogicalTrajectory b (fun x r => ∑ t, c t r *
      ∏ i, nativeUseGroupedLogicalTrajectory (b i) (φ t i) (nativeUseLayerStage 0 i) (x i) ()) k =
      fun x r => ∑ t, c t r *
        ∏ i, nativeUseGroupedLogicalTrajectory (b i) (φ t i) (nativeUseLayerStage k i) (x i) () := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcut : k < 14*10 := hk
    rw [nativeUseLayerLogicalTrajectory, dif_pos hcut, ih (Nat.le_of_lt hcut),
      nativeUseLayerGroupedLogicalStep_sum]
    funext x r
    apply Finset.sum_congr rfl
    intro t _
    exact congrFun (congrFun (nativeUseLayerGroupedLogicalStep_product b ⟨k,hcut⟩ (φ t) (c t)) x) r

end QSampVerif.CCZInjection
