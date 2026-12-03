import Theorems.Lem_QSampVerif_HNNativeBellKernel
import Theorems.Lem_QSampVerif_HNBellLocalCompleteness
import Theorems.Lem_QSampVerif_HNBasisEPRProduct

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem pair_sum_zero {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (f : Qubits n → ℂ)
    (h : ∀ x : Qubits n, ∑ z : Bool × Bool,
      f (Function.update (Function.update x p z.1) q z.2) = 0) :
    ∑ x, f x = 0 := by
  let Rest := { j : Fin n // j ≠ p ∧ j ≠ q } → Bool
  let base (r : Rest) : Qubits n := fun j => if hj : j ≠ p ∧ j ≠ q then r ⟨j, hj⟩ else false
  let e : Qubits n ≃ Rest × (Bool × Bool) :=
    { toFun := fun x => (fun j => x j, (x p, x q))
      invFun := fun r => Function.update (Function.update (base r.1) p r.2.1) q r.2.2
      left_inv := by
        intro x
        funext j
        by_cases hjp : j = p
        · subst j
          exact (Function.update_of_ne hpq _ _).trans (Function.update_self ..)
        · by_cases hjq : j = q
          · subst j
            exact Function.update_self ..
          · dsimp only
            rw [Function.update_of_ne hjq, Function.update_of_ne hjp]
            exact dif_pos ⟨hjp, hjq⟩
      right_inv := by
        rintro ⟨r, a, b⟩
        apply Prod.ext
        · funext j
          dsimp only
          rw [Function.update_of_ne j.property.2, Function.update_of_ne j.property.1]
          exact dif_pos j.property
        · apply Prod.ext
          · exact (Function.update_of_ne hpq _ _).trans (Function.update_self ..)
          · exact Function.update_self .. }
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro r _
  exact h (base r)

private abbrev prefix11 : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit
private abbrev sourcePrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)

def edge (shifted : Bool) (i : Fin 4) (bit : Bool) : Fin 11 :=
  sourcePrefix (if bit then (pairWire shifted i).2 else (pairWire shifted i).1)

private theorem edge_phys (shifted : Bool) (i : Fin 4) (b : Bool) :
    prefix11 (edge shifted i b) = bellEdgeBank fixedBasisLayout shifted (i, b) := by
  cases b <;> rfl

private theorem edge_ne (shifted : Bool) (r s : Fin 4) (a b : Bool) (h : (r, a) ≠ (s, b)) :
    edge shifted r a ≠ edge shifted s b := by
  intro he
  have hf := congrArg prefix11 he
  rw [edge_phys, edge_phys] at hf
  exact h ((bellEdgeBank fixedBasisLayout shifted).injective hf)

private theorem auxiliaryBasis_at (i : Qubits 11) (j : Fin 11) :
    auxiliaryBasis basisBodyFit i (prefix11 j) = i j :=
  Steane.replaceBits_inside prefix11 (fun _ => false) i j

private theorem auxiliaryBasis_edge (i : Qubits 11) (s : Bool) (r : Fin 4) (b : Bool) :
    auxiliaryBasis basisBodyFit i (bellEdgeBank fixedBasisLayout s (r, b)) = i (edge s r b) := by
  rw [← edge_phys, auxiliaryBasis_at]

/-- Expected copied Bell outcomes at the native physical report wires. -/
def bellCopied (s : Bool) (x : Qubits secondBodyWidth) : Prop :=
  x ∘ fixedBasisLayout.report = fun i => ((bellRoute s i).map (x ∘ fixedBasisLayout.data)).getD false

private def bellPreserved (s : Bool) (x : Qubits secondBodyWidth) (i : Qubits 11) : Prop :=
  ∀ j, (¬∃ r : Fin 4, ∃ b, bellEdgeBank fixedBasisLayout s (r, b) = j) →
    Steane.replaceBits fixedBasisLayout.report x (fun _ => false) j = auxiliaryBasis basisBodyFit i j

/-- The full Bell response has the exact four-edge kernel, the copied
physical report mask and clean spectator constraints. -/
theorem bellSeed_entry (s : Bool) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x i =
      if bellCopied s x ∧ bellPreserved s x i then
        ∏ r : Fin 4, bellKernel
          (x (bellEdgeBank fixedBasisLayout s (r, false))) (x (bellEdgeBank fixedBasisLayout s (r, true)))
          (i (edge s r false)) (i (edge s r true))
      else 0 := by
  rw [nativeSeedMatrix_apply]
  have hZero (z : Qubits secondBodyWidth) (j : Fin 9) (hj : z (fixedBasisLayout.report j) = true) :
      auxiliarySeed basisBodyFit (Pi.single i 1) z = 0 := by
    apply if_neg
    intro h
    have hWire : 11 ≤ (fixedBasisLayout.report j).val := by change 11 ≤ 12 + j.val; omega
    have hBit := h (fixedBasisLayout.report j) hWire
    rw [hj] at hBit
    exact Bool.noConfusion hBit
  rw [bellCircuit_run fixedBasisLayout s _ hZero, auxiliarySeed_single, rotatedBell_single]
  have hData (d : Fin 9) :
      Steane.replaceBits fixedBasisLayout.report x (fun _ => false) (fixedBasisLayout.data d) =
        x (fixedBasisLayout.data d) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => fixedBasisLayout.disjoint d j hj.symm)
  have hFirst (r : Fin 4) :
      auxiliaryBasis basisBodyFit i (fixedBasisLayout.data (pairWire s r).1) = i (edge s r false) :=
    auxiliaryBasis_edge i s r false
  have hSecond (r : Fin 4) :
      auxiliaryBasis basisBodyFit i (fixedBasisLayout.data (pairWire s r).2) = i (edge s r true) :=
    auxiliaryBasis_edge i s r true
  simp only [hData, hFirst, hSecond, bellEdgeBank_first, bellEdgeBank_second]
  unfold bellCopied bellPreserved
  split_ifs <;> first | rfl | tauto

theorem bellSeed_uncopied (s : Bool) (x : Qubits secondBodyWidth) (i : Qubits 11)
    (h : ¬ bellCopied s x) : nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x i = 0 := by
  rw [bellSeed_entry, if_neg (fun hx => h hx.1)]

private theorem hMat_star (a b : Bool) : star (hMat a b) = hMat a b := by
  cases a <;> cases b <;> simp [hMat]

private theorem local_kernel_sum (w z : Axis) (x y u v : Bool) :
    (∑ a : Bool × Bool,
      bobLocalMeasurement w u a.1 * bobLocalMeasurement z v a.2 * star (bellKernel x y a.1 a.2)) =
    bellPairOverlap x y w z u v := by
  rw [Fintype.sum_prod_type]
  unfold bellPairOverlap
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (xor y a)]
  · have hx : xor (xor y a) a = y := by cases y <;> cases a <;> rfl
    simp only [bellKernel, hx, if_true, hMat_star]
  · intro b _ hb
    have hx : y ≠ xor b a := by
      intro h
      have he : xor (xor b a) a = b := by cases b <;> cases a <;> rfl
      exact hb (he.symm.trans (congrArg (fun v => xor v a) h.symm))
    simp only [bellKernel, if_neg hx, star_zero, mul_zero]
  · simp

/-- One forbidden edge already forces the exact full-register EPR amplitude
to vanish. Summing over its two live input bits leaves every other matrix
entry and the fixed workspace constraints unchanged. -/
theorem bellBasis_overlap_zero (s : Bool) (b : Basis 9) (x : Qubits secondBodyWidth)
    (v : Qubits 11) (r : Fin 4)
    (hEdge : bellPairOverlap
      (x (bellEdgeBank fixedBasisLayout s (r, false))) (x (bellEdgeBank fixedBasisLayout s (r, true)))
      (axes b (pairWire s r).1) (axes b (pairWire s r).2)
      (v (edge s r false)) (v (edge s r true)) = 0) :
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)
      (nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s))
      (nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)) (basisOutcome v) x = 0 := by
  let p := edge s r false
  let q := edge s r true
  let hPQ : p ≠ q := edge_ne s r r false true (fun he => Bool.false_ne_true (congrArg Prod.snd he))
  let K (i : Qubits 11) (k : Fin 4) := bellKernel
    (x (bellEdgeBank fixedBasisLayout s (k, false))) (x (bellEdgeBank fixedBasisLayout s (k, true)))
    (i (edge s k false)) (i (edge s k true))
  let V (i : Qubits 11) (j : Fin 11) := basisLocal b j (v j) (i j)
  let U := nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s)
  let W := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
  let setPair (i : Qubits 11) (z : Bool × Bool) :=
    Function.update (Function.update i p z.1) q z.2
  have hOff (i : Qubits 11) (z : Bool × Bool) (j : Fin 11)
      (hp : j ≠ p) (hq : j ≠ q) : setPair i z j = i j := by
    unfold setPair
    rw [Function.update_of_ne hq, Function.update_of_ne hp]
  have hSpec (i : Qubits 11) (z : Bool × Bool) (j : Fin secondBodyWidth)
      (hj : ¬∃ a : Fin 4, ∃ b, bellEdgeBank fixedBasisLayout s (a, b) = j) :
      auxiliaryBasis basisBodyFit (setPair i z) j = auxiliaryBasis basisBodyFit i j := by
    by_cases hJ : ∃ d, prefix11 d = j
    · obtain ⟨d, rfl⟩ := hJ
      rw [auxiliaryBasis_at, auxiliaryBasis_at]
      apply hOff
      · intro he
        exact hj ⟨r, false, (edge_phys s r false).symm.trans (congrArg prefix11 he.symm)⟩
      · intro he
        exact hj ⟨r, true, (edge_phys s r true).symm.trans (congrArg prefix11 he.symm)⟩
    · exact (Steane.replaceBits_outside prefix11 (fun _ => false) (setPair i z) j hJ).trans
        (Steane.replaceBits_outside prefix11 (fun _ => false) i j hJ).symm
  rw [eprOutput_apply]
  have hSum : (∑ i : Qubits 11, W (basisOutcome v) i * star (U x i)) = 0 := by
    apply pair_sum_zero p q hPQ
    intro i
    by_cases hc : bellCopied s x ∧ bellPreserved s x i
    · let R := (∏ j ∈ (Finset.univ.erase p).erase q, V i j) *
        star (∏ k ∈ Finset.univ.erase r, K i k)
      have hTerm (z : Bool × Bool) :
          let t := Function.update (Function.update i p z.1) q z.2
          W (basisOutcome v) t * star (U x t) =
            R * (bobLocalMeasurement (axes b (pairWire s r).1) (v p) z.1 *
              bobLocalMeasurement (axes b (pairWire s r).2) (v q) z.2 *
              star (bellKernel (x (bellEdgeBank fixedBasisLayout s (r, false)))
                (x (bellEdgeBank fixedBasisLayout s (r, true))) z.1 z.2)) := by
        intro t
        have hAt (j : Fin 11) (hp : j ≠ p) (hq : j ≠ q) : t j = i j := hOff i z j hp hq
        have hB : bellCopied s x ∧ bellPreserved s x t :=
          ⟨hc.1, fun j hj => (hc.2 j hj).trans (hSpec i z j hj).symm⟩
        have hP : t p = z.1 := (Function.update_of_ne hPQ _ _).trans (Function.update_self ..)
        have hQ : t q = z.2 := Function.update_self ..
        have hU : U x t = K t r * ∏ k ∈ Finset.univ.erase r, K i k := by
          change nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x t = _
          rw [bellSeed_entry, if_pos hB]
          change (∏ k : Fin 4, K t k) = _
          rw [← Finset.mul_prod_erase Finset.univ (K t) (Finset.mem_univ r)]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk' := (Finset.mem_erase.mp hk).1
          unfold K
          rw [hAt _ (edge_ne s k r false false (fun h => hk' (congrArg Prod.fst h)))
              (edge_ne s k r false true (fun h => Bool.false_ne_true (congrArg Prod.snd h))),
            hAt _ (edge_ne s k r true false (fun h => Bool.noConfusion (congrArg Prod.snd h)))
              (edge_ne s k r true true (fun h => hk' (congrArg Prod.fst h)))]
        have hW : W (basisOutcome v) t = V t p * (V t q * ∏ j ∈ (Finset.univ.erase p).erase q, V i j) := by
          change nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b) (basisOutcome v) t = _
          rw [basisSeed_tensor]
          change (∏ j : Fin 11, V t j) = _
          rw [← Finset.mul_prod_erase Finset.univ (V t) (Finset.mem_univ p),
            ← Finset.mul_prod_erase (Finset.univ.erase p) (V t) (Finset.mem_erase.mpr ⟨hPQ.symm, Finset.mem_univ _⟩)]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          have hq := (Finset.mem_erase.mp hj).1
          have hp := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          exact congrArg (basisLocal b j (v j)) (hAt j hp hq)
        have hp : basisLocal b p = bobLocalMeasurement (axes b (pairWire s r).1) :=
          basisLocal_bank b (pairWire s r).1
        have hq : basisLocal b q = bobLocalMeasurement (axes b (pairWire s r).2) :=
          basisLocal_bank b (pairWire s r).2
        rw [hU, hW]
        simp only [R, K, V, show edge s r false = p from rfl, show edge s r true = q from rfl, hP, hQ,
          hp, hq, star_mul]
        ring
      simp_rw [hTerm]
      rw [← Finset.mul_sum, local_kernel_sum, hEdge, mul_zero]
    · apply Finset.sum_eq_zero
      intro z _
      let t := Function.update (Function.update i p z.1) q z.2
      have hB : ¬ (bellCopied s x ∧ bellPreserved s x t) := by
        intro h
        exact hc ⟨h.1, fun j hj => (h.2 j hj).trans (hSpec i z j hj)⟩
      change W (basisOutcome v) t * star (U x t) = 0
      have hz : U x t = 0 := by
        change nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s) x t = _
        rw [bellSeed_entry, if_neg hB]
      rw [hz, star_zero, mul_zero]
  rw [hSum, mul_zero]

end

end QSampVerif.HNTest.NativeMeasurement
