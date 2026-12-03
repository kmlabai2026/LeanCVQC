import Theorems.Lem_QSampVerif_HNHonestFirstCircuit
import Theorems.Lem_QSampVerif_COCircuitInputLoading

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution NativeRoundSerializer
open NativeFiniteChoice
open scoped Classical

noncomputable section

private theorem alice_aux_wire (cap : ℕ) (i : Fin 11) :
    alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) (Fin.castLEEmb (by decide) i)) =
      Fin.castLEEmb (Nat.le_add_right 11 _) i := by
  let j := bodyWire secondBodyWidth (questionWires cap) (Fin.castLEEmb (by decide) i)
  have h : questionWires cap ≤ j.val ∧ j.val < questionWires cap + 11 := by
    change questionWires cap ≤ questionWires cap + i.val ∧ questionWires cap + i.val < questionWires cap + 11
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  change (if hi : questionWires cap ≤ j.val ∧ j.val < questionWires cap + 11 then
    Fin.castLEEmb (Nat.le_add_right 11 _) ⟨j.val - questionWires cap, _⟩ else Fin.natAdd 11 j) = _
  rw [dif_pos h]
  apply Fin.ext
  exact Nat.add_sub_cancel_left ..

private theorem alice_fresh_number (cap : ℕ) (i : Fin (secondCoreWidth cap))
    (h : ¬ (questionWires cap ≤ i.val ∧ i.val < questionWires cap + 11)) :
    11 ≤ (alicePlacement cap i).val := by
  have he : alicePlacement cap i = Fin.natAdd 11 i := dif_neg h
  rw [he]
  change 11 ≤ 11 + i.val
  omega

private theorem alice_selector_fresh (cap : ℕ) (i : Fin (questionWires cap)) :
    11 ≤ (alicePlacement cap (selectorWire secondBodyWidth (questionWires cap) i)).val := by
  apply alice_fresh_number
  intro h
  have h₁ : questionWires cap ≤ i.val := h.1
  omega

private theorem alice_scratch_fresh (cap : ℕ) (i : Fin (questionWires cap)) :
    11 ≤ (alicePlacement cap (cleanWire secondBodyWidth (questionWires cap) i)).val := by
  apply alice_fresh_number
  intro h
  have h₂ : questionWires cap + 22 + i.val < questionWires cap + 11 := h.2
  omega

private theorem alice_body_fresh (cap : ℕ) (i : Fin secondBodyWidth) (hi : 11 ≤ i.val) :
    11 ≤ (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)).val := by
  apply alice_fresh_number
  intro h
  have h₂ : questionWires cap + i.val < questionWires cap + 11 := h.2
  omega

private theorem initializedFiber (cap : ℕ) (ψ : QState 11) (x : Qubits (aliceWidth cap))
    (hOutside : ∀ j, (¬∃ i, alicePlacement cap i = j) → x j = false) :
    (fun y => auxiliarySeed (Nat.le_add_right 11 _) ψ (Steane.replaceBits (alicePlacement cap) x y)) =
      freshSecondState cap (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ) := by
  funext y
  let e := alicePlacement cap
  let n := secondBodyWidth
  let k := questionWires cap
  let z := Steane.replaceBits e x y
  let a := selectorWire n k
  let b := bodyWire n k
  let c := cleanWire n k
  have hInit : (∀ j : Fin (aliceWidth cap), 11 ≤ j.val → z j = false) ↔
      (∀ i, y (c i) = false) ∧ (y ∘ a = fun _ => false) ∧ (∀ i, 11 ≤ i.val → y (b i) = false) := by
    constructor
    · intro hz
      refine ⟨fun i => ?_, funext fun i => ?_, fun i hi => ?_⟩
      · exact (Steane.replaceBits_inside e x y (c i)).symm.trans
          (hz _ (alice_scratch_fresh cap i))
      · exact (Steane.replaceBits_inside e x y (a i)).symm.trans
          (hz _ (alice_selector_fresh cap i))
      · exact (Steane.replaceBits_inside e x y (b i)).symm.trans
          (hz _ (alice_body_fresh cap i hi))
    · rintro ⟨hc, ha, hb⟩ j hj
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        change Steane.replaceBits e x y (e i) = false
        rw [Steane.replaceBits_inside]
        rcases selector_body_clean_cover n k i with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [← ht]
          exact congrFun ha t
        · rw [← ht]
          apply hb
          by_contra hn
          have hl : t.val < 11 := by omega
          let s : Fin 11 := ⟨t.val, hl⟩
          have hT : Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) s = t := Fin.ext rfl
          have hEq : e i = Fin.castLEEmb (Nat.le_add_right 11 _) s := by
            rw [← ht, ← hT]
            exact alice_aux_wire cap s
          change 11 ≤ (e i).val at hj
          rw [hEq] at hj
          change 11 ≤ t.val at hj
          omega
        · rw [← ht]
          exact hc t
      · exact (Steane.replaceBits_outside _ _ _ _ h).trans (hOutside j h)
  have hAux :
      z ∘ Fin.castLEEmb (Nat.le_add_right 11 _) = (y ∘ b) ∘ Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) := by
    funext i
    change z (Fin.castLEEmb (Nat.le_add_right 11 _) i) = y (b (Fin.castLEEmb (by decide) i))
    rw [← alice_aux_wire cap i]
    exact Steane.replaceBits_inside _ _ _ _
  change auxiliarySeed (Nat.le_add_right 11 _) ψ z =
    state k (blankLabels k (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ)) y
  rw [state_apply]
  unfold auxiliarySeed blankLabels
  change (if ∀ j : Fin (aliceWidth cap), 11 ≤ j.val → z j = false then
    ψ (z ∘ Fin.castLEEmb (Nat.le_add_right 11 _)) else 0) = _
  rw [hAux]
  simp only [ite_apply]
  let v := ψ ((y ∘ b) ∘ Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth))
  change
    (if ∀ j : Fin (aliceWidth cap), 11 ≤ j.val → z j = false then v else 0) =
    (if ∀ i, y (c i) = false then
      if y ∘ a = (fun _ => false) then
        if ∀ i : Fin n, 11 ≤ i.val → y (b i) = false then v else 0
      else 0
    else 0)
  by_cases hc : ∀ i, y (c i) = false
  · by_cases ha : y ∘ a = (fun _ => false)
    · rw [if_pos hc, if_pos ha]
      exact if_congr (hInit.trans (by tauto)) rfl rfl
    · rw [if_pos hc, if_neg ha, if_neg (fun h => ha (hInit.mp h).2.1)]
  · rw [if_neg hc, if_neg (fun h => hc (hInit.mp h).1)]

/-- The actual fixed classical-output circuit applies Alice's transposed
measurement to the literal first plaintext on the EPR joint input. -/
theorem aliceIdeal_run (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ cap)
    (hQuestion : 2 * q.code.length + 1 ≤ frame)
    {r : ℕ} (ψ : JVec 11 r) (x : Qubits (aliceWidth cap)) (ref : Qubits r)
    (hOutside : ∀ j, (¬∃ i, alicePlacement cap i = j) → x j = false) :
    let C := aliceCircuit cap frame hFrame
    let body := auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun y => ψ (y, ref))
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (x, ref) =
      state (questionWires cap) (fun a => if a = paddedBank cap q.code then
        fun y => star (runLayered (questionCircuit secondLayout q hAnswer) (fun z => star (body z)) y)
        else 0) (x ∘ alicePlacement cap) := by
  let C := aliceCircuit cap frame hFrame
  let e := alicePlacement cap
  let msg := q.fixedCode frame
  let select := selectorWire secondBodyWidth (questionWires cap)
  let first := (Fin.castLEEmb hFrame).trans select
  let body := auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun y => ψ (y, ref))
  let seed := auxiliarySeed (Nat.le_add_right 11 (secondCoreWidth cap)) (fun y => ψ (y, ref))
  have hIn : C.inW = (List.ofFn first).map e := by
    rw [List.map_ofFn]
    rfl
  have hLoad : (fun w => initIdeal C msg ψ (w, ref)) = loadX C.inW msg seed :=
    initIdeal_eq_loadX C (aliceCircuit_valid cap frame hFrame) msg ψ ref
  have hLen : msg.length ≤ frame := (q.fixedCode_length frame hQuestion).le
  have hNative : (fun y => seed (Steane.replaceBits e x y)) = freshSecondState cap body :=
    initializedFiber cap (fun y => ψ (y, ref)) x hOutside
  change runLayered C.circ (fun w => initIdeal C msg ψ (w, ref)) x = _
  rw [hLoad, hIn]
  change runLayered (singletonLayers (Steane.embedCircuit e (conjugateNativeCircuit (honestSecondStep cap).circ)))
    (loadX ((List.ofFn first).map e) msg seed) x = _
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded, hNative, loadX_prefix select hFrame msg hLen]
  exact congrFun (aliceNative_run cap frame q hAnswer hCode body) (x ∘ e)

/-- The idle ambient wires outside the placed Alice dispatcher remain zero. -/
theorem aliceIdeal_off_placement (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) {r : ℕ} (ψ : JVec 11 r) (x : Qubits (aliceWidth cap)) (ref : Qubits r)
    (j : Fin (aliceWidth cap)) (hj : ¬∃ i, alicePlacement cap i = j) (hx : x j = true) :
    let C := aliceCircuit cap frame hFrame
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (x, ref) = 0 := by
  let C := aliceCircuit cap frame hFrame
  let e := alicePlacement cap
  let msg := q.fixedCode frame
  let first := (Fin.castLEEmb hFrame).trans (selectorWire secondBodyWidth (questionWires cap))
  let seed := auxiliarySeed (Nat.le_add_right 11 (secondCoreWidth cap)) (fun y => ψ (y, ref))
  have hIn : C.inW = (List.ofFn first).map e := by
    rw [List.map_ofFn]
    rfl
  have hLoad : (fun w => initIdeal C msg ψ (w, ref)) = loadX C.inW msg seed :=
    initIdeal_eq_loadX C (aliceCircuit_valid cap frame hFrame) msg ψ ref
  have hJ : 11 ≤ j.val := by
    by_contra h
    let d : Fin 11 := ⟨j.val, by omega⟩
    exact hj ⟨bodyWire secondBodyWidth (questionWires cap) (Fin.castLEEmb (by decide) d),
      (alice_aux_wire cap d).trans (Fin.ext rfl)⟩
  have hZero : (fun y => seed (Steane.replaceBits e x y)) = 0 := by
    funext y
    apply if_neg
    intro h
    have he := h j hJ
    rw [Steane.replaceBits_outside _ _ _ _ hj, hx] at he
    exact Bool.noConfusion he
  change runLayered C.circ (fun w => initIdeal C msg ψ (w, ref)) x = _
  rw [hLoad, hIn]
  change runLayered (singletonLayers (Steane.embedCircuit e (conjugateNativeCircuit (honestSecondStep cap).circ)))
    (loadX ((List.ofFn first).map e) msg seed) x = _
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded, hZero]
  change runLayered _ (fun _ => 0) _ = 0
  rw [Steane.runLayered_zero]

end

end QSampVerif.HNTest.NativeMeasurement
