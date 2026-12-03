import Theorems.Lem_QSampVerif_HNHonestSecondRound
import Theorems.Lem_QSampVerif_HonestSourceEvalReadout

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeRoundSerializer HonestSourceEval
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The reserved suffix supplies a fresh question selector, work wires and
reports for the honest second response. Its eleven data inputs are shared. -/
abbrev scheduleWidth (d : RoundBounds) (capacity : ℕ) : ℕ :=
  d.width A + secondCoreWidth capacity

def firstBank (d : RoundBounds) (capacity : ℕ) : Fin (d.width A) ↪ Fin (scheduleWidth A d capacity) :=
  Fin.castAddEmb _

def referenceBank (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    Fin 11 ↪ Fin (scheduleWidth A d capacity) :=
  (Fin.castLEEmb hK).trans ((d.reference A).trans (firstBank A d capacity))

private abbrev referenceSlot (capacity : ℕ) (i : Fin (secondCoreWidth capacity)) : Prop :=
  questionWires capacity ≤ i.val ∧ i.val < questionWires capacity + 11

/-- The Bob body shares only its eleven source and auxiliary Bell references
with the first step. The rest are initialized on a fresh disjoint suffix. -/
def secondBank (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    Fin (secondCoreWidth capacity) ↪ Fin (scheduleWidth A d capacity) where
  toFun i :=
    if hi : referenceSlot capacity i then
      referenceBank A d capacity hK ⟨i.val - questionWires capacity, by
        have h := hi.2
        omega⟩
    else Fin.natAdd (d.width A) i
  inj' i j he := by
    dsimp only at he
    by_cases hi : referenceSlot capacity i <;> by_cases hj : referenceSlot capacity j
    · rw [dif_pos hi, dif_pos hj] at he
      have hv := congrArg Fin.val ((referenceBank A d capacity hK).injective he)
      change i.val - questionWires capacity = j.val - questionWires capacity at hv
      have hil := hi.1
      have hjl := hj.1
      apply Fin.ext
      omega
    · rw [dif_pos hi, dif_neg hj] at he
      have hv := congrArg Fin.val he
      change d.pipeline.width A + (i.val - questionWires capacity) =
        d.pipeline.width A + d.source.k + j.val at hv
      have hI := hi.2
      omega
    · rw [dif_neg hi, dif_pos hj] at he
      have hv := congrArg Fin.val he
      change d.pipeline.width A + d.source.k + i.val =
        d.pipeline.width A + (j.val - questionWires capacity) at hv
      have hJ := hj.2
      omega
    · rw [dif_neg hi, dif_neg hj] at he
      have hv := congrArg Fin.val he
      change d.width A + i.val = d.width A + j.val at hv
      exact Fin.ext (by omega)

theorem secondBank_number (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) (i : Fin (secondCoreWidth capacity)) :
    (secondBank A d capacity hK i).val =
      if i.val < questionWires capacity then d.width A + i.val
      else if i.val < questionWires capacity + 11 then d.pipeline.width A + (i.val - questionWires capacity)
      else d.width A + i.val := by
  by_cases h₁ : i.val < questionWires capacity
  · have h : ¬referenceSlot capacity i := fun hi => (Nat.not_le_of_lt h₁) hi.1
    rw [show secondBank A d capacity hK i = Fin.natAdd (d.width A) i from dif_neg h, if_pos h₁]
    rfl
  · rw [if_neg h₁]
    by_cases h₂ : i.val < questionWires capacity + 11
    · have h : referenceSlot capacity i := ⟨by omega, h₂⟩
      have he : secondBank A d capacity hK i = referenceBank A d capacity hK
          ⟨i.val - questionWires capacity, by omega⟩ := dif_pos h
      rw [he, if_pos h₂]
      rfl
    · have h : ¬referenceSlot capacity i := fun hi => h₂ hi.2
      rw [show secondBank A d capacity hK i = Fin.natAdd (d.width A) i from dif_neg h, if_neg h₂]
      rfl

theorem secondBank_reference (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) (i : Fin 11) :
    secondBank A d capacity hK (NativeFiniteChoice.bodyWire secondBodyWidth (questionWires capacity)
      (Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) i)) = referenceBank A d capacity hK i := by
  let j := NativeFiniteChoice.bodyWire secondBodyWidth (questionWires capacity) (Fin.castLEEmb (by decide) i)
  have hj : referenceSlot capacity j := by
    change questionWires capacity ≤ questionWires capacity + i.val ∧
      questionWires capacity + i.val < questionWires capacity + 11
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩
  change (if h : referenceSlot capacity j then referenceBank A d capacity hK ⟨j.val - questionWires capacity, _⟩
    else Fin.natAdd (d.width A) j) = _
  rw [dif_pos hj]
  apply congrArg (referenceBank A d capacity hK)
  exact Fin.ext (Nat.add_sub_cancel_left ..)

private theorem secondBank_off_first (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (j : Fin (secondCoreWidth capacity)) (hj : ¬referenceSlot capacity j) :
    ¬∃ i, firstBank A d capacity i = secondBank A d capacity hK j := by
  rintro ⟨i, hi⟩
  have hFresh : secondBank A d capacity hK j = Fin.natAdd (d.width A) j := dif_neg hj
  rw [hFresh] at hi
  have hv := congrArg Fin.val hi
  change i.val = d.width A + j.val at hv
  have hI := i.isLt
  omega

def attachedFirst (d : RoundBounds) (capacity : ℕ) : RoundStep (scheduleWidth A d capacity) where
  inW := (d.firstStep A).inW.map (firstBank A d capacity)
  circ := singletonLayers (Steane.embedCircuit (firstBank A d capacity) (d.firstStep A).circ)
  outW := (d.firstStep A).outW.map (firstBank A d capacity)

def attachedSecond (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    RoundStep (scheduleWidth A d capacity) where
  inW := (honestSecondStep capacity).inW.map (secondBank A d capacity hK)
  circ := singletonLayers (Steane.embedCircuit (secondBank A d capacity hK) (honestSecondStep capacity).circ)
  outW := (honestSecondStep capacity).outW.map (secondBank A d capacity hK)

def twoStepProver (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) : Prover :=
  ⟨scheduleWidth A d capacity, [attachedFirst A d capacity, attachedSecond A d capacity hK]⟩

theorem twoStepProver_valid (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k) :
    (twoStepProver A d capacity hK).Valid := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · have h := d.firstStep_valid A
    exact ⟨h.1.map (firstBank A d capacity).injective, h.2.1.map (firstBank A d capacity).injective,
      singletonLayers_layerOk _⟩
  · obtain rfl := List.mem_singleton.mp hs
    have h := honestSecondStep_valid capacity
    exact ⟨h.1.map (secondBank A d capacity hK).injective, h.2.1.map (secondBank A d capacity hK).injective,
      singletonLayers_layerOk _⟩

/-- The pure first-response state after its physical ciphertext report. -/
def afterFirstReport (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (a : Qubits (attachedFirst A d capacity).outW.length) : QState (scheduleWidth A d capacity) :=
  let first := attachedFirst A d capacity
  project first.outW a (runLayered first.circ (loadX first.inW (padEnc packet)
    (zeroState (scheduleWidth A d capacity))))

private theorem afterFirst_fresh (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (a : Qubits (attachedFirst A d capacity).outW.length) (x : Qubits (scheduleWidth A d capacity))
    (j : Fin (scheduleWidth A d capacity)) (hOutside : ¬∃ i, firstBank A d capacity i = j)
    (hOne : x j = true) : afterFirstReport A d capacity packet a x = 0 := by
  let e := firstBank A d capacity
  have hZero (y : Qubits (d.width A)) : zeroState (scheduleWidth A d capacity) (Steane.replaceBits e x y) = 0 := by
    apply if_neg
    intro he
    have h := congrFun he j
    rw [Steane.replaceBits_outside _ _ _ _ hOutside, hOne] at h
    exact Bool.noConfusion h
  unfold afterFirstReport project
  split
  · change runLayered (singletonLayers (Steane.embedCircuit e (d.firstStep A).circ))
      (loadX ((d.firstStep A).inW.map e) (padEnc packet) (zeroState (scheduleWidth A d capacity))) x = 0
    rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded]
    rw [show (fun y => zeroState (scheduleWidth A d capacity) (Steane.replaceBits e x y)) = 0 from funext hZero]
    change runLayered (d.firstStep A).circ (fun _ => 0) _ = 0
    rw [Steane.runLayered_zero]
  · rfl

private theorem attachedSecond_fresh_state (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length)
    (x : Qubits (scheduleWidth A d capacity)) :
    let e := secondBank A d capacity hK
    let φ := afterFirstReport A d capacity packet a
    ∃ body : QState secondBodyWidth, (fun y => φ (Steane.replaceBits e x y)) = freshSecondState capacity body := by
  let e := secondBank A d capacity hK
  let φ := afterFirstReport A d capacity packet a
  let ψ := fun y => φ (Steane.replaceBits e x y)
  have hFresh (j : Fin (secondCoreWidth capacity)) (hj : ¬referenceSlot capacity j)
      (y : Qubits (secondCoreWidth capacity)) (hy : y j = true) : ψ y = 0 := by
    apply afterFirst_fresh A d capacity packet a _ (e j) (secondBank_off_first A d capacity hK j hj)
    rw [Steane.replaceBits_inside, hy]
  exact NativeFiniteChoice.exists_blank_state (questionWires capacity) ψ
    (fun y i => hFresh _ (by
      intro h
      have hh : questionWires capacity ≤ i.val := h.1
      have hi := i.isLt
      omega) y)
    (fun y i => hFresh _ (by
      intro h
      have hh : questionWires capacity + secondBodyWidth + i.val < questionWires capacity + 11 := h.2
      change questionWires capacity + 22 + i.val < questionWires capacity + 11 at hh
      omega) y)

/-- The physically attached second step uses the same retained reference
state, a fresh selector, and the nine-bit outcome instruments. -/
theorem attachedSecond_run (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity)
    (x : Qubits (scheduleWidth A d capacity)) :
    let S := attachedSecond A d capacity hK
    let e := secondBank A d capacity hK
    let φ := afterFirstReport A d capacity packet a
    ∃ body : QState secondBodyWidth,
      ((fun y => φ (Steane.replaceBits e x y)) = freshSecondState capacity body) ∧
      runLayered S.circ (loadX S.inW (padEnc q.code) φ) x =
        NativeFiniteChoice.state (questionWires capacity) (fun b =>
          if b = paddedBank capacity q.code then runLayered (questionCircuit secondLayout q hAnswer) body
          else 0) (x ∘ e) := by
  let e := secondBank A d capacity hK
  let φ := afterFirstReport A d capacity packet a
  let ψ := fun y => φ (Steane.replaceBits e x y)
  obtain ⟨body, hBody⟩ := attachedSecond_fresh_state A d capacity hK packet a x
  change ψ = freshSecondState capacity body at hBody
  refine ⟨body, hBody, ?_⟩
  change runLayered (singletonLayers (Steane.embedCircuit e (honestSecondStep capacity).circ))
    (loadX ((honestSecondStep capacity).inW.map e) (padEnc q.code) φ) x = _
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded]
  change runLayered (honestSecondStep capacity).circ
    (loadX (honestSecondStep capacity).inW (padEnc q.code) ψ) (x ∘ e) = _
  rw [hBody]
  exact congrFun (honestSecondStep_run capacity q hAnswer hCode body) (x ∘ e)

private theorem questionBranch_empty (capacity : ℕ) : questionBranch capacity (paddedBank capacity []) = [] := by
  classical
  unfold questionBranch
  apply dif_neg
  rintro ⟨q, _, hL, he⟩
  have hCode := congrArg unpadBank he
  rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le hL, List.take_nil] at hCode
  cases q <;> simp [Question.code, tup, unary, selfDelim] at hCode

private theorem honestSecondStep_empty (capacity : ℕ) (body : QState secondBodyWidth) :
    runLayered (honestSecondStep capacity).circ
      (loadX (honestSecondStep capacity).inW (padEnc []) (freshSecondState capacity body)) =
        freshSecondState capacity body := by
  rw [honestSecondStep, singletonLayers_run]
  calc
    _ = NativeFiniteChoice.state (questionWires capacity) (fun b => if b = paddedBank capacity [] then
        runLayered (questionBranch capacity (paddedBank capacity [])) body else 0) :=
      NativeFiniteChoice.circuit_load_run (questionWires capacity) (questionBranch capacity) (padEnc []) body
    _ = _ := by rw [questionBranch_empty]; rfl

/-- The reserved second exchange for a preparation sees an empty message.
It leaves the branch state intact and returns the fixed zero reply. -/
theorem attachedSecond_empty (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length) :
    let second := attachedSecond A d capacity hK
    let φ := afterFirstReport A d capacity packet a
    let next := runLayered second.circ (loadX second.inW (padEnc []) φ)
    next = φ ∧ ∀ b : Qubits second.outW.length, project second.outW b next =
      if b = (fun _ => false) then φ else 0 := by
  let second := attachedSecond A d capacity hK
  let φ := afterFirstReport A d capacity packet a
  let e := secondBank A d capacity hK
  have hRun : runLayered second.circ (loadX second.inW (padEnc []) φ) = φ := by
    funext x
    obtain ⟨body, hBody⟩ := attachedSecond_fresh_state A d capacity hK packet a x
    change runLayered (singletonLayers (Steane.embedCircuit e (honestSecondStep capacity).circ))
      (loadX ((honestSecondStep capacity).inW.map e) (padEnc []) φ) x = φ x
    rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded, hBody, honestSecondStep_empty]
    have hReplace : Steane.replaceBits e x (x ∘ e) = x := by
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        exact Steane.replaceBits_inside _ _ _ _
      · exact Steane.replaceBits_outside _ _ _ _ hj
    rw [← hBody]
    change φ (Steane.replaceBits e x (x ∘ e)) = φ x
    rw [hReplace]
  refine ⟨hRun, ?_⟩
  intro b
  rw [hRun]
  apply project_fixedReport
  intro x hx j
  have hj : x (second.outW.get j) ≠ true := by
    intro hOne
    apply hx
    have hLen : second.outW.length = 9 := by
      simp only [second, attachedSecond, List.length_map, honestSecondStep_report_width]
    let i : Fin 9 := Fin.cast hLen j
    have hWire : second.outW.get j = e (secondReportWire capacity i) := by
      change ((List.ofFn (secondReportWire capacity)).map e)[j.val] = _
      simp only [List.getElem_map, List.getElem_ofFn]
      rfl
    have hNonRef : ¬referenceSlot capacity (secondReportWire capacity i) := by
      intro h
      have hlt := h.2
      change questionWires capacity + (12 + i.val) < questionWires capacity + 11 at hlt
      omega
    have hOff : ¬∃ k, firstBank A d capacity k = second.outW.get j := by
      rw [hWire]
      exact secondBank_off_first A d capacity hK _ hNonRef
    exact afterFirst_fresh A d capacity packet a x _ hOff hOne
  exact Bool.eq_false_of_not_eq_true hj

end

end QSampVerif.HNTest.NativeMeasurement
