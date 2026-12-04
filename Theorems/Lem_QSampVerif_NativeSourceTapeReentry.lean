import Theorems.Lem_QSampVerif_NativeMarkedReentry
import Theorems.Lem_QSampVerif_NativeSourceFixedAttemptCircuit
import Theorems.Lem_QSampVerif_NativeRetainedSecondInstrument

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix

/-- A fresh protected tape row receives the new label and releases the
same chart workspace for the original second prover response. -/
def nativeSourceTapeReentryLayout (n tape : ℕ) (answer : Fin 9 ↪ Fin tape) :
    MarkedReentryLayout n (regularTagWidth n+tape) where
  data := coreWire (regularTagWidth n) tape
  answer := answer.trans (packetWire (regularTagWidth n) tape)
  answerOff i := by
    rintro ⟨j,h⟩
    have hVal := congrArg Fin.val h
    change j.val = regularTagWidth n+(answer i).val at hVal
    omega

private theorem replaceBits_follow_embedding {m tape d : ℕ} (e : Fin d ↪ Fin tape) (f : Fin tape ↪ Fin m)
    (x : Qubits m) (a : Qubits d) :
    Steane.replaceBits (e.trans f) x a ∘ f = Steane.replaceBits e (x ∘ f) a := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    exact (Steane.replaceBits_inside (e.trans f) x a j).trans (Steane.replaceBits_inside e (x ∘ f) a j).symm
  · have hOff : f i ∉ Set.range (e.trans f) := fun ⟨j,hj⟩ => h ⟨j,f.injective hj⟩
    exact (Steane.replaceBits_outside (e.trans f) x a (f i) hOff).trans
      (Steane.replaceBits_outside e (x ∘ f) a i h).symm

/-- Moving the reconstructed answer to the protected row gives exactly
the local recorded ket used in the phase and ideal matrix families.
Every other tape cell still carries the original history. -/
theorem nativeSourceTapeMoveLabel_sum {n tape : ℕ} (answer : Fin 9 ↪ Fin tape)
    (a : Qubits tape) (hBlank : ∀ j, a (answer j) = false) (ψ : QState (regularTagWidth n)) :
    runLayered (nativeSourceTapeReentryLayout n tape answer).moveLabel (withPacket ψ a) =
      ∑ v : Qubits 9, withPacket (retainedRecordedKet v ψ ∘ retainedLayoutBasis n) (Steane.replaceBits answer a v) := by
  let m := regularTagWidth n+tape
  let L := nativeSourceTapeReentryLayout n tape answer
  let p := packetWire (regularTagWidth n) tape
  have hFresh (s : Qubits m) (h : ∃ j, s (L.answer j) = true) : withPacket ψ a s = 0 := by
    obtain ⟨j,hj⟩ := h
    apply if_neg
    intro he
    have hBit : s (L.answer j) = a (answer j) := congrFun he (answer j)
    rw [hj,hBlank] at hBit
    contradiction
  funext x
  let y := x ∘ L.data
  let b := x ∘ p
  let v := b ∘ answer
  let base := Steane.replaceBits answer b (fun _ => false)
  let φ (u : Qubits (regularTagWidth n)) := if base = a then ψ u else 0
  have hAnswer (u : Qubits 9) : Steane.replaceBits L.answer x u ∘ p = Steane.replaceBits answer b u :=
    replaceBits_follow_embedding answer p x u
  have hFiber (u : Qubits (regularTagWidth n)) :
      withPacket ψ a (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) u) = φ u := by
    let s := Steane.replaceBits L.answer x (fun _ => false)
    have hTail : Steane.replaceBits L.data s u ∘ p = base := by
      rw [show base = s ∘ p from (hAnswer (fun _ => false)).symm]
      funext j
      apply Steane.replaceBits_outside
      rintro ⟨k,hk⟩
      have hv := congrArg Fin.val hk
      change k.val = regularTagWidth n+j.val at hv
      omega
    have hCore : Steane.replaceBits L.data s u ∘ coreWire (regularTagWidth n) tape = u := by
      funext j
      exact Steane.replaceBits_inside L.data s u j
    change withPacket ψ a (Steane.replaceBits L.data s u) = _
    change (if Steane.replaceBits L.data s u ∘ p = a then
      ψ (Steane.replaceBits L.data s u ∘ coreWire (regularTagWidth n) tape) else 0) = _
    rw [hTail,hCore]
  have hReturn : Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y = x := by
    change Steane.replaceBits L.data (Steane.replaceBits L.answer x (x ∘ L.answer)) (x ∘ L.data) = x
    rw [Steane.replaceBits_restrict,Steane.replaceBits_restrict]
  have hMove := L.moveLabel_fiber (withPacket ψ a) hFresh x φ hFiber v y
  rw [hReturn] at hMove
  rw [hMove,Finset.sum_apply,Finset.sum_eq_single v]
  · have hSame : base = a ↔ b = Steane.replaceBits answer a v := by
      constructor
      · intro h
        funext j
        by_cases hj : j ∈ Set.range answer
        · obtain ⟨i,rfl⟩ := hj
          exact (Steane.replaceBits_inside answer a v i).symm
        · exact ((Steane.replaceBits_outside _ _ _ _ hj).symm.trans (congrFun h j)).trans
            (Steane.replaceBits_outside _ _ _ _ hj).symm
      · intro h
        funext j
        by_cases hj : j ∈ Set.range answer
        · obtain ⟨i,rfl⟩ := hj
          exact (Steane.replaceBits_inside _ _ _ i).trans (hBlank i).symm
        · exact ((Steane.replaceBits_outside _ _ _ _ hj).trans (congrFun h j)).trans
            (Steane.replaceBits_outside _ _ _ _ hj)
    have hClear : (∀ j, y ((retainedLabelLayout n).report j) = false) ↔
        y ∘ (retainedLabelLayout n).report = (fun _ => false) := ⟨funext,congrFun⟩
    change (if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
      reportSlice (retainedLabelLayout n) v φ y else 0) =
      (if b = Steane.replaceBits answer a v then
        (retainedRecordedKet v ψ ∘ retainedLayoutBasis n) y else 0)
    simp only [Function.comp_apply,retainedRecordedKet,Equiv.symm_apply_apply,← hSame,φ,reportSlice,hClear]
    by_cases hBase : base = a <;> by_cases hClear' : y ∘ (retainedLabelLayout n).report = (fun _ => false) <;>
      simp only [hBase,hClear',if_true,if_false]
  · intro w _ hw
    have hNe : b ≠ Steane.replaceBits answer a w := by
      intro h
      apply hw
      funext i
      exact ((congrFun h (answer i)).trans (Steane.replaceBits_inside _ _ _ i)).symm
    exact if_neg hNe
  · simp

/-- The original reserved second reply acts on each retained state
and records the same raw measurement in its protected response row. -/
theorem nativeSourceTapeReenteredSecond_run {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (dst : Fin (reentryResponseStep B anchor message).outW.length ↪ Fin tape)
    (a : Qubits tape) (hBlank : ∀ j, a (dst j) = false) (ψ : QState (regularTagWidth n)) :
    runLayered (nativeSourceFixedReply (reentryResponseStep B anchor message) [] dst) (withPacket ψ a) =
      ∑ raw : Qubits B.outW.length, withPacket (nativeMarkedSecondLinear B anchor message raw ψ)
        (Steane.replaceBits dst a (reentryResponseReport B anchor message raw)) := by
  let s := reentryResponseStep B anchor message
  let E := reentryResponseReport B anchor message
  rw [nativeSourceFixedReply_run s [] dst a hBlank ψ]
  rw [← E.sum_comp (fun r => withPacket (response (some s) [] ψ r) (Steane.replaceBits dst a r))]
  apply Finset.sum_congr rfl
  intro raw _
  have h := nativeMarkedSecondLinear_eq_answerOperator B anchor message raw
  have hVec := congrArg (· *ᵥ ψ) h
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',answerOperator_apply] at hVec
  exact congrArg (fun u => withPacket u (Steane.replaceBits dst a (E raw))) hVec.symm

/-- Moving a reconstructed label and taking the original second reply
implements the retained branch with both exact protected records. -/
theorem nativeSourceTapeReconstructedSecond_run {n tape : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (answer : Fin 9 ↪ Fin tape)
    (dst : Fin (reentryResponseStep B anchor message).outW.length ↪ Fin tape)
    (a : Qubits tape) (hAnswer : ∀ j, a (answer j) = false) (hBlank : ∀ j, a (dst j) = false)
    (hApart : ∀ j, dst j ∉ Set.range answer) (ψ : QState (regularTagWidth n)) :
    runLayered ((nativeSourceTapeReentryLayout n tape answer).moveLabel ++
      nativeSourceFixedReply (reentryResponseStep B anchor message) [] dst) (withPacket ψ a) =
      ∑ v : Qubits 9, ∑ raw : Qubits B.outW.length,
        withPacket (nativeMarkedSecondLinear B anchor message raw (retainedRecordedKet v ψ ∘ retainedLayoutBasis n))
          (Steane.replaceBits dst (Steane.replaceBits answer a v) (reentryResponseReport B anchor message raw)) := by
  let first := (nativeSourceTapeReentryLayout n tape answer).moveLabel
  let next := nativeSourceFixedReply (reentryResponseStep B anchor message) [] dst
  change runLayered (first++next) (withPacket ψ a) = _
  rw [show runLayered (first++next) (withPacket ψ a) = runLayered next (runLayered first (withPacket ψ a)) from List.foldl_append ..,
    nativeSourceTapeMoveLabel_sum answer a hAnswer ψ,← nativeCircuitLinear_apply,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [nativeCircuitLinear_apply]
  exact nativeSourceTapeReenteredSecond_run B anchor message dst _
    (fun j => (Steane.replaceBits_outside answer a v _ (hApart j)).trans (hBlank j)) _

end QSampVerif.HNTest.NativeLabel
