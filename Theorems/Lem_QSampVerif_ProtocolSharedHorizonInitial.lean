import Theorems.Lem_QSampVerif_NativeSharedPipelineHorizon

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement

private theorem castQState_eval {m n : ℕ} (h : m = n) (ψ : QState m) (x : Qubits n) :
    (h ▸ ψ : QState n) x = ψ (x ∘ Fin.cast h) := by
  subst n
  rfl

private theorem castQState_xorBits {m n : ℕ} (h : m = n) (ψ : QState m) (mask : Qubits m) :
    (h ▸ ψ ∘ xorBits mask : QState n) = (h ▸ ψ : QState n) ∘ xorBits (h ▸ mask : Qubits n) := by
  subst n
  rfl

/-- Widening an initially clean shared interpreter from an earlier
horizon keeps every original data wire and makes all added work zero. -/
theorem appendZeroState_horizon {n : ℕ} (ψ : QState n) (a b width : ℕ) (h : a ≤ b)
    (size : n+a*width+(b-a)*width = n+b*width) :
    (size ▸ appendZeroState (appendZeroState ψ (a*width)) ((b-a)*width) : QState (n+b*width)) =
      appendZeroState ψ (b*width) := by
  let l := a*width
  let r := (b-a)*width
  have hSum : l+r = b*width := by
    change a*width+(b-a)*width = b*width
    rw [← Nat.add_mul,Nat.add_comm a,Nat.sub_add_cancel h]
  have hCast (t : ℕ) (he : l+r = t) (hc : n+l+r = n+t) :
      (hc ▸ appendZeroState (appendZeroState ψ l) r : QState (n+t)) = appendZeroState ψ t := by
    subst t
    funext x
    rw [castQState_eval,appendZeroState_appendZeroState ψ l r (Nat.add_assoc ..)]
    congr 1
  exact hCast _ hSum size

/-- The already spent interpreter work bits are transported to the
first part of the longer memory, with the rest left at zero. -/
theorem appendZeroState_horizon_xor {n : ℕ} (ψ : QState n) (a b width : ℕ) (h : a ≤ b)
    (size : n+a*width+(b-a)*width = n+b*width) (mask : Qubits (n+a*width)) :
    let enlarged : Qubits (n+b*width) := size ▸ Fin.addCases mask (fun _ : Fin ((b-a)*width) => false)
    (size ▸ appendZeroState (appendZeroState ψ (a*width) ∘ xorBits mask) ((b-a)*width) : QState (n+b*width)) =
      appendZeroState ψ (b*width) ∘ xorBits enlarged := by
  intro enlarged
  have hAppend := appendZeroState_xorBits (appendZeroState ψ (a*width)) mask ((b-a)*width)
  have hLift := congrArg (fun u : QState (n+a*width+(b-a)*width) => (size ▸ u : QState (n+b*width))) hAppend
  refine hLift.trans ?_
  rw [castQState_xorBits,appendZeroState_horizon ψ a b width h size]

end QSampVerif.NativeEvalProgram
