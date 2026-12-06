import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptiveBellOperator
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeOperator

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)

private def afterSyndrome {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) : Transcript := prior ++ [(next prior,List.ofFn syn)]

private def afterInverse {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length) : Transcript :=
  let t := afterSyndrome step next prior syn
  t ++ [(next t,List.ofFn inv)]

private theorem tailRaw_offset {R : ℕ → Type} (f : ∀ j, R (143+j)) {a b : ℕ} (h : a = b) :
    cast (congrArg (fun j => R (143+j)) h) (f a) = f b := by
  cases h
  rfl

/-- The original syndrome, inverse program and eleven Bell replies share
one native continuation from the exact completed fourteen-use prior. -/
noncomputable def originalNodeAdaptiveTailFields (v : ℕ) {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length)
    (h : NativePacketPauliHistory (fun _ => BellWidth v) (fun j => step (143+j)) 11) : NativePacketPathFields n :=
  let B := originalDecoderAdaptiveFields v cap (fun j => step (143+j)) next (afterInverse step next prior syn inv) h
  let msg (k : ℕ) := if k = 141 then next prior else if k = 142 then next (afterSyndrome step next prior syn)
    else B.msg (k-143)
  let raw (k : ℕ) : Qubits (step k).outW.length :=
    if h₁ : k = 141 then cast (congrArg (fun a => Qubits (step a).outW.length) h₁.symm) syn
    else if h₂ : k = 142 then cast (congrArg (fun a => Qubits (step a).outW.length) h₂.symm) inv
    else if h₃ : 143 ≤ k then
      cast (congrArg (fun a => Qubits (step a).outW.length) (Nat.add_sub_of_le h₃)) (B.raw (k-143))
    else 0
  ⟨step,msg,raw⟩

/-- The first two original tail replies retain their exact fields. -/
theorem originalNodeAdaptiveTailFields_syndrome_inverse (v : ℕ) {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length)
    (h : NativePacketPauliHistory (fun _ => BellWidth v) (fun j => step (143+j)) 11) :
    let F := originalNodeAdaptiveTailFields v cap step next prior syn inv h
    F.msg 141 = next prior ∧ F.raw 141 = syn ∧
      F.msg 142 = next (prior ++ [(next prior,List.ofFn syn)]) ∧ F.raw 142 = inv := by
  simp [originalNodeAdaptiveTailFields,afterSyndrome]

/-- The original decoder suffix is the same Bell history, with adaptive
messages seeded by the literal syndrome and inverse replies. -/
theorem originalNodeAdaptiveTailFields_bell (v : ℕ) {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (prior : Transcript)
    (syn : Qubits (step 141).outW.length) (inv : Qubits (step 142).outW.length)
    (h : NativePacketPauliHistory (fun _ => BellWidth v) (fun j => step (143+j)) 11) :
    let t := prior ++ [(next prior,List.ofFn syn)]
    let u := t ++ [(next t,List.ofFn inv)]
    originalNodeFieldSuffix (originalNodeAdaptiveTailFields v cap step next prior syn inv h) 143 =
      originalDecoderAdaptiveFields v cap (fun j => step (143+j)) next u h := by
  intro t u
  have hMsg (j : ℕ) : 143+j ≠ 141 ∧ 143+j ≠ 142 ∧ 143 ≤ 143+j ∧ 143+j-143 = j := by omega
  unfold originalNodeFieldSuffix originalNodeAdaptiveTailFields originalDecoderAdaptiveFields
  dsimp only
  congr 1
  · funext j
    have h := hMsg j
    simp only [h.1,h.2.1,if_false,h.2.2.2,t,u,afterInverse,afterSyndrome]
  · funext j
    have hj := hMsg j
    simp only [hj.1,hj.2.1,dif_neg not_false,hj.2.2.1,dif_pos,t,u,afterInverse,afterSyndrome]
    exact tailRaw_offset (R := fun k => Qubits (step k).outW.length)
      (originalDecoderAdaptiveFields v cap (fun j => step (143+j)) next u h).raw hj.2.2.2

end QSampVerif.TriorthogonalCCZ
