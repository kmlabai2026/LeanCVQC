import Theorems.Lem_QSampVerif_RSPMarkedContinuationRecord
import Theorems.Lem_QSampVerif_NativeTapeProgramFiber

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeTapeTemplate Turing
open scoped Matrix
open BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- These are the actual value ports of the bounded-stack program's output,
with each presence bit omitted from the selector record. -/
noncomputable def markedProgramRecordPorts {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) (hFit : size ≤ cap) : Fin size ↪ Fin m :=
  (Fin.castLEEmb hFit).trans ((payloadWire cap).trans ((Padded.outputWire M.toTM2ComputableAux cap t).trans L.work))

/-- Running the actual reversible formatter installs a fixed-width private
record on its declared port embedding and preserves all outside wires. -/
theorem markedProgramRecord_basis_family {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (word : Str) (record : Qubits size)
    (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) (hOutput : f word = List.ofFn record) :
    ∃ z, ∀ x : Qubits m, (∀ j, x (L.work j) = false) → instantiate (x ∘ L.source) w = word →
      let y := Steane.replaceBits L.work x z
      runLayered (programCircuit M cap t L w) (basisAmplitudes x) = basisAmplitudes y ∧
        y ∘ markedProgramRecordPorts M L hFit = record ∧
        ∀ j, j ∉ Set.range L.work → y j = x j := by
  obtain ⟨z, hOut, hRun⟩ := programCircuit_basis_family M cap t L w word hLength hTime hCap
  refine ⟨z, fun x hx hWord => ⟨hRun x hx hWord, ?_, fun j hj => Steane.replaceBits_outside _ _ _ _ hj⟩⟩
  funext j
  let i : Fin cap := Fin.castLE hFit j
  let wire := Padded.outputWire M.toTM2ComputableAux cap t (payloadWire cap i)
  change Steane.replaceBits L.work x z (L.work wire) = record j
  rw [Steane.replaceBits_inside]
  have hRead := congrFun hOut (payloadWire cap i)
  change z wire = paddedBank cap (f word) (payloadWire cap i) at hRead
  have hIndex : i.val < (List.ofFn record).length := by
    change j.val < (List.ofFn record).length
    simpa only [List.length_ofFn] using j.isLt
  rw [hRead, paddedBank_payload, hOutput, List.getD_eq_getElem _ _ hIndex]
  simp only [i, List.getElem_ofFn, Fin.eta, Fin.val_castLE]

/-- An occupied formatter output reads the record of its own original
raw-history branch, even if other branches use different program words. -/
theorem markedProgramRecord_occupied {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (record : Qubits m → Qubits size)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState m) (hBlank : ∀ a, ψ a ≠ 0 → ∀ j, a (L.work j) = false)
    (hOutput : ∀ a, ψ a ≠ 0 → f (instantiate (a ∘ L.source) w) = List.ofFn (record a))
    (y : Qubits m) (hy : runLayered (programCircuit M cap t L w) ψ y ≠ 0) :
    let a := Steane.replaceBits L.work y (fun _ => false)
    ψ a ≠ 0 ∧ (∀ j, j ∉ Set.range L.work → y j = a j) ∧
      y ∘ markedProgramRecordPorts M L hFit = record a := by
  intro a
  obtain ⟨ha,hSame,hBank⟩ := programCircuit_occupied M L w hTime hCap ψ hBlank y hy
  refine ⟨ha,hSame,?_⟩
  funext j
  let k : Fin cap := Fin.castLE hFit j
  have hRead := congrFun hBank (payloadWire cap k)
  change y (markedProgramRecordPorts M L hFit j) =
    paddedBank cap (f (instantiate (a ∘ L.source) w)) (payloadWire cap k) at hRead
  change y (markedProgramRecordPorts M L hFit j) = record a j
  have hk : k.val < (List.ofFn (record a)).length := by
    change j.val < (List.ofFn (record a)).length
    simpa only [List.length_ofFn] using j.isLt
  rw [hRead,paddedBank_payload,hOutput a ha,List.getD_eq_getElem _ _ hk]
  simp only [k,List.getElem_ofFn,Fin.eta,Fin.val_castLE]

/-- On an arbitrary coherent input supported on a fixed private formatting
fiber, an occupied output has the exact selected record and a preimage
with the same complete spectator coordinates. -/
theorem markedProgramRecord_support {size m tape cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hFit : size ≤ cap) (w : Template tape) (word : Str) (record : Qubits size)
    (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) (hOutput : f word = List.ofFn record)
    (ψ : QState m) (hSupport : ∀ a, ψ a ≠ 0 →
      (∀ j, a (L.work j) = false) ∧ instantiate (a ∘ L.source) w = word)
    (y : Qubits m) (hy : runLayered (programCircuit M cap t L w) ψ y ≠ 0) :
    y ∘ markedProgramRecordPorts M L hFit = record ∧
      ∃ a, ψ a ≠ 0 ∧ ∀ j, j ∉ Set.range L.work → y j = a j := by
  classical
  obtain ⟨z, hz⟩ := markedProgramRecord_basis_family M L hFit w word record hLength hTime hCap hOutput
  have hExpand : ψ = ∑ a : Qubits m, ψ a • basisAmplitudes a := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha
      exact if_neg ha.symm
    · simp
  have hNonzero : ∃ a : Qubits m, ψ a ≠ 0 ∧ y = Steane.replaceBits L.work a z := by
    by_contra hn
    apply hy
    have hRun : runLayered (programCircuit M cap t L w) ψ =
        ∑ a : Qubits m, ψ a • runLayered (programCircuit M cap t L w) (basisAmplitudes a) := by
      conv_lhs => rw [hExpand]
      rw [← nativeCircuitLinear_apply, map_sum]
      simp only [map_smul, nativeCircuitLinear_apply]
    rw [hRun, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : ψ a = 0
    · simp [ha]
    · obtain ⟨hc, hw⟩ := hSupport a ha
      have hBasis := (hz a hc hw).1
      rw [hBasis]
      simp only [Pi.smul_apply, smul_eq_mul, basisAmplitudes, if_neg (fun h => hn ⟨a, ha, h⟩), mul_zero]
  obtain ⟨a, ha, rfl⟩ := hNonzero
  obtain ⟨hc, hw⟩ := hSupport a ha
  obtain ⟨_, hRead, hKeep⟩ := hz a hc hw
  exact ⟨hRead, a, ha, hKeep⟩

/-- The marks, original requested axes and private twirl bits are installed
on precisely the input embedding of the native continuation selector. -/
theorem rspMarkedContinuationRecord_native {m tape cap t : ℕ}
    (a : NativeLabel.MarkedContinuationSetting) (w : Template tape) (msg : Str)
    (hLength : msg.length = w.length) (hFit : 54 ≤ cap)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (hCode : f msg = List.ofFn a.record) :
    ∃ z, ∀ x : Qubits m, (∀ j, x (L.work j) = false) → instantiate (x ∘ L.source) w = msg →
      let y := Steane.replaceBits L.work x z
      runLayered (programCircuit M cap t L w) (basisAmplitudes x) = basisAmplitudes y ∧
        y ∘ markedProgramRecordPorts M L hFit = a.record ∧
        ∀ j, j ∉ Set.range L.work → y j = x j :=
  markedProgramRecord_basis_family M L hFit w msg a.record hLength hTime hCap hCode

end QSampVerif.HNTest
