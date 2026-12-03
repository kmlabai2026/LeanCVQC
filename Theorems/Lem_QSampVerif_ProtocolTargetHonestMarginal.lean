import Theorems.Lem_QSampVerif_AuthenticatedRegisterReadout
import Theorems.Lem_QSampVerif_ProtocolTargetOutput

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode RealCompilerLayout

/-- Read only the verifier's selected logical output wires, in their declared
order, by the original strict trap decoder on each reported packet. -/
noncomputable def targetSelectedTerminalOutput {v n : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v n) (wires : List (Fin n)) (raw : RegisterBasis v n) : Option Str :=
  targetTerminalOutput (wires.map fun i => MeasurementBasis.z.decode v π (keys i) (raw i))

/-- A fully decoded physical basis coordinate gives the same ordered output
under the verifier's selected readout. -/
theorem targetSelectedTerminalOutput_of_decode {v n : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v n) (wires : List (Fin n)) (raw : RegisterBasis v n) (y : Qubits n)
    (hDecode : decodeRegisterZ v n π keys raw = some y) :
    targetSelectedTerminalOutput π keys wires raw = some (wires.map y) := by
  have hAt (i : Fin n) : MeasurementBasis.z.decode v π (keys i) (raw i) = some (y i) :=
    (decodeRegisterZ_eq_some v n π keys raw y).mp hDecode i
  apply (targetTerminalOutput_eq_some_iff _ _).mpr
  simp only [hAt,List.map_map,Function.comp_def]

/-- Summing the physical terminal reports and all unmeasured logical
coordinates gives the ideal Born marginal. In particular no terminal
trap/code rejection has positive weight on correctly encoded data. -/
theorem targetSelectedTerminalOutput_weight {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v n) (wires : List (Fin n)) (ψ : Qubits n → Ref → ℂ) (r : Ref) (sample : Option Str) :
    (∑ raw : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires raw = sample then
      ‖encodeRegister v n π keys ψ raw r‖ ^ 2 else 0) =
    ∑ y : Qubits n, if some (wires.map y) = sample then ‖ψ y r‖ ^ 2 else 0 := by
  classical
  let accepted (y : Qubits n) := some (wires.map y) = sample
  let weight (raw : RegisterBasis v n) := ‖encodeRegister v n π keys ψ raw r‖ ^ 2
  let branch (raw : RegisterBasis v n) (y : Qubits n) :=
    if decodeRegisterZ v n π keys raw = some y then weight raw else 0
  have hAt (raw : RegisterBasis v n) :
      (if targetSelectedTerminalOutput π keys wires raw = sample then weight raw else 0) =
        ∑ y : Qubits n, if accepted y then branch raw y else 0 := by
    cases hDecode : decodeRegisterZ v n π keys raw with
    | none =>
      have hZero : weight raw = 0 := by simp only [weight,encodeRegister_decodeZ_factor,hDecode,norm_zero,zero_pow,ne_eq,
          OfNat.ofNat_ne_zero,not_false_eq_true]
      rw [hZero,ite_self]
      simp [branch,hDecode]
    | some y =>
      rw [targetSelectedTerminalOutput_of_decode π keys wires raw y hDecode]
      have hTerm (z : Qubits n) : (if accepted z then branch raw z else 0) =
          if z = y then (if accepted y then weight raw else 0) else 0 := by
        by_cases he : z = y
        · subst z
          simp [branch,hDecode]
        · simp [branch,hDecode,he,Ne.symm he]
      rw [Finset.sum_congr rfl (fun z _ => hTerm z),Finset.sum_ite_eq']
      simp [accepted]
  change (∑ raw : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires raw = sample then weight raw else 0) = _
  simp only [hAt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : accepted y
  · rw [if_pos (show some (wires.map y) = sample from h)]
    simp only [h,if_true,branch,weight]
    exact encodeRegister_decodeZ_weight v n π keys ψ y r
  · rw [if_neg (show ¬some (wires.map y) = sample from h)]
    simp only [if_neg h,Finset.sum_const_zero]

/-- On the compiler's public output order the selected terminal measurements
produce exactly the logical ambient readout marginal. -/
theorem targetHonestTerminalWeight {Ref : Type*} {v : ℕ} (lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (ψ : Qubits (ambientWidth C.n (targetTicketBits lam C)) → Ref → ℂ) (r : Ref) (sample : Option Str) :
    (∑ raw, if targetSelectedTerminalOutput π keys (targetTerminalWires lam C) raw = sample then
      ‖encodeRegister v _ π keys ψ raw r‖ ^ 2 else 0) =
    ∑ y, if ambientReadout (targetTicketBits lam C) C y = sample then ‖ψ y r‖ ^ 2 else 0 := by
  rw [targetSelectedTerminalOutput_weight]
  simp only [targetTerminalWires_readout]

end QSampVerif
