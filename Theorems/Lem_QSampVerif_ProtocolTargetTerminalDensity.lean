import Theorems.Lem_QSampVerif_ProtocolTargetTerminalPath
import Theorems.Lem_QSampVerif_AuthenticatedDecodedDensity

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ RealCompilerLayout NativeEvalProgram
open scoped Matrix Kronecker

/-- The public padded terminal reply is unchanged by the unmeasured
coordinates of the original core basis. -/
theorem targetTerminalEmit_eq_of_basis {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (q : Fin n) {x y : Qubits ambient}
    (h : (ambientPacketBasis place x).1 = (ambientPacketBasis place y).1) :
    evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports x =
      evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports y := by
  have hWire (i : Fin (3*7^v)) : x (place (q,i)) = y (place (q,i)) := by
    have hBit := congrFun (congrFun h q) (finProdFinEquiv.symm i)
    simp only [ambientPacketBasis_used,Equiv.apply_symm_apply] at hBit
    have hInject : Function.Injective packetBit := by decide
    exact hInject hBit
  funext j
  unfold evalReport nativePacketReadEval packetCliffordEval
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (Option.map x (List.ofFn (fun i : Fin (3*7^v) => place (q,i)))[j.val]?).getD false =
    (Option.map y (List.ofFn (fun i : Fin (3*7^v) => place (q,i)))[j.val]?).getD false
  by_cases hj : j.val < 3*7^v
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj),List.getElem_ofFn]
    exact hWire ⟨j.val,hj⟩
  · rw [List.getElem?_eq_none (by simpa only [List.length_ofFn,Nat.not_lt] using hj)]
    rfl

/-- Sum the actual padded terminal transcript fibers, keeping both entries
of the unmeasured physical reference. The placed packet index is traced
out, including the logical work wires discarded by the compiler. -/
noncomputable def targetTerminalEvalDensity {v n ambient gates reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n))
    (ψ : QState ambient) (accepts : (Fin wires.length → Qubits reports) → Prop) :
    Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ := by
  classical
  exact ∑ raw : Fin wires.length → Qubits reports,
    if accepts raw then
      ∑ a : RegisterBasis v n, let φ := (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep ψ
        let retained (r : AmbientPacketReference place) := φ ((ambientPacketBasis place).symm (a,r))
        Matrix.vecMulVec retained (star retained)
    else 0

/-- The strict selected decoder gives the same reference-valued effect
as measuring the corresponding logical output wires in their declared order. -/
theorem targetSelectedTerminalDensity_eq {R : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (wires : List (Fin n)) (ψ : Qubits n → R → ℂ) (sample : Option Str) :
    (∑ raw : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires raw = sample then
      Matrix.vecMulVec (encodeRegister v n π keys ψ raw) (star (encodeRegister v n π keys ψ raw)) else 0) =
    ∑ y : Qubits n, if some (wires.map y) = sample then Matrix.vecMulVec (ψ y) (star (ψ y)) else 0 := by
  classical
  let D (a : RegisterBasis v n) := Matrix.vecMulVec (encodeRegister v n π keys ψ a) (star (encodeRegister v n π keys ψ a))
  have hAt (a : RegisterBasis v n) :
      (if targetSelectedTerminalOutput π keys wires a = sample then D a else 0) =
        ∑ y : Qubits n, if some (wires.map y) = sample then
          (if decodeRegisterZ v n π keys a = some y then D a else 0) else 0 := by
    cases hDecode : decodeRegisterZ v n π keys a with
    | none =>
      have hZero : D a = 0 := by
        ext r s
        simp [D,Matrix.vecMulVec_apply,encodeRegister_decodeZ_factor,hDecode]
      simp [hZero]
    | some y =>
      rw [targetSelectedTerminalOutput_of_decode π keys wires a y hDecode]
      have hTerm (z : Qubits n) : (if some (wires.map z) = sample then
          (if some y = some z then D a else 0) else 0) =
          if z = y then (if some (wires.map y) = sample then D a else 0) else 0 := by
        by_cases he : z = y
        · subst z
          simp
        · simp [he,Ne.symm he]
      simp only [hTerm,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change (∑ a : RegisterBasis v n, if targetSelectedTerminalOutput π keys wires a = sample then D a else 0) = _
  simp only [hAt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : some (wires.map y) = sample
  · simp only [h,if_true]
    exact decodedRegisterZDensity_eq v n π keys ψ y
  · simp only [h,if_false,Finset.sum_const_zero]

/-- Keep an arbitrary quantum reference through the original padded Z
commands and through the strict verifier output decoder. -/
theorem targetTerminalEvalRecords_density {v n ambient gates reports : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin n)) (hCount : 3*7^v ≤ reports)
    (ψ : Qubits n → AmbientPacketReference place → ℂ) (sample : Option Str) :
    targetTerminalEvalDensity (gates := gates) place wires (ambientPacketState place (encodeRegister v n π keys ψ))
      (fun raw : Fin wires.length → Qubits reports => targetTerminalReplyOutput π keys wires raw = sample) =
    ∑ y : Qubits n, if some (wires.map y) = sample then Matrix.vecMulVec (ψ y) (star (ψ y)) else 0 := by
  classical
  let basis (a : RegisterBasis v n) (r : AmbientPacketReference place) := (ambientPacketBasis place).symm (a,r)
  let emit (a : RegisterBasis v n) (i : Fin wires.length) :=
    evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports (basis a (fun _ => false))
  have hEmit (a : RegisterBasis v n) (r : AmbientPacketReference place) (i : Fin wires.length) :
      evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) reports (basis a r) = emit a i :=
    targetTerminalEmit_eq_of_basis place wires[i] (by simp only [basis,Equiv.apply_symm_apply])
  have hDecode (a : RegisterBasis v n) :
      targetTerminalReplyOutput π keys wires (emit a) = targetSelectedTerminalOutput π keys wires a := by
    simpa only [basis,Equiv.apply_symm_apply,emit] using
      targetTerminalReplyOutput_onBasis π keys place wires hCount (basis a (fun _ => false))
  let D (a : RegisterBasis v n) := Matrix.vecMulVec (encodeRegister v n π keys ψ a) (star (encodeRegister v n π keys ψ a))
  have hPart (a : RegisterBasis v n) (raw : Fin wires.length → Qubits reports) :
      (let φ := (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep
          (ambientPacketState place (encodeRegister v n π keys ψ))
       let retained (r : AmbientPacketReference place) := φ (basis a r)
       Matrix.vecMulVec retained (star retained)) =
      if raw = emit a then D a else 0 := by
    have hVec (r : AmbientPacketReference place) :
        (targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep
          (ambientPacketState place (encodeRegister v n π keys ψ)) (basis a r) =
        if emit a = raw then encodeRegister v n π keys ψ a r else 0 := by
      simp only [targetTerminalEvalRecords_apply,hEmit,ambientPacketState,basis,Equiv.apply_symm_apply]
    dsimp only
    ext r s
    dsimp only [Matrix.vecMulVec_apply,Pi.star_apply]
    rw [hVec,hVec]
    by_cases h : raw = emit a
    · simp [h,D,Matrix.vecMulVec_apply]
    · simp [h,Ne.symm h]
  rw [← targetSelectedTerminalDensity_eq π keys wires ψ sample]
  dsimp only [basis] at hPart
  simp only [targetTerminalEvalDensity,hPart]
  change (∑ raw, if targetTerminalReplyOutput π keys wires raw = sample then
        ∑ a, if raw = emit a then D a else 0 else 0) =
    ∑ a, if targetSelectedTerminalOutput π keys wires a = sample then D a else 0
  have hMove (raw : Fin wires.length → Qubits reports) :
      (if targetTerminalReplyOutput π keys wires raw = sample then
          ∑ a, if raw = emit a then D a else 0 else 0) =
        ∑ a, if raw = emit a then
          (if targetSelectedTerminalOutput π keys wires a = sample then D a else 0) else 0 := by
    by_cases hOut : targetTerminalReplyOutput π keys wires raw = sample
    · rw [if_pos hOut]
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : raw = emit a
      · subst raw
        simp [← hDecode,hOut]
      · simp [he]
    · rw [if_neg hOut]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_cases he : raw = emit a
      · subst raw
        simp [← hDecode,hOut]
      · simp [he]
  simp only [hMove]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

end QSampVerif
