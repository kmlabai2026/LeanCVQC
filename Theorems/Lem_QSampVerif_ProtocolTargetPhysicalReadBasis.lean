import Theorems.Lem_QSampVerif_ProtocolTargetSelectedSchedule
import Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private noncomputable def targetPhysicalFreshReadAt {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (Last lam C)) (x : Qubits ambient) :
    (g : RealInstr (Width lam C)) → (compiledTargetWord lam C)[i] = g → targetGateFreshBasis v lam C i
  | .h q,h =>
    let j : TargetHadamardIndex lam C := ⟨i,by rw [h]; rfl⟩
    let read (r : Fin 2) : Report v := fun p => packetBit (x (input.hadamard j (r,finProdFinEquiv p)))
    cast (targetGateFresh_hadamard v i q h).symm (read 0,read 1)
  | .ccz a d e,h =>
    let j : TargetCCZIndex lam C := ⟨i,by simp [h,PhysicalEmitter.gateTag]⟩
    let readRoot (r : Fin 3) : Report v := fun p => packetBit (x (input.root j (r,finProdFinEquiv p)))
    let readFresh (r : TargetCCZAuxPacket) : Report v := fun p => packetBit (x (input.auxiliary j (r,finProdFinEquiv p)))
    cast (targetGateFresh_ccz v i a d e h).symm (readRoot,readFresh)

/-- Read one unopened resource in its own original physical packet
order, on the carried whole-gate basis. -/
noncomputable def targetPhysicalFreshRead {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (Last lam C)) (x : Qubits ambient) :
    targetGateFreshBasis v lam C i :=
  targetPhysicalFreshReadAt input i x (compiledTargetWord lam C)[i] rfl

private theorem targetPhysicalFreshRead_on {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (Last lam C)) (x : Qubits ambient)
    (g : RealInstr (Width lam C)) (h : (compiledTargetWord lam C)[i] = g) :
    targetPhysicalFreshRead input i x = targetPhysicalFreshReadAt input i x g h := by
  cases h
  rfl

theorem targetPhysicalFreshRead_hadamard {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (Last lam C)) (x : Qubits ambient)
    (q : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .h q) :
    let j : TargetHadamardIndex lam C := ⟨i,by rw [h]; rfl⟩
    let read (r : Fin 2) : Report v := fun p => packetBit (x (input.hadamard j (r,finProdFinEquiv p)))
    cast (targetGateFresh_hadamard v i q h) (targetPhysicalFreshRead input i x) = (read 0,read 1) := by
  intro j read
  rw [targetPhysicalFreshRead_on input i x (.h q) h]
  exact (Equiv.cast (targetGateFresh_hadamard v i q h)).apply_symm_apply (read 0,read 1)

theorem targetPhysicalFreshRead_ccz {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (i : Fin (Last lam C)) (x : Qubits ambient)
    (a d e : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a d e) :
    let j : TargetCCZIndex lam C := ⟨i,by simp [h,PhysicalEmitter.gateTag]⟩
    let readRoot (r : Fin 3) : Report v := fun p => packetBit (x (input.root j (r,finProdFinEquiv p)))
    let readFresh (r : TargetCCZAuxPacket) : Report v := fun p => packetBit (x (input.auxiliary j (r,finProdFinEquiv p)))
    cast (targetGateFresh_ccz v i a d e h) (targetPhysicalFreshRead input i x) = (readRoot,readFresh) := by
  intro j readRoot readFresh
  rw [targetPhysicalFreshRead_on input i x (.ccz a d e) h]
  exact (Equiv.cast (targetGateFresh_ccz v i a d e h)).apply_symm_apply (readRoot,readFresh)

/-- The physical unopened packet coordinates, assembled in original
compiler order, depend only on the placed resource geometry. -/
noncomputable def targetPhysicalFutureRead {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x : Qubits ambient) :
    (i h : ℕ) → i+h ≤ Last lam C → targetGateFutureBasis v lam C i h
  | _,0,_ => ()
  | i,h+1,fit =>
    (targetPhysicalFreshRead input ⟨i,by omega⟩ x,targetPhysicalFutureRead input x (i+1) h (by omega))

/-- The exact initialized live and unopened original physical packet
positions before the first literal target read. -/
noncomputable def targetPhysicalInitialRead {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x : Qubits ambient) :
    TargetGateBoundaryBasis v lam C Unit 0 :=
  (fun r p => packetBit (x (input.initial (r,finProdFinEquiv p))),
    targetPhysicalFutureRead input x 0 (Last lam C) (by simp),())

end QSampVerif
