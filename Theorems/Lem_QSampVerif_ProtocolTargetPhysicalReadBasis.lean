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

private theorem targetPhysicalFutureRead_fresh_eq {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x y : Qubits ambient) (i n : ℕ)
    (hFit : i+n ≤ Last lam C) (hRead : targetPhysicalFutureRead input x i n hFit = targetPhysicalFutureRead input y i n hFit)
    (j : Fin (Last lam C)) (hStart : i ≤ j.val) (hEnd : j.val < i+n) :
    targetPhysicalFreshRead input j x = targetPhysicalFreshRead input j y := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    let k : Fin (Last lam C) := ⟨i,by omega⟩
    have hFit' : i+1+n ≤ Last lam C := by omega
    change (targetPhysicalFreshRead input k x,targetPhysicalFutureRead input x (i+1) n hFit') =
      (targetPhysicalFreshRead input k y,targetPhysicalFutureRead input y (i+1) n hFit') at hRead
    by_cases he : j.val = i
    · have hj : j = k := Fin.ext he
      rw [hj]
      exact congrArg Prod.fst hRead
    · exact ih (i+1) hFit' (congrArg Prod.snd hRead) (by omega) (by omega)

/-- Physical target wires used by its initially loaded zero and fresh
packet bank. The rest of the actual prover state remains in the carried
reference register. -/
def TargetSelectedPhysicalInput.initialWires {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) : Set (Fin ambient) :=
  Set.range input.initial ∪
    ({w | ∃ i, w ∈ Set.range (input.hadamard i)} ∪
      ({w | ∃ i, w ∈ Set.range (input.root i)} ∪ {w | ∃ i, w ∈ Set.range (input.auxiliary i)}))

/-- The bit basis of the original prover wires outside the loaded
initial target register. -/
abbrev TargetInitialOutside {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) := {w : Fin ambient // w ∉ input.initialWires} → Bool

noncomputable def targetInitialOutsideMass {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (reference : TargetInitialOutside input → ℂ) : ℝ :=
  ∑ r, ‖reference r‖^2

/-- The original full target read depends only on the physical wires of
its loaded packet bank. -/
theorem targetPhysicalInitialRead_eq_on_wires {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) (x y : Qubits ambient)
    (h : ∀ w ∈ input.initialWires, x w = y w) :
    targetPhysicalInitialRead input x = targetPhysicalInitialRead input y := by
  have hFresh (i : Fin (Last lam C)) : targetPhysicalFreshRead input i x = targetPhysicalFreshRead input i y := by
    cases hGate : (compiledTargetWord lam C)[i] with
    | h q =>
      let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
      apply (Equiv.cast (targetGateFresh_hadamard v i q hGate)).injective
      change cast (targetGateFresh_hadamard v i q hGate) (targetPhysicalFreshRead input i x) =
        cast (targetGateFresh_hadamard v i q hGate) (targetPhysicalFreshRead input i y)
      rw [targetPhysicalFreshRead_hadamard input i x q hGate,targetPhysicalFreshRead_hadamard input i y q hGate]
      have hw (r : Fin 2) (p : Positions v) :
          x (input.hadamard j (r,finProdFinEquiv p)) = y (input.hadamard j (r,finProdFinEquiv p)) :=
        h _ (Or.inr (Or.inl ⟨j,⟨(r,finProdFinEquiv p),rfl⟩⟩))
      exact Prod.ext (funext fun p => congrArg packetBit (hw 0 p)) (funext fun p => congrArg packetBit (hw 1 p))
    | ccz a d e =>
      let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
      apply (Equiv.cast (targetGateFresh_ccz v i a d e hGate)).injective
      change cast (targetGateFresh_ccz v i a d e hGate) (targetPhysicalFreshRead input i x) =
        cast (targetGateFresh_ccz v i a d e hGate) (targetPhysicalFreshRead input i y)
      rw [targetPhysicalFreshRead_ccz input i x a d e hGate,targetPhysicalFreshRead_ccz input i y a d e hGate]
      refine Prod.ext (funext fun r => funext fun p => ?_) (funext fun r => funext fun p => ?_)
      · exact congrArg packetBit (h _ (Or.inr (Or.inr (Or.inl ⟨j,⟨(r,finProdFinEquiv p),rfl⟩⟩))))
      · exact congrArg packetBit (h _ (Or.inr (Or.inr (Or.inr ⟨j,⟨(r,finProdFinEquiv p),rfl⟩⟩))))
  have hFuture (n i : ℕ) (hFit : i+n ≤ Last lam C) :
      targetPhysicalFutureRead input x i n hFit = targetPhysicalFutureRead input y i n hFit := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      let j : Fin (Last lam C) := ⟨i,by omega⟩
      have hTail : i+1+n ≤ Last lam C := by omega
      exact Prod.ext (hFresh j) (ih (i+1) hTail)
  have hLive (r : Fin (Width lam C)) (p : Positions v) :
      x (input.initial (r,finProdFinEquiv p)) = y (input.initial (r,finProdFinEquiv p)) :=
    h _ (Or.inl ⟨(r,finProdFinEquiv p),rfl⟩)
  exact Prod.ext (funext fun r => funext fun p => congrArg packetBit (hLive r p))
    (Prod.ext (hFuture (Last lam C) 0 (by simp)) rfl)

private theorem targetPacketBit_injective : Function.Injective packetBit := by
  intro x y h
  cases x <;> cases y <;> simp [packetBit] at h ⊢

/-- The initialized ciphertext read and the untouched outside bits
together distinguish every joint physical basis state. -/
theorem targetPhysicalInitialRead_joint_injective {v lam ambient : ℕ} {C : TargetCircuit}
    (input : TargetSelectedPhysicalInput v lam C ambient) :
    let outside (x : Qubits ambient) (w : {w : Fin ambient // w ∉ input.initialWires}) := x w.val
    Function.Injective (fun x => (targetPhysicalInitialRead input x,outside x)) := by
  intro outside x y h
  have hCore : targetPhysicalInitialRead input x = targetPhysicalInitialRead input y := congrArg Prod.fst h
  have hRest : outside x = outside y := congrArg Prod.snd h
  have hLive := congrArg Prod.fst hCore
  have hFuture := congrArg (Prod.fst ∘ Prod.snd) hCore
  have hFresh (i : Fin (Last lam C)) : targetPhysicalFreshRead input i x = targetPhysicalFreshRead input i y :=
    targetPhysicalFutureRead_fresh_eq input x y 0 (Last lam C) (by simp) hFuture i (Nat.zero_le _) (by simp)
  have hHadamard (i : TargetHadamardIndex lam C) (r : Fin 2) (w : Fin (3*7^v)) :
      x (input.hadamard i (r,w)) = y (input.hadamard i (r,w)) := by
    have hGate : ∃ q, (compiledTargetWord lam C)[i.val] = .h q := by
      cases hg : (compiledTargetWord lam C)[i.val] with
      | h q => exact ⟨q,rfl⟩
      | ccz a d e => have hi := i.2; rw [hg] at hi; contradiction
    obtain ⟨q,hGate⟩ := hGate
    have hCast := congrArg (cast (targetGateFresh_hadamard v i.val q hGate)) (hFresh i.val)
    rw [targetPhysicalFreshRead_hadamard input i.val x q hGate,targetPhysicalFreshRead_hadamard input i.val y q hGate] at hCast
    let word (φ : Qubits ambient) (r : Fin 2) : Report v :=
      fun p => packetBit (φ (input.hadamard i (r,finProdFinEquiv p)))
    have hWord : word x r = word y r := by
      fin_cases r
      · exact congrArg Prod.fst hCast
      · exact congrArg Prod.snd hCast
    have hBit := congrFun hWord (finProdFinEquiv.symm w)
    change packetBit (x (input.hadamard i (r,finProdFinEquiv (finProdFinEquiv.symm w)))) = _ at hBit
    exact targetPacketBit_injective (by simpa only [word,Equiv.apply_symm_apply] using hBit)
  have hCCZ (i : TargetCCZIndex lam C) :
      (∀ p, x (input.root i p) = y (input.root i p)) ∧ (∀ p, x (input.auxiliary i p) = y (input.auxiliary i p)) := by
    have hGate : ∃ a d e, (compiledTargetWord lam C)[i.val] = .ccz a d e := by
      cases hg : (compiledTargetWord lam C)[i.val] with
      | h q => exact (i.2 (by simp [hg,PhysicalEmitter.gateTag])).elim
      | ccz a d e => exact ⟨a,d,e,rfl⟩
    obtain ⟨a,d,e,hGate⟩ := hGate
    have hCast := congrArg (cast (targetGateFresh_ccz v i.val a d e hGate)) (hFresh i.val)
    rw [targetPhysicalFreshRead_ccz input i.val x a d e hGate,targetPhysicalFreshRead_ccz input i.val y a d e hGate] at hCast
    let root (φ : Qubits ambient) (r : Fin 3) : Report v :=
      fun p => packetBit (φ (input.root i (r,finProdFinEquiv p)))
    let fresh (φ : Qubits ambient) (r : TargetCCZAuxPacket) : Report v :=
      fun p => packetBit (φ (input.auxiliary i (r,finProdFinEquiv p)))
    have hRoot : root x = root y := congrArg Prod.fst hCast
    have hAux : fresh x = fresh y := congrArg Prod.snd hCast
    constructor
    · rintro ⟨r,w⟩
      have hBit := congrFun (congrFun hRoot r) (finProdFinEquiv.symm w)
      exact targetPacketBit_injective (by simpa only [root,Equiv.apply_symm_apply] using hBit)
    · rintro ⟨r,w⟩
      have hBit := congrFun (congrFun hAux r) (finProdFinEquiv.symm w)
      exact targetPacketBit_injective (by simpa only [fresh,Equiv.apply_symm_apply] using hBit)
  funext w
  by_cases hw : w ∈ input.initialWires
  · rcases hw with ⟨⟨r,p⟩,rfl⟩ | ⟨i,⟨⟨r,p⟩,rfl⟩⟩ | ⟨i,⟨p,rfl⟩⟩ | ⟨i,⟨p,rfl⟩⟩
    · have hBit := congrFun (congrFun hLive r) (finProdFinEquiv.symm p)
      change packetBit (x (input.initial (r,finProdFinEquiv (finProdFinEquiv.symm p)))) =
        packetBit (y (input.initial (r,finProdFinEquiv (finProdFinEquiv.symm p)))) at hBit
      exact targetPacketBit_injective (by simpa only [Equiv.apply_symm_apply] using hBit)
    · exact hHadamard i r p
    · exact (hCCZ i).1 p
    · exact (hCCZ i).2 p
  · exact congrFun hRest ⟨w,hw⟩

end QSampVerif
