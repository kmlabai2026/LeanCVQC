import Theorems.Lem_QSampVerif_ProtocolTargetOrderReference
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSelectedCommand
import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryFromLayout

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeEvalProgram NativeProgramEncoding
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Wires (v : ℕ) := Fin (3*7^v)

/-- The original physical preparation locations held fixed across the
target pad and strict decoder sums. The taken members of resource
distillation are already reflected in the three root packets. -/
structure TargetSelectedPhysicalInput (v lam : ℕ) (C : TargetCircuit) (ambient : ℕ) where
  initial : Fin (Width lam C) × Wires v → Fin ambient
  hadamard : TargetHadamardIndex lam C → Fin 2 × Wires v → Fin ambient
  root : TargetCCZIndex lam C → Fin 3 × Wires v → Fin ambient
  auxiliary : TargetCCZIndex lam C → TargetCCZAuxPacket × Wires v → Fin ambient

namespace TargetSelectedPhysicalInput

variable {v lam ambient : ℕ} {C : TargetCircuit}

abbrev Live (v lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := Fin (Width lam C) × Wires v → Fin ambient

/-- Install the three original CCZ survivors in the three written slots. -/
noncomputable def writeCCZ (operands : Fin 3 → Fin (Width lam C))
    (outputs : Fin 3 × Wires v → Fin ambient) (live : Live v lam C ambient) : Live v lam C ambient :=
  fun (q,j) => if h : ∃ r, operands r = q then outputs (h.choose,j) else live (q,j)

theorem writeCCZ_written (operands : Fin 3 ↪ Fin (Width lam C))
    (outputs : Fin 3 × Wires v → Fin ambient) (live : Live v lam C ambient) (r : Fin 3) (j : Wires v) :
    writeCCZ operands outputs live (operands r,j) = outputs (r,j) := by
  have h : ∃ q, operands q = operands r := ⟨r,rfl⟩
  rw [writeCCZ,dif_pos h,operands.injective h.choose_spec]

/-- The selected original CCZ output packets are fresh endpoints and
have no dependence on the incoming keys or the current live chart. -/
def survivors (input : TargetSelectedPhysicalInput v lam C ambient) (i : TargetCCZIndex lam C)
    (member : Fin 3 → Bool) : Fin 3 × Wires v → Fin ambient :=
  fun (r,j) => input.auxiliary i (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r),j)

private noncomputable def advanceAt (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (Last lam C))
    (live : Live v lam C ambient) : (g : RealInstr (Width lam C)) → (compiledTargetWord lam C)[i] = g → Live v lam C ambient
  | .h q,hGate =>
    let h : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by rw [hGate]; rfl
    fun (r,j) => if q = r then input.hadamard ⟨i,h⟩ (1,j) else live (r,j)
  | .ccz a b c,hGate =>
    let h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by
      simp [hGate,PhysicalEmitter.gateTag]
    writeCCZ (![a,b,c] : Fin 3 → Fin (Width lam C)) (input.survivors ⟨i,h⟩ (fun g => selected (⟨i,h⟩,g))) live

/-- Advance the carried physical chart using the fixed target members. -/
noncomputable def advance (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (Last lam C))
    (live : Live v lam C ambient) : Live v lam C ambient :=
  advanceAt input selected i live (compiledTargetWord lam C)[i] rfl

private theorem advance_on (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (Last lam C))
    (live : Live v lam C ambient) (g : RealInstr (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = g) :
    input.advance selected i live = advanceAt input selected i live g hGate := by
  cases hGate
  rfl

/-- The physical state before each original compiled instruction. -/
noncomputable def liveAt (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) : ℕ → Live v lam C ambient
  | 0 => input.initial
  | k+1 => if h : k < Last lam C then input.advance selected ⟨k,h⟩ (input.liveAt selected k) else input.liveAt selected k

theorem liveAt_hadamard (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (i : Fin (Last lam C))
    (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q) (p : Fin (Width lam C) × Wires v) :
    input.liveAt selected (i.val+1) p =
      if q = p.1 then input.hadamard ⟨i,by rw [hGate]; rfl⟩ (1,p.2) else input.liveAt selected i.val p := by
  rw [liveAt,dif_pos i.isLt,advance_on input selected i _ _ hGate]
  cases p
  rfl

theorem liveAt_ccz (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (i : TargetCCZIndex lam C)
    (operands : Fin 3 → Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz (operands 0) (operands 1) (operands 2)) :
    input.liveAt selected (i.val.val+1) = writeCCZ operands (input.survivors i (fun g => selected (i,g)))
      (input.liveAt selected i.val.val) := by
  rw [liveAt,dif_pos i.val.isLt,advance_on input selected i.val _ _ hGate]
  have h : ![operands 0,operands 1,operands 2] = operands := by
    funext r
    fin_cases r <;> rfl
  change writeCCZ ![operands 0,operands 1,operands 2] _ _ = _
  rw [h]

/-- All six original CCZ input packets and the fresh auxiliary bank,
in exactly the argument order of the original evaluator command. -/
def bank (input : TargetSelectedPhysicalInput v lam C ambient) (i : TargetCCZIndex lam C)
    (operands : Fin 3 → Fin (Width lam C)) (live : Live v lam C ambient) :
    (Fin 6 ⊕ TargetCCZAuxPacket) × Wires v → Fin ambient
  | (.inr p,j) => input.auxiliary i (p,j)
  | (.inl q,j) => match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm q with
    | .inl r => input.root i (r,j)
    | .inr r => live (operands r,j)

theorem bank_eq_geometry (input : TargetSelectedPhysicalInput v lam C ambient) (i : TargetCCZIndex lam C)
    (operands : Fin 3 → Fin (Width lam C)) (live : Live v lam C ambient)
    {base depth : ℕ} {roster : List Str} {R : TargetCCZAuxiliaryBank v base depth roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient)
    (hRoot : ∀ r j, G.incomingPlace ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inl r),j) = input.root i (r,j))
    (hData : ∀ r j, G.incomingPlace ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r),j) = live (operands r,j))
    (hFresh : ∀ p j, G.place (.inr p,j) = input.auxiliary i (p,j)) :
    input.bank i operands live = G.place := by
  funext p
  obtain ⟨q,j⟩ := p
  cases q with
  | inr q => exact (hFresh q j).symm
  | inl q =>
    obtain ⟨r,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective q
    cases r with
    | inl r =>
      simp only [bank,Equiv.symm_apply_apply]
      exact (hRoot r j).symm.trans rfl
    | inr r =>
      simp only [bank,Equiv.symm_apply_apply]
      exact (hData r j).symm.trans rfl

private noncomputable def placedCommand {α : Type} (placement : α → Fin ambient)
    (command : (α ↪ Fin ambient) → Str) : Str :=
  if h : Function.Injective placement then command ⟨placement,h⟩ else []

private theorem placedCommand_eq {α : Type} (placement : α → Fin ambient)
    (e : α ↪ Fin ambient) (h : placement = e) (command : (α ↪ Fin ambient) → Str) :
    placedCommand placement command = command e := by
  rw [h,placedCommand,dif_pos e.injective]
  rfl

private noncomputable def commandAt (input : TargetSelectedPhysicalInput v lam C ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (gates reports : ℕ) {k : ℕ} : TargetChronologicalRead lam C k → Str
    | .hadamard i q hGate =>
      let hi : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by rw [hGate]; rfl
      let placement (p : Fin 2 × Wires v) := if p.1 = 0 then input.liveAt selected i.val (q,p.2)
        else input.hadamard ⟨i,hi⟩ (0,p.2)
      placedCommand placement fun place => evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl
    | .ccz i a b c stage hGate =>
      let hi : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by simp [hGate,PhysicalEmitter.gateTag]
      let placement := input.bank ⟨i,hi⟩ ![a,b,c] (input.liveAt selected i.val)
      placedCommand placement fun place => targetSelectedCCZCommand place split tracks (fun g => selected (⟨i,hi⟩,g)) stage gates reports
    | .terminal j =>
      let q := (targetTerminalWires lam C)[j]
      let placement (p : Fin 1 × Wires v) := input.liveAt selected (Last lam C) (q,p.2)
      placedCommand placement fun place => evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl

/-- The physical command at the original target cut. Its only adaptive
target choice is the table of physically selected members. -/
noncomputable def command (input : TargetSelectedPhysicalInput v lam C ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (gates reports k : ℕ) : Str :=
  if h : k < (targetReadRounds lam C).length then input.commandAt split tracks selected gates reports (targetChronologicalReadAt h) else []

private theorem command_on (input : TargetSelectedPhysicalInput v lam C ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (gates reports : ℕ) {k : ℕ} (r : TargetChronologicalRead lam C k) :
    input.command split tracks selected gates reports k = input.commandAt split tracks selected gates reports r := by
  have hk := (List.getElem?_eq_some_iff.mp r.getElem).choose
  rw [command,dif_pos hk,Subsingleton.elim (targetChronologicalReadAt hk) r]

theorem command_hadamard (input : TargetSelectedPhysicalInput v lam C ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (gates reports : ℕ) (i : Fin (Last lam C))
    (q : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (place : Fin 2 × Wires v ↪ Fin ambient)
    (hOld : ∀ j, place (0,j) = input.liveAt selected i.val (q,j))
    (hFirst : ∀ j, place (1,j) = input.hadamard ⟨i,by rw [hGate]; rfl⟩ (0,j)) :
    input.command split tracks selected gates reports (targetReadGateStart lam C i.val) =
      evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl := by
  rw [command_on input split tracks selected gates reports (.hadamard i q hGate)]
  simp only [commandAt]
  apply placedCommand_eq _ place
  funext p
  obtain ⟨r,j⟩ := p
  fin_cases r
  · exact (if_pos rfl).trans (hOld j).symm
  · exact (if_neg (show (1 : Fin 2) ≠ 0 by decide)).trans (hFirst j).symm

theorem command_ccz (input : TargetSelectedPhysicalInput v lam C ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (gates reports : ℕ) (i : TargetCCZIndex lam C)
    (operands : Fin 3 → Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz (operands 0) (operands 1) (operands 2)) (s : Fin 10)
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Wires v ↪ Fin ambient)
    (hPlace : input.bank i operands (input.liveAt selected i.val.val) = place) :
    input.command split tracks selected gates reports (targetReadGateStart lam C i.val.val+s.val) =
      targetSelectedCCZCommand place split tracks (fun g => selected (i,g)) s gates reports := by
  rw [command_on input split tracks selected gates reports (.ccz i.val (operands 0) (operands 1) (operands 2) s hGate)]
  simp only [commandAt]
  apply placedCommand_eq _ place _
  have h : ![operands 0,operands 1,operands 2] = operands := by
    funext r
    fin_cases r <;> rfl
  rw [h]
  exact hPlace

theorem command_terminal (input : TargetSelectedPhysicalInput v lam C ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (gates reports : ℕ)
    (i : Fin (targetTerminalWires lam C).length) (place : Fin 1 × Wires v ↪ Fin ambient)
    (hPlace : ∀ j, place (0,j) = input.liveAt selected (Last lam C) ((targetTerminalWires lam C)[i],j)) :
    input.command split tracks selected gates reports (targetReadGateStart lam C (Last lam C)+i.val) =
      evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl := by
  rw [command_on input split tracks selected gates reports (.terminal i)]
  simp only [commandAt]
  apply placedCommand_eq _ place _
  funext p
  obtain ⟨r,j⟩ := p
  have h : r = 0 := Subsingleton.elim _ _
  subst r
  exact (hPlace j).symm

end TargetSelectedPhysicalInput

end QSampVerif
