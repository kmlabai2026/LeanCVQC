import Theorems.Lem_QSampVerif_ProtocolTargetTerminalLiteralPads
import Theorems.Lem_QSampVerif_AuthenticatedSelectedTrace
import Theorems.Lem_QSampVerif_CCZNativePacketTwirl
import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ CCZInjection Distillation RealCompilerLayout
open scoped Matrix Kronecker Classical

private abbrev TargetWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The selected register is indexed by the original output ordinals.
The compiler's representation, work and ticket wires are outside it. -/
def targetOutputSelection (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    Fin C.outW.length ↪ Fin (TargetWidth lam C) :=
  (⟨C.outW.get,h.injective_get⟩ : Fin C.outW.length ↪ Fin C.n).trans (ambientData C.n (targetTicketBits lam C))

theorem targetOutputSelection_wires (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    List.ofFn (targetOutputSelection lam C h) = targetTerminalWires lam C := by
  change List.ofFn ((ambientData C.n (targetTicketBits lam C)) ∘ C.outW.get) = _
  rw [← List.map_ofFn,show List.ofFn C.outW.get = C.outW from List.ofFn_getElem]
  rfl

abbrev targetGoodWorkWidth (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :=
  Fintype.card (OutsideSelection (targetOutputSelection lam C h))

noncomputable def targetWorkNumbering (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    OutsideSelection (targetOutputSelection lam C h) ≃ Fin (targetGoodWorkWidth lam C h) :=
  Fintype.equivFin _

private noncomputable def targetSampleColumn (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (b : Qubits C.outW.length) (y : Qubits (targetGoodWorkWidth lam C h)) : ℂ :=
  RealInstr.run (compiledTargetWord lam C) (fun _ => false)
    ((selectedRegister (targetOutputSelection lam C h) Bool).symm (b,y ∘ targetWorkNumbering lam C h))

/-- The unused compiler wires can stay entangled with the sampled logical
output. This is its conditional vector on those wires, trap-encoded with
zero pads in the public packet basis. -/
noncomputable def targetUnpaddedWorkColumn (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (b : Qubits C.outW.length) (w : RegisterBasis v (targetGoodWorkWidth lam C h)) : ℂ :=
  encodeRegister v _ (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun y (_ : Unit) => targetSampleColumn lam C h b y) w ()

theorem targetUnpaddedWorkColumn_weight (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (b : Qubits C.outW.length) :
    (∑ w, ‖targetUnpaddedWorkColumn v lam C h b w‖ ^ 2) =
      compiledTargetLaw lam C (some (List.ofFn b)) := by
  classical
  unfold targetUnpaddedWorkColumn
  rw [encodeRegister_total_weight]
  let select := targetOutputSelection lam C h
  let d := targetGoodWorkWidth lam C h
  let index := targetWorkNumbering lam C h
  let g := Equiv.arrowCongr index.symm (Equiv.refl Bool)
  let e := ((Equiv.refl (Qubits C.outW.length)).prodCongr g).trans (selectedRegister select Bool).symm
  let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
  change (∑ y : Qubits d, ‖targetSampleColumn lam C h b y‖ ^ 2) =
    ∑ x : Qubits (TargetWidth lam C), if ambientReadout (targetTicketBits lam C) C x = some (List.ofFn b) then
      (logical x) ^ 2 else 0
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  have hRead (s : Qubits C.outW.length) (y : Qubits d) :
      ambientReadout (targetTicketBits lam C) C (e (s,y)) = some (List.ofFn s) := by
    unfold ambientReadout
    congr 1
    apply congrArg List.ofFn
    funext j
    exact selectedRegister_symm_used select s (y ∘ index) j
  simp only [hRead,Option.some.injEq,List.ofFn_inj]
  rw [Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl
    intro y _
    change ‖(logical (e (b,y)) : ℂ)‖ ^ 2 = if b = b then (logical (e (b,y))) ^ 2 else 0
    rw [if_pos rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · intro s _ hs
    simp [hs]
  · simp

/-- Each ideal corrected logical history carries an arbitrary pure
ciphertext/reference amplitude in addition to the compiled target state. -/
noncomputable def targetGoodTerminalAmplitude {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (h : C.outW.Nodup) (ξ : R → ℂ) (b : Qubits C.outW.length)
    (z : RegisterBasis v (targetGoodWorkWidth lam C h) × R) : ℂ :=
  targetUnpaddedWorkColumn v lam C h b z.1 * ξ z.2

/-- The work frame is read from the original live-key table, in the
same coordinate order as the unpadded work column. -/
noncomputable def targetTerminalWorkKeys {v : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (keys : RegisterKeys v (TargetWidth lam C)) : RegisterKeys v (targetGoodWorkWidth lam C h) :=
  fun j => keys ((targetWorkNumbering lam C h).symm j).1

/-- The original unmeasured packet coordinates in the complete live
register give the reference's compiler-work index. -/
noncomputable def targetTerminalWorkBasis {v : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (raw : OutsideSelection (targetOutputSelection lam C h) → Report v) : RegisterBasis v (targetGoodWorkWidth lam C h) :=
  raw ∘ (targetWorkNumbering lam C h).symm

/-- Splitting the actual full live-register encoding retains its physical
work packets. Its work frame is precisely a packet pad applied to the
ideal compiled conditional vector. -/
theorem targetGoodTerminal_focus_workPads {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (TargetWidth lam C))
    (ξ : R → ℂ) (b : Qubits C.outW.length)
    (raw : OutsideSelection (targetOutputSelection lam C h) → Report v) (r : R) :
    let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
    let ψ := fun y t => (logical y : ℂ) * ξ t
    focusSelectedRegister (targetOutputSelection lam C h) π keys ψ b (raw,r) =
      ((packetBankPadMatrix π (targetTerminalWorkKeys lam C h keys) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ
        targetGoodTerminalAmplitude v lam C h ξ b) (targetTerminalWorkBasis lam C h raw,r) := by
  intro logical ψ
  let select := targetOutputSelection lam C h
  let d := targetGoodWorkWidth lam C h
  let index := targetWorkNumbering lam C h
  let E := Equiv.arrowCongr index.symm (Equiv.refl Bool)
  let φ (y : Qubits d) (t : R) := targetSampleColumn lam C h b y * ξ t
  have hφ : targetGoodTerminalAmplitude v lam C h ξ b =
      fun z => encodeRegister v d (Equiv.refl _) (fun _ => ⟨0,0⟩) φ z.1 z.2 := by
    funext z
    simp only [targetGoodTerminalAmplitude,targetUnpaddedWorkColumn,encodeRegister,Finset.sum_mul,φ,mul_assoc]
    rfl
  rw [hφ,packetBankPadMatrix_tensor_encodeRegister]
  unfold focusSelectedRegister encodeRegister
  rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Equiv.prod_comp index.symm]
  have hAt (j : Fin d) : E y (index.symm j) = y j := by
    change y (index (index.symm j)) = y j
    rw [index.apply_symm_apply]
  simp only [hAt]
  rfl
/-- Tracing only the unused compiler wires gives the exact compiled
probability times the original auxiliary dyad. -/
theorem targetGoodTerminalAmplitude_trace {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (h : C.outW.Nodup) (ξ : R → ℂ) (b : Qubits C.outW.length) :
    traceExtracted (Matrix.vecMulVec (targetGoodTerminalAmplitude v lam C h ξ b)
      (star (targetGoodTerminalAmplitude v lam C h ξ b))) =
      (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ) • Matrix.vecMulVec ξ (star ξ) := by
  ext r s
  change (∑ w, (targetUnpaddedWorkColumn v lam C h b w * ξ r) *
    star (targetUnpaddedWorkColumn v lam C h b w * ξ s)) =
    (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ) * (ξ r * star (ξ s))
  have hTerm (w : RegisterBasis v (targetGoodWorkWidth lam C h)) :
      (targetUnpaddedWorkColumn v lam C h b w * ξ r) * star (targetUnpaddedWorkColumn v lam C h b w * ξ s) =
        Complex.ofReal (‖targetUnpaddedWorkColumn v lam C h b w‖ ^ 2) * (ξ r * star (ξ s)) := by
    rw [star_mul]
    let a := targetUnpaddedWorkColumn v lam C h b w
    have ha : a * star a = Complex.ofReal (‖a‖ ^ 2) := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [← ha]
    change (a * ξ r) * (star (ξ s) * star a) = _
    ring
  simp only [hTerm,← Finset.sum_mul,← Complex.ofReal_sum,targetUnpaddedWorkColumn_weight]

/-- Independent original work pads erase the unused authenticated compiler
wires, even at a fixed public history and with an arbitrary reference. -/
theorem targetGoodTerminal_work_average {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (ξ : R → ℂ) (b : Qubits C.outW.length) :
    let d := targetGoodWorkWidth lam C h
    let W := RegisterBasis v d
    let P := Fin d → Report v × Report v
    let φ := targetGoodTerminalAmplitude v lam C h ξ b
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
      let U := packetBankPadMatrix π (fun i => padComponents (Positions v) (p i)) ⊗ₖ (1 : Matrix R R ℂ)
      U * Matrix.vecMulVec φ (star φ) * Uᴴ) =
      (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ) • liveReference W (Matrix.vecMulVec ξ (star ξ)) := by
  dsimp only
  rw [packetBankPadMatrix_permuted_average,targetGoodTerminalAmplitude_trace,liveReference,Matrix.kronecker_smul]
  rfl

/-- Joint average of the original consumed output keys and unused work
keys, at fixed raw report and decoded sample, on an arbitrary reference. -/
noncomputable def targetGoodTerminalMatrix {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length) (ξ : R → ℂ)
    (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    Matrix (RegisterBasis v (targetGoodWorkWidth lam C h) × R) (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ :=
  let M := Fin C.outW.length → Report v × Report v
  let P := Fin (targetGoodWorkWidth lam C h) → Report v × Report v
  let φ := targetGoodTerminalAmplitude v lam C h ξ
  (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
    let U := packetBankPadMatrix π (fun i => padComponents (Positions v) (p i)) ⊗ₖ (1 : Matrix R R ℂ)
    U * ((Fintype.card M : ℂ)⁻¹ • (∑ m : M,
      terminalAttackedDecodedDensity π errors (fun i => padComponents _ (m i)) φ raw b)) * Uᴴ)

/-- The terminal good component for one fixed original ciphertext report.
The sum uses the actual output packet pads and the independent work pads.
The operator can be tested by any history- and report-dependent ciphertext
map. A failing low-weight physical flip gives the zero operator. -/
theorem targetGoodTerminal_fixedRaw_matrix {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length)
    (hLow : ∀ i, (MeasurementBasis.z.flipSupport (errors i)).card < 3 ^ v)
    (ξ : R → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    let N := C.outW.length
    let d := targetGoodWorkWidth lam C h
    targetGoodTerminalMatrix v lam C h π errors ξ raw b =
      if ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i) then
        ((Fintype.card (RegisterBasis v N) : ℂ)⁻¹ * (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ)) •
          liveReference (RegisterBasis v d) (Matrix.vecMulVec ξ (star ξ))
      else 0 := by
  dsimp only [targetGoodTerminalMatrix]
  simp only [terminalAttackedDecodedDensity_average π errors _ raw b hLow]
  by_cases hs : ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i)
  · rw [if_pos hs]
    simp only [if_pos hs,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
    rw [smul_comm, targetGoodTerminal_work_average v lam C h π ξ b,smul_smul]
  · rw [if_neg hs]
    simp only [if_neg hs,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero,smul_zero]

/-- The native accepted good contribution is a single scalar multiple of
the compiled target law. The ciphertext operator may retain all internal
and terminal raw reports. Structural choices, decoded gate trajectories,
and the outer Pauli labels can all be included in the history index. -/
theorem targetGoodTerminal_good_sum {R B H : Type*}
    [Fintype R] [DecidableEq R] [Fintype B] [Fintype H]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : H → Equiv.Perm (Positions v)) (errors : H → RegisterKeys v C.outW.length)
    (hLow : ∀ j i, (MeasurementBasis.z.flipSupport (errors j i)).card < 3 ^ v)
    (ξ : H → R → ℂ)
    (K : H → RegisterBasis v C.outW.length → Matrix B (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ) :
    let N := C.outW.length
    let W := RegisterBasis v (targetGoodWorkWidth lam C h)
    let q := ∑ j : H, if ∀ i, MeasurementBasis.z.undetectedFlip v (π j) (errors j i) then
      (Fintype.card (RegisterBasis v N) : ℝ)⁻¹ *
        ∑ raw, refMass (liveReference W (Matrix.vecMulVec (ξ j) (star (ξ j)))) (K j raw)
      else 0
    ∀ b : Qubits C.outW.length,
      (∑ j : H, ∑ raw, refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw)) =
        q * compiledTargetLaw lam C (some (List.ofFn b)) := by
  intro N W q b
  dsimp only [q]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  let p := compiledTargetLaw lam C (some (List.ofFn b))
  by_cases hs : ∀ i, MeasurementBasis.z.undetectedFlip v (π j) (errors j i)
  · have he (raw : RegisterBasis v N) :
        refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw) =
          ((Fintype.card (RegisterBasis v N) : ℝ)⁻¹ * p) *
            refMass (liveReference W (Matrix.vecMulVec (ξ j) (star (ξ j)))) (K j raw) := by
      rw [targetGoodTerminal_fixedRaw_matrix v lam C h (π j) (errors j) (hLow j),if_pos hs]
      rw [show ((Fintype.card (RegisterBasis v N) : ℂ)⁻¹ * (p : ℂ)) =
          Complex.ofReal ((Fintype.card (RegisterBasis v N) : ℝ)⁻¹ * p) by
        rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]]
      exact refMass_realScale _ _ _
    simp only [he,if_pos hs,← Finset.mul_sum]
    ring
  · have he (raw : RegisterBasis v N) :
        refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw) = 0 := by
      rw [targetGoodTerminal_fixedRaw_matrix v lam C h (π j) (errors j) (hLow j),if_neg hs]
      simp only [refMass,Matrix.mul_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    simp only [he,if_neg hs,Finset.sum_const_zero,zero_mul]

end QSampVerif
