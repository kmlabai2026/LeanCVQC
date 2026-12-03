import Theorems.Lem_QSampVerif_MBQCHonestRoundTemplate
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint
import Theorems.Lem_QSampVerif_InteractionProbabilities
import Theorems.Lem_QSampVerif_MBQCEdgeRuntime

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeControlledGates BoundedStackExecution
open scoped Matrix Classical Kronecker

noncomputable section

private theorem state_eq_of_support_and_mass {X : Type*} [Fintype X] (real expected : X → ℂ)
    (hMass : bornWeight real = bornWeight expected)
    (hSupport : ∀ x, expected x ≠ 0 → real x = expected x) : real = expected := by
  let d (x : X) := ‖real x‖ ^ 2 - ‖expected x‖ ^ 2
  have hPos (x : X) : 0 ≤ d x := by
    by_cases hx : expected x = 0
    · simp [d, hx]
    · simp [d, hSupport x hx]
  have hSum : ∑ x, d x = 0 := by
    change ∑ x, (‖real x‖ ^ 2 - ‖expected x‖ ^ 2) = 0
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hMass
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hPos x)).mp hSum
  funext x
  by_cases hx : expected x = 0
  · have h := hZero x (Finset.mem_univ x)
    have hSq : ‖real x‖ ^ 2 = 0 := by simpa only [d, hx, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using h
    exact (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖real x‖])).trans hx.symm
  · exact hSupport x hx

private theorem hMat_eq_hadamard : hMat = hadamard := by
  ext a b
  cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv]

private theorem tMat_eq_gateT : tMat = gateT := by
  ext a b
  cases a <;> cases b <;> simp [tMat, gateT]

private theorem apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem phase_bornWeight {n : ℕ} (q : Fin n) (k : ℕ) (ψ : QState n) :
    bornWeight (apply1 (gateT ^ k) q ψ) = bornWeight ψ := by
  rw [← repeatedOneWire (.t q) gateT q (by funext u; simp only [Instr.apply, tMat_eq_gateT])]
  exact runLayered_preserves_born_weight [List.replicate k (.t q)] ψ

private theorem hPhase_bornWeight {n : ℕ} (q : Fin n) (k : ℕ) (ψ : QState n) :
    bornWeight (apply1 (hadamard * gateT ^ k) q ψ) = bornWeight ψ := by
  rw [← apply1_comp, ← hMat_eq_hadamard]
  calc
    _ = bornWeight (apply1 (gateT ^ k) q ψ) :=
      runLayered_preserves_born_weight [[.h q]] _
    _ = _ := phase_bornWeight q k ψ

/-- Native honest horizontal operation on the full joint state. The exact
matrix rule includes all message and ancillary support, with no assumption
that the two data wires are unentangled. -/
theorem MBQCHorizontalPorts.step_run_full {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let packet := padEnc (List.ofFn (phaseBits δ))
    let loaded := loadX P.step.inW packet ψ
    runLayered P.step.circ loaded =
      apply1 (hadamard * gateT ^ δ.val) P.left (runLayer (controlledZ P.left P.right P.leftRight) loaded) := by
  let packet := padEnc (List.ofFn (phaseBits δ))
  let mask := xmask P.step.inW packet
  let loaded := loadX P.step.inW packet ψ
  let turned := runLayer (controlledZ P.left P.right P.leftRight) loaded
  let expected := apply1 (hadamard * gateT ^ δ.val) P.left turned
  let actual := runLayered P.step.circ loaded
  let ready (x : Qubits n) := x P.scratch = false ∧ ∀ j, x (P.message j) = mask (P.message j)
  have hMask : mask P.scratch = false := by
    change xmask (List.ofFn P.message) packet P.scratch = false
    rw [Padded.xmask_ofFn]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.messageScratch j hj)
  have hLoaded (x : Qubits n) (hx : loaded x ≠ 0) : ready x := by
    let y : Qubits n := fun i => xor (x i) (mask i)
    have hy : ψ y ≠ 0 := hx
    obtain ⟨hs, hBits⟩ := hFresh y hy
    refine ⟨?_, ?_⟩
    · change xor (x P.scratch) (mask P.scratch) = false at hs
      rwa [hMask, Bool.xor_false] at hs
    · intro j
      have hu := hBits j
      change xor (x (P.message j)) (mask (P.message j)) = false at hu
      have hXor : ∀ a b : Bool, xor a b = false → a = b := by decide
      exact hXor _ _ hu
  have hExpected (x : Qubits n) (hx : expected x ≠ 0) : ready x := by
    by_contra hn
    apply hx
    unfold expected apply1
    apply Finset.sum_eq_zero
    intro c _
    let y := Function.update x P.left c
    have hRead : ready y ↔ ready x := by
      unfold ready
      change (Function.update x P.left c P.scratch = false ∧ _) ↔ _
      rw [Function.update_of_ne P.leftScratch.symm]
      apply and_congr_right
      intro _
      constructor <;> intro h j
      · simpa only [y, Function.update_of_ne (P.messageLeft j)] using h j
      · simpa only [y, Function.update_of_ne (P.messageLeft j)] using h j
    have hZero : loaded y = 0 := by
      by_contra h
      exact hn (hRead.mp (hLoaded y h))
    change _ * turned y = 0
    simp [turned, run_controlledZ, hZero]
  have hMass : bornWeight actual = bornWeight expected := by
    calc
      _ = bornWeight loaded := runLayered_preserves_born_weight _ _
      _ = bornWeight turned := (runLayered_preserves_born_weight [controlledZ P.left P.right P.leftRight] loaded).symm
      _ = _ := (hPhase_bornWeight P.left δ.val turned).symm
  apply state_eq_of_support_and_mass actual expected hMass
  intro x hx
  obtain ⟨hS, hBits⟩ := hExpected x hx
  have hBits' (j : Fin 3) : x (P.angle.command j) = phaseBits δ j :=
    (hBits (payloadWire 3 j)).trans (P.command_mask δ j)
  exact P.step_run δ ψ x hBits' hS

private theorem cz_pair (v : Bool × Bool → ℂ) (a b : Bool) :
    (controlled pauliZ *ᵥ v) (a, b) = if a && b then -v (a, b) else v (a, b) := by
  cases a <;> cases b <;>
    simp [controlled, pauliZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private theorem left_tensor_mulVec (U : Matrix Bool Bool ℂ) (v : Bool × Bool → ℂ) (a b : Bool) :
    ((U ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ v) (a, b) = ∑ c : Bool, U a c * v (c, b) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single b]
  · simp
  · intro d _ hd
    simp [Matrix.one_apply_ne hd.symm]
  · simp

/-- At each physical basis assignment the horizontal data operator is the
literal two-qubit matrix used by encrypted teleportation. The input slice
may vary with all the unmeasured reference and workspace coordinates. -/
theorem MBQCHorizontalPorts.step_run_fiber {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (x : Qubits n) (v : Bool × Bool → ℂ)
    (hInput : ∀ a : Bool, loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ (Function.update x P.left a) =
      v (a, x P.right)) :
    runLayered P.step.circ (loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ) x =
      (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ (controlled pauliZ *ᵥ v))
        (x P.left, x P.right) := by
  rw [P.step_run_full δ ψ hFresh, left_tensor_mulVec]
  unfold apply1
  apply Finset.sum_congr rfl
  intro a _
  rw [run_controlledZ, Function.update_self, Function.update_of_ne P.leftRight.symm, hInput, cz_pair]

/-- Binding the native port and the actual verifier command to the
encrypted teleportation formula, the observed branch moves the logical
wire into its padded successor with amplitude of magnitude (1/√2). -/
theorem MBQCHorizontalPorts.realReply_fiber {n : ℕ} (P : MBQCHorizontalPorts n) (γ : ZMod 8)
    (left right : MBQCPadWord.Key) (mask report : Bool)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let δ := mbqcHorizontalInstruction (.real γ) left right mask
    let φ := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    let updated := (mbqcHorizontalResult (.real γ) left right mask report).1
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (x : Qubits n) (logical : Bool → ℂ), x P.left = report →
      (∀ a : Bool, φ (Function.update x P.left a) =
        ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ
          (fun p : Bool × Bool => logical p.1 * equatorialState 0 p.2)) (a, x P.right)) →
      runLayered P.step.circ φ x =
        (z * (Real.sqrt 2 : ℂ)⁻¹) *
          ((padXT updated.1 updated.2 * (hadamard * gateT ^ γ.val)) *ᵥ logical) (x P.right) := by
  obtain ⟨z, hNorm, hz⟩ := encryptedRealTeleport_branch γ left.1 right.1 (mask.toNat : ZMod 2) left.2 right.2 report
  refine ⟨z, hNorm, ?_⟩
  intro x logical hReport hInput
  have h := P.step_run_fiber (mbqcHorizontalInstruction (.real γ) left right mask) ψ hFresh x
    ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ (fun p : Bool × Bool => logical p.1 * equatorialState 0 p.2)) hInput
  rw [hReport] at h
  exact h.trans (hz logical (x P.right))

/-- In the literal physical horizontal round the rejecting checked trap
reply has zero amplitude, also in the presence of arbitrary spectators
carrying a branch-dependent scalar. -/
theorem MBQCHorizontalPorts.trapReject_zero {n : ℕ} (P : MBQCHorizontalPorts n)
    (left right : MBQCPadWord.Key) (mask : Bool)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (x : Qubits n) (factor : ℂ) (hReject : (mbqcHorizontalResult (.trap true) left right mask (x P.left)).2 = false)
    (hInput : ∀ a : Bool,
      loadX P.step.inW (padEnc (List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap true) left right mask)))) ψ
          (Function.update x P.left a) =
        factor * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet true) (a, x P.right)) :
    runLayered P.step.circ
      (loadX P.step.inW (padEnc (List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap true) left right mask)))) ψ) x =
      0 := by
  let δ := mbqcHorizontalInstruction (.trap true) left right mask
  let v := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet true
  have h := P.step_run_fiber δ ψ hFresh x (factor • v) hInput
  change _ = (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
    (controlled pauliZ *ᵥ (factor • v))) (x P.left, x P.right) at h
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
  have hZero := mbqcTrapEdge_rejected_zero left right mask (x P.left) (x P.right) hReject
  change _ = factor * TrapCopy.horizontalCiphertext true left.1 right.1 (mask.toNat : ZMod 2)
    left.2 right.2 (x P.left, x P.right) at h
  rw [hZero, mul_zero] at h
  exact h

/-- An honest trap or dummy measurement contributes a scalar, and the
surviving wire keeps its original plaintext under the verifier's new pad. -/
theorem MBQCHorizontalPorts.trapReply_fiber {n : ℕ} (P : MBQCHorizontalPorts n)
    (checked : Bool) (left right : MBQCPadWord.Key) (mask report : Bool)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let δ := mbqcHorizontalInstruction (.trap checked) left right mask
    let φ := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    let updated := (mbqcHorizontalResult (.trap checked) left right mask report).1
    ∃ c : ℂ, ((mbqcHorizontalResult (.trap checked) left right mask report).2 = false → c = 0) ∧
      ∀ (x : Qubits n) (factor : ℂ), x P.left = report →
        (∀ a : Bool, φ (Function.update x P.left a) =
          factor * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet checked) (a, x P.right)) →
        runLayered P.step.circ φ x =
          factor * c * (padXT updated.1 updated.2 *ᵥ TrapCopy.vertexKet (!checked)) (x P.right) := by
  let r : ZMod 2 := (mask.toNat : ZMod 2)
  let k := updateCZ left.1 left.2 right.1 right.2
  let b := ((pauliX ^ r.val * pauliZ ^ k.1.val * hadamard) *ᵥ TrapCopy.vertexKet checked) report
  obtain ⟨z, _, hz⟩ := TrapCopy.horizontalCiphertext_branch checked left.1 right.1 r left.2 right.2
  refine ⟨z * b, ?_, ?_⟩
  · intro hReject
    cases checked with
    | false => simp [mbqcHorizontalResult] at hReject
    | true =>
      have hRaw := mbqcTrapEdge_rejected_zero left right mask report (decide (k.2.2.1 = 1)) hReject
      rw [hz] at hRaw
      have hKet : (padXT k.2.2.1 k.2.2.2 *ᵥ TrapCopy.vertexKet false) (decide (k.2.2.1 = 1)) = 1 := by
        have hEq : TrapCopy.vertexKet false = Pi.single false (1 : ℂ) := by
          funext x
          cases x <;> simp [TrapCopy.vertexKet]
        rw [hEq, padXT_apply_basis_zero]
        simp
      change (z * b) * (padXT k.2.2.1 k.2.2.2 *ᵥ TrapCopy.vertexKet false) (decide (k.2.2.1 = 1)) = 0 at hRaw
      rwa [hKet, mul_one] at hRaw
  · intro x factor hReport hInput
    let δ := mbqcHorizontalInstruction (.trap checked) left right mask
    let v := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet checked
    have h := P.step_run_fiber δ ψ hFresh x (factor • v) hInput
    change _ = (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
      (controlled pauliZ *ᵥ (factor • v))) (x P.left, x P.right) at h
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hReport] at h
    change _ = factor * TrapCopy.horizontalCiphertext checked left.1 right.1 r left.2 right.2 (report, x P.right) at h
    rw [hz] at h
    apply h.trans
    let out := (padXT k.2.2.1 k.2.2.2 *ᵥ TrapCopy.vertexKet (!checked)) (x P.right)
    change factor * ((z * b) * out) = (factor * (z * b)) * out
    ring

namespace MBQCDowngradePorts

/-- The native terminal round applies the advertised phase on its entire
joint input, including arbitrary entanglement on the terminal data wire. -/
theorem run_of_loaded {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (ψ : QState n)
    (hLoaded : ∀ x, loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ x ≠ 0 →
      x (P.angle.command 0) = false ∧ (∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits τ j) ∧
      x P.angle.scratch = false) :
    let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    runLayered P.step.circ φ = apply1 (gateT ^ τ.val) P.angle.target φ := by
  let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
  let expected := apply1 (gateT ^ τ.val) P.angle.target φ
  let ready (x : Qubits n) := x (P.angle.command 0) = false ∧
    (∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits τ j) ∧ x P.angle.scratch = false
  have hMass := (runLayered_preserves_born_weight P.step.circ φ).trans (phase_bornWeight P.angle.target τ.val φ).symm
  apply state_eq_of_support_and_mass _ expected hMass
  intro x hx
  have hReady : ready x := by
    by_contra hn
    apply hx
    unfold expected apply1
    apply Finset.sum_eq_zero
    intro a _
    have hZero : φ (Function.update x P.angle.target a) = 0 := by
      by_contra ht
      apply hn
      simpa only [ready, Function.update_of_ne (P.angle.commandTarget _),
        Function.update_of_ne P.angle.targetScratch.symm] using hLoaded _ ht
    rw [hZero, mul_zero]
  obtain ⟨hHigh, hCommand, hScratch⟩ := hReady
  exact P.step_run τ ψ x hHigh hCommand hScratch

theorem step_run_full {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (ψ : QState n)
    (hHighWire : ∀ j, P.message j ≠ P.angle.command 0)
    (hScratchWire : ∀ j, P.message j ≠ P.angle.scratch)
    (hFresh : ∀ x, ψ x ≠ 0 → x (P.angle.command 0) = false ∧
      x P.angle.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    runLayered P.step.circ φ = apply1 (gateT ^ τ.val) P.angle.target φ := by
  apply P.run_of_loaded
  let mask := xmask P.step.inW (padEnc (List.ofFn (correctionBits τ)))
  have hOutside (q : Fin n) (h : ∀ j, P.message j ≠ q) : mask q = false := by
    change xmask (List.ofFn P.message) _ q = false
    rw [Padded.xmask_ofFn]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j,hj⟩ => h j hj)
  intro x hx
  let y : Qubits n := fun i => xor (x i) (mask i)
  have hy : ψ y ≠ 0 := hx
  obtain ⟨hHigh, hScratch, hMsg⟩ := hFresh y hy
  have hRead (q : Fin n) (hq : y q = false) : x q = mask q := by
    have hXor : ∀ a b : Bool, xor a b = false → a = b := by decide
    exact hXor _ _ hq
  refine ⟨(hRead _ hHigh).trans (hOutside _ hHighWire), ?_,
    (hRead _ hScratch).trans (hOutside _ hScratchWire)⟩
  intro j
  exact (hRead _ (P.fits j ▸ hMsg (payloadWire 2 j))).trans (P.command_mask τ j)

/-- Native terminal conversion on a ciphertext fiber produces precisely
the paper's retained Pauli pad with a unit-modulus factor. -/
theorem downgradeReply_fiber {n : ℕ} (P : MBQCDowngradePorts n) (key : MBQCPadWord.Key) (ψ : QState n)
    (hLoaded : ∀ x, loadX P.step.inW (padEnc (List.ofFn (correctionBits (downgradeCommand key.1 key.2)))) ψ x ≠ 0 →
      x (P.angle.command 0) = false ∧
      (∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits (downgradeCommand key.1 key.2) j) ∧
      x P.angle.scratch = false) :
    let τ := downgradeCommand key.1 key.2
    let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (x : Qubits n) (logical : Bool → ℂ),
      (∀ a : Bool, φ (Function.update x P.angle.target a) = (padXT key.1 key.2 *ᵥ logical) a) →
      runLayered P.step.circ φ x =
        z * ((pauliX ^ key.1.val * pauliZ ^ (downgradePhase key.1 key.2).val) *ᵥ logical) (x P.angle.target) := by
  obtain ⟨z, hNorm, hz⟩ := padDowngrade key.1 key.2
  refine ⟨z, hNorm, ?_⟩
  intro x logical hInput
  rw [P.run_of_loaded _ ψ hLoaded]
  calc
    _ = (gateT ^ (downgradeCommand key.1 key.2).val *ᵥ (padXT key.1 key.2 *ᵥ logical)) (x P.angle.target) := by
      simp only [apply1, hInput, Matrix.mulVec, dotProduct]
    _ = _ := by rw [Matrix.mulVec_mulVec, hz, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

end MBQCDowngradePorts

/-- Actual terminal grid work uses the four packet wires and the two
untouched command and Toffoli wires of its own work cell. -/
theorem MBQCQuantumGrid.downgrade_run_full {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (row : Fin rows) (out : Fin cols) (τ : ZMod 4) (ψ : QState n)
    (hFresh : ∀ x, ψ x ≠ 0 → ∀ j : Fin 7, x (L.work ((row,out),j)) = false) :
    let P := L.downgradePorts row out
    let φ := loadX P.step.inW (padEnc (List.ofFn (MBQCDowngradePorts.correctionBits τ))) ψ
    runLayered P.step.circ φ = apply1 (gateT ^ τ.val) (L.data (row,out)) φ := by
  let P := L.downgradePorts row out
  apply P.step_run_full τ ψ
  · intro j hj
    have he := congrArg (fun p => p.2.val) (L.work.injective hj)
    change j.val = 4 at he
    omega
  · intro j hj
    have he := congrArg (fun p => p.2.val) (L.work.injective hj)
    change j.val = 6 at he
    omega
  · intro x hx
    exact ⟨hFresh x hx 4,hFresh x hx 6,fun j => hFresh x hx (Fin.castLE (by decide : 4 ≤ 7) j)⟩

/-- The literal vertical trap CZ updates the two live pads and preserves
the two plaintexts. The spectator factor is allowed to depend on the
entire basis assignment outside the edge. -/
theorem mbqcVerticalRound_trapFiber {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (checked : Bool) (left right : MBQCPadWord.Key) (ψ : QState n) :
    let keys := mbqcCZKeys left right
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (x : Qubits n) (factor : ℂ),
      ψ x = factor * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ
        TrapCopy.edgeKet checked) (x a, x b) →
      runLayered (mbqcVerticalRound a b hne).circ ψ x =
        factor * z * ((padXT keys.1.1 keys.1.2 ⊗ₖ padXT keys.2.1 keys.2.2) *ᵥ
          TrapCopy.edgeKet checked) (x a, x b) := by
  obtain ⟨z, hz, hEq⟩ := TrapCopy.encryptedCZ_edgeKet checked left.1 right.1 left.2 right.2
  refine ⟨z, hz, ?_⟩
  intro x factor hInput
  rw [mbqcVerticalRound_run, hInput]
  have hv := congrFun hEq (x a, x b)
  rw [cz_pair, Pi.smul_apply, smul_eq_mul] at hv
  let keys := updateCZ left.1 left.2 right.1 right.2
  let v := ((padXT keys.1 keys.2.1 ⊗ₖ padXT keys.2.2.1 keys.2.2.2) *ᵥ TrapCopy.edgeKet checked) (x a, x b)
  change _ = factor * z * v
  change _ = z * v at hv
  rw [mul_assoc, ← hv]
  cases x a <;> cases x b <;> simp

end

end QSampVerif
