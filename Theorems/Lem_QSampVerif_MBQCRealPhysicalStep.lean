import Theorems.Lem_QSampVerif_MBQCPhysicalResponses

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

namespace RealTeleportSite

/-- The fresh successor carries its original X/T ciphertext while the
active register already holds its incoming, possibly entangled, ciphertext. -/
def freshCiphertext (site : RealTeleportSite) : Bool → ℂ :=
  padXT site.rightBit site.rightPhase *ᵥ equatorialState 0

private theorem successor_apply (φ : Bool → ℂ) (a b : Bool) :
    (withSuccessor *ᵥ φ) (a,b) = φ a * equatorialState 0 b := by
  simp [withSuccessor, Matrix.mulVec, dotProduct, mul_comm]

private theorem rightTensor_successor (U : Matrix Bool Bool ℂ) (φ : Bool → ℂ) (a b : Bool) :
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ U) *ᵥ (withSuccessor *ᵥ φ)) (a,b) =
      φ a * (U *ᵥ equatorialState 0) b := by
  change (∑ p : Bool × Bool, ((1 : Matrix Bool Bool ℂ) a p.1 * U b p.2) * (withSuccessor *ᵥ φ) p) =
    φ a * ∑ y : Bool, U b y * equatorialState 0 y
  simp only [Fintype.sum_prod_type, successor_apply]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.one_apply_eq, one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change U b y * (φ a * equatorialState 0 y) = φ a * (U b y * equatorialState 0 y)
    ring
  · intro a' _ ha
    simp [Matrix.one_apply_ne ha.symm]
  · simp

/-- The ciphertext branch matrix is precisely the two-wire amplitude
obtained by taking the physical raw report from the already padded input. -/
theorem ciphertextBranch_fiber (site : RealTeleportSite) (φ : Bool → ℂ) (q : Bool) :
    let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
    let δ := teleportInstruction site.angle k.1 k.2.1 site.mask
    (site.ciphertextBranch *ᵥ φ) q =
      (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
        (controlled pauliZ *ᵥ (fun p : Bool × Bool => φ p.1 * site.freshCiphertext p.2))) (site.report,q) := by
  have hInput :
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ padXT site.rightBit site.rightPhase) *ᵥ (withSuccessor *ᵥ φ)) =
        fun p : Bool × Bool => φ p.1 * site.freshCiphertext p.2 := by
    funext p
    exact rightTensor_successor _ φ p.1 p.2
  rw [ciphertextBranch, ciphertextGate]
  simp only [← Matrix.mulVec_mulVec, hInput]
  simp only [readLeft, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end RealTeleportSite

namespace MBQCHorizontalPorts

/-- The literal physical reply applies the established real-copy
ciphertext branch matrix on its input fiber. -/
theorem ciphertextReply_fiber {n : ℕ} (P : MBQCHorizontalPorts n) (site : RealTeleportSite)
    (mask : Bool) (hm : site.mask = (mask.toNat : ZMod 2)) (ψ : QState n)
    (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (x : Qubits n) (hReport : x P.left = site.report) (φ : Bool → ℂ) :
    let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
    let loaded := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    (∀ a, loaded (Function.update x P.left a) = φ a * site.freshCiphertext (x P.right)) →
      runLayered P.step.circ loaded x = (site.ciphertextBranch *ᵥ φ) (x P.right) := by
  intro δ loaded hInput
  have h := P.step_run_fiber δ ψ hFresh x (fun p : Bool × Bool => φ p.1 * site.freshCiphertext p.2) hInput
  rw [hReport] at h
  rw [site.ciphertextBranch_fiber]
  have hδ := mbqcRealEdge_instruction site mask hm
  exact h.trans (by rw [show δ = _ from hδ])

private theorem update_composition {rows n : ℕ} (addr : Fin rows ↪ Fin n) (row : Fin rows)
    (x : Qubits n) (a : Bool) :
    Function.update x (addr row) a ∘ addr = Function.update (x ∘ addr) row a := by
  funext i
  by_cases hi : i = row
  · subst i
    simp
  · have hne : addr i ≠ addr row := fun h => hi (addr.injective h)
    simp only [Function.comp_apply, Function.update_of_ne hne, Function.update_of_ne hi]

private theorem update_outgoing {rows n : ℕ} (addr : Fin rows ↪ Fin n) (row : Fin rows)
    (q : Fin n) (x : Qubits n) (a : Bool) :
    Function.update (x ∘ Function.update (fun j => addr j) row q) row a =
      Function.update (x ∘ addr) row a := by
  funext i
  by_cases hi : i = row
  · subst i
    simp
  · simp only [Function.comp_apply, Function.update_of_ne hi]

/-- A single native report moves the addressed logical row into its
physical successor. All other ciphertext rows and the spectator fiber
keep their coordinates, so the statement allows entanglement of live rows. -/
theorem ciphertextReply_move {rows n : ℕ} (P : MBQCHorizontalPorts n) (site : RealTeleportSite)
    (mask : Bool) (hm : site.mask = (mask.toNat : ZMod 2)) (ψ : QState n)
    (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (addr : Fin rows ↪ Fin n) (row : Fin rows) (hLeft : addr row = P.left) (u : QState rows)
    (spectator : QState n)
    (hFreeze : ∀ x a, spectator (Function.update x P.left a) = spectator x) :
    let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
    let loaded := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    let nextAddr := Function.update (fun i => addr i) row P.right
    (∀ x, loaded x = (spectator x * u (x ∘ addr)) * site.freshCiphertext (x P.right)) →
      ∀ x, x P.left = site.report →
        runLayered P.step.circ loaded x =
          spectator x * (apply1 site.ciphertextBranch row u) (x ∘ nextAddr) := by
  intro δ loaded nextAddr hInput x hReport
  let φ : Bool → ℂ := fun a => spectator x * u (Function.update (x ∘ nextAddr) row a)
  have hin (a : Bool) : loaded (Function.update x P.left a) = φ a * site.freshCiphertext (x P.right) := by
    rw [hInput, hFreeze, Function.update_of_ne P.leftRight.symm]
    change _ = (spectator x * u (Function.update (x ∘ nextAddr) row a)) * _
    rw [show Function.update x P.left a ∘ addr = Function.update (x ∘ addr) row a from
      hLeft ▸ update_composition addr row x a, update_outgoing]
  rw [P.ciphertextReply_fiber site mask hm ψ hFresh x hReport φ hin]
  change (site.ciphertextBranch *ᵥ (spectator x • fun a => u (Function.update (x ∘ nextAddr) row a))) (x P.right) = _
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  change _ = spectator x * ∑ a, site.ciphertextBranch ((x ∘ nextAddr) row) a * u (Function.update (x ∘ nextAddr) row a)
  have hAt : (x ∘ nextAddr) row = x P.right := by simp [nextAddr]
  rw [hAt]
  rfl

end MBQCHorizontalPorts

end

end QSampVerif
