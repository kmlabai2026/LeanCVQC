import Theorems.Lem_QSampVerif_TriorthogonalDecoderIncomingPauli
import Theorems.Lem_QSampVerif_TriorthogonalHonestNetwork

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1350000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

private abbrev Pack (v : ℕ) := Fin 3 → Packets (Positions v)
private abbrev Keys (v : ℕ) := Fin 3 → Fin 14 → Pad (Positions v)

private def pull {v : ℕ} (a : Pack v) : Pack v :=
  fun r j u => (packetColumn (a r) u ᵥ* encoderMatrix) j

private def shifted {v : ℕ} (k : Keys v) (a : Pack v) : Pack v := fun r j => a r j + (k r j).x

private noncomputable def phase {v : ℕ} (k : Keys v) (a : Pack v) : ℂ :=
  ∏ r : Fin 3, ∏ j : Fin 14, sign ((k r j).z ⬝ᵥ (a r j + (k r j).x))

private def flattenKeys {v : ℕ} (k : Keys v) : RegisterKeys v 42 :=
  fun j => let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j; k a.1 a.2

private def unflattenKeys {v : ℕ} (k : RegisterKeys v 42) : Keys v := fun r j => k (transversalAddress j r)

private theorem flattenKeys_unflatten {v : ℕ} (k : RegisterKeys v 42) : flattenKeys (unflattenKeys k) = k := by
  funext j
  obtain ⟨⟨r,l⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).surjective j
  simp [flattenKeys,unflattenKeys,transversalAddress]

private theorem pad_groups_apply {Ref : Type*} {v : ℕ} (k : Keys v) (f : RegisterBasis v 42 → Ref → ℂ)
    (a : Pack v) (r : Ref) :
    applyRegisterPads (Equiv.refl _) (flattenKeys k) f ((decoderPacketChart v).symm a) r =
      phase k a * f ((decoderPacketChart v).symm (shifted k a)) r := by
  let E := decoderPacketChart v
  let A := E.symm a
  have ha (r : Fin 3) (j : Fin 14) : A (transversalAddress j r) = a r j :=
    (decoderPacketChart_apply v A r j).symm.trans (congrFun (congrFun (E.apply_symm_apply a) r) j)
  have hk (r : Fin 3) (j : Fin 14) : flattenKeys k (transversalAddress j r) = k r j := by
    simp [flattenKeys,transversalAddress]
  rw [registerPads_explicit]
  let P (j : Fin 42) := sign ((flattenKeys k j).z ⬝ᵥ (A j + (flattenKeys k j).x))
  let y (j : Fin 42) := rawZIndex (Equiv.refl _) (flattenKeys k j) (A j)
  change (∏ j, P j) * f y r = _
  have hP : (∏ j, P j) = phase k a := by
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) P,Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro r _
    apply Finset.prod_congr rfl
    intro j _
    change P (transversalAddress j r) = _
    unfold P
    rw [ha,hk]
  have hY : E y = shifted k a := by
    funext r j
    rw [decoderPacketChart_apply]
    unfold y shifted
    rw [hk,ha]
    rfl
  have hh : y = E.symm (shifted k a) := (E.symm_apply_apply y).symm.trans (congrArg E.symm hY)
  rw [hP,hh]

private theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ j ∈ s, f j) = ∏ j ∈ s, sign (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert a s hs ih => rw [Finset.sum_insert hs,Finset.prod_insert hs,sign_add,ih]

private theorem phase_column {v : ℕ} (k : Keys v) (a : Pack v) : phase k a =
    ∏ r : Fin 3, sign (∑ u : Positions v, packetColumn (fun j => (k r j).z) u ⬝ᵥ
      (packetColumn (a r) u + packetColumn (fun j => (k r j).x) u)) := by
  unfold phase
  apply Finset.prod_congr rfl
  intro r _
  rw [← phase_sum]
  apply congrArg sign
  simp only [dotProduct,packetColumn,Pi.add_apply]
  exact Finset.sum_comm

private theorem pull_shift_phase {v : ℕ} (k : Keys v) (a : Pack v) :
    let p r := decodePacketPads (k r)
    pull (shifted p a) = shifted k (pull a) ∧ phase k (pull a) = phase p a := by
  dsimp only
  let p r := decodePacketPads (k r)
  let X (r : Fin 3) (u : Positions v) := packetColumn (fun j => (k r j).x) u
  let Z (r : Fin 3) (u : Positions v) := packetColumn (fun j => (k r j).z) u
  let Y (r : Fin 3) (u : Positions v) := packetColumn (a r) u
  have x (r : Fin 3) (u : Positions v) :
      (Y r u + X r u ᵥ* decoderMatrix) ᵥ* encoderMatrix = Y r u ᵥ* encoderMatrix + X r u := by
    rw [Matrix.add_vecMul,Matrix.vecMul_vecMul,decoder_mul_encoder,Matrix.vecMul_one]
  constructor
  · funext r j u
    exact congrFun (x r u) j
  · rw [phase_column,phase_column]
    apply Finset.prod_congr rfl
    intro r _
    apply congrArg sign
    apply Finset.sum_congr rfl
    intro u _
    change Z r u ⬝ᵥ (Y r u ᵥ* encoderMatrix + X r u) =
      (encoderMatrix *ᵥ Z r u) ⬝ᵥ (Y r u + X r u ᵥ* decoderMatrix)
    rw [← x r u,dotProduct_comm (Z r u),← Matrix.dotProduct_mulVec,dotProduct_comm]

/-- The propagated physical Pauli of the literal 177 decoder CNOTs,
using the original packet addresses at both ends. -/
def decoderPhysicalPadTable {v : ℕ} (k : RegisterKeys v 42) : RegisterKeys v 42 :=
  flattenKeys (fun r => decodePacketPads (unflattenKeys k r))

/-- Exact physical decoder CNOT covariance on arbitrary joint
ciphertext amplitudes, without any codespace assumption. -/
theorem runThreeBlockCnot_decoder_physicalPauli {Ref : Type*} {v : ℕ}
    (k : RegisterKeys v 42) (f : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (applyRegisterPads (Equiv.refl _) k f) =
      applyRegisterPads (Equiv.refl _) (decoderPhysicalPadTable k) (runThreeBlockCnot outerDecoderGates f) := by
  funext a r
  let E := decoderPacketChart v
  let N := unflattenKeys k
  let P r := decodePacketPads (N r)
  obtain ⟨b,rfl⟩ := E.symm.surjective a
  have hC (D : RegisterBasis v 42 → Ref → ℂ) (a : Pack v) :
      runThreeBlockCnot outerDecoderGates D (E.symm a) r = D (E.symm (pull a)) r := by
    rw [runThreeBlockCnot_decoder_pullback]
    rw [show decoderPacketChart v (E.symm a) = a from E.apply_symm_apply a]
    rfl
  change runThreeBlockCnot outerDecoderGates (applyRegisterPads (Equiv.refl _) k f) (E.symm b) r =
    applyRegisterPads (Equiv.refl _) (flattenKeys P) (runThreeBlockCnot outerDecoderGates f) (E.symm b) r
  rw [hC,← flattenKeys_unflatten k,pad_groups_apply,pad_groups_apply,hC]
  obtain ⟨hWord,hPhase⟩ := pull_shift_phase N b
  rw [hWord,hPhase]

/-- The physical decoder's entire propagated pad table agrees with
the blockwise propagation of the reconstructed fault. -/
theorem decoderPhysicalPadTable_reconstructed_all {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (r : Fin 3) (j : Fin 14) :
    decoderPhysicalPadTable (decoderReconstructedPadTable i q) (transversalAddress j r) =
      decodePacketPads (reconstructedDecoderInput i q r) j := by
  unfold decoderPhysicalPadTable flattenKeys unflattenKeys decoderReconstructedPadTable transversalAddress
  simp only [Equiv.symm_apply_apply]

/-- The propagated data-control masks in the actual eleven decoder
Hadamard Bell gadgets agree with the effective-history formula. -/
theorem decoderPhysicalPadTable_reconstructed_at {v : ℕ} (i : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (j : Fin 11) :
    let w := decoderHadamardWire j
    decoderPhysicalPadTable (decoderReconstructedPadTable i q) (transversalAddress w.2 w.1) =
      decoderBellDataFault (reconstructedDecoderInput i q) j :=
  decoderPhysicalPadTable_reconstructed_all i q (decoderHadamardWire j).1 (decoderHadamardWire j).2

end QSampVerif.TriorthogonalCCZ
