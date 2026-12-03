import Theorems.Lem_QSampVerif_ProtocolFourPlainResource
import Theorems.Lem_QSampVerif_NativeDistillationDecodedReport
import Theorems.Lem_QSampVerif_ProtocolPreparationBasicSeeds
import Theorems.Lem_QSampVerif_HonestBasicHadamardSupply

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode CSS PreparationTreeKind PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev Block (v : ℕ) := 3*7^v
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev HKind := PreparationTreeKind.hadamard

/-- Keep the native H pair's endpoint coordinate and apply the same
original secret trap permutation within each of its two blocks. -/
def hadamardPairWirePerm (v : ℕ) (π : Equiv.Perm (Fin (Block v))) :
    Equiv.Perm (Fin (2*Block v)) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin 2)).prodCongr π)).trans finProdFinEquiv

private theorem hadamardPairWirePerm_at {v : ℕ} (π : Equiv.Perm (Fin (Block v))) (j : Fin 2) (i : Fin (Block v)) :
    hadamardPairWirePerm v π (finProdFinEquiv (j,i)) = finProdFinEquiv (j,π i) := by
  unfold hadamardPairWirePerm
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
  rfl

private theorem pair_plain (v : ℕ) (π : Equiv.Perm (Positions v)) (r : Fin 3 → Word (2*Block v)) (i : Fin 3) :
    pairJoin (fun q => distillationPlainBlock π r i q) = trapUnpermute (hadamardPairWirePerm v (flatTrapPermutation π)) (r i) := by
  funext j
  obtain ⟨⟨q,k⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ Fin (2*Block v)).surjective j
  have h := congrFun (pairBlock_pairJoin (fun q => distillationPlainBlock π r i q) q) k
  change pairJoin _ (finProdFinEquiv (q,k)) = _ at h
  rw [h]
  change r i (finProdFinEquiv (q,flatTrapPermutation π k)) =
    r i (hadamardPairWirePerm v (flatTrapPermutation π) (finProdFinEquiv (q,k)))
  rw [hadamardPairWirePerm_at]

/-- The original H trial compares the exact decoded physical readouts
in the native pair's strict mixed CSS frame. -/
theorem preparationDistillationDecodedChecks_hadamardCSS (v : ℕ) (π : Equiv.Perm (Positions v))
    (secret : Bool) (r : Fin 3 → Word (HKind.resourceRows v)) :
    let E := hadamardPairWirePerm v (flatTrapPermutation π)
    let V := (trapPairSpace v true).comap (trapUnpermute E).toAddMonoidHom
    preparationDistillationDecodedChecks HKind secret π r ↔
      r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := by
  intro E V
  have hCheck : preparationDistillationDecodedChecks HKind secret π r ↔
      acceptPairDistillation (fun i q => distillationDecodedBlock HKind.distillationBlockOrientation π r i q) := by
    simp [preparationDistillationDecodedChecks,distillationChecks,distillationDecodedCheck]
  have hFirst : HKind.distillationBlockOrientation (0 : Fin 2) = false := by decide
  have hLast : HKind.distillationBlockOrientation (1 : Fin 2) = true := by decide
  rw [hCheck]
  change acceptPairDistillation (fun i q => distillationDecodedBlock HKind.distillationBlockOrientation π r i (id q)) ↔ _
  rw [distillationDecodedPair_plain _ π r id hFirst]
  simp only [id_eq,hLast,pair_plain]
  constructor
  · intro h
    exact ⟨(trapPairAcceptZ_iff v true _).mp (h 0),
      (phaseStabilizers_unpermute _ _ _).mpr ((trapPairAcceptX_iff v true _).mp (h 1)),
      (trapPairAcceptZ_iff v true _).mp (h 2)⟩
  · intro h j
    fin_cases j
    · exact (trapPairAcceptZ_iff v true _).mpr h.1
    · exact (trapPairAcceptX_iff v true _).mpr ((phaseStabilizers_unpermute _ _ _).mp h.2.1)
    · exact (trapPairAcceptZ_iff v true _).mpr h.2.2

/-- The MBQC H leaf is exactly the physical pair obtained by putting
the trap Hadamard amplitude on its original two encoded endpoints. -/
theorem plainResourceColumn_hadamard (v : ℕ) (secret : Bool) (π : Equiv.Perm (Fin (Block v))) :
    HKind.plainResourceColumn v secret π = fun x => trapHadamardAmplitudes v (x ∘ hadamardPairWirePerm v π) := by
  funext x
  rw [plainResourceColumn_zeroPads,terminalResourceState_hadamard,terminalRegisterPads_zero,
    encryptedHadamardResource_pairChart]
  simp only [zero_dotProduct,add_zero,sign_zero,one_mul,rawZIndex]
  congr 1
  funext j
  obtain ⟨⟨q,k⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ Fin (2*Block v)).surjective j
  rw [show pairJoin _ (finProdFinEquiv (q,k)) = _ from congrFun (pairBlock_pairJoin _ q) k]
  simp only [Function.comp_apply,hadamardPairWirePerm_at]
  have h (j : Fin 2) :
      flatTrapReport ((HKind.resourceReportEquiv v (bitsEquiv _ x) j) ∘ reportPerm v π) k =
        x (finProdFinEquiv (j,π k)) := by
    unfold flatTrapReport
    simp only [Function.comp_apply,resourceReportEquiv_bits,reportPerm,Equiv.trans_apply,Equiv.apply_symm_apply]
    change x (finProdFinEquiv (j,finProdFinEquiv (finProdFinEquiv.symm (π k)))) = _
    rw [Equiv.apply_symm_apply]
  fin_cases q <;> exact h _

/-- The actual prepared H amplitude lies in the strict CSS frame used
by the native four-to-one circuit, at the original permuted wires. -/
theorem preparationDistillation_hadamardFrame (v : ℕ) (π : Equiv.Perm (Positions v)) (secret : Bool) :
    let E := hadamardPairWirePerm v (flatTrapPermutation π)
    let V := (trapPairSpace v true).comap (trapUnpermute E).toAddMonoidHom
    let physical := HKind.plainResourceColumn v secret (flatTrapPermutation π)
    mixedSingleWalsh (publicFrameSplit (HKind.distillationOrientation v)) physical =
      cssAmplitudes V (trapHadamardCommonScale v) := by
  intro E V physical
  have hPattern : HKind.distillationOrientation v ∘ E = basicHadamardPattern v := by
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ Fin (2*Block v)).surjective i
    change HKind.distillationOrientation v (hadamardPairWirePerm v (flatTrapPermutation π) (finProdFinEquiv (j,k))) = _
    rw [hadamardPairWirePerm_at]
    let P : Fin 2 × Fin (Block v) ≃ Fin (2*Block v) := finProdFinEquiv
    change decide ((P.symm (P (j,flatTrapPermutation π k))).1.val = 1) =
      decide ((P.symm (P (j,k))).1 = 1)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    fin_cases j <;> rfl
  have hPhysical : physical = fun x => trapHadamardAmplitudes v (x ∘ E) := plainResourceColumn_hadamard v secret _
  rw [hPhysical]
  funext x
  rw [mixedSingleWalsh_wireReindex E (HKind.distillationOrientation v),hPattern,basicHadamard_to_commonFrame,
    trapHadamardCommonFrame_css]
  rfl

end

end QSampVerif.Distillation
