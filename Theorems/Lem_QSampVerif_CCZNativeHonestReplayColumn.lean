import Theorems.Lem_QSampVerif_CCZNativeHonestReplaySpectators
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayData
import Theorems.Lem_QSampVerif_CCZNativeLayerCCZ
import Theorems.Lem_QSampVerif_CCZUseHonestInput
import Theorems.Lem_QSampVerif_CCZNativePlacedUseSyndromeInput

set_option autoImplicit false
set_option maxRecDepth 5050
set_option maxHeartbeats 1400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Matrix BigOperators Classical

/-- One computational basis column in the logical input evaluates as the
product of the original physical encoded packet columns. -/
theorem encodeRegister_delta {v n : ℕ} (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (d : Qubits n) (a : RegisterBasis v n) (c : ℂ) :
    encodeRegister v n π k (fun z (_ : Unit) => c * (if z = d then 1 else 0)) a () =
      (∏ r, cipherBasis v π (k r) (d r) (a r)) * c := by
  unfold encodeRegister
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The six-wire logical column splits into its loaded three-wire magic
ciphertext and its exact data basis column. -/
theorem encodeNativeUseMagicDataColumn {v : ℕ} (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 6)
    (d : Qubits 3) (a : RegisterBasis v 6) :
    encodeRegister v 6 π k (nativeUseMagicDataColumn d) a () =
      encodeRegister v 3 π (k ∘ Fin.castAdd 3) (fun y (_ : Unit) => (magicState (y 0,y 1,y 2) : ℂ))
          (a ∘ Fin.castAdd 3) () *
        (∏ r : Fin 3, cipherBasis v π (k (r.natAdd 3)) (d r) (a (r.natAdd 3))) := by
  let ψ (z : Qubits 3) (_ : Unit) : ℂ := 1 * (if z = d then 1 else 0)
  have hLogical : nativeUseMagicDataColumn d = fun y t =>
      (magicState (y 0,y 1,y 2) : ℂ) * ψ (y ∘ Fin.natAdd 3) t := by
    funext y t
    have hy : ![y 3,y 4,y 5] = y ∘ Fin.natAdd 3 := by
      funext j
      fin_cases j <;> rfl
    simp only [ψ,one_mul,← hy]
    rfl
  rw [hLogical]
  let Ψ (z : Bool × Bool × Bool) (t : Unit) := ψ ![z.1,z.2.1,z.2.2] t
  have hy (y : Qubits 3) : ![y 0,y 1,y 2] = y := by
    funext j
    fin_cases j <;> rfl
  have hw (y : Qubits 6) : ![y 3,y 4,y 5] = y ∘ Fin.natAdd 3 := by
    funext j
    fin_cases j <;> rfl
  have h := encodeNativeUseInput π k Ψ a ()
  simp only [Ψ,hy,hw] at h
  rw [h]
  unfold ψ
  rw [encodeRegister_delta,mul_one]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

theorem useWorkingReport_bank (s : Fin 11) (x : Qubits ambient) (r : Fin (nativeUseWorkingCount s)) :
    (ambientPacketBasis (P.useWorkingPlace node member i s) x).1 r =
      (ambientPacketBasis (P.useBankPlace node member i) x).1
        (useBankPacketIndex (useBankWorkingRole (member node i) s r)) := by
  funext j
  rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useBankPlace_packet]
  rfl

theorem useWorkingReport_initial (x : Qubits ambient) (r : Fin 6) :
    (ambientPacketBasis (P.useWorkingPlace node member i 0) x).1 r =
      (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex (.inl r)) := by
  rw [P.useWorkingReport_bank node member i 0 x r]
  fin_cases r <;> rfl

theorem useWorkingReport_final (x : Qubits ambient) (r : Fin 3) :
    (ambientPacketBasis (P.useWorkingPlace node member i 10) x).1 r =
      (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex (useBankOutputSlot node member i r)) := by
  rw [P.useWorkingReport_bank node member i 10 x r]
  fin_cases r <;> rfl

/-- Evaluating the original raw reports depends exactly on the indexed
packet slots in the complete physical invocation bank. -/
theorem useActualReports_bank (s : Fin 10) (x : Qubits ambient) :
    P.useActualReports node member split tr i s x = fun r =>
      (ambientPacketBasis (P.useBankPlace node member i) x).1
        (useReadBankWires node member split tr i s ((cczUseReadWord s).get r)) := by
  funext r j
  unfold useActualReports
  rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useReadPlace_eq_bank node member split tr i s]
  rfl

/-- Reinsert the component basis into the exact original physical bank,
with the untouched complement set to its zero basis word. -/
noncomputable def useBankBasisInput (a : RegisterBasis v (Fintype.card UseBankPacket)) : Qubits ambient :=
  (ambientPacketBasis (P.useBankPlace node member i)).symm (a,fun _ => false)

theorem useBankBasisInput_apply (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    ambientPacketBasis (P.useBankPlace node member i) (P.useBankBasisInput node member i a) =
      (a,fun _ => false) := Equiv.apply_symm_apply _ _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
