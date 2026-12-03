import Theorems.Lem_QSampVerif_CCZNativeHonestPrefixLift
import Theorems.Lem_QSampVerif_CCZNativePlacedUseLayer

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection HNTest
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- Every original CCZ command leaves the arbitrary coherent amplitude
on the complement of its bank untouched. -/
theorem preservesUseMultiplier_bankSpectators (s : Fin 10)
    (φ : AmbientPacketReference (P.useBankPlace node member i) → ℂ) :
    P.PreservesUseMultiplier node member split tr i s
      (fun x => φ (ambientPacketBasis (P.useBankPlace node member i) x).2) := by
  intro ψ
  let q := P.useBankPlace node member i
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tr i s)
  let C : Layered ambient := E.circ
  change @runLayered ambient C (fun x => ψ x * φ (ambientPacketBasis q x).2) =
    fun x => @runLayered ambient C ψ x * φ (ambientPacketBasis q x).2
  apply runLayered_mulRef_of_fiber C (fun x => (ambientPacketBasis q x).2) _ ψ φ
  intro word χ
  apply runLayered_historyFiber _ word C _ χ
  intro l hl g hg j hj x b
  have hSup : j ∈ g.support := by cases g <;> simp_all [historyMixingWire,Instr.support]
  have hBank := P.useEval_support node member split tr i s g (List.mem_flatten.mpr ⟨l,hl,hg⟩) j hSup
  funext a
  rw [ambientPacketBasis_unused,ambientPacketBasis_unused,Function.update_of_ne]
  intro he
  apply a.2
  subst j
  obtain ⟨⟨x₀,col⟩,hx₀⟩ := hBank
  exact ⟨(useBankPacketIndex x₀,col),(P.useBankPlace_packet node member i x₀ col).trans hx₀⟩

/-- A complete saved report projector is just the sharp indicator of
componentwise agreement with the original ten raw report words. -/
theorem useHistoryPrefix_apply (raw : UseBankReports v) (s : Fin 11) (ψ : QState ambient) (x : Qubits ambient) :
    P.useHistoryPrefix node member split tr i raw s ψ x =
      if ∀ u : Fin 10, u.val < s.val → P.useActualReports node member split tr i u x = raw u then ψ x else 0 := by
  induction s using Fin.induction with
  | zero =>
    have h0 (u : Fin 10) (hu : u.val < (0 : Fin 11).val) : P.useActualReports node member split tr i u x = raw u :=
      False.elim (Nat.not_lt_zero _ hu)
    rw [if_pos h0]
    rfl
  | succ t ih =>
    simp only [useHistoryPrefix,Fin.induction_succ]
    change markedHistoryFiber (P.useActualReports node member split tr i t) (raw t)
      (P.useHistoryPrefix node member split tr i raw t.castSucc ψ) x = _
    unfold markedHistoryFiber
    rw [ih]
    let H (u : Fin 10) := P.useActualReports node member split tr i u x = raw u
    by_cases hT : H t
    · rw [if_pos hT]
      apply if_congr _ rfl rfl
      constructor
      · intro h u hu
        have hle : u.val ≤ t.val := Nat.le_of_lt_succ hu
        rcases lt_or_eq_of_le hle with hh | hh
        · exact h u hh
        · exact (congrArg H (Fin.ext hh : u = t)).mpr hT
      · intro h u hu
        exact h u (Nat.lt_succ_of_lt hu)
    · rw [if_neg hT,if_neg (fun h => hT (h t (Nat.lt_succ_self t.val)))]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
