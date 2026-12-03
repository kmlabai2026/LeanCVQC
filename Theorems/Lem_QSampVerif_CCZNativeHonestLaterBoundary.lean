import Theorems.Lem_QSampVerif_CCZNativeHonestUseBoundary
import Theorems.Lem_QSampVerif_CCZNativeHonestLaterPrefix

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection HNTest

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v)

theorem laterHCut_eq_open (g : Fin 3) : nativeUseLaterHCut g = cczUseOpenHadamard g.succ := by
  fin_cases g <;> rfl

theorem directZCut_ne_openH (z : Fin 2) (h : Fin 4) : (nativeUseZCut z).val ≠ (cczUseOpenHadamard h).val := by
  revert z h
  decide

theorem directZCut_ne_openC (z : Fin 2) (g : Fin 3) : (nativeUseZCut z).val ≠ (cczUseControlCut g).val := by
  revert z g
  decide

/-- A later H round consumes just its chosen pair, updates its live pad,
and carries all unopened and retired resources through unchanged. -/
theorem honestLiteralUseBoundary_laterH (g : Fin 3) (raw : UseBankReports v)
    (input η : QState ambient) (previous : ℂ) (gain : Fin 3 → (Fin 2 → Report v) → ℂ)
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) → Unit → ℂ)
    (label : BellLabel)
    (hDecode : decodeBell v π (keys (nativeUseLaterHSite g)) (aux.hadamard g.succ 0)
      (nativeUseLaterHRaw g raw) = some label)
    (hη : P.PreservesUseMultiplier node member split tracks i (nativeUseLaterHCut g) η) :
    let s := nativeUseLaterHCut g
    let e := nativeUseLaterHNext g
    let H := P.laterUseHPlacement node member i g
    let newKeys := Function.update keys H.site (absorbLogicalFrame π (aux.hadamard g.succ 1) label.1 label.2) ∘ e.symm
    let newLogical := fun b => logicalHadamardAt H.site ψ (b ∘ e)
    let coeff := authenticatedHadamardCoeff v π (keys H.site) (aux.hadamard g.succ 0)
      (aux.hadamard g.succ 1) (nativeUseLaterHRaw g raw) label
    P.useProjectedPrefix node member split tracks i raw input s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc (previous •
        P.honestLiteralUseBoundary node member split tracks i π aux s.castSucc keys ψ (fun _ => ()) gain η) →
    P.useProjectedPrefix node member split tracks i raw input s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ ((previous*coeff) •
        P.honestLiteralUseBoundary node member split tracks i π aux s.succ newKeys newLogical (fun _ => ()) gain η) := by
  intro s e H newKeys newLogical coeff hPrefix
  let prior : QState ambient := fun x => encodeRegister v _ π keys ψ (ambientPacketBasis H.working x).1 () *
    P.literalUseHadamardColumn node member i π aux.hadamard g.succ x
  let post : QState ambient := fun x =>
    encodeRegister v _ π (Function.update keys H.site (absorbLogicalFrame π (aux.hadamard g.succ 1) label.1 label.2))
      (logicalHadamardAt H.site ψ) ((ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ e) ()
  let extra : QState ambient := fun x =>
    P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output s.succ x *
      (P.literalUseLowerGain node member i gain s.castSucc x * η x)
  have hOpen : s = cczUseOpenHadamard g.succ := laterHCut_eq_open g
  have hBefore : (fun x => prior x * extra x) =
      P.honestLiteralUseBoundary node member split tracks i π aux s.castSucc keys ψ (fun _ => ()) gain η := by
    funext x
    unfold prior extra honestLiteralUseBoundary
    have hTail := P.literalUseResourceTail_hadamard node member split tracks i π aux.hadamard aux.left aux.right
      aux.output g.succ x
    rw [← hOpen] at hTail
    rw [hTail,mul_assoc,mul_assoc]
    rfl
  have hAfter : (fun x => post x * extra x) =
      P.honestLiteralUseBoundary node member split tracks i π aux s.succ newKeys newLogical (fun _ => ()) gain η := by
    funext x
    have hs (j : Fin 3) : s.val ≠ (cczUseControlCut j).val := by
      rw [hOpen]
      exact openHadamard_ne_control g.succ j
    have hLower := P.literalUseLowerGain_other node member i s hs gain x
    unfold post extra honestLiteralUseBoundary
    rw [hLower,encodeRegister_reindex_live e π _ _ _ ()]
  have hStep : ∀ x, P.useActualReports node member split tracks i s x = raw s →
      P.runUseGroup node member split tracks i s prior x = coeff * post x := by
    exact P.honestLaterHCommand_guarded node member split tracks i g raw (fun _ => ()) π
      (aux.hadamard g.succ 0) (aux.hadamard g.succ 1) keys ψ (fun _ => rfl) label hDecode
  have h := P.useProjectedPrefix_factor_next_mul node member split tracks i s raw input prior post extra previous coeff
    (P.preservesUseMultiplier_honestBoundary node member split tracks i π aux s gain η hη) (by rwa [hBefore]) hStep
  rwa [hAfter] at h

/-- A direct computational-basis read advances only the working
ciphertext and its scalar on the original strict raw branch. -/
theorem honestLiteralUseBoundary_directZ (z : Fin 2) (raw : UseBankReports v)
    (input η : QState ambient) (previous : ℂ) (gain : Fin 3 → (Fin 2 → Report v) → ℂ)
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseZCut z).succ+1))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseZCut z).succ+1) → Unit → ℂ) (label : Bool)
    (hDecode : decodeRawZ (strictDecZ (Steane.checks v)) π (keys (Fin.last _)) (nativeUseDirectZRaw z raw) = some label)
    (hη : P.PreservesUseMultiplier node member split tracks i (nativeUseZCut z) η) :
    let s := nativeUseZCut z
    let e := finCongr (nativeUseZ_count z)
    let coeff := zBranchScale v (keys (Fin.last _)) (nativeUseDirectZRaw z raw)
    P.useProjectedPrefix node member split tracks i raw input s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc (previous •
        P.honestLiteralUseBoundary node member split tracks i π aux s.castSucc (keys ∘ e.symm)
          (fun b => ψ (b ∘ e)) (fun _ => ()) gain η) →
    P.useProjectedPrefix node member split tracks i raw input s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ ((previous*coeff) •
        P.honestLiteralUseBoundary node member split tracks i π aux s.succ (fun j => keys j.castSucc)
          (logicalReadLast .z label ψ) (fun _ => ()) gain η) := by
  intro s e coeff hPrefix
  let prior : QState ambient := fun x => encodeRegister v _ π keys ψ
    ((ambientPacketBasis (P.useWorkingPlace node member i s.castSucc) x).1 ∘ e) ()
  let post : QState ambient := fun x => encodeRegister v _ π (fun j => keys j.castSucc)
    (logicalReadLast .z label ψ) (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ()
  let extra : QState ambient := fun x =>
    P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output s.succ x *
      (P.literalUseLowerGain node member i gain s.castSucc x * η x)
  have hBefore : (fun x => prior x * extra x) =
      P.honestLiteralUseBoundary node member split tracks i π aux s.castSucc (keys ∘ e.symm)
        (fun b => ψ (b ∘ e)) (fun _ => ()) gain η := by
    funext x
    unfold prior extra honestLiteralUseBoundary
    rw [encodeRegister_reindex_live e π _ _ _ ()]
    rw [P.literalUseResourceTail_direct node member split tracks i π aux.hadamard aux.left aux.right aux.output s
      (directZCut_ne_openH z) (directZCut_ne_openC z) x]
  have hAfter : (fun x => post x * extra x) =
      P.honestLiteralUseBoundary node member split tracks i π aux s.succ (fun j => keys j.castSucc)
        (logicalReadLast .z label ψ) (fun _ => ()) gain η := by
    funext x
    unfold post extra honestLiteralUseBoundary
    rw [P.literalUseLowerGain_other node member i s (directZCut_ne_openC z) gain x]
  have hStep := P.honestDirectZCommand_guarded node member split tracks i z raw (fun _ => ()) π keys ψ label hDecode
  have h := P.useProjectedPrefix_factor_next_mul node member split tracks i s raw input prior post extra previous coeff
    (P.preservesUseMultiplier_honestBoundary node member split tracks i π aux s gain η hη) (by rwa [hBefore]) hStep
  rwa [hAfter] at h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
