import Theorems.Lem_QSampVerif_CCZNativeHonestUseBoundary
import Theorems.Lem_QSampVerif_CCZNativeHonestOpening

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection HNTest

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v)

private theorem opening_working (x : Qubits ambient) :
    (ambientPacketBasis (P.firstUseHPlacement node member i).working x).1 =
      (ambientPacketBasis (P.useWorkingPlace node member i 0) x).1 := by
  funext a p
  change Fin 6 at a
  fin_cases a <;> rfl

private theorem opening_remaining (x : Qubits ambient) :
    P.secondUseRemaining node member i x = (ambientPacketBasis (P.useWorkingPlace node member i 2) x).1 := by
  funext a p
  fin_cases a <;> rfl

/-- The two opening groups, including the actual three prelude CNOTs,
advance a loaded original resource bank to the five-packet working chart. -/
theorem honestLiteralUseBoundary_opening (raw : UseBankReports v)
    (η : QState ambient) (gain : Fin 3 → (Fin 2 → Report v) → ℂ)
    (keys : RegisterKeys v 6) (ψ : Qubits 6 → Unit → ℂ) (label : BellLabel) (bit : Bool)
    (hη : ∀ s : Fin 10, s.val < 2 → P.PreservesUseMultiplier node member split tracks i s η) :
    let g₀ := useAddressPair (0 : Fin 6) 3 (by decide)
    let g₁ := useAddressPair (1 : Fin 6) 4 (by decide)
    let g₂ := useAddressPair (5 : Fin 6) 2 (by decide)
    let k := registerCNOTKeys g₁ (registerCNOTKeys g₀ keys)
    let kH := Function.update k 5 (absorbLogicalFrame π (aux.hadamard 0 1) label.1 label.2)
    let kX := registerCNOTKeys g₂ kH
    let φ := logicalReadLast .x bit (logicalCNOTAt g₂ (logicalHadamardAt 5 (logicalCNOTAt g₁ (logicalCNOTAt g₀ ψ))))
    let b := (raw 0 (0 : Fin 2),raw 0 (1 : Fin 2))
    let coeffH := authenticatedHadamardCoeff v π (k 5) (aux.hadamard 0 0) (aux.hadamard 0 1) b label
    let coeffX := xBranchScale v (kX 5) (raw 1 (0 : Fin 1))
    decodeBell v π (k 5) (aux.hadamard 0 0) b = some label →
    decodeRawX (strictDecX (Steane.checks v)) π (kX 5) (raw 1 (0 : Fin 1)) = some bit →
    P.useProjectedPrefix node member split tracks i raw
      (P.honestLiteralUseBoundary node member split tracks i π aux 0 keys ψ (fun _ => ()) gain η) 2 =
      P.useHistoryPrefix node member split tracks i raw 2 ((coeffH*coeffX) •
        P.honestLiteralUseBoundary node member split tracks i π aux 2 (fun j => kX j.castSucc) φ (fun _ => ()) gain η) := by
  intro g₀ g₁ g₂ k kH kX φ b coeffH coeffX hH hX
  let H := P.firstUseHPlacement node member i
  let T := P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output
  let F : QState ambient := fun x => T 2 x * η x
  let A := P.useActualReports node member split tracks i 0
  let B := P.useActualReports node member split tracks i 1
  let bare : QState ambient := fun x => encodeRegister v 6 π keys ψ (ambientPacketBasis H.working x).1 () *
    P.literalUseHadamardColumn node member i π aux.hadamard 0 x
  let post : QState ambient := fun x => encodeRegister v 5 π (fun j => kX j.castSucc) φ (P.secondUseRemaining node member i x) ()
  have h1H (h : Fin 4) : (1 : Fin 10).val ≠ (cczUseOpenHadamard h).val := by fin_cases h <;> decide
  have h1C (g : Fin 3) : (1 : Fin 10).val ≠ (cczUseControlCut g).val := by fin_cases g <;> decide
  have hT (x : Qubits ambient) : T 1 x = T 2 x :=
    P.literalUseResourceTail_direct node member split tracks i π aux.hadamard aux.left aux.right aux.output 1 h1H h1C x
  have hL (n : Fin 11) (hn : n.val ≤ 2) (x : Qubits ambient) :
      P.literalUseLowerGain node member i gain n x = 1 := by
    apply P.literalUseLowerGain_empty node member i gain n _ x
    intro g
    exact le_trans hn (by fin_cases g <;> decide)
  have hBefore : (fun x => bare x * F x) =
      P.honestLiteralUseBoundary node member split tracks i π aux 0 keys ψ (fun _ => ()) gain η := by
    funext x
    have hTail : T 0 x = P.literalUseHadamardColumn node member i π aux.hadamard 0 x * T 1 x :=
      P.literalUseResourceTail_hadamard node member split tracks i π aux.hadamard aux.left aux.right aux.output 0 x
    unfold bare F honestLiteralUseBoundary
    change _ = encodeRegister v 6 π keys ψ (ambientPacketBasis (P.useWorkingPlace node member i 0) x).1 () *
      (T 0 x * (P.literalUseLowerGain node member i gain 0 x * η x))
    rw [hTail,hT,hL 0 (by decide),one_mul,P.opening_working node member i x,mul_assoc,mul_assoc]
  have hAfter : (fun x => post x * F x) =
      P.honestLiteralUseBoundary node member split tracks i π aux 2 (fun j => kX j.castSucc) φ (fun _ => ()) gain η := by
    funext x
    unfold post F honestLiteralUseBoundary
    rw [hL 2 (by decide),one_mul,P.opening_remaining node member i x]
    rfl
  have hF (s : Fin 10) (hs : s.val < (2 : Fin 11).val) : P.PreservesUseMultiplier node member split tracks i s F := by
    have hCases : s = 0 ∨ s = 1 := by
      change s.val < 2 at hs
      rcases (show s.val = 0 ∨ s.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    apply P.preservesUseMultiplier_mul node member split tracks i s _ _ _ (hη s hs)
    rcases hCases with rfl | rfl
    · have hEq : T 1 = T 2 := funext hT
      change P.PreservesUseMultiplier node member split tracks i 0 (T 2)
      rw [← hEq]
      exact P.preservesUseMultiplier_resourceTail node member split tracks i 0 π aux.hadamard aux.left aux.right aux.output
    · exact P.preservesUseMultiplier_resourceTail node member split tracks i 1 π aux.hadamard aux.left aux.right aux.output
  have hOpen := P.honestUseOpening_factor node member split tracks i (fun _ => ()) π (aux.hadamard 0 0)
    (aux.hadamard 0 1) keys ψ raw (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) label bit hH hX
  change P.useProjectedPrefix node member split tracks i raw bare 2 =
    markedHistoryFiber A (raw 0) (markedHistoryFiber B (raw 1) (fun x => coeffH * coeffX * post x)) at hOpen
  rw [← hBefore,P.useProjectedPrefix_mul node member split tracks i raw 2 bare F hF,hOpen,← hAfter]
  funext x
  change markedHistoryFiber A (raw 0) (markedHistoryFiber B (raw 1) (fun x => coeffH * coeffX * post x)) x * F x =
    markedHistoryFiber B (raw 1) (markedHistoryFiber A (raw 0) ((coeffH*coeffX) • (fun y => post y * F y))) x
  by_cases hA : A x = raw 0 <;> by_cases hB : B x = raw 1 <;>
    simp only [markedHistoryFiber,hA,hB,if_true,if_false,zero_mul,Pi.smul_apply,smul_eq_mul,mul_assoc]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
