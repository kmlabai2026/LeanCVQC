import Theorems.Lem_QSampVerif_CCZNativeHonestSecondUse
import Theorems.Lem_QSampVerif_CCZNativeProtectedReports
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2370000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection HNTest

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

private theorem openingH_basis (x : Qubits ambient) (r : Fin 2) :
    P.useActualReports node member split tracks i 0 x r =
      (ambientPacketBasis (P.firstUseHPlacement node member i).bell x).1 r := by
  rw [← P.firstUseH_bell_placement node member i split tracks]
  fin_cases r <;> rfl

private theorem openingX_basis (x : Qubits ambient) :
    P.useActualReports node member split tracks i 1 x (0 : Fin 1) = (ambientPacketBasis (P.secondUseReadPlace node member i) x).1 0 := by
  rw [← P.secondUseRead_placement node member i split tracks]
  rfl

private theorem projectedUse_smul (raw : UseBankReports v) (s : Fin 10) (c : ℂ) (ψ : QState ambient) :
    P.useProjectedCommand node member split tracks i raw s (c • ψ) = c • P.useProjectedCommand node member split tracks i raw s ψ := by
  rw [P.useProjectedCommand_history node member split tracks i raw s (c • ψ),
    P.useProjectedCommand_history node member split tracks i raw s ψ]
  let G := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let C : Layered ambient := G.circ
  let A := P.useActualReports node member split tracks i s
  change markedHistoryFiber A (raw s) (@runLayered ambient C (c • ψ)) =
    c • markedHistoryFiber A (raw s) (@runLayered ambient C ψ)
  rw [← nativeCircuitLinear_apply C (c • ψ),map_smul,nativeCircuitLinear_apply]
  funext x
  unfold markedHistoryFiber
  by_cases h : A x = raw s <;> simp [h]

/-- The first two actual Section 10 injection groups, including all three
prelude CNOTs, the consumed first H pair, and the strict X branch. Both raw
words and the exact two resulting branch coefficients are retained. -/
theorem honestUseOpening_factor {Ref : Type*}
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (left right : Pad (Positions v))
    (keys : RegisterKeys v 6) (ψ : Qubits 6 → Ref → ℂ) (raw : UseBankReports v)
    (hWorking0 : ∀ y, memory (P.initialUseFiberBase node member i (ambientPacketBasis (P.useInput node member i) y).2) = memory y)
    (hBell0 : ∀ y, memory ((P.firstUseHPlacement node member i).untouchedBase
      (ambientPacketBasis (P.firstUseHPlacement node member i).bell y).2) = memory y)
    (hWorking1 : ∀ y, memory (P.secondUseWorkingFiberBase node member i
      (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).2) = memory y)
    (hRead1 : ∀ y, memory (P.secondUseReadFiberBase node member i
      (ambientPacketBasis (P.secondUseReadPlace node member i) y).2) = memory y)
    (bellLabel : BellLabel) (bit : Bool)
    (hH : decodeBell v π ((registerCNOTKeys (useAddressPair (1 : Fin 6) 4 (by decide))
      (registerCNOTKeys (useAddressPair (0 : Fin 6) 3 (by decide)) keys)) 5) left ((raw 0 (0 : Fin 2),raw 0 (1 : Fin 2))) = some bellLabel)
    (hX : decodeRawX (strictDecX (Steane.checks v)) π
      (registerCNOTKeys (useAddressPair (5 : Fin 6) 2 (by decide))
        (Function.update (registerCNOTKeys (useAddressPair (1 : Fin 6) 4 (by decide))
          (registerCNOTKeys (useAddressPair (0 : Fin 6) 3 (by decide)) keys)) 5
          (absorbLogicalFrame π right bellLabel.1 bellLabel.2)) 5) (raw 1 (0 : Fin 1)) = some bit) :
    let H := P.firstUseHPlacement node member i
    let g₀ := useAddressPair (0 : Fin 6) 3 (by decide)
    let g₁ := useAddressPair (1 : Fin 6) 4 (by decide)
    let g₂ := useAddressPair (5 : Fin 6) 2 (by decide)
    let k := registerCNOTKeys g₁ (registerCNOTKeys g₀ keys)
    let kH := Function.update k 5 (absorbLogicalFrame π right bellLabel.1 bellLabel.2)
    let kX := registerCNOTKeys g₂ kH
    let ψH := logicalHadamardAt 5 (logicalCNOTAt g₁ (logicalCNOTAt g₀ ψ))
    let ψX := logicalReadLast .x bit (logicalCNOTAt g₂ ψH)
    let coeffH := authenticatedHadamardCoeff v π (k 5) left right (raw 0 (0 : Fin 2),raw 0 (1 : Fin 2)) bellLabel
    let coeffX := xBranchScale v (kX 5) (raw 1 (0 : Fin 1))
    let input : QState ambient := fun y => encodeRegister v 6 π keys ψ (ambientPacketBasis H.working y).1 (memory y) *
      encryptedHadamardResource v π left right ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    P.useProjectedPrefix node member split tracks i raw input 2 =
      markedHistoryFiber (P.useActualReports node member split tracks i 0) (raw 0)
        (markedHistoryFiber (P.useActualReports node member split tracks i 1) (raw 1)
          (fun y => coeffH * coeffX * encodeRegister v 5 π (fun j => kX j.castSucc) ψX
            (P.secondUseRemaining node member i y) (memory y))) := by
  intro H g₀ g₁ g₂ k kH kX ψH ψX coeffH coeffX input
  let A := P.useActualReports node member split tracks i 0
  let B := P.useActualReports node member split tracks i 1
  let φ (y : Qubits ambient) := encodeRegister v 6 π kH ψH
    (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).1 (memory y)
  let ξ (y : Qubits ambient) := encodeRegister v 5 π (fun j => kX j.castSucc) ψX
    (P.secondUseRemaining node member i y) (memory y)
  have hOpenH : P.useProjectedCommand node member split tracks i raw 0 input =
      markedHistoryFiber A (raw 0) (coeffH • φ) := by
    rw [P.useProjectedCommand_history node member split tracks i raw 0 input]
    funext y
    by_cases hy : A y = raw 0
    · have hBell : ((ambientPacketBasis H.bell y).1 0,(ambientPacketBasis H.bell y).1 1) = (raw 0 (0 : Fin 2),raw 0 (1 : Fin 2)) :=
        Prod.ext ((P.openingH_basis node member split tracks i y 0).symm.trans (congrFun hy (0 : Fin 2)))
          ((P.openingH_basis node member split tracks i y 1).symm.trans (congrFun hy (1 : Fin 2)))
      have h := P.firstUseCommand_honestFactor node member i split tracks memory π left right keys ψ y hWorking0 hBell0
      dsimp only at h
      change P.runUseGroup node member split tracks i 0 input y =
        (match decodeBell v π (k 5) left ((ambientPacketBasis H.bell y).1 0,(ambientPacketBasis H.bell y).1 1) with
        | none => 0
        | some label => authenticatedHadamardCoeff v π (k 5) left right
            ((ambientPacketBasis H.bell y).1 0,(ambientPacketBasis H.bell y).1 1) label *
            encodeRegister v 6 π (Function.update k 5 (absorbLogicalFrame π right label.1 label.2)) ψH
              (ambientPacketBasis (P.secondUseWorkingPlace node member i) y).1 (memory y)) at h
      rw [hBell,hH] at h
      have hGuard : P.useActualReports node member split tracks i 0 y = raw 0 := hy
      simpa only [markedHistoryFiber,if_pos hy,if_pos hGuard,Pi.smul_apply,smul_eq_mul,coeffH,φ,kH] using h
    · have hGuard : P.useActualReports node member split tracks i 0 y ≠ raw 0 := hy
      simp only [markedHistoryFiber,if_neg hGuard,if_neg hy]
  have hOpenX : P.useProjectedCommand node member split tracks i raw 1 φ =
      markedHistoryFiber B (raw 1) (coeffX • ξ) := by
    rw [P.useProjectedCommand_history node member split tracks i raw 1 φ]
    funext y
    by_cases hy : B y = raw 1
    · have hRaw : (ambientPacketBasis (P.secondUseReadPlace node member i) y).1 0 = raw 1 (0 : Fin 1) :=
        (P.openingX_basis node member split tracks i y).symm.trans (congrFun hy (0 : Fin 1))
      have h := P.secondUseCommand_honestFactor node member i split tracks memory π kH ψH y hWorking1 hRead1
      dsimp only at h
      change P.runUseGroup node member split tracks i 1 φ y =
        (match decodeRawX (strictDecX (Steane.checks v)) π (kX 5) ((ambientPacketBasis (P.secondUseReadPlace node member i) y).1 0) with
        | none => 0
        | some label => xBranchScale v (kX 5) ((ambientPacketBasis (P.secondUseReadPlace node member i) y).1 0) *
            encodeRegister v 5 π (fun j => kX j.castSucc) (logicalReadLast .x label (logicalCNOTAt g₂ ψH))
              (P.secondUseRemaining node member i y) (memory y)) at h
      rw [hRaw,hX] at h
      have hGuard : P.useActualReports node member split tracks i 1 y = raw 1 := hy
      simpa only [markedHistoryFiber,if_pos hy,if_pos hGuard,Pi.smul_apply,smul_eq_mul,coeffX,ξ,ψX] using h
    · have hGuard : P.useActualReports node member split tracks i 1 y ≠ raw 1 := hy
      simp only [markedHistoryFiber,if_neg hGuard,if_neg hy]
  change P.useProjectedCommand node member split tracks i raw 1 (P.useProjectedCommand node member split tracks i raw 0 input) = _
  have hPrior := P.useProjectedCommand_preserves_priorFiber node member split tracks i raw 0 1 (by decide) (coeffH • φ)
  change markedHistoryFiber A (raw 0) (P.useProjectedCommand node member split tracks i raw 1 (coeffH • φ)) =
    P.useProjectedCommand node member split tracks i raw 1 (markedHistoryFiber A (raw 0) (coeffH • φ)) at hPrior
  rw [hOpenH,← hPrior,P.projectedUse_smul node member split tracks i raw 1 coeffH φ,hOpenX]
  funext y
  change markedHistoryFiber A (raw 0) (coeffH • markedHistoryFiber B (raw 1) (coeffX • ξ)) y =
    markedHistoryFiber A (raw 0) (markedHistoryFiber B (raw 1) (fun z => coeffH * coeffX * ξ z)) y
  unfold markedHistoryFiber
  by_cases h₀ : A y = raw 0 <;> by_cases h₁ : B y = raw 1 <;>
    simp only [h₀,h₁,if_true,if_false,Pi.smul_apply,smul_eq_mul,mul_zero,ξ,mul_assoc]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
