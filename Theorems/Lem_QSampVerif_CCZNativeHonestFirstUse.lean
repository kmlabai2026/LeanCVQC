import Theorems.Lem_QSampVerif_CCZNativeUseBankSemantics
import Theorems.Lem_QSampVerif_CCZNativePreludePlacement
import Theorems.Lem_QSampVerif_NativeHonestHadamardPlacement

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2250000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)

noncomputable def originalUseHadamardPairPlace (g : Fin 4) : Fin 2 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets ⟨fun s => .inr (node,CCZNodeAuxPacket.useH i g s),fun a b h => by
    have hh : ((i,Sum.inr (Sum.inl (g,a))) : Fin 14 × UseBankPacket) = (i,Sum.inr (Sum.inl (g,b))) :=
      node.useBankPacket_injective member h
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd hh)))⟩ P.place

private theorem originalUseHadamardPair_disjoint (g : Fin 4) :
    Disjoint (Set.range (P.useInput node member i)) (Set.range (P.originalUseHadamardPairPlace node member i g)) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨a,j⟩,hA⟩ ⟨⟨b,k⟩,hB⟩
  have hh : ((i,Sum.inl a) : Fin 14 × UseBankPacket) = (i,Sum.inr (Sum.inl (g,b))) :=
    node.useBankPacket_injective member (congrArg Prod.fst (P.place.injective (hA.trans hB.symm)))
  exact Sum.inl_ne_inr (congrArg Prod.snd hh)

/-- The first native H is addressed to working packet 5, with its two
original resource endpoints. -/
noncomputable def firstUseHPlacement : NativeHadamardPlacement v 6 ambient :=
  ⟨P.useInput node member i,P.originalUseHadamardPairPlace node member i 0,5,P.originalUseHadamardPair_disjoint node member i 0⟩

/-- The six physical packets after the first H consist of the untouched five
incoming packets and the original fresh recipient at position 5. -/
theorem firstUseH_outputReport (x : Qubits ambient) :
    (P.firstUseHPlacement node member i).outputReport x =
      (ambientPacketBasis (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place) x).1 := by
  funext r p
  let H := P.firstUseHPlacement node member i
  change Function.update (ambientPacketBasis H.working x).1 5 ((ambientPacketBasis H.resource x).1 1) r p = _
  rw [ambientPacketBasis_used]
  by_cases h : r = 5
  · subst r
    rw [Function.update_self,ambientPacketBasis_used]
    change packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.useH i 0 1),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useAfterFirstH member i 5,finProdFinEquiv p)))
    rw [node.useAfterFirstH_at]
  · rw [Function.update_of_ne h,ambientPacketBasis_used]
    change packetBit (x (P.place (node.useInputPacket member i r,finProdFinEquiv p))) =
      packetBit (x (P.place (node.useAfterFirstH member i r,finProdFinEquiv p)))
    rw [node.useAfterFirstH_away member i h]

private theorem firstUseH_bell_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    let q := P.useReadPlace node member split tracks i 0
    (cczUseReadSplit 0).selected q = (P.firstUseHPlacement node member i).bell := by
  intro q
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  fin_cases r
  · rfl
  · change P.place (node.resolveUseAddress member i (resolveUsePacket (member node) (useHadamard i 0 0)),j) = _
    change P.place (Sum.inr (node,(if member node 0 0 then _ else _)),j) = _
    split <;> rfl

theorem firstUseH_bell_placement (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    (cczUseReadSplit 0).selected (P.useReadPlace node member split tracks i 0) = (P.firstUseHPlacement node member i).bell :=
  P.firstUseH_bell_eq node member i split tracks

/-- Representative of an unchanged reference outside the six initial
working packets of this invocation. -/
noncomputable def initialUseFiberBase (u : AmbientPacketReference (P.useInput node member i)) : Qubits ambient :=
  (ambientPacketBasis (P.useInput node member i)).symm (0,u)

private theorem useHadamardPairReport_initialFiber (g : Fin 4) (x : Qubits ambient) :
    (ambientPacketBasis (P.originalUseHadamardPairPlace node member i g)
      (P.initialUseFiberBase node member i (ambientPacketBasis (P.useInput node member i) x).2)).1 =
    (ambientPacketBasis (P.originalUseHadamardPairPlace node member i g) x).1 := by
  let q := P.useInput node member i
  let h := P.originalUseHadamardPairPlace node member i g
  let z := P.initialUseFiberBase node member i (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext a p
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  let w := h (a,finProdFinEquiv p)
  have hw : w ∉ Set.range q := fun hq =>
    (Set.disjoint_left.mp (P.originalUseHadamardPair_disjoint node member i g)) hq ⟨_,rfl⟩
  have hZ := ambientPacketBasis_unused q z ⟨w,hw⟩
  rw [hz] at hZ
  exact congrArg packetBit hZ.symm

/-- The exact two initial working-register pullbacks before the first H. -/
noncomputable def firstUsePreludeCipher {Ref : Type*} (φ : RegisterBasis v 6 → Ref → ℂ) : RegisterBasis v 6 → Ref → ℂ :=
  fun a r => φ (nativeCNOTAtEquiv (useAddressPair 0 3 (by decide)) (nativeCNOTAtEquiv (useAddressPair 1 4 (by decide)) a)) r

/-- The original first group performs both transversal prelude CNOTs and
then the first authenticated H consumption on the original working bank. -/
theorem firstUseCommand_honestPhysical {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (φ : RegisterBasis v 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.initialUseFiberBase node member i (ambientPacketBasis (P.useInput node member i) y).2) = memory y)
    (hBell : ∀ y, memory ((P.firstUseHPlacement node member i).untouchedBase
      (ambientPacketBasis (P.firstUseHPlacement node member i).bell y).2) = memory y) :
    let H := P.firstUseHPlacement node member i
    let raw := let b := ambientPacketBasis H.bell x; (b.1 0,b.1 1)
    let ψ : QState ambient := fun y =>
      φ (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    runLayered (packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) (P.useReadPlace node member split tracks i 0)).circ ψ x =
      physicalHadamardAt v 6 π 5 first second raw (firstUsePreludeCipher φ) (H.outputReport x) (memory x) := by
  intro H raw ψ
  let q := P.useReadPlace node member split tracks i 0
  let before : Layered ambient := (cczUseReadSplit 0).beforeCircuit q
  let after : Layered ambient := (nativeBellReadEval (pairs := 1) H.bell).circ
  have hSplit := cczUseEval_run_before_after 0 q ψ
  have hAfter : (EvalCircuit.restrictWires ((cczUseReadSplit 0).finalEval q)
      ((cczUseReadSplit 0).read.eval_wires ((cczUseReadSplit 0).selected q))).1 = after := by
    have he : (cczUseReadSplit 0).finalEval q = nativeBellReadEval (pairs := 1) H.bell := by
      change nativeBellReadEval (pairs := 1) ((cczUseReadSplit 0).selected q) = _
      rw [P.firstUseH_bell_eq node member i split tracks]
    exact congrArg Prod.fst (EvalCircuit.restrictWires_congr _ (show (nativeBellReadEval (pairs := 1) H.bell).N = ambient from rfl) he)
  dsimp only at hSplit
  rw [hAfter] at hSplit
  rw [hSplit]
  let input := P.useInput node member i
  let κ (r : AmbientPacketReference input) := P.initialUseFiberBase node member i r
  let G (f : RegisterBasis v 6 → Ref → ℂ) (a : RegisterBasis v 6) (r : AmbientPacketReference input) :=
    f a (memory (κ r)) * encryptedHadamardResource v π first second
      ((ambientPacketBasis H.resource (κ r)).1 0) ((ambientPacketBasis H.resource (κ r)).1 1)
  have hG (f : RegisterBasis v 6 → Ref → ℂ) : ambientPacketState input (G f) = fun y =>
      f (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1) := by
    funext y
    change f (ambientPacketBasis H.working y).1 (memory (κ (ambientPacketBasis input y).2)) *
      encryptedHadamardResource v π first second ((ambientPacketBasis H.resource (κ (ambientPacketBasis input y).2)).1 0)
        ((ambientPacketBasis H.resource (κ (ambientPacketBasis input y).2)).1 1) = _
    have hm := hWorking y
    have hr := P.useHadamardPairReport_initialFiber node member i 0 y
    change memory (κ (ambientPacketBasis input y).2) = memory y at hm
    change (ambientPacketBasis H.resource (κ (ambientPacketBasis input y).2)).1 = (ambientPacketBasis H.resource y).1 at hr
    rw [hm,hr]
  have hψ : ψ = ambientPacketState input (G φ) := (hG φ).symm
  have hPre : runLayered before (ambientPacketState input (G φ)) = ambientPacketState input (G (firstUsePreludeCipher φ)) :=
    P.firstUsePrelude_run node member split tracks i (G φ)
  change runLayered after (runLayered before ψ) x = _
  rw [hψ,hPre,hG]
  exact H.run_honestPhysical memory π first second (firstUsePreludeCipher φ) hBell x

/-- The literal first group gives the chronological encoded prelude and
first H, with the exact strict Bell result and updated pad table. -/
theorem firstUseCommand_honestFactor {Ref : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v 6) (ψ : Qubits 6 → Ref → ℂ) (x : Qubits ambient)
    (hWorking : ∀ y, memory (P.initialUseFiberBase node member i (ambientPacketBasis (P.useInput node member i) y).2) = memory y)
    (hBell : ∀ y, memory ((P.firstUseHPlacement node member i).untouchedBase
      (ambientPacketBasis (P.firstUseHPlacement node member i).bell y).2) = memory y) :
    let H := P.firstUseHPlacement node member i
    let raw := let b := ambientPacketBasis H.bell x; (b.1 0,b.1 1)
    let g₀ := useAddressPair (0 : Fin 6) 3 (by decide)
    let g₁ := useAddressPair (1 : Fin 6) 4 (by decide)
    let k := registerCNOTKeys g₁ (registerCNOTKeys g₀ keys)
    let state := logicalCNOTAt g₁ (logicalCNOTAt g₀ ψ)
    let input : QState ambient := fun y =>
      encodeRegister v 6 π keys ψ (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    let output := (ambientPacketBasis (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place) x).1
    runLayered (packetCliffordEval (cczUseReadGateWord 0) (cczUseReadWord 0) (P.useReadPlace node member split tracks i 0)).circ input x =
      match decodeBell v π (k 5) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (k 5) first second raw b *
          encodeRegister v 6 π (Function.update k 5 (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt 5 state) output (memory x) := by
  intro H raw g₀ g₁ k state input output
  have hp : firstUsePreludeCipher (encodeRegister v 6 π keys ψ) = encodeRegister v 6 π k state := by
    have h₀ : physicalCNOTAt g₀ (encodeRegister v 6 π keys ψ) =
        encodeRegister v 6 π (registerCNOTKeys g₀ keys) (logicalCNOTAt g₀ ψ) := by
      funext a r
      exact physicalCNOTAt_factor g₀ π keys ψ a r
    change physicalCNOTAt g₁ (physicalCNOTAt g₀ (encodeRegister v 6 π keys ψ)) = _
    rw [h₀]
    funext a r
    exact physicalCNOTAt_factor g₁ π (registerCNOTKeys g₀ keys) (logicalCNOTAt g₀ ψ) a r
  refine (P.firstUseCommand_honestPhysical node member i split tracks memory π first second
    (encodeRegister v 6 π keys ψ) x hWorking hBell).trans ?_
  rw [hp,P.firstUseH_outputReport node member i x]
  exact physicalHadamardAt_factor v 6 π k 5 first second raw state output (memory x)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
