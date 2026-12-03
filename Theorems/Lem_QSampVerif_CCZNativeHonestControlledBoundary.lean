import Theorems.Lem_QSampVerif_CCZNativeHonestUseBoundary
import Theorems.Lem_QSampVerif_CCZNativeHonestControlledPrefix

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose HNTest

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v)

private theorem useControlledSpectators_output (g : Fin 3) (x : Qubits ambient) (j : Fin 4) :
    (P.useControlledSpectators node member split tracks i g (fun _ => ())
      (ambientPacketBasis (P.useControlledBellPlace node member split tracks i g) x).2).1 j =
        P.decoderPacketReport x (useControlledOutputPacket node member tracks i g j) := by
  funext p
  unfold useControlledSpectators
  exact congrArg packetBit (ambientPacketBasis_unused _ x _)

/-- Before the literal controlled command, the physical Bell input is
exactly the live ciphertext multiplied by its freshly selected factor. -/
theorem honestControlledPrior_column {R : Type*} (g : Fin 3)
    (φ : RegisterBasis v (nativeUseWorkingCount (cczUseControlCut g).castSucc) → R → ℂ)
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → R)
    (x : Qubits ambient) :
    let bell := P.useControlledBellPlace node member split tracks i g
    ambientHonestControlledState bell (nativeUseControlledWorkingSite g)
      (P.useControlledSpectators node member split tracks i g memory) split tracks π
      (aux.left g) (aux.right g) (aux.output g) (member node i g) φ x =
      φ (ambientPacketBasis (P.useWorkingPlace node member i (cczUseControlCut g).castSucc) x).1
        (memory (ambientPacketBasis bell x).2) *
      P.literalUseControlledColumn node member split tracks i π aux.left aux.right aux.output g x := by
  intro bell
  rw [P.useControlledInput_product node member split tracks i g memory π (aux.left g) (aux.right g) (aux.output g) φ x]
  have hOut : (P.useControlledSpectators node member split tracks i g memory (ambientPacketBasis bell x).2).1 =
      fun j => P.decoderPacketReport x (useControlledOutputPacket node member tracks i g j) := by
    funext j
    exact P.useControlledSpectators_output node member split tracks i g x j
  unfold literalUseControlledColumn
  rw [hOut]
  rfl

/-- The retained lower coefficient for each selected controlled group,
computed on the complete strict original raw report. -/
noncomputable def literalControlledUseGain {depth v : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (aux : LiteralUseResourceKeys v) (raw : UseBankReports v)
    (labels : Fin 3 → Fin 8 → BellLabel) (g : Fin 3) (down : Fin 2 → Report v) : ℂ :=
  controlledCNOTRawScalar split tracks π (aux.left g) (aux.right g) (aux.output g) (member node i g)
    ((useBankRawRecord raw).2.1 g) (labels g) down

/-- The literal controlled group advances the protected native boundary.
Its output coefficients stay attached to the original lower packet labels
and its two returned upper pads replace exactly the current live pads. -/
theorem honestLiteralUseBoundary_controlled (g : Fin 3) (raw : UseBankReports v)
    (input η : QState ambient) (previous : ℂ) (labels : Fin 3 → Fin 8 → BellLabel)
    (keys : RegisterKeys v (nativeUseWorkingCount (cczUseControlCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (cczUseControlCut g).castSucc) → Unit → ℂ)
    (hKeys : packetData (aux.left g) (aux.right g) ∘ controlledInputSites split tracks =
      keys ∘ nativeUseControlledWorkingSite g)
    (hDecode : decodeBellPairs v 8 π (aux.left g) (aux.right g) ((useBankRawRecord raw).2.1 g) = some (labels g))
    (hη : P.PreservesUseMultiplier node member split tracks i (cczUseControlCut g) η) :
    let s := cczUseControlCut g
    let e := nativeUseControlledNext g
    let site := nativeUseControlledWorkingSite g
    let c := member node i g
    let gain := literalControlledUseGain node member split tracks i π aux raw labels
    let nextKeys := controlledRegisterKeys site split tracks π keys (aux.output g) c (labels g) ∘ e.symm
    let nextLogical := fun b => (if c then logicalCNOTAt site ψ else ψ) (b ∘ e)
    P.useProjectedPrefix node member split tracks i raw input s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc (previous •
        P.honestLiteralUseBoundary node member split tracks i π aux s.castSucc keys ψ (fun _ => ()) gain η) →
    P.useProjectedPrefix node member split tracks i raw input s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ (previous •
        P.honestLiteralUseBoundary node member split tracks i π aux s.succ nextKeys nextLogical (fun _ => ()) gain η) := by
  intro s e site c gain nextKeys nextLogical hPrefix
  let bell := P.useControlledBellPlace node member split tracks i g
  let chart := P.useControlledSpectators node member split tracks i g (fun _ => ())
  let prior : QState ambient := ambientHonestControlledState bell site chart split tracks π
    (aux.left g) (aux.right g) (aux.output g) c (encodeRegister v _ π keys ψ)
  let post : QState ambient := fun x =>
    let z := chart (ambientPacketBasis bell x).2
    let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ e
    gain g (fun j => z.1 (tracks.symm (true,j))) *
      encodeRegister v _ π (controlledRegisterKeys site split tracks π keys (aux.output g) c (labels g))
        (if c then logicalCNOTAt site ψ else ψ) a ()
  let extra : QState ambient := fun x =>
    P.literalUseResourceTail node member split tracks i π aux.hadamard aux.left aux.right aux.output s.succ x *
      (P.literalUseLowerGain node member i gain s.castSucc x * η x)
  have hBefore : (fun x => prior x * extra x) =
      P.honestLiteralUseBoundary node member split tracks i π aux s.castSucc keys ψ (fun _ => ()) gain η := by
    funext x
    unfold prior extra honestLiteralUseBoundary
    rw [P.honestControlledPrior_column node member split tracks i π aux g (encodeRegister v _ π keys ψ) (fun _ => ()) x]
    rw [P.literalUseResourceTail_controlled node member split tracks i π aux.hadamard aux.left aux.right aux.output g x]
    rw [mul_assoc,mul_assoc]
  have hAfter : (fun x => post x * extra x) =
      P.honestLiteralUseBoundary node member split tracks i π aux s.succ nextKeys nextLogical (fun _ => ()) gain η := by
    funext x
    have hDown : (fun j => (chart (ambientPacketBasis bell x).2).1 (tracks.symm (true,j))) =
        P.literalUseLower node member i x g := by
      funext j
      exact (P.useControlledSpectators_lower node member split tracks i g (fun _ => ()) x j).trans
        (P.literalUseLower_eq_bank node member i x g j).symm
    unfold post extra honestLiteralUseBoundary
    dsimp only
    rw [hDown,P.literalUseLowerGain_controlled node member i g gain x]
    rw [encodeRegister_reindex_live e π _ _ _ ()]
    change (gain g (P.literalUseLower node member i x g) * _) * _ = _
    ring
  have hStep : ∀ x, P.useActualReports node member split tracks i s x = raw s →
      P.runUseGroup node member split tracks i s prior x = 1 * post x := by
    intro x hx
    rw [one_mul]
    exact P.honestControlledCommand_guarded node member split tracks i g raw (fun _ => ()) π
      (aux.left g) (aux.right g) (aux.output g) keys ψ hKeys (labels g) hDecode x hx
  have h := P.useProjectedPrefix_factor_next_mul node member split tracks i s raw input prior post extra previous 1
    (P.preservesUseMultiplier_honestBoundary node member split tracks i π aux s gain η hη) (by rwa [hBefore]) hStep
  rwa [hAfter,mul_one] at h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
