import Theorems.Lem_QSampVerif_CCZNativeHonestReplayFull
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayLoaded
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayInactive
import Theorems.Lem_QSampVerif_CCZNativeUseCoordinateLayout

set_option autoImplicit false
set_option maxRecDepth 5600
set_option maxHeartbeats 2500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose Distillation
open scoped BigOperators Classical

variable {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
variable (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)

private abbrev PhysicalUseBank (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- All original relative raw report coordinates of a local invocation. -/
noncomputable def literalLocalUseReports (a : PhysicalUseBank v) : CCZGlobalPreparationLayout.UseBankReports v :=
  fun s j => a (nativeLocalUseWires split tr selected i s ((cczUseReadWord s).get j))

/-- The still-coherent normalized branch coefficients held on the physical
lower outputs at this boundary of the local invocation. -/
noncomputable def literalLocalUseLowerGain (s : Fin 11) (a : PhysicalUseBank v) : ℂ :=
  let aux := literalUseReplayAux split tr π p b
  ∏ g : Fin 3, if (cczUseControlCut g).val < s.val then
    controlledCNOTRawScalar split tr π (aux.left g) (aux.right g) (aux.output g) (selected g)
      ((useBankRawRecord raw).2.1 g) (b.2.1 g) (useBankLowerReport selected a g)
    else 1

/-- Loaded local physical state as a function of the original bank basis.
The explicitly retained spectator remains on the unselected members. -/
noncomputable def literalLocalUseReplayState (ψ : Qubits 6 → Unit → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) (s : Fin 11)
    (a : PhysicalUseBank v) : ℂ :=
  let aux := literalUseReplayAux split tr π p b
  let keys := nativeUseBoundaryWorkingKeys split tr π p b s
  let work := fun j => a (useBankPacketIndex (useBankWorkingRole selected s j))
  encodeRegister v _ π keys (nativeUseGroupedLogicalTrajectory b ψ s) work () *
    (literalLocalUseResourceTail split tr selected i π aux s a *
      (literalLocalUseLowerGain split tr selected π p raw b s a * extra (literalUseInactiveBankBasis selected a)))

namespace CCZGlobalPreparationLayout

variable {depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem literalUseReplayState_eq_local
    (ψ : Qubits 6 → Unit → ℂ) (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (s : Fin 11) (x : Qubits ambient) :
    P.literalUseReplayState node member split tr i π p raw b ψ (fun y => extra (P.literalUseInactiveBasis node member i y)) s x =
      literalLocalUseReplayState split tr (member node i) i π p raw b ψ extra s (ambientPacketBasis (P.useBankPlace node member i) x).1 := by
  unfold literalUseReplayState literalLocalUseReplayState honestLiteralUseBoundary
  dsimp only
  have hWork := funext (P.useWorkingReport_bank node member i s x)
  rw [hWork,P.literalUseResourceTail_eq_local node member split tr i π]
  unfold literalUseLowerGain literalLocalUseLowerGain
  have hLower (g : Fin 3) : P.literalUseLower node member i x g =
       useBankLowerReport (member node i) (ambientPacketBasis (P.useBankPlace node member i) x).1 g :=
    funext (P.literalUseLower_eq_bank node member i x g)
  simp only [hLower]
  rfl

private theorem literalUseReports_eq_local (x : Qubits ambient) (s : Fin 10) :
    P.useActualReports node member split tr i s x =
      literalLocalUseReports split tr (member node i) i (ambientPacketBasis (P.useBankPlace node member i) x).1 s := by
  rw [P.useActualReports_bank node member split tr i s x]
  unfold literalLocalUseReports useReadBankWires nativeLocalUseWires
  rw [node.useReadBankRole_local member split tr i s]

end CCZGlobalPreparationLayout

private theorem runPacketCipher_fixedRef {R : Type*} {n : ℕ} (gates : List (CipherPacketGate n))
    (φ : RegisterBasis v n → R → ℂ) (r : R) (a : RegisterBasis v n) :
    runPacketCipher gates (fun u (_ : Unit) => φ u r) a () = runPacketCipher gates φ a r := by
  induction gates generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    simp only [runPacketCipher,List.foldl_cons]
    have hg : applyPacketGate g (fun u (_ : Unit) => φ u r) =
        fun u (_ : Unit) => (applyPacketGate g φ) u r := by
      cases g <;> rfl
    rw [hg]
    exact ih (applyPacketGate g φ)

/-- The local bank operator acts on every fixed reference fiber while
keeping arbitrary entanglement with the data coefficients. -/
theorem nativeLocalBankPrefix_fixedRef {R : Type*} (φ : PhysicalUseBank v → R → ℂ) (r : R)
    (s : Fin 11) (a : PhysicalUseBank v) :
    nativeLocalBankPrefix split tr selected i raw (fun u (_ : Unit) => φ u r) s a () =
      nativeLocalBankPrefix split tr selected i raw φ s a r := by
  induction s using Fin.induction generalizing a with
  | zero => rfl
  | succ s ih =>
    simp only [nativeLocalBankPrefix,Fin.induction_succ]
    have h : nativeLocalBankPrefix split tr selected i raw (fun u (_ : Unit) => φ u r) s.castSucc =
      fun u (_ : Unit) => nativeLocalBankPrefix split tr selected i raw φ s.castSucc u r := by
      funext u t
      cases t
      exact ih u
    change nativeLocalUseBankStep split tr selected i raw s
        (nativeLocalBankPrefix split tr selected i raw (fun u (_ : Unit) => φ u r) s.castSucc) a () =
      nativeLocalUseBankStep split tr selected i raw s (nativeLocalBankPrefix split tr selected i raw φ s.castSucc) a r
    rw [h]
    unfold nativeLocalUseBankStep
    split
    · exact runPacketCipher_fixedRef _ _ r a
    · rfl

/-- The exact ten-command honest amplitude of the reusable relative
bank operator, with the prescribed verifier-selected members and all its
original raw report and lower-track factors retained. -/
theorem nativeLocalBankPrefix_honest (ψ : Qubits 6 → Unit → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hMember : ∀ g, selected g = useDecodedBit b.2.2 g) (a : PhysicalUseBank v) :
    nativeLocalBankPrefix split tr selected i raw (fun x (_ : Unit) =>
      literalLocalUseReplayState split tr selected i π p raw b ψ extra 0 x) 10 a () =
    if literalLocalUseReports split tr selected i a = raw then
      CCZGlobalPreparationLayout.literalReplayEndGain split tr π p raw b *
        literalLocalUseReplayState split tr selected i π p raw b ψ extra 10 a else 0 := by
  let witness := nativeUseCoordinateLayout v
  let P := witness.2
  let node := nativeUseCoordinateNode
  let m : CCZPublicMembers 1 := fun _ _ => selected
  let q := P.useBankPlace node m i
  let η : QState witness.1 := fun y => extra (P.literalUseInactiveBasis node m i y)
  let input : PhysicalUseBank v → Unit → ℂ :=
    fun u _ => literalLocalUseReplayState split tr selected i π p raw b ψ extra 0 u
  let x := P.useBankBasisInput node m i a
  have hη (s : Fin 10) := P.preservesUseMultiplier_inactive node m split tr i s extra
  have hBranch := P.literalUseReplayAt_full node m split tr i π p raw b ψ η hDecode hMember hη
  unfold CCZGlobalPreparationLayout.LiteralUseReplayAt at hBranch
  have hInput : P.literalUseReplayState node m split tr i π p raw b ψ η 0 = ambientPacketState q (fun u _ => input u ()) := by
    funext y
    exact CCZGlobalPreparationLayout.literalUseReplayState_eq_local
      (P := P) (node := node) (member := m) split tr i π p raw b ψ extra 0 y
  rw [hInput,P.useProjectedPrefix_bank node m split tr i raw (fun u _ => input u ()) 10] at hBranch
  have hx := congrFun hBranch x
  have hBasis : ambientPacketBasis q x = (a,fun _ => false) := P.useBankBasisInput_apply node m i a
  unfold ambientPacketState at hx
  rw [hBasis,P.useHistoryPrefix_apply node m split tr i raw 10 _ x] at hx
  rw [CCZGlobalPreparationLayout.useBankProjectedPrefix_eq_local] at hx
  let f : PhysicalUseBank v → AmbientPacketReference q → ℂ := fun u _ => input u ()
  change nativeLocalBankPrefix split tr selected i raw f 10 a (fun _ => false) = _ at hx
  rw [← nativeLocalBankPrefix_fixedRef split tr selected i raw f (fun _ => false) 10 a] at hx
  have hReports (s : Fin 10) :
      P.useActualReports node m split tr i s x = literalLocalUseReports split tr selected i a s := by
    have he := CCZGlobalPreparationLayout.literalUseReports_eq_local
      (P := P) (node := node) (member := m) split tr i x s
    change P.useActualReports node m split tr i s x = literalLocalUseReports split tr selected i (ambientPacketBasis q x).1 s at he
    rwa [hBasis] at he
  have hCond : (∀ s : Fin 10, s.val < (10 : Fin 11).val → P.useActualReports node m split tr i s x = raw s) ↔
      literalLocalUseReports split tr selected i a = raw := by
    constructor
    · intro h
      funext s
      exact (hReports s).symm.trans (h s s.isLt)
    · intro h s _
      exact (hReports s).trans (congrFun h s)
  rw [if_congr hCond rfl rfl] at hx
  have hOut := CCZGlobalPreparationLayout.literalUseReplayState_eq_local
    (P := P) (node := node) (member := m) split tr i π p raw b ψ extra 10 x
  change P.literalUseReplayState node m split tr i π p raw b ψ η 10 x =
      literalLocalUseReplayState split tr selected i π p raw b ψ extra 10 (ambientPacketBasis q x).1 at hOut
  rw [hBasis] at hOut
  simp only [Pi.smul_apply,smul_eq_mul,hOut] at hx
  exact hx

end QSampVerif.TriorthogonalCCZ
