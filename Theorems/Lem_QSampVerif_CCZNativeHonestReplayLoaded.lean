import Theorems.Lem_QSampVerif_CCZNativeHonestReplayColumn
import Theorems.Lem_QSampVerif_CCZNativeHonestReplayTrace
import Theorems.Lem_QSampVerif_CCZNativeLocalUseBank

set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose
open scoped BigOperators


/-- The selected unopened input bank written entirely in relative packet
coordinates, independent of the physical ambient space. -/
noncomputable def literalLocalUseResourceTail {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (aux : LiteralUseResourceKeys v) (s : Fin 11) (a : RegisterBasis v (Fintype.card UseBankPacket)) : ℂ :=
  (∏ h : Fin 4, if s.val ≤ (cczUseOpenHadamard h).val then
    encryptedHadamardResource v π (aux.hadamard h 0) (aux.hadamard h 1)
      (a (useBankPacketIndex (.inr (.inl (h,0))))) (a (useBankPacketIndex (.inr (.inl (h,1)))))
    else 1) *
  (∏ g : Fin 3, if s.val ≤ (cczUseControlCut g).val then
    controlledResourceCipher split tr π (aux.left g) (aux.right g) (aux.output g) (selected g)
      (fun j => a (nativeLocalUseWires split tr selected i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val)))
      (fun j => a (useBankPacketIndex (.inr (.inr (.inl (g,((selected g,false,(tr j).1,(tr j).2),1)))))))
    else 1)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v))

private theorem literalHadamardColumn_bank (H : Fin 4 → Fin 2 → Pad (Positions v))
    (h : Fin 4) (x : Qubits ambient) :
    P.literalUseHadamardColumn node member i π H h x =
      let b := (ambientPacketBasis (P.useBankPlace node member i) x).1
      encryptedHadamardResource v π (H h 0) (H h 1)
        (b (useBankPacketIndex (.inr (.inl (h,0))))) (b (useBankPacketIndex (.inr (.inl (h,1))))) := by
  dsimp only
  unfold literalUseHadamardColumn
  dsimp only
  have hBasis (r : Fin 2) : (ambientPacketBasis (P.originalUseHadamardPairPlace node member i h) x).1 r =
      (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex (.inr (.inl (h,r)))) := by
    funext j
    rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useBankPlace_packet]
    rfl
  rw [hBasis,hBasis]

private theorem literalControlledColumn_bank (l r : Fin 3 → Fin 8 → Pad (Positions v))
    (out : Fin 3 → Fin 4 → Pad (Positions v)) (g : Fin 3) (x : Qubits ambient) :
    P.literalUseControlledColumn node member split tr i π l r out g x =
      let b := (ambientPacketBasis (P.useBankPlace node member i) x).1
      controlledResourceCipher split tr π (l g) (r g) (out g) (member node i g)
        (fun a => b (useReadBankWires node member split tr i (cczUseControlCut g) (cczUseControlledRoleIndex g a.val)))
        (fun j => b (useBankPacketIndex (.inr (.inr (.inl (g,((member node i g,false,(tr j).1,(tr j).2),1))))))) := by
  dsimp only
  unfold literalUseControlledColumn
  apply congrArg₂ (controlledResourceCipher split tr π (l g) (r g) (out g) (member node i g))
  · funext a j
    rw [P.useControlledBellPackets_at node member split tr i g x a.val j,
      ambientPacketBasis_used,P.useReadPlace_eq_bank node member split tr i (cczUseControlCut g)]
    rfl
  · funext r j
    unfold decoderPacketReport
    rw [ambientPacketBasis_used,P.useBankPlace_packet]
    rfl


/-- The actual loaded original bank is the same relative tensor product
used by the reusable local-bank injection operator. -/
theorem literalUseResourceTail_eq_local (aux : LiteralUseResourceKeys v) (s : Fin 11) (x : Qubits ambient) :
    P.literalUseResourceTail node member split tr i π aux.hadamard aux.left aux.right aux.output s x =
      literalLocalUseResourceTail split tr (member node i) i π aux s (ambientPacketBasis (P.useBankPlace node member i) x).1 := by
  unfold literalUseResourceTail literalLocalUseResourceTail
  simp only [P.literalHadamardColumn_bank node member i π,P.literalControlledColumn_bank node member split tr i π]
  have h (g : Fin 3) : useReadBankWires node member split tr i (cczUseControlCut g) =
      nativeLocalUseWires split tr (member node i) i (cczUseControlCut g) := by
    unfold useReadBankWires nativeLocalUseWires
    rw [node.useReadBankRole_local member split tr i]
  simp only [h]

/-- The selected unopened input resources are functions of exactly this
invocation's retained whole-bank coordinates. -/
theorem literalUseResourceTail_of_bank_eq (aux : LiteralUseResourceKeys v) (s : Fin 11)
    {x y : Qubits ambient} (h : (ambientPacketBasis (P.useBankPlace node member i) x).1 =
      (ambientPacketBasis (P.useBankPlace node member i) y).1) :
    P.literalUseResourceTail node member split tr i π aux.hadamard aux.left aux.right aux.output s x =
      P.literalUseResourceTail node member split tr i π aux.hadamard aux.left aux.right aux.output s y := by
  unfold literalUseResourceTail
  simp only [P.literalHadamardColumn_bank node member i π,P.literalControlledColumn_bank node member split tr i π,h]

/-- Changing the decoded trajectory does not change the already loaded
initial physical resource. Only the unused incoming-data entries in each
controlled pad table can depend on that trajectory. -/
theorem literalUseReplayResourceTail_raw_independent (p : OriginalUsePads v) (b b' : UseDecodedRecord)
    (s : Fin 11) (x : Qubits ambient) :
    let aux := literalUseReplayAux split tr π p b
    let aux' := literalUseReplayAux split tr π p b'
    P.literalUseResourceTail node member split tr i π aux.hadamard aux.left aux.right aux.output s x =
      P.literalUseResourceTail node member split tr i π aux'.hadamard aux'.left aux'.right aux'.output s x := by
  intro aux aux'
  unfold literalUseResourceTail
  have hC (g : Fin 3) : P.literalUseControlledColumn node member split tr i π aux.left aux.right aux.output g x =
      P.literalUseControlledColumn node member split tr i π aux'.left aux'.right aux'.output g x := by
    unfold literalUseControlledColumn controlledResourceCipher
    apply Finset.sum_congr rfl
    intro z _
    apply congrArg₂ (fun a b : ℂ => a * b) _ rfl
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (fun k => cipherBasis v π k (z j) (P.useControlledBellPackets node member split tr i g x j.val))
      (literalUseReplayAux_resource split tr π p b b' g j)
  simp only [hC]
  rfl

/-- The exact loaded magic state and unopened auxiliary states in this
invocation's whole physical chart. Inactive bank coordinates may carry a
retained factor supplied by the enclosing physical experiment. -/
noncomputable def literalLoadedUseResource (p : OriginalUsePads v) (b : UseDecodedRecord)
    (extra : RegisterBasis v (Fintype.card UseBankPacket) → ℂ) (a : RegisterBasis v (Fintype.card UseBankPacket)) : ℂ :=
  let aux := literalUseReplayAux split tr π p b
  let x := P.useBankBasisInput node member i a
  let k : RegisterKeys v 6 := nativeUseBoundaryWorkingKeys split tr π p b 0
  encodeRegister v 3 π (k ∘ Fin.castAdd 3) (fun y (_ : Unit) => (magicState (y 0,y 1,y 2) : ℂ))
    (fun j => a (useBankPacketIndex (.inl (j.castAdd 3)))) () *
    (P.literalUseResourceTail node member split tr i π aux.hadamard aux.left aux.right aux.output 0 x * extra a)

/-- The retained loaded magic/resource column depends only on the
relative input bank and its original keys. -/
theorem literalLoadedUseResource_eq_local (p : OriginalUsePads v) (b : UseDecodedRecord)
    (extra : RegisterBasis v (Fintype.card UseBankPacket) → ℂ) (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    let aux := literalUseReplayAux split tr π p b
    let k : RegisterKeys v 6 := nativeUseBoundaryWorkingKeys split tr π p b 0
    P.literalLoadedUseResource node member split tr i π p b extra a =
      encodeRegister v 3 π (k ∘ Fin.castAdd 3) (fun y (_ : Unit) => (magicState (y 0,y 1,y 2) : ℂ))
        (fun j => a (useBankPacketIndex (.inl (j.castAdd 3)))) () *
        (literalLocalUseResourceTail split tr (member node i) i π aux 0 a * extra a) := by
  intro aux k
  unfold literalLoadedUseResource
  dsimp only
  rw [P.literalUseResourceTail_eq_local node member split tr i π aux 0 (P.useBankBasisInput node member i a),
    P.useBankBasisInput_apply node member i a]

/-- The initially prepared honest invocation is independent of its later
raw history. The data basis is the last three working packets and the
unopened states are pulled into the original full-bank resource column. -/
theorem literalUseReplayState_initial_column (p : OriginalUsePads v) (raw : UseBankReports v) (b : UseDecodedRecord)
    (d : Qubits 3) (extra : RegisterBasis v (Fintype.card UseBankPacket) → ℂ) (x : Qubits ambient) :
    let a := (ambientPacketBasis (P.useBankPlace node member i) x).1
    let k : RegisterKeys v 6 := nativeUseBoundaryWorkingKeys split tr π p b 0
    P.literalUseReplayState node member split tr i π p raw b (nativeUseMagicDataColumn d)
      (fun y => extra (ambientPacketBasis (P.useBankPlace node member i) y).1) 0 x =
        (∏ r : Fin 3, cipherBasis v π (k (r.natAdd 3)) (d r) (a (useBankPacketIndex (.inl (r.natAdd 3))))) *
          P.literalLoadedUseResource node member split tr i π p b extra a := by
  intro a k
  let data : RegisterBasis v 6 := (ambientPacketBasis (P.useWorkingPlace node member i 0) x).1
  unfold literalUseReplayState literalLoadedUseResource honestLiteralUseBoundary
  dsimp only
  change encodeRegister v 6 π k (nativeUseMagicDataColumn d) data () * _ = _
  rw [encodeNativeUseMagicDataColumn π k d data]
  have hRead : data = fun r => a (useBankPacketIndex (.inl r)) :=
    funext (P.useWorkingReport_initial node member i x)
  rw [hRead]
  let aux := literalUseReplayAux split tr π p b
  let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
  have h0 : P.literalUseLowerGain node member i gain 0 x = 1 :=
    P.literalUseLowerGain_empty node member i gain 0 (fun _ => Nat.zero_le _) x
  rw [h0,one_mul]
  let y := P.useBankBasisInput node member i a
  have hBank : (ambientPacketBasis (P.useBankPlace node member i) x).1 =
      (ambientPacketBasis (P.useBankPlace node member i) y).1 :=
    (congrArg Prod.fst (P.useBankBasisInput_apply node member i a)).symm
  rw [P.literalUseResourceTail_of_bank_eq node member split tr i π aux 0 hBank]
  dsimp only [Function.comp_apply]
  ac_rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
