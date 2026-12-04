import Theorems.Lem_QSampVerif_CCZNativeOriginalLoadedInitialPad
import Theorems.Lem_QSampVerif_CCZNativeOriginalResourceInputPad
import Theorems.Lem_QSampVerif_CCZNativeTreePreparedGadgets
import Theorems.Lem_QSampVerif_CCZNativeUseRelativeRoster
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLoadedResourceKeys

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection GardenHose Distillation PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private noncomputable def loadedOriginalAuxWord (x : Qubits ambient) (i : Fin 14) :
    TargetCCZAuxPacket → Report v :=
  fun j => (P.fullNodeBankBasis node member x).1 (.inl (i,targetCCZLocalBank.symm (.inr j)))

private theorem loadedOriginalAuxWord_physical (x : Qubits ambient) (i : Fin 14) (j : TargetCCZAuxPacket) :
    P.loadedOriginalAuxWord node member x i j = P.auxPacketBasis node x (nodeUseAuxAddress i j) := by
  funext u
  unfold loadedOriginalAuxWord
  rw [P.fullNodeBankBasis_at]
  rcases j with ⟨h,s⟩ | (⟨g,r⟩ | ⟨g,s⟩) <;> rfl

private theorem originalUsePads_relative_loaded
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : RegisterKeys v 6) :
    targetCCZOriginalUsePads tr selected (Sum.elim keys (K ∘ nodeUseAuxAddress i)) =
      nodeUseOriginalPads tr selected i K keys := by
  apply Prod.ext
  · funext p
    rcases p with r | (g | ⟨g,j⟩) <;> rfl
  · rfl

private theorem loadedOriginalControlledWord (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (bank : TargetCCZAuxPacket → Report v) (g : Fin 3) :
    let E := targetCCZLoadedAuxEquiv v split tr selected
    let z := targetCCZLoadedAuxByGate v split tr (E bank).1
    controlledResourceReindex split tr (z.2 g).1 (z.2 g).2 =
      Sum.elim (fun e : GadgetMemberEndpoint 2 => bank (.gadget g ((selected g,e.1),e.2)))
        (fun j : Fin 2 => bank (.lower g j)) := by
  intro E z
  funext j
  rcases j with e | j
  · have h := targetCCZLoadedAuxEquiv_symm_gadget v split tr selected (E bank) g (selected g) e
    dsimp only at h
    rw [E.symm_apply_apply,if_pos rfl] at h
    exact h.symm
  · have h := targetCCZLoadedAuxEquiv_symm_lower v split tr selected (E bank) g j
    dsimp only at h
    rw [E.symm_apply_apply] at h
    exact h.symm

private noncomputable def controlledCipherFromReindexed {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool)
    (k : GadgetMemberEndpoint 2 ⊕ Fin 2 → Pad (Positions v))
    (u : GadgetMemberEndpoint 2 ⊕ Fin 2 → Report v) : ℂ :=
  wordGadgetMemberPad (nativeGadgetMemberBasis π (fun e => (k (.inl e)).x))
    (nativeGadgetMemberBasis π (fun e => (k (.inl e)).z)) (gadgetMemberPhysicalAmplitudes c false ∘ memberTerminalCnot 0 1)
    (nativeGadgetMemberBasis π (u ∘ Sum.inl)) *
    indexedCipherColumn π (k ∘ Sum.inr) (fun w => cnotLowerTrack ((bitsEquiv 2).symm w)) (u ∘ Sum.inr)

private theorem controlledCipherFromReindexed_columns {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool)
    (k : GadgetMemberEndpoint 2 → Pad (Positions v)) (z : Fin 2 → Pad (Positions v))
    (u : GadgetMemberEndpoint 2 → Report v) (b : Fin 2 → Report v) :
    controlledCipherFromReindexed π c (Sum.elim k z) (Sum.elim u b) =
      indexedCipherColumn π k (decoratedRoutedMember c 0 1) u * ∏ j, cipherBasis v π (z j) false (b j) := by
  simp only [controlledCipherFromReindexed,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  rw [indexedCipherColumn_decoratedRoutedMember c 0 1 (by decide),indexed_lowerZeros]
  rfl

/-- The loaded selected controlled group is exactly the originally
decorated member on the actual native packet wires, together with its
two independently prepared original lower zero packets. -/
theorem originalNodeLoadedControlledResource_placed
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (order : Fin 14 → Fin 3 → Bool)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i))
    (i : Fin 14) (g : Fin 3) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)
    let tail := (z.1 i).2
    let bank := targetCCZLoadedAuxByGate v split tr tail
    let p := originalNodeUsePads node member tr K child i
    nativeUseOriginalCipherResource v split tr π p (b i) (.controlled g) (bank.2 g) =
      P.placedDecoratedMember node π K i g (member node i g) (order i g) x *
        P.placedLowerZeroPackets node π K i g x := by
  intro z tail bank p
  let selected := member node i
  let a := P.loadedOriginalAuxWord node member x i
  let E := targetCCZLoadedAuxEquiv v split tr selected
  have hTail : tail = (E a).1 := P.originalNodeLoadedInputBasis_aux node member split tr x i
  let key := Sum.elim (originalNodeUseInput K child i) (K ∘ nodeUseAuxAddress i)
  have hp : targetCCZOriginalUsePads tr selected key = p :=
    originalUsePads_relative_loaded tr selected i K (originalNodeUseInput K child i)
  have hPads := targetCCZLoadedControlledResourceKeys split tr π selected key (b i) g
  dsimp only at hPads
  rw [hp] at hPads
  have hWords := loadedOriginalControlledWord split tr selected a g
  dsimp only at hWords
  have hBank : bank = targetCCZLoadedAuxByGate v split tr (E a).1 :=
    congrArg (targetCCZLoadedAuxByGate v split tr) hTail
  have hRoute : xor (selected g) (order i g) = useDecodedBit (b i).2.2 g := by
    have h := congrFun (hMember i) g
    change selected g = xor (useDecodedBit (b i).2.2 g) (order i g) at h
    rw [h]
    cases useDecodedBit (b i).2.2 g <;> cases order i g <;> rfl
  let k (e : GadgetMemberEndpoint 2) := K (CCZNodeAuxPacket.gadget i g ((selected g,e.1),e.2))
  let u (e : GadgetMemberEndpoint 2) := P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((selected g,e.1),e.2))
  let k' (j : Fin 2) := K (CCZNodeAuxPacket.lower i g j)
  let u' (j : Fin 2) := P.auxPacketBasis node x (CCZNodeAuxPacket.lower i g j)
  have hSelected (e : GadgetMemberEndpoint 2) :
     a (.gadget g ((selected g,e.1),e.2)) = u e :=
    P.loadedOriginalAuxWord_physical node member x i _
  have hZero (j : Fin 2) : a (.lower g j) = u' j := P.loadedOriginalAuxWord_physical node member x i _
  let c := useDecodedBit (b i).2.2 g
  let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 g)
    (originalNativeUseKeys p) (![0,0,1] g) (![1,2,2] g)
  let out j := originalNativeUseKeys p (useControlledEndpoint g j)
  let words := controlledResourceReindex split tr (bank.2 g).1 (bank.2 g).2
  let pads := controlledResourceReindex split tr (packetData q.1 q.2 ∘ Subtype.val) out
  have hU : words = Sum.elim u u' := by
    unfold words
    rw [hBank,hWords]
    exact funext fun e => Sum.rec (fun t => hSelected t) (fun j => hZero j) e
  have hK : pads = Sum.elim k k' := hPads
  have hF : nativeUseOriginalCipherResource v split tr π p (b i) (.controlled g) (bank.2 g) =
      controlledCipherFromReindexed π c pads words :=
    controlledResourceCipher_selected_member split tr π q.1 q.2 out c (bank.2 g).1 (bank.2 g).2
  have hEnd : indexedCipherColumn π k (decoratedRoutedMember c 0 1) u * ∏ j, cipherBasis v π (k' j) false (u' j) =
      P.placedDecoratedMember node π K i g (member node i g) (order i g) x * P.placedLowerZeroPackets node π K i g x := by
    unfold placedDecoratedMember placedLowerZeroPackets
    exact congrArg (fun t => indexedCipherColumn π k (decoratedRoutedMember t 0 1) u *
      ∏ j, cipherBasis v π (k' j) false (u' j)) hRoute.symm
  exact hF.trans ((congrArg₂ (controlledCipherFromReindexed π c) hK hU).trans
    ((controlledCipherFromReindexed_columns π c k k' u u').trans hEnd))

/-- The originally supplied H group at the native entry chart is the
actual pair of independently authenticated original root columns. -/
theorem originalNodeLoadedHadamardResource_placed
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (h : Fin 4) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)
    let tail := (z.1 i).2
    let bank := targetCCZLoadedAuxByGate v split tr tail
    let p := originalNodeUsePads node member tr K child i
    nativeUseOriginalCipherResource v split tr π p (b i) (.hadamard h) (bank.1 h) =
      encryptedHadamardResource v π (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1)) := by
  intro z tail bank p
  let selected := member node i
  let a := P.loadedOriginalAuxWord node member x i
  let E := targetCCZLoadedAuxEquiv v split tr selected
  have hTail : tail = (E a).1 := P.originalNodeLoadedInputBasis_aux node member split tr x i
  have hBank : bank = targetCCZLoadedAuxByGate v split tr (E a).1 :=
    congrArg (targetCCZLoadedAuxByGate v split tr) hTail
  have hAt (s : Fin 2) : ![(bank.1 h).1,(bank.1 h).2] s = P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h s) := by
    have w := targetCCZLoadedAuxEquiv_symm_hadamard v split tr selected (E a) h s
    dsimp only at w
    rw [E.symm_apply_apply,← hBank] at w
    exact w.symm.trans (P.loadedOriginalAuxWord_physical node member x i (.hadamard h s))
  have hk0 : (originalNativeUseAux p).1 h = K (CCZNodeAuxPacket.useH i h 0) := by
    unfold p originalNodeUsePads nodeUseOriginalPads
    simp [originalNativeUseAux]
  have hk1 : originalNativeUseKeys p (useHadamardEndpoint h) = K (CCZNodeAuxPacket.useH i h 1) := by
    unfold p originalNodeUsePads nodeUseOriginalPads
    simp [originalNativeUseKeys,useHadamardEndpoint]
  rw [nativeUseOriginalCipherResource.eq_1]
  rw [hk0,hk1]
  exact congrArg₂ _ (hAt 0) (hAt 1)

private theorem originalCipherResourceTail_byGate
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) (tail : NativeUseResourceTail v split tr 0 10) :
    let bank := targetCCZLoadedAuxByGate v split tr tail
    let f := nativeUseOriginalCipherResource v split tr π p b
    nativeUseOriginalCipherResourceTail v split tr π p b 0 10 tail =
      (∏ h : Fin 4, f (.hadamard h) (bank.1 h)) * ∏ g : Fin 3, f (.controlled g) (bank.2 g) := by
  intro T f
  let h (j : Fin 4) := f (.hadamard j) (T.1 j)
  let c (j : Fin 3) := f (.controlled j) (T.2 j)
  rcases tail with ⟨h₀,u₀,h₁,c₀,h₂,u₁,c₁,u₂,c₂,h₃,u₃⟩
  have hu₀ : nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup 1) u₀ = 1 := rfl
  have hu₁ : nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup 5) u₁ = 1 := rfl
  have hu₂ : nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup 7) u₂ = 1 := rfl
  change _ = (∏ h' : Fin 4, h h') * ∏ g : Fin 3, c g
  simp only [nativeUseOriginalCipherResourceTail,Nat.reduceAdd,hu₀,hu₁,hu₂,Fin.prod_univ_four,
    Fin.prod_univ_three,one_mul,mul_one]
  change h 0 * (h 1 * (c 0 * (h 2 * (c 1 * (c 2 * h 3))))) = _
  ac_rfl

/-- The exact loaded original ten-cut resource bank is the product of
the actual four H pairs, the three disclosed decorated members and
their original lower zero packets. -/
theorem originalNodeLoadedResourceTail_placed
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (order : Fin 14 → Fin 3 → Bool)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i))
    (i : Fin 14) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)
    let p := originalNodeUsePads node member tr K child i
    nativeUseOriginalCipherResourceTail v split tr π p (b i) 0 10 (z.1 i).2 =
      (∏ h : Fin 4, encryptedHadamardResource v π (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1))) *
      ∏ g : Fin 3, P.placedDecoratedMember node π K i g (member node i g) (order i g) x *
        P.placedLowerZeroPackets node π K i g x := by
  intro z p
  exact (originalCipherResourceTail_byGate split tr π p (b i) (z.1 i).2).trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun h _ => P.originalNodeLoadedHadamardResource_placed node member split tr π K child b i h x)
    (Finset.prod_congr rfl fun g _ => P.originalNodeLoadedControlledResource_placed node member split tr π K child b order hMember i g x))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
