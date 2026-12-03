import Theorems.Lem_QSampVerif_CCZNativeUsePlacedReplay
import Theorems.Lem_QSampVerif_CCZNativeOriginalUseMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalUseReadout

set_option autoImplicit false
set_option maxRecDepth 12400
set_option maxHeartbeats 5300000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection NativeCCZKeyState
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem nodeUseOriginalPads_relative (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : RegisterKeys v 6)
    (f : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (h : f = Sum.elim keys (K ∘ nodeUseAuxAddress i)) :
    targetCCZOriginalUsePads tracks selected f = nodeUseOriginalPads tracks selected i K keys := by
  subst f
  apply Prod.ext
  · funext p
    rcases p with r | (g | ⟨g,j⟩) <;> rfl
  · rfl

/-- The strict physical reports of an original Section 10 invocation
are accepted by the literal original controller. The analytic keys
are at their genuine working addresses at every cut. -/
theorem literalUseReplay_honest {reports nodes : ℕ}
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 3 → Bool)
    (hOrder : ∀ g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order g)
    (raw : UseBankReports v) (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (keys : RegisterKeys v 6) (decoded : UseDecodedRecord) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hInput : ∀ r, P.liveTreePad hDigits seed (node.useInputPacket fixed i r) = keys r)
    (hFresh : ∀ p : TargetCCZAuxPacket, P.liveTreePad hDigits seed (.inr (node,nodeUseAuxAddress i p)) =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits)
    (hCells : ∀ g : Fin 3, seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = fixed u)
    (hDecode : OriginalUseDecoded split tracks π i order (fun p => P.originalPacketPad (.inr (node,p)) hDigits) keys raw decoded) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let c := useDecodedBit decoded.2.2
    let selected (g : Fin 3) := xor (c g) (order g)
    let pack := nodeUseOriginalPads tracks selected i K keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let address (p : Fin 6 ⊕ TargetCCZAuxPacket) := node.resolveUseAddress fixed i (nodeUseRelativeRole i p)
    let cell (g : Fin 3) := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g
    ∃ S : Fin 11 → NativeCCZKeyState v,
      S 0 = seed ∧
      (∀ s : Fin 10, P.roundAdvance split tracks node first π orders hDigits (useNodeRound i s) (pad s) (S s.castSucc) =
        some (S s.succ)) ∧
      (∀ j, (S j).Valid ambient nodes) ∧
      (∀ j (r : Fin (nativeUseWorkingCount j)), P.liveTreePad hDigits (S j)
        (address (targetCCZLocalBank (useBankWorkingRole selected j r))) =
          targetCCZAlignedBoundaryKeys split tracks π decoded (originalNativeUseKeys pack) j (useWire (Fin.ofNat 6 r.val))) ∧
      (∀ j g, ((![1,5,7] : Fin 3 → Fin 10) g).val < j.val → (S j).controls[cell g]? = some [c g,selected g]) ∧
      (∀ j p, (∀ w, p ≠ address w) → P.liveTreePad hDigits (S j) p = P.liveTreePad hDigits seed p) ∧
      (∀ j a, (∀ g, a ≠ cell g) → (S j).controls[a]? = seed.controls[a]?) := by
  intro K c selected pack pad address cell
  obtain ⟨R,G,origin,hG,hOriginal⟩ := P.relativeUseGeometry_exists node fixed i hDigits keys
  let init := targetCCZInitialKeyState G.incomingPlace keys
  let branch (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
  have hSource : targetCCZBankKey G origin init = Sum.elim keys (K ∘ nodeUseAuxAddress i) := by
    funext p
    rw [targetCCZBankKey_initial]
    rcases p with r | p
    · rfl
    · exact hOriginal (.inr p)
  have hp : targetCCZOriginalUsePads tracks selected (targetCCZBankKey G origin init) = pack :=
    nodeUseOriginalPads_relative tracks selected i K keys _ hSource
  have hDecode' : decodeNativeUse split tracks π
      (originalNativeUseAux (targetCCZOriginalUsePads tracks selected (targetCCZBankKey G origin init)))
      (originalNativeUseKeys (targetCCZOriginalUsePads tracks selected (targetCCZBankKey G origin init)))
      (useBankRawRecord raw) = some decoded := by
    rw [hp]
    exact hDecode
  obtain ⟨T,hRuns,hWork,hCtrl⟩ :=
    targetCCZHonestReplay_aligned G origin split tracks π order keys raw hCount decoded hDecode'
  let advance (s : Option (NativeCCZKeyState v)) (j : ℕ) :=
    s.bind (targetCCZNativeAdvance G origin split tracks π order j (branch j))
  have hRun (j : Fin 11) : (List.range j.val).foldl advance (some init) = some (T j) := hRuns j
  have hTValid (j : Fin 11) : (T j).Valid ambient 1 :=
    (targetCCZReplay_futureKeys G origin split tracks π order branch keys j.val (T j) (hRun j)).1
  have hStep (s : Fin 10) : targetCCZNativeAdvance G origin split tracks π order s.val (pad s) (T s.castSucc) =
      some (T s.succ) := by
    have h := hRun s.succ
    rw [Fin.val_succ,List.range_succ,List.foldl_append,show
      (List.range s.val).foldl advance (some init) = some (T s.castSucc) from hRun s.castSucc] at h
    change targetCCZNativeAdvance G origin split tracks π order s.val (branch s.val) (T s.castSucc) = _ at h
    simpa only [branch,dif_pos s.isLt] using h
  have hInit : T 0 = init := (Option.some.inj (hRun 0)).symm
  have hInitPad : RelativeNativeUsePads G origin seed (T 0) := by
    rw [hInit,P.relativeNativeUsePads_iff G origin node fixed i hDigits hG hOriginal, hSource]
    rintro (r | p)
    · exact hInput r
    · exact hFresh p
  have hInitCtrl (g : Fin 3) : seed.controls[cell g]? = (T 0).controls[g.val]? := by
    rw [hCells,hInit]
    change some [] = (List.replicate (42*1) ([] : Str))[g.val]?
    simp only [List.getElem?_replicate,if_pos (g.isLt.trans (by decide : 3 < 42*1))]
  obtain ⟨S,hSeed,hS,hSV,hSP,hSC,hOut,hOther⟩ := P.literalUseReplay_of_relative G origin node fixed i first hNode hG
    hDigits hOriginal split tracks π orders order hOrder pad seed hValid T hTValid hInitPad hInitCtrl hEarlier hStep
  refine ⟨S,hSeed,hS,hSV,?_,fun j g h => (hSC j g).trans (hCtrl j g h),?_,hOther⟩
  · intro j r
    have h := (P.relativeNativeUsePads_iff G origin node fixed i hDigits hG hOriginal _ _).mp (hSP j)
      (targetCCZLocalBank (useBankWorkingRole selected j r))
    change P.liveTreePad hDigits (S j) (address (targetCCZLocalBank (useBankWorkingRole selected j r))) =
      targetCCZNativeWorkingKeys G origin (T j) selected j r at h
    refine h.trans ?_
    have hW := hWork j r
    change targetCCZNativeWorkingKeys G origin (T j) selected j r =
      targetCCZAlignedBoundaryKeys split tracks π decoded
        (originalNativeUseKeys (targetCCZOriginalUsePads tracks selected (targetCCZBankKey G origin init))) j _ at hW
    rwa [hp] at hW
  · intro j p hAway
    let slot : Fin ambient := P.place (p,⟨0,by positivity⟩)
    have hOut' : slot.val ∉ Set.range (relativeSlot G) := by
      rintro ⟨w,hw⟩
      apply hAway w
      change (G.place (w,⟨0,by positivity⟩)).val = slot.val at hw
      rw [hG,P.relativeUseGeometryPlace_apply] at hw
      exact (congrArg Prod.fst (P.place.injective (Fin.ext hw))).symm
    unfold liveTreePad
    rw [hOut j slot.val hOut' slot.isLt]

/-- The original adaptive padded circuit prefix and the fixed member
branch have identical amplitudes for every initial physical core. -/
theorem literalUseSharedPrefix {gates reports : ℕ}
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : UseBankReports v) (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (S : Fin 11 → NativeCCZKeyState v) (ψ : QState ambient)
    (hGates : ∀ s : Fin 10, (P.roundEval split tracks node (cczStateMembers first (S s.castSucc).verifierState)
      (useNodeRound i s)).circ.flatten.length ≤ gates)
    (hInputs : ∀ (s : Fin 10) r,
      node.useInputPacket (cczStateMembers first (S s.castSucc).verifierState) i r = node.useInputPacket fixed i r)
    (hMembers : ∀ (s : Fin 10) g, (cczUseControlCut g).val ≤ s.val →
      cczStateMembers first (S s.castSucc).verifierState node i g = fixed node i g) (j : Fin 11) :
    let record (s : Fin 10) : NativeEvalProgram.SharedEvalRecord ambient gates reports :=
      let m := cczStateMembers first (S s.castSucc).verifierState
      let E := P.roundEval split tracks node m (useNodeRound i s)
      let hWidth : E.N = ambient := P.roundEval_wires split tracks node m (useNodeRound i s)
      ⟨E,hWidth.le,hGates s,paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s))⟩
    ((List.ofFn record).take j.val).foldl NativeEvalProgram.sharedEvalCoreStep ψ =
      nativeLocalUsePrefix split tracks (fixed node i) i raw (P.useBankPlace node fixed i) ψ j := by
  intro record
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [Fin.val_castSucc] at ih
    have hj : j.val < (List.ofFn record).length := by simpa only [List.length_ofFn] using j.isLt
    rw [Fin.val_succ,List.take_succ_eq_append_getElem hj,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.getElem_ofFn,ih]
    exact P.useRoundSharedReadout node (cczStateMembers first (S j.castSucc).verifierState) fixed split tracks i j
      (hInputs j) (hMembers j) raw (hCount j) _ (hGates j)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
