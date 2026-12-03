import Theorems.Lem_QSampVerif_CCZNativeUseWorking
import Theorems.Lem_QSampVerif_CCZNativeHonestFirstUse

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The mandatory Hadamard rounds after the first injection prelude. -/
def nativeUseLaterHCut (g : Fin 3) : Fin 10 := ![2,4,9] g

def nativeUseLaterHSite (g : Fin 3) : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) :=
  ⟨(![1,1,2] : Fin 3 → ℕ) g,by fin_cases g <;> decide⟩

def nativeUseLaterHNext (g : Fin 3) : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) ≃
    Fin (nativeUseWorkingCount (nativeUseLaterHCut g).succ) :=
  finCongr (by fin_cases g <;> rfl)

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (g : Fin 3)

/-- At each later H, both endpoints of its original allocated pair are
still outside the current working register. -/
theorem useWorkingBank_ne_laterH (r : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc)) (s : Fin 2) :
    node.useWorkingBank member i (nativeUseLaterHCut g).castSucc r ≠ .inr (node,CCZNodeAuxPacket.useH i g.succ s) := by
  intro h
  have he : (i,useBankWorkingRole (member node i) (nativeUseLaterHCut g).castSucc r) =
      ((i,Sum.inr (Sum.inl (g.succ,s))) : Fin 14 × UseBankPacket) := node.useBankPacket_injective member h
  have hr := congrArg Prod.snd he
  fin_cases g
  · change Fin 5 at r
    fin_cases r <;> cases hr
  · change Fin 5 at r
    fin_cases r <;> cases hr
  · change Fin 3 at r
    fin_cases r <;> cases hr

theorem useWorkingBank_laterH_next (r : Fin (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc)) :
    node.useWorkingBank member i (nativeUseLaterHCut g).succ (nativeUseLaterHNext g r) =
      if r = nativeUseLaterHSite g then .inr (node,CCZNodeAuxPacket.useH i g.succ 1)
      else node.useWorkingBank member i (nativeUseLaterHCut g).castSucc r := by
  fin_cases g
  · change Fin 5 at r
    fin_cases r <;> rfl
  · change Fin 5 at r
    fin_cases r <;> rfl
  · change Fin 3 at r
    fin_cases r <;> rfl

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (g : Fin 3)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- Actual live working data and the independent later Bell resource. -/
noncomputable def laterUseHPlacement : NativeHadamardPlacement v (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) ambient where
  working := P.useWorkingPlace node member i (nativeUseLaterHCut g).castSucc
  resource := P.originalUseHadamardPairPlace node member i g.succ
  site := nativeUseLaterHSite g
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨j,w⟩,h⟩ ⟨⟨s,k⟩,hr⟩
    exact node.useWorkingBank_ne_laterH member i g j s (congrArg Prod.fst (P.place.injective (h.trans hr.symm)))

private theorem laterUseH_output (x : Qubits ambient) :
    (P.laterUseHPlacement node member i g).outputReport x =
      (ambientPacketBasis (P.useWorkingPlace node member i (nativeUseLaterHCut g).succ) x).1 ∘ nativeUseLaterHNext g := by
  let H := P.laterUseHPlacement node member i g
  funext r p
  change Function.update (ambientPacketBasis H.working x).1 (nativeUseLaterHSite g)
      ((ambientPacketBasis H.resource x).1 1) r p = _
  rw [Function.comp_apply,ambientPacketBasis_used]
  have h := node.useWorkingBank_laterH_next member i g r
  by_cases hr : r = nativeUseLaterHSite g
  · rw [hr,Function.update_self,ambientPacketBasis_used]
    rw [if_pos hr] at h
    change packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.useH i g.succ 1),finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (nativeUseLaterHCut g).succ
        (nativeUseLaterHNext g (nativeUseLaterHSite g)),finProdFinEquiv p)))
    rw [← hr,h]
  · rw [Function.update_of_ne hr,ambientPacketBasis_used]
    rw [if_neg hr] at h
    change packetBit (x (P.place (node.useWorkingBank member i (nativeUseLaterHCut g).castSucc r,finProdFinEquiv p))) =
      packetBit (x (P.place (node.useWorkingBank member i (nativeUseLaterHCut g).succ (nativeUseLaterHNext g r),finProdFinEquiv p)))
    rw [h]

private theorem laterUseH_eval :
    packetCliffordEval (cczUseReadGateWord (nativeUseLaterHCut g)) (cczUseReadWord (nativeUseLaterHCut g))
      (P.useReadPlace node member split tracks i (nativeUseLaterHCut g)) =
        nativeBellReadEval (pairs := 1) (P.laterUseHPlacement node member i g).bell := by
  fin_cases g <;>
    first | rfl | (
      congr 1
      apply Function.Embedding.ext
      rintro ⟨r,j⟩
      fin_cases r
      · first | rfl | (
          apply congrArg (fun p : CCZTreePacket depth => P.place (p,j))
          symm
          exact node.useWorkingBank_eq_active member i _ _)
      · change P.place (.inr (node,(if member node 0 0 then _ else _)),j) = _
        split <;> rfl)

/-- Each of the three later physical H groups performs the chronological
logical H, with zero amplitude on strict rejection and the exact original
recipient pad on the actual next working register otherwise. -/
theorem laterUseHCommand_honestFactor {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v))
    (keys : RegisterKeys v (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (nativeUseLaterHCut g).castSucc) → Ref → ℂ)
    (hMemory : ∀ y, memory ((P.laterUseHPlacement node member i g).untouchedBase
      (ambientPacketBasis (P.laterUseHPlacement node member i g).bell y).2) = memory y) (x : Qubits ambient) :
    let s := nativeUseLaterHCut g
    let H := P.laterUseHPlacement node member i g
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
    let w := HonestSourceEval.evalReport E (2*(3*7^v)) x
    let raw : BellRecord v := (nativeRawPacket w (0 : Fin 2),nativeRawPacket w (1 : Fin 2))
    let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ nativeUseLaterHNext g
    runLayered E.circ (fun y => encodeRegister v _ π keys ψ (ambientPacketBasis H.working y).1 (memory y) *
      encryptedHadamardResource v π first second ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)) x =
    match decodeBell v π (keys H.site) first raw with
    | none => 0
    | some b => authenticatedHadamardCoeff v π (keys H.site) first second raw b *
        encodeRegister v _ π (Function.update keys H.site (absorbLogicalFrame π second b.1 b.2))
          (logicalHadamardAt H.site ψ) a (memory x) := by
  intro s H E w raw a
  let F := nativeBellReadEval (pairs := 1) H.bell
  have he : E = F := P.laterUseH_eval node member i g split tracks
  have hCircuit : (E.circ : Layered ambient) = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr (ambient := ambient)
      (show E.N = ambient from rfl) (show F.N = ambient from rfl) he)
  have hRaw : raw = ((ambientPacketBasis H.bell x).1 0,(ambientPacketBasis H.bell x).1 1) := by
    have hReport : HonestSourceEval.evalReport E (2*(3*7^v)) x = HonestSourceEval.evalReport F (2*(3*7^v)) x :=
      EvalCircuit.evalReport_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he _ x
    have h := congrFun (nativeBellReadEval_rawPairs H.bell x) (0 : Fin 1)
    change raw = _
    change nativeBellRawPair (HonestSourceEval.evalReport E (2*(3*7^v)) x) (0 : Fin 1) = _
    rw [hReport]
    exact h
  have hA : a = H.outputReport x := (P.laterUseH_output node member i g x).symm
  change @runLayered ambient (E.circ : Layered ambient) _ x = _
  rw [hCircuit,hRaw,hA]
  exact (H.run_honestPhysical memory π first second (encodeRegister v _ π keys ψ) hMemory x).trans
    (physicalHadamardAt_factor v _ π keys H.site first second _ ψ _ _)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
