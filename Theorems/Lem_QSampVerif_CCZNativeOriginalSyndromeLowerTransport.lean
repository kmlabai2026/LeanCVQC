import Theorems.Lem_QSampVerif_CCZNativeOriginalLowerPadAverage
import Theorems.Lem_QSampVerif_CCZNativeLocalRecordChart
import Theorems.Lem_QSampVerif_CCZNativePlacedNodeFresh

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- If two product charts have the same first coordinate and agreement
in one second coordinate implies agreement in the other, then the
second coordinates determine one another. -/
theorem productCharts_second_eq_iff {A B C D : Type*} [Nonempty B]
    (E : A ≃ B × C) (e : A ≃ B × D)
    (h₁ : ∀ a, (E a).1 = (e a).1)
    (h₂ : ∀ a b, (E a).2 = (E b).2 → (e a).2 = (e b).2)
    (a b : A) : (E a).2 = (E b).2 ↔ (e a).2 = (e b).2 := by
  constructor
  · exact h₂ a b
  · intro h
    let z : B := Classical.choice inferInstance
    let a' := E.symm (z,(E a).2)
    let b' := E.symm (z,(E b).2)
    have ha : E a' = (z,(E a).2) := E.apply_symm_apply _
    have hb : E b' = (z,(E b).2) := E.apply_symm_apply _
    have ha₂ := congrArg (Prod.snd : B × C → C) ha
    have hb₂ := congrArg (Prod.snd : B × C → C) hb
    have h₃ : (e a').1 = (e b').1 := by rw [← h₁ a',← h₁ b',ha,hb]
    have h₄ : (e a').2 = (e b').2 := by
      rw [h₂ a' a ha₂,h₂ b' b hb₂,h]
    have he : a' = b' := e.injective (Prod.ext h₃ h₄)
    exact ha₂.symm.trans ((congrArg (Prod.snd ∘ E) he).trans hb₂)

private theorem originalUseRaw_ne_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i j : Fin 14) (s : Fin 10) (r : Fin (cczUseReadWord s).length) (g : Fin 3) (t : Fin 2) :
    node.useBankPacket member i (nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get r)) ≠
      originalUseLowerPacket node member (j,finProdFinEquiv (g,t)) := by
  intro h
  unfold originalUseLowerPacket at h
  rw [Equiv.symm_apply_apply] at h
  have e := node.useBankPacket_injective member (a₁ := (i,_)) (a₂ := (j,_)) h
  have hij : i = j := congrArg Prod.fst e
  subst j
  have hs := congrArg Prod.snd e
  have hs' : localUseRecordIndex split tr (member node i) i (.inl ⟨s,r⟩) =
      localUseRecordIndex split tr (member node i) i (.inr (g,t)) := congrArg useBankPacketIndex hs
  cases (localUseRecordIndex split tr (member node i) i).injective hs'

private theorem originalUseInactive_ne_lower
    (i j : Fin 14) (g h : Fin 3) (e : GadgetMemberEndpoint 2) (t : Fin 2) :
    node.useBankPacket member i (terminalInactiveSlot (member node i) (g,e)) ≠
      originalUseLowerPacket node member (j,finProdFinEquiv (h,t)) := by
  intro eq
  unfold originalUseLowerPacket at eq
  rw [Equiv.symm_apply_apply] at eq
  have r := node.useBankPacket_injective member (a₁ := (i,_)) (a₂ := (j,_)) eq
  have hij : i = j := congrArg Prod.fst r
  subst j
  have p := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd r)))
  have hg : g = h := congrArg Prod.fst p
  subst h
  have hp : (!(member node i g)) = member node i g :=
    congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.1) p
  cases hs : member node i g <;> simp [hs] at hp

private theorem originalNodeSyndromeFiber_outsideLower
    (r s : P.Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member r).2 = (P.originalUseSyndromeReferenceBasis node member s).2)
    (a : Fin ambient)
    (ha : ∀ p : Fin (14*6) × Fin (3*7^v), a ≠ (P.originalUseLowerPlace node member p).val) :
    P.syndromeFiberBase node member r a = P.syndromeFiberBase node member s a := by
  let U := P.syndromePlace node member
  let T := ambientPacketBasis U
  let x := P.syndromeFiberBase node member r
  let y := P.syndromeFiberBase node member s
  have hx : T x = (0,r) := T.apply_symm_apply _
  have hy : T y = (0,s) := T.apply_symm_apply _
  by_cases hU : a ∈ Set.range U
  · obtain ⟨⟨j,k⟩,rfl⟩ := hU
    obtain ⟨p,rfl⟩ := (finProdFinEquiv : Positions v ≃ Fin (3*7^v)).surjective k
    have bitInjective : Function.Injective packetBit := by
      intro a b ha
      cases a <;> cases b <;> simp_all [packetBit]
    apply bitInjective
    rw [← ambientPacketBasis_used U x,← ambientPacketBasis_used U y]
    exact congrFun (congrFun ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm) j) p
  · let d : {u // u ∉ Set.range U} := ⟨a,hU⟩
    have hd : d ∉ Set.range (P.originalUseLowerPlace node member) := by
      rintro ⟨p,hp⟩
      exact ha p (congrArg Subtype.val hp.symm)
    have hEq := congrFun h ⟨d,hd⟩
    change r d = s d at hEq
    exact (ambientPacketBasis_unused U x d).symm.trans
      ((congrFun (congrArg Prod.snd hx) d).trans
       (hEq.trans ((congrFun (congrArg Prod.snd hy) d).symm.trans (ambientPacketBasis_unused U y d))))

/-- Altering the original lower words preserves the unopened resources
and the actual earlier use report table on the syndrome complement. -/
theorem originalNodeCompressedSyndromeResidualBasis_second
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (r s : P.Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member r).2 = (P.originalUseSyndromeReferenceBasis node member s).2) :
    (P.originalNodeCompressedSyndromeResidualBasis node member split tr r).2 =
      (P.originalNodeCompressedSyndromeResidualBasis node member split tr s).2 := by
  let x := P.syndromeFiberBase node member r
  let y := P.syndromeFiberBase node member s
  let E := P.originalNodeUseTerminalBasis node member split tr
  let eqOutside := P.originalNodeSyndromeFiber_outsideLower node member r s h
  let full := P.fullBankPlace node member
  let inside (p : Fin (14*6) × Fin (3*7^v)) :=
    let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
    let d : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
    P.place (node.useBankPacket member a.1 (useBankLowerSlot (member node a.1) d.1 d.2),p.2)
  have hIn (p : Fin (14*6) × Fin (3*7^v)) :
      inside p ∈ Set.range full := by
    let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
    let d : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
    exact P.fullNodeBank_mem node member (.inl (a.1,useBankLowerSlot (member node a.1) d.1 d.2)) p.2
  change (P.originalNodeLoadedSpectators node member ((E x).1).2,(E x).2) =
    (P.originalNodeLoadedSpectators node member ((E y).1).2,(E y).2)
  apply Prod.ext
  · apply Prod.ext
    · funext i g t u
      change ((E x).1).2.1 i g t u = ((E y).1).2.1 i g t u
      rw [P.originalNodeUseTerminalBasis_inactive,P.originalNodeUseTerminalBasis_inactive,P.fullNodeBankBasis_at,
        P.fullNodeBankBasis_at]
      apply congrArg packetBit
      apply eqOutside
      rintro p hp
      have e := congrArg Prod.fst (P.place.injective hp)
      let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
      obtain ⟨⟨g',t'⟩,ha⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).surjective a.2
      change node.useBankPacket member i (terminalInactiveSlot (member node i) (g,t)) =
        originalUseLowerPacket node member (a.1,a.2) at e
      rw [← ha] at e
      exact originalUseInactive_ne_lower node member i a.1 g g' t t' e
    · apply Prod.ext
      · funext j u
        change ((E x).1).2.2.1 (.inr (.inr j)) u = ((E y).1).2.2.1 (.inr (.inr j)) u
        rw [P.originalNodeUseTerminalBasis_fresh,P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at,
          P.fullNodeBankBasis_at]
        apply congrArg packetBit
        apply eqOutside
        rintro p hp
        let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
        let z : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
        have e := congrArg Prod.fst (P.place.injective hp)
        exact useBankPacket_ne_postUseFresh node member a.1 (useBankLowerSlot (member node a.1) z.1 z.2)
          (.inr (.inr j)) e.symm
      · funext j
        change ((E x).1).2.2.2 j = ((E y).1).2.2.2 j
        rw [P.originalNodeUseTerminalBasis_outside,P.originalNodeUseTerminalBasis_outside,
          ambientPacketBasis_unused,ambientPacketBasis_unused]
        apply eqOutside
        intro p hp
        exact j.2 (hp.symm ▸ hIn p)
  · funext i j t u
    rw [P.originalNodeUseTerminalBasis_raw,P.originalNodeUseTerminalBasis_raw,
      P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    apply congrArg packetBit
    apply eqOutside
    rintro p hp
    have e := congrArg Prod.fst (P.place.injective hp)
    let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
    obtain ⟨⟨g,s⟩,ha⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).surjective a.2
    change node.useBankPacket member i (nativeLocalUseRole split tr (member node i) i j ((cczUseReadWord j).get t)) =
      originalUseLowerPacket node member (a.1,a.2) at e
    rw [← ha] at e
    exact originalUseRaw_ne_lower node member split tr i a.1 j t g s e

/-- The compressed lower key matrix acts on the original physical
lower packet wires and as the identity on their complete complement. -/
theorem originalNodeCompressedLowerPad_physical
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Lower v) :
    let E := P.originalUseSyndromeReferenceBasis node member
    let L := packetBankPadMatrix π (originalUseRetiredKeyEquiv v p)
    P.originalNodeCompressedLowerPad node member split tr π p =
      (L ⊗ₖ (1 : Matrix (P.OriginalUseSyndromeExternal node member) _ ℂ)).submatrix E E := by
  intro E L
  let C := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  have h₁ (r : P.Ref node member) : (E r).1 = (C r).1 := by
    let x := P.syndromeFiberBase node member r
    let D := ambientPacketBasis (P.syndromePlace node member)
    have h := P.originalNodeCompressedSyndromeBasis_lower node member split tr x
    change (C r).1 = (E (D x).2).1 at h
    rw [show D x = (0,r) from D.apply_symm_apply _] at h
    exact h.symm
  have h₂ (r s : P.Ref node member) : (E r).2 = (E s).2 ↔ (C r).2 = (C s).2 :=
    productCharts_second_eq_iff E C h₁ (P.originalNodeCompressedSyndromeResidualBasis_second node member split tr) r s
  ext r s
  simp only [originalNodeCompressedLowerPad,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,L,originalUseRetiredKeyEquiv_apply]
  change L (C r).1 (C s).1 * (1 : Matrix (P.OriginalNodeSyndromeSpectators node member ×
    (Fin 14 → UseBankReports v)) _ ℂ) (C r).2 (C s).2 =
    L (E r).1 (E s).1 * (1 : Matrix (P.OriginalUseSyndromeExternal node member) _ ℂ) (E r).2 (E s).2
  simp only [← h₁,Matrix.one_apply,← h₂]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
