import Theorems.Lem_QSampVerif_CCZNativeLocalUseBank
import Theorems.Lem_QSampVerif_CCZNativePlacedUseRawRecord
import Theorems.Lem_QSampVerif_CCZNativeProtectedReports

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

abbrev LocalUseRawSlot := Σ s : Fin 10, Fin (cczUseReadWord s).length

abbrev LocalUseRecordSlot := LocalUseRawSlot ⊕ (Fin 3 × Fin 2)

private theorem nativeLocalUseRawRole_time (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (a : LocalUseRawSlot) :
    cczUsePacketReadTime (nativeLocalBankResolve i (nativeLocalUseRole split tracks selected i a.1
      ((cczUseReadWord a.1).get a.2))) = some a.1 := by
  rw [nativeLocalUseRole_resolve,cczUseReadWord_measuredRole]
  exact cczUseMeasuredRole_time split tracks (fun _ => selected) i a.1 _

private theorem nativeLocalUseRawRole_injective (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) :
    Function.Injective (fun a : LocalUseRawSlot => nativeLocalUseRole split tracks selected i a.1
      ((cczUseReadWord a.1).get a.2)) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have hh := congrArg (cczUsePacketReadTime ∘ nativeLocalBankResolve i) h
  change cczUsePacketReadTime (nativeLocalBankResolve i (nativeLocalUseRole split tracks selected i s ((cczUseReadWord s).get a))) =
    cczUsePacketReadTime (nativeLocalBankResolve i (nativeLocalUseRole split tracks selected i t ((cczUseReadWord t).get b))) at hh
  have hStage : s = t := Option.some.inj ((nativeLocalUseRawRole_time split tracks selected i ⟨s,a⟩).symm.trans
    (hh.trans (nativeLocalUseRawRole_time split tracks selected i ⟨t,b⟩)))
  subst t
  have hRole := (nativeLocalUseRole split tracks selected i s).injective h
  rw [cczUseReadWord_measuredRole,cczUseReadWord_measuredRole] at hRole
  have hIndex := (cczUseMeasuredRole s).injective hRole
  exact Sigma.ext rfl (heq_of_eq (Fin.cast_injective _ hIndex))

private theorem useBankLowerSlot_injective (selected : Fin 3 → Bool) :
    Function.Injective (fun p : Fin 3 × Fin 2 => useBankLowerSlot selected p.1 p.2) := by
  rintro ⟨g,r⟩ ⟨h,t⟩ he
  change (Sum.inr (.inr (.inl (g,((selected g,false,true,r),1)))) : UseBankPacket) =
    .inr (.inr (.inl (h,((selected h,false,true,t),1)))) at he
  have he' : ((g,((selected g,false,true,r),1)) : Fin 3 × GadgetEndpoint 2) =
      (h,((selected h,false,true,t),1)) :=
    Sum.inl.inj (Sum.inr.inj (Sum.inr.inj he))
  exact Prod.ext (congrArg (Prod.fst : Fin 3 × GadgetEndpoint 2 → Fin 3) he')
    (congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.2.2.2) he')

/-- The 59 measured packet rows and six lower-output rows all have distinct
original coordinates within a physical native invocation bank. -/
noncomputable def localUseRecordIndex (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) : LocalUseRecordSlot ↪ Fin (Fintype.card UseBankPacket) := by
  let F : LocalUseRecordSlot → UseBankPacket := Sum.elim
    (fun a => nativeLocalUseRole split tracks selected i a.1 ((cczUseReadWord a.1).get a.2))
    (fun p => useBankLowerSlot selected p.1 p.2)
  have hd (a : LocalUseRawSlot) (p : Fin 3 × Fin 2) : F (.inl a) ≠ F (.inr p) := by
    intro h
    have he := congrArg (cczUsePacketReadTime ∘ nativeLocalBankResolve i) h
    have hLower : cczUsePacketReadTime (nativeLocalBankResolve i (F (.inr p))) = none := rfl
    have hRaw : cczUsePacketReadTime (nativeLocalBankResolve i (F (.inl a))) = some a.1 :=
      nativeLocalUseRawRole_time split tracks selected i a
    have hTime : some a.1 = none := hRaw.symm.trans (he.trans hLower)
    cases hTime
  let e : LocalUseRecordSlot ↪ UseBankPacket := ⟨F,by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (nativeLocalUseRawRole_injective split tracks selected i h)
    · exact (hd a b h).elim
    · exact (hd b a h.symm).elim
    · exact congrArg Sum.inr (useBankLowerSlot_injective selected h)⟩
  exact e.trans useBankPacketIndex.toEmbedding

abbrev LocalUseRecordComplement (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) :=
  {a : Fin (Fintype.card UseBankPacket) // a ∉ Set.range (localUseRecordIndex split tracks selected i)}

/-- Complete local output chart with original grouped raw words, lower
tracks, and all other physical basis coordinates retained separately. -/
noncomputable def localUseRecordBasis (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) :
    RegisterBasis v (Fintype.card UseBankPacket) ≃
      (CCZGlobalPreparationLayout.UseBankReports v × (Fin 3 → Fin 2 → Report v)) ×
        (LocalUseRecordComplement split tracks selected i → Report v) :=
  let index := localUseRecordIndex split tracks selected i
  let e : LocalUseRecordSlot ⊕ LocalUseRecordComplement split tracks selected i ≃ Fin (Fintype.card UseBankPacket) :=
    ((Equiv.ofInjective index index.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  let raw : (LocalUseRawSlot → Report v) ≃ CCZGlobalPreparationLayout.UseBankReports v :=
    Equiv.piCurry (α := Fin 10) (β := fun s => Fin (cczUseReadWord s).length) (fun _ _ => Report v)
  let lower : (Fin 3 × Fin 2 → Report v) ≃ (Fin 3 → Fin 2 → Report v) := Equiv.curry _ _ _
  ((Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (((Equiv.sumArrowEquivProdArrow _ _ _).trans (raw.prodCongr lower)).prodCongr (Equiv.refl _))

theorem localUseRecordBasis_lower (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (a : RegisterBasis v (Fintype.card UseBankPacket)) (g : Fin 3) (r : Fin 2) :
    (localUseRecordBasis v split tracks selected i a).1.2 g r = useBankLowerReport selected a g r := rfl

theorem localUseRecordBasis_raw (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (a : RegisterBasis v (Fintype.card UseBankPacket)) (s : Fin 10)
    (r : Fin (cczUseReadWord s).length) :
    (localUseRecordBasis v split tracks selected i a).1.1 s r =
      a (nativeLocalUseWires split tracks selected i s ((cczUseReadWord s).get r)) := rfl

/-- The relative record chart reads the literal evaluator's physical
report word after embedding the local bank into any ambient core. -/
theorem nativeLocalUseEval_record {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (r : Fin (cczUseReadWord s).length) :
    nativeRawPacket (HonestSourceEval.evalReport (nativeLocalUseEval split tracks selected i s place)
      ((cczUseReadWord s).length*(3*7^v)) x) r =
        (localUseRecordBasis v split tracks selected i (ambientPacketBasis place x).1).1.1 s r := by
  let e := nativeLocalUseWires split tracks selected i s
  let q := (e.prodMap (Function.Embedding.refl _)).trans place
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
  change nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = _
  rw [show nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = _ from
    packetCliffordEval_rawPacket q (cczUseReadGateWord s) (cczUseReadWord s) x r,localUseRecordBasis_raw]
  funext p
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  rfl

end QSampVerif.TriorthogonalCCZ
