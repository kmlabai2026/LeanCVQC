import Theorems.Lem_QSampVerif_ProtocolTargetHadamardPauli
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauli
import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory
import Theorems.Lem_QSampVerif_AuthenticatedSelectedTrace

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev TargetPad (v : ℕ) := Report v × Report v

private noncomputable def targetPadFocus {n k : ℕ} (select : Fin k ↪ Fin n) (D F : Type*) :
    ((Fin n → D) × F) ≃ (((Fin k → D) × F) × (OutsideSelection select → D)) where
  toFun p := (((selectedRegister select D p.1).1,p.2),(selectedRegister select D p.1).2)
  invFun p := ((selectedRegister select D).symm (p.1.1,p.2),p.1.2)
  left_inv p := by simp only [Prod.eta,Equiv.symm_apply_apply]
  right_inv p := by simp only [Equiv.apply_symm_apply,Prod.eta]

/-- Lift a local pad equivalence to the whole original live register.
All outside packet pads keep their original indices. -/
private noncomputable def targetLiftPadEquiv {n k : ℕ} {D F R : Type*} (select : Fin k ↪ Fin n)
    (eLocal : ((Fin k → D) × F) ≃ ((Fin k → D) × R)) : ((Fin n → D) × F) ≃ ((Fin n → D) × R) :=
  (targetPadFocus select D F).trans
    ((eLocal.prodCongr (Equiv.refl _)).trans (targetPadFocus select D R).symm)

private def targetHadamardPadAddress {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i,fun a b _ => Subsingleton.elim a b⟩

private abbrev TargetHadamardMeasuredPad (v : ℕ) :=
  NativeFixedTranscript.NativeMeasuredWord (1*(3*7^v+3*7^v)) ×
    NativeFixedTranscript.NativeMeasuredWord (1*(3*7^v+3*7^v))

private noncomputable def targetHadamardLocalPadEquiv (v : ℕ) (π : Equiv.Perm (Positions v)) (b : BellLabel) :
    ((Fin 1 → TargetPad v) × (TargetPad v × TargetPad v)) ≃
      ((Fin 1 → TargetPad v) × TargetHadamardMeasuredPad v) :=
  let pad := padComponents (Positions v)
  let pack := Equiv.arrowCongr (Equiv.refl (Fin 1)) pad
  let first := (Equiv.funUnique (Fin 1) (TargetPad v)).symm.trans pack
  let bell := (pack.prodCongr first).trans (physicalBellPadEquiv v 1)
  let kept := (pad.trans ((absorbLogicalFrameEquiv π b.1 b.2).trans pad.symm)).trans
    (Equiv.funUnique (Fin 1) (TargetPad v)).symm
  (Equiv.prodAssoc _ _ _).symm.trans ((bell.prodCongr kept).trans (Equiv.prodComm _ _))

/-- Exact original ordinary H pads, retaining the fresh second endpoint
with its actual decoded frame, and moving both consumed masks to the
Bell measurement word. -/
noncomputable def targetHadamardOriginalPadEquiv {n : ℕ} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) :
    ((Fin n → TargetPad v) × (TargetPad v × TargetPad v)) ≃
      ((Fin n → TargetPad v) × TargetHadamardMeasuredPad v) :=
  targetLiftPadEquiv (targetHadamardPadAddress i) (targetHadamardLocalPadEquiv v π b)

theorem targetHadamardOriginalPadEquiv_measured {n : ℕ} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel)
    (old : Fin n → TargetPad v) (first second : TargetPad v) :
    (targetHadamardOriginalPadEquiv v π i b (old,first,second)).2 =
      physicalBellWordPad v 1 (fun _ => padComponents _ (old i)) (fun _ => padComponents _ first) :=
  physicalBellPadEquiv_apply v 1 _ _

theorem targetHadamardOriginalPadEquiv_live {n : ℕ} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel)
    (old : Fin n → TargetPad v) (first second : TargetPad v) :
    (padComponents (Positions v) ∘ (targetHadamardOriginalPadEquiv v π i b (old,first,second)).1) =
      Function.update (padComponents (Positions v) ∘ old) i
        (absorbLogicalFrame π (padComponents _ second) b.1 b.2) := by
  funext j
  let e := targetHadamardPadAddress i
  let next := (targetHadamardLocalPadEquiv v π b (old ∘ e,first,second)).1
  change padComponents _ ((selectedRegister e (TargetPad v)).symm (next,fun s => old s.val) j) = _
  by_cases hj : j = i
  · subst j
    have hAt : e 0 = i := rfl
    conv_lhs => rw [← hAt,selectedRegister_symm_used]
    rw [Function.update_self]
    exact (padComponents (Positions v)).apply_symm_apply _
  · have ho : j ∉ Set.range e := fun ⟨k,hk⟩ => hj hk.symm
    have h := selectedRegister_symm_unused e next (fun s : OutsideSelection e => old s.val) ⟨j,ho⟩
    rw [h,Function.update_of_ne hj]
    rfl

def targetCCZIncomingPadSlots : Fin 3 ↪ UsePadSlot where
  toFun i := useWire (Fin.natAdd 3 i)
  inj' a b h := by
    apply Fin.ext
    have hh := congrArg Fin.val (Sum.inl.inj h)
    change 3+a.val = 3+b.val at hh
    omega

/-- All fresh CCZ pads, in the original invocation's magic and auxiliary
slots. The three incoming data pad slots are supplied by the preceding
live register. -/
abbrev targetCCZFreshPads (v : ℕ) :=
  ({j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots} → TargetPad v) × UseAuxiliaryPads (TargetPad v)

private noncomputable def targetCCZInputPadSplit (v : ℕ) :
    (UsePadSlot → TargetPad v) ≃ (Fin 3 → TargetPad v) ×
      ({j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots} → TargetPad v) :=
  let e := targetCCZIncomingPadSlots
  let index := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  (Equiv.arrowCongr index.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

noncomputable def targetCCZLocalInputPadEquiv (v : ℕ) :
    ((Fin 3 → TargetPad v) × targetCCZFreshPads v) ≃ OriginalUsePads v :=
  (Equiv.prodAssoc _ _ _).symm.trans ((targetCCZInputPadSplit v).symm.prodCongr (Equiv.refl _))

/-- The actual original CCZ pad equivalence on the chosen target operands.
All live data pads, measured masks, and retired lower-track masks are
recovered from precisely the original full live and fresh key tape. -/
noncomputable def targetCCZOriginalPadEquiv {n : ℕ} (v : ℕ) (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :
    ((Fin n → TargetPad v) × targetCCZFreshPads v) ≃
      ((Fin n → TargetPad v) × UseConsumedPads (TargetPad v) × UseDiscardedPads (TargetPad v)) :=
  targetLiftPadEquiv select
    ((targetCCZLocalInputPadEquiv v).trans (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2))

/-- The original CCZ input pad data recover exactly the prepared resource
table and current input data pads when placed in the same selected slots. -/
theorem targetCCZLocalInputPadEquiv_of_original (v : ℕ) (data : Fin 3 → TargetPad v) (p : OriginalUsePads v)
    (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = data i) :
    targetCCZLocalInputPadEquiv v (data,(fun j => p.1 j.val),p.2) = p := by
  have hOne : (targetCCZInputPadSplit v p.1).1 = data := funext hData
  have hTwo : (targetCCZInputPadSplit v p.1).2 = fun j => p.1 j.val := rfl
  have h := (targetCCZInputPadSplit v).symm_apply_apply p.1
  change (targetCCZInputPadSplit v).symm ((targetCCZInputPadSplit v p.1).1,(targetCCZInputPadSplit v p.1).2) = p.1 at h
  rw [hOne,hTwo] at h
  exact Prod.ext h rfl

/-- Where the original accepted roster supplies the fresh keys, the same
complete key table produces the consumed and discarded pads. -/
theorem targetCCZOriginalPadEquiv_spent {n : ℕ} (v : ℕ) (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → TargetPad v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i)) :
    (targetCCZOriginalPadEquiv v select split tracks π b (keys,(fun j => p.1 j.val),p.2)).2 =
      (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2 p).2 := by
  change (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2
    (targetCCZLocalInputPadEquiv v (keys ∘ select,(fun j => p.1 j.val),p.2))).2 = _
  rw [targetCCZLocalInputPadEquiv_of_original v (keys ∘ select) p hData]

/-- The outgoing full logical pad table agrees with the literal
three-packet key trajectory, keeping all other original live keys. -/
theorem targetCCZOriginalPadEquiv_live {n : ℕ} (v : ℕ) (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → TargetPad v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i)) :
    (padComponents (Positions v) ∘ (targetCCZOriginalPadEquiv v select split tracks π b
      (keys,(fun j => p.1 j.val),p.2)).1) =
      LivePreparedRoster.replaceKeys select (padComponents (Positions v) ∘ keys)
        (fun j => useKeyTrajectory split tracks π b.1 b.2.1 b.2.2 (originalNativeUseKeys p) (useWire (j.castAdd 3))) := by
  let after := ((originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2) p).1
  have h := targetCCZLocalInputPadEquiv_of_original v (keys ∘ select) p hData
  have hLocal :
      ((targetCCZLocalInputPadEquiv v).trans (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2))
        (keys ∘ select,(fun j => p.1 j.val),p.2) = (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2) p := by
    rw [Equiv.trans_apply,h]
  funext j
  change padComponents _ ((selectedRegister select (TargetPad v)).symm
    ((((targetCCZLocalInputPadEquiv v).trans (originalUsePadEquiv split tracks π b.1 b.2.1 b.2.2))
        (keys ∘ select,(fun j => p.1 j.val),p.2)).1,fun s => keys s.val) j) = _
  rw [hLocal]
  by_cases hj : j ∈ Set.range select
  · obtain ⟨i,rfl⟩ := hj
    rw [selectedRegister_symm_used,LivePreparedRoster.replaceKeys_written]
    exact useKeyTables_live split tracks π b.1 b.2.1 b.2.2 p.1 i
  · rw [show (selectedRegister select (TargetPad v)).symm (after,fun s => keys s.val) j = keys j from
        selectedRegister_symm_unused select after (fun s => keys s.val) ⟨j,hj⟩]
    have h' : ¬∃ i, select i = j := hj
    rw [LivePreparedRoster.replaceKeys,dif_neg h']
    rfl

/-- One original cut on an arbitrary live register. The fresh keys and
the measured or retired keys can vary in size at each cut. -/
structure TargetGatePadCut (Keys : Type) where
  Fresh : Type
  Spent : Type
  freshFintype : Fintype Fresh
  spentFintype : Fintype Spent
  reindex : (Keys × Fresh) ≃ (Keys × Spent)

/-- The ordinary native H cut, with both directional pad changes recovered
from its fixed original decoded report. -/
noncomputable def targetHadamardPadCut {v n : ℕ} (π : Equiv.Perm (Positions v)) (i : Fin n)
    (b : BellLabel) : TargetGatePadCut (Fin n → TargetPad v) where
  Fresh := TargetPad v × TargetPad v
  Spent := TargetHadamardMeasuredPad v
  freshFintype := inferInstance
  spentFintype := inferInstance
  reindex := targetHadamardOriginalPadEquiv v π i b

private abbrev TargetCCZMeasuredPad (v : ℕ) (g : NativeUseGroup) :=
  NativeFixedTranscript.NativeMeasuredWord (g.width v) × NativeFixedTranscript.NativeMeasuredWord (g.width v)

/-- The CCZ measured pads are written in the ten actual cut coordinates,
including the Bell CNOT and X-basis orientation. -/
noncomputable def targetCCZMeasuredPadTableEquiv (v : ℕ) : UseConsumedPads (TargetPad v) ≃
    (∀ s : Fin 10, TargetCCZMeasuredPad v (nativeUseLayerGroup s)) :=
  let atCut (s : Fin 10) : nativeUseGroupEquiv s = nativeUseLayerGroup s :=
    congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt).symm)
  (useConsumedMeasurementBasis v).trans ((packNativeUseGroupPads v).trans
    ((Equiv.piCongrLeft' (TargetCCZMeasuredPad v) nativeUseGroupEquiv.symm).trans
      (Equiv.piCongrRight fun s => Equiv.cast (congrArg (TargetCCZMeasuredPad v) (atCut s)))))

private theorem targetCCZMeasuredPadTableEquiv_apply (v : ℕ) (p : UseConsumedPads (TargetPad v))
    (s : Fin 10) : targetCCZMeasuredPadTableEquiv v p s =
      packNativeUseGroupPads v (useConsumedMeasurementBasis v p) (nativeUseLayerGroup s) := by
  let atCut : nativeUseGroupEquiv s = nativeUseLayerGroup s :=
    congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt).symm)
  let f := packNativeUseGroupPads v (useConsumedMeasurementBasis v p)
  change cast (congrArg (TargetCCZMeasuredPad v) atCut) (f (nativeUseGroupEquiv s)) = _
  have h {g g' : NativeUseGroup} (e : g = g') : cast (congrArg (TargetCCZMeasuredPad v) e) (f g) = f g' := by
    cases e
    rfl
  exact h atCut

/-- The full ten-cut native CCZ invocation in its actual logical operand
order, retaining the retired lower-track keys. -/
noncomputable def targetCCZPadCut {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) : TargetGatePadCut (Fin n → TargetPad v) where
  Fresh := targetCCZFreshPads v
  Spent := (∀ s : Fin 10, TargetCCZMeasuredPad v (nativeUseLayerGroup s)) × UseDiscardedPads (TargetPad v)
  freshFintype := by
    let A := {j : UsePadSlot // j ∉ Set.range targetCCZIncomingPadSlots}
    let a : Fintype A := Fintype.ofInjective (fun j : A => j.val) Subtype.val_injective
    let f : Fintype (A → TargetPad v) := @Pi.instFintype A _ (Classical.decEq _) a (fun _ => inferInstance)
    exact @instFintypeProd _ _ f (inferInstanceAs (Fintype (UseAuxiliaryPads (TargetPad v))))
  spentFintype := inferInstance
  reindex := (targetCCZOriginalPadEquiv v select split tracks π b).trans
    ((Equiv.refl _).prodCongr ((targetCCZMeasuredPadTableEquiv v).prodCongr (Equiv.refl _)))

/-- The pad consumed at the original CCZ cut equals the corresponding
projection of the global tape, with all earlier keys propagated. -/
theorem targetCCZPadCut_measured {n v : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → TargetPad v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i))
    (s : Fin 10) :
    let g := nativeUseLayerGroup s
    ((targetCCZPadCut select split tracks π b).reindex (keys,(fun j => p.1 j.val),p.2)).2.1 s =
      g.physicalWordPad v (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p)
        (originalNativeUseAux p) g) := by
  dsimp only
  let g := nativeUseLayerGroup s
  change targetCCZMeasuredPadTableEquiv v
    (targetCCZOriginalPadEquiv v select split tracks π b (keys,(fun j => p.1 j.val),p.2)).2.1 s = _
  rw [targetCCZOriginalPadEquiv_spent v select split tracks π b keys p hData]
  have h := nativeUseGroupMeasuredPads_eq_original split tracks π b p g
  dsimp only at h
  rw [← h,nativeUseGroup_physicalWordPad_eq_packed]
  exact targetCCZMeasuredPadTableEquiv_apply v _ s

/-- The original fresh key tape whose width is determined by each
successive H or CCZ instruction. -/
abbrev targetFreshPadSuffix {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) : ℕ → ℕ → Type
  | _, 0 => Unit
  | k, h+1 => (cut k).Fresh × targetFreshPadSuffix cut (k+1) h

/-- The consumed and retired key tape in the same chronological order. -/
abbrev targetSpentPadSuffix {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) : ℕ → ℕ → Type
  | _, 0 => Unit
  | k, h+1 => (cut k).Spent × targetSpentPadSuffix cut (k+1) h

noncomputable instance targetFreshPadSuffixFintype {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) :
    ∀ k h, Fintype (targetFreshPadSuffix cut k h)
  | _, 0 => inferInstanceAs (Fintype Unit)
  | k, h+1 => @instFintypeProd _ _ (cut k).freshFintype (targetFreshPadSuffixFintype cut (k+1) h)

noncomputable instance targetSpentPadSuffixFintype {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) :
    ∀ k h, Fintype (targetSpentPadSuffix cut k h)
  | _, 0 => inferInstanceAs (Fintype Unit)
  | k, h+1 => @instFintypeProd _ _ (cut k).spentFintype (targetSpentPadSuffixFintype cut (k+1) h)

/-- Reindex the original uniform key tape in actual chronological order.
The current live output is passed to the next cut and the measured and
retired variables retain the positions of their original cuts. -/
noncomputable def targetOriginalPadTapeEquiv {Keys : Type} (cut : ℕ → TargetGatePadCut Keys) :
    ∀ k h, (Keys × targetFreshPadSuffix cut k h) ≃ (Keys × targetSpentPadSuffix cut k h)
  | _, 0 => Equiv.refl _
  | k, h+1 =>
    let head := (cut k).reindex
    let tail := targetOriginalPadTapeEquiv cut (k+1) h
    { toFun := fun x =>
        let a := head (x.1,x.2.1)
        let b := tail (a.1,x.2.2)
        (b.1,a.2,b.2)
      invFun := fun x =>
        let b := tail.symm (x.1,x.2.2)
        let a := head.symm (b.1,x.2.1)
        (a.1,a.2,b.2)
      left_inv := by
        rintro ⟨keys,fresh,rest⟩
        dsimp only
        simp only [Prod.eta,Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨keys,spent,rest⟩
        dsimp only
        simp only [Prod.eta,Equiv.apply_symm_apply] }

theorem targetOriginalPadTapeEquiv_step {Keys : Type} (cut : ℕ → TargetGatePadCut Keys)
    (k h : ℕ) (keys : Keys) (fresh : (cut k).Fresh) (rest : targetFreshPadSuffix cut (k+1) h) :
    targetOriginalPadTapeEquiv cut k (h+1) (keys,fresh,rest) =
      let localPads := (cut k).reindex (keys,fresh)
      let future := targetOriginalPadTapeEquiv cut (k+1) h (localPads.1,rest)
      (future.1,localPads.2,future.2) := rfl

/-- Every observable on the final live and chronological spent pads
has exactly its independent product average. The observable may retain
the fixed literal raw transcript and arbitrary coherent reference. -/
theorem average_targetOriginalPadTape {Keys : Type} [Fintype Keys] (cut : ℕ → TargetGatePadCut Keys)
    (k h : ℕ) (f : Keys → targetSpentPadSuffix cut k h → ℂ) :
    (Fintype.card (Keys × targetFreshPadSuffix cut k h) : ℂ)⁻¹ *
      (∑ tape : Keys × targetFreshPadSuffix cut k h,
        let out := targetOriginalPadTapeEquiv cut k h tape
        f out.1 out.2) =
    (Fintype.card (Keys × targetSpentPadSuffix cut k h) : ℂ)⁻¹ *
      ∑ keys, ∑ spent, f keys spent := by
  let e := targetOriginalPadTapeEquiv cut k h
  rw [Fintype.card_congr e,Equiv.sum_comp e (fun p => f p.1 p.2),Fintype.sum_prod_type]

/-- At a fixed literal transcript, a refinement can choose its own exact
key equivalence. Only the unique original strict decode contributes,
and rejecting original tapes contribute zero. -/
theorem average_targetOriginalPadTape_decode {Original Decoded : Type} {Reindexed : Decoded → Type}
    [Fintype Original] [Fintype Decoded] [∀ b, Fintype (Reindexed b)]
    (decode : Original → Option Decoded) (reindex : ∀ b, Original ≃ Reindexed b)
    (observable : ∀ b, Reindexed b → ℂ) :
    (Fintype.card Original : ℂ)⁻¹ * (∑ tape, match decode tape with
      | none => 0
      | some b => observable b (reindex b tape)) =
      ∑ b, (Fintype.card (Reindexed b) : ℂ)⁻¹ * ∑ tape : Reindexed b,
        if decode ((reindex b).symm tape) = some b then observable b tape else 0 := by
  have hAt (tape : Original) :
      (match decode tape with
      | none => 0
      | some b => observable b (reindex b tape)) =
        ∑ b, if decode tape = some b then observable b (reindex b tape) else 0 := by
    cases h : decode tape with
    | none => simp
    | some a => simp only [Option.some.injEq,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [hAt]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.card_congr (reindex b)]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    (reindex b).sum_comp (fun p => if decode ((reindex b).symm p) = some b then observable b p else 0)

end QSampVerif
