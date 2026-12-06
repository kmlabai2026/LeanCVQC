import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourProduct
import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryResource
import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptRoots

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Four (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (Jobs lam C)).length
private abbrev I (lam : ℕ) (C : TargetCircuit) := Fin (ambientWidth C.n (targetTicketBits lam C))
private abbrev H (lam : ℕ) (C : TargetCircuit) := TargetHadamardIndex lam C
private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The preparation kind recorded at every original zero or H root. -/
theorem targetOriginalFourRoot_kind (v depth lam : ℕ) (C : TargetCircuit) (s : I lam C ⊕ H lam C) :
    (Jobs lam C)[(targetOriginalFourRoots v depth lam C s).1] =
      s.elim (fun _ => .zero) (fun _ => .hadamard) := by
  cases s with
  | inl i =>
    let j := (targetOriginalFourRoots v depth lam C (.inl i)).1
    have hi : j.val = i.val := rfl
    have h := targetInitialRosterJob lam C i
    rw [← hi,List.getElem?_eq_getElem j.isLt] at h
    exact Option.some.inj h
  | inr i =>
    let j := (targetOriginalFourRoots v depth lam C (.inr i)).1
    have hi : j.val = targetInstructionRosterBase lam C i.val.val := rfl
    have h := targetHadamardRosterJob lam C i.val (targetHadamardOperand i) (targetHadamardOperand_gate i)
    rw [← hi,List.getElem?_eq_getElem j.isLt] at h
    exact Option.some.inj h

private theorem originalFourRootAddress_eq {jobs : List PreparationTreeKind} {depth : ℕ}
    {a b : Σ j : Fin jobs.length, Fin (jobs[j].realCopies depth)} (hJob : a.1 = b.1) (hRow : a.2.val = b.2.val) : a = b := by
  obtain ⟨i,k⟩ := a
  obtain ⟨j,l⟩ := b
  dsimp only at hJob hRow
  subst j
  exact congrArg (fun q => Sigma.mk i q) (Fin.ext hRow)

/-- The zero and H slots consumed by the original target address
distinct root keys of the exact mixed-width Four roster. -/
def targetOriginalFourRootJobs (v depth lam : ℕ) (C : TargetCircuit) :
    I lam C ⊕ H lam C ↪ Four lam C := by
  let root := targetOriginalFourRoots v depth lam C
  let E := originalRosterJobEquiv (Jobs lam C)
  have hKind (s : I lam C ⊕ H lam C) : (Jobs lam C)[(root s).1] ≠ .ccz := by
    intro h
    have hk := (targetOriginalFourRoot_kind v depth lam C s).symm.trans h
    cases s <;> cases hk
  let job (s : I lam C ⊕ H lam C) := E.symm ⟨(root s).1,hKind s⟩
  refine ⟨job,?_⟩
  intro a b h
  have hAddress (s : I lam C ⊕ H lam C) :
      E (job s) = ⟨(root s).1,hKind s⟩ := E.apply_symm_apply _
  have hj := congrArg Subtype.val ((hAddress a).symm.trans ((congrArg E h).trans (hAddress b)))
  have hRoot (s : I lam C ⊕ H lam C) : (root s).2.val = 0 := by
    cases s <;> rfl
  exact root.injective (originalFourRootAddress_eq hj ((hRoot a).trans (hRoot b).symm))

/-- This target index reads its actual global preparation row. -/
theorem targetOriginalFourRootJobs_job (v depth lam : ℕ) (C : TargetCircuit) (s : I lam C ⊕ H lam C) :
    originalRosterJobIndex (Jobs lam C) (targetOriginalFourRootJobs v depth lam C s) =
      (targetOriginalFourRoots v depth lam C s).1 := by
  exact congrArg Subtype.val ((originalRosterJobEquiv (Jobs lam C)).apply_symm_apply _)

theorem targetOriginalFourRootJobs_kind (v depth lam : ℕ) (C : TargetCircuit) (s : I lam C ⊕ H lam C) :
    (Jobs lam C)[originalRosterJobIndex (Jobs lam C) (targetOriginalFourRootJobs v depth lam C s)] =
      s.elim (fun _ => .zero) (fun _ => .hadamard) := by
  let kind (j : Fin (Jobs lam C).length) : PreparationTreeKind := (Jobs lam C)[j]
  exact (congrArg kind (targetOriginalFourRootJobs_job v depth lam C s)).trans
    (targetOriginalFourRoot_kind v depth lam C s)

/-- The independent retained root words, in the actual original
mixed-width Four roster. -/
abbrev TargetOriginalFourRootPads (v lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Four lam C, Key (originalRosterWidth (Jobs lam C) v j)

/-- Original root keys supplying CCZ auxiliaries or any later packet
outside the target's zero and H banks are carried as one keyed tuple. -/
abbrev TargetOriginalFourOtherPads (v depth lam : ℕ) (C : TargetCircuit) :=
  ∀ j : {j : Four lam C // j ∉ Set.range (targetOriginalFourRootJobs v depth lam C)},
    Key (originalRosterWidth (Jobs lam C) v j.val)

/-- Reindex one physical root mask into the literal packet Pauli words. -/
def originalFourRootPacketPads (kind : PreparationTreeKind) (v : ℕ) :
    Key (kind.resourceRows v) ≃ (Fin kind.logicalWires → PadPair v) :=
  let e := (Equiv.arrowCongr (kind.flattenedResource v).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.curry _ _ _)
  (e.prodCongr e).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem originalFourRootPacketPads_apply (kind : PreparationTreeKind) (v : ℕ)
    (p : Key (kind.resourceRows v)) (r : Fin kind.logicalWires) :
    padComponents _ (originalFourRootPacketPads kind v p r) = kind.binaryResourcePads v p r := rfl

def zeroRootPacketPad (v : ℕ) : (Fin 1 → PadPair v) ≃ PadPair v :=
  ⟨fun k => k 0,fun x _ => x,fun k => funext fun i => congrArg k (Fin.eq_zero i).symm,fun _ => rfl⟩

def hadamardRootPacketPad (v : ℕ) : (Fin 2 → PadPair v) ≃ PadPair v × PadPair v :=
  ⟨fun k => (k 0,k 1),fun k => ![k.1,k.2],
    fun k => by funext i; fin_cases i <;> rfl,fun k => by cases k; rfl⟩

/-- The actual root word has the native width of its original job. -/
def targetOriginalFourRootWordToPackets (v depth lam : ℕ) (C : TargetCircuit) (s : I lam C ⊕ H lam C) :
    Key (originalRosterWidth (Jobs lam C) v (targetOriginalFourRootJobs v depth lam C s)) ≃
      (Fin (s.elim (fun _ => PreparationTreeKind.zero) (fun _ => PreparationTreeKind.hadamard)).logicalWires → PadPair v) :=
  let kind := s.elim (fun _ => PreparationTreeKind.zero) (fun _ => PreparationTreeKind.hadamard)
  let h : originalRosterWidth (Jobs lam C) v (targetOriginalFourRootJobs v depth lam C s) = kind.resourceRows v :=
    congrArg (fun k : PreparationTreeKind => k.resourceRows v) (targetOriginalFourRootJobs_kind v depth lam C s)
  (Equiv.cast (congrArg Key h)).trans (originalFourRootPacketPads kind v)

private def splitRetainedRootPads {I H J A B : Type} (w : J → Type) (e : I ⊕ H ↪ J)
    (initial : (i : I) → w (e (.inl i)) ≃ A) (hadamard : (i : H) → w (e (.inr i)) ≃ B) :
    (∀ j, w j) ≃ (((I → A) × (H → B)) × (∀ j : {j : J // j ∉ Set.range e},w j.val)) :=
  let part := Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range e) w
  let chart := Equiv.ofInjective e e.injective
  let picked := (Equiv.piCongrLeft (fun j : Set.range e => w j.val) chart).symm
  let split := Equiv.sumPiEquivProdPi (fun s => w (e s))
  part.trans ((picked.trans (split.trans ((Equiv.piCongrRight initial).prodCongr
    (Equiv.piCongrRight hadamard)))).prodCongr (Equiv.refl _))

private theorem splitRetainedRootPads_apply {I H J A B : Type} (w : J → Type) (e : I ⊕ H ↪ J)
    (initial : (i : I) → w (e (.inl i)) ≃ A) (hadamard : (i : H) → w (e (.inr i)) ≃ B)
    (p : ∀ j, w j) :
    splitRetainedRootPads w e initial hadamard p =
      ((fun i => initial i (p (e (.inl i))),fun i => hadamard i (p (e (.inr i)))),fun j : {j : J // j ∉ Set.range e} => p j.val) := by
  let r := Equiv.ofInjective e e.injective
  have h (a : I ⊕ H) : (Equiv.piCongrLeft (fun j : Set.range e => w j.val) r).symm
      (fun j => p j.val) a = p (e a) := Equiv.piCongrLeft_symm_apply _ _ _ _
  apply Prod.ext
  · apply Prod.ext
    · funext i
      exact congrArg (initial i) (h (.inl i))
    · funext i
      exact congrArg (hadamard i) (h (.inr i))
  · rfl

/-- Split a uniform retained Four key into the independent original
zero and target H packet pads and the remaining original Four roots. -/
def targetOriginalFourRootPadSplit (v depth lam : ℕ) (C : TargetCircuit) :
    TargetOriginalFourRootPads v lam C ≃
      (((I lam C → PadPair v) × (H lam C → PadPair v × PadPair v)) ×
        TargetOriginalFourOtherPads v depth lam C) :=
  splitRetainedRootPads (fun j => Key (originalRosterWidth (Jobs lam C) v j))
    (targetOriginalFourRootJobs v depth lam C)
    (fun i => (targetOriginalFourRootWordToPackets v depth lam C (.inl i)).trans (zeroRootPacketPad v))
    (fun i => (targetOriginalFourRootWordToPackets v depth lam C (.inr i)).trans (hadamardRootPacketPad v))

private theorem targetOriginalFourRootPadSplit_apply (v depth lam : ℕ) (C : TargetCircuit)
    (p : TargetOriginalFourRootPads v lam C) :
    targetOriginalFourRootPadSplit v depth lam C p =
      ((fun i => zeroRootPacketPad v (targetOriginalFourRootWordToPackets v depth lam C (.inl i)
        (p (targetOriginalFourRootJobs v depth lam C (.inl i)))),
        fun i => hadamardRootPacketPad v (targetOriginalFourRootWordToPackets v depth lam C (.inr i)
          (p (targetOriginalFourRootJobs v depth lam C (.inr i))))),fun j : {j : Four lam C // j ∉ Set.range (targetOriginalFourRootJobs v depth lam C)} => p j.val) :=
  splitRetainedRootPads_apply _ _ _ _ p

theorem targetOriginalFourRootPadSplit_initial (v depth lam : ℕ) (C : TargetCircuit)
    (p : TargetOriginalFourRootPads v lam C) (i : I lam C) :
    (targetOriginalFourRootPadSplit v depth lam C p).1.1 i =
      zeroRootPacketPad v (targetOriginalFourRootWordToPackets v depth lam C (.inl i)
        (p (targetOriginalFourRootJobs v depth lam C (.inl i)))) :=
  congrArg (fun q => q.1.1 i) (targetOriginalFourRootPadSplit_apply v depth lam C p)

theorem targetOriginalFourRootPadSplit_hadamard (v depth lam : ℕ) (C : TargetCircuit)
    (p : TargetOriginalFourRootPads v lam C) (i : H lam C) :
    (targetOriginalFourRootPadSplit v depth lam C p).1.2 i =
      hadamardRootPacketPad v (targetOriginalFourRootWordToPackets v depth lam C (.inr i)
        (p (targetOriginalFourRootJobs v depth lam C (.inr i)))) :=
  congrArg (fun q => q.1.2 i) (targetOriginalFourRootPadSplit_apply v depth lam C p)

theorem targetOriginalFourRootPadSplit_other (v depth lam : ℕ) (C : TargetCircuit)
    (p : TargetOriginalFourRootPads v lam C)
    (i : {j : Four lam C // j ∉ Set.range (targetOriginalFourRootJobs v depth lam C)}) :
    (targetOriginalFourRootPadSplit v depth lam C p).2 i = p i.val :=
  congrArg (fun q => q.2 i) (targetOriginalFourRootPadSplit_apply v depth lam C p)

end
end QSampVerif
