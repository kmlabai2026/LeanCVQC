import Theorems.Lem_QSampVerif_CCZNativeTreeRoster
import Theorems.Lem_QSampVerif_ProtocolPreparationCircuits

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

namespace QSampVerif.TriorthogonalCCZ

open Distillation

/-- The auxiliary jobs of a Section 10 node in the existing preparation
roster, with the packet address within each selected output. -/
abbrev CCZPreparedAuxPacket := Fin 138 ⊕ (Fin 24 ⊕ ((Fin 67 × Fin 2) ⊕ (Fin 42 × GadgetEndpoint 2)))

private def outerSplit : Fin 14 ≃ Fin 5 ⊕ Fin 9 := (finSumFinEquiv : Fin 5 ⊕ Fin 9 ≃ Fin 14).symm

private abbrev ZeroSource := (Fin 3 × Fin 9) ⊕ ((Fin 3 × Fin 9) ⊕ (Fin 14 × Fin 3 × Fin 2))
private abbrev PlusSource := (Fin 3 × Fin 5) ⊕ (Fin 3 × Fin 3)

private def zeroIndex : ZeroSource ≃ Fin 138 :=
  (finProdFinEquiv.sumCongr ((finProdFinEquiv.sumCongr
    (((Equiv.refl (Fin 14)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv)).trans
    finSumFinEquiv

private def plusIndex : PlusSource ≃ Fin 24 := (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

private def auxPacketSource : CCZNodeAuxPacket → CCZPreparedAuxPacket
  | .inl (r,i) => match outerSplit i with
    | .inl k => .inr (.inl (plusIndex (.inl (r,k))))
    | .inr k => .inl (zeroIndex (.inl (r,k)))
  | .inr (.inl p) => .inr (.inl (plusIndex (.inr p)))
  | .inr (.inr (.inl p)) => .inl (zeroIndex (.inr (.inl p)))
  | .inr (.inr (.inr (.inl p))) => .inr (.inr (.inl p))
  | .inr (.inr (.inr (.inr (.inl (i,g,e))))) => .inr (.inr (.inr (finProdFinEquiv (i,g),e)))
  | .inr (.inr (.inr (.inr (.inr p)))) => .inl (zeroIndex (.inr (.inr p)))

private def sourceAuxPacket : CCZPreparedAuxPacket → CCZNodeAuxPacket
  | .inl i => match zeroIndex.symm i with
    | .inl (r,k) => CCZNodeAuxPacket.outer r (outerSplit.symm (.inr k))
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkZ r c
    | .inr (.inr (i,g,j)) => CCZNodeAuxPacket.lower i g j
  | .inr (.inl i) => match plusIndex.symm i with
    | .inl (r,k) => CCZNodeAuxPacket.outer r (outerSplit.symm (.inl k))
    | .inr (r,c) => CCZNodeAuxPacket.checkX r c
  | .inr (.inr (.inl (g,s))) => CCZNodeAuxPacket.hadamard g s
  | .inr (.inr (.inr (g,e))) =>
    let p := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm g
    CCZNodeAuxPacket.gadget p.1 p.2 e

/-- Every fresh packet is read from exactly one of the existing jobs.
The decomposition proves the 138 zero, 24 plus, 67 H-pair, and 42
ordered gadget-pair counts together with the within-resource indices. -/
def cczPreparedAuxPacketEquiv : CCZNodeAuxPacket ≃ CCZPreparedAuxPacket where
  toFun := auxPacketSource
  invFun := sourceAuxPacket
  left_inv p := by
    rcases p with ⟨r,i⟩ | (⟨r,c⟩ | (⟨r,c⟩ | (⟨g,s⟩ | (⟨i,g,e⟩ | ⟨i,g,s⟩))))
    · obtain ⟨i,rfl⟩ := outerSplit.symm.surjective i
      cases i <;> simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.outer]
    · simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.checkX]
    · simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.checkZ]
    · rfl
    · simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.gadget]
    · simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.lower]
  right_inv s := by
    rcases s with i | (i | (⟨g,s⟩ | ⟨g,e⟩))
    · obtain ⟨i,rfl⟩ := zeroIndex.surjective i
      rcases i with ⟨r,k⟩ | (⟨r,c⟩ | ⟨i,g,j⟩) <;>
        simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.outer,CCZNodeAuxPacket.checkZ,CCZNodeAuxPacket.lower]
    · obtain ⟨i,rfl⟩ := plusIndex.surjective i
      rcases i with ⟨r,k⟩ | ⟨r,c⟩ <;>
        simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.outer,CCZNodeAuxPacket.checkX]
    · rfl
    · obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).surjective g
      simp [auxPacketSource,sourceAuxPacket,CCZNodeAuxPacket.gadget]


/-- The original outer input positions: five plus before nine zero. -/
def cczOuterPreparationSplit : Fin 14 ≃ Fin 5 ⊕ Fin 9 := outerSplit

/-- The original zero-job order: outer, syndrome, and two lower tracks
for every controlled gate in every invocation. -/
def cczZeroPreparationIndex :
    ((Fin 3 × Fin 9) ⊕ ((Fin 3 × Fin 9) ⊕ (Fin 14 × Fin 3 × Fin 2))) ≃ Fin 138 := zeroIndex

/-- The original plus-job order: outer and syndrome resources. -/
def cczPlusPreparationIndex : ((Fin 3 × Fin 5) ⊕ (Fin 3 × Fin 3)) ≃ Fin 24 := plusIndex

theorem cczPreparedAuxPacket_outerPlus (r : Fin 3) (j : Fin 5) :
    cczPreparedAuxPacketEquiv.symm (.inr (.inl (cczPlusPreparationIndex (.inl (r,j))))) =
      CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inl j)) := by
  change (match plusIndex.symm (plusIndex (.inl (r,j))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (outerSplit.symm (.inl b))
    | .inr (a,b) => CCZNodeAuxPacket.checkX a b) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem cczPreparedAuxPacket_outerZero (r : Fin 3) (j : Fin 9) :
    cczPreparedAuxPacketEquiv.symm (.inl (cczZeroPreparationIndex (.inl (r,j)))) =
      CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inr j)) := by
  change (match zeroIndex.symm (zeroIndex (.inl (r,j))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (outerSplit.symm (.inr b))
    | .inr (.inl (a,b)) => CCZNodeAuxPacket.checkZ a b
    | .inr (.inr (i,g,k)) => CCZNodeAuxPacket.lower i g k) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem cczPreparedAuxPacket_syndromePlus (r j : Fin 3) :
    cczPreparedAuxPacketEquiv.symm (.inr (.inl (cczPlusPreparationIndex (.inr (r,j))))) = CCZNodeAuxPacket.checkX r j := by
  change (match plusIndex.symm (plusIndex (.inr (r,j))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (outerSplit.symm (.inl b))
    | .inr (a,b) => CCZNodeAuxPacket.checkX a b) = _
  rw [Equiv.symm_apply_apply]

theorem cczPreparedAuxPacket_syndromeZero (r : Fin 3) (j : Fin 9) :
    cczPreparedAuxPacketEquiv.symm (.inl (cczZeroPreparationIndex (.inr (.inl (r,j))))) = CCZNodeAuxPacket.checkZ r j := by
  change (match zeroIndex.symm (zeroIndex (.inr (.inl (r,j)))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (outerSplit.symm (.inr b))
    | .inr (.inl (a,b)) => CCZNodeAuxPacket.checkZ a b
    | .inr (.inr (i,g,k)) => CCZNodeAuxPacket.lower i g k) = _
  rw [Equiv.symm_apply_apply]

theorem cczPreparedAuxPacket_lowerZero (i : Fin 14) (g : Fin 3) (j : Fin 2) :
    cczPreparedAuxPacketEquiv.symm (.inl (cczZeroPreparationIndex (.inr (.inr (i,g,j))))) = CCZNodeAuxPacket.lower i g j := by
  change (match zeroIndex.symm (zeroIndex (.inr (.inr (i,g,j)))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (outerSplit.symm (.inr b))
    | .inr (.inl (a,b)) => CCZNodeAuxPacket.checkZ a b
    | .inr (.inr (i,g,k)) => CCZNodeAuxPacket.lower i g k) = _
  rw [Equiv.symm_apply_apply]

namespace CCZPreparedAuxPacket

/-- The existing public preparation tree kind for each physical packet. -/
def kind : CCZPreparedAuxPacket → PreparationTreeKind
  | .inl _ => .zero
  | .inr (.inl _) => .plus
  | .inr (.inr (.inl _)) => .hadamard
  | .inr (.inr (.inr _)) => .cnotPair

theorem cczDistillationNodeJobs_length : cczDistillationNodeJobs.length = 271 := by
  simp only [cczDistillationNodeJobs,List.length_append,List.length_replicate]

def job : CCZPreparedAuxPacket → Fin cczDistillationNodeJobs.length
  | .inl i => ⟨i.val,by rw [cczDistillationNodeJobs_length]; omega⟩
  | .inr (.inl i) => ⟨138+i.val,by rw [cczDistillationNodeJobs_length]; omega⟩
  | .inr (.inr (.inl (i,_))) => ⟨162+i.val,by rw [cczDistillationNodeJobs_length]; omega⟩
  | .inr (.inr (.inr (i,_))) => ⟨229+i.val,by rw [cczDistillationNodeJobs_length]; omega⟩

def packet : (s : CCZPreparedAuxPacket) → Fin s.kind.logicalWires
  | .inl _ | .inr (.inl _) => (0 : Fin 1)
  | .inr (.inr (.inl (_,p))) => p
  | .inr (.inr (.inr (_,p))) => PreparationTreeKind.cnotGadgetEndpoints p

theorem kind_matches_job (s : CCZPreparedAuxPacket) : cczDistillationNodeJobs[s.job.val] = s.kind := by
  rcases s with i | (i | (⟨i,p⟩ | ⟨i,p⟩)) <;> fin_cases i <;> rfl

end CCZPreparedAuxPacket

/-- The actual prep compiler's repeated auxiliary job list indexes
these independently addressed nodes in their public bottom-up order. -/
theorem cczTreeNodeOrder_preparationJobs (depth : ℕ) :
    (cczTreeNodeOrder depth).flatMap (fun _ => cczDistillationNodeJobs) =
      (List.replicate (cczDistillationNodes depth) cczDistillationNodeJobs).flatten := by
  rw [cczDistillationNodes,← cczTreeNodeOrder_length]
  induction (cczTreeNodeOrder depth) with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons,List.length_cons,List.replicate_succ,List.flatten_cons,ih]

end QSampVerif.TriorthogonalCCZ
