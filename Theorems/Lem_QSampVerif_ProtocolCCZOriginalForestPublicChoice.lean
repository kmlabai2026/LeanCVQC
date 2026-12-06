import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryNodeFold

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (B : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)

/-- Only the packet-domain proof changes when the current public
selection is filled in. -/
def memberPadEquiv (chosen : Roots R → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n) :
    (R.originalCCZForestSlots lam C past member → Pad (Positions v)) ≃
      (R.originalCCZForestSlots lam C past chosen → Pad (Positions v)) :=
  Equiv.arrowCongr (Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h))
    (Equiv.refl _)

/-- A new original public member choice reuses every existing native
verifier prefix and the original uniform occupied-pad tape. -/
noncomputable def withMember (chosen : Roots R → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n) :
    OriginalCCZPhysicalBoundaryFamily R chosen past V x start gates reports split tracks lam C := by
  let e : R.originalCCZForestSlots lam C past member ≃ R.originalCCZForestSlots lam C past chosen :=
    Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h)
  let old (p : R.originalCCZForestSlots lam C past chosen → Pad (Positions v)) := p ∘ e
  refine ⟨B.originalJobs,fun p => B.witness (old p),fun p => B.fresh (old p),?_,?_⟩
  · exact fun p j n hn => (B.selected (old p) j n hn).trans (h j n hn)
  · intro p a
    have hK := B.pad (old p) (e.symm a)
    change _ = p (e (e.symm a)) at hK
    rw [e.apply_symm_apply] at hK
    exact hK

/-- Assign the disclosed order at the current node, keeping all
previously disclosed original controls. -/
noncomputable def currentMember (j : Roots R) (node : CCZTreeNode depth) (m : Pick) :
    Roots R → CCZPublicMembers depth :=
  Function.update member j (Function.update (member j) node m)

theorem currentMember_at (j : Roots R) (node : CCZTreeNode depth) (m : Pick) :
    currentMember R member j node m j node = m := by
  simp only [currentMember,Function.update_self]

theorem currentMember_past (j : Roots R) (node : CCZTreeNode depth) (m : Pick)
    (i : Roots R) (n : CCZTreeNode depth)
    (h : (R.literalForestNodeEquiv (i,n)).val < (R.literalForestNodeEquiv (j,node)).val) :
    member i n = currentMember R member j node m i n := by
  by_cases hi : i = j
  · subst i
    have hn : n ≠ node := by
      rintro rfl
      exact (Nat.lt_irrefl _) h
    simp only [currentMember,Function.update_self,Function.update_of_ne hn]
  · simp only [currentMember,Function.update_of_ne hi]

theorem withMember_witness (chosen : Roots R → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    (B.withMember R member chosen h).witness (memberPadEquiv (lam := lam) (C := C) R member chosen h p) =
      B.witness p := by
  let e := Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h)
  change B.witness (fun a => p (e.symm (e a))) = B.witness p
  exact congrArg B.witness (funext fun a => congrArg p (e.symm_apply_apply a))

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
