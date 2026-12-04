import Theorems.Lem_QSampVerif_ProtocolTargetRoundSchedule
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The number of original measured rounds of one compiled gate. -/
def targetGateReadCount (lam : ℕ) (C : TargetCircuit) (i : Fin (Last lam C)) : ℕ :=
  (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length

theorem targetGateReadCount_hadamard {lam : ℕ} {C : TargetCircuit}
    (i : Fin (Last lam C)) (w : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .h w) :
    targetGateReadCount lam C i = 1 := by
  rw [targetGateReadCount,h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton]

theorem targetGateReadCount_ccz {lam : ℕ} {C : TargetCircuit}
    (i : Fin (Last lam C)) (a b c : Fin (Width lam C)) (h : (compiledTargetWord lam C)[i] = .ccz a b c) :
    targetGateReadCount lam C i = 10 := by
  rw [targetGateReadCount,h,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn]

private theorem targetGateRead_index_lt_next (lam : ℕ) (C : TargetCircuit)
    (i : Fin (Last lam C)) (s : Fin (targetGateReadCount lam C i)) :
    targetReadGateStart lam C i.val+s.val < targetReadGateStart lam C (i.val+1) := by
  rw [targetReadGateStart_succ]
  exact Nat.add_lt_add_left s.isLt _

private theorem targetGateRead_index_lt_end (lam : ℕ) (C : TargetCircuit)
    (i : Fin (Last lam C)) (s : Fin (targetGateReadCount lam C i)) :
    targetReadGateStart lam C i.val+s.val < Start lam C :=
  (targetGateRead_index_lt_next lam C i s).trans_le (targetReadGateStart_mono lam C i.isLt)

private theorem targetGateRead_end_le_total (lam : ℕ) (C : TargetCircuit) :
    Start lam C ≤ (targetReadRounds lam C).length := by
  rw [targetReadRounds_length_eq]
  exact Nat.le_add_right ..

private def targetGateRead_index (lam : ℕ) (C : TargetCircuit) :
    ((Σ i : Fin (Last lam C), Fin (targetGateReadCount lam C i)) ⊕ Fin C.outW.length) →
      Fin (targetReadRounds lam C).length
  | .inl ⟨i,s⟩ => ⟨targetReadGateStart lam C i.val+s.val,
      (targetGateRead_index_lt_end lam C i s).trans_le (targetGateRead_end_le_total lam C)⟩
  | .inr j => ⟨Start lam C+j.val, by
      rw [targetReadRounds_length_eq,targetTerminalWires_length]
      exact Nat.add_lt_add_left j.isLt _⟩

private theorem targetGateRead_index_injective (lam : ℕ) (C : TargetCircuit) :
    Function.Injective (targetGateRead_index lam C) := by
  intro x y h
  have hClock := congrArg Fin.val h
  rcases x with ⟨i,s⟩ | p <;> rcases y with ⟨j,t⟩ | q
  · change targetReadGateStart lam C i.val+s.val = targetReadGateStart lam C j.val+t.val at hClock
    have hOrdered (i j : Fin (Last lam C)) (s : Fin (targetGateReadCount lam C i))
        (t : Fin (targetGateReadCount lam C j)) (hij : i < j) :
        targetReadGateStart lam C i.val+s.val < targetReadGateStart lam C j.val+t.val :=
      (targetGateRead_index_lt_next lam C i s).trans_le
        ((targetReadGateStart_mono lam C hij).trans (Nat.le_add_right ..))
    have hij : i = j := le_antisymm (le_of_not_gt fun he => (ne_of_lt (hOrdered j i t s he)) hClock.symm)
      (le_of_not_gt fun he => (ne_of_lt (hOrdered i j s t he)) hClock)
    subst j
    have hs : s = t := Fin.ext (Nat.add_left_cancel hClock)
    rw [hs]
  · exact False.elim ((ne_of_lt ((targetGateRead_index_lt_end lam C i s).trans_le (Nat.le_add_right _ q.val))) hClock)
  · exact False.elim ((ne_of_lt ((targetGateRead_index_lt_end lam C j t).trans_le (Nat.le_add_right _ p.val))) hClock.symm)
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel hClock))

private theorem targetGateRead_index_surjective (lam : ℕ) (C : TargetCircuit) :
    Function.Surjective (targetGateRead_index lam C) := by
  intro r
  rcases targetReadRound_cases_at lam C r with ⟨i,w,hGate,hAt,_⟩ | ⟨i,a,b,c,s,hGate,hAt,_⟩ | ⟨out,hAt,_⟩
  · let off : Fin (targetGateReadCount lam C i) := ⟨0,by rw [targetGateReadCount_hadamard i w hGate]; decide⟩
    exact ⟨.inl ⟨i,off⟩,Fin.ext hAt.symm⟩
  · let off : Fin (targetGateReadCount lam C i) := ⟨s,by rw [targetGateReadCount_ccz i a b c hGate]; exact s.isLt⟩
    exact ⟨.inl ⟨i,off⟩,Fin.ext hAt.symm⟩
  · let j := Fin.cast (targetTerminalWires_length lam C) out
    exact ⟨.inr j,Fin.ext hAt.symm⟩

/-- The original read clock is precisely its individual gate windows
followed by the original terminal packets. -/
noncomputable def targetGateReadIndexEquiv (lam : ℕ) (C : TargetCircuit) :
    ((Σ i : Fin (Last lam C), Fin (targetGateReadCount lam C i)) ⊕ Fin C.outW.length) ≃
      Fin (targetReadRounds lam C).length :=
  Equiv.ofBijective _ ⟨targetGateRead_index_injective lam C,targetGateRead_index_surjective lam C⟩

theorem targetGateReadIndexEquiv_gate (lam : ℕ) (C : TargetCircuit)
    (i : Fin (Last lam C)) (s : Fin (targetGateReadCount lam C i)) :
    (targetGateReadIndexEquiv lam C (.inl ⟨i,s⟩)).val = targetReadGateStart lam C i.val+s.val := rfl

theorem targetGateReadIndexEquiv_terminal (lam : ℕ) (C : TargetCircuit) (j : Fin C.outW.length) :
    (targetGateReadIndexEquiv lam C (.inr j)).val = Start lam C+j.val := rfl

/-- Reindex dependent native rows without changing their saved values,
gate membership, or actual terminal packet addresses. -/
noncomputable def targetGateReadTableEquiv (lam : ℕ) (C : TargetCircuit) (D : ℕ → Type*) :
    (∀ j : Fin (targetReadRounds lam C).length, D j.val) ≃
      ((∀ i : Fin (Last lam C), ∀ s : Fin (targetGateReadCount lam C i),
        D (targetReadGateStart lam C i.val+s.val)) × (∀ j : Fin C.outW.length, D (Start lam C+j.val))) :=
  ((Equiv.piCongrLeft (fun j : Fin (targetReadRounds lam C).length => D j.val)
      (targetGateReadIndexEquiv lam C)).symm.trans
    (Equiv.sumPiEquivProdPi (fun j => D (targetGateReadIndexEquiv lam C j).val))).trans
    ((Equiv.piCurry (fun (i : Fin (Last lam C)) (s : Fin (targetGateReadCount lam C i)) =>
      D (targetReadGateStart lam C i.val+s.val))).prodCongr
        (Equiv.refl (∀ j : Fin C.outW.length, D (Start lam C+j.val))))

end QSampVerif
