import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalStatePath

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval

/-- Choose each strict node path from the state left by the preceding
node, carrying the live-pad invariant at every actual ledger boundary. -/
theorem carryNodePaths {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (ready : Fin (R.nodes+1) → NativeCCZKeyState v → Prop)
    (good : Fin R.nodes → (Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v) → Prop)
    (initial : NativeCCZKeyState v) (hInitial : ready 0 initial)
    (hNode : ∀ i s, ready i.castSucc s → ∃ path,
      path 0 = s ∧ ready i.succ (path 154) ∧ good i path) :
    ∃ (boundary : Fin (R.nodes+1) → NativeCCZKeyState v)
      (nodePath : Fin R.nodes → Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v),
      boundary 0 = initial ∧ (∀ i, ready i (boundary i)) ∧
      ∀ j, nodePath j 0 = boundary j.castSucc ∧ nodePath j 154 = boundary j.succ ∧ good j (nodePath j) := by
  classical
  let S (i : Fin (R.nodes+1)) := {s // ready i s}
  let select (i : Fin R.nodes) (s : S i.castSucc) :=
    (hNode i s.val s.property).choose
  let next (i : Fin R.nodes) (s : S i.castSucc) : S i.succ :=
    ⟨select i s 154,(hNode i s.val s.property).choose_spec.2.1⟩
  let carry : ∀ i, S i := Fin.induction ⟨initial,hInitial⟩ next
  let path (i : Fin R.nodes) := select i (carry i.castSucc)
  have hNext (i : Fin R.nodes) : carry i.succ = next i (carry i.castSucc) := Fin.induction_succ _ _ _
  refine ⟨fun i => (carry i).val,path,rfl,fun i => (carry i).property,?_⟩
  intro i
  have hSelected := (hNode i (carry i.castSucc).val (carry i.castSucc).property).choose_spec
  exact ⟨hSelected.1,(congrArg Subtype.val (hNext i)).symm,hSelected.2.2⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
