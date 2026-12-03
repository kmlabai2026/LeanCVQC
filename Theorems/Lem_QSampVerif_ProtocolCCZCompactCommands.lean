import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks
import Theorems.Lem_QSampVerif_CCZNativeCompactPlacement

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer NativeEvalProgram

/-- The typed choice of node layout uses the same addresses as a layout
inside the active computation interval. -/
def HasActiveLayout {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (base width : ℕ) : Prop :=
  ∀ j, let root := R.rootAt j
    ∃ L : CCZGlobalPreparationLayout v depth ambient root.before root.after,
      L.base = base ∧ mbqcPlanVertices L.plans = width ∧ root.layout.place = L.place

/-- Each concrete Section 10 request executes its checked circuit on the
interval used by the original common preparation roster. -/
theorem command_placedOn {v depth ambient base width : ℕ} (R : NativeCCZRun v depth ambient)
    (fit : base+width ≤ ambient) (hLayout : R.HasActiveLayout base width)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (r gates reports : ℕ)
    (h : r < R.horizon) (state : NativeCCZKeyState v)
    (hGates : 195*(3*7^v) ≤ gates) (hReports : 36*(3*7^v) ≤ reports) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      R.command split tracks r gates reports h state =
        NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧
      cmd.PlacedOn (wireOffset base fit) := by
  let a := cczDistillationRoundAddress depth r
  let j : Fin (cczRootJobIndices R.jobs).length := ⟨a.1,(R.address_bounds r h).1⟩
  let original := (R.rootAt j).layout
  obtain ⟨L,hBase,hWidth,hPlace⟩ := hLayout j
  let node := R.nodeAt r h
  let k := R.localRound r h
  let member : CCZPublicMembers depth := cczStateMembers (a.1*cczDistillationNodes depth) state.verifierState
  let E := original.roundEval split tracks node member k
  have hCap := original.roundEval_capacity split tracks node member k
  let cmd : SharedEvalCommand ambient gates := ⟨E,(original.roundEval_wires split tracks node member k).le,hCap.1.trans hGates⟩
  let e := L.activeWires
  obtain ⟨hN,hE⟩ := L.roundEval_compact split tracks node member k
  let small := L.compact.roundEval split tracks node member k
  let localCmd : SharedEvalCommand (mbqcPlanVertices L.plans) gates :=
    ⟨small,hN.le,(L.compact.roundEval_capacity split tracks node member k).1.trans hGates⟩
  have hEmbed : cmd.PlacedOn e := ⟨localCmd,by
    change E = fullEval (Steane.embedCircuit ((Fin.castLEEmb hN.le).trans e) small.circ)
      (small.outW.map ((Fin.castLEEmb hN.le).trans e))
    have hCast : Fin.castLEEmb hN.le = (finCongr hN).toEmbedding := by
      apply Function.Embedding.ext
      intro i
      exact Fin.ext rfl
    rw [hCast]
    exact (original.roundEval_eq_of_place L hPlace split tracks node member k).trans hE⟩
  have transfer (b w : ℕ) (hb : L.base = b) (hw : mbqcPlanVertices L.plans = w) (hwFit : b+w ≤ ambient) :
      cmd.PlacedOn (wireOffset b hwFit) := by
    subst b w
    exact hEmbed
  exact ⟨cmd,hCap.2.trans hReports,rfl,transfer base width hBase hWidth fit⟩

/-- On an accepted continuation each prefix has a live native state and
its actual command has the same compact placement. -/
theorem acceptedPrefix_placedOn {v depth ambient base width : ℕ} (R : NativeCCZRun v depth ambient)
    (fit : base+width ≤ ambient) (hLayout : R.HasActiveLayout base width)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (first cap k gates reports : ℕ) (tr : List (Str × Str))
    (hFull : (R.stateAt split tracks first cap tr).isSome = true)
    (hRound : (tr.take k).length-first < R.horizon)
    (hGates : 195*(3*7^v) ≤ gates) (hReports : 36*(3*7^v) ≤ reports) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      ((R.stateAt split tracks first cap (tr.take k)).map
        (R.command split tracks ((tr.take k).length-first) gates reports hRound)).getD [] =
          NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧
      cmd.PlacedOn (wireOffset base fit) := by
  have h := R.stateAt_prefix_isSome split tracks first cap k tr hFull
  cases he : R.stateAt split tracks first cap (tr.take k) with
  | none => simp [he] at h
  | some q =>
    rw [Option.map_some,Option.getD_some]
    exact R.command_placedOn fit hLayout split tracks _ gates reports hRound q hGates hReports

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
