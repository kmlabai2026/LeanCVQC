import Theorems.Lem_QSampVerif_NativeEvalPipelineSerialization
import Theorems.Lem_QSampVerif_NativeDynamicWireList
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing UnaryTupleArithmetic HonestSourceEval NativeRoundSerializer BoundedStackExecution
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- An Eval round shares the old data core. Its classical compiler,
program records, readout wires and all scratch use a fresh interval. -/
structure SharedPipelinePlacement where
  bounds : PipelineBounds
  ambient : ℕ
  fresh : ℕ
  afterData : bounds.data ≤ fresh
  fits : fresh+(bounds.width A-bounds.data) ≤ ambient

private theorem PipelineBounds.sharedDataFits (d : PipelineBounds) :
    d.compilerWidth A+d.data ≤ d.width A := by
  change d.compilerWidth A+d.data ≤ d.compilerWidth A+
    (NativeProgramCode.width d.data d.gates + (NativeProgrammableReadout.width d.data d.reports-d.data))
  have h := Nat.le_add_right (NativeProgramCode.width d.data d.gates)
    (NativeProgrammableReadout.width d.data d.reports-d.data)
  have hb : d.data ≤ NativeProgramCode.width d.data d.gates := by
    change d.data ≤ d.data+d.gates*NativeProgramCode.recordWidth d.data+NativeProgramCode.recordWidth d.data+5
    omega
  exact Nat.add_le_add_left (hb.trans h) _

/-- Place the pipeline's middle data register on the original core prefix
and preserve the order of both remaining parts in the fresh interval. -/
def SharedPipelinePlacement.wires (R : SharedPipelinePlacement A) : Fin (R.bounds.width A) ↪ Fin R.ambient where
  toFun i := ⟨if i.val < R.bounds.compilerWidth A then R.fresh+i.val
    else if i.val < R.bounds.compilerWidth A+R.bounds.data then i.val-R.bounds.compilerWidth A
    else R.fresh+(i.val-R.bounds.data),by
    have h1 := R.bounds.sharedDataFits A
    have h2 := R.fits
    have h3 := R.afterData
    have h4 := i.isLt
    split
    · omega
    · split <;> omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    change (if i.val < R.bounds.compilerWidth A then R.fresh+i.val
      else if i.val < R.bounds.compilerWidth A+R.bounds.data then i.val-R.bounds.compilerWidth A else R.fresh+(i.val-R.bounds.data)) =
      (if j.val < R.bounds.compilerWidth A then R.fresh+j.val
        else if j.val < R.bounds.compilerWidth A+R.bounds.data then j.val-R.bounds.compilerWidth A else R.fresh+(j.val-R.bounds.data)) at h
    have hAfter := R.afterData
    split_ifs at h <;> omega

/-- The dynamic Eval round acts on the input core wires at their original
addresses, with no copy of the unknown quantum data. -/
theorem SharedPipelinePlacement.dataWire_val (R : SharedPipelinePlacement A) (i : Fin R.bounds.data) :
    (R.wires A (dataWire (R.bounds.layout A) i)).val = i.val := by
  let c := R.bounds.compilerWidth A
  have hi : (dataWire (R.bounds.layout A) i).val = c+i.val := rfl
  change (if (dataWire (R.bounds.layout A) i).val < c then R.fresh+(dataWire (R.bounds.layout A) i).val
    else if (dataWire (R.bounds.layout A) i).val < c+R.bounds.data then (dataWire (R.bounds.layout A) i).val-c
    else R.fresh+((dataWire (R.bounds.layout A) i).val-R.bounds.data)) = i.val
  rw [hi,if_neg (by omega),if_pos (Nat.add_lt_add_left i.isLt c),Nat.add_sub_cancel_left]

noncomputable def SharedPipelinePlacement.step (R : SharedPipelinePlacement A) : RoundStep R.ambient :=
  remapStep (R.wires A) (R.bounds.roundStep A)

private theorem remapStep_valid {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n) (hi : s.inW.Nodup) (ho : s.outW.Nodup) :
    let t := remapStep e s
    t.inW.Nodup ∧ t.outW.Nodup ∧ ∀ l ∈ t.circ,LayerOk l :=
  ⟨hi.map e.injective,ho.map e.injective,singletonLayers_layerOk _⟩

theorem SharedPipelinePlacement.step_valid (R : SharedPipelinePlacement A) :
    let s := R.step A
    s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ,LayerOk l := by
  intro s
  let d := R.bounds
  let t := d.roundStep A
  have hi : t.inW.Nodup := List.nodup_ofFn_ofInjective (d.inputWire A).injective
  have ho : t.outW.Nodup := List.nodup_ofFn_ofInjective (reportWire (d.layout A)).injective
  exact remapStep_valid (R.wires A) t hi ho

def SharedPipelinePlacement.args (R : SharedPipelinePlacement A) : Fin 6 → ℕ :=
  ![R.bounds.cap,R.bounds.time,R.bounds.data,R.bounds.gates,R.bounds.reports,R.fresh]

private theorem sharedPipelineAddress_program : HasProgram (fun a : Fin 7 → ℕ =>
    let c := Padded.width A (a 0) (a 1)
    if a 6 < c then a 5+a 6
    else if a 6 < c+a 2 then a 6-c
    else a 5+(a 6-a 2)) := by
  have hC := compilerWidth_hasProgram A (argument (0 : Fin 7)) (argument 1)
  exact ifLt (argument 6) hC (add (argument 5) (argument 6))
    (ifLt (argument 6) (add hC (argument 2)) (sub (argument 6) hC) (add (argument 5) (sub (argument 6) (argument 2))))

/-- Serialize a dynamic embedded Eval round from the public bounds of
its preserved data bank and its disjoint private workspace. -/
theorem sharedPipelineRound_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ R : SharedPipelinePlacement A,
      f (input (R.args A)) = roundCode (R.step A) := by
  have hC := compilerWidth_hasProgram A (argument (0 : Fin 6)) (argument 1)
  have hCount := add hC (width_hasProgram (argument 2) (argument 3) (argument 4))
  obtain ⟨wires,hWires,hw⟩ := NativeDynamicWireList.wireList_polytime (SharedPipelinePlacement.args A) hCount
    (fun R => R.wires A) _ (sharedPipelineAddress_program A) (fun _ _ => rfl)
  obtain ⟨pipeline,hPipeline,hp⟩ := pipelineProver_polytime A
  let initial (i : Fin 5) (a : Fin 6 → ℕ) := a (i.castLE (by decide : 5 ≤ 6))
  obtain ⟨headArgs,hHeadArgs,hx⟩ := repack_polytime initial (fun i => argument (i.castLE (by decide)))
  obtain ⟨rounds,hRounds,hr⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨only,hOnly,ho⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨remap,hRemap,he⟩ := remapRoundCode_polytime
  let code := only ∘ rounds ∘ pipeline ∘ headArgs
  have hCode : PolyTimeComputable code := hOnly.comp (hRounds.comp (hPipeline.comp hHeadArgs))
  refine ⟨fun w => remap (tup [wires w,code w]),hRemap.comp (hWires.tup2 hCode),?_⟩
  intro R
  let d := R.bounds
  let w := input (R.args A)
  let step := roundCode (d.roundStep A)
  have hFields : (fun i => initial i (R.args A)) = pipelineArgs d := by
    funext i
    fin_cases i <;> rfl
  have hWidth : headArgs w = input (pipelineArgs d) := (hx (R.args A)).trans (congrArg input hFields)
  have hEncode : (d.prover A).encode = tup [unary (d.width A),tup [step]] := rfl
  have hStep : code w = step := by
    change only (rounds (pipeline (headArgs w))) = _
    rw [hWidth,hp,hEncode,show rounds (tup [unary (d.width A),tup [step]]) = tup [step] from hr ![unary (d.width A),tup [step]]]
    have hOne : tup [step] = tup [] ++ selfDelim step ++ [] := by simp [tup]
    rw [hOne]
    exact ho [] rfl step []
  change remap (tup [wires w,code w]) = _
  rw [show wires w = wireList (List.ofFn (R.wires A)) from hw R,hStep,he]
  rfl

end QSampVerif.NativeEvalProgram
