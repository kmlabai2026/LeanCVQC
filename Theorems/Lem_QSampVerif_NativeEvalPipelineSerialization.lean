import Theorems.Lem_QSampVerif_NativeEvalPaddedStep
import Theorems.Lem_QSampVerif_NativeEvalSerialization
import Theorems.Lem_QSampVerif_BoundedStackPaddedSerialization
import Theorems.Lem_QSampVerif_NativeCopySerialization

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeRoundSerializer NativeProgramEncoding
open BoundedStackExecution UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

def Layout.embed {n m gates reports k : ℕ} (L : Layout m n gates reports) (e : Fin m ↪ Fin k) :
    Layout k n gates reports where
  program := L.program.trans e
  readout := L.readout.trans e
  dataAgreement j := congrArg e (L.dataAgreement j)
  disjointBanks g r h := L.disjointBanks g r (e.injective h)

theorem Layout.circuit_embed {n m gates reports k : ℕ} (L : Layout m n gates reports) (e : Fin m ↪ Fin k) :
    circuit (L.embed e) = Steane.embedCircuit e (circuit L) := by
  simp only [circuit, Layout.embed, Steane.embedCircuit, List.map_append, List.map_map, Function.comp_def]
  have he {q : ℕ} (f : Fin q ↪ Fin m) (ls : List (Instr q)) :
      ls.map (Steane.embedInstr (f.trans e)) = ls.map (fun g => Steane.embedInstr e (Steane.embedInstr f g)) := by
    apply List.map_congr_left
    intro g _
    cases g <;> rfl
  congr 1
  · exact List.map_congr_left (fun ls _ => he L.program ls)
  · exact List.map_congr_left (fun ls _ => he L.readout ls)

/-- Bounds for the complete padded classical-to-quantum evaluation pipeline. -/
structure PipelineBounds where
  cap : ℕ
  time : ℕ
  data : ℕ
  gates : ℕ
  reports : ℕ
  fits : gates * NativeProgramCode.recordWidth data + reports * data ≤ cap

abbrev PipelineBounds.evalWidth (d : PipelineBounds) : ℕ := width d.data d.gates d.reports

def pipelineArgs (d : PipelineBounds) : Fin 5 → ℕ :=
  ![d.cap, d.time, d.data, d.gates, d.reports]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev PipelineBounds.compilerWidth (d : PipelineBounds) := Padded.width A d.cap d.time

abbrev PipelineBounds.width (d : PipelineBounds) := d.compilerWidth A + d.evalWidth

def PipelineBounds.layout (d : PipelineBounds) : Layout (d.width A) d.data d.gates d.reports :=
  (contiguous d.data d.gates d.reports).embed (Fin.natAddEmb (d.compilerWidth A))

/-- The classical compiler occupies a fresh prefix, preserving the original
quantum data bank and both interpreter workspaces. -/
def PipelineBounds.compilerWires (d : PipelineBounds) : CompilerWires (d.layout A) (d.compilerWidth A) d.cap where
  localBank := Fin.castAddEmb d.evalWidth
  paddedOutput := Padded.outputWire A d.cap d.time
  offGate i j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = d.compilerWidth A + _ at he
    have hi := i.isLt
    omega
  offReadout i j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = d.compilerWidth A + _ at he
    have hi := i.isLt
    omega

def PipelineBounds.circuit (d : PipelineBounds) : Layered (d.width A) :=
  (d.compilerWires A).circuit d.fits (Padded.circuit A d.cap d.time)

theorem compilerWidth_hasProgram {k : ℕ} {cap time : (Fin k → ℕ) → ℕ}
    (hc : HasProgram cap) (ht : HasProgram time) :
    HasProgram (fun a => Padded.width A (cap a) (time a)) := by
  have hCount := fieldCount_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hc
  have hSlots := mul (constant 2) hc
  have hOut := add hCount (interpreterWidth_hasProgram hSlots hSlots (constant 2))
  exact add (add (Padded.inputWidth_hasProgram A hc) (Padded.historyWidth_hasProgram A hc ht)) hOut

private abbrev outputBase (cap time : ℕ) :=
  inputCodecWidth A cap + historyWidth A.tm.m cap time + fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

private theorem outputBase_hasProgram {k : ℕ} {cap time : (Fin k → ℕ) → ℕ}
    (hc : HasProgram cap) (ht : HasProgram time) :
    HasProgram (fun a => outputBase A (cap a) (time a)) :=
  add (add (Padded.inputWidth_hasProgram A hc) (Padded.historyWidth_hasProgram A hc ht))
    (fieldCount_hasProgram hc)

private theorem record_number (n slots bits : ℕ) (j : Fin (slots * bits)) :
    (NativeProgramInterpreter.recordWire n slots bits (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val =
      n + j.val := by
  let q : Fin slots × Fin bits := finProdFinEquiv.symm j
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  change q.2.val + bits * q.1.val = j.val at h
  change n + q.1.val * bits + q.2.val = n + j.val
  rw [Nat.mul_comm q.1.val]
  omega

private abbrev gateCount (n gates : ℕ) := gates * NativeProgramCode.recordWidth n
private abbrev readoutCount (n reports : ℕ) := reports * n

private def transferCount (readout : Bool) (n gates reports : ℕ) : ℕ :=
  if readout then readoutCount n reports else gateCount n gates

private def transferLayout (d : PipelineBounds) (readout : Bool) :
    NativeWireGather.Layout (d.width A) (gateCount d.data d.gates + readoutCount d.data d.reports)
      (transferCount readout d.data d.gates d.reports) :=
  match readout with
  | false => gateLoad ((d.compilerWires A).loader d.fits)
  | true => addressLoad ((d.compilerWires A).loader d.fits)

private def transferSource (d : PipelineBounds) :
    (readout : Bool) → Fin (transferCount readout d.data d.gates d.reports) →
      Fin (gateCount d.data d.gates + readoutCount d.data d.reports)
  | false, j => Fin.castAdd _ j
  | true, j => Fin.natAdd _ j

private theorem transferRoute (d : PipelineBounds) (isReadout : Bool)
    (j : Fin (transferCount isReadout d.data d.gates d.reports)) :
    (transferLayout A d isReadout).route j = some (transferSource d isReadout j) := by
  cases isReadout <;> rfl

private theorem transferSource_number (d : PipelineBounds) (isReadout : Bool)
    (j : Fin (transferCount isReadout d.data d.gates d.reports)) :
    ((transferLayout A d isReadout).input (transferSource d isReadout j)).val =
      outputBase A d.cap d.time + (2 * (if isReadout then gateCount d.data d.gates + j.val else j.val) + 1) := by
  let pre := inputCodecWidth A d.cap + historyWidth A.tm.m d.cap d.time
  let fields := fieldCount A.tm.Γ A.tm.Λ A.tm.σ d.cap
  cases isReadout
  · change pre + (fields + (2 * j.val + 1)) = pre + fields + (2 * j.val + 1)
    omega
  · let q := gateCount d.data d.gates + j.val
    change pre + (fields + (2 * q + 1)) = pre + fields + (2 * q + 1)
    omega

private theorem transferDest_number (d : PipelineBounds) (isReadout : Bool)
    (j : Fin (transferCount isReadout d.data d.gates d.reports)) :
    ((transferLayout A d isReadout).output j).val =
      d.compilerWidth A +
        (if isReadout then d.data + d.reports + j.val + (NativeProgramCode.width d.data d.gates - d.data)
          else d.data + j.val) := by
  cases isReadout
  · change Fin (gateCount d.data d.gates) at j
    change d.compilerWidth A + (NativeProgramInterpreter.recordWire d.data d.gates (NativeProgramCode.recordWidth d.data)
      (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val = d.compilerWidth A + (d.data + j.val)
    rw [record_number]
  · change Fin (readoutCount d.data d.reports) at j
    let i := NativeProgramInterpreter.recordWire (d.data + d.reports) d.reports d.data
      (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    change d.compilerWidth A + (if i.val < d.data then i.val else i.val + (NativeProgramCode.width d.data d.gates - d.data)) =
      d.compilerWidth A + (d.data + d.reports + j.val + (NativeProgramCode.width d.data d.gates - d.data))
    have he : i.val = d.data + d.reports + j.val := record_number (d.data + d.reports) d.reports d.data j
    rw [he, if_neg (by omega)]

private theorem transfer_polytime (isReadout : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers (NativeWireGather.circuit (transferLayout A d isReadout))) := by
  let c (a : Fin 5 → ℕ) := transferCount isReadout (a 2) (a 3) (a 4)
  let e (d : PipelineBounds) (j : Fin (c (pipelineArgs d))) :=
    let g := transferLayout A d isReadout
    let i := transferSource d isReadout j
    NativeWireGather.pairEmbedding (g.input i) (g.output j) (g.disjoint i j)
  have hCount : HasProgram c := by
    cases isReadout
    · exact mul (argument 3) (add (constant 5) (add (argument 2) (argument 2)))
    · exact mul (argument 4) (argument 2)
  let g (a : Fin 6 → ℕ) := gateCount (a 2) (a 3)
  let shift (a : Fin 6 → ℕ) := Padded.width A (a 0) (a 1)
  let out (a : Fin 6 → ℕ) := outputBase A (a 0) (a 1)
  let source (a : Fin 6 → ℕ) := out a + (2 * (if isReadout then g a + a 5 else a 5) + 1)
  let dest (a : Fin 6 → ℕ) := shift a +
    (if isReadout then a 2 + a 4 + a 5 + (NativeProgramCode.width (a 2) (a 3) - a 2) else a 2 + a 5)
  let value (b : Fin 2) := if b = 0 then source else dest
  have hGate : HasProgram g := mul (argument 3) (add (constant 5) (add (argument 2) (argument 2)))
  have hShift : HasProgram shift := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hOut : HasProgram out := outputBase_hasProgram A (argument 0) (argument 1)
  have hValue (b : Fin 2) : HasProgram (value b) := by
    fin_cases b
    · cases isReadout
      · exact add hOut (add (mul (constant 2) (argument 5)) (constant 1))
      · exact add hOut (add (mul (constant 2) (add hGate (argument 5))) (constant 1))
    · cases isReadout
      · exact add hShift (add (argument 2) (argument 5))
      · exact add hShift (add (add (add (argument 2) (argument 4)) (argument 5))
          (sub (programWidth_hasProgram (argument 2) (argument 3)) (argument 2)))
  have he (d : PipelineBounds) (j : Fin (c (pipelineArgs d))) (b : Fin 2) :
      value b (Fin.snoc (pipelineArgs d) j.val) = (e d j b).val := by
    fin_cases b
    · change _ = ((transferLayout A d isReadout).input (transferSource d isReadout j)).val
      exact (transferSource_number A d isReadout j).symm
    · change _ = ((transferLayout A d isReadout).output j).val
      exact (transferDest_number A d isReadout j).symm
  obtain ⟨f, hf, hs⟩ := NativeCopySerialization.circuit_polytime pipelineArgs hCount e value hValue he
  refine ⟨f, hf, fun d => (hs d).trans ?_⟩
  have h := NativeCopySerialization.circuit_eq_gather_map (transferLayout A d isReadout)
    (transferSource d isReadout) (transferRoute A d isReadout)
  exact congrArg (fun c => encCirc (singletonLayers c)) h

private theorem flatten_singletons {n : ℕ} (p : Layered n) :
    (singletonLayers p).flatten = p.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' p.flatten

private theorem flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n) :
    (Steane.embedCircuit e p).flatten = p.flatten.map (Steane.embedInstr e) := by
  rw [Steane.embedCircuit, List.map_flatten]

private theorem place_polytime {D : Type} {k : ℕ} {n m : D → ℕ} (args : D → Fin k → ℕ)
    (p : ∀ d, Layered (n d)) (e : ∀ d, Fin (n d) ↪ Fin (m d))
    (base : (Fin k → ℕ) → ℕ) (hBase : HasProgram base)
    (hFits : ∀ d, base (args d) + n d ≤ m d)
    (he : ∀ d i, (e d i).val = base (args d) + i.val)
    (hC : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (p d))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (Steane.embedCircuit (e d) (p d))) := by
  obtain ⟨f, hf, hs⟩ := hC
  obtain ⟨b, hb, hbSpec⟩ := hBase
  obtain ⟨shift, hShift, hShiftSpec⟩ := offsetCircuit_polytime
  refine ⟨shift ∘ (fun w => tup [b w, f w]), hShift.comp (hb.tup2 hf), fun d => ?_⟩
  change shift (tup [b (input (args d)), f (input (args d))]) = _
  rw [hbSpec, hs, hShiftSpec _ _ _ (hFits d)]
  have hE : wireOffset (base (args d)) (hFits d) = e d := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact (he d i).symm
  rw [hE]
  apply congrArg encCirc
  change ((Steane.embedCircuit (e d) (singletonLayers (p d))).flatten.map (fun g => [g])) =
    (Steane.embedCircuit (e d) (p d)).flatten.map (fun g => [g])
  rw [flatten_embed, flatten_singletons, ← flatten_embed]

private theorem placedCompiler_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers
        (Steane.embedCircuit (d.compilerWires A).localBank (Padded.circuit A d.cap d.time))) := by
  obtain ⟨code, hCode, hc⟩ := Padded.circuit_polytime A
  let fields (i : Fin 2) (a : Fin 5 → ℕ) := ![a 0, a 1] i
  have hFields (i : Fin 2) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
  obtain ⟨pack, hPack, hp⟩ := repack_polytime fields hFields
  apply place_polytime pipelineArgs (fun d => Padded.circuit A d.cap d.time)
    (fun d => (d.compilerWires A).localBank) (fun _ => 0) (constant 0)
  · intro d
    change 0 + d.compilerWidth A ≤ d.compilerWidth A + d.evalWidth
    omega
  · intro d j
    change j.val = 0 + j.val
    omega
  · refine ⟨code ∘ pack, hCode.comp hPack, fun d => ?_⟩
    change code (pack (input (pipelineArgs d))) = _
    rw [hp]
    exact hc d.cap d.time

private theorem placedInterpreter_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers (circuit (d.layout A))) := by
  obtain ⟨code, hCode, hc⟩ := circuit_polytime
  let fields (i : Fin 3) (a : Fin 5 → ℕ) := ![a 2, a 3, a 4] i
  have hFields (i : Fin 3) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 2
    · exact argument 3
    · exact argument 4
  obtain ⟨pack, hPack, hp⟩ := repack_polytime fields hFields
  let prefixWidth (a : Fin 5 → ℕ) := Padded.width A (a 0) (a 1)
  have hWidth : HasProgram prefixWidth := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hCodeAt : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) =
        encCirc (singletonLayers (circuit (contiguous d.data d.gates d.reports))) := by
    refine ⟨code ∘ pack, hCode.comp hPack, fun d => ?_⟩
    change code (pack (input (pipelineArgs d))) = _
    rw [hp]
    exact hc d.data d.gates d.reports
  obtain ⟨f, hf, hs⟩ := place_polytime pipelineArgs
    (fun d => circuit (contiguous d.data d.gates d.reports)) (fun d => Fin.natAddEmb (d.compilerWidth A))
    prefixWidth hWidth (fun _ => le_rfl) (fun _ _ => rfl) hCodeAt
  refine ⟨f, hf, fun d => ?_⟩
  rw [hs, PipelineBounds.layout, Layout.circuit_embed]

private def parts (d : PipelineBounds) : List (Layered (d.width A)) :=
  [singletonLayers (Steane.embedCircuit (d.compilerWires A).localBank (Padded.circuit A d.cap d.time)),
   singletonLayers (NativeWireGather.circuit (transferLayout A d false)),
   singletonLayers (NativeWireGather.circuit (transferLayout A d true)),
   singletonLayers (circuit (d.layout A))]

/-- The padded classical compiler, both program transfer banks, and the shared
native Eval interpreter are one uniformly generated fixed circuit. -/
theorem pipelineCircuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = encCirc (singletonLayers (d.circuit A)) := by
  obtain ⟨compiler, hCompiler, hC⟩ := placedCompiler_polytime A
  obtain ⟨gate, hGate, hG⟩ := transfer_polytime A false
  obtain ⟨readout, hReadout, hR⟩ := transfer_polytime A true
  obtain ⟨interpreter, hInterpreter, hI⟩ := placedInterpreter_polytime A
  let fs := [compiler, gate, readout, interpreter]
  have hTuple : PolyTimeComputable (fun w => tup (fs.map fun f => f w)) := by
    apply tuple_polytime
    intro f hf
    simp [fs] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hCompiler
    · exact hGate
    · exact hReadout
    · exact hInterpreter
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ (fun w => tup (fs.map fun f => f w)), hJoin.comp hTuple, fun d => ?_⟩
  have hFrame : tup (fs.map fun f => f (input (pipelineArgs d))) = tup ((parts A d).map encCirc) := by
    simp [fs, parts, hC, hG, hR, hI]
  change join (tup (fs.map fun f => f (input (pipelineArgs d)))) = _
  rw [hFrame, hj]
  have hFlat : (parts A d).flatten.flatten = (d.circuit A).flatten := by
    simp only [parts, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append, flatten_singletons,
      PipelineBounds.circuit, CompilerWires.circuit, Loader.circuit, transferLayout, List.append_assoc]
    rfl
  simp only [singletonLayers, hFlat]

def PipelineBounds.inputWire (d : PipelineBounds) : Fin (2 * d.cap) ↪ Fin (d.width A) :=
  (Padded.inputWire A d.cap d.time).trans (d.compilerWires A).localBank

def PipelineBounds.roundStep (d : PipelineBounds) : RoundStep (d.width A) where
  inW := List.ofFn (d.inputWire A)
  circ := singletonLayers (d.circuit A)
  outW := List.ofFn (reportWire (d.layout A))

def PipelineBounds.prover (d : PipelineBounds) : Prover :=
  ⟨d.width A, [d.roundStep A]⟩

private theorem normalizedProver_valid {n inputs reports : ℕ}
    (inputWire : Fin inputs ↪ Fin n) (outWire : Fin reports ↪ Fin n) (p : Layered n) :
    (⟨n, [⟨List.ofFn inputWire, singletonLayers p, List.ofFn outWire⟩]⟩ : Prover).Valid := by
  intro w hw
  have hw' := List.mem_singleton.mp hw
  subst w
  exact ⟨List.nodup_ofFn_ofInjective inputWire.injective,
    List.nodup_ofFn_ofInjective outWire.injective, singletonLayers_layerOk _⟩

set_option maxHeartbeats 3000000 in
theorem PipelineBounds.prover_valid (d : PipelineBounds) : (d.prover A).Valid := by
  unfold PipelineBounds.prover PipelineBounds.roundStep
  exact normalizedProver_valid (d.inputWire A) (reportWire (d.layout A)) (d.circuit A)

private theorem pipelineInput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = wireList (List.ofFn (d.inputWire A)) := by
  have hCount : HasProgram (fun a : Fin 5 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  exact NativeDynamicWireList.wireList_polytime pipelineArgs hCount (fun d => d.inputWire A)
    (fun a => a 5) (argument 5) (fun _ _ => rfl)

private theorem pipelineOutput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = wireList (List.ofFn (reportWire (d.layout A))) := by
  let offset (a : Fin 6 → ℕ) := Padded.width A (a 0) (a 1)
  let gap (a : Fin 6 → ℕ) := NativeProgramCode.width (a 2) (a 3) - a 2
  let address (a : Fin 6 → ℕ) := offset a + (a 2 + a 5 + gap a)
  have hOffset : HasProgram offset := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hGap : HasProgram gap := sub (programWidth_hasProgram (argument 2) (argument 3)) (argument 2)
  have hAddress : HasProgram address := add hOffset (add (add (argument 2) (argument 5)) hGap)
  refine NativeDynamicWireList.wireList_polytime pipelineArgs (argument (k := 5) 4)
    (fun d => reportWire (d.layout A)) address hAddress (fun d i => ?_)
  change d.compilerWidth A + (d.data + i.val + (NativeProgramCode.width d.data d.gates - d.data)) =
    d.compilerWidth A + (if d.data + i.val < d.data then d.data + i.val
      else d.data + i.val + (NativeProgramCode.width d.data d.gates - d.data))
  rw [if_neg (by omega)]

/-- The complete padded Eval round has the published prover encoding, including
its fixed input bank, persistent width, native circuit, and ordered report bank. -/
theorem pipelineProver_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : PipelineBounds,
      f (input (pipelineArgs d)) = (d.prover A).encode := by
  obtain ⟨ins, hIn, hi⟩ := pipelineInput_polytime A
  obtain ⟨outs, hOut, ho⟩ := pipelineOutput_polytime A
  obtain ⟨code, hCode, hc⟩ := pipelineCircuit_polytime A
  have hCompiler := compilerWidth_hasProgram A (argument (k := 5) 0) (argument (k := 5) 1)
  have hInterp := width_hasProgram (argument (k := 5) 2) (argument (k := 5) 3) (argument (k := 5) 4)
  obtain ⟨size, hSize, hSizeSpec⟩ := add hCompiler hInterp
  let round := fun w => tup [ins w, code w, outs w]
  have hRound : PolyTimeComputable round := by
    have h := tuple_polytime [ins, code, outs] (by
      intro f hf
      simp at hf
      rcases hf with rfl | rfl | rfl
      · exact hIn
      · exact hCode
      · exact hOut)
    exact h
  refine ⟨fun w => tup [size w, selfDelim (round w)], hSize.tup2 (StringTransducers.selfDelim_polytime.comp hRound),
    fun d => ?_⟩
  simp [round, PipelineBounds.prover, PipelineBounds.roundStep, Prover.encode, hSizeSpec, hi, ho, hc]
  simp [pipelineArgs, PipelineBounds.width, tup]

/-- Computable padded bounds supply an actual QPT family under the published
round interface for the complete coherent Eval pipeline. -/
theorem pipelineProver_qpt (family : ℕ → TargetCircuit → PipelineBounds)
    (hFamily : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input (pipelineArgs (family lam C))) :
    IsQPTProver (fun lam C => (family lam C).prover A) := by
  obtain ⟨bounds, hBounds, hb⟩ := hFamily
  obtain ⟨prover, hProver, hp⟩ := pipelineProver_polytime A
  refine ⟨fun lam C => PipelineBounds.prover_valid A (family lam C),
    prover ∘ bounds, hProver.comp hBounds, fun lam C => ?_⟩
  simp [hb, hp]

end

end QSampVerif.NativeEvalProgram
