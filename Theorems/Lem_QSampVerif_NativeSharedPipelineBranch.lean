import Theorems.Lem_QSampVerif_NativeSharedPipelineInput
import Theorems.Lem_QSampVerif_RSPHonestScheduleSupport
import Theorems.Lem_QSampVerif_NativeEvalCompilerMeasure

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeProgramEncoding BoundedStackExecution E261Clock
open NativeFixedTranscript NativeRoundSerializer HNTest.NativeMeasurement
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- An arbitrary data vector with a specified classical basis assignment on
its complementary wires. -/
def dataWithWorkspace {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) (basis : Qubits m) : QState m :=
  fun x => if ∀ j ∉ Set.range e, x j = basis j then φ (x ∘ e) else 0

private theorem loaded_dataWorkspace {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) (w : List (Fin m)) (msg : Str)
    (hMask : ∀ i, xmask w msg (e i) = false) :
    loadX w msg (dataWithWorkspace e φ (fun _ => false)) = dataWithWorkspace e φ (xmask w msg) := by
  funext x
  let y (j : Fin m) := xor (x j) (xmask w msg j)
  have hData : y ∘ e = x ∘ e := by
    funext j
    change xor (x (e j)) (xmask w msg (e j)) = x (e j)
    rw [hMask,Bool.xor_false]
  have hOutside : (∀ j ∉ Set.range e, y j = false) ↔ ∀ j ∉ Set.range e, x j = xmask w msg j := by
    have hXor (p q : Bool) : xor p q = false ↔ p = q := by cases p <;> cases q <;> decide
    exact ⟨fun h j hj => (hXor ..).mp (h j hj),fun h j hj => (hXor ..).mpr (h j hj)⟩
  change (if ∀ j ∉ Set.range e, y j = false then φ (y ∘ e) else 0) = _
  rw [hData]
  exact if_congr hOutside rfl rfl

private theorem embedded_dataWorkspace {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) (basis : Qubits m) (c : Layered n) :
    runLayered (Steane.embedCircuit e c) (dataWithWorkspace e φ basis) = dataWithWorkspace e (runLayered c φ) basis := by
  funext x
  rw [Steane.runEmbedded_apply]
  have hBefore (v : Qubits n) : dataWithWorkspace e φ basis (Steane.replaceBits e x v) =
      if ∀ j ∉ Set.range e, x j = basis j then φ v else 0 := by
    have hData : Steane.replaceBits e x v ∘ e = v := funext (Steane.replaceBits_inside _ _ _)
    have hOutside (j : Fin m) (hj : j ∉ Set.range e) : Steane.replaceBits e x v j = x j :=
      Steane.replaceBits_outside _ _ _ _ hj
    unfold dataWithWorkspace
    rw [hData]
    exact if_congr (forall_congr' fun j => imp_congr_right fun hj => by rw [hOutside j hj]) rfl rfl
  rw [show (fun v => dataWithWorkspace e φ basis (Steane.replaceBits e x v)) =
    (fun v => if ∀ j ∉ Set.range e, x j = basis j then φ v else 0) from funext hBefore]
  change _ = (if ∀ j ∉ Set.range e, x j = basis j then runLayered c φ (x ∘ e) else 0)
  by_cases h : ∀ j ∉ Set.range e, x j = basis j
  · simp only [if_pos h]
  · simp only [if_neg h,Steane.runLayered_zero]

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The new compiler and report registers contribute a workspace amplitude
that depends only on the message and the observed word. -/
def PipelineBounds.branchWorkspace (d : PipelineBounds) (msg : Str) (reply : Qubits d.reports) : QState (d.width M.toTM2ComputableAux) :=
  let A := M.toTM2ComputableAux
  let L := d.layout A
  let W := d.compilerWires A
  let mask := xmask (List.ofFn (d.inputWire A)) (padEnc msg)
  fun x => runLayered (W.preparation d.fits (Padded.circuit A d.cap d.time))
    (dataWithWorkspace (dataWire L) (fun _ => 1) mask) (reportXorBasis L reply x)

/-- On the exact compiler input bytes, a raw report branch factors into
the direct native data projection and the private workspace amplitude.
The report comparison includes the literal ordering and padding. -/
theorem PipelineBounds.rawResponse_eval (d : PipelineBounds) (c : Layered d.data) (reports : List (Fin d.data))
    (hGates : c.flatten.length ≤ d.gates)
    (hDecoder : f (evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl) =
      rawEvalProgram d.data d.gates d.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl).length ≤ d.time)
    (hBound : (evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl).length + d.time * pushMax M.tm.m ≤ d.cap)
    (φ : QState d.data) (reply : Qubits d.reports) :
    let A := M.toTM2ComputableAux
    let L := d.layout A
    let msg := evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl
    let direct : QState d.data := fun u => if desiredReport reports u = reply then runLayered c φ u else 0
    rawResponse (some (d.roundStep A)) msg (List.ofFn reply) (dataWithWorkspace (dataWire L) φ (fun _ => false)) =
      fun x => direct (x ∘ dataWire L) * d.branchWorkspace M msg reply x := by
  intro A L msg direct
  let e := dataWire L
  let W := d.compilerWires A
  let p := Padded.circuit A d.cap d.time
  let ws := List.ofFn (d.inputWire A)
  let mask := xmask ws (padEnc msg)
  let a := Padded.initialBasis A d.cap d.time msg
  let state := dataWithWorkspace e φ (fun _ => false)
  let ζ := dataWithWorkspace e φ mask
  let unitWorkspace := dataWithWorkspace e (fun _ => 1) mask
  have hMask (i : Fin d.data) : mask (e i) = false := by
    unfold mask ws
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j,hj⟩
    exact W.offGate (Padded.inputWire A d.cap d.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width
      omega) i) hj
  have hLoad : loadX ws (padEnc msg) state = ζ := loaded_dataWorkspace e φ ws (padEnc msg) hMask
  have ready (v : QState d.data) : TagInterpreterReady W a (dataWithWorkspace e v mask) := by
    rw [← loaded_dataWorkspace e v ws (padEnc msg) hMask]
    apply d.loaded_ready A
    apply d.ready_of_outsideDataZero A
    intro x hx j hj
    by_contra h
    apply hx
    exact if_neg (fun he => h (he j hj))
  obtain ⟨b,hp,hOutput⟩ := Padded.circuit_padded_correct M msg d.time d.cap hTime hBound
  have hOut : b ∘ W.paddedOutput = paddedBank d.cap (rawEvalProgram d.data d.gates d.reports (fullEval c reports) le_rfl) :=
    hOutput.trans (congrArg (paddedBank d.cap) hDecoder)
  have hUnit (x : Qubits (d.width A)) (hx : x ∘ W.localBank ≠ a) : unitWorkspace x = 0 := by
    by_contra h
    exact hx ((ready (fun _ => 1) x h).1)
  have hSelected : (fun y => if desiredReport reports (y ∘ e) = reply then
      runLayered (Steane.embedCircuit e c) ζ y else 0) = dataWithWorkspace e direct mask := by
    rw [show runLayered (Steane.embedCircuit e c) ζ = dataWithWorkspace e (runLayered c φ) mask from embedded_dataWorkspace e φ mask c]
    funext y
    unfold dataWithWorkspace
    change (if desiredReport reports (y ∘ e) = reply then
      (if ∀ j ∉ Set.range e, y j = mask j then runLayered c φ (y ∘ e) else 0) else 0) =
      (if ∀ j ∉ Set.range e, y j = mask j then
        (if desiredReport reports (y ∘ e) = reply then runLayered c φ (y ∘ e) else 0) else 0)
    split <;> split <;> simp_all only
  have hProduct : dataWithWorkspace e direct mask = fun y => direct (y ∘ e) * unitWorkspace y := by
    funext y
    simp only [unitWorkspace,dataWithWorkspace]
    split <;> simp
  funext x
  change (if (List.ofFn (reportWire L)).map x = List.ofFn reply then
    runLayered (singletonLayers (W.circuit d.fits p)) (loadX ws (padEnc msg) state) x else 0) = _
  rw [List.map_ofFn,singletonLayers_run,hLoad]
  simp only [List.ofFn_injective.eq_iff]
  have h := W.circuit_selected_padded_state d.fits p a b hp c reports hGates hOut ζ (ready φ) reply x
  change (if x ∘ reportWire L = reply then runLayered (W.circuit d.fits p) ζ x else 0) = _ at h
  rw [h,hSelected,hProduct,W.preparation_data_mul d.fits p a b hp unitWorkspace hUnit direct,reportXorBasis_data]
  rfl

end

end QSampVerif.NativeEvalProgram
