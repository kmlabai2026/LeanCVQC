import Theorems.Lem_QSampVerif_NativeSourceGrowingTape
import Theorems.Lem_QSampVerif_NativeSourceFixedPhase
import Theorems.Lem_QSampVerif_NativeSourcePhaseDyads
import Theorems.Lem_QSampVerif_RSPMarkedDefectPayload
import Theorems.Lem_QSampVerif_RSPMarkedRecordPorts

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open Turing BoundedStackExecution E261Clock NativeTapeTemplate
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Growing the live chart extends only the quantum input. The ordered
record tape and every raw measurement remain in the same coordinates. -/
theorem sourceTapeChartPlacement_withPacket {n m tape : ℕ} (e : Fin n ↪ Fin m)
    (ψ : QState n) (a : Qubits tape) :
    Steane.onRegister (sourceTapeChartPlacement e tape) (withPacket ψ a) =
      withPacket (Steane.onRegister e ψ) a := by
  funext x
  let f := sourceTapeChartPlacement e tape
  have hCore : (x ∘ f) ∘ coreWire n tape = (x ∘ coreWire m tape) ∘ e :=
    funext fun j => congrArg x (sourceTapeChartPlacement_data e j)
  have hTape : (x ∘ f) ∘ packetWire n tape = x ∘ packetWire m tape :=
    funext fun j => congrArg x (sourceTapeChartPlacement_history e j)
  have hRange (j : Fin m) : coreWire m tape j ∈ Set.range f ↔ j ∈ Set.range e := by
    constructor
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.addCases ?_ ?_ i
      · intro k hk
        change f (coreWire n tape k) = coreWire m tape j at hk
        rw [show f (coreWire n tape k) = coreWire m tape (e k) from sourceTapeChartPlacement_data e k] at hk
        exact ⟨k,(coreWire m tape).injective hk⟩
      · intro k hk
        change f (packetWire n tape k) = coreWire m tape j at hk
        have hVal := congrArg Fin.val ((sourceTapeChartPlacement_history e k).symm.trans hk)
        change m+k.val = j.val at hVal
        omega
    · rintro ⟨i,rfl⟩
      exact ⟨coreWire n tape i,sourceTapeChartPlacement_data e i⟩
  have hBlank : Steane.outsideZero f x ↔ Steane.outsideZero e (x ∘ coreWire m tape) := by
    constructor
    · intro h j hj
      exact h _ (fun he => hj ((hRange j).mp he))
    · intro h j
      refine Fin.addCases ?_ ?_ j
      · intro i hi
        exact h i (fun he => hi ((hRange i).mpr he))
      · intro i hi
        exact (hi ⟨packetWire n tape i,sourceTapeChartPlacement_history e i⟩).elim
  change (if Steane.outsideZero f x then withPacket ψ a (x ∘ f) else 0) = _
  simp only [withPacket,Steane.onRegister,hBlank,hCore,hTape]
  split <;> split <;> rfl

/-- Allocate the local phase dispatcher on the newly grown quantum
chart. Its existing diagnosis bits and scratch addresses lie on the
ordered private tape. -/
def nativeSourceTapeDefectLayout (n tape : ℕ) (record : DefectRecordWire ↪ Fin tape)
    (scratch : Fin 42 ↪ Fin tape) (hDisjoint : ∀ i j, record i ≠ scratch j) :
    DefectRecordLayout n (regularTagWidth n+tape) where
  data := coreWire (regularTagWidth n) tape
  record := record.trans (packetWire (regularTagWidth n) tape)
  scratch := scratch.trans (packetWire (regularTagWidth n) tape)
  recordOff i := by
    rintro ⟨j,h⟩
    have hVal := congrArg Fin.val h
    change j.val = regularTagWidth n+(record i).val at hVal
    omega
  scratchOff i := by
    rintro ⟨j,h⟩
    have hVal := congrArg Fin.val h
    change j.val = regularTagWidth n+(scratch i).val at hVal
    omega
  recordScratch i j := fun h => hDisjoint i j ((packetWire (regularTagWidth n) tape).injective h)

/-- The active selector and the decoded thirty-six program bits provide
the actual input addresses for the polarized dispatcher. -/
def nativeSourceTapeDiagnosisPorts {tape : ℕ} (active : Fin tape) (payload : Fin 36 ↪ Fin tape)
    (hActive : ∀ i, active ≠ payload i) : DefectRecordWire ↪ Fin tape where
  toFun := Sum.elim (fun _ => active) (payload ∘ markedDefectPayloadIndex)
  inj' := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (hActive _ h).elim
    · exact (hActive _ h.symm).elim
    · exact congrArg Sum.inr (markedDefectPayloadIndex.injective (payload.injective h))

/-- The old live state stays untouched by diagnosis, and the actual
program outputs select the prescribed phase arm in its new chart. -/
noncomputable def nativeSourceTapeDiagnosisLayout {tape width cap t : ℕ} {f : Str → Str}
    (n : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (hFit : 36 ≤ cap) (active : Fin tape) (scratch : Fin 42 ↪ Fin tape)
    (hActive : active ∉ Set.range L.work) (hScratch : ∀ j, scratch j ∉ Set.range L.work)
    (hApart : ∀ j, active ≠ scratch j) : DefectRecordLayout n (regularTagWidth n+tape) :=
  let payload := markedProgramRecordPorts M L hFit
  let hPayload (i : Fin 36) : payload i ∈ Set.range L.work := ⟨_,rfl⟩
  let record := nativeSourceTapeDiagnosisPorts active payload (fun i he => hActive (he.symm ▸ hPayload i))
  nativeSourceTapeDefectLayout n tape record scratch (fun i j => by
    cases i with
    | inl _ => exact hApart j
    | inr i => exact fun he => hScratch j (he ▸ hPayload (markedDefectPayloadIndex i)))

/-- Decode the recorded original first response and then run the
selected physical phase on its enlarged live chart. -/
noncomputable def nativeSourceTapeDiagnosisCircuit {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (D : DefectRecordLayout n (regularTagWidth n+tape)) (next : RoundStep n) (anchor : Fin 9)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) : Layered (regularTagWidth n+tape+2) :=
  Steane.embedCircuit (coreWire (regularTagWidth n+tape) 2)
    (Steane.embedCircuit (packetWire (regularTagWidth n) tape) (programCircuit M cap t L w)) ++
    D.extractPhaseCircuit next anchor pair z tail

/-- The decoded tape record is fixed before applying the phase to an
arbitrary incoming prover ket. -/
theorem nativeSourceTapeDiagnosisPhase_fixedSeed {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (hFit : 36 ≤ cap) (active : Fin tape) (scratch : Fin 42 ↪ Fin tape)
    (hActive : active ∉ Set.range L.work) (hScratch : ∀ j, scratch j ∉ Set.range L.work)
    (hApart : ∀ j, active ≠ scratch j)
    {S : QFHEScheme} {κ level bits : ℕ} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ level bits)
    (raw : Qubits first.outW.length) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (a : Qubits tape)
    (hInit : ∀ j, a (L.work j) = false) (hReadActive : a active = true) (hBlank : ∀ j, a (scratch j) = false) :
    let payload := markedProgramRecordPorts M L hFit
    let D := nativeSourceTapeDiagnosisLayout n M L hFit active scratch hActive hScratch hApart
    let r : SourceRecord S κ level first := (coins.keygen,coins.encrypt,raw)
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ level first axes decode r))
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
    let circuit := nativeSourceTapeDiagnosisCircuit M L w D next anchor pair z tail
    f (instantiate (a ∘ L.source) w) = markedDefectPayload row →
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap →
    ∃ b : Qubits tape, (∀ j, j ∉ Set.range L.work → b j = a j) ∧ b ∘ payload = markedDefectPayloadBits row ∧
      ∀ input : QState n,
      let ψ := Steane.onRegister (regularTagInputWire n) (response (some first) packet input raw)
      (∀ x : Qubits (regularTagWidth n+tape+1+1),
        ((x ∘ coreWire (regularTagWidth n+tape) 2) ∘ packetWire (regularTagWidth n) tape) ≠ b →
        runLayered circuit (withPacket (n := regularTagWidth n+tape) (packet := 2) (withPacket ψ a) (fun _ => false)) x = 0) ∧
      ∀ x : Qubits (regularTagWidth n+tape+1+1),
        ((x ∘ coreWire (regularTagWidth n+tape) 2) ∘ packetWire (regularTagWidth n) tape) = b →
        x (packetWire (regularTagWidth n+tape) 2 0) = false →
        x (packetWire (regularTagWidth n+tape) 2 1) = true →
        c * runLayered circuit (withPacket (n := regularTagWidth n+tape) (packet := 2) (withPacket ψ a) (fun _ => false)) x =
          runLayered tail (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z r input ∘ retainedLayoutBasis n)
            ((x ∘ coreWire (regularTagWidth n+tape) 2) ∘ D.data) := by
  intro payload D r row packet c circuit hRead hTime hCap
  let prog := Steane.embedCircuit (packetWire (regularTagWidth n) tape) (programCircuit M cap t L w)
  let word := instantiate (a ∘ L.source) w
  obtain ⟨work,hWork⟩ := markedProgramRecord_basis_family M L hFit w word (markedDefectPayloadBits row)
    (List.length_map _) hTime hCap (hRead.trans (markedDefectPayload_eq_ofFn row))
  let b := Steane.replaceBits L.work a work
  obtain ⟨hProg,hDecoded,hKeep⟩ := hWork a hInit rfl
  refine ⟨b,hKeep,hDecoded,?_⟩
  intro input ψ
  let m := regularTagWidth n+tape
  have hProgRun : runLayered prog (withPacket ψ a) = withPacket ψ b :=
    withPacket_compute _ a b hProg ψ
  have hb (j : Fin 42) : b (scratch j) = false := (hKeep _ (hScratch j)).trans (hBlank j)
  have hClean (y : Qubits m) : y ∘ packetWire (regularTagWidth n) tape = b → ¬D.dirtySpace y := by
    intro hy
    have h (j : Fin 42) : y (D.scratch j) = false := (congrFun hy (scratch j)).trans (hb j)
    simp only [DefectRecordLayout.dirtySpace,h,Bool.false_eq_true,or_false,exists_false,not_false_eq_true]
  have hSpace (y : Qubits m) (hd : D.dirtySpace y) : withPacket ψ b y = 0 :=
    if_neg (fun hy => hClean y hy hd)
  have hCompose : runLayered circuit (withPacket (n := m) (packet := 2) (withPacket ψ a) (fun _ => false)) =
      runLayered (D.extractPhaseCircuit next anchor pair z tail)
        (withPacket (n := m) (packet := 2) (withPacket ψ b) (fun _ => false)) := by
    change runLayered (Steane.embedCircuit (coreWire m 2) prog ++ D.extractPhaseCircuit next anchor pair z tail) _ = _
    rw [show ∀ U W : Layered (m+1+1), ∀ σ : QState (m+1+1), runLayered (U++W) σ =
      runLayered W (runLayered U σ) from fun _ _ _ => List.foldl_append ..,withPacket_embed,hProgRun]
  have dataReplacement_preserves_tape (y : Qubits m) (q : Qubits (regularTagWidth n)) :
      Steane.replaceBits D.data y q ∘ packetWire (regularTagWidth n) tape = y ∘ packetWire (regularTagWidth n) tape := by
    funext j
    apply Steane.replaceBits_outside
    rintro ⟨k,hk⟩
    have he := congrArg Fin.val hk
    change k.val = regularTagWidth n+j.val at he
    omega
  constructor
  · intro x hx
    rw [hCompose]
    have hZero (q : Qubits (regularTagWidth n)) :
        withPacket ψ b (Steane.replaceBits D.data (x ∘ coreWire m 2) q) = 0 := by
      apply if_neg
      rw [dataReplacement_preserves_tape]
      exact hx
    exact D.extractPhaseCircuit_support next anchor pair z tail (withPacket ψ b) hSpace x (Or.inr hZero)
  · intro x hx hControl hOutcome
    let y := x ∘ coreWire m 2
    have hXActive : x (coreWire m 2 (D.record (.inl 0))) = true :=
      ((congrFun hx active).trans (hKeep _ hActive)).trans hReadActive
    have hXDecoded (i : (Fin 9 × Fin 3) ⊕ Fin 9) :
        x (coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i) := by
      change ((x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape) (payload (markedDefectPayloadIndex i)) = _
      rw [hx]
      exact (congrFun hDecoded (markedDefectPayloadIndex i)).trans
        (congrArg (fun j => defectRecordBit row (.inr j)) (markedDefectPayloadIndex.symm_apply_apply i))
    have hFiber (d : Qubits (regularTagWidth n)) : withPacket ψ b (Steane.replaceBits D.data y d) = ψ d := by
      simp only [withPacket,dataReplacement_preserves_tape,show y ∘ packetWire (regularTagWidth n) tape = b from hx,if_true]
      exact congrArg ψ (funext fun j => Steane.replaceBits_inside D.data y d j)
    rw [hCompose]
    exact D.extractPhaseCircuit_fixedSeed first next anchor axes decode coins raw input pair z tail (withPacket ψ b)
      hSpace x (hClean y hx) hXActive hXDecoded hControl hOutcome hFiber

end QSampVerif.HNTest.NativeLabel
