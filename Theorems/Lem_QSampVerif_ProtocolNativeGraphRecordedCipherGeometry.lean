import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCopyProduct

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 13200

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev W := NativeMeasuredWord

variable {P : Prover} {p q : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

private theorem padTape_cast_count {m : ℕ → ℕ} {a b : ℕ} (h : a = b) (label : ∀ j, W (m j) × W (m j)) :
    cast (congrArg (FutureUseMasks m 0) h) (MBQCOriginalCopyChoices.padTape label 0 a) =
      MBQCOriginalCopyChoices.padTape label 0 b := by
  subst b
  rfl

private theorem frame_cast_count {a b : ℕ} (h : a = b) (frame : ℕ → Bool) :
    cast (congrArg (MBQCOriginalCopyChoices (fun _ => Bool) 0) h) (MBQCOriginalCopyChoices.ofFunction frame 0 a) =
      MBQCOriginalCopyChoices.ofFunction frame 0 b := by
  subst b
  rfl

private theorem fixedTerminal_at_count (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (c : ∀ i : Fin p.length, 0 < p[i].shape.columns) (u : MBQCOriginalRosterCoherentSide P.n p S 0)
    {count : ℕ} (hc : count = r.count) (hEnd : mbqcPlanEdgeRounds p ≤ physicalReadPathEnd 0 count)
    (mask : FutureUseMasks r.width 0 count) (frame : MBQCOriginalCopyChoices (fun _ => Bool) 0 count)
    (hMask : cast (congrArg (FutureUseMasks r.width 0) hc) mask = r.masks)
    (hFrame : cast (congrArg (MBQCOriginalCopyChoices (fun _ => Bool) 0) hc) frame = r.frames) :
    let v := mbqcOriginalDecodedWordsRun r.width r.advance 0 count mask
      (MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (r.width j))) 0 count) frame u
    (r.response * v.cipher.submatrix id (mbqcOriginalRosterTerminalFlatEquiv p S hEnd c).symm) *
      mbqcOriginalTerminalBankUndo r.correction = r.matrix c (r.fixed u) ∧
    mbqcOriginalRosterTerminalFlatCharacters p hEnd c v.charge =
      mbqcOriginalRosterTerminalFlatCharacters p r.last_ge c (r.fixed u).charge := by
  subst count
  change mask = r.masks at hMask
  change frame = r.frames at hFrame
  rw [hMask,hFrame]
  exact ⟨rfl,rfl⟩

private theorem flatCharacters_geometry {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanEdgeRounds p ≤ k) (hq : mbqcPlanEdgeRounds q ≤ k)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (f : MBQCOriginalRosterCharacters p k) :
    mbqcOriginalRosterTerminalFlatCharacters q hq cq (mbqcOriginalRosterGeometryCharacters h k f) =
      mbqcOriginalRosterTerminalFlatCharacters p hp cp f ∘ (mbqcOriginalRosterGeometryRows h).symm := by
  let rows := mbqcOriginalRosterGeometryRows h
  funext a
  obtain ⟨⟨i,a⟩,rfl⟩ := rows.surjective a
  let j := mbqcOriginalRosterGeometryCopies h i
  let row : Fin p[i].shape.rows ≃ Fin q[j].shape.rows :=
    finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
  let E := mbqcOriginalRosterTerminalVertex p hp i (cp i)
  let F := mbqcOriginalRosterTerminalVertex q hq j (cq j)
  have hVertex : mbqcOriginalRosterGeometryVertex h k i (E.symm a) = F.symm (row a) := by
    apply F.injective
    have hRow : F (mbqcOriginalRosterGeometryVertex h k i (E.symm a)) = row (E (E.symm a)) :=
      mbqcOriginalRosterGeometryTerminalVertex h hp hq i (cp i) (cq j) (E.symm a)
    exact hRow.trans ((congrArg row (E.apply_symm_apply a)).trans (F.apply_symm_apply (row a)).symm)
  change _ = (mbqcOriginalRosterTerminalFlatCharacters p hp cp f) (rows.symm (rows ⟨i,a⟩))
  rw [rows.symm_apply_apply]
  change (mbqcOriginalRosterGeometryCharacters h k f) j (F.symm (row a)) = f i (E.symm a)
  rw [mbqcOriginalRosterGeometryCharacters_apply,← hVertex,Function.comp_apply,Equiv.symm_apply_apply]

/-- The actual terminal rectangular operator, including the original
terminal response and public inverse, is the same on every ranked
roster with the same raw record and marked physical charge. -/
theorem fixedTerminal_geometry (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cp : ∀ i : Fin p.length, 0 < p[i].shape.columns) (cq : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (v : MBQCOriginalRosterCoherentSide P.n q S 0)
    (hCipher : u.cipher = v.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S 0))
    (hCharge : mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge) :
    let t := r.transport h
    let E := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows h) (Equiv.refl Bool)).prodCongr (Equiv.refl S)
    r.matrix cp (r.fixed u) = (t.matrix cq (t.fixed v)).submatrix id E ∧
    mbqcOriginalRosterTerminalFlatCharacters q t.last_ge cq (t.fixed v).charge =
      mbqcOriginalRosterTerminalFlatCharacters p r.last_ge cp (r.fixed u).charge ∘ (mbqcOriginalRosterGeometryRows h).symm := by
  intro t E
  let mode₁ (i : Fin p.length) := p[i].choice.mode
  let mode₂ (i : Fin q.length) := q[i].choice.mode
  let step (j : ℕ) := nativePacketProverStep P (start+j)
  let hc : r.count = t.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  let hw : r.width = t.width :=
    funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap mode₁ mode₂ step)
  let mask := cast (congrArg (fun m => FutureUseMasks m 0 r.count) hw) r.masks
  let z₁ := MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (r.width j))) 0 r.count
  let z₂ := MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (t.width j))) 0 r.count
  let hEnd : mbqcPlanEdgeRounds q ≤ r.last := Eq.mp (congrArg (· ≤ r.last) hc) r.last_ge
  have hMask : cast (congrArg (FutureUseMasks t.width 0) hc) mask = t.masks := by
    have hLift : mask = MBQCOriginalCopyChoices.padTape t.label 0 r.count :=
      mbqcOriginalRosterPublicPauliLift_geometry (S := S) h cap mode₁ mode₂ step r.pauli 0 r.count
    rw [hLift]
    exact padTape_cast_count hc t.label
  have hFrame : cast (congrArg (MBQCOriginalCopyChoices (fun _ => Bool) 0) hc) r.frames = t.frames :=
    frame_cast_count hc r.frame
  let rhs := mbqcOriginalDecodedWordsRun t.width t.advance 0 r.count mask z₂ r.frames v
  let H := (t.response * rhs.cipher.submatrix id (mbqcOriginalRosterTerminalFlatEquiv q S hEnd cq).symm) *
      mbqcOriginalTerminalBankUndo t.correction
  have hBase := mbqcOriginalRosterGraphTerminal_referenceGeometry P h cap start mode₁ mode₂ cp cq
    r.raw r.terminal u v hCipher hCharge (0 : Matrix S S ℂ) r.angles r.masks z₁ z₂ r.frames r.correction
  have hMatrix : r.matrix cp (r.fixed u) = H.submatrix id E := hBase.1
  have hChargeEnd : mbqcOriginalRosterGeometryCharacters h r.last (r.fixed u).charge = rhs.charge := hBase.2.2
  have hAt := fixedTerminal_at_count t cq v hc hEnd mask r.frames hMask hFrame
  constructor
  · exact hMatrix.trans (congrArg (fun G : Matrix (Qubits P.n) ((Rows q → Bool) × S) ℂ => G.submatrix id E) hAt.1)
  · rw [← hAt.2,← hChargeEnd]
    exact flatCharacters_geometry h r.last_ge hEnd cp cq (r.fixed u).charge

end

end QSampVerif.MBQCOriginalRankedGraphRecord
