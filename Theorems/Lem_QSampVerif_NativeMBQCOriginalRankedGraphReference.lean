import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPreparationReference

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) (k : ℕ) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p k i
private abbrev rawTable := @HNTest.RSPMBQCSharedReplay.mbqcOriginalCoherentCipherHistory.rawTable

namespace mbqcOriginalCoherentCipherHistory

/-- Take the original chronological Pauli tape out of the joint
raw-and-Pauli graph record, preserving every local measured width. -/
def masks {R : ℕ → Type} (m : ℕ → ℕ) : (k count : ℕ) →
    mbqcOriginalCoherentCipherHistory R m k count → FutureUseMasks m k count
  | _, 0, _ => ()
  | k, h+1, (front, tail) => (front.2, masks m (k+1) h tail)

private theorem run_from_tables {X : ℕ → Type*} {R : ℕ → Type} (m : ℕ → ℕ)
    (next : ∀ j, X j → R j → W (m j) × W (m j) → W (m j) → Bool → X (j+1))
    (k count : ℕ) (p : mbqcOriginalCoherentCipherHistory R m k count) (default raw : ∀ j, R j)
    (hRaw : ∀ j, k ≤ j → j < k+count → raw j = rawTable m default k count p j)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k count) (u : X k) :
    p.run m (fun j v r q a => next j v r q 0 a) k count b u =
      mbqcOriginalDecodedWordsRun m (fun j v q d a => next j v (raw j) q d a) k count (p.masks m k count)
        (MBQCOriginalCopyChoices.ofFunction (fun _ => 0) k count) b u := by
  induction count generalizing k with
  | zero => rfl
  | succ count ih =>
    obtain ⟨⟨head,pauli⟩,tail⟩ := p
    obtain ⟨bit,b⟩ := b
    have hHead : raw k = head := by
      simpa [rawTable,HNTest.RSPMBQCSharedReplay.mbqcOriginalCoherentCipherHistory.rawTable]
        using hRaw k le_rfl (by omega)
    have hTail (j : ℕ) (hStart : k+1 ≤ j) (hEnd : j < k+1+count) :
        raw j = rawTable m default (k+1) count tail j := by
      simpa only [rawTable,HNTest.RSPMBQCSharedReplay.mbqcOriginalCoherentCipherHistory.rawTable,
        dif_neg (show k ≠ j by omega)] using hRaw j (by omega) (by omega)
    simp only [run,masks,mbqcOriginalDecodedWordsRun,MBQCOriginalCopyChoices.ofFunction,hHead]
    exact ih (k+1) tail hTail b _

end mbqcOriginalCoherentCipherHistory

namespace MBQCOriginalRankedGraphRecord

variable {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

abbrev Raw (P : Prover) (start : ℕ) (j : ℕ) := Qubits (nativePacketProverStep P (start+j)).outW.length

abbrev Hist (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  mbqcOriginalCoherentCipherHistory (Raw P start) r.width 0 r.count

abbrev Tail (_ : MBQCOriginalRankedGraphRecord P p S cap start) :=
  Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum

private theorem measured_cast_inverse {a b : ℕ} (h : a = b) (x : W a) :
    (Equiv.cast (congrArg W h)).symm (cast (congrArg W h) x) = x :=
  (Equiv.cast (congrArg W h)).symm_apply_apply x

/-- Install one complete original raw/Pauli refinement and terminal
path on the fixed preparation angle, frame and correction tape. -/
def onHistory (r : MBQCOriginalRankedGraphRecord P p S cap start) (f : r.Hist) (t : r.Tail) :
    MBQCOriginalRankedGraphRecord P p S cap start where
  raw := rawTable r.width (fun _ _ => false) 0 r.count f
  angles := r.angles
  pauli j :=
    let w := mbqcOriginalRecordedPauliTable 0 r.count (f.masks r.width 0 r.count) j
    let h := congrArg W (mbqcOriginalRosterCuts_public_width p S cap (fun i => p[i].choice.mode)
      (fun k => nativePacketProverStep P (start+k)) j)
    (cast h w.1, cast h w.2)
  frame := r.frame
  terminal := t
  correction := r.correction

/-- The installed measured path retains exactly its original
chronological Pauli tape, including the empty vertical letters. -/
theorem onHistory_masks (r : MBQCOriginalRankedGraphRecord P p S cap start) (f : r.Hist) (t : r.Tail) :
    (r.onHistory f t).masks = f.masks r.width 0 r.count := by
  let H := f.masks r.width 0 r.count
  have hLabel : (r.onHistory f t).label = mbqcOriginalRecordedPauliTable 0 r.count H := by
    funext j
    let w := mbqcOriginalRecordedPauliTable 0 r.count H j
    let h : r.width j = mbqcOriginalRosterGraphWidth p j :=
      mbqcOriginalRosterCuts_public_width p S cap (fun i => p[i].choice.mode)
        (fun k => nativePacketProverStep P (start+k)) j
    exact Prod.ext (measured_cast_inverse h w.1) (measured_cast_inverse h w.2)
  change MBQCOriginalCopyChoices.padTape (r.onHistory f t).label 0 r.count = H
  rw [hLabel,mbqcOriginalRecordedPauliTable_tape]

private theorem onHistory_fixed (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (f : r.Hist) (t : r.Tail) (u : MBQCOriginalRosterCoherentSide P.n p S 0) :
    let next (j : ℕ) (w : MBQCOriginalRosterCoherentSide P.n p S j)
        (raw : Raw P start j) (q : W (r.width j) × W (r.width j)) (b : Bool) :=
      if hk : j < r.count then
        (mbqcOriginalRosterCuts_coherentLaw (S := S) p hk cap (fun i => p[i].choice.mode)
          (fun k => nativePacketProverStep P (start+k)) raw).nextSide (r.angle j) w q 0 b
      else ⟨0,0,fun _ _ => 0⟩
    (r.onHistory f t).fixed u = f.run r.width next 0 r.count r.frames u := by
  intro next
  let a := r.onHistory f t
  let read j (w : MBQCOriginalRosterCoherentSide P.n p S j)
      (raw : Raw P start j) (q : W (r.width j) × W (r.width j)) (d : W (r.width j)) (b : Bool) :=
    if hk : j < r.count then
      (mbqcOriginalRosterCuts_coherentLaw (S := S) p hk cap (fun i => p[i].choice.mode)
        (fun k => nativePacketProverStep P (start+k)) raw).nextSide (r.angle j) w q d b
    else ⟨0,0,fun _ _ => 0⟩
  change mbqcOriginalDecodedWordsRun r.width (fun j w q d b => read j w (a.raw j) q d b) 0 r.count a.masks
    (MBQCOriginalCopyChoices.ofFunction (fun _ => 0) 0 r.count) r.frames u = _
  rw [onHistory_masks]
  exact (mbqcOriginalCoherentCipherHistory.run_from_tables r.width read 0 r.count f
    (fun _ _ => false) a.raw (fun _ _ _ => rfl) r.frames u).symm

private theorem terminalReference_complete (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (K : Matrix (Qubits P.n) ((Rows p → Bool) × S) ℂ) (Ω : Matrix S S ℂ) :
    (∑ t : r.Tail, refMass (liveReference (Rows p → Bool) Ω)
      ((({r with terminal := t}).response * K) * mbqcOriginalTerminalBankUndo r.correction)) =
      refMass (liveReference (Rows p → Bool) Ω) K := by
  let past := List.ofFn (fun j : Fin r.count => ((r.cut j.val).message (r.angle j.val),List.ofFn (r.raw j.val)))
  let send (tr : Transcript) := mbqcOriginalTerminalSend p r.correction (tr.length-past.length)
  let E : Rows p ↪ Rows p := Function.Embedding.refl _
  have h := mbqcOriginalTerminalSelectedResponse_reference P send (start+r.count) (mbqcOriginalTerminalSizes p).sum
    past E r.correction K (fun _ => 0) Ω
  dsimp only at h
  simp only [mbqcOriginalTerminalSelectedOperator_reference] at h
  exact h

/-- The common reference weights used in ranked trap rejection sum
exactly to the input reference on the complete original physical
raw/Pauli graph history and complete terminal response. -/
theorem referenceMass_complete (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns) (u : MBQCOriginalRosterCoherentSide P.n p S 0)
    (Ω : Matrix S S ℂ) :
    (∑ f : r.Hist, ∑ t : r.Tail, (r.onHistory f t).referenceMass hCols u Ω) =
      refMass (liveReference (Live p 0) Ω) u.cipher := by
  let hEnd := r.last_ge
  let E := mbqcOriginalRosterTerminalFlatEquiv p S hEnd hCols
  let next (j : ℕ) (w : MBQCOriginalRosterCoherentSide P.n p S j)
      (raw : Raw P start j) (q : W (r.width j) × W (r.width j)) (b : Bool) :=
    if hk : j < r.count then
      (mbqcOriginalRosterCuts_coherentLaw (S := S) p hk cap (fun i => p[i].choice.mode)
        (fun k => nativePacketProverStep P (start+k)) raw).nextSide (r.angle j) w q 0 b
    else ⟨0,0,fun _ _ => 0⟩
  let finish (f : r.Hist) := f.run r.width next 0 r.count r.frames u
  let K (f : r.Hist) := (finish f).cipher.submatrix id E.symm
  have hEach (f : r.Hist) (t : r.Tail) : (r.onHistory f t).fixed u = finish f :=
    onHistory_fixed r f t u
  have hFlat : (liveReference (Rows p → Bool) Ω).submatrix E E = liveReference (Live p r.last) Ω := by
    unfold E mbqcOriginalRosterTerminalFlatEquiv
    apply mbqcLiveReference_reindex
  calc
    _ = ∑ f : r.Hist, refMass (liveReference (Rows p → Bool) Ω) (K f) := by
      apply Finset.sum_congr rfl
      intro f _
      let a := r.onHistory f r.terminal
      have ht : ∀ t : r.Tail, (r.onHistory f t).referenceMass hCols u Ω =
          refMass (liveReference (Rows p → Bool) Ω)
            ((({a with terminal := t}).response * K f) * mbqcOriginalTerminalBankUndo a.correction) := by
        intro t
        unfold referenceMass matrix
        rw [hEach f t]
        rfl
      simp only [ht]
      exact terminalReference_complete a (K f) Ω
    _ = ∑ f : r.Hist, refMass (liveReference (Live p r.last) Ω) (finish f).cipher := by
      apply Finset.sum_congr rfl
      intro f _
      unfold K
      rw [refMass_reindex_columns,Equiv.symm_symm,hFlat]
    _ = _ := mbqcOriginalRosterCoherentCipherHistory_uniformReference p cap (fun i => p[i].choice.mode)
      (fun k => nativePacketProverStep P (start+k)) r.angle (fun _ => 0) 0 r.count
      (by simp only [Nat.zero_add,count,le_refl]) Ω r.frames u

end MBQCOriginalRankedGraphRecord

end

end QSampVerif
