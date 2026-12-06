import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedGeometry

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12800

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

variable {P : Prover} {p q u : List MBQCCopyPlan} {S : Type*}
  [Fintype S] [DecidableEq S] {cap start : ℕ}

private abbrev Row (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev W := NativeMeasuredWord

/-- The same literal triple of original edge replies, Pauli labels and
terminal replies is indexed by a bijection under the new private roster. -/
abbrev LiteralPhysicalPath (r : MBQCOriginalRankedGraphRecord P p S cap start) :=
  Path P start r.count × FutureUseMasks r.width 0 r.count × r.Tail

private def zeroOutcome {n : ℕ} (s : Option (RoundStep n)) : Outcome s :=
  match s with
  | none => ()
  | some _ => fun _ => false

private def zeroPath (P : Prover) : (start rounds : ℕ) → Path P start rounds
  | _,0 => ()
  | start,rounds+1 => (zeroOutcome P.steps[start]?,zeroPath P (start+1) rounds)

/-- Fix the common public angles and terminal corrections for the
complete sum over the original literal physical paths. -/
def forPublicTapes (angles : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p S cap
      (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds p))
    (correction : Row p → ZMod 4) : MBQCOriginalRankedGraphRecord P p S cap start :=
  ⟨fun _ _ => false,angles,fun _ => (0,0),fun _ => false,
    zeroPath P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum,correction⟩

theorem forPublicTapes_onPath
    (angles : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p S cap
      (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds p))
    (correction : Row p → ZMod 4) (f : (forPublicTapes angles correction).LiteralPhysicalPath) :
    (forPublicTapes angles correction).onPath f.1 f.2.1 f.2.2 =
      ofLiteralPath f.1 f.2.2 angles correction (fun _ => false) f.2.1 := rfl

def literalPhysicalPathEquiv (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) :
    r.LiteralPhysicalPath ≃ (r.transport h).LiteralPhysicalPath :=
  let R := r.transport h
  let hTime : r.count = R.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  let hWidth : r.width = R.width := funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap
    (fun i => p[i].choice.mode) (fun i => q[i].choice.mode) (fun j => nativePacketProverStep P (start+j)))
  let hTerminal := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).2
  (Equiv.cast (congrArg (Path P start) hTime)).prodCongr
    ((Equiv.cast (congrArg₂ (fun m n => FutureUseMasks m 0 n) hWidth hTime)).prodCongr
      (Equiv.cast (congrArg₂ (Path P) (congrArg (start+·) hTime) hTerminal)))

theorem literalPhysicalPathEquiv_record (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (a : r.LiteralPhysicalPath) :
    let R := r.transport h
    let b := r.literalPhysicalPathEquiv h a
    (r.onPath a.1 a.2.1 a.2.2).transport h = R.onPath b.1 b.2.1 b.2.2 :=
  r.onPath_transport h a.1 a.2.1 a.2.2

private theorem rosterRows_ext {a b : Row p}
    (hCopy : a.1.val = b.1.val) (hRow : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  have h : a = b := Fin.ext hCopy
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hRow)

private theorem geometryRows_trans
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (k : q.map MBQCCopyPlan.dimensions = u.map MBQCCopyPlan.dimensions) :
    (mbqcOriginalRosterGeometryRows h).trans (mbqcOriginalRosterGeometryRows k) =
      mbqcOriginalRosterGeometryRows (h.trans k) := by
  apply Equiv.ext
  rintro ⟨i,j⟩
  exact rosterRows_ext rfl rfl

private theorem cast_congr_trans {A B C : Type} (h : A = B) (k : B = C) (a : A) :
    (Equiv.cast k) ((Equiv.cast h) a) = (Equiv.cast (h.trans k)) a := by
  subst B C
  rfl

/-- Passing through an intermediate ranked roster preserves the same
physical graph record, including its original terminal correction. -/
theorem transport_trans (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (k : q.map MBQCCopyPlan.dimensions = u.map MBQCCopyPlan.dimensions) :
    (r.transport h).transport k = r.transport (h.trans k) := by
  unfold transport
  congr 1
  · exact cast_congr_trans _ _ _
  · funext j
    unfold mbqcOriginalRosterGeometryPauli
    exact Prod.ext (cast_congr_trans _ _ _) (cast_congr_trans _ _ _)
  · exact cast_congr_trans _ _ _

end

end QSampVerif.MBQCOriginalRankedGraphRecord
