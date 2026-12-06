import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13500

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

private theorem rawRecord_countCast (P : Prover) {start a b : ℕ} (h : a = b) (edge : Path P start a) :
    nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start b (cast (congrArg (Path P start) h) edge) []) =
      nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start a edge []) := by
  subst b
  rfl

private theorem pauliTable_cast {m m' : ℕ → ℕ} (hm : m = m') {a b : ℕ} (h : a = b)
    (q : FutureUseMasks m 0 a) (k : ℕ) :
    let q' := cast (congrArg₂ (fun t n => FutureUseMasks t 0 n) hm h) q
    let w := mbqcOriginalRecordedPauliTable 0 a q k
    mbqcOriginalRecordedPauliTable 0 b q' k =
      (cast (congrArg W (congrFun hm k)) w.1,cast (congrArg W (congrFun hm k)) w.2) := by
  subst m' b
  rfl

private theorem originalPauliLetter_castTower {a b c d : ℕ} (h₁ : a = b) (h₂ : a = c) (h₃ : b = d)
    (h₄ : c = d) (w : W a) :
    cast (congrArg W h₄) (cast (congrArg W h₂) w) = cast (congrArg W h₃) (cast (congrArg W h₁) w) := by
  subst b c d
  rfl

/-- The original physical Fourier record transports along the same
raw path, finite angle and Pauli tapes, and terminal correction used
by the second private realization of the common roster geometry. -/
theorem ofLiteralPath_transport {P : Prover} {p q : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (cap start : ℕ) :
    let ep := mbqcPlanEdgeRounds p
    let eq := mbqcPlanEdgeRounds q
    let step j := nativePacketProverStep P (start+j)
    let mp (i : Fin p.length) := p[i].choice.mode
    let mq (i : Fin q.length) := q[i].choice.mode
    let B := mbqcOriginalRosterCuts p S cap mp step
    let D := mbqcOriginalRosterCuts q S cap mq step
    let hAngle : (fun j => (B j).Angle) = (fun j => (D j).Angle) :=
      funext (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step)
    let hWidth : (fun j => (B j).width) = (fun j => (D j).width) :=
      funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap mp mq step)
    let hTime : ep = eq := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
    let hTerminal : (mbqcOriginalTerminalSizes p).sum = (mbqcOriginalTerminalSizes q).sum :=
      congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).2
    ∀ (a : Path P start ep) (tail : Path P (start+ep) (mbqcOriginalTerminalSizes p).sum)
      (f : MBQCOriginalCopyChoices (fun j => (B j).Angle) 0 ep) (τ : Rows p → ZMod 4) (frame : ℕ → Bool)
      (pauli : FutureUseMasks (fun j => (B j).width) 0 ep),
    let A := cast (congrArg (Path P start) hTime) a
    let T := cast (congrArg₂ (Path P) (congrArg (start+·) hTime) hTerminal) tail
    let F := cast (congrArg₂ (fun α n => MBQCOriginalCopyChoices α 0 n) hAngle hTime) f
    let U := τ ∘ (mbqcOriginalRosterGeometryRows h).symm
    let Q := cast (congrArg₂ (fun m n => FutureUseMasks m 0 n) hWidth hTime) pauli
    (ofLiteralPath (P := P) (p := p) (S := S) (cap := cap) a tail f τ frame pauli).transport h =
      ofLiteralPath (P := P) (p := q) (S := S) (cap := cap) A T F U frame Q := by
  intro ep eq step mp mq B D hAngle hWidth hTime hTerminal a tail f τ frame pauli A T F U Q
  let left := ofLiteralPath (P := P) (p := p) (S := S) (cap := cap) a tail f τ frame pauli
  let right := ofLiteralPath (P := P) (p := q) (S := S) (cap := cap) A T F U frame Q
  let baseL : MBQCOriginalRankedGraphRecord P p S cap start := ⟨fun _ _ => false,f,fun _ => (0,0),frame,tail,τ⟩
  let baseR : MBQCOriginalRankedGraphRecord P q S cap start := ⟨fun _ _ => false,F,fun _ => (0,0),frame,T,U⟩
  have hp : left.raw = nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start ep a []) :=
    onPath_raw baseL a pauli tail
  have hq : right.raw = nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start eq A []) :=
    onPath_raw baseR A Q T
  have hRaw : (left.transport h).raw = right.raw := hp.trans ((rawRecord_countCast P hTime a).symm.trans hq.symm)
  have hL : left.masks = pauli := onPath_pauli baseL a pauli tail
  have hR : right.masks = Q := onPath_pauli baseR A Q T
  have hPauli : (left.transport h).pauli = right.pauli := by
    funext k
    let w := mbqcOriginalRecordedPauliTable 0 ep pauli k
    let w' := mbqcOriginalRecordedPauliTable 0 eq Q k
    have hTableL (k : ℕ) : left.pauli k =
        let w := mbqcOriginalRecordedPauliTable 0 ep left.masks k
        let h := congrArg W (mbqcOriginalRosterCuts_public_width p S cap mp step k)
        (cast h w.1,cast h w.2) := by
      let letter (path : FutureUseMasks (fun j => (B j).width) 0 ep) :=
        let w := mbqcOriginalRecordedPauliTable 0 ep path k
        let h := congrArg W (mbqcOriginalRosterCuts_public_width p S cap mp step k)
        (cast h w.1,cast h w.2)
      exact (congrArg letter (onHistory_masks baseL (baseL.literalHistoryEquiv (a,pauli)) tail)).symm
    have hTableR (k : ℕ) : right.pauli k =
        let w := mbqcOriginalRecordedPauliTable 0 eq right.masks k
        let h := congrArg W (mbqcOriginalRosterCuts_public_width q S cap mq step k)
        (cast h w.1,cast h w.2) := by
      let letter (path : FutureUseMasks (fun j => (D j).width) 0 eq) :=
        let w := mbqcOriginalRecordedPauliTable 0 eq path k
        let h := congrArg W (mbqcOriginalRosterCuts_public_width q S cap mq step k)
        (cast h w.1,cast h w.2)
      exact (congrArg letter (onHistory_masks baseR (baseR.literalHistoryEquiv (A,Q)) T)).symm
    let hpw := mbqcOriginalRosterCuts_public_width p S cap mp step k
    let hqw := mbqcOriginalRosterCuts_public_width q S cap mq step k
    let hg := congrFun (mbqcOriginalRosterGraphWidth_geometry h) k
    change ((Equiv.cast (congrArg W hg)) (left.pauli k).1,
      (Equiv.cast (congrArg W hg)) (left.pauli k).2) = right.pauli k
    rw [hTableL,hTableR,hL,hR]
    have hw : w' = (cast (congrArg W (congrFun hWidth k)) w.1,cast (congrArg W (congrFun hWidth k)) w.2) :=
      pauliTable_cast hWidth hTime pauli k
    change (cast (congrArg W hg) (cast (congrArg W hpw) w.1),cast (congrArg W hg) (cast (congrArg W hpw) w.2)) =
      (cast (congrArg W hqw) w'.1,cast (congrArg W hqw) w'.2)
    rw [hw]
    apply Prod.ext
    · exact (originalPauliLetter_castTower hpw (congrFun hWidth k) hg hqw w.1).symm
    · exact (originalPauliLetter_castTower hpw (congrFun hWidth k) hg hqw w.2).symm
  have hFields {l r : MBQCOriginalRankedGraphRecord P q S cap start}
      (hRaw : l.raw = r.raw) (hAngle : l.angles = r.angles) (hPauli : l.pauli = r.pauli)
      (hf : l.frame = r.frame) (ht : l.terminal = r.terminal) (hc : l.correction = r.correction) : l = r := by
    cases l
    cases r
    congr
  exact hFields hRaw rfl hPauli rfl rfl rfl

/-- Installing a literal raw path commutes with transporting its
fixed public graph record to a second roster realization. -/
theorem onPath_transport {P : Prover} {p q : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ} (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (a : Path P start r.count) (pauli : FutureUseMasks r.width 0 r.count) (t : r.Tail) :
    let R := r.transport h
    let hTime : r.count = R.count := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
    let hWidth : r.width = R.width := funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap
      (fun i => p[i].choice.mode) (fun i => q[i].choice.mode) (fun j => nativePacketProverStep P (start+j)))
    let hTerminal : (mbqcOriginalTerminalSizes p).sum = (mbqcOriginalTerminalSizes q).sum :=
      congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).2
    (r.onPath a pauli t).transport h =
      R.onPath (cast (congrArg (Path P start) hTime) a)
        (cast (congrArg₂ (fun m n => FutureUseMasks m 0 n) hWidth hTime) pauli)
        (cast (congrArg₂ (Path P) (congrArg (start+·) hTime) hTerminal) t) :=
  ofLiteralPath_transport h cap start a t r.angles r.correction r.frame pauli

end

end QSampVerif.MBQCOriginalRankedGraphRecord
