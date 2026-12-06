import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCopyRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPauliSites

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev W {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut p S k s) := NativeMeasuredWord D.width

/-- The exact public angle family at every original graph clock depends
only on its common physical geometry. -/
theorem mbqcOriginalRosterCuts_angleGeometry {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (k : ℕ) :
    (mbqcOriginalRosterCuts p S cap mp step k).Angle = (mbqcOriginalRosterCuts q S cap mq step k).Angle := by
  have hCount : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
  unfold mbqcOriginalRosterCuts
  by_cases hp : k < mbqcPlanEdgeRounds p
  · have hq : k < mbqcPlanEdgeRounds q := hCount ▸ hp
    rw [dif_pos hp,dif_pos hq]
    have hDim := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    change mbqcOriginalCopyPublicAngle p[mbqcOriginalEdgeCopy p hp].shape.rows p[mbqcOriginalEdgeCopy p hp].shape.columns
      (mbqcCopyAtRound (mbqcOriginalEdgeSizes p) k).2 =
      mbqcOriginalCopyPublicAngle q[mbqcOriginalEdgeCopy q hq].shape.rows q[mbqcOriginalEdgeCopy q hq].shape.columns
        (mbqcCopyAtRound (mbqcOriginalEdgeSizes q) k).2
    congr 1
    · exact congrArg Prod.fst hDim
    · exact congrArg Prod.snd hDim
    · exact mbqcOriginalRosterEdgeClock_geometry h
  · rw [dif_neg hp,dif_neg (fun hq => hp (hCount.symm ▸ hq))]
    rfl

/-- The exact chronological measured widths on the two original
private rosters share the same physical public tape. -/
theorem mbqcOriginalRosterCuts_widthGeometry {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (k : ℕ) :
    (mbqcOriginalRosterCuts p S cap mp step k).width = (mbqcOriginalRosterCuts q S cap mq step k).width := by
  rw [mbqcOriginalRosterCuts_public_width,mbqcOriginalRosterCuts_public_width,mbqcOriginalRosterGraphWidth_geometry h]

/-- The analytic coherent advance at the original scheduled clock has
the exact public ciphertext and character transport, with independent
secret decoded letters. -/
theorem mbqcOriginalRosterCoherentAdvance_geometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (cap : ℕ)
    (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts p S cap mp step j).Angle)
    (u : MBQCOriginalRosterCoherentSide n p S k) (v : MBQCOriginalRosterCoherentSide n q S k)
    (hCipher : u.cipher = v.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S k))
    (hCharge : mbqcOriginalRosterGeometryCharacters h k u.charge = v.charge) :
    let P := mbqcOriginalRosterCuts p S cap mp step k
    let Q := mbqcOriginalRosterCuts q S cap mq step k
    let a' j := cast (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step j) (angle j)
    let word := cast (congrArg NativeMeasuredWord (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap mp mq step k))
    ∀ (pauli : W P × W P) (d : W P) (d' : W Q) (b : Bool),
    let U := mbqcOriginalRosterCoherentAdvance p cap mp step raw angle k u pauli d b
    let V := mbqcOriginalRosterCoherentAdvance q cap mq step raw a' k v (word pauli.1,word pauli.2) d' b
    U.cipher = V.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S (k+1)) ∧
      mbqcOriginalRosterGeometryCharacters h (k+1) U.charge = V.charge := by
  intro P Q a' word pauli d d' b U V
  let P₀ := mbqcOriginalRosterCutAt p S hp cap mp (step k)
  let Q₀ := mbqcOriginalRosterCutAt q S hq cap mq (step k)
  have hP : P = P₀ := by unfold P P₀; rw [mbqcOriginalRosterCuts,dif_pos hp]
  have hQ : Q = Q₀ := by unfold Q Q₀; rw [mbqcOriginalRosterCuts,dif_pos hq]
  let P₁ : P₀.CoherentLaw (raw k) := ⟨mbqcOriginalRosterCutAt_coherentAdvance p hp cap mp (step k) (raw k),
    nativeMBQCOriginalRosterCutAt_coherentAverage p hp cap mp (step k) (raw k)⟩
  let Q₁ : Q₀.CoherentLaw (raw k) := ⟨mbqcOriginalRosterCutAt_coherentAdvance q hq cap mq (step k) (raw k),
    nativeMBQCOriginalRosterCutAt_coherentAverage q hq cap mq (step k) (raw k)⟩
  have hTransport (X : MBQCOriginalRosterCut p S k (step k)) (Y : MBQCOriginalRosterCut q S k (step k))
      (hX : X = P₀) (hY : Y = Q₀) (ha : X.Angle = Y.Angle) (hw : X.width = Y.width)
      (a : X.Angle) (pauli : W X × W X) (d : W X) (d' : W Y) :
      let castWord := cast (congrArg NativeMeasuredWord hw)
      let L := (hX.symm ▸ P₁ : X.CoherentLaw (raw k)).nextSide a u pauli d b
      let R := (hY.symm ▸ Q₁ : Y.CoherentLaw (raw k)).nextSide (cast ha a) v
        (castWord pauli.1,castWord pauli.2) d' b
      L.cipher = R.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S (k+1)) ∧
        mbqcOriginalRosterGeometryCharacters h (k+1) L.charge = R.charge := by
    subst X Y
    exact mbqcOriginalRosterCutAt_coherentGeometry h hp hq cap mp mq (step k) (raw k) u v hCipher hCharge a pauli d d' b
  unfold U V mbqcOriginalRosterCoherentAdvance
  simp only [dif_pos hp,dif_pos hq]
  exact hTransport P Q hP hQ (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step k)
    (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap mp mq step k) (angle k) pauli d d'

private theorem futureUseMasks_transport_succ {p q : ℕ → ℕ} (h : p = q) (k count : ℕ)
    (pair : NativeMeasuredWord (p k) × NativeMeasuredWord (p k)) (tail : FutureUseMasks p (k+1) count) :
    cast (congrArg (fun m => FutureUseMasks m k (count+1)) h) (pair,tail) =
      ((cast (congrArg NativeMeasuredWord (congrFun h k)) pair.1,cast (congrArg NativeMeasuredWord (congrFun h k)) pair.2),
        cast (congrArg (fun m => FutureUseMasks m (k+1) count) h) tail) := by
  subst q
  rfl

/-- The complete original graph record has one ciphertext and propagated
source-character table across ranked/color realizations of its public
geometry. The full raw replies and Fourier frame are retained. -/
theorem mbqcOriginalRosterDecodedWords_geometry {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (cap : ℕ) (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts p S cap mp step j).Angle)
    (k count : ℕ) (hTime : k+count ≤ mbqcPlanEdgeRounds p)
    (u : MBQCOriginalRosterCoherentSide n p S k) (v : MBQCOriginalRosterCoherentSide n q S k)
    (hCipher : u.cipher = v.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S k))
    (hCharge : mbqcOriginalRosterGeometryCharacters h k u.charge = v.charge) :
    let mp' j := (mbqcOriginalRosterCuts p S cap mp step j).width
    let mq' j := (mbqcOriginalRosterCuts q S cap mq step j).width
    let hWidth : mp' = mq' := funext (mbqcOriginalRosterCuts_widthGeometry (S := S) h cap mp mq step)
    let angle' j := cast (mbqcOriginalRosterCuts_angleGeometry (S := S) h cap mp mq step j) (angle j)
    let advance := mbqcOriginalRosterCoherentAdvance p cap mp step raw angle
    let advance' := mbqcOriginalRosterCoherentAdvance q cap mq step raw angle'
    ∀ (pauli : FutureUseMasks mp' k count) (d : MBQCOriginalDecodedWords mp' k count)
      (d' : MBQCOriginalDecodedWords mq' k count) (b : MBQCOriginalCopyChoices (fun _ => Bool) k count),
    let U := mbqcOriginalDecodedWordsRun mp' advance k count pauli d b u
    let V := mbqcOriginalDecodedWordsRun mq' advance' k count (cast (congrArg (fun m => FutureUseMasks m k count) hWidth) pauli) d' b v
    U.cipher = V.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S (physicalReadPathEnd k count)) ∧
      mbqcOriginalRosterGeometryCharacters h (physicalReadPathEnd k count) U.charge = V.charge := by
  induction count generalizing k with
  | zero => intro mp' mq' hWidth angle' advance advance' pauli d d' b; exact ⟨hCipher,hCharge⟩
  | succ count ih =>
    intro mp' mq' hWidth angle' advance advance' pauli d d' b U V
    obtain ⟨letter,tail⟩ := pauli
    obtain ⟨localP,ds⟩ := d
    obtain ⟨localQ,ds'⟩ := d'
    obtain ⟨frame,frames⟩ := b
    have hp : k < mbqcPlanEdgeRounds p := by omega
    have hCount : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q := congrArg List.sum (mbqcOriginalRoster_geometry_clocks h).1
    have hq : k < mbqcPlanEdgeRounds q := hCount ▸ hp
    let reindex := cast (congrArg NativeMeasuredWord (congrFun hWidth k))
    let L := advance k u letter localP frame
    let R := advance' k v (reindex letter.1,reindex letter.2) localQ frame
    have hStep : L.cipher = R.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h S (k+1)) ∧
        mbqcOriginalRosterGeometryCharacters h (k+1) L.charge = R.charge :=
      mbqcOriginalRosterCoherentAdvance_geometry h hp hq cap mp mq step raw angle u v hCipher hCharge letter localP localQ frame
    unfold U V
    rw [futureUseMasks_transport_succ hWidth k count letter tail]
    exact ih (k+1) (by omega) L R hStep.1 hStep.2 tail ds ds' frames

end

end QSampVerif
