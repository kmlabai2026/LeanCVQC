import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPublicRows
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanDensity

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] evalProgram FourRosterReplay.eval originalRosterReadPath

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := FourJobs jobs*(fourTreeNodeOrder d).length
private abbrev Width (jobs : List PreparationTreeKind) (v : ℕ) := originalRosterWidth jobs v
private abbrev Pattern (jobs : List PreparationTreeKind) (v : ℕ) (j : Fin (FourJobs jobs)) :=
  jobs[originalRosterJobIndex jobs j].distillationOrientation v

variable {v d bits base ambient sourceRounds gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
  (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
  (Q : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')

/-- The original disclosed copy selection fixes the whole physical Four policy, including across private code and order changes. -/
theorem originalRosterPublicNext_eq_of_publicSelection (start : ℕ)
    (hSelected : ∀ r : Fin (rounds jobs d), (R.leaves r).selected = (Q.leaves r).selected) :
    R.originalRosterPublicNext start = Q.originalRosterPublicNext start := by
  funext tr
  unfold originalRosterPublicNext
  by_cases h : tr.length-start < rounds jobs d
  · rw [dif_pos h,dif_pos h]
    let i : Fin (rounds jobs d) := ⟨tr.length-start,h⟩
    let program (A : {A : EvalCircuit // A.N ≤ ambient}) := evalProgram ambient gates reports A.val A.property
    have hA : (R.eval i).N ≤ ambient := by unfold FourRosterReplay.eval; exact Nat.le_refl _
    have hB : (Q.eval i).N ≤ ambient := by unfold FourRosterReplay.eval; exact Nat.le_refl _
    have he : (⟨R.eval i,hA⟩ : {A : EvalCircuit // A.N ≤ ambient}) = ⟨Q.eval i,hB⟩ :=
      Subtype.ext (R.eval_of_publicSelection Q i (hSelected i))
    exact congrArg program he
  · rw [dif_neg h,dif_neg h]

private theorem originalRosterReadPath_changeCSS
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (past : Transcript)
    (r : Path P start (Cuts jobs d)) (css css' : ∀ j : Fin (FourJobs jobs), AddSubgroup (Word (Width jobs v j))) :
    let path := originalRosterReadPath P next start cap past r css
    let path' := originalRosterReadPath P next start cap past r css'
    {path with accept := path'.accept} = path' := by
  intro path path'
  unfold path path' originalRosterReadPath
  rfl

/-- Two original Four paths at the same disclosed selection and raw replies share the outer ciphertext operator.
The decoded CSS data and acceptance weights can still depend on private code and order. -/
theorem originalGraphFour_frameOuter_eq_of_publicSelection
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (cut cap : ℕ) (disclosure : Str) (past past' : Transcript) (hLen : past.length = past'.length)
    (hSelected : ∀ r : Fin (rounds jobs d), (R.leaves r).selected = (Q.leaves r).selected)
    (a : Path P cut 1) (r : Path P (cut+1) (Cuts jobs d))
    (css css' : ∀ j : Fin (FourJobs jobs), AddSubgroup (Word (Width jobs v j)))
    (s s' : Fin (FourJobs jobs) → ℂ)
    (F : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css s 0)
    (F' : FourOriginalRosterClear d (Width jobs v) (Pattern jobs v) css' s' 0)
    (hBad : ∀ i, (F i).bad = (F' i).bad)
    (G : Matrix (Qubits P.n) (FourOriginalRosterWords d (Width jobs v) 0 × Ref) ℂ)
    (q : ∀ k, Key (3*fourOriginalRosterWidth d (Width jobs v) k)) :
    let disclose := fun _ : Transcript => disclosure
    let after := adaptiveResourceHistory P disclose cut 1 a past
    let after' := adaptiveResourceHistory P disclose cut 1 a past'
    let path := originalRosterReadPath P (R.originalRosterPublicNext (cut+1)) (cut+1) cap after r css
    let path' := originalRosterReadPath P (Q.originalRosterPublicNext (cut+1)) (cut+1) cap after' r css'
    let K := adaptivePathKraus P disclose cut 1 a past
    let K' := adaptivePathKraus P disclose cut 1 a past'
    (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select (K*G) F q (Cuts jobs d) (fun _ => 0)).1 =
      (fourOriginalRosterFramedHistory path'.step path'.msg path'.raw path'.select (K'*G) F' q (Cuts jobs d) (fun _ => 0)).1 := by
  intro disclose after after' path path' K K'
  have hK : K = K' :=
    ((adaptiveResourceHistoryKraus_prefixShift P disclose disclose past 1 (fun _ _ => rfl) cut a).2).trans
      ((adaptiveResourceHistoryKraus_prefixShift P disclose disclose past' 1 (fun _ _ => rfl) cut a).2).symm
  have hClock : after.length = after'.length := by simp only [after,after',adaptiveResourceHistory_length,hLen]
  let path'' := originalRosterReadPath P (Q.originalRosterPublicNext (cut+1)) (cut+1) cap after' r css
  have hPath : path = path'' := by
    apply originalRosterReadPath_eq_of_length
    · exact hClock
    · intro u w h
      rw [R.originalRosterPublicNext_eq_of_publicSelection Q (cut+1) hSelected]
      simp only [originalRosterPublicNext,h]
  have hSame : (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select (K*G) F q
      (Cuts jobs d) (fun _ => 0)).1 =
      (fourOriginalRosterFramedHistory path''.step path''.msg path''.raw path''.select (K'*G) F' q
        (Cuts jobs d) (fun _ => 0)).1 := by
    rw [hPath,hK]
    exact fourOriginalRosterFramedHistory_outer _ _ _ _ _ F F' hBad q _ _ _
  have hCSS := originalRosterReadPath_changeCSS P (Q.originalRosterPublicNext (cut+1)) (cut+1) cap after' r css css'
  let fold (p : NativePacketReadPath P.n (fun k => 3*fourOriginalRosterWidth d (Width jobs v) k)) :=
    (fourOriginalRosterFramedHistory p.step p.msg p.raw p.select (K'*G) F' q (Cuts jobs d) (fun _ => 0)).1
  have hFold : fold {path'' with accept := path'.accept} = fold path' := congrArg fold hCSS
  exact hSame.trans hFold

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
