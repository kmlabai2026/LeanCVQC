import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReadPath

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 9400
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation TrapCode PauliBinary CCZInjection FourOriginalClearFrontier
open scoped Classical

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev Width (jobs : List PreparationTreeKind) (v d k : ℕ) :=
  3*fourOriginalRosterWidth d (originalRosterWidth jobs v) k

private theorem packetPasses_congr {n : ℕ} {m : ℕ → ℕ} (L R : NativePacketReadPath n m)
    (hRead : ∀ k, L.select k (L.raw k) = R.select k (R.raw k))
    (hAccept : ∀ k, L.accept k = R.accept k) (k h : ℕ) (key : FutureUseMasks m k h) :
    L.passes k h key ↔ R.passes k h key := by
  induction h generalizing k with
  | zero => exact Iff.rfl
  | succ h ih =>
    obtain ⟨head,tail⟩ := key
    change (L.select k (L.raw k)+head.1 ∈ L.accept k ∧ L.passes (k+1) h tail) ↔
      (R.select k (R.raw k)+head.1 ∈ R.accept k ∧ R.passes (k+1) h tail)
    rw [hRead k,hAccept k]
    exact and_congr Iff.rfl (ih (k+1) tail)

/-- The strict original Four guard depends on the literal raw reply
and measured key at each clock. Changing the public messages or the
preceding original source transcript preserves that guard. -/
theorem originalRosterReadPath_passes_sameRaw {v d : ℕ} {jobs : List PreparationTreeKind}
    (P : Prover) (left right : Transcript → Str) (start cap : ℕ) (past past' : Transcript)
    (a : Path P start (Cuts jobs d)) (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (key : FutureUseMasks (Width jobs v d) 0 (Cuts jobs d)) :
    (originalRosterReadPath (v := v) P left start cap past a V).passes 0 (Cuts jobs d) key ↔
      (originalRosterReadPath (v := v) P right start cap past' a V).passes 0 (Cuts jobs d) key := by
  let L := originalRosterReadPath (v := v) P left start cap past a V
  let R := originalRosterReadPath (v := v) P right start cap past' a V
  let step k := nativePacketProverStep P (start+k)
  let proj (raw : ∀ k, Qubits (step k).outW.length) (k : ℕ) :=
    originalRosterReplyWord (fourOriginalRosterWidth d (originalRosterWidth jobs v) k) ((List.ofFn (raw k)).take cap)
  let admit (raw : ∀ k, Qubits (step k).outW.length) :=
    fourOriginalRosterAccept (d := d) V (fun k => decide (Width jobs v d k ≤ ((List.ofFn (raw k)).take cap).length))
  have hRaw : L.raw = R.raw := (originalRosterReadPath_rawRows (v := v) P left start cap past a V).trans
    (originalRosterReadPath_rawRows (v := v) P right start cap past' a V).symm
  have hProj (k : ℕ) : L.select k (L.raw k) = R.select k (R.raw k) := congrArg (fun raw => proj raw k) hRaw
  have hAdmit (k : ℕ) : L.accept k = R.accept k := congrArg (fun raw => admit raw k) hRaw
  exact packetPasses_congr L R hProj hAdmit 0 (Cuts jobs d) key

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
