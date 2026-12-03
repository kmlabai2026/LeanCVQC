import Theorems.Lem_QSampVerif_NativeDistillationHonestNode
import Theorems.Lem_QSampVerif_NativeSharedCoreTrajectory
import Theorems.Lem_QSampVerif_NativeEvalRoutingMeasure

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeFixedTranscript PauliBinary
open HNTest.NativeMeasurement
open scoped Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- The exact native reply on the shared register: the three consumed
reports followed by deterministic zero padding. -/
def fourSharedReport {n reports : ℕ} (_h : 3*n ≤ reports) (r : Reports n) : Qubits reports :=
  fun j => if hj : j.val < 3*n then distillationRawBits r ⟨j.val,hj⟩ else false

theorem fourSharedReport_bits {n reports : ℕ} (h : 3*n ≤ reports) (r : Reports n) :
    List.ofFn (fourSharedReport h r) = distillationRawReport r ++ List.replicate (reports-3*n) false := by
  apply List.ext_getElem
  · simp only [distillationRawReport,List.length_ofFn,List.length_append,List.length_replicate]
    omega
  · intro j hj hk
    simp only [List.getElem_ofFn,fourSharedReport]
    by_cases hJ : j < 3*n
    · rw [dif_pos hJ,List.getElem_append_left (by simpa [distillationRawReport] using hJ)]
      simp only [distillationRawReport,List.getElem_ofFn]
    · rw [dif_neg hJ,List.getElem_append_right (by simpa [distillationRawReport] using Nat.le_of_not_gt hJ),
        List.getElem_replicate]

theorem fourSharedReport_take {n reports : ℕ} (h : 3*n ≤ reports) (r : Reports n) :
    (List.ofFn (fourSharedReport h r)).take (3*n) = distillationRawReport r := by
  rw [fourSharedReport_bits h r]
  have he : (distillationRawReport r).length = 3*n := List.length_ofFn
  rw [← he,List.take_left]

theorem fourSharedReport_injective {n reports : ℕ} (h : 3*n ≤ reports) :
    Function.Injective (fourSharedReport h) := fun r s he =>
  distillationRawReport_injective ((fourSharedReport_take h r).symm.trans
    ((congrArg (fun a : Qubits reports => (List.ofFn a).take (3*n)) he).trans (fourSharedReport_take h s)))

private theorem embedCircuit_same {n : ℕ} (C : Layered n) :
    Steane.embedCircuit (Fin.castLEEmb (le_rfl : n ≤ n)) C = C := by
  unfold Steane.embedCircuit
  induction C with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.map_cons,ih,List.cons.injEq,and_true]
    induction l with
    | nil => rfl
    | cons g gs h =>
      simp only [List.map_cons,h,List.cons.injEq,and_true]
      cases g <;> rfl

/-- One exact public shared command implementing the native Four node. Its
payload retains the entire physical original measurement bank. -/
def nativeFourSharedRecord {n ambient gates reports : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (hg : 6*n ≤ gates) (hr : 3*n ≤ reports) (raw : Reports n) :
    SharedEvalRecord ambient gates reports :=
  ⟨⟨ambient,(nativeDistillationRound p place).circ,(nativeDistillationRound p place).outW⟩,
    le_rfl,(nativeDistillationRound_bounds p place).1.trans hg,fourSharedReport hr raw⟩

/-- Removing shared evaluator workspaces replaces the actual Four command
by exactly the labelled physical node cut. Strict acceptance is checked
on the same decoded original raw report. -/
theorem nativeFourSharedRecord_core {n ambient gates reports : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (hg : 6*n ≤ gates) (hr : 3*n ≤ reports)
    (check : Reports n → Prop) (key : Fin 4 → Key n) (raw : Reports n) (msg : Str)
    (hCheck : check (decodeGadgetReport (distillationMixedKeySplit p key).2 raw)) (ψ : QState ambient) :
    sharedEvalCoreStep ψ (nativeFourSharedRecord p place hg hr raw) =
      nativeDistillationAccepted p place check key raw msg ψ := by
  funext x
  let s := nativeDistillationRound p place
  let idEmb : Fin ambient ↪ Fin ambient := Fin.castLEEmb le_rfl
  have hx : x ∘ idEmb = x := rfl
  have hWidth : s.outW.length = 3*n := List.length_ofFn
  have hGuard : desiredReport s.outW (x ∘ idEmb) = fourSharedReport hr raw ↔
      s.outW.map x = distillationRawReport raw := by
    rw [hx,← List.ofFn_injective.eq_iff]
    rw [desiredReport_word s.outW x (hWidth ▸ hr),fourSharedReport_bits hr raw,hWidth]
    exact ⟨List.append_cancel_right,fun h => congrArg (· ++ List.replicate (reports-3*n) false) h⟩
  change (if desiredReport s.outW (x ∘ idEmb) = fourSharedReport hr raw then
      runLayered (Steane.embedCircuit idEmb s.circ) ψ x else 0) = _
  rw [nativeDistillationAccepted,if_pos hCheck]
  change (if desiredReport s.outW (x ∘ idEmb) = fourSharedReport hr raw then
      runLayered (Steane.embedCircuit idEmb s.circ) ψ x else 0) =
    (if s.outW.map x = distillationRawReport raw then runLayered s.circ (loadX s.inW (padEnc msg) ψ) x else 0)
  have hLoad : loadX s.inW (padEnc msg) ψ = ψ := by
    unfold loadX
    have hm (j : Fin ambient) : xmask s.inW (padEnc msg) j = false := rfl
    simp only [hm,Bool.xor_false]
  rw [hLoad,embedCircuit_same]
  simp only [hGuard]

/-- A chronological Four command can refer to any original roster job,
with its exact native width rather than an ambient padding width. -/
structure FourPhysicalRecord (ambient gates reports : ℕ) where
  n : ℕ
  pattern : Fin n → Bool
  place : Fin 4 × Fin n ↪ Fin ambient
  gatesFit : 6*n ≤ gates
  reportFit : 3*n ≤ reports
  check : Reports n → Prop
  keys : Fin 4 → Key n
  raw : Reports n
  message : Str
  accepted : check (decodeGadgetReport (distillationMixedKeySplit pattern keys).2 raw)

def FourPhysicalRecord.shared {ambient gates reports : ℕ} (rec : FourPhysicalRecord ambient gates reports) :
    SharedEvalRecord ambient gates reports :=
  nativeFourSharedRecord rec.pattern rec.place rec.gatesFit rec.reportFit rec.raw

noncomputable def FourPhysicalRecord.project {ambient gates reports : ℕ}
    (ψ : QState ambient) (rec : FourPhysicalRecord ambient gates reports) : QState ambient :=
  nativeDistillationAccepted rec.pattern rec.place rec.check rec.keys rec.raw rec.message ψ

/-- All checked Four commands, even with mixed resource widths from the
original job bank, reduce to the checked native physical fold. -/
theorem nativeFourSharedRecord_fold {ambient gates reports : ℕ} (ρ : QState ambient)
    (list : List (FourPhysicalRecord ambient gates reports)) :
    (list.map FourPhysicalRecord.shared).foldl sharedEvalCoreStep ρ = list.foldl FourPhysicalRecord.project ρ := by
  induction list generalizing ρ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.foldl_cons]
    have he : sharedEvalCoreStep ρ a.shared = FourPhysicalRecord.project ρ a :=
      nativeFourSharedRecord_core a.pattern a.place a.gatesFit a.reportFit a.check a.keys a.raw a.message a.accepted ρ
    rw [he]
    exact ih _

end QSampVerif.Distillation
