import Theorems.Lem_QSampVerif_RSPTagRoundSerialization
import Theorems.Lem_QSampVerif_HNSourceScheduleSerialization

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer
open BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The source's round pair and nine retained coordinates within its bank.
The final Bell interpreter uses all the source banks as its ordered data. -/
structure HonestRSPSchedule (r : ℕ) where
  tag : TagRoundBounds r
  attempts : ℕ
  attempt : Prover
  reference : Fin 9 ↪ Fin attempt.n
  twoRounds : attempt.steps.length = 2
  attemptFits : attempt.n ≤ tag.stride
  referenceOffset : ∀ j, (reference j).val = tag.base + j.val
  bankFits : tag.base + 9 ≤ tag.stride
  dataFits : attempts * tag.stride ≤ tag.pipeline.data

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- The tag compiler occupies the prefix of the total register. -/
def HonestRSPSchedule.attemptOffset (i : ℕ) : ℕ :=
  d.tag.pipeline.compilerWidth A + d.tag.stride * i

private theorem HonestRSPSchedule.attemptWithin (i : Fin d.attempts) :
    d.tag.stride * i.val + d.attempt.n ≤ d.tag.pipeline.data := by
  have hi := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ, Nat.mul_comm d.tag.stride d.attempts] at hi
  have hData := d.dataFits
  have hAttempt := d.attemptFits
  omega

theorem HonestRSPSchedule.attemptAmbient (i : Fin d.attempts) :
    d.attemptOffset A i.val + d.attempt.n ≤ d.tag.width A := by
  have hi := d.attemptWithin i
  have hWidth : d.tag.pipeline.data ≤ d.tag.pipeline.evalWidth := by
    change d.tag.pipeline.data ≤ NativeEvalProgram.width d.tag.pipeline.data d.tag.pipeline.gates d.tag.pipeline.reports
    unfold NativeEvalProgram.width NativeProgramCode.width NativeProgramInterpreter.width
    omega
  have h := Nat.add_le_add_left (hi.trans hWidth) (d.tag.pipeline.compilerWidth A)
  simpa only [HonestRSPSchedule.attemptOffset, Nat.add_assoc] using h

/-- The exact common-register placement of a source attempt. -/
def HonestRSPSchedule.attemptWire (i : Fin d.attempts) : Fin d.attempt.n ↪ Fin (d.tag.width A) :=
  wireOffset (d.attemptOffset A i.val) (d.attemptAmbient A i)

theorem HonestRSPSchedule.attemptWire_disjoint (i j : Fin d.attempts) (h : i ≠ j)
    (a b : Fin d.attempt.n) : d.attemptWire A i a ≠ d.attemptWire A j b := by
  intro he
  have hv := congrArg Fin.val he
  change d.tag.pipeline.compilerWidth A + d.tag.stride * i.val + a.val =
    d.tag.pipeline.compilerWidth A + d.tag.stride * j.val + b.val at hv
  have ha := a.isLt
  have hb := b.isLt
  have hf := d.attemptFits
  have hne : i.val ≠ j.val := fun hn => h (Fin.ext hn)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hs
    omega
  · have hs := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at hs
    omega

/-- The Bell interpreter's ordered attempt array is exactly the array of
source reference wires, including nonzero offsets inside each attempt. -/
theorem HonestRSPSchedule.attemptWire_reference (i : Fin d.attempts) (j : Fin 9) :
    d.attemptWire A i (d.reference j) =
      dataWire (d.tag.pipeline.layout A) (d.tag.attemptBank d.attempts d.bankFits d.dataFits (i, j)) := by
  apply Fin.ext
  change d.tag.pipeline.compilerWidth A + d.tag.stride * i.val + (d.reference j).val =
    d.tag.pipeline.compilerWidth A + (d.tag.stride * i.val + d.tag.base + j.val)
  rw [d.referenceOffset]
  omega

theorem HonestRSPSchedule.attemptWire_in_data (i : Fin d.attempts) (j : Fin d.attempt.n) :
    ∃ k : Fin d.tag.pipeline.data, dataWire (d.tag.pipeline.layout A) k = d.attemptWire A i j := by
  refine ⟨⟨d.tag.stride * i.val + j.val, ?_⟩, ?_⟩
  · have hj := j.isLt
    have h := d.attemptWithin i
    omega
  · apply Fin.ext
    change d.tag.pipeline.compilerWidth A + (d.tag.stride * i.val + j.val) =
      d.tag.pipeline.compilerWidth A + d.tag.stride * i.val + j.val
    exact (Nat.add_assoc ..).symm

/-- Run each encrypted source attempt in its own fresh bank, then run exactly
one compiler-driven Bell round over all retained banks. -/
def HonestRSPSchedule.sourceSteps : List (RoundStep (d.tag.width A)) :=
  (List.finRange d.attempts).flatMap (fun i => d.attempt.steps.map
    (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i)))

def HonestRSPSchedule.prover : Prover :=
  ⟨d.tag.width A, d.sourceSteps A ++ [d.tag.step A]⟩

theorem HonestRSPSchedule.sourceSteps_length : (d.sourceSteps A).length = 2 * d.attempts := by
  have h (l : List (Fin d.attempts)) :
      (l.flatMap (fun i => d.attempt.steps.map
        (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i)))).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, d.twoRounds, ih, List.length_cons]
      omega
  unfold HonestRSPSchedule.sourceSteps
  rw [h, List.length_finRange]

theorem HonestRSPSchedule.prover_valid (hAttempt : d.attempt.Valid) : (d.prover A).Valid := by
  intro step hStep
  change step ∈ d.sourceSteps A ++ [d.tag.step A] at hStep
  rcases List.mem_append.mp hStep with hs | ht
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
    obtain ⟨s, hSource, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hIn, hOut, _⟩ := hAttempt s hSource
    exact relocateStep_valid _ _ _ hIn hOut
  · obtain rfl := List.mem_singleton.mp ht
    exact d.tag.step_valid A

section NativeSource

variable (B : TM2ComputableAux Bool Bool) [∀ k, Fintype (B.tm.Γ k)]

/-- Instantiate the affine schedule with the checked two-round honest source,
sharing exactly its nine preparation coordinates with the Bell program. -/
def HonestRSPSchedule.fromSource (tag : TagRoundBounds r) (attempts : ℕ)
    (source : HonestSourceEval.RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B)
    (hData : attempts * tag.stride ≤ tag.pipeline.data) : HonestRSPSchedule r where
  tag := tag
  attempts := attempts
  attempt := twoStepProver B source capacity hK
  reference := (Fin.castLEEmb (by decide : 9 ≤ 11)).trans (referenceBank B source capacity hK)
  twoRounds := rfl
  attemptFits := hStride
  referenceOffset j := by
    change source.pipeline.width B + j.val = tag.base + j.val
    rw [hBase]
  bankFits := by
    have h := hStride
    change source.pipeline.width B + source.source.k + secondCoreWidth capacity ≤ tag.stride at h
    rw [hBase]
    omega
  dataFits := hData

end NativeSource

end

end QSampVerif.HNTest.NativeMeasurement
