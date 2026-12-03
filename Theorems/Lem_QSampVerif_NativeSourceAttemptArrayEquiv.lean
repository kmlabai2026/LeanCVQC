import Theorems.Lem_QSampVerif_NativeSourceLiteralAttemptReplay
import Theorems.Lem_QSampVerif_NativeSourceAttemptPaths

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1050000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest.NativeLabel
open scoped Classical

private def laterAttemptCast (P : Prover) (i : ℕ) {k : ℕ} (j : Fin k) :
    NativeSourceAttemptRaw P (i+j.succ.val) ≃ NativeSourceAttemptRaw P ((i+1)+j.val) :=
  Equiv.cast (congrArg (NativeSourceAttemptRaw P) (by rw [Fin.val_succ]; omega))

/-- An indexed table of the original native raw replies is exactly one
chronological attempt path. The correspondence includes empty steps. -/
def sourceAttemptArrayEquiv (P : Prover) : (i n : ℕ) →
    (∀ j : Fin n, NativeSourceAttemptRaw P (i+j.val)) ≃ AttemptPath P (2*i) n
  | i,0 => show (∀ j : Fin 0, NativeSourceAttemptRaw P (i+j.val)) ≃ Unit from Equiv.ofUnique _ _
  | i,n+1 => (Fin.consEquiv (fun j : Fin (n+1) => NativeSourceAttemptRaw P (i+j.val))).symm.trans
    ((Equiv.refl _).prodCongr ((Equiv.piCongrRight (laterAttemptCast P i)).trans (sourceAttemptArrayEquiv P (i+1) n)))

private theorem sourceAttemptArrayEquiv_succ (P : Prover) (i n : ℕ)
    (raw : ∀ j : Fin (n+1), NativeSourceAttemptRaw P (i+j.val)) :
    sourceAttemptArrayEquiv P i (n+1) raw = (raw 0,
      sourceAttemptArrayEquiv P (i+1) n (fun j => laterAttemptCast P i j (raw j.succ))) := rfl

/-- The exact grouped original path uses the same ket as the indexed
chronological fold of its successive responses. -/
theorem weightedAttemptPathState_eq_array (P : Prover) (msg : ℕ → Str) (scale : ℕ → ℂ)
    (i n : ℕ) (raw : ∀ j : Fin n, NativeSourceAttemptRaw P (i+j.val)) (ψ : QState P.n) :
    weightedAttemptPathState P msg scale i n (sourceAttemptArrayEquiv P i n raw) ψ =
      (List.finRange n).foldl (fun φ j =>
        response P.steps[2*(i+j.val)+1]? (msg (2*(i+j.val)+1))
          (scale (i+j.val) • response P.steps[2*(i+j.val)]? (msg (2*(i+j.val))) φ (raw j).1) (raw j).2) ψ := by
  induction n generalizing i ψ with
  | zero => rfl
  | succ n ih =>
    let φ := response P.steps[2*i+1]? (msg (2*i+1))
      (scale i • response P.steps[2*i]? (msg (2*i)) ψ (raw 0).1) (raw 0).2
    let raw' (j : Fin n) := laterAttemptCast P i j (raw j.succ)
    rw [sourceAttemptArrayEquiv_succ,List.finRange_succ,List.foldl_cons,List.foldl_map]
    change weightedAttemptPathState P msg scale (i+1) n (sourceAttemptArrayEquiv P (i+1) n raw') φ = _
    rw [ih]
    apply congrArg (fun step => (List.finRange n).foldl step φ)
    funext v j
    have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
        (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
         response P.steps[2*b+1]? (msg (2*b+1))
           (scale b • response P.steps[2*b]? (msg (2*b)) v s.1) s.2) =
        response P.steps[2*a+1]? (msg (2*a+1))
          (scale a • response P.steps[2*a]? (msg (2*a)) v r.1) r.2 := by cases h; rfl
    exact hTransport (i+j.succ.val) ((i+1)+j.val) (by rw [Fin.val_succ]; omega) (raw j.succ)

/-- The array representation preserves both original messages and both
raw reply words, in their original verifier transcript order. -/
theorem attemptPathTranscript_eq_array (P : Prover) (msg : ℕ → Str)
    (i n : ℕ) (raw : ∀ j : Fin n, NativeSourceAttemptRaw P (i+j.val)) :
    attemptPathTranscript P msg (2*i) n (sourceAttemptArrayEquiv P i n raw) =
      (List.finRange n).flatMap (fun j =>
        [(msg (2*(i+j.val)),reply P.steps[2*(i+j.val)]? (raw j).1),
         (msg (2*(i+j.val)+1),reply P.steps[2*(i+j.val)+1]? (raw j).2)]) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    let raw' (j : Fin n) := laterAttemptCast P i j (raw j.succ)
    rw [sourceAttemptArrayEquiv_succ,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change [(msg (2*i),reply P.steps[2*i]? (raw 0).1),
             (msg (2*i+1),reply P.steps[2*i+1]? (raw 0).2)] ++
      attemptPathTranscript P msg (2*(i+1)) n (sourceAttemptArrayEquiv P (i+1) n raw') = _
    rw [ih]
    apply congrArg (fun g => _ ++ (List.finRange n).flatMap g)
    funext j
    have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
        (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
         [(msg (2*b),reply P.steps[2*b]? s.1),(msg (2*b+1),reply P.steps[2*b+1]? s.2)]) =
        [(msg (2*a),reply P.steps[2*a]? r.1),(msg (2*a+1),reply P.steps[2*a+1]? r.2)] := by cases h; rfl
    exact hTransport (i+j.succ.val) ((i+1)+j.val) (by rw [Fin.val_succ]; omega) (raw j.succ)

/-- The original attempt array at round zero uses the exact submitted
step indices. -/
def sourceInitialAttemptArrayEquiv (P : Prover) (N : ℕ) :
    (∀ j : Fin N, NativeSourceAttemptRaw P j.val) ≃ AttemptPath P 0 N :=
  (Equiv.piCongrRight fun (i : Fin N) => Equiv.cast (congrArg (NativeSourceAttemptRaw P) (Nat.zero_add i.val).symm)).trans
    (sourceAttemptArrayEquiv P 0 N)

theorem weightedAttemptPathState_eq_initialArray (P : Prover) (msg : ℕ → Str) (scale : ℕ → ℂ)
    (N : ℕ) (raw : ∀ j : Fin N, NativeSourceAttemptRaw P j.val) (ψ : QState P.n) :
    weightedAttemptPathState P msg scale 0 N (sourceInitialAttemptArrayEquiv P N raw) ψ =
      (List.finRange N).foldl (fun φ j =>
        response P.steps[2*j.val+1]? (msg (2*j.val+1))
          (scale j.val • response P.steps[2*j.val]? (msg (2*j.val)) φ (raw j).1) (raw j).2) ψ := by
  let castArray (j : Fin N) : NativeSourceAttemptRaw P (0+j.val) :=
    Equiv.cast (congrArg (NativeSourceAttemptRaw P) (Nat.zero_add j.val).symm) (raw j)
  have h := weightedAttemptPathState_eq_array P msg scale 0 N castArray ψ
  have hCast : sourceInitialAttemptArrayEquiv P N raw = sourceAttemptArrayEquiv P 0 N castArray := by
    rw [sourceInitialAttemptArrayEquiv,Equiv.trans_apply]
    congr 1
  rw [hCast,h]
  apply congrArg (fun step => (List.finRange N).foldl step ψ)
  funext φ i
  have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
      (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
       response P.steps[2*b+1]? (msg (2*b+1))
         (scale b • response P.steps[2*b]? (msg (2*b)) φ s.1) s.2) =
       response P.steps[2*a+1]? (msg (2*a+1))
         (scale a • response P.steps[2*a]? (msg (2*a)) φ r.1) r.2 := by cases h; rfl
  exact hTransport i.val (0+i.val) (Nat.zero_add i.val).symm (raw i)

theorem attemptPathTranscript_eq_initialArray (P : Prover) (msg : ℕ → Str)
    (N : ℕ) (raw : ∀ j : Fin N, NativeSourceAttemptRaw P j.val) :
    attemptPathTranscript P msg 0 N (sourceInitialAttemptArrayEquiv P N raw) =
      (List.finRange N).flatMap (fun j =>
        [(msg (2*j.val),reply P.steps[2*j.val]? (raw j).1),
         (msg (2*j.val+1),reply P.steps[2*j.val+1]? (raw j).2)]) := by
  let castArray (j : Fin N) : NativeSourceAttemptRaw P (0+j.val) :=
    Equiv.cast (congrArg (NativeSourceAttemptRaw P) (Nat.zero_add j.val).symm) (raw j)
  have hCast : sourceInitialAttemptArrayEquiv P N raw = sourceAttemptArrayEquiv P 0 N castArray := by
    rw [sourceInitialAttemptArrayEquiv,Equiv.trans_apply]
    congr 1
  rw [hCast,attemptPathTranscript_eq_array P msg 0 N castArray]
  apply congrArg (fun f => (List.finRange N).flatMap f)
  funext j
  have hTransport (a b : ℕ) (h : a = b) (r : NativeSourceAttemptRaw P a) :
      (let s := Equiv.cast (congrArg (NativeSourceAttemptRaw P) h) r
       [(msg (2*b),reply P.steps[2*b]? s.1),(msg (2*b+1),reply P.steps[2*b+1]? s.2)]) =
      [(msg (2*a),reply P.steps[2*a]? r.1),(msg (2*a+1),reply P.steps[2*a+1]? r.2)] := by cases h; rfl
  exact hTransport j.val (0+j.val) (Nat.zero_add j.val).symm (raw j)

end QSampVerif.NativeFixedTranscript
