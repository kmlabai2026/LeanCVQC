import Theorems.Lem_QSampVerif_NativeAdaptiveTranscript
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Chronological endpoint of a fixed number of rounds. -/
private def pathEnd (i : ℕ) : ℕ → ℕ
  | 0 => i
  | k+1 => pathEnd (i+1) k

private theorem pathEnd_eq (i k : ℕ) : pathEnd i k = i+k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [pathEnd,ih]; omega

private def joinPaths (P : Prover) (tail : ℕ) : ∀ (i k : ℕ),
    Path P i k → Path P (pathEnd i k) tail → Path P i (tail+k)
  | _,0,_,q => q
  | i,k+1,(a,rest),q => (a,joinPaths P tail (i+1) k rest q)

/-- Join a fixed prefix report path and a chronological suffix into a
single actual path of the same prover. -/
def appendPath (P : Prover) (i k m : ℕ) (left : Path P i k) (right : Path P (i+k) m) : Path P i (k+m) :=
  (Nat.add_comm m k) ▸ joinPaths P m i k left ((pathEnd_eq i k).symm ▸ right)

private def joinPathsEquiv (P : Prover) (tail : ℕ) : (i k : ℕ) →
    Path P i k × Path P (pathEnd i k) tail ≃ Path P i (tail+k)
  | i,0 => by
    change Unit × Path P i tail ≃ Path P i tail
    exact Equiv.uniqueProd _ _
  | i,k+1 => (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (joinPathsEquiv P tail (i+1) k))

private theorem joinPathsEquiv_apply (P : Prover) (m i k : ℕ) (a : Path P i k) (b : Path P (pathEnd i k) m) :
    joinPathsEquiv P m i k (a,b) = joinPaths P m i k a b := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,t⟩ := a
    change (x,joinPathsEquiv P m (i+1) k (t,b)) = (x,joinPaths P m (i+1) k t b)
    exact congrArg (fun r => (x,r)) (ih (i+1) t b)

/-- An original chronological prefix and suffix form a bijection onto
all paths of the combined physical window. The join keeps every raw
reply at its original prover step. -/
def appendPathEquiv (P : Prover) (i k m : ℕ) : Path P i k × Path P (i+k) m ≃ Path P i (k+m) :=
  (((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => Path P j m) (pathEnd_eq i k).symm))).trans
    (joinPathsEquiv P m i k)).trans (Equiv.cast (congrArg (Path P i) (Nat.add_comm m k)))

private theorem castPathStart {P : Prover} {i j k : ℕ} (h : i = j) (p : Path P i k) :
    Equiv.cast (congrArg (fun t => Path P t k) h) p = h ▸ p := by
  subst j
  rfl

private theorem castPathCount {P : Prover} {i k m : ℕ} (h : k = m) (p : Path P i k) :
    Equiv.cast (congrArg (Path P i) h) p = h ▸ p := by
  subst m
  rfl

@[simp]
theorem appendPathEquiv_apply (P : Prover) (i k m : ℕ) (a : Path P i k) (b : Path P (i+k) m) :
    appendPathEquiv P i k m (a,b) = appendPath P i k m a b := by
  let endPath := Equiv.cast (congrArg (fun j => Path P j m) (pathEnd_eq i k).symm) b
  change Equiv.cast (congrArg (Path P i) (Nat.add_comm m k)) (joinPathsEquiv P m i k (a,endPath)) = _
  rw [joinPathsEquiv_apply,castPathCount]
  unfold appendPath endPath
  rw [castPathStart]

private theorem joinPaths_head {P : Prover} (m : ℕ) (i k : ℕ)
    {a b : Path P i k} {c d : Path P (pathEnd i k) m}
    (h : joinPaths P m i k a c = joinPaths P m i k b d) : a = b := by
  induction k generalizing i with
  | zero => cases a; cases b; rfl
  | succ k ih =>
    obtain ⟨ao,ar⟩ := a
    obtain ⟨bo,br⟩ := b
    change (ao,joinPaths P m (i+1) k ar c) = (bo,joinPaths P m (i+1) k br d) at h
    have hf : ao = bo := congrArg (fun p : Outcome P.steps[i]? × Path P (i+1) (m+k) => p.1) h
    have ht := congrArg (fun p : Outcome P.steps[i]? × Path P (i+1) (m+k) => p.2) h
    exact Prod.ext hf (ih _ ht)

theorem appendPath_head {P : Prover} {i k m : ℕ}
    {a b : Path P i k} {c d : Path P (i+k) m} (h : appendPath P i k m a c = appendPath P i k m b d) : a = b := by
  unfold appendPath at h
  have strip {u w : ℕ} (he : u = w) {x y : Path P i u}
      (hs : (he ▸ x : Path P i w) = (he ▸ y : Path P i w)) : x = y := by cases he; exact hs
  exact joinPaths_head m i k (strip (Nat.add_comm m k) h)

private theorem adaptivePath_joinPaths (P : Prover) (next : Transcript → Str) (m : ℕ) (i k : ℕ)
    (a : Path P i k) (b : Path P (pathEnd i k) m) (past : Transcript) (state : QState P.n) :
    let cut := adaptivePath P next i k a past state
    adaptivePath P next i (m+k) (joinPaths P m i k a b) past state =
      adaptivePath P next (pathEnd i k) m b cut.1 cut.2 := by
  induction k generalizing i past state with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,rest⟩ := a
    exact ih (i+1) rest b _ _

/-- Joining two actual paths preserves the unnormalized projected
state and every adaptive message at their original clocks. -/
theorem adaptivePath_appendPath (P : Prover) (next : Transcript → Str) (i k m : ℕ)
    (a : Path P i k) (b : Path P (i+k) m) (past : Transcript) (state : QState P.n) :
    let cut := adaptivePath P next i k a past state
    adaptivePath P next i (k+m) (appendPath P i k m a b) past state =
      adaptivePath P next (i+k) m b cut.1 cut.2 := by
  intro cut
  have he := adaptivePath_joinPaths P next m i k a ((pathEnd_eq i k).symm ▸ b) past state
  have hDuration (u w : ℕ) (h : u = w) (path : Path P i u) :
      adaptivePath P next i w (h ▸ path) past state = adaptivePath P next i u path past state := by cases h; rfl
  have hStart (u w : ℕ) (h : u = w) (path : Path P u m) :
      adaptivePath P next u m path cut.1 cut.2 = adaptivePath P next w m (h ▸ path) cut.1 cut.2 := by cases h; rfl
  have hTail : adaptivePath P next (pathEnd i k) m ((pathEnd_eq i k).symm ▸ b) cut.1 cut.2 =
      adaptivePath P next (i+k) m b cut.1 cut.2 := (hStart _ _ (pathEnd_eq i k).symm b).symm
  exact (hDuration _ _ (Nat.add_comm m k) _).trans (he.trans hTail)

private theorem adaptiveRecords_joinPaths (P : Prover) (next : Transcript → Str) (m i k : ℕ)
    (a : Path P i k) (b : Path P (pathEnd i k) m) (past : Transcript) :
    let headRecords := adaptiveRecords P next i k a past
    adaptiveRecords P next i (m+k) (joinPaths P m i k a b) past =
      headRecords ++ adaptiveRecords P next (pathEnd i k) m b (past ++ headRecords.map Prod.snd) := by
  induction k generalizing i past with
  | zero => simp [joinPaths,adaptiveRecords,pathEnd]
  | succ k ih =>
    obtain ⟨x,rest⟩ := a
    change Path P (pathEnd (i+1) k) m at b
    let row := (next past,reply P.steps[i]? x)
    let headRecords := adaptiveRecords P next (i+1) k rest (past++[row])
    change (P.steps[i]?,row) :: adaptiveRecords P next (i+1) (m+k) (joinPaths P m (i+1) k rest b) (past++[row]) =
      (P.steps[i]?,row) :: (headRecords ++ adaptiveRecords P next (pathEnd (i+1) k) m b
        (past ++ (row :: headRecords.map Prod.snd)))
    have h := congrArg (List.cons (P.steps[i]?,row)) (ih (i+1) rest b (past++[row]))
    simpa only [List.append_assoc,List.singleton_append] using h

/-- The complete native step, message, and raw reply records factor
at the exact chronological join of two original paths. -/
theorem adaptiveRecords_appendPath (P : Prover) (next : Transcript → Str) (i k m : ℕ)
    (a : Path P i k) (b : Path P (i+k) m) (past : Transcript) :
    let headRecords := adaptiveRecords P next i k a past
    adaptiveRecords P next i (k+m) (appendPath P i k m a b) past =
      headRecords ++ adaptiveRecords P next (i+k) m b (past ++ headRecords.map Prod.snd) := by
  intro headRecords
  have he := adaptiveRecords_joinPaths P next m i k a ((pathEnd_eq i k).symm ▸ b) past
  have hDuration (u w : ℕ) (h : u = w) (path : Path P i u) :
      adaptiveRecords P next i w (h ▸ path) past = adaptiveRecords P next i u path past := by cases h; rfl
  have hStart (u w : ℕ) (h : u = w) (path : Path P u m) :
      adaptiveRecords P next u m path (past ++ headRecords.map Prod.snd) =
        adaptiveRecords P next w m (h ▸ path) (past ++ headRecords.map Prod.snd) := by cases h; rfl
  have hTail : adaptiveRecords P next (pathEnd i k) m ((pathEnd_eq i k).symm ▸ b) (past ++ headRecords.map Prod.snd) =
      adaptiveRecords P next (i+k) m b (past ++ headRecords.map Prod.snd) := (hStart _ _ (pathEnd_eq i k).symm b).symm
  exact (hDuration _ _ (Nat.add_comm m k) _).trans (he.trans (congrArg (headRecords ++ ·) hTail))

end QSampVerif.NativeFixedTranscript
