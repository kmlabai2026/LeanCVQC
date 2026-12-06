import Theorems.Lem_QSampVerif_NativeFourOriginalRosterRawCut
import Theorems.Lem_QSampVerif_NativeFourOriginalRosterClearHistory

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10800
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

private theorem castWord_add {a b : ℕ} (h : a = b) (x y : Word (3*a)) :
    cast (congrArg (fun n => Word (3*n)) h) (x+y) =
      cast (congrArg (fun n => Word (3*n)) h) x + cast (congrArg (fun n => Word (3*n)) h) y := by
  subst b
  rfl

private theorem castKey_fst {a b : ℕ} (h : a = b) (p : Key (3*a)) :
    (cast (congrArg (fun n => Key (3*n)) h) p).1 = cast (congrArg (fun n => Word (3*n)) h) p.1 := by
  subst b
  rfl

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

/-- Pull a future independent key tape back along the original
mixed-width Four schedule to the current physical words. -/
noncomputable def fourOriginalRosterKeySuffix (pattern : ∀ j, Fin (width j) → Bool)
    (finish : ∀ k, FourOriginalRosterKeys d width k) :
    (k h : ℕ) → FutureUseMasks (W d width) k h → FourOriginalRosterKeys d width k
  | k,0,_ => finish k
  | k,h+1,(pad,tail) => if hk : k < jobs*(Order d).length then
      let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
        simp only [fourOriginalRosterWidth, dif_pos hk]
      (fourOriginalRosterKeyAtCut width pattern hk).symm
        (fourOriginalRosterKeySuffix pattern finish (k+1) h tail, cast (congrArg (fun n => Key (3*n)) hWidth) pad)
    else fun _ _ => 0

/-- The original accept predicate for each physical report of the
mixed-width Four roster, including the readiness guard. -/
noncomputable def fourOriginalRosterAccept (V : ∀ j, AddSubgroup (Word (width j))) (ready : ℕ → Bool)
    (k : ℕ) : Finset (Word (W d width k)) :=
  if hk : k < jobs*(Order d).length then
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
      simp only [fourOriginalRosterWidth, dif_pos hk]
    if ready k then Finset.univ.filter (fun y =>
      supportedCSSReport (V (fourOriginalRosterJob hk)) (trapBlock (cast (congrArg (fun n => Word (3*n)) hWidth) y)))
    else ∅
  else ∅

noncomputable def fourOriginalRosterResidualAt {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k)) (k : ℕ)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s k) (q : Key (W d width k)) :
    Matrix (Qubits ambient) (FourOriginalRosterWords d width (k+1) × S) ℂ :=
  if hk : k < jobs*(Order d).length then
    let hWidth : fourOriginalRosterWidth d width k = width (fourOriginalRosterJob hk) := by
      simp only [fourOriginalRosterWidth, dif_pos hk]
    fourOriginalRosterRawResidual F hk (step k) (msg k) (raw k)
      (fun v => cast (congrArg (fun n => Word (3*n)) hWidth) (select k v)) G (cast (congrArg (fun n => Key (3*n)) hWidth) q)
  else 0

theorem fourOriginalRosterResidualAt_eq_of_bad {V' : ∀ j, AddSubgroup (Word (width j))} {s' : Fin jobs → ℂ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k)) (k : ℕ)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s k) (F' : FourOriginalRosterClear d width pattern V' s' k)
    (q : Key (W d width k)) (hBad : ∀ i, (F i).bad = (F' i).bad) :
    fourOriginalRosterResidualAt step msg raw select k G F q = fourOriginalRosterResidualAt step msg raw select k G F' q := by
  unfold fourOriginalRosterResidualAt
  split
  · exact fourOriginalRosterRawResidual_eq_of_bad F F' _ _ _ _ _ _ _ hBad
  · rfl

/-- The exact physical average on the literal original Four clock
equals its chronological clear and ciphertext expansion. Different
jobs can have different live word widths. -/
theorem nativeFourOriginalRosterFixedRawPath_eq {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word (W d width k)) (ready : ℕ → Bool)
    (finish : ∀ k, FourOriginalRosterKeys d width k) (k h : ℕ) (hk : k+h ≤ jobs*(Order d).length)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width k × S) ℂ) (F : FourOriginalRosterClear d width pattern V s k) :
    let m := W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let seed (j t : ℕ) (tape : FutureUseMasks m j t) (ψ : FourOriginalRosterClear d width pattern V s j) :=
      ψ.padded (fourOriginalRosterKeySuffix pattern finish j t tape) aux
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (amplitudeDensity (G *ᵥ seed k h tape F))) =
    nativeFourFramedSuffix m accept (fourOriginalRosterResidualAt step msg raw select)
      (fun _ ψ q y => ψ.advanceAt q y) (fun j ψ => ψ.padded (finish j) aux) k h G F := by
  intro m accept seed
  apply nativeFourFramedSuffix_eq_original m step msg raw select accept _ _ seed (jobs*(Order d).length) _ k h hk G F
  intro j t hFit tail K ψ
  have hj : j < jobs*(Order d).length := by omega
  let live := fourOriginalRosterKeySuffix pattern finish (j+1) t tail
  by_cases hReady : ready j = true
  · let hWidth : fourOriginalRosterWidth d width j = width (fourOriginalRosterJob hj) := by
      simp only [fourOriginalRosterWidth, dif_pos hj]
    let E := Equiv.cast (congrArg (fun n => Key (3*n)) hWidth)
    let D := Equiv.cast (congrArg (fun n => Word (3*n)) hWidth)
    let sel := fun v => D (select j v)
    have hCastAdd (x y : Word (m j)) : D (x+y) = D x + D y := castWord_add hWidth x y
    have hCastFst (q : Key (m j)) : (E q).1 = D q.1 := castKey_fst hWidth q
    have hMem (y : Word (m j)) : y ∈ accept j ↔
        supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock (D y)) := by
      simp only [accept,fourOriginalRosterAccept,dif_pos hj,hReady,if_true,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    have hCard : Fintype.card (Key (m j)) = Fintype.card (Key (3*width (fourOriginalRosterJob hj))) := Fintype.card_congr E
    have hSeed (pad : Key (m j)) : seed j (t+1) (pad,tail) ψ =
        ψ.padded ((fourOriginalRosterKeyAtCut width pattern hj).symm (live,E pad)) aux := by
      change ψ.padded (fourOriginalRosterKeySuffix pattern finish j (t+1) (pad,tail)) aux = _
      rw [fourOriginalRosterKeySuffix,dif_pos hj]
      rfl
    simp only [hSeed, hMem, hCastAdd, ← hCastFst, hCard]
    let input (p : Key (3*width (fourOriginalRosterJob hj))) :=
      if supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock (sel (raw j)+p.1)) then
        amplitudeDensity (answerOperator (step j) (msg j) (raw j) *ᵥ
          (K *ᵥ ψ.padded ((fourOriginalRosterKeyAtCut width pattern hj).symm (live,p)) aux)) else 0
    change ((_ : ℂ) • ∑ pad : Key (m j), input (E pad)) = _
    rw [E.sum_comp input]
    let out (q : Key (3*width (fourOriginalRosterJob hj))) (y : Word (3*width (fourOriginalRosterJob hj))) :=
      if supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock y) then
        amplitudeDensity (fourOriginalRosterRawResidual ψ hj (step j) (msg j) (raw j) sel K q *ᵥ
          (ψ.advance hj q y).padded live aux) else 0
    have hRaw : (_ : ℂ) • (∑ p, input p) = ∑ q, ∑ y, out q y :=
      nativeFourOriginalRosterRawCut_eq ψ hj (hs _) aux (step j) (msg j) (raw j) sel K live
    refine hRaw.trans ?_
    rw [← E.sum_comp (fun q => ∑ y, out q y)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← D.sum_comp (out (E q))]
    unfold out
    rw [← Finset.sum_filter]
    have hSet : Finset.univ.filter (fun y : Word (m j) => supportedCSSReport (V (fourOriginalRosterJob hj)) (trapBlock (D y))) = accept j := by
      ext y
      exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))).trans (hMem y).symm
    rw [hSet]
    apply Finset.sum_congr rfl
    intro y _
    simp only [fourOriginalRosterResidualAt, FourOriginalRosterClear.advanceAt, dif_pos hj, seed, E, D, sel]
    rfl
  · have hEmpty : accept j = ∅ := by simp [accept, fourOriginalRosterAccept, hj, hReady]
    simp only [hEmpty,Finset.notMem_empty,if_false,Finset.sum_const_zero,smul_zero,Finset.sum_empty]

end QSampVerif.Distillation
