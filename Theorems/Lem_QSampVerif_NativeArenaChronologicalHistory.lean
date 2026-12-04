import Theorems.Lem_QSampVerif_NativeArenaHistoryWeights

set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt
open scoped BigOperators Classical

/-- Raw records stay distinct even when an earlier outcome is ignored
by the verifier's next request. -/
abbrev NativeArenaHistory (R : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | t+1 => NativeArenaHistory R t × R t

noncomputable instance nativeArenaHistoryFintype (R : ℕ → Type) [∀ j, Fintype (R j)] :
    ∀ t, Fintype (NativeArenaHistory R t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t+1 =>
    letI : Fintype (NativeArenaHistory R t) := nativeArenaHistoryFintype R t
    inferInstanceAs (Fintype (NativeArenaHistory R t × R t))

def nativeArenaHistoryRead {m : ℕ} {R : ℕ → Type} (read : ∀ j, Qubits m → R j) (x : Qubits m) :
    ∀ t, NativeArenaHistory R t
  | 0 => ()
  | t+1 => (nativeArenaHistoryRead read x t, read t x)

def nativeArenaHistoryGet {R : ℕ → Type} : ∀ t, NativeArenaHistory R t → (j : ℕ) → j < t → R j
  | 0, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | t+1, p, j, hj => if h : j = t then h.symm ▸ p.2
    else nativeArenaHistoryGet t p.1 j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) h)

theorem nativeArenaHistoryGet_read {m : ℕ} {R : ℕ → Type} (read : ∀ j, Qubits m → R j) (x : Qubits m)
    (t j : ℕ) (hj : j < t) : nativeArenaHistoryGet t (nativeArenaHistoryRead read x t) j hj = read j x := by
  induction t with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ t ih =>
    by_cases h : j = t
    · subst j
      simp only [nativeArenaHistoryGet,nativeArenaHistoryRead,dif_pos rfl]
    · simpa only [nativeArenaHistoryGet,nativeArenaHistoryRead,dif_neg h] using ih (lt_of_le_of_ne (Nat.le_of_lt_succ hj) h)

theorem nativeArenaHistoryRead_agree {m : ℕ} {R : ℕ → Type} (read : ∀ j, Qubits m → R j) (x y : Qubits m)
    (t : ℕ) (h : ∀ j < t, read j x = read j y) : nativeArenaHistoryRead read x t = nativeArenaHistoryRead read y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact Prod.ext (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h t (Nat.lt_succ_self t))

/-- This path's logical live amplitude depends only on its original
reply, sign, and label history. The classical workspace is carried in
a separate basis assignment for the physical replay. -/
noncomputable def nativeArenaHistoryKet {R : ℕ → Type} {liveWidth : ℕ → ℕ}
    (next : ∀ j, R j → QState (liveWidth j) → QState (liveWidth (j+1))) (start : QState (liveWidth 0)) :
    ∀ t, NativeArenaHistory R t → QState (liveWidth t)
  | 0, _ => start
  | t+1, p => next t p.2 (nativeArenaHistoryKet next start t p.1)

theorem nativeArenaHistoryKet_congr {R : ℕ → Type} {liveWidth : ℕ → ℕ}
    (a b : ∀ j, R j → QState (liveWidth j) → QState (liveWidth (j+1))) (start : QState (liveWidth 0))
    (t : ℕ) (h : ∀ j < t, a j = b j) : nativeArenaHistoryKet a start t = nativeArenaHistoryKet b start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    have hOld := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    exact (congrFun (congrFun (h t (Nat.lt_succ_self t)) p.2) (nativeArenaHistoryKet a start t p.1)).trans
      (congrArg (b t p.2) (congrFun hOld p.1))

private noncomputable def nativeArenaHistoryLog {m rounds : ℕ} {R : ℕ → Type} {valid : ℕ → Qubits m → Prop}
    (advance : ∀ i : Fin rounds, { x : Qubits m // valid i.val x } → R i.val → { y : Qubits m // valid (i.val+1) y })
    (start : {x : Qubits m // valid 0 x}) : ∀ (t : ℕ), t ≤ rounds → NativeArenaHistory R t → { x : Qubits m // valid t x }
  | 0, _, _ => start
  | t+1, h, p => advance ⟨t,h⟩ (nativeArenaHistoryLog advance start t (Nat.le_of_succ_le h) p.1) p.2

/-- Replay the literal circuit on all prefixes with fixed initial
spectators. The same independently specified logical Kraus ket appears
in each path, and the physical saved registers read back that path. -/
theorem nativeArena_chronologicalHistory {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (R : ℕ → Type) [∀ j, Fintype (R j)] (liveWidth : ℕ → ℕ)
    (live : ∀ t, t ≤ rounds → Fin (liveWidth t) ↪ Fin (arenaWidth n rounds extra))
    (read : ∀ j, Qubits (arenaWidth n rounds extra) → R j)
    (next : ∀ j, R j → QState (liveWidth j) → QState (liveWidth (j+1)))
    (valid : ℕ → Qubits (arenaWidth n rounds extra) → Prop)
    (startLog : Qubits (arenaWidth n rounds extra)) (startKet : QState (liveWidth 0)) (hStart : valid 0 startLog)
    (hStep : ∀ (i : Fin rounds) (x : Qubits (arenaWidth n rounds extra)), valid i.val x →
      ∃ y : R i.val → Qubits (arenaWidth n rounds extra), (∀ r, valid (i.val+1) (y r)) ∧
        (∀ r, read i.val (y r) = r) ∧ (∀ r j, j < i.val → read j (y r) = read j x) ∧
        ∀ ψ, runLayered ((A i).circuit i) (Steane.spectatorAmplitude (live i.val i.isLt.le) x ψ) =
          ∑ r, Steane.spectatorAmplitude (live (i.val+1) i.isLt) (y r) (next i.val r ψ)) :
    ∃ log : ∀ t, t ≤ rounds → NativeArenaHistory R t → Qubits (arenaWidth n rounds extra),
      (∀ t ht p, valid t (log t ht p)) ∧ (∀ t ht p, nativeArenaHistoryRead read (log t ht p) t = p) ∧
      ∀ t ht, runLayered (prefixCircuit A [] t) (Steane.spectatorAmplitude (live 0 (Nat.zero_le _)) startLog startKet) =
        ∑ p : NativeArenaHistory R t, Steane.spectatorAmplitude (live t ht) (log t ht p) (nativeArenaHistoryKet next startKet t p) := by
  classical
  choose update hValid hRead hOlder hRun using hStep
  let m := arenaWidth n rounds extra
  let advance (i : Fin rounds) (x : { x : Qubits m // valid i.val x }) (r : R i.val) :=
    (⟨update i x.val x.property r,hValid i x.val x.property r⟩ : { y : Qubits m // valid (i.val+1) y })
  let log := nativeArenaHistoryLog advance (⟨startLog,hStart⟩ : { x : Qubits m // valid 0 x })
  refine ⟨fun t ht p => (log t ht p).val, fun t ht p => (log t ht p).property, ?_, ?_⟩
  · intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro ht p
      let i : Fin rounds := ⟨t,ht⟩
      let old := log t (Nat.le_of_succ_le ht) p.1
      let y := update i old.val old.property p.2
      have hEarlier := nativeArenaHistoryRead_agree read y old.val t (hOlder i old.val old.property p.2)
      exact Prod.ext (hEarlier.trans (ih _ p.1)) (hRead i old.val old.property p.2)
  · let state (t : ℕ) (p : NativeArenaHistory R t) : QState m :=
      if ht : t ≤ rounds then Steane.spectatorAmplitude (live t ht) (log t ht p).val (nativeArenaHistoryKet next startKet t p) else 0
    have hState (t : ℕ) (ht : t ≤ rounds) (p : NativeArenaHistory R t) :
        state t p = Steane.spectatorAmplitude (live t ht) (log t ht p).val (nativeArenaHistoryKet next startKet t p) := dif_pos ht
    let split (t : ℕ) : NativeArenaHistory R (t+1) ≃ NativeArenaHistory R t × R t := Equiv.refl _
    have hInitial : Steane.spectatorAmplitude (live 0 (Nat.zero_le _)) startLog startKet = ∑ p : NativeArenaHistory R 0, state 0 p := by
      rw [Fintype.sum_unique]
      exact (hState 0 (Nat.zero_le _) ()).symm
    have hBranch (i : Fin rounds) (p : NativeArenaHistory R i.val) :
        runLayered ((A i).circuit i) (state i.val p) = ∑ r : R i.val, state (i.val+1) ((split i.val).symm (p,r)) := by
      rw [hState i.val i.isLt.le p]
      let old := log i.val i.isLt.le p
      have h := hRun i old.val old.property (nativeArenaHistoryKet next startKet i.val p)
      exact h.trans (Finset.sum_congr rfl (fun r _ => (hState (i.val+1) i.isLt (p,r)).symm))
    intro t ht
    exact (runPrefix_eq_historySum A _ R (NativeArenaHistory R) split state hInitial hBranch t ht).trans
      (Finset.sum_congr rfl fun p _ => hState t ht p)

end QSampVerif.HNTest.NativeLabel
