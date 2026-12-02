import Theorems.Lem_QSampVerif_RealComparator
import Theorems.Lem_QSampVerif_TicketIntervals

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms ReversibleBitGate

/-- The six operations selected by the four dyadic intervals and their two cancelling fillers.
The Z on the flag supplies the sign of the negated operations. -/
def realTicketBranchWord {n : ℕ} (flag data phase zero spare : Fin n) (i : Fin 6) : List (RealInstr n) :=
  ![[], RealInstr.czWord flag data spare,
    RealInstr.czWord flag phase spare ++ RealInstr.cxWord flag phase spare,
    RealInstr.zWord flag zero spare ++ RealInstr.czWord flag data spare ++
      RealInstr.czWord flag phase spare ++ RealInstr.cxWord flag phase spare,
    [], RealInstr.zWord flag zero spare] i

/-- The sign at an output basis vector of the chosen branch. -/
def realTicketBranchSign (i : Fin 6) (selected data phase : Bool) : ℝ :=
  if selected && (![false, data, !phase, xor data phase, false, true] i) then -1 else 1

/-- The phase bit of the input associated with an output basis vector of a branch. -/
def realTicketBranchBit (i : Fin 6) (selected phase : Bool) : Bool :=
  xor phase (selected && (i == 2 || i == 3))

theorem eval_realTicketBranchWord {n : ℕ} (flag data phase zero spare : Fin n)
    (hfp : flag ≠ phase) (hfz : flag ≠ zero) (hfa : flag ≠ spare)
    (hdp : data ≠ phase) (hpz : phase ≠ zero) (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare)
    (i : Fin 6) (φ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    RealInstr.evalWord (realTicketBranchWord flag data phase zero spare i) φ x =
      realTicketBranchSign i (x flag) (x data) (x phase) *
        φ (Function.update x phase (realTicketBranchBit i (x flag) (x phase))) := by
  have hSame (b : Bool) (hb : x phase = b) : Function.update x phase b = x := by
    rw [← hb, Function.update_eq_self]
  fin_cases i <;> simp [realTicketBranchWord, realTicketBranchSign, realTicketBranchBit]
  all_goals
    simp only [RealInstr.evalWord_append,
      RealInstr.czWord_apply flag data spare hfa hda, RealInstr.czWord_apply flag phase spare hfa hpa,
      RealInstr.cxWord_apply flag phase spare hfp hfa hpa,
      RealInstr.zWord_apply flag zero spare hfz hfa hza,
      Function.update_self, Function.update_of_ne hfp, Function.update_of_ne hdp,
      Function.update_of_ne hpz.symm]
  all_goals
    cases hF : x flag <;> cases hD : x data <;> cases hP : x phase <;>
      simp [hx, hSame _ hP]

private theorem realTicketBranchWord_distinct {n : ℕ} (flag data phase zero spare : Fin n)
    (hfd : flag ≠ data) (hfp : flag ≠ phase) (hfz : flag ≠ zero) (hfa : flag ≠ spare)
    (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare) (i : Fin 6) :
    ∀ q ∈ realTicketBranchWord flag data phase zero spare i, q.DistinctWires := by
  intro q hq
  have hData := RealInstr.czWord_distinct flag data spare hfd hfa hda q
  have hPhaseZ := RealInstr.czWord_distinct flag phase spare hfp hfa hpa q
  have hPhaseX := RealInstr.cxWord_distinct flag phase spare hfp hfa hpa q
  have hSign := RealInstr.zWord_distinct flag zero spare hfz hfa hza q
  fin_cases i <;> simp [realTicketBranchWord] at hq <;> tauto

/-- Compute the interval predicate, apply the corresponding signed permutation, and
erase the comparator workspace. -/
def realTicketControlledWord {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) (i : Fin 6) : List (RealInstr n) :=
  let g := intervalFlagGates (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
  let flag := w ⟨3 * (bits + 1) + 2, by omega⟩
  compileReal w zero spare g ++ realTicketBranchWord flag data phase zero spare i ++
    compileReal w zero spare g.reverse

private theorem realTicketControlledWord_distinct {n : ℕ} (bits : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare) (i : Fin 6) :
    ∀ q ∈ realTicketControlledWord bits w data phase zero spare i, q.DistinctWires := by
  let lower := DyadicTickets.lowerBits bits i
  let upper := DyadicTickets.upperBits bits i
  let g := intervalFlagGates (bits + 1) lower upper
  let f : Fin (3 * (bits + 1) + 3) := ⟨3 * (bits + 1) + 2, by omega⟩
  have hLower : lower.length ≤ bits + 1 := (DyadicTickets.lowerBits_length bits i).le
  have hUpper : upper.length ≤ bits + 1 := (DyadicTickets.upperBits_length bits i).le
  have hValid : ∀ k ∈ g, k.Valid := intervalFlagGates_valid _ _ _ hLower hUpper
  have hRange : ∀ k ∈ g, ∀ j ∈ k.wires, j < 3 * (bits + 1) + 3 := by
    intro k hk j hj
    exact (intervalFlagGates_wires _ _ _ hLower hUpper k hk j hj).trans_lt (by omega)
  intro q hq
  change q ∈ compileReal w zero spare g ++ realTicketBranchWord (w f) data phase zero spare i ++
    compileReal w zero spare g.reverse at hq
  simp only [List.mem_append] at hq
  rcases hq with (h | h) | h
  · exact compileReal_distinct w zero spare hz ha hza g hRange hValid q h
  · exact realTicketBranchWord_distinct (w f) data phase zero spare (hd f) (hp f) (hz f) (ha f)
      hda hpa hza i q h
  · exact compileReal_distinct w zero spare hz ha hza g.reverse
      (fun k hk => hRange k (List.mem_reverse.mp hk))
      (fun k hk => hValid k (List.mem_reverse.mp hk)) q h

/-- Every branch uses linear size, including computation and uncomputation of the interval. -/
theorem realTicketControlledWord_length {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) (i : Fin 6) :
    (realTicketControlledWord bits w data phase zero spare i).length ≤ 480 * (bits + 1) + 240 := by
  let g := intervalFlagGates (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
  let f : Fin (3 * (bits + 1) + 3) := ⟨3 * (bits + 1) + 2, by omega⟩
  change (compileReal w zero spare g ++ realTicketBranchWord (w f) data phase zero spare i ++
    compileReal w zero spare g.reverse).length ≤ _
  have hBranch : (realTicketBranchWord (w f) data phase zero spare i).length ≤ 60 := by
    fin_cases i <;> norm_num [realTicketBranchWord]
  have hInterval : g.length ≤ 8 * (bits + 1) + 3 := by
    have h := intervalFlagGates_length (bits + 1) (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)
    rw [DyadicTickets.lowerBits_length, DyadicTickets.upperBits_length] at h
    change g.length ≤ _ at h
    omega
  have hForward := compileReal_length w zero spare g
  have hBackward := compileReal_length w zero spare g.reverse
  simp only [List.length_append, List.length_reverse] at hBackward ⊢
  omega

/-- Exact signed permutation on basis assignments with clean comparison scratch.
The ticket and auxiliary wires are preserved on either branch. -/
theorem eval_realTicketControlledWord {n : ℕ} (bits : ℕ) (hbits : 1 ≤ bits)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hdp : data ≠ phase) (hpz : phase ≠ zero) (hda : data ≠ spare) (hpa : phase ≠ spare)
    (hza : zero ≠ spare) (i : Fin 6) (ψ : Qubits n → ℝ) (x : Qubits n)
    (hx : x zero = false) (hClean : ∀ j, bits ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    let on := decide (DyadicTickets.inInterval bits i (ticketNumber (restrictBasis w x) 0 bits))
    RealInstr.evalWord (realTicketControlledWord bits w data phase zero spare i) ψ x =
      realTicketBranchSign i on (x data) (x phase) *
        ψ (Function.update x phase (realTicketBranchBit i on (x phase))) := by
  let width := bits + 1
  let lower := DyadicTickets.lowerBits bits i
  let upper := DyadicTickets.upperBits bits i
  let gates := intervalFlagGates width lower upper
  let f : Fin (3 * width + 3) := ⟨3 * width + 2, by omega⟩
  let y := runPlaced w zero gates x
  have hLower : lower.length = width := DyadicTickets.lowerBits_length bits i
  have hUpper : upper.length = width := DyadicTickets.upperBits_length bits i
  have hValid : ∀ g ∈ gates, g.Valid := intervalFlagGates_valid _ _ _ hLower.le hUpper.le
  have hRange (g : ReversibleBitGate) (hg : g ∈ gates) (j : ℕ) (hj : j ∈ g.wires) : j < 3 * width + 3 :=
    (intervalFlagGates_wires _ _ _ hLower.le hUpper.le g hg j hj).trans_lt (by omega)
  have hF : y (w f) = decide (DyadicTickets.inInterval bits i (ticketNumber (restrictBasis w x) 0 bits)) := by
    have hRestrict := congrFun (runPlaced_restrict w zero gates hRange x) (3 * width + 2)
    change restrictBasis w y (3 * width + 2) = _
      at hRestrict
    rw [restrictBasis, dif_pos (by omega)] at hRestrict
    refine hRestrict.trans (DyadicTickets.intervalFlagGates_ticket_result bits hbits i (restrictBasis w x) ?_ ?_)
    · exact hClean bits le_rfl (by omega)
    · intro j hj₁ hj₂
      exact hClean j (by omega) hj₂
  have hD : y data = x data := runPlaced_outside w zero data hd gates hRange x
  have hP : y phase = x phase := runPlaced_outside w zero phase hp gates hRange x
  have h :=
    compileReal_act_uncompute w zero spare phase hz ha hza hp hpz gates hRange hValid
      (realTicketBranchWord (w f) data phase zero spare i)
      (fun q => realTicketBranchSign i (q (w f)) (q data) (q phase))
      (fun q => realTicketBranchBit i (q (w f)) (q phase))
      (eval_realTicketBranchWord (w f) data phase zero spare (hp f) (hz f) (ha f) hdp hpz hda hpa hza i)
      ψ x hx
  change RealInstr.evalWord (realTicketControlledWord bits w data phase zero spare i) ψ x =
    realTicketBranchSign i _ _ _ * ψ (Function.update x phase (realTicketBranchBit i _ _))
  change _ = realTicketBranchSign i (y (w f)) (y data) (y phase) *
    ψ (Function.update x phase (realTicketBranchBit i (y (w f)) (y phase))) at h
  unfold realTicketControlledWord
  simpa only [hF, hD, hP] using h

private theorem restrictBasis_update_external {m n : ℕ} (w : Fin m ↪ Fin n) (phase : Fin n)
    (h : ∀ i, w i ≠ phase) (x : Qubits n) (p : Bool) :
    restrictBasis w (Function.update x phase p) = restrictBasis w x := by
  funext j
  by_cases hj : j < m
  · simp [restrictBasis, hj, Function.update_of_ne (h ⟨j, hj⟩)]
  · simp [restrictBasis, hj]

/-- Execute the six branch words. On any ticket exactly one branch is active. -/
def realTicketSelectorWord {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) : List (RealInstr n) :=
  (List.ofFn fun i : Fin 6 => realTicketControlledWord bits w data phase zero spare i).flatten

/-- Every CCZ in the ticket selector acts on three distinct wires. -/
theorem realTicketSelectorWord_distinct {n : ℕ} (bits : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hda : data ≠ spare) (hpa : phase ≠ spare) (hza : zero ≠ spare) :
    ∀ q ∈ realTicketSelectorWord bits w data phase zero spare, q.DistinctWires := by
  intro q hq
  obtain ⟨branch, hb, hq⟩ := List.mem_flatten.mp hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact realTicketControlledWord_distinct bits w data phase zero spare hd hp hz ha hda hpa hza i q hq

theorem realTicketSelectorWord_length {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (data phase zero spare : Fin n) :
    (realTicketSelectorWord bits w data phase zero spare).length ≤ 2880 * (bits + 1) + 1440 := by
  simp only [realTicketSelectorWord, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin 6, (480 * (bits + 1) + 240) :=
      Finset.sum_le_sum fun i _ => realTicketControlledWord_length bits w data phase zero spare i
    _ = _ := by simp; omega

/-- The H/CCZ selector acts according to the unique dyadic ticket interval while retaining the
ticket and erasing the comparison scratch. -/
theorem eval_realTicketSelectorWord {n : ℕ} (bits : ℕ) (hbits : 1 ≤ bits)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (data phase zero spare : Fin n)
    (hd : ∀ j, w j ≠ data) (hp : ∀ j, w j ≠ phase) (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare)
    (hdp : data ≠ phase) (hpz : phase ≠ zero) (hda : data ≠ spare) (hpa : phase ≠ spare)
    (hza : zero ≠ spare) (ψ : Qubits n → ℝ) (x : Qubits n)
    (hx : x zero = false) (hClean : ∀ j, bits ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    let ticket := ticketOfBits bits (fun i => restrictBasis w x i.val)
    let selected := DyadicTickets.interval bits hbits ticket
    RealInstr.evalWord (realTicketSelectorWord bits w data phase zero spare) ψ x =
      realTicketBranchSign selected true (x data) (x phase) *
        ψ (Function.update x phase (realTicketBranchBit selected true (x phase))) := by
  let ticket := ticketOfBits bits (fun i => restrictBasis w x i.val)
  let selected := DyadicTickets.interval bits hbits ticket
  let word := realTicketControlledWord bits w data phase zero spare
  have hTicket : ticket.val = ticketNumber (restrictBasis w x) 0 bits := ticketOfBits_restrict ..
  have hSelected (i : Fin 6) : decide (DyadicTickets.inInterval bits i (ticketNumber (restrictBasis w x) 0 bits)) =
      decide (selected = i) := by
    rw [← hTicket]
    have hI : selected = i ↔ DyadicTickets.inInterval bits i ticket.val :=
      DyadicTickets.interval_eq_iff bits hbits ticket i
    by_cases hi : selected = i
    · simp [hi, hI.mp hi]
    · have hNo : ¬ DyadicTickets.inInterval bits i ticket.val := fun h => hi (hI.mpr h)
      simp [hi, hNo]
  have hEach (i : Fin 6) (φ : Qubits n → ℝ) (p : Bool) :
      RealInstr.evalWord (word i) φ (Function.update x phase p) =
        realTicketBranchSign i (decide (selected = i)) (x data) p *
          φ (Function.update x phase (realTicketBranchBit i (decide (selected = i)) p)) := by
    let y := Function.update x phase p
    have hRestrict := restrictBasis_update_external w phase hp x p
    have hy : y zero = false := by simpa only [y, Function.update_of_ne hpz.symm] using hx
    have hClean' : ∀ j, bits ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w y j = false := by
      exact fun j hj hJ => (congrFun hRestrict j).trans (hClean j hj hJ)
    have hE := eval_realTicketControlledWord bits hbits w data phase zero spare hd hp hz ha
      hdp hpz hda hpa hza i φ y hy hClean'
    simpa only [y, hRestrict, hSelected, Function.update_of_ne hdp, Function.update_self,
      Function.update_idem] using hE
  dsimp only
  unfold realTicketSelectorWord
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    ← List.append_assoc]
  change RealInstr.evalWord (word 0 ++ word 1 ++ word 2 ++ word 3 ++ word 4 ++ word 5) ψ x =
    realTicketBranchSign selected true (x data) (x phase) *
      ψ (Function.update x phase (realTicketBranchBit selected true (x phase)))
  conv_lhs => rw [← Function.update_eq_self phase x]
  simp only [RealInstr.evalWord_append, hEach]
  generalize selected = j
  fin_cases j <;> cases x data <;> cases x phase <;>
    simp [realTicketBranchSign, realTicketBranchBit]

end QSampVerif
