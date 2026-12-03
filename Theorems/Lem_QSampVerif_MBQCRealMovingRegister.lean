import Theorems.Lem_QSampVerif_MBQCRealPhysicalStep
import Theorems.Lem_QSampVerif_MBQCTrapProduct

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

noncomputable section

namespace MBQCRegister

variable {rows n : ℕ}

/-- Unused graph wires and past message and measurement coordinates
surround the current, possibly entangled, live column. -/
def outside (addr : Fin rows ↪ Fin n) : Finset (Fin n) := Finset.univ.filter (fun q => q ∉ Set.range addr)

@[simp] theorem mem_outside (addr : Fin rows ↪ Fin n) (q : Fin n) :
    q ∈ outside addr ↔ q ∉ Set.range addr := by simp [outside]

def state (addr : Fin rows ↪ Fin n) (u : QState rows) (ket : Fin n → Bool → ℂ) : QState n :=
  fun x => u (x ∘ addr) * ∏ q ∈ outside addr, ket q (x q)

def move (addr : Fin rows ↪ Fin n) (row : Fin rows) (right : Fin n) (hRight : right ∈ outside addr) :
    Fin rows ↪ Fin n where
  toFun := Function.update (fun i => addr i) row right
  inj' := by
    intro i j h
    have hOut := (mem_outside addr right).mp hRight
    by_cases hi : i = row <;> by_cases hj : j = row
    · exact hi.trans hj.symm
    · subst i
      simp only [Function.update_self, Function.update_of_ne hj] at h
      exact False.elim (hOut ⟨j,h.symm⟩)
    · subst j
      simp only [Function.update_self, Function.update_of_ne hi] at h
      exact False.elim (hOut ⟨i,h⟩)
    · exact addr.injective (by simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using h)

private theorem outside_move (addr : Fin rows ↪ Fin n) (row : Fin rows) (right : Fin n) (hRight : right ∈ outside addr) :
    outside (move addr row right hRight) = insert (addr row) ((outside addr).erase right) := by
  have hOut := (mem_outside addr right).mp hRight
  ext q
  simp only [mem_outside, Finset.mem_insert, Finset.mem_erase]
  by_cases hq : q = addr row
  · subst q
    change ¬ (∃ i, Function.update (fun i => addr i) row right i = addr row) ↔ _
    rw [eq_self_iff_true, true_or]
    refine iff_true_intro (fun ⟨i,hi⟩ => ?_)
    by_cases hr : i = row
    · subst i
      rw [Function.update_self] at hi
      exact hOut ⟨row,hi.symm⟩
    · rw [Function.update_of_ne hr] at hi
      exact hr (addr.injective hi)
  · constructor
    · intro h
      refine Or.inr ⟨fun he => h ⟨row,?_⟩,?_⟩
      · change Function.update (fun i => addr i) row right row = q
        simpa only [Function.update_self] using he.symm
      rintro ⟨i,hi⟩
      have hne : i ≠ row := fun he => hq (he ▸ hi.symm)
      apply h
      refine ⟨i,?_⟩
      change Function.update (fun i => addr i) row right i = q
      simpa only [Function.update_of_ne hne] using hi
    · intro h ⟨i,hi⟩
      obtain ⟨hr,hOld⟩ := h.resolve_left hq
      change Function.update (fun i => addr i) row right i = q at hi
      by_cases he : i = row
      · subst i
        rw [Function.update_self] at hi
        exact hr hi.symm
      · rw [Function.update_of_ne he] at hi
        exact hOld ⟨i,hi⟩

private theorem missing_mask {q : Fin n} (w : List (Fin n)) (packet : Str) (h : q ∉ w) :
    xmask w (padEnc packet) q = false := by
  simp only [xmask, List.any_eq_false]
  intro j _
  have hGet : w.get j ≠ q := fun he => h (he ▸ List.get_mem w j)
  simpa only [decide_eq_false hGet, Bool.false_and] using Bool.false_ne_true

theorem loadX_state (addr : Fin rows ↪ Fin n) (u : QState rows) (ket : Fin n → Bool → ℂ)
    (w : List (Fin n)) (packet : Str) (hOutside : ∀ i, addr i ∉ w) :
    loadX w (padEnc packet) (state addr u ket) = state addr u (TrapCopy.loadKets w packet ket) := by
  funext x
  have h : (fun q => xor (x q) (xmask w (padEnc packet) q)) ∘ addr = x ∘ addr := by
    funext i
    change xor (x (addr i)) (xmask w (padEnc packet) (addr i)) = x (addr i)
    rw [missing_mask w packet (hOutside i), Bool.xor_false]
  simp only [loadX, state, h, TrapCopy.loadKets]

theorem zero_of_basisFactor (addr : Fin rows ↪ Fin n) (u : QState rows) (ket : Fin n → Bool → ℂ) (x : Qubits n)
    (q : Fin n) (hq : q ∈ outside addr) (hKet : ket q = Pi.single false (1 : ℂ)) (hψ : state addr u ket x ≠ 0) :
    x q = false := by
  by_contra hn
  apply hψ
  unfold state
  rw [← Finset.prod_erase_mul _ _ hq, hKet, Pi.single_apply, if_neg hn, mul_zero, mul_zero]

theorem apply1_state (addr : Fin rows ↪ Fin n) (r : Fin rows) (M : Matrix Bool Bool ℂ)
    (u : QState rows) (ket : Fin n → Bool → ℂ) :
    apply1 M (addr r) (state addr u ket) = state addr (apply1 M r u) ket := by
  funext x
  simp only [apply1,state,Finset.sum_mul,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hAddr : (Function.update x (addr r) a : Qubits n) ∘ addr = Function.update (x ∘ addr) r a := by
    funext i
    by_cases hi : i = r
    · subst i
      simp
    · have h := fun he => hi (addr.injective he)
      simp only [Function.comp_apply,Function.update_of_ne hi,Function.update_of_ne h]
  have hOther : (∏ q ∈ outside addr, ket q (Function.update x (addr r) a q)) =
      ∏ q ∈ outside addr, ket q (x q) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [Function.update_of_ne (fun h => (mem_outside _ _).mp hq ⟨r,h.symm⟩)]
  rw [hAddr,hOther,mul_assoc]

/-- All vertical gates are diagonal in the live address basis. The
spectator product is literally unchanged under the matching. -/
theorem vertical_state (addr : Fin rows ↪ Fin n) (r s : Fin rows) (h : r ≠ s)
    (u : QState rows) (ket : Fin n → Bool → ℂ) :
    runLayered (mbqcVerticalRound (addr r) (addr s) (fun he => h (addr.injective he))).circ
        (state addr u ket) = state addr (runLayered (mbqcVerticalRound r s h).circ u) ket := by
  funext x
  rw [mbqcVerticalRound_run]
  unfold state
  rw [mbqcVerticalRound_run]
  change _ = (if (x (addr r) && x (addr s)) then -u (x ∘ addr) else u (x ∘ addr)) * _
  split <;> simp

/-- Physical horizontal teleportation on an entangled live column.
It replaces the row address by the successor, applies the exact
ciphertext branch to that row, and saves the old raw result. -/
theorem horizontal_move (P : MBQCHorizontalPorts n) (site : RealTeleportSite) (mask : Bool)
    (hm : site.mask = (mask.toNat : ZMod 2))
    (addr : Fin rows ↪ Fin n) (row : Fin rows) (hLeft : addr row = P.left) (hRight : P.right ∈ outside addr)
    (u : QState rows) (ket : Fin n → Bool → ℂ)
    (hScratch : P.scratch ∈ outside addr) (hScratchZero : ket P.scratch = Pi.single false (1 : ℂ))
    (hMessage : ∀ j, P.message j ∈ outside addr) (hMessageZero : ∀ j, ket (P.message j) = Pi.single false (1 : ℂ))
    (hSuccessor : ket P.right = site.freshCiphertext) :
    let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
    let packet := List.ofFn (phaseBits δ)
    let nextAddr := move addr row P.right hRight
    let next := Function.update (TrapCopy.loadKets P.step.inW packet ket) P.left (Pi.single site.report (1 : ℂ))
    project P.step.outW (fun _ => site.report)
      (runLayered P.step.circ (loadX P.step.inW (padEnc packet) (state addr u ket))) =
      state nextAddr (apply1 site.ciphertextBranch row u) next := by
  let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
  let packet := List.ofFn (phaseBits δ)
  let loaded := TrapCopy.loadKets P.step.inW packet ket
  let nextAddr := move addr row P.right hRight
  let next := Function.update loaded P.left (Pi.single site.report (1 : ℂ))
  let S := (outside addr).erase P.right
  let spectator (x : Qubits n) : ℂ := ∏ q ∈ S, loaded q (x q)
  have hOutside (i : Fin rows) : addr i ∉ P.step.inW := by
    change addr i ∉ List.ofFn P.message
    rw [List.mem_ofFn]
    rintro ⟨j,hj⟩
    exact (mem_outside _ _).mp (hMessage j) ⟨i,hj.symm⟩
  have hFresh (x : Qubits n) (hx : state addr u ket x ≠ 0) :
      x P.scratch = false ∧ ∀ j, x (P.message j) = false :=
    ⟨zero_of_basisFactor addr u ket x _ hScratch hScratchZero hx,
      fun j => zero_of_basisFactor addr u ket x _ (hMessage j) (hMessageZero j) hx⟩
  have hReport (x : Qubits n) :
      (∀ j : Fin P.step.outW.length, x (P.step.outW.get j) = site.report) ↔ x P.left = site.report := by
    change (∀ j : Fin ([P.left] : List (Fin n)).length, x ([P.left].get j) = site.report) ↔ _
    exact ⟨fun h => h 0, fun h j => by fin_cases j; exact h⟩
  have hOld (q : Fin n) (hq : q ∈ S) : q ≠ P.left := fun h => (mem_outside _ _).mp (Finset.mem_erase.mp hq).2
    ⟨row,hLeft.trans h.symm⟩
  have hFreeze (x : Qubits n) (a : Bool) : spectator (Function.update x P.left a) = spectator x := by
    unfold spectator
    apply Finset.prod_congr rfl
    intro q hq
    rw [Function.update_of_ne (hOld q hq)]
  have hRightLoaded : loaded P.right = site.freshCiphertext := by
    refine (TrapCopy.loadKets_outside _ _ _ ?_).trans hSuccessor
    change P.right ∉ List.ofFn P.message
    rw [List.mem_ofFn]
    exact fun ⟨j,hj⟩ => P.messageRight j hj
  have hInput (x : Qubits n) : loadX P.step.inW (padEnc packet) (state addr u ket) x =
      (spectator x * u (x ∘ addr)) * site.freshCiphertext (x P.right) := by
    rw [loadX_state addr u ket P.step.inW packet hOutside]
    unfold state
    rw [← Finset.prod_erase_mul _ _ hRight]
    change u (x ∘ addr) * (spectator x * loaded P.right (x P.right)) = _
    rw [hRightLoaded]
    ring
  have hNext (x : Qubits n) : (∏ q ∈ outside nextAddr, next q (x q)) =
      (if x P.left = site.report then 1 else 0) * spectator x := by
    have hMoved : outside nextAddr = insert P.left S := by
      rw [show nextAddr = move addr row P.right hRight from rfl, outside_move, hLeft]
    rw [hMoved, Finset.prod_insert (fun hq => hOld P.left hq rfl)]
    have he : (∏ q ∈ S, next q (x q)) = spectator x := by
      apply Finset.prod_congr rfl
      intro q hq
      simp only [next, Function.update_of_ne (hOld q hq)]
    simp only [he, next, Function.update_self, Pi.single_apply]
  funext x
  unfold project
  rw [if_congr (hReport x) rfl rfl]
  change _ = (apply1 site.ciphertextBranch row u) (x ∘ nextAddr) * ∏ q ∈ outside nextAddr, next q (x q)
  rw [hNext]
  by_cases hx : x P.left = site.report
  · rw [if_pos hx, if_pos hx, one_mul]
    exact (P.ciphertextReply_move site mask hm (state addr u ket) hFresh addr row hLeft u spectator hFreeze hInput x hx).trans (mul_comm _ _)
  · rw [if_neg hx, if_neg hx, zero_mul, mul_zero]

end MBQCRegister

end

end QSampVerif
