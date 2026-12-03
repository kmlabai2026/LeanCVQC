import Theorems.Lem_QSampVerif_MBQCPhysicalResponses

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

namespace TrapCopy

/-- Product amplitudes indexed by the physical wires, including both
encrypted data and the computational-basis message workspace. -/
def wireProduct {n : ℕ} (ket : Fin n → Bool → ℂ) : QState n :=
  fun x => ∏ q, ket q (x q)

private def outsidePair {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n) (x : Qubits n) : ℂ :=
  ∏ q ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, ket q (x q)

private theorem wireProduct_pair {n : ℕ} (ket : Fin n → Bool → ℂ) {a b : Fin n} (hne : a ≠ b)
    (x : Qubits n) : wireProduct ket x = outsidePair ket a b x * (ket a (x a) * ket b (x b)) := by
  unfold wireProduct outsidePair
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
  ring

private theorem outsidePair_update {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n)
    (u v : Bool → ℂ) (x : Qubits n) (d : Bool) :
    outsidePair (Function.update (Function.update ket b v) a u) a b (Function.update x a d) =
      outsidePair ket a b x := by
  unfold outsidePair
  apply Finset.prod_congr rfl
  intro q hq
  have ha := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
  have hb := (Finset.mem_erase.mp hq).1
  simp only [Function.update_of_ne ha, Function.update_of_ne hb]

private theorem outsidePair_update_left {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n)
    (x : Qubits n) (d : Bool) : outsidePair ket a b (Function.update x a d) = outsidePair ket a b x := by
  unfold outsidePair
  apply Finset.prod_congr rfl
  intro q hq
  exact congrArg (ket q) (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 d x)

private theorem outsidePair_update_kets {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n)
    (u v : Bool → ℂ) (x : Qubits n) :
    outsidePair (Function.update (Function.update ket b v) a u) a b x = outsidePair ket a b x := by
  have hx : Function.update x a (x a) = x := by simp
  simpa only [hx] using outsidePair_update ket a b u v x (x a)

def encryptedVertex (key : MBQCPadWord.Key) (checked : Bool) : Bool → ℂ :=
  padXT key.1 key.2 *ᵥ vertexKet checked

private theorem encryptedEdge_pair (checked : Bool) (left right : MBQCPadWord.Key) (a b : Bool) :
    ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ edgeKet checked) (a,b) =
      encryptedVertex left checked a * encryptedVertex right (!checked) b := by
  simp only [Matrix.mulVec, dotProduct, encryptedVertex, edgeKet, pairKet, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Loading a packet into a product state rewrites only its listed wire
factors, allowing independent fresh workspaces to be tracked locally. -/
def loadKets {n : ℕ} (w : List (Fin n)) (packet : Str) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  fun q b => ket q (xor b (xmask w (padEnc packet) q))

theorem loadX_wireProduct {n : ℕ} (w : List (Fin n)) (packet : Str) (ket : Fin n → Bool → ℂ) :
    loadX w (padEnc packet) (wireProduct ket) = wireProduct (loadKets w packet ket) := rfl

theorem loadKets_outside {n : ℕ} (w : List (Fin n)) (packet : Str) (ket : Fin n → Bool → ℂ)
    {q : Fin n} (h : q ∉ w) : loadKets w packet ket q = ket q := by
  have hm : xmask w (padEnc packet) q = false := by
    simp only [xmask, List.any_eq_false]
    intro j _
    have hGet : w.get j ≠ q := fun he => h (he ▸ List.get_mem w j)
    simpa only [decide_eq_false hGet, Bool.false_and] using Bool.false_ne_true
  funext b
  simp [loadKets, hm]

private theorem zero_of_basisFactor {n : ℕ} (ket : Fin n → Bool → ℂ) (x : Qubits n) (q : Fin n)
    (hKet : ket q = Pi.single false (1 : ℂ)) (hψ : wireProduct ket x ≠ 0) : x q = false := by
  by_contra hn
  apply hψ
  unfold wireProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), hKet, Pi.single_apply, if_neg hn, mul_zero]

private theorem project_singleton_apply {n : ℕ} (q : Fin n) (report : Bool) (ψ : QState n) (x : Qubits n) :
    project [q] (fun _ => report) ψ x = if x q = report then ψ x else 0 := by
  unfold project
  congr 1
  apply propext
  constructor
  · intro h
    exact h 0
  · intro h j
    fin_cases j
    exact h

/-- A fixed raw horizontal report leaves a product across the whole
physical register. A rejected trap report annihilates that branch. -/
theorem horizontalProduct {n : ℕ} (P : MBQCHorizontalPorts n) (checked : Bool)
    (left right : MBQCPadWord.Key) (mask report : Bool) (ket : Fin n → Bool → ℂ)
    (hLeft : ket P.left = encryptedVertex left checked)
    (hRight : ket P.right = encryptedVertex right (!checked))
    (hScratch : ket P.scratch = Pi.single false (1 : ℂ))
    (hMessage : ∀ j, ket (P.message j) = Pi.single false (1 : ℂ)) :
    let result := mbqcHorizontalResult (.trap checked) left right mask report
    let packet := List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap checked) left right mask))
    let loaded := loadKets P.step.inW packet ket
    let next := Function.update (Function.update loaded P.right (encryptedVertex result.1 (!checked)))
      P.left (Pi.single report (1 : ℂ))
    ∃ c : ℂ, (result.2 = false → c = 0) ∧
      project [P.left] (fun _ => report)
          (runLayered P.step.circ (loadX P.step.inW (padEnc packet) (wireProduct ket))) = c • wireProduct next := by
  let result := mbqcHorizontalResult (.trap checked) left right mask report
  let packet := List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap checked) left right mask))
  let loaded := loadKets P.step.inW packet ket
  let next := Function.update (Function.update loaded P.right (encryptedVertex result.1 (!checked)))
    P.left (Pi.single report (1 : ℂ))
  have hFresh (x : Qubits n) (hx : wireProduct ket x ≠ 0) :
      x P.scratch = false ∧ ∀ j, x (P.message j) = false :=
    ⟨zero_of_basisFactor ket x _ hScratch hx, fun j => zero_of_basisFactor ket x _ (hMessage j) hx⟩
  obtain ⟨c,hReject,hFiber⟩ := P.trapReply_fiber checked left right mask report (wireProduct ket) hFresh
  have hData (q : Fin n) (hq : ∀ j, P.message j ≠ q) : loaded q = ket q := by
    apply loadKets_outside
    change q ∉ List.ofFn P.message
    rw [List.mem_ofFn]
    exact fun ⟨j,he⟩ => hq j he
  refine ⟨c,hReject,?_⟩
  funext x
  rw [project_singleton_apply, Pi.smul_apply, smul_eq_mul,
    wireProduct_pair next P.leftRight, show next P.left = Pi.single report (1 : ℂ) by simp [next],
    show next P.right = encryptedVertex result.1 (!checked) by simp [next, Function.update_of_ne P.leftRight.symm],
    outsidePair_update_kets, Pi.single_apply]
  by_cases hReport : x P.left = report
  · rw [if_pos hReport, if_pos hReport, one_mul]
    have hIn (a : Bool) : loadX P.step.inW (padEnc packet) (wireProduct ket) (Function.update x P.left a) =
        outsidePair loaded P.left P.right x *
          ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ edgeKet checked) (a, x P.right) := by
      rw [loadX_wireProduct, wireProduct_pair loaded P.leftRight, outsidePair_update_left, Function.update_self,
        Function.update_of_ne P.leftRight.symm, hData _ P.messageLeft, hData _ P.messageRight, hLeft, hRight,
        encryptedEdge_pair]
    rw [hFiber x _ hReport hIn]
    change (outsidePair loaded P.left P.right x * c) * encryptedVertex result.1 (!checked) (x P.right) =
      c * (outsidePair loaded P.left P.right x * encryptedVertex result.1 (!checked) (x P.right))
    ring
  · simp [hReport]

/-- The literal vertical edge preserves all product factors other than the
two encrypted endpoints, whose keys follow the public matching update. -/
theorem verticalProduct {n : ℕ} (a b : Fin n) (hne : a ≠ b) (checked : Bool)
    (left right : MBQCPadWord.Key) (ket : Fin n → Bool → ℂ)
    (hLeft : ket a = encryptedVertex left checked) (hRight : ket b = encryptedVertex right (!checked)) :
    let keys := mbqcCZKeys left right
    let next := Function.update (Function.update ket b (encryptedVertex keys.2 (!checked))) a
      (encryptedVertex keys.1 checked)
    ∃ z : ℂ, ‖z‖ = 1 ∧ runLayered (mbqcVerticalRound a b hne).circ (wireProduct ket) =
      z • wireProduct next := by
  let keys := mbqcCZKeys left right
  let next := Function.update (Function.update ket b (encryptedVertex keys.2 (!checked))) a
    (encryptedVertex keys.1 checked)
  obtain ⟨z,hz,hFiber⟩ := mbqcVerticalRound_trapFiber a b hne checked left right (wireProduct ket)
  refine ⟨z,hz,?_⟩
  funext x
  have hIn : wireProduct ket x =
      outsidePair ket a b x * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ edgeKet checked) (x a, x b) := by
    rw [wireProduct_pair ket hne, hLeft, hRight, encryptedEdge_pair]
  rw [hFiber x _ hIn, Pi.smul_apply, smul_eq_mul, wireProduct_pair next hne, encryptedEdge_pair,
    show next a = encryptedVertex keys.1 checked by simp [next],
    show next b = encryptedVertex keys.2 (!checked) by simp [next, Function.update_of_ne hne.symm],
    outsidePair_update_kets]
  ring

end TrapCopy

end

end QSampVerif
