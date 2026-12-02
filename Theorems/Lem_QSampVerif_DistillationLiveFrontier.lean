import Theorems.Lem_QSampVerif_DistillationAdaptiveTree
import Theorems.Lem_QSampVerif_DistillationHonestNodeTransport
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker

/-- Addresses are independent of the secret and of all plaintext and raw reports. -/
abbrev TreeAddress := List (Fin 4)

private def childAddress (p : TreeAddress) (j : Fin 4) : TreeAddress := p ++ [j]

inductive FrontierInstruction where
  | openLeaf (p : TreeAddress)
  | merge (p : TreeAddress)
deriving DecidableEq

def FrontierInstruction.isMerge : FrontierInstruction → Bool
  | .openLeaf _ => false
  | .merge _ => true

/-- Original leaf wires, laid out by the usual left-to-right packing of blocks. -/
def frontierLeaves : ℕ → TreeAddress → List TreeAddress
  | 0, p => [p]
  | h + 1, p =>
    frontierLeaves h (childAddress p 0) ++ frontierLeaves h (childAddress p 1) ++
      frontierLeaves h (childAddress p 2) ++ frontierLeaves h (childAddress p 3)

/-- Public postorder schedule of the complete four-to-one tree. -/
def frontierProgram : ℕ → TreeAddress → List FrontierInstruction
  | 0, p => [.openLeaf p]
  | h + 1, p =>
    frontierProgram h (childAddress p 0) ++ frontierProgram h (childAddress p 1) ++
      frontierProgram h (childAddress p 2) ++ frontierProgram h (childAddress p 3) ++ [.merge p]

/-- The live wires are the stack followed by every as-yet unused leaf. Opening
a leaf only permutes a wire. Merging removes three wires from the live system. -/
structure DistillationFrontier where
  stack : List TreeAddress
  unused : List TreeAddress
deriving DecidableEq

def DistillationFrontier.wireCount (s : DistillationFrontier) : ℕ :=
  s.stack.length + s.unused.length

def FrontierInstruction.execute (s : DistillationFrontier) : FrontierInstruction → Option DistillationFrontier
  | .openLeaf p =>
    match s.unused with
    | [] => none
    | x :: rest =>
      if x = p then some ⟨p :: s.stack, rest⟩ else none
  | .merge p =>
    match s.stack with
    | a :: b :: c :: d :: tail =>
      if a = childAddress p 3 ∧ b = childAddress p 2 ∧ c = childAddress p 1 ∧ d = childAddress p 0 then
        some ⟨p :: tail, s.unused⟩
      else none
    | _ => none

def executeFrontier : List FrontierInstruction → DistillationFrontier → Option DistillationFrontier
  | [], s => some s
  | x :: next, s => (x.execute s).bind (executeFrontier next)

private theorem executeFrontier_append (a b : List FrontierInstruction) (s : DistillationFrontier) :
    executeFrontier (a ++ b) s = (executeFrontier a s).bind (executeFrontier b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, executeFrontier, executeFrontier, Option.bind_assoc]
    congr 1
    funext y
    exact ih y

/-- Every merge in the public traversal consumes the four proper live children.
The proof allows arbitrary untouched live wires and future leaves. -/
theorem executeFrontier_program (h : ℕ) (p : TreeAddress) (stack unused : List TreeAddress) :
    executeFrontier (frontierProgram h p) ⟨stack, frontierLeaves h p ++ unused⟩ =
      some ⟨p :: stack, unused⟩ := by
  induction h generalizing p stack unused with
  | zero => simp [frontierProgram, frontierLeaves, executeFrontier, FrontierInstruction.execute]
  | succ h ih =>
    simp only [frontierProgram, frontierLeaves, List.append_assoc, executeFrontier_append]
    rw [ih, Option.bind_some, ih, Option.bind_some, ih, Option.bind_some, ih, Option.bind_some]
    simp [executeFrontier, FrontierInstruction.execute]

theorem frontierLeaves_count (h : ℕ) (p : TreeAddress) : (frontierLeaves h p).length = 4 ^ h := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    simp only [frontierLeaves, List.length_append, ih, pow_succ]
    omega

theorem frontierProgram_merge_count (h : ℕ) (p : TreeAddress) :
    ((frontierProgram h p).filter FrontierInstruction.isMerge).length = distillationRounds h := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    have hLast : ([FrontierInstruction.merge p].filter FrontierInstruction.isMerge).length = 1 := rfl
    simp [frontierProgram, List.filter_append, ih, distillationRounds, hLast]
    omega

theorem distillationRounds_size (h : ℕ) : 3 * distillationRounds h + 1 = 4 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    simp only [distillationRounds, pow_succ]
    omega

private theorem instruction_wireCount (i : FrontierInstruction) (s t : DistillationFrontier)
    (he : i.execute s = some t) :
    t.wireCount + (if i.isMerge then 3 else 0) = s.wireCount := by
  rcases s with ⟨stack, unused⟩
  cases i with
  | openLeaf p =>
    cases unused with
    | nil => simp [FrontierInstruction.execute] at he
    | cons x remainder =>
      by_cases h : x = p
      · simp [FrontierInstruction.execute, h] at he
        subst t
        simp [DistillationFrontier.wireCount, FrontierInstruction.isMerge]
        omega
      · simp [FrontierInstruction.execute, h] at he
  | merge p =>
    simp only [FrontierInstruction.execute] at he
    split at he
    · rename_i a b c d tail hstack
      split at he
      · simp only [Option.some.injEq] at he
        subst t
        simp [DistillationFrontier.wireCount, FrontierInstruction.isMerge]
        omega
      · simp at he
    · simp at he

/-- Each physical prefix retains exactly the right number of live coordinates
for the next joint operator, even across leaf-reordering instructions. -/
theorem executeFrontier_wireCount (program : List FrontierInstruction) (s t : DistillationFrontier)
    (he : executeFrontier program s = some t) :
    t.wireCount + 3 * (program.filter FrontierInstruction.isMerge).length = s.wireCount := by
  induction program generalizing s with
  | nil =>
    simp only [executeFrontier, Option.some.injEq] at he
    subst t
    simp
  | cons i rest ih =>
    simp only [executeFrontier] at he
    cases hNext : i.execute s with
    | none => simp [hNext] at he
    | some u =>
      have hCount := instruction_wireCount i s u hNext
      simp only [hNext, Option.bind_some] at he
      have hTail := ih u he
      cases hMerge : i.isMerge <;> simp [hMerge] at ⊢ hCount <;> omega

private theorem merge_step_ready (p : TreeAddress) (s t : DistillationFrontier)
    (he : (FrontierInstruction.merge p).execute s = some t) :
    ∃ stack, s.stack = [childAddress p 3, childAddress p 2, childAddress p 1, childAddress p 0] ++ stack ∧
      t = ⟨p :: stack, s.unused⟩ := by
  rcases s with ⟨stack,unused⟩
  simp only [FrontierInstruction.execute] at he
  split at he
  · rename_i _ a b c d tail
    split at he
    · rename_i h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      simp only [Option.some.injEq] at he
      exact ⟨tail,rfl,he.symm⟩
    · simp at he
  · simp at he

/-- Each scheduled merge is reached with the required four physical child
addresses at the top of the live stack. -/
theorem frontierProgram_merge_ready (h : ℕ) (p next : TreeAddress)
    (before after : List FrontierInstruction)
    (hSplit : frontierProgram h p = before ++ FrontierInstruction.merge next :: after) :
    ∃ stack unused,
      executeFrontier before ⟨[], frontierLeaves h p⟩ =
        some ⟨[childAddress next 3, childAddress next 2, childAddress next 1, childAddress next 0] ++ stack, unused⟩ ∧
      executeFrontier (FrontierInstruction.merge next :: after)
        ⟨[childAddress next 3, childAddress next 2, childAddress next 1, childAddress next 0] ++ stack, unused⟩ =
        some ⟨[p],[]⟩ := by
  let init : DistillationFrontier := ⟨[], frontierLeaves h p⟩
  have hFull : executeFrontier (frontierProgram h p) init = some ⟨[p],[]⟩ := by
    simpa only [List.append_nil] using executeFrontier_program h p [] []
  rw [hSplit, executeFrontier_append] at hFull
  cases hBefore : executeFrontier before init with
  | none => simp [hBefore] at hFull
  | some u =>
    simp only [hBefore, Option.bind_some] at hFull
    have he := hFull
    simp only [executeFrontier] at he
    cases hs : (FrontierInstruction.merge next).execute u with
    | none => simp [hs] at he
    | some z =>
      obtain ⟨stack,hStack,_⟩ := merge_step_ready next u z hs
      refine ⟨stack,u.unused,?_,?_⟩
      · rw [← hStack]
      · rw [← hStack]
        exact hFull

/-- A prefix containing r merges keeps exactly 3*(rounds-r)+1 physical
words live, including all untouched leaves in the original input. -/
theorem frontierProgram_prefix_size (h : ℕ) (p : TreeAddress) (before : List FrontierInstruction)
    (u : DistillationFrontier)
    (hRun : executeFrontier before ⟨[],frontierLeaves h p⟩ = some u) :
    u.wireCount = 3 * (distillationRounds h - (before.filter FrontierInstruction.isMerge).length) + 1 := by
  have he := executeFrontier_wireCount _ _ _ hRun
  have hInit : (⟨[], frontierLeaves h p⟩ : DistillationFrontier).wireCount = (frontierLeaves h p).length := by
    simp [DistillationFrontier.wireCount]
  rw [hInit, frontierLeaves_count, ← distillationRounds_size] at he
  omega

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Separate the four selected live words in child order and leave every
untouched live word in its original order. The stack places child 3 first. -/
def splitFrontierWords (n k : ℕ) :
    (Fin (4 + k) → Word n) ≃ ((Fin 4 → Word n) × (Fin k → Word n)) :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 4 ⊕ Fin k ≃ Fin (4 + k)).symm (Equiv.refl (Word n))).trans
    ((Equiv.sumArrowEquivProdArrow (Fin 4) (Fin k) (Word n)).trans
      ((Equiv.arrowCongr Fin.revPerm (Equiv.refl (Word n))).prodCongr (Equiv.refl _)))

/-- The explicit live-coordinate split used for the normalized reference after
an ordinary common-frame reduction. -/
def splitFrontierMeasuredWords (n k : ℕ) :
    (Fin (4 + k) → Word n) ≃ Word (3 * n) × (Word n × (Fin k → Word n)) :=
  (splitFrontierWords n k).trans (commonNodeCoordinates n (Fin k → Word n)).symm

private abbrev LiveWords (n k : ℕ) := Fin k → Word n
private abbrev NextWords (n k : ℕ) := Word n × LiveWords n k

/-- Lift the actual four-child circuit to the live stack, leaving all other
live physical words unchanged. -/
noncomputable def frontierNodeUnitary (n k : ℕ) : Matrix (LiveWords n (4 + k)) (LiveWords n (4 + k)) ℂ :=
  (commonNodeBank n ⊗ₖ (1 : Matrix (LiveWords n k) (LiveWords n k) ℂ)).submatrix
    (splitFrontierWords n k) (splitFrontierWords n k)

theorem frontierNodeUnitary_isometry (n k : ℕ) :
    (frontierNodeUnitary n k)ᴴ * frontierNodeUnitary n k = 1 := by
  let B := commonNodeBank n ⊗ₖ (1 : Matrix (LiveWords n k) (LiveWords n k) ℂ)
  let e := splitFrontierWords n k
  change (B.submatrix e e)ᴴ * B.submatrix e e = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ e e e]
  dsimp only [B]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    commonNodeBank_isometry, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The correct chronological node on live physical words and arbitrary memory.
The consumed reports, survivor, untouched words, and memory have explicit indices. -/
noncomputable def frontierNodeTransport (n k : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (Word (3 * n) × (NextWords n k × S)) (LiveWords n (4 + k) × S) ℂ :=
  liveTransport (splitFrontierMeasuredWords n k) (frontierNodeUnitary n k)

theorem frontierNodeTransport_isometry (n k : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    (frontierNodeTransport n k S)ᴴ * frontierNodeTransport n k S = 1 :=
  liveTransport_isometry (splitFrontierMeasuredWords n k) (frontierNodeUnitary n k)
    (frontierNodeUnitary_isometry n k)

/-- The exact physical node supplies the joint replay's reference transport
condition with no assumption about the auxiliary reference. -/
theorem frontierNodeTransport_reference (n k : ℕ) {S : Type*} [Fintype S] [DecidableEq S]
    (Ω : Matrix S S ℂ) :
    frontierNodeTransport n k S * liveReference (LiveWords n (4 + k)) Ω * (frontierNodeTransport n k S)ᴴ =
      extendMeasuredReference (3 * n) (liveReference (NextWords n k) Ω) :=
  liveTransport_reference (splitFrontierMeasuredWords n k) (frontierNodeUnitary n k)
    (mul_eq_one_comm.mp (frontierNodeUnitary_isometry n k)) Ω

/-- The same live transport is the actual common node acting on the top four
words and their arbitrary joint spectators, with only public basis reindexing. -/
theorem frontierNodeTransport_eq_common (n k : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    let aux := LiveWords n k × S
    frontierNodeTransport n k S =
      (commonNodeTransport n aux).submatrix
        (fun y => (y.1, (y.2.1.1, (y.2.1.2,y.2.2))))
        (fun x => ((splitFrontierWords n k x.1).1, ((splitFrontierWords n k x.1).2,x.2))) := by
  dsimp only
  let e := splitFrontierWords n k
  let W := splitFrontierMeasuredWords n k
  let A : Matrix (LiveWords n (4 + k) × S) (LiveWords n (4 + k) × S) ℂ :=
    frontierNodeUnitary n k ⊗ₖ (1 : Matrix S S ℂ)
  have hTransport : frontierNodeTransport n k S = A.submatrix (liveBasisSplit W) id :=
    PEquiv.toMatrix_toPEquiv_mul (liveBasisSplit W) A
  rw [hTransport]
  ext y x
  have h : e (W.symm (y.1, y.2.1)) =
      (Fin.cons y.2.1.1 (trapBlock y.1), y.2.1.2) := by
    change e (e.symm (commonNodeCoordinates n (LiveWords n k) (y.1,y.2.1))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hI : (1 : Matrix (LiveWords n k × S) (LiveWords n k × S) ℂ) =
      (1 : Matrix (LiveWords n k) (LiveWords n k) ℂ) ⊗ₖ (1 : Matrix S S ℂ) :=
    Matrix.one_kronecker_one.symm
  simp only [A, frontierNodeUnitary, commonNodeTransport, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id_eq]
  change commonNodeBank n (e (W.symm (y.1,y.2.1))).1 (e x.1).1 *
      (1 : Matrix (LiveWords n k) (LiveWords n k) ℂ) (e (W.symm (y.1,y.2.1))).2 (e x.1).2 *
      (1 : Matrix S S ℂ) y.2.2 x.2 =
    commonNodeBank n (Fin.cons y.2.1.1 (trapBlock y.1)) (e x.1).1 *
      (1 : Matrix (LiveWords n k × S) (LiveWords n k × S) ℂ) (y.2.1.2,y.2.2) ((e x.1).2,x.2)
  rw [h, hI, Matrix.kroneckerMap_apply, mul_assoc]

end QSampVerif.Distillation
