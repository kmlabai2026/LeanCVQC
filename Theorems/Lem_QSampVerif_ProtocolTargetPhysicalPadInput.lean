import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadTrace
import Theorems.Lem_QSampVerif_ProtocolTargetStrictRefinement
import Theorems.Lem_QSampVerif_ProtocolTargetInitialPadRefinement

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3100000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadPair (v : ℕ) := Report v × Report v

/-- The absolute original keys before target feedback: the initialized
live packets, both H endpoints, and every physical CCZ packet. -/
structure TargetPhysicalPadInput (v lam : ℕ) (C : TargetCircuit) where
  initial : Fin (Width lam C) → PadPair v
  hadamard : TargetHadamardIndex lam C → PadPair v × PadPair v
  ccz : TargetCCZIndex lam C → TargetCCZPhysicalFreshPads v

noncomputable instance (v lam : ℕ) (C : TargetCircuit) : Fintype (TargetPhysicalPadInput v lam C) := by
  classical
  letI : Fintype (TargetCCZPhysicalFreshPads v) :=
    @instFintypeProd _ _ (inferInstanceAs (Fintype (Fin 3 → PadPair v)))
      (inferInstanceAs (Fintype (TargetCCZAuxPacket → PadPair v)))
  letI : Fintype (TargetCCZIndex lam C → TargetCCZPhysicalFreshPads v) := Pi.instFintype
  exact Fintype.ofEquiv
    ((Fin (Width lam C) → PadPair v) × (TargetHadamardIndex lam C → PadPair v × PadPair v) ×
      (TargetCCZIndex lam C → TargetCCZPhysicalFreshPads v))
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun p => (p.initial,p.hadamard,p.ccz),fun _ => rfl,fun _ => rfl⟩

namespace TargetPhysicalPadInput

variable {v lam : ℕ} {C : TargetCircuit}

private noncomputable def freshFor (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    (g : RealInstr (Width lam C)) → (compiledTargetWord lam C)[i] = g → (targetCompiledGatePadCut π split tracks b i).Fresh
  | .h q,hGate =>
    let h : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by rw [hGate]; rfl
    (Equiv.cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q hGate))).symm
      (input.hadamard ⟨i,h⟩)
  | .ccz a d e,hGate =>
    let h : ¬PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by simp [hGate,PhysicalEmitter.gateTag]
    (Equiv.cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i (![a,d,e] : Fin 3 → Fin (Width lam C)) hGate))).symm
      (input.ccz ⟨i,h⟩)

private noncomputable def freshAt (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) : (targetCompiledGatePadCut π split tracks b i).Fresh :=
  input.freshFor π split tracks b i (compiledTargetWord lam C)[i] rfl

private theorem freshAt_eq (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) (g : RealInstr (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = g) :
    input.freshAt π split tracks b i = input.freshFor π split tracks b i g hGate := by
  cases hGate
  rfl

private noncomputable def future (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k : ℕ) :
    targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k (Last lam C-k) :=
  if h : k < Last lam C then
    (Equiv.cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k)
      (targetGateRemaining_succ ⟨k,h⟩))).symm
      (input.freshAt π split tracks b ⟨k,h⟩,input.future π split tracks b (k+1))
  else cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k)
    (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)).symm) ()
termination_by Last lam C-k
decreasing_by exact Nat.sub_lt_sub_left h (Nat.lt_succ_self _)

/-- Assemble the original private tape in compiler order, without
changing its keys when a later strict refinement is specified. -/
noncomputable def tape (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) : OriginalTargetPadTape π split tracks b :=
  (input.initial,input.future π split tracks b 0)

private theorem future_succ (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    (Equiv.cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i.val)
      (targetGateRemaining_succ i))) (input.future π split tracks b i.val) =
      (input.freshAt π split tracks b i,input.future π split tracks b (i.val+1)) := by
  rw [future,dif_pos i.isLt,Equiv.apply_symm_apply]

private theorem tape_future (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k : ℕ) (hk : k ≤ Last lam C) :
    (targetGatePadStateAt π split tracks b (input.tape π split tracks b) k hk).future =
      input.future π split tracks b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin (Last lam C) := ⟨k,hk⟩
    let s := targetGatePadStateAt π split tracks b (input.tape π split tracks b) k i.isLt.le
    change (s.openFuture i).2 = _
    have h := input.future_succ π split tracks b i
    change cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k) (targetGateRemaining_succ i))
      (input.future π split tracks b k) = _ at h
    simp only [TargetGatePadState.openFuture,show s.future = input.future π split tracks b k from ih i.isLt.le,h]
    rfl

private theorem tape_fresh (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    ((targetGatePadStateAt π split tracks b (input.tape π split tracks b) i.val i.isLt.le).openFuture i).1 =
      input.freshAt π split tracks b i := by
  unfold TargetGatePadState.openFuture
  rw [input.tape_future π split tracks b]
  exact congrArg Prod.fst (input.future_succ π split tracks b i)

theorem tape_hadamard (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (Last lam C)) (q : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h q) :
    cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q hGate))
      ((targetGatePadStateAt π split tracks b (input.tape π split tracks b) i.val i.isLt.le).openFuture i).1 =
      input.hadamard ⟨i,by rw [hGate]; rfl⟩ := by
  rw [input.tape_fresh π split tracks b i,input.freshAt_eq π split tracks b i (.h q) hGate]
  exact (Equiv.cast _).apply_symm_apply _

theorem tape_ccz (input : TargetPhysicalPadInput v lam C)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : TargetCCZIndex lam C) (a d e : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz a d e) :
    cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i.val ![a,d,e] hGate))
      ((targetGatePadStateAt π split tracks b (input.tape π split tracks b) i.val.val i.val.isLt.le).openFuture i.val).1 = input.ccz i := by
  rw [input.tape_fresh π split tracks b i.val,input.freshAt_eq π split tracks b i.val (.ccz a d e) hGate]
  exact (Equiv.cast _).apply_symm_apply _

private theorem hadamardGate (i : TargetHadamardIndex lam C) :
    ∃ q : Fin (Width lam C), (compiledTargetWord lam C)[i.val] = .h q := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h q => exact ⟨q,rfl⟩
  | ccz a d e => have hTag := i.2; rw [h] at hTag; contradiction

private theorem cczGate (i : TargetCCZIndex lam C) :
    ∃ op : Fin 3 → Fin (Width lam C), (compiledTargetWord lam C)[i.val] = .ccz (op 0) (op 1) (op 2) := by
  cases h : (compiledTargetWord lam C)[i.val] with
  | h q => exact (i.2 (by rw [h]; rfl)).elim
  | ccz a d e => exact ⟨![a,d,e],rfl⟩

/-- Recover the physical original prepared-packet keys from the same
chronological input tape, before any strict decoder is applied. -/
noncomputable def ofTape (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b) : TargetPhysicalPadInput v lam C where
  initial := p.1
  hadamard i :=
    let h := hadamardGate i
    cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i.val h.choose h.choose_spec))
      ((targetGatePadStateAt π split tracks b p i.val.val i.val.isLt.le).openFuture i.val).1
  ccz i :=
    let h := cczGate i
    cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i.val h.choose h.choose_spec))
      ((targetGatePadStateAt π split tracks b p i.val.val i.val.isLt.le).openFuture i.val).1

private theorem ofTape_freshAt (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b) (i : Fin (Last lam C)) :
    (ofTape π split tracks b p).freshAt π split tracks b i =
      ((targetGatePadStateAt π split tracks b p i.val i.isLt.le).openFuture i).1 := by
  let s := targetGatePadStateAt π split tracks b p i.val i.isLt.le
  cases hGate : (compiledTargetWord lam C)[i] with
  | h q =>
    rw [freshAt_eq _ π split tracks b i (.h q) hGate]
    let j : TargetHadamardIndex lam C := ⟨i,by rw [hGate]; rfl⟩
    let eq := congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q hGate)
    have hChosen : (ofTape π split tracks b p).hadamard j = (Equiv.cast eq) (s.openFuture i).1 := by
      let h := hadamardGate j
      have he : h.choose = q := RealInstr.h.inj (h.choose_spec.symm.trans hGate)
      have hl (a : Fin (Width lam C)) (ha : (compiledTargetWord lam C)[i] = .h a) (he : a = q) :
          cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i a ha)) (s.openFuture i).1 =
            (Equiv.cast eq) (s.openFuture i).1 := by cases he; rfl
      exact hl h.choose h.choose_spec he
    change (Equiv.cast eq).symm ((ofTape π split tracks b p).hadamard j) = (s.openFuture i).1
    rw [hChosen,Equiv.symm_apply_apply]
  | ccz a d e =>
    rw [freshAt_eq _ π split tracks b i (.ccz a d e) hGate]
    let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
    let op : Fin 3 → Fin (Width lam C) := ![a,d,e]
    let eq := congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i op hGate)
    have hChosen : (ofTape π split tracks b p).ccz j = (Equiv.cast eq) (s.openFuture i).1 := by
      let h := cczGate j
      obtain ⟨h0,h1,h2⟩ := RealInstr.ccz.inj (h.choose_spec.symm.trans hGate)
      have he : h.choose = op := by funext r; fin_cases r <;> assumption
      have hl (o : Fin 3 → Fin (Width lam C)) (ho : (compiledTargetWord lam C)[i] = .ccz (o 0) (o 1) (o 2)) (he : o = op) :
          cast (congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i o ho)) (s.openFuture i).1 =
            (Equiv.cast eq) (s.openFuture i).1 := by cases he; rfl
      exact hl h.choose h.choose_spec he
    change (Equiv.cast eq).symm ((ofTape π split tracks b p).ccz j) = (s.openFuture i).1
    rw [hChosen,Equiv.symm_apply_apply]

theorem tape_ofTape (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b) :
    (ofTape π split tracks b p).tape π split tracks b = p := by
  let input := ofTape π split tracks b p
  let cut := targetCompiledGatePadCut π split tracks b
  let same (i : ℕ) (hi : i ≤ Last lam C) :=
    input.future π split tracks b i = (targetGatePadStateAt π split tracks b p i hi).future
  have hLast : same (Last lam C) le_rfl := by
    have : Subsingleton (targetFreshPadSuffix cut (Last lam C) (Last lam C-Last lam C)) := by
      rw [Nat.sub_self]
      exact inferInstanceAs (Subsingleton Unit)
    exact Subsingleton.elim (α := targetFreshPadSuffix cut (Last lam C) (Last lam C-Last lam C)) _ _
  have hStep (k : ℕ) (hk : k < Last lam C) (hNext : same (k+1) hk) : same k hk.le := by
    let i : Fin (Last lam C) := ⟨k,hk⟩
    let s := targetGatePadStateAt π split tracks b p k i.isLt.le
    let E := Equiv.cast (congrArg (targetFreshPadSuffix cut k) (targetGateRemaining_succ i))
    apply E.injective
    exact (input.future_succ π split tracks b i).trans (Prod.ext (ofTape_freshAt π split tracks b p i) hNext)
  exact Prod.ext rfl (Nat.decreasingInduction (motive := same) hStep hLast (Nat.zero_le _))

/-- The physical prepared-packet coordinates and chronological tape
have identical uniform averages for every logical refinement. -/
noncomputable def tapeEquiv (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) : TargetPhysicalPadInput v lam C ≃ OriginalTargetPadTape π split tracks b :=
  Equiv.ofBijective (fun p => p.tape π split tracks b) (by
    constructor
    · intro x y h
      cases x with
      | mk initialX hadamardX cczX =>
        cases y with
        | mk initialY hadamardY cczY =>
          change (TargetPhysicalPadInput.mk initialX hadamardX cczX).tape π split tracks b =
            (TargetPhysicalPadInput.mk initialY hadamardY cczY).tape π split tracks b at h
          have he : initialX = initialY := congrArg Prod.fst h
          have hh : hadamardX = hadamardY := by
            funext i
            let a := hadamardGate i
            have hx := tape_hadamard ⟨initialX,hadamardX,cczX⟩ π split tracks b i.val a.choose a.choose_spec
            have hy := tape_hadamard ⟨initialY,hadamardY,cczY⟩ π split tracks b i.val a.choose a.choose_spec
            rw [h] at hx
            exact hx.symm.trans hy
          have hc : cczX = cczY := by
            funext i
            let a := cczGate i
            have hx := tape_ccz ⟨initialX,hadamardX,cczX⟩ π split tracks b i (a.choose 0) (a.choose 1) (a.choose 2) a.choose_spec
            have hy := tape_ccz ⟨initialY,hadamardY,cczY⟩ π split tracks b i (a.choose 0) (a.choose 1) (a.choose 2) a.choose_spec
            rw [h] at hx
            exact hx.symm.trans hy
          rw [he,hh,hc]
    · intro p
      exact ⟨ofTape π split tracks b p,tape_ofTape π split tracks b p⟩)

private theorem freshAt_refinement (input : TargetPhysicalPadInput v lam C)
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i : Fin (Last lam C)) :
    targetGateFreshRefinementEquiv π π' split tracks b d i (input.freshAt π split tracks b i) =
      input.freshAt π' split tracks d i := by
  cases h : (compiledTargetWord lam C)[i] with
  | h q =>
    let L := congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π split tracks b i q h)
    let R := congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_hadamard π' split tracks d i q h)
    rw [targetGateFreshRefinementEquiv_apply_cast π π' split tracks b d i (L.trans R.symm),
      input.freshAt_eq π split tracks b i (.h q) h,input.freshAt_eq π' split tracks d i (.h q) h]
    let data := input.hadamard ⟨i,by rw [h]; rfl⟩
    change cast (L.trans R.symm) (cast L.symm data) = cast R.symm data
    exact cast_cast L.symm (L.trans R.symm) data
  | ccz a c e =>
    let L := congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π split tracks b i ![a,c,e] h)
    let R := congrArg TargetGatePadCut.Fresh (targetCompiledGatePadCut_ccz π' split tracks d i ![a,c,e] h)
    rw [targetGateFreshRefinementEquiv_apply_cast π π' split tracks b d i (L.trans R.symm),
      input.freshAt_eq π split tracks b i (.ccz a c e) h,input.freshAt_eq π' split tracks d i (.ccz a c e) h]
    let data := input.ccz ⟨i,by simp [h,PhysicalEmitter.gateTag]⟩
    change cast (L.trans R.symm) (cast L.symm data) = cast R.symm data
    exact cast_cast L.symm (L.trans R.symm) data

private theorem targetFutureRefinement_cast
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) (i n m : ℕ) (e : n = m)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i n) :
    cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π' split tracks d) i) e)
        (targetGateFutureRefinementEquiv π π' split tracks b d i n p) =
      targetGateFutureRefinementEquiv π π' split tracks b d i m
        (cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i) e) p) := by
  cases e
  rfl

/-- Changing the future strict refinement preserves the physically
indexed pad tape, even across two trap permutations. -/
theorem tape_refinement (input : TargetPhysicalPadInput v lam C)
    (π π' : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b d : TargetPadRefinement lam C) :
    targetInitialPadRefinementEquiv π π' split tracks b d (input.tape π split tracks b) = input.tape π' split tracks d := by
  let cut := targetCompiledGatePadCut π' split tracks d
  let same (k : ℕ) (_ : k ≤ Last lam C) :=
    targetGateFutureRefinementEquiv π π' split tracks b d k (Last lam C-k) (input.future π split tracks b k) =
      input.future π' split tracks d k
  have hLast : same (Last lam C) le_rfl := by
    have hUnit : Subsingleton (targetFreshPadSuffix cut (Last lam C) (Last lam C-Last lam C)) := by
      rw [Nat.sub_self]
      exact inferInstanceAs (Subsingleton Unit)
    exact Subsingleton.elim (α := targetFreshPadSuffix cut (Last lam C) (Last lam C-Last lam C)) _ _
  have hStep (k : ℕ) (hk : k < Last lam C) (hNext : same (k+1) hk) : same k hk.le := by
    let i : Fin (Last lam C) := ⟨k,hk⟩
    let e : Last lam C-k = Last lam C-(k+1)+1 := targetGateRemaining_succ i
    let E := Equiv.cast (congrArg (targetFreshPadSuffix cut k) e)
    change targetGateFutureRefinementEquiv π π' split tracks b d k (Last lam C-k) (input.future π split tracks b k) =
      input.future π' split tracks d k
    apply E.injective
    change cast (congrArg (targetFreshPadSuffix cut k) e)
        (targetGateFutureRefinementEquiv π π' split tracks b d k (Last lam C-k) (input.future π split tracks b k)) =
      cast (congrArg (targetFreshPadSuffix cut k) e) (input.future π' split tracks d k)
    rw [targetFutureRefinement_cast π π' split tracks b d k _ _ e,
      show cast (congrArg (targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) k) e) (input.future π split tracks b k) = _
        from input.future_succ π split tracks b i,
      show cast (congrArg (targetFreshPadSuffix cut k) e) (input.future π' split tracks d k) = _
        from input.future_succ π' split tracks d i]
    exact Prod.ext (input.freshAt_refinement π π' split tracks b d i) hNext
  have hZero := Nat.decreasingInduction (motive := same) hStep hLast (Nat.zero_le _)
  exact Prod.ext rfl hZero

end TargetPhysicalPadInput

end QSampVerif
