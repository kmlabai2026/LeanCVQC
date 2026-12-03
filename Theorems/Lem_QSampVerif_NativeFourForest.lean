import Theorems.Lem_QSampVerif_NativeFourTreeRootDensity

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity PauliBinary NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

variable {J : Type} [Fintype J] [DecidableEq J]
    {copies width : J → ℕ} {ambient : ℕ}

/-- The amplitude of the original disjoint selected jobs, retaining the
unacted-on original preparation wires as an arbitrary joint amplitude. -/
def fourForestState (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (columns : ∀ j, Fin (copies j) → Word (width j) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ) : QState ambient :=
  fun x => (∏ j, ∏ l, columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩)))) *
    ref (fun i => x i.val)

/-- One four-ary job uses the original disclosed leaf order and row
order of the injectively placed global resource roster. -/
def fourForestJobPlacement {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) : Fin (4^d) × Fin (width j) ↪ Fin ambient :=
  (((finCongr h.symm).toEmbedding.prodMap (Function.Embedding.refl _)).trans
    (Function.Embedding.sigmaMk (β := fun k => Fin (copies k) × Fin (width k)) j)).trans place

private theorem fourForestJob_off {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) {k : J} (hk : k ≠ j)
    (l : Fin (copies k)) (q : Fin (width k)) : place ⟨k,(l,q)⟩ ∉ Set.range (fourForestJobPlacement place j h) := by
  rintro ⟨⟨l',q'⟩,he⟩
  apply hk
  have hh : place ⟨j,(Fin.cast h.symm l',q')⟩ = place ⟨k,(l,q)⟩ := he
  exact (congrArg Sigma.fst (place.injective hh)).symm

private theorem fourForestJob_off_ref {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (i : {i : Fin ambient // i ∉ Set.range place}) :
    i.val ∉ Set.range (fourForestJobPlacement place j h) := by
  rintro ⟨⟨l,q⟩,he⟩
  exact i.property ⟨⟨j,(Fin.cast h.symm l,q)⟩,he⟩

private def outsideWord {e : Fin ambient → Prop} [DecidablePred e] (s : {i : Fin ambient // e i} → Bool) : Qubits ambient :=
  fun i => if h : e i then s ⟨i,h⟩ else false

/-- All other jobs, including partially measured leaves, remain in the
joint spectator amplitude of the currently scheduled four-ary job. -/
def fourForestJobReference {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (columns : ∀ k, Fin (copies k) → Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (s : {i : Fin ambient // i ∉ Set.range (fourForestJobPlacement place j h)} → Bool) : ℂ :=
  (∏ k ∈ Finset.univ.erase j, ∏ l, columns k l ((bitsEquiv (width k)).symm (fun q => outsideWord s (place ⟨k,(l,q)⟩)))) *
    ref (fun i => outsideWord s i.val)

theorem fourForestState_job {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (columns : ∀ k, Fin (copies k) → Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ) :
    fourForestState place columns ref = fourLeafBankState (fourForestJobPlacement place j h)
      (fun l => columns j (Fin.cast h.symm l)) (fourForestJobReference place j h columns ref) := by
  funext x
  have hOff (k : J) (hk : k ∈ Finset.univ.erase j) (l : Fin (copies k)) :
      (fun q => outsideWord (fun i : {i : Fin ambient // i ∉ Set.range (fourForestJobPlacement place j h)} => x i.val)
        (place ⟨k,(l,q)⟩)) = fun q => x (place ⟨k,(l,q)⟩) := by
    funext q
    exact dif_pos (fourForestJob_off place j h (Finset.mem_erase.mp hk).1 l q)
  have hRef : (fun i : {i : Fin ambient // i ∉ Set.range place} =>
      outsideWord (fun q : {q : Fin ambient // q ∉ Set.range (fourForestJobPlacement place j h)} => x q.val) i.val) =
        fun i => x i.val := by
    funext i
    exact dif_pos (fourForestJob_off_ref place j h i)
  have hOwn : (∏ l : Fin (4^d), columns j (Fin.cast h.symm l)
      (fourLeafWord (fourForestJobPlacement place j h) x l)) =
      ∏ l : Fin (copies j), columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩))) :=
    Equiv.prod_comp (finCongr h.symm)
      (fun l => columns j l ((bitsEquiv (width j)).symm (fun q => x (place ⟨j,(l,q)⟩))))
  unfold fourForestState fourLeafBankState fourForestJobReference
  rw [hRef,hOwn,← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  rw [Finset.prod_congr rfl (fun k hk => Finset.prod_congr rfl (fun l _ =>
    congrArg (fun a => columns k l ((bitsEquiv (width k)).symm a)) (hOff k hk l)))]
  ac_rfl

theorem fourForestJobReference_update {d : ℕ} (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (columns : ∀ k, Fin (copies k) → Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ)
    (new : Fin (copies j) → Word (width j) → ℂ) :
    fourForestJobReference place j h (Function.update columns j new) ref = fourForestJobReference place j h columns ref := by
  funext s
  unfold fourForestJobReference
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

/-- A literal accepted Four projection replaces only the columns of its
addressed job. All other roster columns and the original discarded-wire
amplitude stay in the same global tensor product. -/
theorem FourTreeNode.acceptedForest {d : ℕ} (node : FourTreeNode d)
    (place : (Σ j, Fin (copies j) × Fin (width j)) ↪ Fin ambient)
    (j : J) (h : copies j = 4^d) (pattern : Fin (width j) → Bool) (check : Reports (width j) → Prop)
    (pads : Fin 4 → Key (width j)) (raw : Reports (width j)) (msg : Str)
    (columns : ∀ k, Fin (copies k) → Word (width k) → ℂ)
    (ref : ({i : Fin ambient // i ∉ Set.range place} → Bool) → ℂ) :
    let L := fourForestJobPlacement place j h
    let updated := node.updateColumns pattern check pads raw (fun l => columns j (Fin.cast h.symm l))
    nativeDistillationAccepted pattern (node.placement L) check pads raw msg (fourForestState place columns ref) =
      fourForestState place (Function.update columns j (fun l => updated (Fin.cast h l))) ref := by
  intro L updated
  rw [fourForestState_job place j h columns ref,node.acceptedLeafBank]
  rw [fourForestState_job place j h (Function.update columns j _) ref,fourForestJobReference_update]
  simp only [Function.update_self]
  apply congrArg (fun a => fourLeafBankState L a (fourForestJobReference place j h columns ref))
  funext l
  exact congrArg updated (Fin.ext rfl).symm

end

end QSampVerif.Distillation
