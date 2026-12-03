import Theorems.Lem_QSampVerif_CCZNativeDecoderResourceSeparation

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

abbrev DecoderPairKeys (v : ℕ) := Fin 11 → Pad (Positions v) × Pad (Positions v)

noncomputable def decoderReadBranch (raw : Fin 11 → BellRecord v) (g : Fin 11) (ψ : QState ambient) : QState ambient :=
  fun x => if P.decoderBasisBellReport node member g x = raw g then
    runLayered (nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)).circ ψ x else 0

noncomputable def decoderFreshAmplitude (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (g : Fin 11) (x : Qubits ambient) : ℂ :=
  encryptedHadamardResource v π (keys g).1 (keys g).2
    (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 0)))
    (P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g 1)))

noncomputable def decoderFutureAmplitude (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (completed : Fin 12) (x : Qubits ambient) : ℂ :=
  ∏ g ∈ Finset.univ.filter (fun h : Fin 11 => completed.val ≤ h.val), P.decoderFreshAmplitude node π keys g x

def decoderReportsMatch (raw : Fin 11 → BellRecord v) (completed : Fin 12) (x : Qubits ambient) : Prop :=
  ∀ g : Fin 11, g.val < completed.val → P.decoderBasisBellReport node member g x = raw g

private theorem decoderFutureAmplitude_step (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (g : Fin 11) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys (g.castAdd 1) x =
      P.decoderFreshAmplitude node π keys g x * P.decoderFutureAmplitude node π keys g.succ x := by
  unfold decoderFutureAmplitude
  let tail := Finset.univ.filter (fun h : Fin 11 => g.succ.val ≤ h.val)
  have he : Finset.univ.filter (fun h : Fin 11 => (g.castAdd 1).val ≤ h.val) = insert g tail := by
    ext h
    simp only [tail,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_castAdd,Fin.val_succ]
    constructor
    · intro hp
      by_cases hh : h = g
      · exact Or.inl hh
      · have hgt : g.val < h.val := by
          have hn : h.val ≠ g.val := fun e => hh (Fin.ext e)
          omega
        exact Or.inr hgt
    · rintro (rfl | h)
      · exact le_rfl
      · omega
  rw [he,Finset.prod_insert (by simp [tail] : g ∉ tail)]

private theorem decoderReportsMatch_step (raw : Fin 11 → BellRecord v) (g : Fin 11) (x : Qubits ambient) :
    P.decoderReportsMatch node member raw g.succ x ↔
      P.decoderReportsMatch node member raw (g.castAdd 1) x ∧ P.decoderBasisBellReport node member g x = raw g := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (hj.trans (Nat.lt_succ_self _)),h g (Nat.lt_succ_self _)⟩
  · rintro ⟨h,hm⟩ j hj
    by_cases he : j = g
    · subst j
      exact hm
    · apply h j
      have hn : j.val ≠ g.val := fun e => he (Fin.ext e)
      change j.val < g.val+1 at hj
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hn

private theorem decoderReportsMatch_fiber (raw : Fin 11 → BellRecord v) (g : Fin 11) (x : Qubits ambient) :
    P.decoderReportsMatch node member raw (g.castAdd 1)
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2) ↔
      P.decoderReportsMatch node member raw (g.castAdd 1) x := by
  unfold decoderReportsMatch
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hn : g ≠ j := fun e => Nat.lt_irrefl g.val (e.symm ▸ hj)
  rw [P.decoderFiberBase_otherRaw node member hn x]

private theorem decoderFutureAmplitude_fiber (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (g : Fin 11) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys g.succ
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2) =
      P.decoderFutureAmplitude node π keys g.succ x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro j hj
  have hh : g.val+1 ≤ j.val := (Finset.mem_filter.mp hj).2
  have hn : g ≠ j := fun e => Nat.not_succ_le_self g.val (e.symm ▸ hh)
  unfold decoderFreshAmplitude
  rw [P.decoderFiberBase_otherResource node member hn,P.decoderFiberBase_otherResource node member hn]

/-- At a decoder boundary, the physical working state is multiplied by
all unopened resource amplitudes. Previously selected raw reports remain
in the original ambient basis. -/
noncomputable def decoderBoundaryAmplitude {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (completed : Fin 12)
    (φ : RegisterBasis v 42 → Ref → ℂ) : QState ambient :=
  fun x => if P.decoderReportsMatch node member raw completed x then
    φ (P.decoderWorkingReport node member completed x) (memory x) * P.decoderFutureAmplitude node π keys completed x else 0

private theorem physicalHadamardAt_reference_mul {Ref : Type*} (π : Equiv.Perm (Positions v)) (g : Fin 11)
    (first second : Pad (Positions v)) (raw : BellRecord v) (φ : RegisterBasis v 42 → Ref → ℂ)
    (a : RegisterBasis v 42) (r : Ref) (c : ℂ) :
    physicalHadamardAt v 42 π (decoderHData g) first second raw (fun a (s : Ref × ℂ) => φ a s.1 * s.2) a (r,c) =
      physicalHadamardAt v 42 π (decoderHData g) first second raw φ a r * c := by
  unfold physicalHadamardAt TrapCode.fourier
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The next literal ambient cut commutes with all previous report slots and
future resource factors, leaving precisely the next honest live amplitude. -/
theorem decoderReadBranch_boundary {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (g : Fin 11) (φ : RegisterBasis v 42 → Ref → ℂ)
    (hMemory : ∀ x, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = memory x) :
    P.decoderReadBranch node member raw g (P.decoderBoundaryAmplitude node member memory π keys raw (g.castAdd 1) φ) =
      P.decoderBoundaryAmplitude node member memory π keys raw g.succ
        (physicalHadamardAt v 42 π (decoderHData g) (keys g).1 (keys g).2 (raw g) φ) := by
  let q := P.decoderBellPlace node member g
  let pending (r : AmbientPacketReference q) :=
    let z := P.decoderFiberBase node member g r
    if P.decoderReportsMatch node member raw (g.castAdd 1) z then P.decoderFutureAmplitude node π keys g.succ z else 0
  let ctx (r : AmbientPacketReference q) := (memory (P.decoderFiberBase node member g r),pending r)
  let loaded (a : RegisterBasis v 42) (r : Ref × ℂ) := φ a r.1 * r.2
  have hMemoryAt (x : Qubits ambient) : memory (P.decoderFiberBase node member g (ambientPacketBasis q x).2) = memory x :=
    hMemory x
  have hPending (x : Qubits ambient) : pending (ambientPacketBasis q x).2 =
      if P.decoderReportsMatch node member raw (g.castAdd 1) x then P.decoderFutureAmplitude node π keys g.succ x else 0 := by
    dsimp only [pending,q]
    rw [P.decoderReportsMatch_fiber node member raw g x,P.decoderFutureAmplitude_fiber node member π keys g x]
  have hInput : P.decoderBoundaryAmplitude node member memory π keys raw (g.castAdd 1) φ =
      P.decoderHInput node member g ctx π (keys g).1 (keys g).2 loaded := by
    funext x
    have h := P.decoderHInput_at node member g ctx π (keys g).1 (keys g).2 loaded x
    change _ = P.decoderHInput node member g ctx π (keys g).1 (keys g).2 loaded x
    rw [h]
    change (if P.decoderReportsMatch node member raw (g.castAdd 1) x then
      φ (P.decoderWorkingReport node member (g.castAdd 1) x) (memory x) *
        P.decoderFutureAmplitude node π keys (g.castAdd 1) x else 0) =
      (φ (P.decoderWorkingReport node member (g.castAdd 1) x)
        (memory (P.decoderFiberBase node member g (ambientPacketBasis q x).2)) * pending (ambientPacketBasis q x).2) *
        P.decoderFreshAmplitude node π keys g x
    rw [hMemoryAt x,hPending,P.decoderFutureAmplitude_step node π keys g x]
    split <;> ring
  rw [hInput]
  funext x
  unfold decoderReadBranch decoderBoundaryAmplitude
  rw [P.decoderH_run_physical node member g ctx π (keys g).1 (keys g).2 loaded x,
    P.decoderReportsMatch_step node member raw g x]
  let b := ambientPacketBasis q x
  let a := P.decoderWorkingReport node member g.succ x
  change (if P.decoderBasisBellReport node member g x = raw g then
    physicalHadamardAt v 42 π (decoderHData g) (keys g).1 (keys g).2 (P.decoderBasisBellReport node member g x) loaded a
      (memory (P.decoderFiberBase node member g b.2),pending b.2) else 0) = _
  rw [physicalHadamardAt_reference_mul π g,hPending,hMemoryAt x]
  by_cases ho : P.decoderReportsMatch node member raw (g.castAdd 1) x <;>
    by_cases hg : P.decoderBasisBellReport node member g x = raw g <;> simp [ho,hg,a]

/-- Execute the reported literal decoder branches in the public
chronological order. -/
noncomputable def decoderProjectedPrefix (raw : Fin 11 → BellRecord v) (ψ : QState ambient) (endAt : Fin 12) : QState ambient :=
  Fin.induction ψ (fun g z => P.decoderReadBranch node member raw g z) endAt

/-- The same prefix on the addressed physical working register. -/
noncomputable def decoderWorkingPrefix {Ref : Type*} (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (φ : RegisterBasis v 42 → Ref → ℂ) (endAt : Fin 12) : RegisterBasis v 42 → Ref → ℂ :=
  Fin.induction φ (fun g f => physicalHadamardAt v 42 π (decoderHData g) (keys g).1 (keys g).2 (raw g) f) endAt

/-- The complete physically reported command prefix agrees with the
authenticated decoder's working-register chronology. -/
theorem decoderProjectedPrefix_eq_working {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (endAt : Fin 12)
    (hMemory : ∀ (g : Fin 11) x, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = memory x) :
    P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) endAt =
      P.decoderBoundaryAmplitude node member memory π keys raw endAt (decoderWorkingPrefix π keys raw φ endAt) := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ g ih =>
    simp only [decoderProjectedPrefix,decoderWorkingPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    exact P.decoderReadBranch_boundary node member memory π keys raw g _ (hMemory g)

/-- After all eleven reports, the emitted decoder words leave exactly the
computed live register. All fresh resources have been consumed. -/
theorem decoderProjectedPrefix_full {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (x : Qubits ambient)
    (hMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hRaw : ∀ g, P.decoderBasisBellReport node member g x = raw g) :
    P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0 φ) 11 x =
      decoderWorkingPrefix π keys raw φ 11 (P.decoderWorkingReport node member 11 x) (memory x) := by
  rw [P.decoderProjectedPrefix_eq_working node member memory π keys raw φ 11 hMemory]
  unfold decoderBoundaryAmplitude
  have h : P.decoderReportsMatch node member raw 11 x := fun g _ => hRaw g
  rw [if_pos h]
  have hTail : P.decoderFutureAmplitude node π keys 11 x = 1 := by
    unfold decoderFutureAmplitude
    apply Finset.prod_eq_one
    intro g hg
    exact False.elim (Nat.not_le_of_gt g.isLt (Finset.mem_filter.mp hg).2)
  rw [hTail,mul_one]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
