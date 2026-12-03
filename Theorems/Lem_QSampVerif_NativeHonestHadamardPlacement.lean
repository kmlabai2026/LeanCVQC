import Theorems.Lem_QSampVerif_NativePlacedHonestHadamard

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

/-- The currently live working packets and the independently allocated
physical endpoints of one magic Hadamard. -/
structure NativeHadamardPlacement (v n ambient : ℕ) where
  working : Fin n × Fin (3*7^v) ↪ Fin ambient
  resource : Fin 2 × Fin (3*7^v) ↪ Fin ambient
  site : Fin n
  disjoint : Disjoint (Set.range working) (Set.range resource)

namespace NativeHadamardPlacement

variable {v n ambient : ℕ} (H : NativeHadamardPlacement v n ambient)

/-- The two original Bell inputs, with the second fresh endpoint excluded. -/
def bell : Fin 2 × Fin (3*7^v) ↪ Fin ambient where
  toFun p := if p.1 = 0 then H.working (H.site,p.2) else H.resource (0,p.2)
  inj' := by
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    change (if r = 0 then H.working (H.site,i) else H.resource (0,i)) =
      (if s = 0 then H.working (H.site,j) else H.resource (0,j)) at h
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp only [hr,hs,if_true,if_false] at h
    · have he := H.working.injective h
      exact Prod.ext (hr.trans hs.symm) (congrArg (Prod.snd : Fin n × Fin (3*7^v) → Fin (3*7^v)) he)
    · exact ((Set.disjoint_left.mp H.disjoint) ⟨_,h⟩ ⟨_,rfl⟩).elim
    · exact ((Set.disjoint_left.mp H.disjoint) ⟨_,rfl⟩ ⟨_,h⟩).elim
    · have he : r = s := by
        fin_cases r <;> fin_cases s <;> first | rfl | exact (hr rfl).elim | exact (hs rfl).elim
      have hi := H.resource.injective h
      have hk : i = j := congrArg (Prod.snd : Fin 2 × Fin (3*7^v) → Fin (3*7^v)) hi
      exact Prod.ext he hk

@[simp] theorem bell_zero (j : Fin (3*7^v)) : H.bell (0,j) = H.working (H.site,j) := rfl
@[simp] theorem bell_one (j : Fin (3*7^v)) : H.bell (1,j) = H.resource (0,j) := rfl

private theorem recipient_outsideBell (j : Fin (3*7^v)) : H.resource (1,j) ∉ Set.range H.bell := by
  rintro ⟨⟨r,k⟩,h⟩
  fin_cases r
  · change H.working (H.site,k) = _ at h
    exact (Set.disjoint_left.mp H.disjoint) ⟨_,h⟩ ⟨_,rfl⟩
  · change H.resource (0,k) = _ at h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (H.resource.injective h))

private theorem workingOutsideBell (i : Off H.site) (j : Fin (3*7^v)) : H.working (i.1,j) ∉ Set.range H.bell := by
  rintro ⟨⟨r,k⟩,h⟩
  fin_cases r
  · change H.working (H.site,k) = _ at h
    exact i.2 (congrArg Prod.fst (H.working.injective h)).symm
  · change H.resource (0,k) = _ at h
    exact (Set.disjoint_left.mp H.disjoint) ⟨_,rfl⟩ ⟨_,h⟩

noncomputable def untouchedBase (r : AmbientPacketReference H.bell) : Qubits ambient :=
  (ambientPacketBasis H.bell).symm (0,r)

private noncomputable def spectator {Ref : Type*} (memory : Qubits ambient → Ref) (r : AmbientPacketReference H.bell) :
    Report v × (Off H.site → Report v) × Ref :=
  (fun p => packetBit (r ⟨H.resource (1,finProdFinEquiv p),H.recipient_outsideBell _⟩),
    fun i p => packetBit (r ⟨H.working (i.1,finProdFinEquiv p),H.workingOutsideBell i _⟩),
    memory (H.untouchedBase r))

/-- The new working basis reads the fresh recipient at the addressed slot. -/
noncomputable def outputReport (x : Qubits ambient) : RegisterBasis v n :=
  Function.update (ambientPacketBasis H.working x).1 H.site ((ambientPacketBasis H.resource x).1 1)

private theorem spectator_working {Ref : Type*} (memory : Qubits ambient → Ref) (x : Qubits ambient) :
    let r := (ambientPacketBasis H.bell x).2
    (H.spectator memory r).1 = (ambientPacketBasis H.resource x).1 1 ∧
      ∀ i : Off H.site, (H.spectator memory r).2.1 i = (ambientPacketBasis H.working x).1 i.1 := by
  intro r
  constructor
  · funext p
    rw [ambientPacketBasis_used]
    rfl
  · intro i
    funext p
    rw [ambientPacketBasis_used]
    rfl

private theorem splitAt_report {A : Type*} (i : Fin n) (a : Fin n → A) (z : A) :
    (splitAt i A).symm (z,fun j : Off i => a j.1) = Function.update a i z := by
  funext j
  by_cases h : j = i
  · subst j
    rw [splitAt_symm_same,Function.update_self]
  · rw [Function.update_of_ne h]
    exact splitAt_symm_off i z _ ⟨j,h⟩

/-- A literal placed magic-H measurement consumes the old working packet
and the first independent resource endpoint and selects the authenticated
H branch on the new working basis, with arbitrary entanglement elsewhere. -/
theorem run_honestPhysical {Ref : Type*} (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v))
    (first second : Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ)
    (hMemory : ∀ x, memory (H.untouchedBase (ambientPacketBasis H.bell x).2) = memory x) (x : Qubits ambient) :
    let b := ambientPacketBasis H.bell x
    let raw := (b.1 0,b.1 1)
    let ψ : QState ambient := fun y =>
      φ (ambientPacketBasis H.working y).1 (memory y) * encryptedHadamardResource v π first second
        ((ambientPacketBasis H.resource y).1 0) ((ambientPacketBasis H.resource y).1 1)
    runLayered (nativeBellReadEval (pairs := 1) H.bell).circ ψ x =
      physicalHadamardAt v n π H.site first second raw φ (H.outputReport x) (memory x) := by
  intro b raw ψ
  have hReport (y : Qubits ambient) (p : Positions v) :
      (ambientPacketBasis H.bell y).1 0 p = (ambientPacketBasis H.working y).1 H.site p ∧
        (ambientPacketBasis H.bell y).1 1 p = (ambientPacketBasis H.resource y).1 0 p := by
    simp only [ambientPacketBasis_used,bell_zero,bell_one,and_self]
  have hInput : ambientHonestHadamardState H.bell H.site (H.spectator memory) π first second φ = ψ := by
    funext y
    let w := ambientPacketBasis H.bell y
    let a := ambientPacketBasis H.working y
    let s := H.spectator memory w.2
    have hs := H.spectator_working memory y
    dsimp only at hs
    have hu : s.2.1 = fun j => a.1 j.1 := funext hs.2
    have hm : s.2.2 = memory y := hMemory y
    change φ ((splitAt H.site (Report v)).symm (w.1 0,s.2.1)) s.2.2 *
      encryptedHadamardResource v π first second (w.1 1) s.1 = _
    rw [hu,hm,show w.1 0 = a.1 H.site from funext fun p => (hReport y p).1,
      show w.1 1 = (ambientPacketBasis H.resource y).1 0 from funext fun p => (hReport y p).2]
    have hz : s.1 = (ambientPacketBasis H.resource y).1 1 := hs.1
    rw [hz,splitAt_report,Function.update_eq_self]
  have h := nativeBellReadEval_honestHadamardAt H.bell H.site (H.spectator memory) π first second φ x
  dsimp only at h
  let layers : Layered ambient := (nativeBellReadEval (pairs := 1) H.bell).circ
  change runLayered layers (ambientHonestHadamardState H.bell H.site (H.spectator memory) π first second φ) x = _ at h
  rw [hInput] at h
  let s := H.spectator memory b.2
  have hs := H.spectator_working memory x
  dsimp only at hs
  have hu : s.2.1 = fun j => (ambientPacketBasis H.working x).1 j.1 := funext hs.2
  have hm : s.2.2 = memory x := hMemory x
  have hz : s.1 = (ambientPacketBasis H.resource x).1 1 := hs.1
  change _ = physicalHadamardAt v n π H.site first second raw φ ((splitAt H.site (Report v)).symm (s.1,s.2.1)) s.2.2 at h
  rw [hu,hm,hz,splitAt_report] at h
  exact h

end NativeHadamardPlacement

end QSampVerif.TriorthogonalCCZ
