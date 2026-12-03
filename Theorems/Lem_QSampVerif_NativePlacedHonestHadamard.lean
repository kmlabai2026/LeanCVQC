import Theorems.Lem_QSampVerif_NativeBellPhysical
import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private theorem measureRawPairs_one {Ref : Type*} {v : ℕ}
    (φ : (Fin 1 → BellRecord v) → Ref → ℂ) (raw : Fin 1 → BellRecord v) (r : Ref) :
    measureRawPairs v 1 φ raw r = measureRawPair (fun x z => φ (fun _ => (x,z))) (raw 0) r := by
  rw [← sequentialBellReads_eq_measureRawPairs]
  change measureRawPair (fun x z => φ (Fin.cons (x,z) Fin.elim0)) (raw 0) r = _
  have h (x z : Report v) : (Fin.cons (α := fun _ : Fin 1 => BellRecord v) (x,z) Fin.elim0) = fun _ => (x,z) := by
    funext i
    have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    rfl
  simp only [h]

private theorem splitAt_update_selected {A : Type*} {n : ℕ} (i : Fin n) (a b : A) (o : Off i → A) :
    Function.update ((splitAt i A).symm (a,o)) i b = (splitAt i A).symm (b,o) := by
  apply (splitAt i A).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · change Function.update ((splitAt i A).symm (a,o)) i b i = b
    exact Function.update_self ..
  · funext j
    change Function.update ((splitAt i A).symm (a,o)) i b j.1 = o j
    rw [Function.update_of_ne j.2,splitAt_symm_off]

/-- The complete ambient amplitudes of a loaded honest H. The spectator
chart identifies the fresh recipient, the retained working packets, and
any other original prover wires. -/
noncomputable def ambientHonestHadamardState {Ref : Type*} {v n ambient : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ) : QState ambient :=
  ambientPacketState place fun b r =>
    let s := spectator r
    φ ((splitAt i (Report v)).symm (b 0,s.2.1)) s.2.2 * encryptedHadamardResource v π first second (b 1) s.1

/-- At the actual Bell command's fixed raw word, the loaded resource gives
exactly the honest H transition in the chronological decoder schedule. -/
theorem nativeBellReadEval_honestHadamardAt {Ref : Type*} {v n ambient : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ)
    (x : Qubits ambient) :
    let b := ambientPacketBasis place x
    let s := spectator b.2
    let raw := (b.1 0,b.1 1)
    runLayered (nativeBellReadEval (pairs := 1) place).circ
      (ambientHonestHadamardState place i spectator π first second φ) x =
      physicalHadamardAt v n π i first second raw φ ((splitAt i (Report v)).symm (s.1,s.2.1)) s.2.2 := by
  intro b s raw
  let F (w : Fin 1 → BellRecord v) (r : AmbientPacketReference place) :=
    let t := spectator r
    φ ((splitAt i (Report v)).symm ((w 0).1,t.2.1)) t.2.2 * encryptedHadamardResource v π first second (w 0).2 t.1
  have hf := nativeBellReadEval_measureRawPairs (pairs := 1) place F x
  change runLayered (nativeBellReadEval (pairs := 1) place).circ
    (ambientHonestHadamardState place i spectator π first second φ) x =
    measureRawPairs v 1 F (bellPacketBasis v 1 b.1) b.2 at hf
  rw [hf,measureRawPairs_one]
  change measureRawPair (fun u z _ => φ ((splitAt i (Report v)).symm (u,s.2.1)) s.2.2 *
    encryptedHadamardResource v π first second z s.1) raw b.2 = _
  unfold measureRawPair physicalHadamardAt
  rw [splitAt_symm_same]
  simp only [splitAt_update_selected]
  rfl

/-- In the actual placed Bell command a rejected authenticated H report
has zero amplitude. An accepted one changes just the selected frame and
implements the honest logical Hadamard while keeping all spectators. -/
theorem nativeBellReadEval_honestHadamardFactor {Ref : Type*} {v n ambient : ℕ}
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (i : Fin n)
    (spectator : AmbientPacketReference place → Report v × (Off i → Report v) × Ref)
    (π : Equiv.Perm (Positions v)) (first second : Pad (Positions v)) (k : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits ambient) :
    let a := ambientPacketBasis place x
    let s := spectator a.2
    let raw := (a.1 0,a.1 1)
    runLayered (nativeBellReadEval (pairs := 1) place).circ
      (ambientHonestHadamardState place i spectator π first second (encodeRegister v n π k ψ)) x =
      match decodeBell v π (k i) first raw with
      | none => 0
      | some b => authenticatedHadamardCoeff v π (k i) first second raw b *
          encodeRegister v n π (Function.update k i (absorbLogicalFrame π second b.1 b.2))
            (logicalHadamardAt i ψ) ((splitAt i (Report v)).symm (s.1,s.2.1)) s.2.2 := by
  intro a s raw
  exact (nativeBellReadEval_honestHadamardAt place i spectator π first second (encodeRegister v n π k ψ) x).trans
    (physicalHadamardAt_factor v n π k i first second raw ψ ((splitAt i (Report v)).symm (s.1,s.2.1)) s.2.2)

end QSampVerif.TriorthogonalCCZ
