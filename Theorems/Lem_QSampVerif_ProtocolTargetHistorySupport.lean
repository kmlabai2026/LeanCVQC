import Theorems.Lem_QSampVerif_ProtocolTargetFutureFactors
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ NativeEvalProgram
open scoped Classical

/-- After factoring out a nonzero authenticated live register, the
remaining history amplitude still ignores every future resource wire
that the full residual state ignores. -/
theorem targetHistory_ignores {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient)
    (live : RegisterBasis v logical → ℂ) (history : AmbientPacketReference place → ℂ)
    (later : Set (Fin ambient)) (hLive : ∃ a, live a ≠ 0)
    (hState : ∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) →
      ambientPacketState place (fun a r => live a * history r) x =
      ambientPacketState place (fun a r => live a * history r) y) :
    ∀ r s : AmbientPacketReference place, (∀ j : {j : Fin ambient // j ∉ Set.range place},
      j.val ∉ later → r j = s j) → history r = history s := by
  intro r s hOff
  obtain ⟨a,hNonzero⟩ := hLive
  let e := ambientPacketBasis place
  let x := e.symm (a,r)
  let y := e.symm (a,s)
  have hx : e x = (a,r) := e.apply_symm_apply _
  have hy : e y = (a,s) := e.apply_symm_apply _
  have hAgree (j : Fin ambient) (hj : j ∉ later) : x j = y j := by
    by_cases hOn : j ∈ Set.range place
    · obtain ⟨⟨i,k⟩,rfl⟩ := hOn
      let p := finProdFinEquiv.symm k
      have hBit : packetBit (x (place (i,k))) = packetBit (y (place (i,k))) := by
        have hpx := congrFun (congrFun (congrArg Prod.fst hx) i) p
        have hpy := congrFun (congrFun (congrArg Prod.fst hy) i) p
        change (ambientPacketBasis place x).1 i p = _ at hpx
        change (ambientPacketBasis place y).1 i p = _ at hpy
        rw [ambientPacketBasis_used,show finProdFinEquiv p = k from finProdFinEquiv.apply_symm_apply k] at hpx hpy
        exact hpx.trans hpy.symm
      cases hb : x (place (i,k)) <;> cases hc : y (place (i,k)) <;>
        simp [packetBit,hb,hc] at hBit ⊢
    · let j' : {j : Fin ambient // j ∉ Set.range place} := ⟨j,hOn⟩
      have hxr := (ambientPacketBasis_unused place x j').symm.trans (congrFun (congrArg Prod.snd hx) j')
      have hys := (ambientPacketBasis_unused place y j').symm.trans (congrFun (congrArg Prod.snd hy) j')
      exact hxr.trans ((hOff j' hj).trans hys.symm)
  have h := hState x y hAgree
  change live (e x).1 * history (e x).2 = live (e y).1 * history (e y).2 at h
  rw [hx,hy] at h
  exact mul_left_cancel₀ hNonzero h

/-- The full authenticated logical prefix has a nonzero basis entry
whenever the logical vector has nonzero Born weight. -/
theorem targetLiveCipher_ne_zero {v logical : ℕ} (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v logical) (ψ : QState logical) (hWeight : bornWeight ψ ≠ 0) :
    ∃ a, encodeRegister v logical π key (fun b (_ : Unit) => ψ b) a () ≠ 0 := by
  by_contra! h
  apply hWeight
  unfold bornWeight
  rw [← encodeRegister_total_weight v logical π key (fun b (_ : Unit) => ψ b) ()]
  simp [h]

/-- Lift the exact logical action of a native gate onto the state carrying
all later resource factors. The retired reference still depends only on
past wires, so it can supply the next gate's independent input. -/
theorem targetHistory_step_withResources {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v logical)
    (next : QState logical) (hNorm : bornWeight next ≠ 0)
    (step : QState ambient → QState ambient) (input future : QState ambient)
    (later : Set (Fin ambient))
    (hFactor : step (fun x => future x * input x) = fun x => future x * step input x)
    (hSupport : ∀ x y : Qubits ambient, (∀ j ∉ later, x j = y j) → step input x = step input y)
    (hLogical : ∃ reference : AmbientPacketReference place → ℂ,
      step input = ambientPacketState place (fun a r =>
        encodeRegister v logical π keys (fun b (_ : Unit) => next b) a () * reference r)) :
    ∃ reference : AmbientPacketReference place → ℂ,
      (∀ r s : AmbientPacketReference place, (∀ j : {j : Fin ambient // j ∉ Set.range place},
        j.val ∉ later → r j = s j) → reference r = reference s) ∧
      step (fun x => future x * input x) = fun x => future x * ambientPacketState place (fun a r =>
        encodeRegister v logical π keys (fun b (_ : Unit) => next b) a () * reference r) x := by
  obtain ⟨reference,hReference⟩ := hLogical
  refine ⟨reference,?_,?_⟩
  · apply targetHistory_ignores place _ reference later (targetLiveCipher_ne_zero π keys next hNorm)
    rwa [← hReference]
  · rw [hFactor,hReference]

/-- Evaluate an amplitude on just the physical wires on which it depends.
This lets the next gate reuse the original old history on its smaller
outside reference without assuming independence of its live ciphertext. -/
theorem targetHistory_restrict {ambient : ℕ} (needed : Set (Fin ambient))
    (history : QState ambient)
    (hSupport : ∀ x y : Qubits ambient, (∀ j ∈ needed, x j = y j) → history x = history y) :
    ∃ restricted : ({j : Fin ambient // j ∈ needed} → Bool) → ℂ,
      ∀ x, history x = restricted (fun j => x j.val) := by
  classical
  let fill (r : {j : Fin ambient // j ∈ needed} → Bool) (j : Fin ambient) := if h : j ∈ needed then r ⟨j,h⟩ else false
  refine ⟨fun r => history (fill r),?_⟩
  intro x
  apply hSupport
  intro j hj
  simp [fill,hj]

end QSampVerif
