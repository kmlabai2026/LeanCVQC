import Theorems.Lem_QSampVerif_NativePacketResponse
import Theorems.Lem_QSampVerif_NativeControlledGates

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket NativeControlledGates
open scoped Classical

attribute [local irreducible] NativeControlledGates.toffoli

/-- The output bit of the native test can combine the original verifier
acceptance and the separate quantum distinguisher output. -/
def jointReadoutFlag {n : ℕ} (a b : Fin n) (h : a ≠ b) : Layered (n+1) :=
  singletonLayers [toffoli (coreWire n 1 a) (coreWire n 1 b) (packetWire n 1 0)
    (fun e => h ((coreWire n 1).injective e))
    (fun e => by have he := congrArg Fin.val e; change a.val = n at he; omega)
    (fun e => by have he := congrArg Fin.val e; change b.val = n at he; omega)]

theorem jointReadoutFlag_size_le {n : ℕ} (a b : Fin n) (h : a ≠ b) : numInstr (jointReadoutFlag a b h) ≤ 37 := by
  rw [jointReadoutFlag,singletonLayers_numInstr]
  simp only [numInstr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,toffoli_length,Nat.le_refl]

theorem jointReadoutFlag_valid {n : ℕ} (a b : Fin n) (h : a ≠ b) : ∀ l ∈ jointReadoutFlag a b h, LayerOk l :=
  singletonLayers_layerOk _

/-- A one-wire read of the clean output flag exactly measures the joint
event on the prior arbitrary state. -/
theorem jointReadoutFlag_probability {n : ℕ} (a b : Fin n) (h : a ≠ b) (ψ : QState n) :
    (∑ x : Qubits (n+1), if x (packetWire n 1 0) then
      ‖runLayered (jointReadoutFlag a b h) (withPacket ψ (fun _ => false)) x‖^2 else 0) =
      ∑ x : Qubits n, if x a && x b then ‖ψ x‖^2 else 0 := by
  classical
  let A := coreWire n 1 a
  let B := coreWire n 1 b
  let t := packetWire n 1 0
  have hAB : A ≠ B := fun hx => h ((coreWire n 1).injective hx)
  have hA : A ≠ t := by intro e; have he := congrArg Fin.val e; change a.val = n at he; omega
  have hB : B ≠ t := by intro e; have he := congrArg Fin.val e; change b.val = n at he; omega
  let flip (x : Qubits (n+1)) := Function.update x t (xor (x t) (x A && x B))
  have hInv : Function.Involutive flip := by
    intro x
    funext j
    by_cases hj : j = t
    · subst j
      simp only [flip,Function.update_self,Function.update_of_ne hA,Function.update_of_ne hB]
      cases x t <;> cases x A <;> cases x B <;> rfl
    · simp only [flip,Function.update_of_ne hj]
  let e : Qubits (n+1) ≃ Qubits (n+1) := ⟨flip,flip,hInv,hInv⟩
  have hRun (x : Qubits (n+1)) : runLayered (jointReadoutFlag a b h) (withPacket ψ (fun _ => false)) x =
      withPacket ψ (fun _ => false) (flip x) := by
    let word := toffoli A B t hAB hA hB
    have hDef : jointReadoutFlag a b h = singletonLayers [word] := rfl
    have hFlat : runLayered (singletonLayers [word]) (withPacket ψ (fun _ => false)) =
        runLayer word (withPacket ψ (fun _ => false)) := singletonLayers_run [word] _
    rw [hDef,hFlat]
    exact run_toffoli A B t hAB hA hB (withPacket ψ (fun _ => false)) x
  calc
    _ = ∑ x : Qubits (n+1), if xor (x t) (x A && x B) then ‖withPacket ψ (fun _ => false) x‖^2 else 0 := by
      apply Fintype.sum_equiv e
      intro x
      rw [hRun]
      change (if x t then ‖withPacket ψ (fun _ => false) (flip x)‖^2 else 0) =
        (if xor ((flip x) t) ((flip x) A && (flip x) B) then ‖withPacket ψ (fun _ => false) (flip x)‖^2 else 0)
      have he : xor ((flip x) t) ((flip x) A && (flip x) B) = x t :=
        (Function.update_self t _ _).symm.trans (congrFun (hInv x) t)
      rw [he]
    _ = ∑ x : Qubits (n+1), if x A && x B then ‖withPacket ψ (fun _ => false) x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∘ packetWire n 1 = (fun _ => false)
      · have hZero : x t = false := congrFun hx 0
        simp only [hZero,Bool.false_xor]
      · simp only [withPacket,if_neg hx,norm_zero,zero_pow (by decide : 2 ≠ 0),ite_self]
    _ = _ := withPacket_event ψ (fun _ => false) (fun x => x a && x b)

end QSampVerif.NativeFixedTranscript
