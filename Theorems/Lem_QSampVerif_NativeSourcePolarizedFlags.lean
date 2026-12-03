import Theorems.Lem_QSampVerif_NativeSourcePolarizationCircuit
import Theorems.Lem_QSampVerif_NativeResponse

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private def sourceFlagsToFlip {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k) : List (Fin n) :=
  ((List.finRange k).filter (fun i => !(bits i))).map flag

/-- Align each accepted good/bad flag with the same output record on both
polarization arms. The measured branch selection stays in the final
acceptance event, with its actual unnormalized probability. -/
def sourceAlignAcceptedFlags {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k) : Layered n :=
  singletonLayers [(sourceFlagsToFlip flag bits).map Instr.x]

theorem sourceAlignAcceptedFlags_size {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k) :
    numInstr (sourceAlignAcceptedFlags flag bits) ≤ k := by
  rw [sourceAlignAcceptedFlags,singletonLayers_numInstr]
  simp only [numInstr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,sourceFlagsToFlip,List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_finRange

/-- A common all-true output flag string reads exactly the original
chosen source branch, without altering the actual raw reply record. -/
theorem sourceAlignAcceptedFlags_apply {n k : ℕ} (flag : Fin k ↪ Fin n) (bits : Qubits k)
    (ψ : QState n) (x : Qubits n) (hFlags : ∀ i, x (flag i) = true) :
    runLayered (sourceAlignAcceptedFlags flag bits) ψ x = ψ (Steane.replaceBits flag x bits) := by
  let writes := sourceFlagsToFlip flag bits
  have hNo : writes.Nodup := ((List.nodup_finRange k).filter _).map flag.injective
  rw [sourceAlignAcceptedFlags,singletonLayers_run]
  change runLayer (writes.map Instr.x) ψ x = _
  rw [xWord_run writes hNo]
  apply congrArg ψ
  funext j
  by_cases h : j ∈ Set.range flag
  · obtain ⟨i,rfl⟩ := h
    have hf : flag i ∈ writes ↔ bits i = false := by
      constructor
      · intro hi
        obtain ⟨t,ht,he⟩ := List.mem_map.mp hi
        have hti : t = i := flag.injective he
        subst t
        have hb := (List.mem_filter.mp ht).2
        cases he : bits i
        · rfl
        · simp only [he,Bool.not_true,Bool.false_eq_true] at hb
      · intro hi
        exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,by simp only [hi,Bool.not_false]⟩,rfl⟩
    rw [hFlags,Steane.replaceBits_inside]
    cases hi : bits i <;> simp [hf,hi]
  · have hOff : j ∉ writes := fun hj => by
      obtain ⟨i,_,he⟩ := List.mem_map.mp hj
      exact h ⟨i,he⟩
    rw [Steane.replaceBits_outside _ _ _ _ h,decide_eq_false_iff_not.mpr hOff,Bool.xor_false]

/-- A physical polarization arm can end on a shared accepted flag slice
regardless of the chosen good/bad pattern. The original measured branch
amplitudes enter before the half-sum and the single final postselection. -/
theorem nativeSourcePolarization_alignedFlags {n k : ℕ} (a b : Layered n) (flag : Fin k ↪ Fin n)
    (left right : Qubits k) (z : Fin 4) (ψ : QState n) :
    let G := nativeSourcePolarizationCircuit (a++sourceAlignAcceptedFlags flag left) (b++sourceAlignAcceptedFlags flag right) z
    numInstr G ≤ 75*(numInstr a+numInstr b+2*k)+7 ∧
    ∃ φ : QState (n+1), runLayered G (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ x : Qubits n, (∀ i, x (flag i) = true) → φ (controlCons false x) =
        (2⁻¹ : ℂ)*(runLayered a ψ (Steane.replaceBits flag x left)+
          zPhase z*runLayered b ψ (Steane.replaceBits flag x right)) := by
  intro G
  constructor
  · have hApp {m : ℕ} (u v : Layered m) : numInstr (u++v) = numInstr u+numInstr v := by simp [numInstr]
    refine (nativeSourcePolarizationCircuit_numInstr_le _ _ z).trans ?_
    rw [hApp,hApp]
    have hl := sourceAlignAcceptedFlags_size flag left
    have hr := sourceAlignAcceptedFlags_size flag right
    omega
  · obtain ⟨φ,hRun,hAct⟩ := nativeSourcePolarizationCircuit_run (a++sourceAlignAcceptedFlags flag left)
      (b++sourceAlignAcceptedFlags flag right) z ψ
    refine ⟨φ,hRun,?_⟩
    intro x hx
    have hApp {m : ℕ} (u v : Layered m) (ξ : QState m) : runLayered (u++v) ξ = runLayered v (runLayered u ξ) := List.foldl_append
    rw [hAct,hApp,hApp,sourceAlignAcceptedFlags_apply flag left _ _ hx,sourceAlignAcceptedFlags_apply flag right _ _ hx]

end QSampVerif
