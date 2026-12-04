import Theorems.Lem_QSampVerif_NativeLiteralMatch
import Theorems.Lem_QSampVerif_NativePacketResponse

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- The source phase guards, original Bell guard and original suffix
readout fit on one native acceptance flag with linear workspace. -/
def nativeSourceAcceptanceLayout {n : ℕ} (tests : List (Fin n × Bool)) :
    NativeLiteralMatch.Layout (n+(3+(tests.length+2))) where
  pattern := tests.map (fun t => (coreWire n (3+(tests.length+2)) t.1,t.2))
  target := packetWire n (3+(tests.length+2)) ⟨0,by omega⟩
  zero := packetWire n (3+(tests.length+2)) ⟨1,by omega⟩
  borrow := packetWire n (3+(tests.length+2)) ⟨2,by omega⟩
  flags := ⟨fun j => packetWire n (3+(tests.length+2)) ⟨3+j.val,by
      have h := j.isLt
      simp only [List.length_append,List.length_map,List.length_singleton] at h
      omega⟩,
    fun i j h => Fin.ext (by have hv := congrArg Fin.val ((packetWire n _).injective h); change 3+i.val = 3+j.val at hv; omega)⟩
  zero_ne_borrow := by intro h; have hv := congrArg Fin.val h; change n+1 = n+2 at hv; omega
  flags_ne_zero := by intro j h; have hv := congrArg Fin.val h; change n+(3+j.val) = n+1 at hv; omega
  flags_ne_borrow := by intro j h; have hv := congrArg Fin.val h; change n+(3+j.val) = n+2 at hv; omega
  data_ne_zero := by
    intro z hz h
    rcases List.mem_append.mp hz with hMain | hTarget
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hMain
      have hv := congrArg Fin.val h
      change t.1.val = n+1 at hv
      exact (Nat.not_le.mpr t.1.isLt) (by omega)
    · obtain rfl := List.mem_singleton.mp hTarget
      have hv := congrArg Fin.val h
      change n+0 = n+1 at hv
      omega
  data_ne_borrow := by
    intro z hz h
    rcases List.mem_append.mp hz with hMain | hTarget
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hMain
      have hv := congrArg Fin.val h
      change t.1.val = n+2 at hv
      exact (Nat.not_le.mpr t.1.isLt) (by omega)
    · obtain rfl := List.mem_singleton.mp hTarget
      have hv := congrArg Fin.val h
      change n+0 = n+2 at hv
      omega
  data_ne_flags := by
    intro z hz i h
    rcases List.mem_append.mp hz with hMain | hTarget
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hMain
      have hv := congrArg Fin.val h
      change t.1.val = n+(3+i.val) at hv
      exact (Nat.not_le.mpr t.1.isLt) (by omega)
    · obtain rfl := List.mem_singleton.mp hTarget
      have hv := congrArg Fin.val h
      change n+0 = n+(3+i.val) at hv
      omega
  pattern_ne_target := by
    intro z hz h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    have hv := congrArg Fin.val h
    change t.1.val = n+0 at hv
    exact (Nat.not_le.mpr t.1.isLt) (by omega)

theorem nativeSourceAcceptanceFlag_size {n : ℕ} (tests : List (Fin n × Bool)) :
    numInstr (NativeLiteralMatch.circuit (nativeSourceAcceptanceLayout tests)) ≤ 2+35*(126*(tests.length+1)+92) := by
  simpa only [nativeSourceAcceptanceLayout,List.length_map] using
    NativeLiteralMatch.circuit_numInstr_le (nativeSourceAcceptanceLayout tests)

/-- One final bit exactly measures the conjunction on an arbitrary
state, including entanglement with all previous response registers. -/
theorem nativeSourceAcceptanceFlag_event {n : ℕ} (tests : List (Fin n × Bool)) (ψ : QState n) :
    let work := 3+(tests.length+2)
    let L := nativeSourceAcceptanceLayout tests
    (∑ x : Qubits (n+work), if x L.target then
      ‖runLayered (NativeLiteralMatch.circuit L) (withPacket ψ (fun _ => false)) x‖^2 else 0) =
      ∑ x : Qubits n, if tests.all (fun t => x t.1 == t.2) then ‖ψ x‖^2 else 0 := by
  intro work L
  let e := coreWire n work
  let p := packetWire n work
  let t : Fin work := ⟨0,by omega⟩
  let one (j : Fin work) := decide (j = t)
  let check (x : Qubits n) := tests.all (fun t => x t.1 == t.2)
  have hPattern (x : Qubits (n+work)) : NativeLiteralMatch.patternMatches L x = check (x ∘ e) := by
    change ((tests.map (fun z => (e z.1,z.2))).all fun z => x z.1 == z.2) = _
    rw [List.all_map]
    rfl
  have hClean (x : Qubits (n+work)) (hx : NativeLiteralMatch.dirty L x) :
      withPacket ψ (fun _ : Fin work => false) x = 0 := by
    apply if_neg
    intro h
    rcases hx with hz | ⟨j,hj⟩
    · exact Bool.noConfusion (hz.symm.trans (congrFun h ⟨1,by omega⟩))
    · exact Bool.noConfusion (hj.symm.trans (congrFun h ⟨3+j.val,by
        have hj := j.isLt
        simp only [L,nativeSourceAcceptanceLayout,List.length_append,List.length_map,List.length_singleton] at hj
        omega⟩))
  calc
    _ = ∑ x : Qubits (n+work), if check (x ∘ e) then ‖withPacket ψ one x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      have hRun := NativeLiteralMatch.run_circuit L (withPacket ψ (fun _ : Fin work => false)) hClean x
      rw [hRun,hPattern]
      change (if x (p t) then ‖withPacket ψ (fun _ : Fin work => false)
        (Function.update x (p t) (xor (x (p t)) (check (x ∘ e))))‖^2 else 0) = _
      by_cases hFire : check (x ∘ e) = true
      · rw [if_pos hFire,hFire]
        cases ht : x (p t) with
        | false =>
          simp only [Bool.false_eq_true,if_false]
          rw [show withPacket ψ one x = 0 from if_neg (fun h => by
            have hv := congrFun h t
            simp [p,ht,one] at hv),norm_zero,zero_pow (by decide : 2 ≠ 0)]
        | true =>
          simp only [Bool.true_xor,Bool.not_true,if_true]
          have hRead : Function.update x (p t) false ∘ e = x ∘ e := by
            funext j
            apply Function.update_of_ne
            intro he
            have hv := congrArg Fin.val he
            change j.val = n+t.val at hv
            exact (Nat.not_le.mpr j.isLt) (by omega)
          have hBank : Function.update x (p t) false ∘ p = (fun _ => false) ↔ x ∘ p = one := by
            constructor
            · intro h
              funext j
              by_cases hj : j = t
              · subst j
                simp only [Function.comp_apply,ht,one,decide_true]
              · have hv : Function.update x (p t) false (p j) = false := congrFun h j
                rw [Function.update_of_ne (fun he => hj (p.injective he))] at hv
                exact hv.trans (decide_eq_false hj).symm
            · intro h
              funext j
              by_cases hj : j = t
              · subst j
                exact Function.update_self _ _ _
              · exact (Function.update_of_ne (fun he => hj (p.injective he)) false x).trans
                  ((congrFun h j).trans (decide_eq_false hj))
          change ‖if Function.update x (p t) false ∘ p = (fun _ => false) then
            ψ (Function.update x (p t) false ∘ e) else 0‖^2 = ‖if x ∘ p = one then ψ (x ∘ e) else 0‖^2
          exact congrArg (fun z : ℂ => ‖z‖^2) (if_congr hBank (congrArg ψ hRead) rfl)
      · have hNo : check (x ∘ e) = false := Bool.eq_false_of_not_eq_true hFire
        simp only [hNo,Bool.xor_false,Function.update_eq_self,Bool.false_eq_true,if_false]
        split
        · next ht =>
          rw [show withPacket ψ (fun _ : Fin work => false) x = 0 from
            if_neg (fun h => Bool.noConfusion (ht.symm.trans (congrFun h t))),norm_zero,zero_pow (by decide : 2 ≠ 0)]
        · rfl
    _ = _ := withPacket_event ψ one check

end QSampVerif.HNTest.NativeLabel
