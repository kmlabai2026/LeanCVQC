import Definitions.Def_QSampVerif_CorrectWithin
import Theorems.Lem_QSampVerif_BoundedStackPaddedRound

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution
open scoped Classical

noncomputable section

/-- Initialize the auxiliary data in the first wires and keep all classical
and work inputs at zero. -/
def auxiliarySeed {k n : ℕ} (hFit : k ≤ n) (ψ : QState k) : QState n :=
  fun x => if ∀ j : Fin n, k ≤ j.val → x j = false then ψ (x ∘ Fin.castLEEmb hFit) else 0

private theorem xor_false_iff (x y : Bool) : xor x y = false ↔ x = y := by
  cases x <;> cases y <;> decide

/-- The full joint input in QFHE correctness is exactly the loader applied to
the auxiliary state with the rest of the circuit initialized to zero. -/
theorem initIdeal_eq_loadX (C : COCircuit) (hC : C.Valid) (msg : Str) {r : ℕ} (ψ : JVec C.k r) (ref : Qubits r) :
    (fun x => initIdeal C msg ψ (x, ref)) =
      loadX C.inW msg (auxiliarySeed hC.1 (fun a => ψ (a, ref))) := by
  let input : Fin C.inW.length ↪ Fin C.N := ⟨C.inW.get, List.nodup_iff_injective_get.mp hC.2.1⟩
  funext x
  let mask := Steane.replaceBits input (fun _ => false) (fun j => msg.getD j.val false)
  let y : Qubits C.N := fun j => xor (x j) (mask j)
  unfold loadX
  have hList : List.ofFn input = C.inW := List.ofFn_get C.inW
  have hm : xmask C.inW msg = mask := hList ▸ Padded.xmask_ofFn input msg
  rw [hm]
  have hAux (i : Fin C.k) : y (Fin.castLEEmb hC.1 i) = x (Fin.castLEEmb hC.1 i) := by
    have hOff : ¬∃ j, input j = Fin.castLEEmb hC.1 i := by
      rintro ⟨j, hj⟩
      have hf := hC.2.2.1 (input j) (List.get_mem _ _)
      rw [hj] at hf
      change C.k ≤ i.val at hf
      have hi := i.isLt
      omega
    have hz : mask (Fin.castLEEmb hC.1 i) = false := Steane.replaceBits_outside _ _ _ _ hOff
    change xor (x (Fin.castLEEmb hC.1 i)) (mask (Fin.castLEEmb hC.1 i)) = _
    rw [hz, Bool.xor_false]
  have hSelected (i : Fin C.inW.length) : y (input i) = xor (x (input i)) (msg.getD i.val false) := by
    unfold y
    rw [show mask (input i) = msg.getD i.val false from Steane.replaceBits_inside _ _ _ _]
  have hOther (i : Fin C.N) (hi : i ∉ C.inW) : y i = x i := by
    have hz : mask i = false :=
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => hi (hj ▸ List.get_mem C.inW j))
    change xor (x i) (mask i) = _
    rw [hz, Bool.xor_false]
  have hReady :
      ((∀ j : Fin C.inW.length, x (C.inW.get j) = msg.getD j.val false) ∧
        (∀ i : Fin C.N, C.k ≤ i.val → i ∉ C.inW → x i = false)) ↔
          (∀ i : Fin C.N, C.k ≤ i.val → y i = false) := by
    constructor
    · rintro ⟨hInput, hRest⟩ i hi
      by_cases hMem : i ∈ C.inW
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hMem
        change y (input j) = false
        rw [hSelected]
        exact (xor_false_iff _ _).mpr (hInput j)
      · exact (hOther i hMem).trans (hRest i hi hMem)
    · intro hz
      refine ⟨fun j => ?_, fun i hi hn => (hOther i hn).symm.trans (hz i hi)⟩
      have hh := hz (input j) (hC.2.2.1 _ (List.get_mem C.inW j))
      rw [hSelected] at hh
      exact (xor_false_iff _ _).mp hh
  change initIdeal C msg ψ (x, ref) = auxiliarySeed hC.1 (fun a => ψ (a, ref)) y
  unfold initIdeal auxiliarySeed
  rw [dif_pos hC.1]
  apply if_congr hReady _ rfl
  exact congrArg (fun a => ψ (a, ref)) (funext fun i => (hAux i).symm)

/-- Restrict a message loader to a prefix of the ordered input bank whenever
the raw message fits entirely in that prefix. -/
theorem loadX_prefix {a m k : ℕ} (e : Fin a ↪ Fin m) (h : k ≤ a)
    (msg : Str) (hMsg : msg.length ≤ k) (ψ : QState m) :
    loadX (List.ofFn ((Fin.castLEEmb h).trans e)) msg ψ = loadX (List.ofFn e) msg ψ := by
  have hMask : xmask (List.ofFn ((Fin.castLEEmb h).trans e)) msg = xmask (List.ofFn e) msg := by
    rw [Padded.xmask_ofFn, Padded.xmask_ofFn]
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [Steane.replaceBits_inside]
      by_cases hJ : j.val < k
      · let l : Fin k := ⟨j.val, hJ⟩
        have he : Fin.castLEEmb h l = j := Fin.ext rfl
        conv_lhs => rw [← he]
        exact Steane.replaceBits_inside _ _ _ _
      · have hOut : ¬∃ l, ((Fin.castLEEmb h).trans e) l = e j := by
          rintro ⟨l, hl⟩
          have he := congrArg Fin.val (e.injective hl)
          change l.val = j.val at he
          have hL := l.isLt
          omega
        rw [Steane.replaceBits_outside _ _ _ _ hOut, List.getD_eq_default _ _ (by omega)]
    · have hOff : ¬∃ j, ((Fin.castLEEmb h).trans e) j = i := fun ⟨j, hj⟩ => hi ⟨Fin.castLEEmb h j, hj⟩
      rw [Steane.replaceBits_outside _ _ _ _ hOff, Steane.replaceBits_outside _ _ _ _ hi]
  unfold loadX
  rw [hMask]

end

end QSampVerif
