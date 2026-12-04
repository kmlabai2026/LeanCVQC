import Theorems.Lem_QSampVerif_NativeSourcePlacedCost
import Theorems.Lem_QSampVerif_NativeSourceLoggedCall

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private theorem nativeSourceOrderedBound_append {n : ℕ} (C D : Layered n) :
    numInstr (C++D) = numInstr C+numInstr D := by simp [numInstr]

private theorem nativeSourceOrderedBound_flatMap {A : Type*} {n : ℕ} (C : A → Layered n)
    (xs : List A) (bound : ℕ) (h : ∀ x ∈ xs, numInstr (C x) ≤ bound) :
    numInstr (xs.flatMap C) ≤ xs.length * bound := by
  induction xs with
  | nil => simp [numInstr]
  | cons x xs ih =>
    rw [List.flatMap_cons,nativeSourceOrderedBound_append,List.length_cons,Nat.add_mul,one_mul,add_comm _ bound]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Each earlier physical call appears once before the selected
ciphertext. The prefix also pays for the one actual tape seed. -/
theorem nativeSourceOrderedPrefix_size_le {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m)
    (a : Qubits tape) (G : ℕ) (hG : ∀ i, numInstr (T i).circuit ≤ G) :
    numInstr (nativeSourceTapeOrderedPrefix live width T slot cut chart a) ≤ tape + cut.val * G := by
  unfold nativeSourceTapeOrderedPrefix
  rw [nativeSourceOrderedBound_append]
  apply Nat.add_le_add (nativeSourceTapeInitialize_size a)
  have h := nativeSourceOrderedBound_flatMap
    (fun j : Fin cut.val => ((T (Fin.castLE cut.isLt.le j)).placed (chart j) (slot (Fin.castLE cut.isLt.le j))).circuit)
    (List.finRange cut.val) G (fun j _ => by
      change numInstr (Steane.embedCircuit _ (Steane.embedCircuit _ (T (Fin.castLE cut.isLt.le j)).circuit)) ≤ G
      simpa only [NativeRoutedLookup.embedCircuit_numInstr] using hG (Fin.castLE cut.isLt.le j))
  simpa only [List.length_finRange] using h

/-- Each later physical call appears once after the selected
ciphertext, followed by the same terminal verifier circuit. -/
theorem nativeSourceOrderedSuffix_size_le {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m)
    (W : Layered (m+tape)) (G : ℕ) (hG : ∀ i, numInstr (T i).circuit ≤ G) :
    let stages := List.ofFn fun i => (T i).placed (chart i.succ) (slot i)
    numInstr (((stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit)++W) ≤
      (N-(cut.val+1))*G+numInstr W := by
  intro stages
  rw [nativeSourceOrderedBound_append]
  apply Nat.add_le_add_right
  have h := nativeSourceOrderedBound_flatMap NativeSourceRecordedStage.circuit (stages.drop (cut.val+1)) G
    (fun st hst => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hst)
      change numInstr (Steane.embedCircuit _ (Steane.embedCircuit _ (T j).circuit)) ≤ G
      simpa only [NativeRoutedLookup.embedCircuit_numInstr] using hG j)
  simpa only [List.length_drop,stages,List.length_ofFn] using h

end QSampVerif.HNTest.NativeLabel
