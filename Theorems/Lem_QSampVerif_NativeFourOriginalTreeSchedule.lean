import Theorems.Lem_QSampVerif_NativeFourLiveSchedule
import Theorems.Lem_QSampVerif_ProtocolFourMaliciousRaw

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n

instance {depth : ℕ} (before : List (FourTreeNode depth)) : Finite (FourOriginalLiveLeaf before) := by
  unfold FourOriginalLiveLeaf
  infer_instance

noncomputable instance {depth : ℕ} (before : List (FourTreeNode depth)) : Fintype (FourOriginalLiveLeaf before) :=
  Fintype.ofFinite _

/-- The live analytical columns at an actual original Four tree prefix.
The quantum spectator outside this tree is kept separately. -/
abbrev FourOriginalTreeWords (depth n k : ℕ) :=
  FourOriginalLiveLeaf ((fourTreeNodeOrder depth).take k) → Word n

/-- The same spectator words occur before and after the actual node at
this clock. Only valid Four clocks use the live spectator basis. -/
def FourOriginalTreeSpectators (depth n k : ℕ) : Type :=
  match (fourTreeNodeOrder depth)[k]? with
  | some node => FourOriginalUntouched ((fourTreeNodeOrder depth).take k) node → Word n
  | none => Unit

noncomputable instance (depth n k : ℕ) : Fintype (FourOriginalTreeSpectators depth n k) := by
  unfold FourOriginalTreeSpectators
  split
  · exact Fintype.ofFinite _
  · infer_instance

noncomputable instance (depth n k : ℕ) : DecidableEq (FourOriginalTreeSpectators depth n k) :=
  Classical.decEq _

theorem fourOriginalTree_prefix {depth k : ℕ} (hk : k < (fourTreeNodeOrder depth).length) :
    fourTreeNodeOrder depth = (fourTreeNodeOrder depth).take k ++
      (fourTreeNodeOrder depth)[k]::(fourTreeNodeOrder depth).drop (k+1) := by
  conv_lhs => rw [← List.take_append_drop k (fourTreeNodeOrder depth)]
  rw [List.drop_eq_getElem_cons hk]

/-- The actual before chart at a native tree clock uses its own four
physical children in command order. -/
noncomputable def fourOriginalTreeBefore (depth n k : ℕ) (hk : k < (fourTreeNodeOrder depth).length) :
    FourOriginalTreeWords depth n k ≃ Copies n × FourOriginalTreeSpectators depth n k := by
  unfold FourOriginalTreeSpectators
  rw [List.getElem?_eq_getElem hk]
  exact fourOriginalBeforeWords (fourOriginalTree_prefix hk) n

/-- The next live chart drops the three measured words and keeps the
survivor on its literal original input wire. -/
noncomputable def fourOriginalTreeAfter (depth n k : ℕ) (hk : k < (fourTreeNodeOrder depth).length) :
    FourOriginalTreeWords depth n (k+1) ≃ Word n × FourOriginalTreeSpectators depth n k := by
  unfold FourOriginalTreeSpectators FourOriginalTreeWords
  rw [List.getElem?_eq_getElem hk,List.take_succ_eq_append_getElem hk]
  exact fourOriginalAfterWords (fourOriginalTree_prefix hk) n

/-- Reference budget for the exact original bottom-up Four schedule.
Every raw native reply has its literal clipped word and complete record;
arbitrary preceding resource banks and memory can travel as `S`. -/
theorem nativeFourOriginalTreeHistory_reference {ambient : ℕ} (depth n cap : ℕ)
    {S : Type*} [Fintype S] [DecidableEq S]
    (step : ℕ → RoundStep ambient) (pattern : Fin n → Bool) (bad : ℕ → Transcript → Fin 4 → Bool)
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (FourOriginalTreeWords depth n 0 × S) ℂ)
    (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ (fourTreeNodeOrder depth).length) :
    let operator := nativeFourLiveHistoryOperator (rounds := (fourTreeNodeOrder depth).length)
      (fun _ => n) step (fourOriginalTreeBefore depth n) (fourOriginalTreeAfter depth n)
      (fun _ => pattern) bad (fun _ _ => fourClippedWord n cap) next initial G
    (∑ history : NativePacketPauliHistory (fun _ => 3*n) step k,
      refMass (liveReference (FourOriginalTreeWords depth n k) Ω) (operator k hk history)) =
      refMass (liveReference (FourOriginalTreeWords depth n 0) Ω) G :=
  nativeFourLiveHistory_reference (fun _ => n) step (fourOriginalTreeBefore depth n) (fourOriginalTreeAfter depth n)
    (fun _ => pattern) bad (fun _ _ => fourClippedWord n cap) next initial G Ω k hk

/-- The terminal original chart is exactly the first disclosed leaf. -/
noncomputable def fourOriginalTreeRoot (depth n : ℕ) :
    FourOriginalTreeWords depth n (fourTreeNodeOrder depth).length ≃ Word n :=
  (Equiv.arrowCongr ((Equiv.cast (congrArg (fun t => FourOriginalLiveLeaf t)
    (List.take_length (l := fourTreeNodeOrder depth)))).trans (fourOriginalLiveLeaf_done depth))
    (Equiv.refl (Word n))).trans (Equiv.funUnique Unit (Word n))

end QSampVerif.Distillation
