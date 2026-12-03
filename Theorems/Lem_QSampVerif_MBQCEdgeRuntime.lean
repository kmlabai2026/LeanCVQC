import Theorems.Lem_QSampVerif_MBQCPadWord
import Theorems.Lem_QSampVerif_RealCopyColumn
import Theorems.Lem_QSampVerif_TrapCopy
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

/-- At a horizontal edge the real copy supplies its computation angle, and
the trap copy supplies the private status of the measured endpoint. -/
inductive MBQCHorizontalMode where
  | real (angle : ZMod 8)
  | trap (leftIsTrap : Bool)
  deriving DecidableEq

namespace MBQCHorizontalMode

def angle : MBQCHorizontalMode → ZMod 8
  | .real t => t
  | .trap _ => 0

def bits : MBQCHorizontalMode → Qubits 4
  | .real t => Fin.cons false (phaseBits t)
  | .trap checked => Fin.cons true (fun _ => checked)

private def read (b : Qubits 4) : MBQCHorizontalMode :=
  if b 0 then .trap (b 1) else .real (readPhase (Fin.tail b))

@[simp] private theorem read_bits (mode : MBQCHorizontalMode) : read mode.bits = mode := by
  cases mode <;> simp [read,bits]

end MBQCHorizontalMode

/-- CZ updates both live keys. The vertical edge has no outcome. -/
def mbqcCZKeys (left right : Key) : Key × Key :=
  let k := updateCZ left.1 left.2 right.1 right.2
  ((k.1,k.2.1),(k.2.2.1,k.2.2.2))

/-- The exponent sent before measuring the left qubit. -/
def mbqcHorizontalInstruction (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool) : ZMod 8 :=
  let left' := (mbqcCZKeys left right).1
  teleportInstruction mode.angle left'.1 left'.2 (mask.toNat : ZMod 2)

/-- Only the successor key and a private check result survive a horizontal edge. -/
def mbqcHorizontalResult (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) :
    Key × Bool :=
  let right' := (mbqcCZKeys left right).2
  match mode with
  | .real _ => (teleportOutputKeyEquiv (decodedTeleportBit report (mask.toNat : ZMod 2)) right',true)
  | .trap checked => (right',!checked || report == mask)

theorem mbqcRealEdge_instruction (site : RealTeleportSite) (mask : Bool)
    (hm : site.mask = (mask.toNat : ZMod 2)) :
    mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase)
        (site.rightBit,site.rightPhase) mask =
      let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
      teleportInstruction site.angle k.1 k.2.1 site.mask := by
  rw [hm]
  rfl

theorem mbqcRealEdge_key (site : RealTeleportSite) (mask : Bool)
    (hm : site.mask = (mask.toNat : ZMod 2)) :
    padXT (mbqcHorizontalResult (.real site.angle) (site.leftBit,site.leftPhase)
      (site.rightBit,site.rightPhase) mask site.report).1.1
      (mbqcHorizontalResult (.real site.angle) (site.leftBit,site.leftPhase)
        (site.rightBit,site.rightPhase) mask site.report).1.2 = site.outgoingPad := by
  simp only [mbqcHorizontalResult,mbqcCZKeys,RealTeleportSite.outgoingPad,hm]

/-- A rejecting trap report has zero honest amplitude. The same instruction
and successor key are also used on trap copies' dummy vertices. -/
theorem mbqcTrapEdge_rejected_zero (left right : Key) (mask report out : Bool)
    (h : (mbqcHorizontalResult (.trap true) left right mask report).2 = false) :
    TrapCopy.horizontalCiphertext true left.1 right.1 (mask.toNat : ZMod 2)
      left.2 right.2 (report,out) = 0 := by
  apply TrapCopy.horizontalCiphertext_trap_wrong_zero
  cases mask <;> cases report <;> simp_all [mbqcHorizontalResult]

private def readBits {n : ℕ} (w : Str) : Qubits n := fun i => w.getD i.val false

private theorem readBits_ofFn {n : ℕ} (b : Qubits n) : readBits (List.ofFn b) = b := by
  funext i
  have hi : i.val < (List.ofFn b).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [readBits,List.getD_eq_getElem _ _ hi,List.getElem_ofFn]

theorem functionOnBits_polytime {n : ℕ} (f : Qubits n → Str) :
    ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ b : Qubits n, p (List.ofFn b) = f b := by
  obtain ⟨p,hp,hs⟩ := FiniteStateReadout.bounded_polytime n (f ∘ readBits)
  refine ⟨p,hp,fun b => ?_⟩
  rw [hs _ (by simp only [List.length_ofFn,le_refl]),Function.comp_apply,readBits_ofFn]

/-- Private finite input to a local horizontal command or reply update. -/
def mbqcHorizontalBits (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) : Qubits 14 :=
  @Fin.addCases 4 10 (fun _ => Bool) mode.bits
    (@Fin.addCases 4 6 (fun _ => Bool) (keyBits left)
      (@Fin.addCases 4 2 (fun _ => Bool) (keyBits right) ![mask,report]))

theorem mbqcHorizontalBits_word (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) :
    List.ofFn (mbqcHorizontalBits mode left right mask report) =
      List.ofFn mode.bits ++ word left ++ word right ++ [mask,report] := by
  simp only [mbqcHorizontalBits,word,List.ofFn_succ]
  rfl

private def runHorizontalBits (f : MBQCHorizontalMode → Key → Key → Bool → Bool → Str)
    (b : Qubits 14) : Str :=
  let afterMode (i : Fin 10) := b (Fin.natAdd 4 i)
  let afterLeft (i : Fin 6) := afterMode (Fin.natAdd 4 i)
  let flags (i : Fin 2) := afterLeft (Fin.natAdd 4 i)
  f (MBQCHorizontalMode.read (fun i => b (Fin.castAdd 10 i)))
    (readKey (fun i => afterMode (Fin.castAdd 6 i)))
    (readKey (fun i => afterLeft (Fin.castAdd 2 i))) (flags 0) (flags 1)

@[simp] private theorem runHorizontalBits_input
    (f : MBQCHorizontalMode → Key → Key → Bool → Bool → Str)
    (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool) :
    runHorizontalBits f (mbqcHorizontalBits mode left right mask report) = f mode left right mask report := by
  simp only [runHorizontalBits,mbqcHorizontalBits,Fin.addCases_left,Fin.addCases_right,readKey_bits,
    MBQCHorizontalMode.read_bits]
  rfl

/-- A fixed classical program emits the masked measurement exponent from
the two live pads and private coin before the prover reports an outcome. -/
theorem mbqcHorizontalCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool),
      f (List.ofFn (mbqcHorizontalBits mode left right mask report)) =
        List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask)) := by
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime (runHorizontalBits (fun m l r mask _ =>
    List.ofFn (phaseBits (mbqcHorizontalInstruction m l r mask))))
  exact ⟨f,hf,fun m l r mask report => (h _).trans (runHorizontalBits_input _ m l r mask report)⟩

/-- A separate classical program writes the successor key and private check. -/
theorem mbqcHorizontalUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (mode : MBQCHorizontalMode) (left right : Key) (mask report : Bool),
      f (List.ofFn (mbqcHorizontalBits mode left right mask report)) =
        word (mbqcHorizontalResult mode left right mask report).1 ++
          [(mbqcHorizontalResult mode left right mask report).2] := by
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime (runHorizontalBits (fun m l r mask report =>
    let result := mbqcHorizontalResult m l r mask report
    word result.1 ++ [result.2]))
  exact ⟨f,hf,fun m l r mask report => (h _).trans (runHorizontalBits_input _ m l r mask report)⟩

/-- A vertical edge consumes two keys and returns their CZ updates. -/
theorem mbqcVerticalUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (left right : Key),
      f (List.ofFn (Fin.addCases (keyBits left) (keyBits right))) =
        word (mbqcCZKeys left right).1 ++ word (mbqcCZKeys left right).2 := by
  let compute (b : Qubits 8) :=
    let k := mbqcCZKeys (readKey (fun i => b (Fin.castAdd 4 i))) (readKey (fun i => b (Fin.natAdd 4 i)))
    word k.1 ++ word k.2
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime compute
  refine ⟨f,hf,fun left right => (h _).trans ?_⟩
  simp only [compute,Fin.addCases_left,Fin.addCases_right,readKey_bits]

/-- A uniform finite program emits the two-bit T correction and the two
remaining Pauli key bits for each unmeasured output. -/
theorem mbqcDowngrade_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k : Key, f (word k) =
      List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
        [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  let compute (b : Qubits 4) :=
    let k := readKey b
    List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
      [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)]
  obtain ⟨f,hf,h⟩ := functionOnBits_polytime compute
  refine ⟨f,hf,fun k => (h (keyBits k)).trans ?_⟩
  simp [compute]

end QSampVerif
