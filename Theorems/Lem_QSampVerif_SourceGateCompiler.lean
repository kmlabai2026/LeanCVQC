import Theorems.Lem_QSampVerif_SourceGateRecords
import Theorems.Lem_QSampVerif_TicketReflectionSerializer
import Theorems.Lem_QSampVerif_DynamicWirePlacement
import Theorems.Lem_QSampVerif_TicketPrecisionEmitter

set_option autoImplicit false

namespace QSampVerif.SourceGateCompiler

open QAlgorithms.Complexity RealCompilerLayout TicketWordAssembly

/-- The metadata shared by every source gate in the exact real compiler. -/
def header (n bits : ℕ) (tCode : Str) : Str := tup [unary n, unary bits, tCode]

/-- One normalized source record, paired with the shared compiler metadata. -/
def request {n : ℕ} (bits : ℕ) (tCode : Str) (g : Instr n) : Str :=
  tup [header n bits tCode, SourceGateRecords.gateRecord g]

private theorem readThree_polytime :
    ∃ f : Fin 3 → Str → Str, (∀ j, PolyTimeComputable (f j)) ∧
      ∀ (x y z : Str) (j : Fin 3), f j (tup [x, y, z]) = ![x, y, z] j := by
  obtain ⟨f₀, h₀, hs₀⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨f₁, h₁, hs₁⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨f₂, h₂, hs₂⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨![f₀, f₁, f₂], ?_, ?_⟩
  · intro j
    fin_cases j <;> assumption
  · intro x y z j
    fin_cases j
    · exact hs₀ [] rfl x (tup [y, z])
    · have ht : tup [x, y, z] = tup [x] ++ selfDelim y ++ tup [z] := by simp [tup, List.append_assoc]
      simpa [ht] using hs₁ [x] rfl y (tup [z])
    · have ht : tup [x, y, z] = tup [x, y] ++ selfDelim z ++ [] := by simp [tup, List.append_assoc]
      simpa [ht] using hs₂ [x, y] rfl z []

private structure Fields where
  headerField : Fin 3 → Str → Str
  gateField : Fin 3 → Str → Str
  headerTime : ∀ j, PolyTimeComputable (headerField j)
  gateTime : ∀ j, PolyTimeComputable (gateField j)
  headerSpec : ∀ (n bits : ℕ) (tCode gate : Str) (j : Fin 3),
    headerField j (tup [header n bits tCode, gate]) = ![unary n, unary bits, tCode] j
  gateSpec : ∀ (param : Str) (op i k : ℕ) (j : Fin 3),
    gateField j (tup [param, SourceGateRecords.record op i k]) = ![unary op, unary i, unary k] j

private theorem fields_nonempty : Nonempty Fields := by
  obtain ⟨pick, hPick, hp⟩ := readThree_polytime
  obtain ⟨readHeader, hHeader, hh⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨readGate, hGate, hg⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨⟨fun j => pick j ∘ readHeader, fun j => pick j ∘ readGate,
    fun j => (hPick j).comp hHeader, fun j => (hPick j).comp hGate, ?_, ?_⟩⟩
  · intro n bits tCode gate j
    have hCode : tup [header n bits tCode, gate] = tup [] ++ selfDelim (header n bits tCode) ++ tup [gate] := rfl
    change pick j (readHeader (tup [header n bits tCode, gate])) = _
    rw [hCode, hh [] rfl, header, hp]
  · intro param op i k j
    have hCode : tup [param, SourceGateRecords.record op i k] =
        tup [param] ++ selfDelim (SourceGateRecords.record op i k) ++ [] := by simp [tup]
    change pick j (readGate (tup [param, SourceGateRecords.record op i k])) = _
    rw [hCode, hg [param] rfl, SourceGateRecords.record, hp]

private def terminate (F : Str → Str) : Str → Str := affineField 1 0 ∘ F

private theorem terminate_polytime {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (terminate f) :=
  (affineField_polytime 1 0).comp hf

private theorem terminate_spec {f : Str → Str} {w : Str} {n : ℕ} (h : f w = unary n) :
    terminate f w = encNat n := by
  change affineField 1 0 (f w) = _
  rw [h, affineField_spec, Nat.one_mul, Nat.add_zero]

private def scaleBits := StringTransducers.rewriteBits [] [] (fun _ => unary 3)

private theorem scaleBits_spec (bits : ℕ) : scaleBits (unary bits) = unary (3 * bits) := by
  induction bits with
  | zero => rfl
  | succ bits ih =>
    change (unary (bits + 1)).flatMap (fun _ => unary 3) ++ [] = unary (3 * (bits + 1))
    rw [List.append_nil]
    change unary 3 ++ (unary bits).flatMap (fun _ => unary 3) = _
    have hTail : (unary bits).flatMap (fun _ => unary 3) = unary (3 * bits) := by
      simpa [scaleBits, StringTransducers.rewriteBits] using ih
    rw [hTail, Nat.mul_succ, Nat.add_comm (3 * bits)]
    exact (List.replicate_add 3 (3 * bits) true).symm

private def workspace (F : Fields) (offset : ℕ) :=
  affineField 1 offset ∘ (fun w => F.headerField 0 w ++ scaleBits (F.headerField 1 w))

private theorem workspace_polytime (F : Fields) (offset : ℕ) : PolyTimeComputable (workspace F offset) := by
  have hs : PolyTimeComputable scaleBits := StringTransducers.rewriteBits_polytime ..
  exact (affineField_polytime 1 offset).comp ((F.headerTime 0).append (hs.comp (F.headerTime 1)))

private theorem workspace_spec (F : Fields) (offset n bits : ℕ) (tCode gate : Str) :
    workspace F offset (tup [header n bits tCode, gate]) = encNat (n + 3 * bits + offset) := by
  change affineField 1 offset (F.headerField 0 (tup [header n bits tCode, gate]) ++
    scaleBits (F.headerField 1 (tup [header n bits tCode, gate]))) = _
  rw [F.headerSpec, F.headerSpec]
  change affineField 1 offset (unary n ++ scaleBits (unary bits)) = _
  rw [scaleBits_spec, show unary n ++ unary (3 * bits) = unary (n + 3 * bits) from (List.replicate_add ..).symm,
    affineField_spec, Nat.one_mul]

private def wireTriple {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n where
  toFun := ![a, b, c]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

private theorem phaseWord_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    (RealInstr.czWord (0 : Fin 3) 1 2 ++ RealInstr.cxWord 0 1 2).map (RealInstr.embed wire) =
      RealInstr.czWord (wire 0) (wire 1) (wire 2) ++ RealInstr.cxWord (wire 0) (wire 1) (wire 2) := rfl

private theorem flipWord_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    (RealInstr.xWord (0 : Fin 3) 1 2).map (RealInstr.embed wire) = RealInstr.xWord (wire 0) (wire 1) (wire 2) := rfl

private theorem cnotWord_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    (RealInstr.cxWord (0 : Fin 3) 1 2).map (RealInstr.embed wire) = RealInstr.cxWord (wire 0) (wire 1) (wire 2) := rfl

private theorem zero_spec (n bits : ℕ) : (ambientZero n bits).val = n + 3 * bits + 7 := by
  simp only [ambientZero_val]
  omega

private theorem spare_spec (n bits : ℕ) : (ambientSpare n bits).val = n + 3 * bits + 8 := by
  simp only [ambientSpare_val]
  omega

private theorem hCode_polytime (F : Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.h i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.h i)) := by
  let f := (fun w : Str => false :: w) ∘ terminate (F.gateField 1)
  have hTag : PolyTimeComputable (fun w : Str => false :: w) := StringTransducers.prepend_polytime [false]
  refine ⟨f, hTag.comp (terminate_polytime (F.gateTime 1)), fun n bits tWord i => ?_⟩
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.h i)
  have hWire : F.gateField 1 w = unary i.val := F.gateSpec _ 0 i.val 0 1
  change false :: terminate (F.gateField 1) w = _
  rw [terminate_spec hWire]
  simp [compileRealInstr, PhysicalEmitter.encodeWord, PhysicalEmitter.encodeGate]

private theorem sCode_polytime (F : Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.s i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.s i)) := by
  let field : Fin 3 → Str → Str := ![terminate (F.gateField 1), terminate (F.headerField 0), workspace F 8]
  have hField (j : Fin 3) : PolyTimeComputable (field j) := by
    fin_cases j
    · exact terminate_polytime (F.gateTime 1)
    · exact terminate_polytime (F.headerTime 0)
    · exact workspace_polytime F 8
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime field hField
    (RealInstr.czWord (0 : Fin 3) 1 2 ++ RealInstr.cxWord 0 1 2)
  refine ⟨f, hf, fun n bits tWord i => ?_⟩
  let wires := wireTriple (ambientData n bits i) (ambientPhase n bits) (ambientSpare n bits)
    (ambientData_ne_phase n bits i) (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits)
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.s i)
  have hFields (j : Fin 3) : field j w = encNat (wires j).val := by
    fin_cases j
    · exact terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 1 i.val 0 1)
    · exact terminate_spec (show F.headerField 0 w = unary n from F.headerSpec _ _ _ _ 0)
    · change workspace F 8 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientSpare n bits).val
      rw [workspace_spec, spare_spec]
  rw [hs w _ wires hFields, phaseWord_map]
  rfl

private theorem xCode_polytime (F : Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.x i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.x i)) := by
  let field : Fin 3 → Str → Str := ![terminate (F.gateField 1), workspace F 7, workspace F 8]
  have hField (j : Fin 3) : PolyTimeComputable (field j) := by
    fin_cases j
    · exact terminate_polytime (F.gateTime 1)
    · exact workspace_polytime F 7
    · exact workspace_polytime F 8
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime field hField (RealInstr.xWord (0 : Fin 3) 1 2)
  refine ⟨f, hf, fun n bits tWord i => ?_⟩
  have hZero : ambientData n bits i ≠ ambientZero n bits :=
    fun e => ambientData_not_mem_blank n bits i (e ▸ ambientZero_mem_blank n bits)
  let wires := wireTriple (ambientData n bits i) (ambientZero n bits) (ambientSpare n bits)
    hZero (ambientData_ne_spare n bits i) (ambientZero_ne_spare n bits)
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.x i)
  have hFields (j : Fin 3) : field j w = encNat (wires j).val := by
    fin_cases j
    · exact terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 3 i.val 0 1)
    · change workspace F 7 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientZero n bits).val
      rw [workspace_spec, zero_spec]
    · change workspace F 8 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientSpare n bits).val
      rw [workspace_spec, spare_spec]
  rw [hs w _ wires hFields, flipWord_map]
  rfl

private theorem cnotCode_polytime (F : Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i j : Fin n) (h : i ≠ j),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.cnot i j h)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.cnot i j h)) := by
  let field : Fin 3 → Str → Str := ![terminate (F.gateField 1), terminate (F.gateField 2), workspace F 8]
  have hField (j : Fin 3) : PolyTimeComputable (field j) := by
    fin_cases j
    · exact terminate_polytime (F.gateTime 1)
    · exact terminate_polytime (F.gateTime 2)
    · exact workspace_polytime F 8
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime field hField (RealInstr.cxWord (0 : Fin 3) 1 2)
  refine ⟨f, hf, fun n bits tWord i j h => ?_⟩
  let wires := wireTriple (ambientData n bits i) (ambientData n bits j) (ambientSpare n bits)
    ((ambientData n bits).injective.ne h) (ambientData_ne_spare n bits i) (ambientData_ne_spare n bits j)
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.cnot i j h)
  have hFields (k : Fin 3) : field k w = encNat (wires k).val := by
    fin_cases k
    · exact terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 4 i.val j.val 1)
    · exact terminate_spec (show F.gateField 2 w = unary j.val from F.gateSpec _ 4 i.val j.val 2)
    · change workspace F 8 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientSpare n bits).val
      rw [workspace_spec, spare_spec]
  rw [hs w _ wires hFields, cnotWord_map]
  rfl

private theorem tCode_polytime (F : Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.t i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.t i)) := by
  obtain ⟨relocate, hr, hs⟩ := DynamicWirePlacement.relocateWord_polytime
  let nField := terminate (F.headerField 0)
  let bField := terminate (F.headerField 1)
  let iField := terminate (F.gateField 1)
  let tField := F.headerField 2
  let input (w : Str) := nField w ++ (bField w ++ (iField w ++ tField w))
  have hInput : PolyTimeComputable input := (terminate_polytime (F.headerTime 0)).append
    ((terminate_polytime (F.headerTime 1)).append ((terminate_polytime (F.gateTime 1)).append (F.headerTime 2)))
  refine ⟨relocate ∘ input, hr.comp hInput, fun n bits tWord i => ?_⟩
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.t i)
  have hN : nField w = encNat n := terminate_spec (show F.headerField 0 w = unary n from F.headerSpec _ _ _ _ 0)
  have hB : bField w = encNat bits := terminate_spec (show F.headerField 1 w = unary bits from F.headerSpec _ _ _ _ 1)
  have hI : iField w = encNat i.val := terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 2 i.val 0 1)
  have hT : tField w = PhysicalEmitter.encodeWord tWord := F.headerSpec _ _ _ _ 2
  change relocate (nField w ++ (bField w ++ (iField w ++ tField w))) = _
  rw [hN, hB, hI, hT]
  exact hs n bits i tWord

private theorem pack_polytime (fields : List (Str → Str)) (hField : ∀ f ∈ fields, PolyTimeComputable f) :
    PolyTimeComputable (fun w => tup (fields.map fun f => f w)) := by
  induction fields with
  | nil =>
    have hEmpty : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ => [] := by
      funext w
      simp [StringTransducers.rewriteBits]
    have h := StringTransducers.rewriteBits_polytime ([] : Str) [] (fun _ => [])
    rw [hEmpty] at h
    exact h
  | cons f fields ih =>
    have hFirst := StringTransducers.selfDelim_polytime.comp (hField f List.mem_cons_self)
    have hTail := ih (fun g hg => hField g (List.mem_cons_of_mem _ hg))
    exact hFirst.append hTail

private theorem selectFive_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (a b c d e : Str) (tag : Fin 5), f (encNat tag.val ++ tup [a, b, c, d, e]) = ![a, b, c, d, e] tag := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractFieldWithIndex_polytime 4
  refine ⟨f, hf, fun a b c d e tag => ?_⟩
  fin_cases tag
  · simpa [tup, List.append_assoc] using hs [] (by decide) a (tup [b, c, d, e])
  · simpa [tup, List.append_assoc] using hs [a] (by simp) b (tup [c, d, e])
  · simpa [tup, List.append_assoc] using hs [a, b] (by simp) c (tup [d, e])
  · simpa [tup, List.append_assoc] using hs [a, b, c] (by simp) d (tup [e])
  · simpa [tup, List.append_assoc] using hs [a, b, c, d] (by simp) e []

/-- Compile each published source instruction at arbitrary register width and ticket
precision, using the provided local T word. -/
theorem compileGate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (g : Instr n),
      f (request bits (PhysicalEmitter.encodeWord tWord) g) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord g) := by
  obtain ⟨F⟩ := fields_nonempty
  obtain ⟨h, hh, hs⟩ := hCode_polytime F
  obtain ⟨s, hS, ss⟩ := sCode_polytime F
  obtain ⟨t, hT, ts⟩ := tCode_polytime F
  obtain ⟨x, hX, xs⟩ := xCode_polytime F
  obtain ⟨cx, hCX, cxs⟩ := cnotCode_polytime F
  obtain ⟨choose, hChoose, hc⟩ := selectFive_polytime
  let opcode := terminate (F.gateField 0)
  let pack (w : Str) := tup [h w, s w, t w, x w, cx w]
  have hOpcode : PolyTimeComputable opcode := terminate_polytime (F.gateTime 0)
  have hPack : PolyTimeComputable pack := pack_polytime [h, s, t, x, cx] (by simp [hh, hS, hT, hX, hCX])
  refine ⟨choose ∘ (fun w => opcode w ++ pack w), hChoose.comp (hOpcode.append hPack), fun n bits tWord g => ?_⟩
  let w := request bits (PhysicalEmitter.encodeWord tWord) g
  change choose (opcode w ++ tup [h w, s w, t w, x w, cx w]) = _
  cases g with
  | h i =>
    have hop : opcode w = encNat 0 := terminate_spec (F.gateSpec _ 0 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 0).trans (hs n bits tWord i)
  | s i =>
    have hop : opcode w = encNat 1 := terminate_spec (F.gateSpec _ 1 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 1).trans (ss n bits tWord i)
  | t i =>
    have hop : opcode w = encNat 2 := terminate_spec (F.gateSpec _ 2 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 2).trans (ts n bits tWord i)
  | x i =>
    have hop : opcode w = encNat 3 := terminate_spec (F.gateSpec _ 3 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 3).trans (xs n bits tWord i)
  | cnot i j hNe =>
    have hop : opcode w = encNat 4 := terminate_spec (F.gateSpec _ 4 i.val j.val 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 4).trans (cxs n bits tWord i j hNe)

private def removeDelimiter := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])

private theorem removeDelimiter_spec (n : ℕ) : removeDelimiter (encNat n) = unary n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: removeDelimiter (encNat n) = true :: unary n
    rw [ih]

/-- Compile the shared header, including the complete amplified T approximation, directly
from the verifier's published input. -/
theorem header_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) =
      header C.n (targetTicketBits lam C) (PhysicalEmitter.encodeWord (amplifiedTWord (targetTicketBits lam C))) := by
  obtain ⟨readWidth, hWidth, hw⟩ := UniformTargetCode.inputWidth_polytime
  obtain ⟨readBits, hBits, hb⟩ := TicketPrecisionEmitter.targetTicketBits_polytime
  obtain ⟨amp, hAmp, ha⟩ := TicketReflectionSerializer.effectiveAmplifiedCode_polytime
  let w := removeDelimiter ∘ readWidth
  let b := removeDelimiter ∘ readBits
  let t := amp ∘ b
  have hRemove : PolyTimeComputable removeDelimiter := StringTransducers.rewriteBits_polytime ..
  have hpW : PolyTimeComputable w := hRemove.comp hWidth
  have hpB : PolyTimeComputable b := hRemove.comp hBits
  have hpT : PolyTimeComputable t := hAmp.comp hpB
  have hp := pack_polytime [w, b, t] (by simp [hpW, hpB, hpT])
  refine ⟨fun input => tup [w input, b input, t input], hp, fun lam C => ?_⟩
  have hBitsLower : 3 ≤ targetTicketBits lam C := by unfold targetTicketBits realCompilerTicketBits; omega
  have hW : w (commonInput lam C) = unary C.n := by
    change removeDelimiter (readWidth (commonInput lam C)) = _
    rw [hw, removeDelimiter_spec]
  have hB : b (commonInput lam C) = unary (targetTicketBits lam C) := by
    change removeDelimiter (readBits (commonInput lam C)) = _
    rw [hb, removeDelimiter_spec]
  have hT : t (commonInput lam C) = PhysicalEmitter.encodeWord (amplifiedTWord (targetTicketBits lam C)) := by
    change amp (b (commonInput lam C)) = _
    rw [hB, ha _ hBitsLower]
  change tup [w (commonInput lam C), b (commonInput lam C), t (commonInput lam C)] = _
  rw [hW, hB, hT, header]

end QSampVerif.SourceGateCompiler
