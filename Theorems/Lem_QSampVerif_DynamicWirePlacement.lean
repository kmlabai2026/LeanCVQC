import Theorems.Lem_QSampVerif_PhysicalEmitter
import Theorems.Lem_QSampVerif_RealCompilerPlacement

set_option autoImplicit false

namespace QSampVerif.DynamicWirePlacement

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

private def cut (bits : ℕ) : ℕ := 3 * (bits + 1) + 3

private def place (n i c j : ℕ) : ℕ :=
  if j < c then n + 1 + j else if j = c then i else if j = c + 1 then n else n + 1 + (j - 2)

/-- A numeric version of the existing real compiler's dynamic wire placement. -/
def wireIndex (n bits i j : ℕ) : ℕ := place n i (cut bits) j

theorem wireIndex_eq_placement {n : ℕ} (bits : ℕ) (i : Fin n) (j : Fin (width bits)) :
    wireIndex n bits i.val j.val = (placement bits i j).val := by
  change _ = if j.val < 3 * (bits + 1) + 3 then n + 1 + j.val else
    if j = data bits then i.val else if j = phase bits then n else n + 1 + (j.val - 2)
  simp only [wireIndex, place, cut, Fin.ext_iff, data_val, phase_val]
  rfl

private inductive Stack where
  | input | width | target | cutoff | wire | common | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .width, .target, .cutoff, .wire, .common, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Mode where
  | below | data | phase | above
  deriving DecidableEq

private instance : Fintype Mode where
  elems := {.below, .data, .phase, .above}
  complete k := by cases k <;> decide

private inductive Label where
  | readWidth | readBits | readTarget | scan
  | readWire (left : Fin 3) | pair (left : Fin 3) | choose (left : Fin 3)
  | restoreCut (left : Fin 3) (mode : Mode)
  | extraWire (left : Fin 3)
  | copyParam (left : Fin 3) (mode : Mode) | restoreParam (left : Fin 3) (mode : Mode)
  | wireDone (left : Fin 3) | clearWidth | clearTarget | clearCut | finish
  deriving DecidableEq, Fintype

private def parameter : Mode → Stack
  | .data => .target
  | _ => .width

private def extraOne : Mode → Bool
  | .below | .above => true
  | _ => false

private def cutWrites (m : Mode) : List (Stack × Bool) :=
  (.cutoff, true) :: if extraOne m then [(.reversed, true)] else []

private def paramWrites : List (Stack × Bool) := [(.common, true), (.reversed, true)]

private def wireTerminator (m : Mode) : List (Stack × Bool) :=
  (if extraOne m then [(.reversed, true)] else []) ++ [(.reversed, false)]

private def afterCut (left : Fin 3) (m : Mode) : Label :=
  if m = .above then .extraWire left else .copyParam left m

private def afterWire (left : Fin 3) : Label :=
  if left.val = 0 then .scan else .readWire ⟨left.val - 1, by have := left.isLt; omega⟩

private def program : Label → Stmt Stack Label
  | .readWidth => scanUnary .input [(.width, true)] .readWidth (jump .readBits)
  | .readBits => scanUnary .input (List.replicate 3 (.cutoff, true)) .readBits
      (write (List.replicate 6 (.cutoff, true)) (jump .readTarget))
  | .readTarget => scanUnary .input [(.target, true)] .readTarget (jump .scan)
  | .scan => onPop .input (fun b => write [(.reversed, b)] (jump (.readWire (if b then 2 else 0))))
      (jump .clearWidth)
  | .readWire left => scanUnary .input [(.wire, true)] (.readWire left) (jump (.pair left))
  | .pair left => onPop .wire
      (fun _ => onPop .cutoff (fun _ => write [(.common, true)] (jump (.pair left)))
        (write [(.wire, true)] (jump (.choose left)))) (jump (.choose left))
  | .choose left => onPop .cutoff
      (fun _ => write [(.cutoff, true)] (jump (.restoreCut left .below)))
      (onPop .wire (fun _ => onPop .wire (fun _ => jump (.restoreCut left .above))
          (jump (.restoreCut left .phase))) (jump (.restoreCut left .data)))
  | .restoreCut left m => sweep .common (fun _ => cutWrites m) (.restoreCut left m) (jump (afterCut left m))
  | .extraWire left => sweep .wire (fun _ => [(.reversed, true)]) (.extraWire left) (jump (.copyParam left .above))
  | .copyParam left m => sweep (parameter m) (fun _ => paramWrites) (.copyParam left m)
      (write (wireTerminator m) (jump (.restoreParam left m)))
  | .restoreParam left m => sweep .common (fun b => [(parameter m, b)]) (.restoreParam left m)
      (jump (.wireDone left))
  | .wireDone left => jump (afterWire left)
  | .clearWidth => sweep .width (fun _ => []) .clearWidth (jump .clearTarget)
  | .clearTarget => sweep .target (fun _ => []) .clearTarget (jump .clearCut)
  | .clearCut => sweep .cutoff (fun _ => []) .clearCut (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private structure Registers where
  inp : Str
  width : ℕ
  target : ℕ
  cutoff : ℕ
  wire : ℕ
  common : ℕ
  rev : Str
  out : Str := []

private def Registers.store (r : Registers) : Stacks Stack
  | .input => r.inp
  | .width => unary r.width
  | .target => unary r.target
  | .cutoff => unary r.cutoff
  | .wire => unary r.wire
  | .common => unary r.common
  | .reversed => r.rev
  | .output => r.out

private theorem wire_update (R : Registers) (w : ℕ) :
    Function.update R.store .wire (unary w) = {R with wire := w}.store := by
  funext k
  cases k <;> rfl

private theorem cutoff_update (R : Registers) (w : ℕ) :
    Function.update R.store .cutoff (unary w) = {R with cutoff := w}.store := by
  funext k
  cases k <;> rfl

private theorem unary_length (n : ℕ) : (unary n).length = n := by simp [unary]
private theorem unary_reverse (n : ℕ) : (unary n).reverse = unary n := by simp [unary]

private theorem unary_append (m n : ℕ) : unary (m + n) = unary m ++ unary n :=
  List.replicate_add m n true

private def pairStep (left : Fin 3) (R : Registers) (j c : ℕ) :
    Run (cfg (.pair left) {R with wire := j + 1, cutoff := c + 1}.store)
      (cfg (.pair left) {R with wire := j, cutoff := c, common := R.common + 1}.store) 1 := by
  apply oneStep
  let S := {R with wire := j + 1, cutoff := c + 1}
  change some (stepAux (program (.pair left)) none S.store) = _
  rw [program, stepAux_onPop]
  change some (stepAux (onPop Stack.cutoff (fun _ => write [(.common, true)] (jump (Label.pair left)))
    (write [(.wire, true)] (jump (Label.choose left)))) (some true)
    (Function.update S.store .wire (unary j))) = _
  rw [wire_update, stepAux_onPop]
  change some (stepAux (write [(.common, true)] (jump (Label.pair left))) (some true)
    (Function.update {S with wire := j}.store .cutoff (unary c))) = _
  rw [cutoff_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def pairLeftEmpty (left : Fin 3) (R : Registers) (c : ℕ) :
    Run (cfg (.pair left) {R with wire := 0, cutoff := c}.store)
      (cfg (.choose left) {R with wire := 0, cutoff := c}.store) 1 := by
  apply oneStep
  change some (stepAux (program (.pair left)) none _) = _
  rw [program, stepAux_onPop]
  rfl

private def pairRightEmpty (left : Fin 3) (R : Registers) (j : ℕ) :
    Run (cfg (.pair left) {R with wire := j + 1, cutoff := 0}.store)
      (cfg (.choose left) {R with wire := j + 1, cutoff := 0}.store) 1 := by
  apply oneStep
  let S := {R with wire := j + 1, cutoff := 0}
  change some (stepAux (program (.pair left)) none S.store) = _
  rw [program, stepAux_onPop]
  change some (stepAux (onPop Stack.cutoff (fun _ => write [(.common, true)] (jump (Label.pair left)))
    (write [(.wire, true)] (jump (Label.choose left)))) (some true)
    (Function.update S.store .wire (unary j))) = _
  rw [wire_update, stepAux_onPop]
  change some (stepAux (write [(.wire, true)] (jump (Label.choose left))) none {S with wire := j}.store) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def pairRun (left : Fin 3) (R : Registers) (j c : ℕ) :
    Run (cfg (.pair left) {R with wire := j, cutoff := c}.store)
      (cfg (.choose left) {R with wire := j - c, cutoff := c - j, common := R.common + min j c}.store)
      (min j c + 1) := by
  induction j generalizing R c with
  | zero => simpa using pairLeftEmpty left R c
  | succ j ih =>
    cases c with
    | zero => simpa using pairRightEmpty left R j
    | succ c =>
      have h := thenRun (pairStep left R j c) (ih {R with common := R.common + 1} c)
      rw [Nat.succ_min_succ]
      simp only [Nat.succ_sub_succ_eq_sub]
      simpa [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using h

private def chooseBelowRun (left : Fin 3) (R : Registers) (c : ℕ) :
    Run (cfg (.choose left) {R with cutoff := c + 1}.store)
      (cfg (.restoreCut left .below) {R with cutoff := c + 1}.store) 1 := by
  apply oneStep
  change some (stepAux (program (.choose left)) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write [(.cutoff, true)] (jump (Label.restoreCut left .below))) (some true)
    (Function.update {R with cutoff := c + 1}.store .cutoff (unary c))) = _
  rw [cutoff_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def chooseEmptyMode : ℕ → Mode
  | 0 => .data
  | 1 => .phase
  | _ => .above

private def chooseEmptyRun (left : Fin 3) (R : Registers) (j : ℕ) :
    Run (cfg (.choose left) {R with cutoff := 0, wire := j}.store)
      (cfg (.restoreCut left (chooseEmptyMode j)) {R with cutoff := 0, wire := j - 2}.store) 1 := by
  let S := {R with cutoff := 0, wire := j}
  apply oneStep
  change some (stepAux (program (.choose left)) none S.store) = _
  rw [program, stepAux_onPop]
  change some (stepAux (onPop Stack.wire (fun _ => onPop Stack.wire
    (fun _ => jump (Label.restoreCut left .above)) (jump (Label.restoreCut left .phase)))
      (jump (Label.restoreCut left .data))) none S.store) = _
  rw [stepAux_onPop]
  cases j with
  | zero => rfl
  | succ j =>
    change some (stepAux (onPop Stack.wire (fun _ => jump (Label.restoreCut left .above))
      (jump (Label.restoreCut left .phase))) (some true) (Function.update S.store .wire (unary j))) = _
    rw [wire_update, stepAux_onPop]
    cases j with
    | zero => rfl
    | succ j =>
      change some (stepAux (jump (Label.restoreCut left .above)) (some true)
        (Function.update {S with wire := j + 1}.store .wire (unary j))) = _
      rw [wire_update, stepAux_jump]
      rfl

private def restoreCutResult (R : Registers) (m : Mode) : Registers :=
  { R with
    cutoff := R.common + R.cutoff
    common := 0
    rev := (if extraOne m then unary R.common else []) ++ R.rev }

private def restoreCutRun (left : Fin 3) (m : Mode) (R : Registers) :
    Run (cfg (.restoreCut left m) R.store) (cfg (afterCut left m) (restoreCutResult R m).store)
      (R.common + 1) := by
  have h := sweepExecution program Stack.common (fun _ => cutWrites m) (.restoreCut left m)
    (jump (afterCut left m)) rfl (by cases m <;> decide) R.store
  have hWords : ((R.store .common).flatMap fun _ => cutWrites m) =
      (List.replicate R.common (cutWrites m)).flatten := by
    simp [Registers.store, unary, List.flatMap_replicate]
  rw [hWords, stepAux_jump] at h
  have hStore : deposit (List.replicate R.common (cutWrites m)).flatten
      (Function.update R.store .common []) = (restoreCutResult R m).store := by
    funext k
    rw [deposit_replicate_apply]
    cases m <;> cases k <;> simp [restoreCutResult, Registers.store, cutWrites, extraOne, unary]
  rw [hStore] at h
  simpa [Registers.store, unary_length] using h

private def dumpExtraRun (left : Fin 3) (R : Registers) :
    Run (cfg (.extraWire left) R.store)
      (cfg (.copyParam left .above) {R with wire := 0, rev := unary R.wire ++ R.rev}.store)
      (R.wire + 1) := by
  have h := sweepExecution program Stack.wire (fun _ => [(Stack.reversed, true)]) (.extraWire left)
    (jump (.copyParam left .above)) rfl (by decide) R.store
  have hWords : ((R.store .wire).flatMap fun _ => [(Stack.reversed, true)]) =
      (List.replicate R.wire [(Stack.reversed, true)]).flatten := by
    simp [Registers.store, unary, List.flatMap_replicate]
  rw [hWords, stepAux_jump] at h
  have hStore : deposit (List.replicate R.wire [(Stack.reversed, true)]).flatten
      (Function.update R.store .wire []) = {R with wire := 0, rev := unary R.wire ++ R.rev}.store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [Registers.store, unary]
  rw [hStore] at h
  simpa [Registers.store, unary_length] using h

private def paramValue (R : Registers) : Mode → ℕ
  | .data => R.target
  | _ => R.width

private def setParam (R : Registers) (m : Mode) (value : ℕ) : Registers :=
  match m with
  | .data => {R with target := value}
  | _ => {R with width := value}

private theorem encNat_reverse (n : ℕ) : (encNat n).reverse = false :: unary n := by
  simp [encNat, unary, List.reverse_append]

private def copyParamRun (left : Fin 3) (m : Mode) (R : Registers) (hZero : R.common = 0) :
    let p := paramValue R m
    Run (cfg (.copyParam left m) R.store)
      (cfg (.wireDone left) {R with rev := (encNat (p + (extraOne m).toNat)).reverse ++ R.rev}.store)
      (2 * (p + 1)) := by
  let p := paramValue R m
  let R₁ := {setParam R m 0 with common := p, rev := unary p ++ R.rev}
  let r := (encNat (p + (extraOne m).toNat)).reverse ++ R.rev
  let R₂ := {R₁ with rev := r}
  have h := sweepExecution program (parameter m) (fun _ => paramWrites) (.copyParam left m)
    (write (wireTerminator m) (jump (.restoreParam left m))) rfl (by cases m <;> decide) R.store
  have hValue : R.store (parameter m) = unary p := by cases m <;> rfl
  have hWords : ((R.store (parameter m)).flatMap fun _ => paramWrites) =
      (List.replicate p paramWrites).flatten := by simp [hValue, unary, List.flatMap_replicate]
  rw [hWords, hValue, unary_length, stepAux_write, stepAux_jump] at h
  have hStore : deposit (List.replicate p paramWrites).flatten
      (Function.update R.store (parameter m) []) = R₁.store := by
    funext k
    rw [deposit_replicate_apply]
    cases m <;> cases k <;> simp [R₁, p, setParam, paramValue, Registers.store, paramWrites,
      parameter, unary, hZero]
  rw [hStore] at h
  have hTerm : deposit (wireTerminator m) R₁.store = R₂.store := by
    have hRev : r = false :: ((if extraOne m then [true] else []) ++ (unary p ++ R.rev)) := by
      dsimp only [r]
      rw [Nat.add_comm p, encNat_reverse, unary_append]
      cases m <;> rfl
    funext k
    rw [deposit_apply]
    cases m <;> cases k <;> simp [R₁, R₂, Registers.store, wireTerminator, extraOne, hRev]
  rw [hTerm] at h
  have hRestore := transferExecution program Stack.common (parameter m) (.restoreParam left m)
    (jump (.wireDone left)) rfl (by cases m <;> decide) R₂.store
  rw [stepAux_jump] at hRestore
  have hOut : Function.update (Function.update R₂.store .common []) (parameter m)
      ((R₂.store .common).reverse ++ R₂.store (parameter m)) = {R with rev := r}.store := by
    funext k
    cases m <;> cases k <;> simp [R₂, R₁, p, setParam, paramValue, Registers.store, parameter,
      unary, hZero]
  rw [hOut] at hRestore
  simpa [R₂, R₁, Registers.store, unary_length, two_mul, p, r] using thenRun h hRestore

private theorem reverse_prefix (a b : ℕ) (rev : Str) :
    (encNat a).reverse ++ (unary b ++ rev) = (encNat (a + b)).reverse ++ rev := by
  simp only [encNat_reverse, unary_append, List.cons_append, List.append_assoc]

private def translateRun (left : Fin 3) (R : Registers) (j : ℕ) :
    Run (cfg (.pair left) {R with wire := j, common := 0}.store)
      (cfg (.wireDone left)
        { R with
          wire := 0
          common := 0
          rev := (encNat (place R.width R.target R.cutoff j)).reverse ++ R.rev }.store)
      (8 * (R.width + R.target + R.cutoff + j + 1)) := by
  have hPair := pairRun left {R with common := 0} j R.cutoff
  by_cases hBelow : j < R.cutoff
  · have hMin : min j R.cutoff = j := Nat.min_eq_left (Nat.le_of_lt hBelow)
    have hWire : j - R.cutoff = 0 := by omega
    let rem := R.cutoff - j - 1
    have hRem : R.cutoff - j = rem + 1 := by dsimp [rem]; omega
    rw [hMin, hWire, hRem, Nat.zero_add] at hPair
    have hChoose := chooseBelowRun left {R with wire := 0, common := j} rem
    let S := {R with wire := 0, common := j, cutoff := rem + 1}
    have hRestore := restoreCutRun left .below S
    have hCut : j + (rem + 1) = R.cutoff := by omega
    let T := {R with wire := 0, common := 0, rev := unary j ++ R.rev}
    have hRestore' : Run (cfg (.restoreCut left .below) S.store)
        (cfg (.copyParam left .below) T.store) (j + 1) := by
      simpa [S, T, restoreCutResult, afterCut, extraOne, hCut] using hRestore
    have h := thenRun (thenRun (thenRun hPair hChoose) hRestore')
      (copyParamRun left .below T rfl)
    simp only [T, paramValue, extraOne, Bool.toNat_true, reverse_prefix] at h
    rw [place, if_pos hBelow]
    exact weaken h (by omega)
  · have hMin : min j R.cutoff = R.cutoff := Nat.min_eq_right (by omega)
    have hCut : R.cutoff - j = 0 := by omega
    rw [hMin, hCut, Nat.zero_add] at hPair
    by_cases hData : j = R.cutoff
    · have hWire : j - R.cutoff = 0 := by omega
      rw [hWire] at hPair
      let S := {R with wire := 0, common := R.cutoff, cutoff := 0}
      let T := {R with wire := 0, common := 0}
      have hChoose := chooseEmptyRun left {R with common := R.cutoff} 0
      have hRestore := restoreCutRun left .data S
      have hRestore' : Run (cfg (.restoreCut left .data) S.store)
          (cfg (.copyParam left .data) T.store) (R.cutoff + 1) := by
        simpa [S, T, restoreCutResult, afterCut, extraOne] using hRestore
      have h := thenRun (thenRun (thenRun hPair hChoose) hRestore')
        (copyParamRun left .data T rfl)
      simp only [T, paramValue, extraOne, Bool.toNat_false, Nat.add_zero] at h
      rw [place, if_neg hBelow, if_pos hData]
      exact weaken h (by omega)
    · by_cases hPhase : j = R.cutoff + 1
      · have hWire : j - R.cutoff = 1 := by omega
        rw [hWire] at hPair
        let S := {R with wire := 0, common := R.cutoff, cutoff := 0}
        let T := {R with wire := 0, common := 0}
        have hChoose := chooseEmptyRun left {R with common := R.cutoff} 1
        have hRestore := restoreCutRun left .phase S
        have hRestore' : Run (cfg (.restoreCut left .phase) S.store)
            (cfg (.copyParam left .phase) T.store) (R.cutoff + 1) := by
          simpa [S, T, restoreCutResult, afterCut, extraOne] using hRestore
        have h := thenRun (thenRun (thenRun hPair hChoose) hRestore')
          (copyParamRun left .phase T rfl)
        simp only [T, paramValue, extraOne, Bool.toNat_false, Nat.add_zero] at h
        rw [place, if_neg hBelow, if_neg hData, if_pos hPhase]
        exact weaken h (by omega)
      · let rem := j - R.cutoff - 2
        have hWire : j - R.cutoff = rem + 2 := by dsimp [rem]; omega
        rw [hWire] at hPair
        let S := {R with wire := rem, common := R.cutoff, cutoff := 0}
        let T := {R with wire := rem, common := 0, rev := unary R.cutoff ++ R.rev}
        let U := {R with wire := 0, common := 0, rev := unary rem ++ (unary R.cutoff ++ R.rev)}
        have hChoose := chooseEmptyRun left {R with common := R.cutoff} (rem + 2)
        have hRestore := restoreCutRun left .above S
        have hRestore' : Run (cfg (.restoreCut left .above) S.store)
            (cfg (.extraWire left) T.store) (R.cutoff + 1) := by
          simpa only [S, T, restoreCutResult, afterCut, extraOne, ↓reduceIte, Nat.add_zero] using hRestore
        have h := thenRun (thenRun (thenRun (thenRun hPair hChoose) hRestore') (dumpExtraRun left T))
          (copyParamRun left .above U rfl)
        have hRem : R.width + 1 + rem + R.cutoff = R.width + 1 + (j - 2) := by dsimp [rem]; omega
        simp only [T, U, paramValue, extraOne, Bool.toNat_true, reverse_prefix, hRem] at h
        rw [place, if_neg hBelow, if_neg hData, if_neg hPhase]
        have hLt : rem ≤ j := by dsimp [rem]; omega
        exact weaken h (by omega)

private def readWireRun (left : Fin 3) (R : Registers) (j : ℕ) (hZero : R.wire = 0) :
    Run (cfg (.readWire left) {R with inp := encNat j ++ R.inp}.store)
      (cfg (.pair left) {R with wire := j}.store) (j + 1) := by
  let S := {R with inp := encNat j ++ R.inp}
  have h := scanUnaryExecution program Stack.input [(Stack.wire, true)] (.readWire left)
    (jump (.pair left)) rfl (by simp) S.store j R.inp (by simp [S, Registers.store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate j [(Stack.wire, true)]).flatten
      (Function.update S.store .input R.inp) = {R with wire := j}.store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, Registers.store, unary, hZero]
  rwa [hStore] at h

private def readWidthRun (R : Registers) (n : ℕ) (hZero : R.width = 0) :
    Run (cfg .readWidth {R with inp := encNat n ++ R.inp}.store)
      (cfg .readBits {R with width := n}.store) (n + 1) := by
  let S := {R with inp := encNat n ++ R.inp}
  have h := scanUnaryExecution program Stack.input [(Stack.width, true)] .readWidth
    (jump .readBits) rfl (by simp) S.store n R.inp (by simp [S, Registers.store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate n [(Stack.width, true)]).flatten
      (Function.update S.store .input R.inp) = {R with width := n}.store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, Registers.store, unary, hZero]
  rwa [hStore] at h

private def readTargetRun (R : Registers) (i : ℕ) (hZero : R.target = 0) :
    Run (cfg .readTarget {R with inp := encNat i ++ R.inp}.store)
      (cfg .scan {R with target := i}.store) (i + 1) := by
  let S := {R with inp := encNat i ++ R.inp}
  have h := scanUnaryExecution program Stack.input [(Stack.target, true)] .readTarget
    (jump .scan) rfl (by simp) S.store i R.inp (by simp [S, Registers.store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate i [(Stack.target, true)]).flatten
      (Function.update S.store .input R.inp) = {R with target := i}.store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, Registers.store, unary, hZero]
  rwa [hStore] at h

private theorem flatten_unary (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm, unary_append]

private def readBitsRun (R : Registers) (bits : ℕ) (hZero : R.cutoff = 0) :
    Run (cfg .readBits {R with inp := encNat bits ++ R.inp}.store)
      (cfg .readTarget {R with cutoff := cut bits}.store) (bits + 1) := by
  let S := {R with inp := encNat bits ++ R.inp}
  let letters := List.replicate 3 (Stack.cutoff, true)
  let terminator := List.replicate 6 (Stack.cutoff, true)
  have h := scanUnaryExecution program Stack.input letters .readBits
    (write terminator (jump .readTarget)) rfl (by simp [letters]) S.store bits R.inp
    (by simp [S, Registers.store, encNat])
  rw [stepAux_write, stepAux_jump] at h
  have hStore : deposit (List.replicate bits letters).flatten
      (Function.update S.store .input R.inp) = {R with cutoff := 3 * bits}.store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, Registers.store, hZero, letters]
    exact flatten_unary 3 bits
  have hTerm : deposit terminator {R with cutoff := 3 * bits}.store =
      {R with cutoff := cut bits}.store := by
    funext k
    rw [deposit_apply]
    cases k <;> simp [terminator, Registers.store]
    change unary 6 ++ unary (3 * bits) = unary (cut bits)
    rw [← unary_append]
    congr 1
    unfold cut
    omega
  rwa [hStore, hTerm] at h

private def live (n bits i : ℕ) (inp rev : Str) : Registers :=
  ⟨inp, n, i, cut bits, 0, 0, rev, []⟩

private def fieldTime (cap : ℕ) : ℕ := 160 * (cap + 1)

private def runField {n bits cap : ℕ} (i : Fin n) (left : Fin 3) (j : Fin (width bits))
    (inp rev : Str) (hN : n ≤ cap) (hB : bits ≤ cap) :
    Run (cfg (.readWire left) (live n bits i.val (encNat j.val ++ inp) rev).store)
      (cfg (afterWire left) (live n bits i.val inp
        ((encNat (placement bits i j).val).reverse ++ rev)).store) (fieldTime cap) := by
  let R := live n bits i.val inp rev
  let T := live n bits i.val inp ((encNat (placement bits i j).val).reverse ++ rev)
  have hRead := readWireRun left R j.val rfl
  have hMap := translateRun left R j.val
  have hPlace : place R.width R.target R.cutoff j.val = (placement bits i j).val :=
    wireIndex_eq_placement bits i j
  rw [hPlace] at hMap
  have hJump : Run (cfg (.wireDone left) T.store) (cfg (afterWire left) T.store) 1 := by
    apply oneStep
    rfl
  have h := thenRun (thenRun hRead hMap) hJump
  apply weaken h
  have hI := i.isLt
  have hJ := j.isLt
  unfold fieldTime
  simp only [R, live]
  unfold cut width at *
  omega

private def tagRun (n bits i : ℕ) (tag : Bool) (inp rev : Str) :
    Run (cfg .scan (live n bits i (tag :: inp) rev).store)
      (cfg (.readWire (if tag then 2 else 0)) (live n bits i inp (tag :: rev)).store) 1 := by
  apply oneStep
  change some (stepAux (program .scan) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write [(Stack.reversed, tag)] (jump (Label.readWire (if tag then 2 else 0))))
    (some tag) (Function.update (live n bits i (tag :: inp) rev).store .input inp)) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def gateTime (cap : ℕ) : ℕ := 500 * (cap + 1)

private def runGate {n bits cap : ℕ} (i : Fin n) (g : RealInstr (width bits))
    (inp rev : Str) (hN : n ≤ cap) (hB : bits ≤ cap) :
    Run (cfg .scan (live n bits i.val (PhysicalEmitter.encodeGate g ++ inp) rev).store)
      (cfg .scan (live n bits i.val inp
        ((PhysicalEmitter.encodeGate (g.embed (placement bits i))).reverse ++ rev)).store)
      (gateTime cap) := by
  have hAfter : afterWire (0 : Fin 3) = .scan := by decide
  cases g with
  | h j =>
    have hTag := tagRun n bits i.val false (encNat j.val ++ inp) rev
    have hField := runField i 0 j inp (false :: rev) hN hB
    have h := thenRun hTag hField
    have hb : 1 + fieldTime cap ≤ gateTime cap := by unfold fieldTime gateTime; omega
    simpa only [hAfter, PhysicalEmitter.encodeGate, RealInstr.embed, List.cons_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using weaken h hb
  | ccz j k l =>
    let a := (encNat (placement bits i j).val).reverse
    let b := (encNat (placement bits i k).val).reverse
    let c := (encNat (placement bits i l).val).reverse
    have hTag := tagRun n bits i.val true
      (encNat j.val ++ (encNat k.val ++ (encNat l.val ++ inp))) rev
    have hFirst := runField i 2 j (encNat k.val ++ (encNat l.val ++ inp)) (true :: rev) hN hB
    have hSecond := runField i 1 k (encNat l.val ++ inp) (a ++ true :: rev) hN hB
    have hLast := runField i 0 l inp (b ++ (a ++ true :: rev)) hN hB
    have h := thenRun (thenRun (thenRun hTag hFirst) hSecond) hLast
    have hb : 1 + fieldTime cap + fieldTime cap + fieldTime cap ≤ gateTime cap := by
      unfold fieldTime gateTime
      omega
    simpa only [hAfter, PhysicalEmitter.encodeGate, RealInstr.embed, a, b, c, List.cons_append,
      List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append,
      List.nil_append] using weaken h hb

private def runWord {n bits cap : ℕ} (i : Fin n) (word : List (RealInstr (width bits)))
    (rev : Str) (hN : n ≤ cap) (hB : bits ≤ cap) :
    Run (cfg .scan (live n bits i.val (PhysicalEmitter.encodeWord word) rev).store)
      (cfg .scan (live n bits i.val []
        ((PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i)))).reverse ++ rev)).store)
      (word.length * gateTime cap) := by
  induction word generalizing rev with
  | nil =>
    simp only [PhysicalEmitter.encodeWord, List.flatMap_nil, List.map_nil, List.reverse_nil,
      List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have hGate := runGate i g (PhysicalEmitter.encodeWord gs) rev hN hB
    have hRest := ih ((PhysicalEmitter.encodeGate (g.embed (placement bits i))).reverse ++ rev)
    have h := thenRun hGate hRest
    simp only [PhysicalEmitter.encodeWord, List.map_cons, List.flatMap_cons, List.reverse_append,
      List.append_assoc, List.length_cons, Nat.add_mul, Nat.one_mul]
    rwa [Nat.add_comm (gs.length * gateTime cap)]

private def blank (inp : Str) : Registers := ⟨inp, 0, 0, 0, 0, 0, [], []⟩

private def initial (inp : Str) : Config := cfg .readWidth (blank inp).store

private def final (output : Str) : Config := ⟨none, none, {(blank []) with out := output}.store⟩

/-- Serialize the original width, ticket precision, and target wire before the H/CCZ word. -/
def request (n bits i : ℕ) (inp : Str) : Str :=
  encNat n ++ (encNat bits ++ (encNat i ++ inp))

private def headerRun (n bits i : ℕ) (inp : Str) :
    Run (initial (request n bits i inp)) (cfg .scan (live n bits i inp []).store)
      (n + 1 + (bits + 1) + (i + 1)) := by
  let R := blank (encNat bits ++ (encNat i ++ inp))
  let S := {(blank (encNat i ++ inp)) with width := n}
  let T := {(blank inp) with width := n, cutoff := cut bits}
  exact thenRun (thenRun (readWidthRun R n rfl) (readBitsRun S bits rfl))
    (readTargetRun T i rfl)

private def finishRun (n bits i : ℕ) (rev : Str) :
    Run (cfg .scan (live n bits i [] rev).store) (final rev.reverse)
      (1 + (n + 1) + (i + 1) + (cut bits + 1) + (rev.length + 1)) := by
  let R := live n bits i [] rev
  let S := {R with width := 0}
  let T := {S with target := 0}
  let U := {T with cutoff := 0}
  have hStart : Run (cfg .scan R.store) (cfg .clearWidth R.store) 1 := by
    apply oneStep
    change some (stepAux (program .scan) none _) = _
    rw [program, stepAux_onPop]
    rfl
  have hWidth := discardExecution program Stack.width .clearWidth (jump .clearTarget) rfl R.store
  have hTarget := discardExecution program Stack.target .clearTarget (jump .clearCut) rfl S.store
  have hCut := discardExecution program Stack.cutoff .clearCut (jump .finish) rfl T.store
  have hFinish := transferExecution program Stack.reversed .output .finish .halt rfl (by decide) U.store
  have hWidthStore : Function.update R.store .width [] = S.store := by funext k; cases k <;> rfl
  have hTargetStore : Function.update S.store .target [] = T.store := by funext k; cases k <;> rfl
  have hCutStore : Function.update T.store .cutoff [] = U.store := by funext k; cases k <;> rfl
  have hEnd : Function.update (Function.update U.store .reversed []) Stack.output
      ((U.store .reversed).reverse ++ U.store .output) =
      {(blank []) with out := rev.reverse}.store := by
    funext k
    cases k <;> simp [U, T, S, R, live, blank, Registers.store]
  rw [hWidthStore, stepAux_jump] at hWidth
  rw [hTargetStore, stepAux_jump] at hTarget
  rw [hCutStore, stepAux_jump] at hCut
  rw [hEnd] at hFinish
  simpa [R, S, T, U, live, final, Registers.store, unary_length] using
    thenRun (thenRun (thenRun (thenRun hStart hWidth) hTarget) hCut) hFinish

private theorem word_size {n : ℕ} (word : List (RealInstr n)) :
    word.length ≤ (PhysicalEmitter.encodeWord word).length := by
  induction word with
  | nil => simp
  | cons g gs ih =>
    have hPos : 1 ≤ (PhysicalEmitter.encodeGate g).length := by
      cases g <;> simp [PhysicalEmitter.encodeGate]
    change gs.length + 1 ≤ (PhysicalEmitter.encodeGate g ++ PhysicalEmitter.encodeWord gs).length
    rw [List.length_append]
    omega

private theorem output_size {n bits cap : ℕ} (word : List (RealInstr (ambientWidth n bits)))
    (hN : n ≤ cap) (hB : bits ≤ cap) :
    (PhysicalEmitter.encodeWord word).length ≤ word.length * (40 * (cap + 1)) := by
  have hWire (j : Fin (ambientWidth n bits)) : (encNat j.val).length ≤ 4 * cap + 9 := by
    have hj := j.isLt
    unfold ambientWidth at hj
    simp [encNat]
    omega
  have hGate (g : RealInstr (ambientWidth n bits)) :
      (PhysicalEmitter.encodeGate g).length ≤ 40 * (cap + 1) := by
    cases g with
    | h j =>
      have := hWire j
      simp [PhysicalEmitter.encodeGate]
      omega
    | ccz i j k =>
      have := hWire i
      have := hWire j
      have := hWire k
      simp [PhysicalEmitter.encodeGate]
      omega
  induction word with
  | nil => simp [PhysicalEmitter.encodeWord]
  | cons g gs ih =>
    have := hGate g
    simp only [PhysicalEmitter.encodeWord, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul] at *
    omega

private def compilerRun {n bits : ℕ} (i : Fin n) (word : List (RealInstr (width bits))) :
    let inp := request n bits i.val (PhysicalEmitter.encodeWord word)
    let out := PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i)))
    Run (initial inp) (final out) (600 * (inp.length + 1) ^ 2) := by
  let inp := request n bits i.val (PhysicalEmitter.encodeWord word)
  let out := PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i)))
  let cap := inp.length
  have hCap : cap = n + 1 + (bits + 1 + (i.val + 1 + (PhysicalEmitter.encodeWord word).length)) := by
    simp [cap, inp, request, encNat]
    omega
  have hN : n ≤ cap := by omega
  have hB : bits ≤ cap := by omega
  have hLen : word.length ≤ cap := by have := word_size word; omega
  have hHeader := headerRun n bits i.val (PhysicalEmitter.encodeWord word)
  have hWord := runWord i word [] hN hB
  rw [List.append_nil] at hWord
  have hRun := thenRun (thenRun hHeader hWord) (finishRun n bits i.val out.reverse)
  rw [List.reverse_reverse, List.length_reverse] at hRun
  have hOut := output_size (word.map (RealInstr.embed (placement bits i))) hN hB
  rw [List.length_map] at hOut
  have hTime := Nat.mul_le_mul_right (gateTime cap) hLen
  have hOut' := hOut.trans (Nat.mul_le_mul_right _ hLen)
  change Run (initial inp) (final out) (600 * (cap + 1) ^ 2)
  apply weaken hRun
  unfold gateTime at *
  unfold cut
  have hI := i.isLt
  nlinarith

/-- The finite-stack machine copies the dynamic width metadata and relocates each operand. -/
def machine : FinTM2 where
  K := Stack
  Γ _ := Bool
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .readWidth
  σ := Option Bool
  initialState := none
  m := program

private theorem clockRun {a b : Config} {cap : ℕ} (h : Run a b cap)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step program))^[t + 1] (some a) = some b := by
  have hPos : h.steps ≠ 0 := by
    intro ht
    have e := h.evals_in_steps
    rw [ht] at e
    have hab : a = b := Option.some.inj e
    simp [hab, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  have e := h.evals_in_steps
  rw [ht] at e
  exact ⟨t, by have := h.steps_le_m; omega, e⟩

/-- A single polynomial-time program relocates words for all widths, precisions,
and target indices in the real compiler. -/
theorem relocateWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n bits : ℕ) (i : Fin n) (word : List (RealInstr (width bits))),
        f (request n bits i.val (PhysicalEmitter.encodeWord word)) =
          PhysicalEmitter.encodeWord (word.map (RealInstr.embed (placement bits i))) := by
  let I := (n : ℕ) × (bits : ℕ) × Fin n × List (RealInstr (width bits))
  let inp (p : I) := request p.1 p.2.1 p.2.2.1.val (PhysicalEmitter.encodeWord p.2.2.2)
  let out (p : I) := PhysicalEmitter.encodeWord (p.2.2.2.map (RealInstr.embed (placement p.2.1 p.2.2.1)))
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 600) ^ 3, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 600 * (L + 1) ^ 2 ≤ (L + 600) ^ 3 := by
      rw [pow_succ' (L + 600) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have h := compilerRun p.2.2.1 p.2.2.2
    obtain ⟨t, ht, hr⟩ := clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .readWidth
    600 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) = (blank (inp p)).store := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n bits i word => hs ⟨n, bits, i, word⟩⟩

end QSampVerif.DynamicWirePlacement
