import Theorems.Lem_QSampVerif_NativeSourceRealWindowReplay
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- Each refined path carries its actual unnormalized state and the
public records that select every subsequent operation. -/
abbrev NativeSourceKetHistory (n k : ℕ) :=
  (List NativeSourcePublicRecord × QState (nativeSourceWidth n k)) →₀ ℝ

/-- Sum the exact outer products of the recorded native paths. -/
noncomputable def nativeSourceKetDensity (n k : ℕ) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourcePublicState n k :=
  Finsupp.linearCombination ℝ fun r => Finsupp.single r.1 (Matrix.vecMulVec r.2 (star r.2))

/-- Replay both raw responses of a literal test or surplus attempt. -/
noncomputable def nativeUnretainedKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n k :=
  Finsupp.linearCombination ℝ fun p => ∑ r : NativeUnretainedAttemptRecord S κ L first next,
    let A := request p.1
    let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) p.2 r.1
    let ψ' := response (some next) A.secondMessage ψ (show Outcome (some next) from r.2)
    Finsupp.single (p.1 ++ [nativeUnretainedPublicRecord S κ L first next decode A r],ψ') 1

/-- On the real retained path the native extraction/reentry pair gives
the literal second response on the original prover coordinates. -/
noncomputable def nativeRetainedKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (axes : List NativeSourcePublicRecord → SourceAxisRequest)
    (decode : RSPFirstDecoder) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r : SourceRecord S κ L first, ∑ a : Qubits next.outW.length,
    let q := preparationQuestion 9 (axes p.1)
    let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) p.2 r
    let ψ' := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
      (response (some next) [] ψ (show Outcome (some next) from a))
    let packet := nativeSourceOriginalPacket S κ L first q r
    let label := preparationBits (oldSourceLabel S κ L first (axes p.1) decode r)
    Finsupp.single (p.1 ++ [(packet.1,tup [packet.2,List.ofFn a],label)],ψ') 1

theorem nativeSourceKetDensity_unretained {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n k (nativeUnretainedKetStep k S κ L first next decode request x) =
      nativeUnretainedPublicTransform k S κ L first next decode request (nativeSourceKetDensity n k x) := by
  unfold nativeUnretainedKetStep nativeSourceKetDensity
  rw [Finsupp.linearCombination_linearCombination]
  have hStep (p : List NativeSourcePublicRecord × QState (nativeSourceWidth n k)) :
      (Finsupp.linearCombination ℝ (fun r : List NativeSourcePublicRecord × QState (nativeSourceWidth n k) =>
        Finsupp.single r.1 (Matrix.vecMulVec r.2 (star r.2))))
        (∑ r : NativeUnretainedAttemptRecord S κ L first next,
          let A := request p.1
          let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
            (A.first.fixedCode (Question.frameWidth 9)) p.2 r.1
          let ψ' := response (some next) A.secondMessage ψ (show Outcome (some next) from r.2)
          Finsupp.single (p.1 ++ [nativeUnretainedPublicRecord S κ L first next decode A r],ψ') 1) =
        nativeUnretainedPublicTransform k S κ L first next decode request
          (Finsupp.single p.1 (Matrix.vecMulVec p.2 (star p.2))) := by
    rw [nativeSourceRealWindow_unretained]
    simp only [map_sum,Finsupp.linearCombination_single,one_smul]
  simp only [hStep,Finsupp.linearCombination_apply]
  simp only [Finsupp.sum,map_sum,map_smul]

theorem nativeSourceKetDensity_retained {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeRetainedKetStep k S κ L (first k) (next k) (axes k) decode x) =
      nativeRetainedSecondTransform k (next k) (anchor k)
        (nativeSourcePublicTransform S κ L first next (nativeWindowChoice reference decode anchor axes) k (nativeSourceKetDensity n k x)) := by
  let target := nativeSourceKetDensity n (k+1)
  let step := nativeRetainedKetStep k S κ L (first k) (next k) (axes k) decode
  let post := (nativeRetainedSecondTransform k (next k) (anchor k)).comp
    (nativeSourcePublicTransform S κ L first next (nativeWindowChoice reference decode anchor axes) k)
  change target (step x) = post (nativeSourceKetDensity n k x)
  unfold step nativeRetainedKetStep
  rw [show target = Finsupp.linearCombination ℝ (fun r => Finsupp.single r.1 (Matrix.vecMulVec r.2 (star r.2))) from rfl,
    Finsupp.linearCombination_linearCombination]
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | single p c =>
    simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    congr 1
    rw [LinearMap.comp_apply,nativeSourceRealWindow_step]
    simp only [map_sum,Finsupp.linearCombination_single,one_smul]

private theorem nativeSourceKetDensity_window {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : ℕ → RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (window : List ℕ)
    (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n k (nativeAttemptWindow (fun i =>
      nativeUnretainedKetStep k S κ L (first i) (next i) decode (request i)) window x) =
      nativeAttemptWindow (fun i =>
        nativeUnretainedPublicTransform k S κ L (first i) (next i) decode (request i))
        window (nativeSourceKetDensity n k x) := by
  simp only [nativeAttemptWindow_apply]
  induction window generalizing x with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons,ih,nativeSourceKetDensity_unretained]

/-- Replay the original finite source prefix, including every literal
test and surplus attempt before, between, and after the retained calls. -/
noncomputable def nativeSourceRealWindowPaths (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (ψ : QState P.n) :
    NativeSourceKetHistory P.n windows.before.length :=
  let fixed k i := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let start : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  nativeAttemptWindow (fixed windows.before.length) windows.after
    (dependentChronologicalApply (NativeSourceKetHistory P.n) start windows.before.length
      (fun i => (nativeRetainedKetStep i.val S κ L (first i.val) (next i.val) (axes i.val) decode).comp
        (nativeAttemptWindow (fixed i.val) (windows.before.get i).1)))

private theorem dependentChronologicalApply_map {V W : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (F : ∀ i, V i →ₗ[ℝ] W i) (initial : V 0) (k : ℕ)
    (K : ∀ i : Fin k, V i.val →ₗ[ℝ] V (i.val+1))
    (L : ∀ i : Fin k, W i.val →ₗ[ℝ] W (i.val+1))
    (h : ∀ i x, F (i.val+1) (K i x) = L i (F i.val x)) :
    F k (dependentChronologicalApply V initial k K) =
      dependentChronologicalApply W (F 0 initial) k L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dependentChronologicalApply_succ,dependentChronologicalApply_succ]
    refine (h (Fin.last k) _).trans ?_
    exact congrArg (fun y => L (Fin.last k) y)
      (ih (fun i => K i.castSucc) (fun i => L i.castSucc) (fun i => h i.castSucc))

/-- The all-real source argument of the exact stopped expansion is the
density of the original native reply paths, with the real label and the
true public ciphertext recorded at their literal positions. -/
theorem nativeSourceRealWindowPaths_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (ψ : QState P.n) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    nativeSourceKetDensity P.n windows.before.length
      (nativeSourceRealWindowPaths P S κ L windows decode request axes ψ) =
    nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
      (fun i => nativeSourcePublicTransform S κ L first next choose i.val) := by
  intro first next choose
  let B := windows.before.length
  let constantKet k i := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let constantDensity k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let K (i : Fin B) := (nativeRetainedKetStep i.val S κ L (first i.val) (next i.val) (axes i.val) decode).comp
    (nativeAttemptWindow (constantKet i.val) (windows.before.get i).1)
  let D (i : Fin B) := ((nativeRetainedSecondTransform i.val (next i.val) (anchor i.val)).comp
    (nativeSourcePublicTransform S κ L first next choose i.val)).comp
      (nativeAttemptWindow (constantDensity i.val) (windows.before.get i).1)
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  have hInitial : nativeSourceKetDensity P.n 0 initial = Finsupp.single [] (Matrix.vecMulVec ψ (star ψ)) := by
    simp only [nativeSourceKetDensity,initial,Finsupp.linearCombination_single,one_smul]
  change nativeSourceKetDensity P.n B
      (nativeAttemptWindow (constantKet B) windows.after
        (dependentChronologicalApply (NativeSourceKetHistory P.n) initial B K)) =
    nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
      (fun i => nativeSourcePublicTransform S κ L first next choose i.val)
  have hWindow := nativeSourceKetDensity_window B S κ L
    (fun i => nativeOriginalSourceStep P B i false) (fun i => nativeOriginalSourceStep P B i true) decode request
    windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) initial B K)
  rw [hWindow]
  rw [nativeSourceOriginalWindows_apply P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request]
  change nativeAttemptWindow (constantDensity B) windows.after
      (nativeSourceKetDensity P.n B (dependentChronologicalApply (NativeSourceKetHistory P.n) initial B K)) =
    nativeAttemptWindow (constantDensity B) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n)
        (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) B D)
  apply congrArg (nativeAttemptWindow (constantDensity B) windows.after)
  rw [← hInitial]
  apply dependentChronologicalApply_map (nativeSourceKetDensity P.n) initial B K D
  intro i x
  simp only [K,D,LinearMap.comp_apply]
  rw [nativeSourceKetDensity_retained i.val S κ L first next anchor axes reference decode]
  rw [nativeSourceKetDensity_window]

end QSampVerif.HNTest.NativeLabel
