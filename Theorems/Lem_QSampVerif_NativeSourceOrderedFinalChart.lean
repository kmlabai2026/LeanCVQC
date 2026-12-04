import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMeasurement
open scoped Matrix

/-- On the full raw path the last original call receives the exact
protected previous record and incoming live ket. -/
theorem NativeSourceRecordedStage.outputs_last {m tape : ℕ} (before : List (NativeSourceRecordedStage m tape))
    (last : NativeSourceRecordedStage m tape) (path : Path (before++[last])) (a : Qubits tape) (ψ : QState m) :
    ∃ (b : Qubits tape) (r : last.Report) (φ : QState m),
      outputs (before++[last]) path a ψ = (last.next b r,last.state b r φ) := by
  induction before generalizing a ψ with
  | nil =>
    change last.Report × Unit at path
    exact ⟨a,path.1,ψ,rfl⟩
  | cons s before ih =>
    change s.Report × Path (before++[last]) at path
    exact ih path.2 (s.next a path.1) (s.state a path.1 ψ)

/-- The complete native ordered tape preserves the entire current
live chart on every actual raw path. The final circuit may trace out
its spectators only when applying the original terminal prover effect. -/
theorem nativeSourceOrderedCalls_final_chart {N m tape : ℕ} (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (a : Qubits tape) (ψ : QState (live 0)) :
    let ss := List.ofFn fun i => (T i).placed (chart (i.val+1)) (slot i)
    ∀ path : NativeSourceRecordedStage.Path ss,
      ∃ φ : QState (live N), (NativeSourceRecordedStage.outputs ss path a (Steane.onRegister (chart 0) ψ)).2 =
        Steane.onRegister (chart N) φ := by
  cases N with
  | zero =>
    intro ss path
    exact ⟨ψ,rfl⟩
  | succ N =>
    intro ss path
    let step (i : Fin (N+1)) := (T i).placed (chart (i.val+1)) (slot i)
    let s := step (Fin.last N)
    let before := List.ofFn (fun i : Fin N => step i.castSucc)
    have hList : ss = before++[s] := List.ofFn_succ_last
    have hPath : ∀ p : NativeSourceRecordedStage.Path (before++[s]),
        ∃ φ : QState (live (N+1)),
          (NativeSourceRecordedStage.outputs (before++[s]) p a (Steane.onRegister (chart 0) ψ)).2 = Steane.onRegister (chart (N+1)) φ := by
      intro p
      obtain ⟨b,r,χ,h⟩ := NativeSourceRecordedStage.outputs_last before s p a (Steane.onRegister (chart 0) ψ)
      exact ⟨_,congrArg Prod.snd h⟩
    revert path
    rw [hList]
    exact hPath

/-- When the terminal continuation addresses the original prover
subset, embedding the full retained chart adds zero spectators only. -/
theorem nativeSourceOrderedFinalChart_marginal {n live m : ℕ} (core : Fin n ↪ Fin live)
    (chart : Fin live ↪ Fin m) (φ : QState live) :
    referenceMarginal (core.trans chart) (Matrix.vecMulVec (Steane.onRegister chart φ) (star (Steane.onRegister chart φ))) =
      referenceMarginal core (Matrix.vecMulVec φ (star φ)) := by
  rw [← referenceMarginal_trans,referenceMarginal_onRegister_vecMulVec]

/-- A copied raw row is a fixed computational-basis spectator on
each measured branch, including on unnormalized off-diagonal dyads. -/
theorem referenceMarginal_withPacket_vecMulVec {n tape : ℕ} (ψ φ : QState n) (a : Qubits tape) :
    referenceMarginal (coreWire n tape) (Matrix.vecMulVec (withPacket ψ a) (star (withPacket φ a))) =
      Matrix.vecMulVec ψ (star φ) := by
  let e := coreWire n tape
  let split := wireSubsetBasisEquiv e
  let Other := {j : Fin (n+tape) // j ∉ Set.range e}
  have hRight (j : Other) : n ≤ j.val.val := by
    by_contra! h
    exact j.property ⟨⟨j.val.val,h⟩,Fin.ext rfl⟩
  let off (j : Other) : Fin tape := ⟨j.val.val-n,by have he := hRight j; have hl := j.val.isLt; omega⟩
  have hPort (j : Other) : packetWire n tape (off j) = j.val := by
    apply Fin.ext
    change n+(j.val.val-n) = j.val.val
    exact Nat.add_sub_of_le (hRight j)
  have hNoCore (i : Fin tape) : packetWire n tape i ∉ Set.range e := by
    rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change j.val = n+i.val at h
    omega
  let fixed (j : Other) := a (off j)
  have hRow (u : Qubits n) (s : Other → Bool) (χ : QState n) :
      withPacket χ a (split.symm (u,s)) = if s = fixed then χ u else 0 := by
    let x := split.symm (u,s)
    have hSplit : split x = (u,s) := split.apply_symm_apply _
    have hData : x ∘ e = u := congrArg Prod.fst hSplit
    have hOff : (fun j : Other => x j.val) = s := congrArg Prod.snd hSplit
    have hKey : x ∘ packetWire n tape = a ↔ s = fixed := by
      constructor
      · intro h
        funext j
        change s j = a (off j)
        exact (congrFun hOff j).symm.trans ((congrArg x (hPort j)).symm.trans (congrFun h (off j)))
      · intro h
        funext i
        let j : Other := ⟨packetWire n tape i,hNoCore i⟩
        have hi : off j = i := by
          apply Fin.ext
          change n+i.val-n = i.val
          omega
        change x j.val = a i
        exact (congrFun hOff j).trans ((congrFun h j).trans (congrArg a hi))
    change (if x ∘ packetWire n tape = a then χ (x ∘ e) else 0) = _
    rw [hData]
    simp only [hKey]
  ext u v
  change (∑ s : Other → Bool, withPacket ψ a (split.symm (u,s)) * star (withPacket φ a (split.symm (v,s)))) =
    ψ u * star (φ v)
  simp only [hRow]
  rw [Finset.sum_eq_single fixed]
  · simp
  · intro s _ hs
    simp only [if_neg hs,zero_mul]
  · simp

/-- The terminal effect sees the exact original prover marginal of
every complete physical path, after tracing out both retained work
and its protected raw tape. -/
theorem nativeSourceOrderedCalls_final_marginal {N m tape n : ℕ} (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (core : Fin n ↪ Fin (live N)) (a : Qubits tape) (ψ : QState (live 0)) :
    let ss := List.ofFn fun i => (T i).placed (chart (i.val+1)) (slot i)
    ∀ path : NativeSourceRecordedStage.Path ss,
      let out := NativeSourceRecordedStage.outputs ss path a (Steane.onRegister (chart 0) ψ)
      let φ (x : Qubits (live N)) := out.2 (Steane.replaceBits (chart N) (fun _ => false) x)
      let original := withPacket out.2 out.1
      referenceMarginal ((core.trans (chart N)).trans (coreWire m tape)) (Matrix.vecMulVec original (star original)) =
        referenceMarginal core (Matrix.vecMulVec φ (star φ)) := by
  intro ss path out φ original
  obtain ⟨χ,hChart⟩ := nativeSourceOrderedCalls_final_chart live width T chart slot a ψ path
  change out.2 = Steane.onRegister (chart N) χ at hChart
  have hRead : φ = χ := by
    funext x
    change out.2 (Steane.replaceBits (chart N) (fun _ => false) x) = χ x
    rw [hChart]
    have hBlank : Steane.outsideZero (chart N) (Steane.replaceBits (chart N) (fun _ => false) x) :=
      fun j hj => Steane.replaceBits_outside _ _ _ j hj
    rw [Steane.onRegister,if_pos hBlank]
    exact congrArg χ (funext (Steane.replaceBits_inside (chart N) (fun _ => false) x))
  dsimp only [original]
  rw [hRead,← referenceMarginal_trans,referenceMarginal_withPacket_vecMulVec,hChart,
    nativeSourceOrderedFinalChart_marginal]

end QSampVerif.HNTest.NativeLabel
