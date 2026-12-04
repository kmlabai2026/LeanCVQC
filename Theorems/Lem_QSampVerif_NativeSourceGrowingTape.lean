import Theorems.Lem_QSampVerif_NativeSourceGrowingCircuit
import Theorems.Lem_QSampVerif_NativeSourceGrowingCut

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Growing a live source chart preserves the original tape's ordered
addresses after the live region. A newly allocated chart never reuses
a previous secret key, raw reply or measured selection bit. -/
def sourceTapeChartPlacement {n m : ℕ} (e : Fin n ↪ Fin m) (tape : ℕ) : Fin (n+tape) ↪ Fin (m+tape) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((e.sumMap (Function.Embedding.refl (Fin tape))).trans finSumFinEquiv.toEmbedding)

theorem sourceTapeChartPlacement_data {n m tape : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) :
    sourceTapeChartPlacement e tape (coreWire n tape i) = coreWire m tape (e i) := by
  simp only [sourceTapeChartPlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem sourceTapeChartPlacement_history {n m tape : ℕ} (e : Fin n ↪ Fin m) (i : Fin tape) :
    sourceTapeChartPlacement e tape (packetWire n tape i) = packetWire m tape i := by
  simp only [sourceTapeChartPlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem sourceTapeChartPlacement_comp {n m p : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin p) (tape : ℕ) :
    (sourceTapeChartPlacement e tape).trans (sourceTapeChartPlacement f tape) =
      sourceTapeChartPlacement (e.trans f) tape := by
  apply Function.Embedding.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change sourceTapeChartPlacement f tape (sourceTapeChartPlacement e tape (coreWire n tape j)) =
      sourceTapeChartPlacement (e.trans f) tape (coreWire n tape j)
    simp only [sourceTapeChartPlacement_data,Function.Embedding.trans_apply]
  · intro j
    change sourceTapeChartPlacement f tape (sourceTapeChartPlacement e tape (packetWire n tape j)) =
      sourceTapeChartPlacement (e.trans f) tape (packetWire n tape j)
    simp only [sourceTapeChartPlacement_history]

theorem sourceTapeChartPlacement_refl (n tape : ℕ) :
    sourceTapeChartPlacement (Function.Embedding.refl (Fin n)) tape = Function.Embedding.refl (Fin (n+tape)) := by
  apply Function.Embedding.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change sourceTapeChartPlacement (Function.Embedding.refl (Fin n)) tape (coreWire n tape j) = coreWire n tape j
    simp only [sourceTapeChartPlacement_data,Function.Embedding.refl_apply]
  · intro j
    change sourceTapeChartPlacement (Function.Embedding.refl (Fin n)) tape (packetWire n tape j) = packetWire n tape j
    exact sourceTapeChartPlacement_history _ _

/-- Chronological source calls may read and fill one private tape while
the quantum body gains a clean chart at each kept position. The
compiler realizes them in one physically fixed width. -/
def nativeSourceTapeCircuit (n tape : ℕ) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) → Layered (nativeSourceWidth n K+tape)
  | 0,_ => []
  | K+1,C =>
    let earlier : Layered (nativeSourceWidth n (K+1)+tape) :=
      Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n K)) tape)
        (nativeSourceTapeCircuit n tape K (fun j => C j.castSucc))
    let last : Layered (nativeSourceWidth n (K+1)+tape) := C (Fin.last K)
    earlier ++ last

noncomputable def nativeSourceTapeState (n tape : ℕ) (ψ : QState (n+tape)) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) → QState (nativeSourceWidth n K+tape)
  | 0,_ => ψ
  | K+1,C => runLayered (C (Fin.last K))
    (Steane.onRegister (sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n K)) tape)
      (nativeSourceTapeState n tape ψ K (fun j => C j.castSucc)))

/-- The permanently stored classical histories and arbitrary input body
are acted on in their original order. Future source work cells start at
zero and are introduced only when their physical stage runs. -/
theorem nativeSourceTapeCircuit_run (n tape K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) (ψ : QState (n+tape)) :
    runLayered (nativeSourceTapeCircuit n tape K C)
      (Steane.onRegister (sourceTapeChartPlacement (nativeSourceLiveCore n K) tape) ψ) =
      nativeSourceTapeState n tape ψ K C := by
  induction K with
  | zero =>
    simp only [nativeSourceTapeCircuit,nativeSourceLiveCore,sourceTapeChartPlacement_refl,nativeSourceTapeState]
    change Steane.onRegister (Function.Embedding.refl (Fin (n+tape))) ψ = ψ
    funext x
    unfold Steane.onRegister
    have h : Steane.outsideZero (Function.Embedding.refl (Fin (n+tape))) x := by
      intro j hj
      exact (hj ⟨j,rfl⟩).elim
    rw [if_pos h]
    rfl
  | succ K ih =>
    let e := sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n K)) tape
    let a : Layered (nativeSourceWidth n (K+1)+tape) := C (Fin.last K)
    let b : Layered (nativeSourceWidth n (K+1)+tape) := Steane.embedCircuit e (nativeSourceTapeCircuit n tape K (fun j => C j.castSucc))
    change runLayered (b++a)
      (Steane.onRegister (sourceTapeChartPlacement ((nativeSourceLiveCore n K).trans (regularTagInputWire (nativeSourceWidth n K))) tape) ψ) = _
    rw [← sourceTapeChartPlacement_comp,← Steane.onRegister_comp]
    have hAppend (χ : QState (nativeSourceWidth n (K+1)+tape)) : runLayered (b++a) χ = runLayered a (runLayered b χ) := List.foldl_append ..
    rw [hAppend]
    unfold b
    rw [Steane.run_onRegister,ih]
    rfl

/-- The tape-preserving placement introduces no gates beyond the
actual chronological programs. -/
theorem nativeSourceTapeCircuit_size (n tape K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) :
    numInstr (nativeSourceTapeCircuit n tape K C) = ∑ i : Fin K, numInstr (C i) := by
  induction K with
  | zero => simp [nativeSourceTapeCircuit,numInstr]
  | succ K ih =>
    have hApp {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    rw [nativeSourceTapeCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr,ih,Fin.sum_univ_castSucc]

/-- Placing every stage on the common source tape preserves layer
validity, including the original prover gates. -/
theorem nativeSourceTapeCircuit_valid (n tape K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape))
    (hC : ∀ i l, l ∈ C i → LayerOk l) : ∀ l ∈ nativeSourceTapeCircuit n tape K C, LayerOk l := by
  induction K with
  | zero => simp [nativeSourceTapeCircuit]
  | succ K ih =>
    intro l hl
    rw [nativeSourceTapeCircuit] at hl
    rcases List.mem_append.mp hl with h | h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (ih _ (fun i => hC i.castSucc)) _ h
    · exact hC (Fin.last K) l h

end QSampVerif.HNTest.NativeLabel
