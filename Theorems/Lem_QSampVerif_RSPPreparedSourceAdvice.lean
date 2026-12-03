import Theorems.Lem_QSampVerif_RSPPreparedLabelSupport
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic

/-- For fixed protocol parameters, the finite advice table supplies an
independent, correctly decoded sample for each possible preparation
axis tuple and outcome. It contains no key from the tested interaction. -/
structure RSPPreparedSourceAdvice (S : QFHEScheme) (κ L cap : ℕ) where
  keygen : (Fin 9 → Axis) → Qubits 9 → Qubits (S.genCoins κ L)
  encrypt : (Fin 9 → Axis) → Qubits 9 → Qubits (S.encCoins κ (Question.frameWidth 9))
  report : (Fin 9 → Axis) → Qubits 9 → Str
  bounded : ∀ axes labels, (report axes labels).length ≤ cap
  decoded : ∀ axes labels,
    let keys := S.gen κ L (List.ofFn (keygen axes labels))
    let x := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ct := S.enc κ keys.1 x (List.ofFn (encrypt axes labels))
    sourceFirstDecoder sourceCircuit.code S keys.1 x (tup [keys.2,ct]) (report axes labels) = List.ofFn labels

/-- The literal correctness threshold supplies the finite advice table
simultaneously for all supported bank coordinates. -/
theorem exists_rspPreparedSourceAdvice {S : QFHEScheme} (κ L cap : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hε : ε < (1/512 : ℝ))
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (hCap : ∀ (W : Fin 9 → Axis) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      (S.eval keys.2 sourceCircuit.code ct).outW.length ≤ cap) :
    Nonempty (RSPPreparedSourceAdvice S κ L cap) := by
  choose g e raw h using (fun W b => sourcePreparedLabel_realized κ L cap σ ε hCorrect hε hDepth hSize W b (hCap W))
  exact ⟨⟨g,e,raw,fun W b => (h W b).1,fun W b => (h W b).2⟩⟩

namespace RSPPreparedSourceAdvice

variable {S : QFHEScheme} {κ L cap : ℕ} (A : RSPPreparedSourceAdvice S κ L cap)

/-- One framed table row can be selected by the bounded-stack callback. -/
def row (axes : Fin 9 → Axis) (labels : Qubits 9) : Str :=
  tup [List.ofFn (A.keygen axes labels),List.ofFn (A.encrypt axes labels),A.report axes labels]

/-- The number of advice entries depends only on the local bank width. -/
noncomputable def index : ((Fin 9 → Axis) × Qubits 9) ≃ Fin (5^9*2^9) :=
  (Equiv.prodCongr finFunctionFinEquiv (bitsEquivFin 9)).trans finProdFinEquiv

noncomputable def rows : List Str :=
  List.ofFn fun i => let p := index.symm i; A.row p.1 p.2

noncomputable def word : Str := tup A.rows

attribute [local irreducible] index

theorem rows_length : A.rows.length = 5^9*2^9 := List.length_ofFn

theorem word_length_le : A.word.length ≤
    (5^9*2^9)*(4*(S.genCoins κ L+S.encCoins κ (Question.frameWidth 9)+cap)+7) := by
  let budget := 4*(S.genCoins κ L+S.encCoins κ (Question.frameWidth 9)+cap)+7
  have hRow (axes : Fin 9 → Axis) (labels : Qubits 9) : (selfDelim (A.row axes labels)).length ≤ budget := by
    simp only [row,budget,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,List.length_ofFn]
    have h := A.bounded axes labels
    omega
  have hEvery : ∀ r ∈ A.rows, (selfDelim r).length ≤ budget := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hRow _ _
  have hConcat (rows : List Str) (h : ∀ r ∈ rows, (selfDelim r).length ≤ budget) :
      (tup rows).length ≤ rows.length*budget := by
    induction rows with
    | nil => simp [tup]
    | cons r rows ih =>
      have hr := h r List.mem_cons_self
      have hRest := ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
      change (selfDelim r ++ tup rows).length ≤ (rows.length+1)*budget
      rw [List.length_append,Nat.add_mul,one_mul]
      omega
  exact (hConcat A.rows hEvery).trans_eq (by rw [A.rows_length])

private theorem lookup_ofFn (lookup : Str → Str)
    (h : ∀ (items : List Str) (i : ℕ) (hi : i < items.length),
      lookup (tup [unary i,tup items]) = items[i])
    {n : ℕ} (f : Fin n → Str) (i : Fin n) :
    lookup (tup [unary i.val,tup (List.ofFn f)]) = f i := by
  rw [h (List.ofFn f) i.val (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

/-- One bounded-stack table lookup retrieves the original capped reply and
its independent preparation coins. -/
theorem lookup_polytime :
    ∃ lookup : Str → Str, PolyTimeComputable lookup ∧
      ∀ (B : RSPPreparedSourceAdvice S κ L cap) (axes : Fin 9 → Axis) (labels : Qubits 9),
        lookup (tup [unary (index (axes,labels)).val,B.word]) = B.row axes labels := by
  obtain ⟨lookup,hLookup,hSpec⟩ := unaryTupleLookup_polytime
  refine ⟨lookup,hLookup,?_⟩
  intro B axes labels
  exact (lookup_ofFn lookup hSpec (fun k => let p := index.symm k; B.row p.1 p.2) _).trans
    (congrArg (fun p => B.row p.1 p.2) (Equiv.symm_apply_apply index (axes,labels)))

end RSPPreparedSourceAdvice

end QSampVerif.HNTest
