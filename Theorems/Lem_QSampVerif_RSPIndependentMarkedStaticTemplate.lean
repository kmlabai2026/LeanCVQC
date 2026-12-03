import Theorems.Lem_QSampVerif_RSPIndependentMarkedStatic

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate Turing HonestSourceEval UnaryTupleArithmetic

/-- Frames the complete private input used by one native message program.
The mark word and one-hot family rows come from the physical sampler;
the independent axes field is read from its own fair tape region. -/
def independentMarkedStaticFields {size width : ℕ} (original : Fin size ↪ Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (marks : Template width) (families : List (Template width))
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) : Template width :=
  let index : NativeTapeTemplate.Template width := (rspIndexedRequestTemplate size C₀ d κ L bits (round/2) modes).map
    (Sum.map (id : Bool → Bool) (fun i : Fin size => original i))
  let originalBlock : NativeTapeTemplate.Template width := NativeTapeTemplate.tuple
    [index, marks, NativeTapeTemplate.tuple families, NativeTapeTemplate.literal (unary modes.length),
      NativeTapeTemplate.literal (unary d), NativeTapeTemplate.literal (unary (round%2))]
  let axisBlock : NativeTapeTemplate.Template width := (NativeTapeTemplate.tapeBits (tagSampleBits bits)).map
    (Sum.map (id : Bool → Bool) (fun i : Fin (tagSampleBits bits) => fresh i))
  NativeTapeTemplate.tuple [originalBlock,axisBlock]

/-- Installing the verified mark and family fields in the actual prepass
input gives the literal independent marked runtime message input. -/
theorem independentMarkedStaticFields_instantiate {size width : ℕ} (original : Fin size ↪ Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (marks : Template width) (families : List (Template width))
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (aux : RSPMarkedTape modes.length)
    (hMark : instantiate x marks = aux.markWord) (hFamily : families.map (instantiate x) = aux.familyWords) :
    instantiate x (independentMarkedStaticFields original C₀ d κ L bits round modes marks families fresh) =
      independentMarkedStaticInput C₀ d κ L bits round modes (List.ofFn (x ∘ original)) aux (x ∘ fresh) := by
  let index : Template width := (rspIndexedRequestTemplate size C₀ d κ L bits (round/2) modes).map (Sum.map id original)
  let answer := List.ofFn (x ∘ original)
  let indexed := rspIndexedRequestInput C₀ d κ L bits (round/2) modes answer
  let fields : List (Template width) := [index,marks,tuple families,literal (unary modes.length),literal (unary d),literal (unary (round%2))]
  let axisCode : Template width := (tapeBits (tagSampleBits bits)).map (Sum.map id fresh)
  let old := rspIndexedMarkedStaticInput C₀ d κ L bits round modes answer aux
  have hIndex : instantiate x index = indexed :=
    (instantiate_tape_placement original x (rspIndexedRequestTemplate size C₀ d κ L bits (round/2) modes)).trans
      (rspIndexedRequestTemplate_instantiate C₀ d κ L bits (round/2) modes (x ∘ original))
  have hTable : instantiate x (tuple families) = tup aux.familyWords :=
    (instantiate_tuple x families).trans (congrArg tup hFamily)
  have hFields : fields.map (instantiate x) =
      [indexed,aux.markWord,tup aux.familyWords,unary modes.length,unary d,unary (round%2)] := by
    simp only [fields,List.map_cons,List.map_nil,hIndex,hMark,hTable,instantiate_literal]
  have hOld : instantiate x (tuple fields) = old :=
    (instantiate_tuple x fields).trans (congrArg tup hFields)
  have hAxes : instantiate x axisCode = List.ofFn (x ∘ fresh) :=
    (instantiate_tape_placement fresh x (tapeBits (tagSampleBits bits))).trans (instantiate_tapeBits (x ∘ fresh))
  have hPair : ([tuple fields,axisCode] : List (Template width)).map (instantiate x) = [old,List.ofFn (x ∘ fresh)] := by
    simp only [List.map_cons,List.map_nil,hOld,hAxes]
  exact (instantiate_tuple x [tuple fields,axisCode]).trans (congrArg tup hPair)

/-- One bounded-stack machine writes every physical first and second
message from the full private tape and its per-attempt fresh field. -/
theorem independentMarkedStaticMachine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (original : Fin size ↪ Fin width)
        (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
        (marks : Template width) (families : List (Template width))
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        instantiate x marks = aux.markWord → families.map (instantiate x) = aux.familyWords →
        f (instantiate x (independentMarkedStaticFields original C₀ d κ L bits round modes marks families fresh)) =
          independentMarkedStaticMessage S κ L bits C₀ d round modes (List.ofFn (x ∘ original)) reference aux (x ∘ fresh) := by
  obtain ⟨f,⟨M⟩,hM⟩ := independentMarkedStaticMessage_polytime hS reference
  refine ⟨f,M,?_⟩
  intro size width original C₀ d κ L bits round modes marks families fresh x aux hC hd hK hMark hFamily
  exact (congrArg f (independentMarkedStaticFields_instantiate original C₀ d κ L bits round modes marks families fresh x aux hMark hFamily)).trans
    (hM C₀ d κ L bits round modes (List.ofFn (x ∘ original)) aux (x ∘ fresh) hC hd hK)

/-- The mark word is read from the allocated fair-ticket outcome wires. -/
def nativeMarksTemplate {K width : ℕ} (marks : Fin K ↪ Fin width) : Template width :=
  List.ofFn fun i => .inr (marks i)

/-- Each retained slot contributes its actual family indicator row. The
final row is the empty family used after the complete retained bank. -/
def nativeFamiliesTemplate {K width : ℕ} (families : Fin K × Fin 121 ↪ Fin width) :
    List (Template width) :=
  List.ofFn (fun i => List.ofFn fun j => .inr (families (i,j))) ++
    [literal (List.ofFn fun j : Fin 121 => decide (sourceDefectFamilyIndex none = j))]

theorem nativeMarksTemplate_instantiate {K width : ℕ} (marks : Fin K ↪ Fin width)
    (x : Qubits width) (aux : RSPMarkedTape K) (h : ∀ i, x (marks i) = aux.marks i) :
    instantiate x (nativeMarksTemplate marks) = aux.markWord := by
  simp only [nativeMarksTemplate, instantiate, List.map_ofFn, RSPMarkedTape.markWord]
  exact congrArg List.ofFn (funext h)

theorem nativeFamiliesTemplate_instantiate {K width : ℕ} (families : Fin K × Fin 121 ↪ Fin width)
    (x : Qubits width) (aux : RSPMarkedTape K)
    (h : ∀ i j, x (families (i,j)) = decide (sourceDefectFamilyIndex (aux.families i) = j)) :
    (nativeFamiliesTemplate families).map (instantiate x) = aux.familyWords := by
  unfold nativeFamiliesTemplate RSPMarkedTape.familyWords
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, instantiate_literal]
  congr 1
  apply congrArg List.ofFn
  funext i
  change (List.ofFn (fun j : Fin 121 => Sum.inr (families (i,j)) : Fin 121 → Bool ⊕ Fin width)).map
    (Sum.elim id x) = List.ofFn (fun j => decide (sourceDefectFamilyIndex (aux.families i) = j))
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (h i))

/-- Instantiating the whole source message from the original private
tape, actual coherent mark/family bank, and separate fresh axes gives
exactly the runtime's first or second packet. -/
theorem independentMarkedStaticMachine_nativeBanks {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (original : Fin size ↪ Fin width) (C₀ d κ L bits round : ℕ)
        (modes : List RSPComputationMode) (marks : Fin modes.length ↪ Fin width)
        (families : Fin modes.length × Fin 121 ↪ Fin width)
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → (∀ i, x (marks i) = aux.marks i) →
        (∀ i j, x (families (i,j)) = decide (sourceDefectFamilyIndex (aux.families i) = j)) →
        f (instantiate x (independentMarkedStaticFields original C₀ d κ L bits round modes
          (nativeMarksTemplate marks) (nativeFamiliesTemplate families) fresh)) =
          independentMarkedStaticMessage S κ L bits C₀ d round modes (List.ofFn (x ∘ original)) reference aux (x ∘ fresh) := by
  obtain ⟨f,M,hM⟩ := independentMarkedStaticMachine hS reference
  refine ⟨f,M,?_⟩
  intro size width original C₀ d κ L bits round modes marks families fresh x aux hC hd hK hMark hFamily
  exact hM original C₀ d κ L bits round modes (nativeMarksTemplate marks) (nativeFamiliesTemplate families)
    fresh x aux hC hd hK (nativeMarksTemplate_instantiate marks x aux hMark)
    (nativeFamiliesTemplate_instantiate families x aux hFamily)

end QSampVerif.HNTest
