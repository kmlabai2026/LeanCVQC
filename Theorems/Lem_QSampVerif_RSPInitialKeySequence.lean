import Theorems.Lem_QSampVerif_RSPInitialKeyRuntime
import Theorems.Lem_QSampVerif_RSPRetainedRows

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- Serialize the original computation descriptions in the order in which
source banks are kept. -/
theorem rspVerifierComputationDescriptions_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (tape code : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
        modes.length ≤ log.retained.length →
        f (rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)) =
          tup (log.retained.reverse.map fun record => (rspComputationLabel record).encode) :=
  rspVerifierRetainedRows_polytime hS _ (rspIndexedComputationLabel_polytime hS)

/-- Consecutive four-bit fair-coin fields supply the private X/T keys. -/
def rspInitialPadSeedAt (raw : Str) (i : ℕ) : Qubits 4 :=
  fun j => raw.getD (4*i+j.val) false

def rspInitialPadKeysWord (labels : List RSPComputationLabel) (n : ℕ) (tape : Str) : Str :=
  tup ((List.range n).map fun i =>
    MBQCPadWord.word (rspInitialPadKeyOfCoins (labels.getD i (.computational false)) (rspInitialPadSeedAt tape i)))

/-- Generate the literal initial keys for all used MBQC inputs from the
first requested labels and the fresh private tape. -/
theorem rspInitialPadKeysWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (labels : List RSPComputationLabel) (n : ℕ) (tape : Str), n ≤ labels.length →
      f (tup [tup [tup (labels.map RSPComputationLabel.encode),tape],unary n]) =
        rspInitialPadKeysWord labels n tape := by
  obtain ⟨key,hKey,hk⟩ := rspInitialPadKey_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let header := field 0
  let index := field 1
  let word := field 0 ∘ header
  let seed := field 1 ∘ header
  let label (w : Str) := lookup (tup [index w,word w])
  have hLabel : PolyTimeComputable label := hLookup.comp ((hField 1).tup2 ((hField 0).comp (hField 0)))
  let offset := TicketWordAssembly.affineField 4 0
  let wrap := StringTransducers.rewriteBits (encNat 4) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let bits (w : Str) := read (offset (index w) ++ wrap (seed w))
  have hBits : PolyTimeComputable bits := hRead.comp
    (((TicketWordAssembly.affineField_polytime _ _).comp (hField 1)).append (hWrap.comp ((hField 1).comp (hField 0))))
  let one (w : Str) := selfDelim (key (tup [label w,bits w]))
  have hOne : PolyTimeComputable one := StringTransducers.selfDelim_polytime.comp (hKey.comp (hLabel.tup2 hBits))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro labels n tape hN
  let encoded := labels.map RSPComputationLabel.encode
  let headerWord := tup [tup encoded,tape]
  let record (i : ℕ) := tup [headerWord,unary i]
  have hOneSpec (i : ℕ) (hi : i < n) : one (record i) = selfDelim
      (MBQCPadWord.word (rspInitialPadKeyOfCoins (labels.getD i (.computational false)) (rspInitialPadSeedAt tape i))) := by
    let w := record i
    have hHeader : header w = headerWord := hF 0 ![headerWord,unary i]
    have hIdx : index w = unary i := hF 1 ![headerWord,unary i]
    have hWord : word w = tup encoded := by
      change field 0 (header w) = _
      rw [hHeader]
      exact hF 0 ![tup encoded,tape]
    have hSeed : seed w = tape := by
      change field 1 (header w) = _
      rw [hHeader]
      exact hF 1 ![tup encoded,tape]
    have hLabelEq : label w = (labels.getD i (.computational false)).encode := by
      have hValid := hi.trans_le hN
      have hi' : i < encoded.length := by simpa [encoded] using hValid
      dsimp only [label]
      rw [hIdx,hWord,hl encoded i hi',List.getD_eq_getElem _ _ hValid]
      change (labels.map RSPComputationLabel.encode)[i] = (labels[i]).encode
      rw [List.getElem_map]
    have hBitsEq : bits w = List.ofFn (rspInitialPadSeedAt tape i) := by
      dsimp only [bits,offset]
      rw [hIdx,hSeed,TicketWordAssembly.affineField_spec,Nat.add_zero]
      have ht : wrap tape = encNat 4 ++ tape := by simp [wrap,StringTransducers.rewriteBits]
      rw [ht]
      exact hr _ _ _
    change selfDelim (key (tup [label w,bits w])) = _
    rw [hLabelEq,hBitsEq,hk]
  rw [hs]
  change (List.range n).flatMap (fun i => one (record i)) = _
  rw [List.flatMap_congr (fun i hi => hOneSpec i (List.mem_range.mp hi))]
  simp only [rspInitialPadKeysWord,tup,List.flatMap_map]

/-- The original clipped reports determine the MBQC key table. The fresh
private key tape is supplied separately from the per-attempt source tape. -/
theorem rspVerifierInitialPads_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input : Str) (tr : List (Str × Str))
        (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (sourceTape code : Str)
        (m : ℕ) (keyTape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length → m ≤ modes.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) sourceTape raw
        modes.length ≤ log.retained.length →
        f (tup [rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes sourceTape code
          (V.view input sourceTape tr),keyTape,unary m]) =
          rspInitialPadKeysWord (log.retained.reverse.map rspComputationLabel) m keyTape := by
  obtain ⟨labels,hLabels,hl⟩ := rspVerifierComputationDescriptions_polytime hS
  obtain ⟨keys,hKeys,hk⟩ := rspInitialPadKeysWord_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let header (w : Str) := tup [labels (field 0 w),field 1 w]
  have hHeader : PolyTimeComputable header := (hLabels.comp (hField 0)).tup2 (hField 1)
  refine ⟨fun w => keys (tup [header w,field 2 w]),hKeys.comp (hHeader.tup2 (hField 2)),?_⟩
  intro V input tr C₀ d κ L bits modes tape code m keyTape hC hd hdK hm
  dsimp only
  intro hKept
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape raw
  let ctx := rspVerifierCounterInput C₀ d κ L bits (tr.length/2) modes tape code (V.view input tape tr)
  let fields : Fin 3 → Str := ![ctx,keyTape,unary m]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = ctx := hF 0 fields
  have h₁ : field 1 w = keyTape := hF 1 fields
  have h₂ : field 2 w = unary m := hF 2 fields
  change keys (tup [header w,field 2 w]) = _
  dsimp only [header]
  rw [h₀,h₁,h₂,hl V input tr C₀ d κ L bits modes tape code hC hd hdK hKept]
  simpa only [List.map_map,Function.comp_def] using
    hk (log.retained.reverse.map rspComputationLabel) m keyTape
      (by simpa only [List.length_map,List.length_reverse] using hm.trans hKept)

end QSampVerif.HNTest
