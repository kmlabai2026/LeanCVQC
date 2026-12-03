import Theorems.Lem_QSampVerif_RSPIndexedReplay
import Theorems.Lem_QSampVerif_RSPAttemptCoinFields
import Theorems.Lem_QSampVerif_RSPVerifierChoices

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Common public parameters and private tape shared by all indexed rows. -/
def rspReplayHeader (C₀ K d κ L bits : ℕ) (tape : Str) : Str :=
  tup [unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]

theorem rspIndexedCoinFields_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits i : ℕ) (tape : Str),
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary i]) =
          (rspAttemptCoinsAt S κ L bits i tape).encode := by
  obtain ⟨coins, hCoins, hCoin⟩ := rspAttemptCoinFields_polytime hS
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose inner hInner hI using (fun i : Fin 7 => tupField_polytime i)
  let header := outer 0
  let index := outer 1
  let read (i : Fin 7) := inner i ∘ header
  have hRead (i : Fin 7) : PolyTimeComputable (read i) := (hInner i).comp (hOuter 0)
  let packed (w : Str) := tup [read 3 w, read 4 w, read 5 w, index w, read 6 w]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [read 3, read 4, read 5, index, read 6]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hRead 3
    · exact hRead 4
    · exact hRead 5
    · exact hOuter 1
    · exact hRead 6
  refine ⟨coins ∘ packed, hCoins.comp hPacked, ?_⟩
  intro C₀ K d κ L bits i tape
  let h := rspReplayHeader C₀ K d κ L bits tape
  let w := tup [h, unary i]
  let a : Fin 7 → Str := ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  have hHeader : header w = h := hO 0 ![h, unary i]
  have hIndex : index w = unary i := hO 1 ![h, unary i]
  have hReadSpec (j : Fin 7) : read j w = a j := by
    change inner j (header w) = a j
    rw [hHeader]
    exact hI j a
  change coins (packed w) = _
  simp only [packed, hReadSpec, hIndex]
  exact hCoin κ L bits i tape

theorem rspIndexedKeepBit_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits i : ℕ) (tape : Str), 1 ≤ C₀ → 0 < d → d ≤ K →
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary i]) =
          [rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape) i] := by
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨choose, hChoose, hCh⟩ := rspChoosePreparation_polytime
  choose outer hOuter hO using (fun i : Fin 2 => tupField_polytime i)
  choose inner hInner hI using (fun i : Fin 7 => tupField_polytime i)
  obtain ⟨coinField, hCoinField, hF⟩ := tupField_polytime (0 : Fin 6)
  let header := outer 0
  let read (i : Fin 7) := inner i ∘ header
  have hRead (i : Fin 7) : PolyTimeComputable (read i) := (hInner i).comp (hOuter 0)
  let keep := coinField ∘ coins
  have hKeep : PolyTimeComputable keep := hCoinField.comp hCoins
  let ready (w : Str) := tup [read 0 w, read 1 w, read 2 w, keep w]
  have hReady : PolyTimeComputable ready := by
    apply tuple_polytime [read 0, read 1, read 2, keep]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hRead 0
    · exact hRead 1
    · exact hRead 2
    · exact hKeep
  refine ⟨choose ∘ ready, hChoose.comp hReady, ?_⟩
  intro C₀ K d κ L bits i tape hC hd hdK
  let h := rspReplayHeader C₀ K d κ L bits tape
  let w := tup [h, unary i]
  let a : Fin 7 → Str := ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  let r := rspAttemptCoinsAt S κ L bits i tape
  have hHeader : header w = h := hO 0 ![h, unary i]
  have hReadSpec (j : Fin 7) : read j w = a j := by
    change inner j (header w) = a j
    rw [hHeader]
    exact hI j a
  have hKeepSpec : keep w = List.ofFn r.keep := by
    dsimp only [keep, Function.comp_apply]
    rw [hCoin, RSPAttemptCoins.encode_fields]
    change coinField (tup (List.ofFn r.fields)) = r.fields 0
    exact hF r.fields
  change choose (ready w) = _
  simp only [ready, hReadSpec, hKeepSpec]
  exact hCh C₀ K d r.keep hC hd hdK

private theorem countBitsSpec {A : Type} (xs : List A) (p : A → Bool) :
    StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
      (xs.flatMap fun x => [p x]) = unary (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp_all [StringTransducers.rewriteBits, unary, List.replicate_succ]

/-- Count preceding preparation branches by independently replaying their
private tape fields. The cap matches the exact retained-record count. -/
theorem rspIndexedKeepCount_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ K d κ L bits i : ℕ) (tape : Str), 1 ≤ C₀ → 0 < d → d ≤ K →
        f (tup [rspReplayHeader C₀ K d κ L bits tape, unary i]) =
          unary (rspKeptIndices (rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)) K i).length := by
  obtain ⟨row, hRow, hr⟩ := rspIndexedKeepBit_polytime hS
  obtain ⟨run, hRun, hRows⟩ := NativeTemplateStream.indexedRows_polytime hRow
  obtain ⟨cap, hCap, hc⟩ := min (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨get, hGet, hg⟩ := tupField_polytime (1 : Fin 7)
  let count := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  let limit := get ∘ field 0
  refine ⟨fun w => cap (tup [limit w, count (run w)]),
    hCap.comp ((hGet.comp (hField 0)).tup2 (hCount.comp hRun)), ?_⟩
  intro C₀ K d κ L bits i tape hC hd hdK
  let h := rspReplayHeader C₀ K d κ L bits tape
  let w := tup [h, unary i]
  let isKeep := rspIndexedChoice C₀ K d (fun j => rspAttemptCoinsAt S κ L bits j tape)
  have hK : limit w = unary K := by
    dsimp only [limit, Function.comp_apply]
    rw [show field 0 w = h from hF 0 ![h, unary i]]
    exact hg ![unary C₀, unary K, unary d, unary κ, unary L, unary bits, tape]
  have hRead : run w = (List.range i).flatMap (fun j => [isKeep j]) := by
    rw [hRows]
    apply List.flatMap_congr
    intro j _
    exact hr C₀ K d κ L bits j tape hC hd hdK
  have hCounted : count (run w) = unary ((List.range i).filter isKeep).length := by
    rw [hRead]
    exact countBitsSpec (List.range i) isKeep
  change cap (tup [limit w, count (run w)]) = unary (rspKeptIndices isKeep K i).length
  rw [hK, hCounted, rspKeptIndices_count]
  exact hc ![K, ((List.range i).filter isKeep).length]

end QSampVerif.HNTest
