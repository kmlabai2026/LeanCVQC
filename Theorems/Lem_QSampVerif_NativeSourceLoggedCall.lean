import Theorems.Lem_QSampVerif_NativeSourceHistoryDecode
import Theorems.Lem_QSampVerif_NativeSourceTapeGuardTests

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- A native source call supplies the nine protected verifier bits
used by the terminal log and the literal tests on this call's slice. -/
structure NativeSourceLoggedCall (before after width : ℕ) where
  call : NativeSourceLocalCall before after width
  ports : Fin 9 → Fin width
  tests : List (Fin width × Bool)
  tests_all : ∀ b, tests.all (fun p => b p.1 == p.2) = call.guard b

namespace NativeSourceLoggedCall

variable {before after width m tape N : ℕ}

def label (T : NativeSourceLoggedCall before after width) (a : Qubits width) : Qubits 9 := a ∘ T.ports

def placedTests (T : NativeSourceLoggedCall before after width) (m : ℕ) (slot : Fin width ↪ Fin tape) :
    List (Fin (m+tape) × Bool) :=
  T.tests.map fun p => (packetWire m tape (slot p.1),p.2)

theorem placedTests_all (T : NativeSourceLoggedCall before after width)
    (chart : Fin after ↪ Fin m) (slot : Fin width ↪ Fin tape) (x : Qubits (m+tape)) :
    (T.placedTests m slot).all (fun p => x p.1 == p.2) = (T.call.placed chart slot).guard x := by
  rw [placedTests,List.all_map]
  exact T.tests_all ((x ∘ packetWire m tape) ∘ slot)

/-- A real, ideal, or fixed selected call requires no phase flags. -/
def unguarded (T : NativeSourceLocalCall before after width) (ports : Fin 9 → Fin width)
    (hGuard : ∀ b, T.guard b = true) : NativeSourceLoggedCall before after width :=
  ⟨T,ports,[],fun b => (hGuard b).symm⟩

/-- A polarized call accepts exactly its pair of physical flags. -/
def phase (T : NativeSourceLocalCall before after (width+2)) (ports : Fin 9 → Fin width)
    (hGuard : ∀ b, T.guard b = decide (b ∘ packetWire width 2 = nativeSourceAcceptedPhaseBits)) :
    NativeSourceLoggedCall before after (width+2) :=
  ⟨T,coreWire width 2 ∘ ports,nativeSourcePhaseTests (packetWire width 2),
    fun b => (nativeSourcePhaseTests_all _ b).trans (hGuard b).symm⟩

theorem phase_label (T : NativeSourceLocalCall before after (width+2)) (ports : Fin 9 → Fin width)
    (hGuard : ∀ b, T.guard b = decide (b ∘ packetWire width 2 = nativeSourceAcceptedPhaseBits))
    (raw : T.Report) (a : Qubits width) (hRaw : T.record raw = nativeSourcePhaseBlock a nativeSourceAcceptedPhaseBits) :
    (phase T ports hGuard).label (T.record raw) = a ∘ ports := by
  rw [hRaw]
  funext j
  change Fin.addCases (motive := fun _ => Bool) a nativeSourceAcceptedPhaseBits (Fin.castAdd 2 (ports j)) = a (ports j)
  exact Fin.addCases_left (ports j)

/-- On the actual call, the preceding log is unchanged and exactly
this stage's protected verifier bits are appended. -/
theorem read_placed (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hSeparate : ∀ i j, i ≠ j → ∀ p, slot i p ∉ Set.range (slot j))
    (i : Fin N) (a : Qubits tape) (r : (T i).call.Report) :
    let read := nativeSourceTapeHistoryPrefix slot (fun j => (T j).label)
    read (i.val+1) (((T i).call.placed (chart (i.val+1)) (slot i)).next a r) =
      read i.val a ++ [(T i).label ((T i).call.record r)] :=
  nativeSourceTapeHistoryPrefix_placed slot (fun j => (T j).label) hSeparate i (T i).call (chart (i.val+1)) a r

/-- Concatenating the original phase tests in chronological order
preserves the circuit's complete protected event. -/
theorem tests_placed (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (tests : List (Fin (m+tape) × Bool)) (x : Qubits (m+tape)) :
    let stage := List.ofFn fun i => (T i).call.placed (chart (i.val+1)) (slot i)
    let checks := (List.ofFn fun i => (T i).placedTests m (slot i)).flatten
    ((checks++tests).all (fun p => x p.1 == p.2)) =
      (stage.all (fun s => s.guard x) && tests.all (fun p => x p.1 == p.2)) := by
  intro stage checks
  rw [List.all_append]
  congr 1
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  constructor
  · intro h s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    rw [← (T i).placedTests_all (chart (i.val+1)) (slot i) x,List.all_eq_true]
    intro p hp
    exact h p (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hp⟩)
  · intro h p hp
    obtain ⟨ls,hls,hm⟩ := List.mem_flatten.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hls
    have hi := h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [← (T i).placedTests_all (chart (i.val+1)) (slot i) x,List.all_eq_true] at hi
    exact hi p hm

/-- The terminal circuit uses one protected layout and one list of
literal checks across all selected ciphertext inputs. -/
theorem update_preserves_terminal {N m tape : ℕ} (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (selected : Fin N) (U : NativeSourceLoggedCall (live selected.val) (live (selected.val+1)) (width selected))
    (slot : ∀ i, Fin (width i) ↪ Fin tape)
    (hPorts : U.ports = (T selected).ports) (hTests : U.tests = (T selected).tests) :
    let V := Function.update T selected U
    (∀ i, (V i).ports = (T i).ports) ∧
    (List.ofFn (fun i => (V i).placedTests m (slot i))).flatten =
      (List.ofFn (fun i => (T i).placedTests m (slot i))).flatten := by
  intro V
  have hLabel (i : Fin N) : (V i).ports = (T i).ports := by
    by_cases h : i = selected
    · subst i
      simpa only [V,Function.update_self] using hPorts
    · simp only [V,Function.update_of_ne h]
  have hCheck (i : Fin N) : (V i).placedTests m (slot i) = (T i).placedTests m (slot i) := by
    by_cases h : i = selected
    · subst i
      simp only [V,Function.update_self,placedTests,hTests]
    · simp only [V,Function.update_of_ne h]
  exact ⟨hLabel,congrArg (fun f : Fin N → List (Fin (m+tape) × Bool) => (List.ofFn f).flatten) (funext hCheck)⟩

end NativeSourceLoggedCall

end QSampVerif.HNTest.NativeLabel
