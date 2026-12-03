import Theorems.Lem_QSampVerif_HonestSourceEvalBounds

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution UnaryTupleArithmetic

/-- Public values which determine bounds for one honest source evaluation. -/
structure Request where
  security : ℕ
  level : ℕ
  plaintextSize : ℕ
  circuit : COCircuit

def Request.serialInput (d : Request) : Str :=
  tup [unary d.security, unary d.level, unary d.plaintextSize, unary d.circuit.k, d.circuit.code]

set_option maxHeartbeats 2000000 in
/-- All generated keys and encryptions for the stated plaintext bound fit
the same uniformly computable source interpreter resources. -/
theorem schemeBounds_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ source : Request → PublicSource,
      (∀ d, (source d).circuit = d.circuit) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d, f d.serialInput = (source d).serialInput) ∧
      ∀ d (g x e : Str), g.length = S.genCoins d.security d.level →
        x.length ≤ d.plaintextSize → e.length = S.encCoins d.security x.length →
        let keys := S.gen d.security d.level g
        let ct := S.enc d.security keys.1 x e
        let E := S.eval keys.2 d.circuit.code ct
        (tup [keys.2, ct]).length ≤ (source d).packetSize ∧
          E.N ≤ (source d).data ∧ E.circ.flatten.length ≤ (source d).gates ∧
            E.outW.length ≤ (source d).reports := by
  obtain ⟨keySize, hKey⟩ := hS.key_lengths_polynomial
  obtain ⟨encSize, hEnc⟩ := hS.encryption_length_polynomial
  obtain ⟨evalSize, hEval⟩ := hS.eval_size_polynomial
  let key (d : Request) := keySize.eval (d.security + d.level)
  let encrypted (d : Request) := encSize.eval (d.security + key d + d.plaintextSize)
  let budget (d : Request) := evalSize.eval (key d + d.circuit.code.length + encrypted d)
  let source (d : Request) : PublicSource := {
    circuit := d.circuit
    packetSize := 2 * (key d + encrypted d) + 2
    data := budget d + d.circuit.k
    gates := budget d
    reports := budget d
    inputFits := Nat.le_add_left .. }
  refine ⟨source, fun _ => rfl, ?_, ?_⟩
  · choose field hField hFs using (fun i : Fin 5 => tupField_polytime i)
    let count := fun w : Str => unary w.length
    have hCount : PolyTimeComputable count := unaryLength_polytime
    let prepare := fun w => tup [field 0 w, field 1 w, field 2 w, field 3 w, count (field 4 w)]
    have hPrepare : PolyTimeComputable prepare := by
      apply tuple_polytime [field 0, field 1, field 2, field 3, count ∘ field 4]
      intro f h
      simp at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      all_goals first | apply hField | exact hCount.comp (hField 4)
    let k (a : Fin 5 → ℕ) := keySize.eval (a 0 + a 1)
    let c (a : Fin 5 → ℕ) := encSize.eval (a 0 + k a + a 2)
    let p (a : Fin 5 → ℕ) := evalSize.eval (k a + a 4 + c a)
    have hk : HasProgram k := Padded.polynomial_hasProgram (add (argument 0) (argument 1)) keySize
    have hc : HasProgram c := Padded.polynomial_hasProgram (add (add (argument 0) hk) (argument 2)) encSize
    have hp : HasProgram p := Padded.polynomial_hasProgram (add (add hk (argument 4)) hc) evalSize
    let out (i : Fin 5) (a : Fin 5 → ℕ) :=
      (![p a + a 3, p a, p a, 2 * (k a + c a) + 2, a 3] : Fin 5 → ℕ) i
    have hOut (i : Fin 5) : HasProgram (out i) := by
      fin_cases i
      · exact add hp (argument 3)
      · exact hp
      · exact hp
      · exact add (mul (constant 2) (add hk hc)) (constant 2)
      · exact argument 3
    obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
    let output := fun w => emit (prepare w) ++ selfDelim (field 4 w)
    refine ⟨output, (hEmit.comp hPrepare).append (StringTransducers.selfDelim_polytime.comp (hField 4)), ?_⟩
    intro d
    have hFields : d.serialInput = tup (List.ofFn
        (![unary d.security, unary d.level, unary d.plaintextSize, unary d.circuit.k, d.circuit.code] : Fin 5 → Str)) := rfl
    have hCode : field 4 d.serialInput = d.circuit.code := by simp only [hFields, hFs]; rfl
    have hArgs : prepare d.serialInput = input
        (![d.security, d.level, d.plaintextSize, d.circuit.k, d.circuit.code.length] : Fin 5 → ℕ) := by
      have hSize : count (field 4 d.serialInput) = unary d.circuit.code.length := congrArg count hCode
      simp only [prepare]
      rw [hSize]
      simp only [hFields, hFs]
      rfl
    change emit (prepare d.serialInput) ++ selfDelim (field 4 d.serialInput) = _
    rw [hArgs, he, hCode]
    simp only [PublicSource.serialInput, source, unary, input, List.ofFn_succ, tup,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  · intro d g x e hg hx he
    dsimp only
    let keys := S.gen d.security d.level g
    let ct := S.enc d.security keys.1 x e
    let E := S.eval keys.2 d.circuit.code ct
    have hKey' : keys.1.length + keys.2.length ≤ key d := hKey d.security d.level g hg
    have hCt : ct.length ≤ encrypted d := by
      apply (hEnc d.security keys.1 x e he).trans
      exact evalNat_monotone encSize (by omega)
    have hTotals : E.N + numInstr E.circ + E.outW.length ≤ budget d := by
      apply (hEval keys.2 d.circuit.code ct).trans
      exact evalNat_monotone evalSize (by omega)
    have hPacket : (tup [keys.2, ct]).length = 2 * (keys.2.length + ct.length) + 2 := by
      simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, selfDelim_length]
      omega
    have hInstr : E.circ.flatten.length = numInstr E.circ := by simp [numInstr]
    change (tup [keys.2, ct]).length ≤ 2 * (key d + encrypted d) + 2 ∧
      E.N ≤ budget d + d.circuit.k ∧ E.circ.flatten.length ≤ budget d ∧ E.outW.length ≤ budget d
    rw [hPacket, hInstr]
    omega

end QSampVerif.HonestSourceEval
