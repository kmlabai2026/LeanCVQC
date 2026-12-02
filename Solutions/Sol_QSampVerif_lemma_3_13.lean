import Definitions.QSampVerif_SteaneEncoderCorrectness
import Definitions.QSampVerif_SteaneDecoderRuntime
import Definitions.QSampVerif_SteaneCompilerMachine

-- The construction follows Lemma 3.13 of Chung, Cojocaru, Lee, and Lin.
set_option autoImplicit false

open QSampVerif QAlgorithms QAlgorithms.Complexity QAlgorithms.Stabilizer

/-- Exact proof of the published concatenated Steane code milestone. -/
theorem VerifiedMilestones.lemma_3_13 :
    ∃ (Sx Sz : (v : ℕ) → Submodule (ZMod 2) (Fin (7 ^ v) → ZMod 2))
      (enc : (v : ℕ) → Layered (7 ^ v)) (inWire : (v : ℕ) → Fin (7 ^ v)),
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
        f (unary (7 ^ v)) = tup [unary (inWire v).val, encCirc (enc v)]) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v → ∀ c : Fin (7 ^ v) → ZMod 2,
        f (tup [unary v, wordStr c]) = encOptBool (strictDecZ (Sz v) c)) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v → ∀ c : Fin (7 ^ v) → ZMod 2,
        f (tup [unary v, wordStr c]) = encOptBool (strictDecX (Sx v) c)) ∧
      ∀ v : ℕ, 1 ≤ v →
        IsStabilizerGroup (cssGroup (Sx v) (Sz v)) ∧
        Module.finrank ℂ (stabilizedSpace (cssGroup (Sx v) (Sz v))) = 2 ^ 1 ∧
        IsLeast (codeDistanceSet (cssGroup (Sx v) (Sz v))) (3 ^ v) ∧
        (∀ b : Bool,
          encodedState (enc v) (inWire v) b ∈ stabilizedSpace (cssGroup (Sx v) (Sz v)) ∧
          ‖encodedState (enc v) (inWire v) b‖ = 1) ∧
        inner ℂ (encodedState (enc v) (inWire v) false) (encodedState (enc v) (inWire v) true) = 0 ∧
        (∀ b : Bool, act (allPauli (7 ^ v) Pauli.X) (encodedState (enc v) (inWire v) b) =
          encodedState (enc v) (inWire v) (!b)) ∧
        (∀ b : Bool, act (allPauli (7 ^ v) Pauli.Z) (encodedState (enc v) (inWire v) b) =
          (if b then (-1 : ℂ) else 1) • encodedState (enc v) (inWire v) b) ∧
        (∀ a b : Bool, act (transversalCNOT (7 ^ v))
            (tensorVec (encodedState (enc v) (inWire v) a) (encodedState (enc v) (inWire v) b)) =
          tensorVec (encodedState (enc v) (inWire v) a)
            (encodedState (enc v) (inWire v) (xor a b))) := by
  have hEncoder := Steane.encoder_polytime
  obtain ⟨f, hPoly, hf⟩ := Steane.strictDecoder_polytime
  refine ⟨Steane.checks, Steane.checks, Steane.encoder, Steane.encoderInput, hEncoder,
    ⟨f, hPoly, fun v _ c => (hf v c).1⟩,
    ⟨f, hPoly, fun v _ c => (hf v c).2⟩, ?_⟩
  intro v hv
  refine ⟨CSS.steane_isStabilizerGroup v, CSS.steane_codespace_dimension v, CSS.steane_distance v,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [Steane.encoder_correct v hv]
    exact ⟨CSS.logicalState_mem v b, CSS.logicalState_norm v b⟩
  · simpa only [Steane.encoder_correct v hv] using CSS.logicalState_orthogonal v
  · intro b
    simpa only [Steane.encoder_correct v hv] using CSS.logicalState_X v b
  · intro b
    simpa only [Steane.encoder_correct v hv] using CSS.logicalState_Z v b
  · intro a b
    simpa only [Steane.encoder_correct v hv] using CSS.logicalState_CNOT v a b
