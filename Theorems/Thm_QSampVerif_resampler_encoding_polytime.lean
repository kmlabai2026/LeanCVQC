import Definitions.Def_QSampVerif_Resampler

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- Classical uniformity for the resampler in Lemma 14.1. For a target circuit with `n` wires
and `m` output wires, append `m+1` input wires and reuse the first as the output flag. Since the
target wire indices stay unchanged, the original circuit and output wire fields can be copied.
The polynomial time claim concerns the binary string transform in the finite stack machine model
used by `PolyTimeComputable`. -/
theorem resampler_encoding_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ C : TargetCircuit, C.Valid →
        f C.encode = tup [unary (C.n + (C.outW.length + 1)),
          tup (List.ofFn fun j : Fin (C.outW.length + 1) => unary (C.n + j.val)),
          encCirc C.circ, unary C.n, wireList C.outW] := by sorry

end QSampVerif
