import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndromeRead

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped BigOperators

/-- Product of the independent syndrome ancilla ciphertext columns in the
basis chart used by the actual 78-packet register. -/
noncomputable def syndromeFreshColumn {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 3, encrypt π ((syndromeReportKeys keys).2 j c)
    (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)) (x j c) ()) *
  (∏ j : Fin 3, ∏ c : Fin 9, encrypt π ((syndromeReportKeys keys).1 j c)
    (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) (z j c) ())

/-- Evaluate a loaded syndrome basis amplitude as independent initialized
ancillas times the original 42-packet ciphertext value. -/
theorem initializedSyndrome_cipher_apply {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (φ : Qubits 42 → Ref → ℂ) (a : RegisterBasis v 78) (r : Ref) :
    let w := syndromeRegisterBasis (Report v) a
    encodeRegister v 78 π keys (initializedSyndromeState φ) a r =
      encodeRegister v 42 π (syndromeDataKeys keys) φ w.1 r * syndromeFreshColumn π keys w.2.1 w.2.2 := by
  intro w
  let S := syndromeRegisterBasis (Report v)
  let x := (∏ j : Fin 3, ∏ c : Fin 3, encrypt π ((syndromeReportKeys keys).2 j c)
    (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)) (w.2.1 j c) ())
  let z := (∏ j : Fin 3, ∏ c : Fin 9, encrypt π ((syndromeReportKeys keys).1 j c)
    (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) (w.2.2 j c) ())
  let d := encodeRegister v 42 π (syndromeDataKeys keys) φ w.1 r
  have hS : S.symm (w.1,w.2.1,w.2.2) = a := S.symm_apply_apply a
  calc
    _ = encodeRegister v 78 π keys (initializedSyndromeState φ) (S.symm (w.1,w.2.1,w.2.2)) r :=
      congrArg (fun b => encodeRegister v 78 π keys (initializedSyndromeState φ) b r) hS.symm
    _ = d * x * z := initializedSyndrome_cipher_product (v := v) (Ref := Ref) π keys φ w.1 w.2.1 w.2.2 r
    _ = d * (x * z) := mul_assoc _ _ _

end QSampVerif.TriorthogonalCCZ
