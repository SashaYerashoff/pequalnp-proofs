import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_7612 :
    (let fits := fun (a b : Fin 3) =>
      ∃ x2 x3 x4 x5 : Fin 3,
        (6 : Nat).testBit b.val = true ∧ (6 : Nat).testBit x3.val = true ∧
        (3 : Nat).testBit x4.val = true ∧ (3 : Nat).testBit x5.val = true ∧
        a ≠ x4 ∧ a ≠ x5 ∧ b ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4 ∧ x4 ≠ x5
    ∀ a b : Fin 3, fits a b ↔ (384 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide
