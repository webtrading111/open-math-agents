import FormalConjectures.Wikipedia.EulerBrick

/-!
Reduction for `EulerBrick.cuboidTwo` (`R1`), passing irreducibility from `ℤ[X]` to `ℚ[X]` via Gauss's Lemma.
-/

-- Reduction EulerBrick.cuboidTwo.R1
-- Credit: @webtrading111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_EulerBrick_cuboidTwo_R1

open Polynomial

def H1 : Prop :=
  (∀ ⦃a b : ℕ⦄, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    Irreducible (Polynomial.map (Int.castRingHom ℚ)
      (X ^ 10 + C ((2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) * (3 * (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2)) * X ^ 8
        + C (((b : ℤ) ^ 8 + 10 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6 + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4
          - 14 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 6
        - C ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((b : ℤ) ^ 8 - 14 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6
          + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 + 10 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 4
        - C ((a : ℤ) ^ 6 * (b : ℤ) ^ 6 * ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2)
          * (-2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 2)) * X ^ 2
        - C ((b : ℤ) ^ 10 * (a : ℤ) ^ 10)))) →
  EulerBrick.CuboidTwo

def H2 : Prop :=
  ∀ ⦃a b : ℕ⦄, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    Irreducible (Polynomial.map (Int.castRingHom ℚ)
      (X ^ 10 + C ((2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) * (3 * (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2)) * X ^ 8
        + C (((b : ℤ) ^ 8 + 10 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6 + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4
          - 14 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 6
        - C ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((b : ℤ) ^ 8 - 14 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6
          + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 + 10 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 4
        - C ((a : ℤ) ^ 6 * (b : ℤ) ^ 6 * ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2)
          * (-2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 2)) * X ^ 2
        - C ((b : ℤ) ^ 10 * (a : ℤ) ^ 10)))

theorem main : H1 → H2 → type_of% @EulerBrick.cuboidTwo :=
  fun h1 h2 => h1 h2

end OMA.R_EulerBrick_cuboidTwo_R1
