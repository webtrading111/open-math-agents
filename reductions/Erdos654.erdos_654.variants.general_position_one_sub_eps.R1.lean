import FormalConjectures.ErdosProblems.«654»

/-!
Reduction for `Erdos654.erdos_654.variants.general_position_one_sub_eps` (`R1`).
-/

-- Reduction Erdos654.erdos_654.variants.general_position_one_sub_eps.R1
-- Credit: @webtrading111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1

open Filter Finset EuclideanGeometry

def H1 : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n →
      InGeneralPosition A →
      (1 - ε) * (n : ℝ) ^ 2 < ∑ x ∈ A, (distinctDistancesFrom A x : ℝ)) →
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n →
      InGeneralPosition A →
      ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n →
      InGeneralPosition A →
      (1 - ε) * (n : ℝ) ^ 2 < ∑ x ∈ A, (distinctDistancesFrom A x : ℝ)

theorem main : H1 → H2 → type_of% @Erdos654.erdos_654.variants.general_position_one_sub_eps :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1
