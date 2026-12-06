import FormalConjectures.ErdosProblems.«1055»

/-!
Reduction for `Erdos1055.erdos_1055.variants.selfridge_limit` (`R1`).
-/

-- Reduction Erdos1055.erdos_1055.variants.selfridge_limit.R1
-- Credit: @webtrading111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1055_erdos_1055_variants_selfridge_limit_R1

def H1 : Prop :=
  (∃ M : ℝ, 1 ≤ M ∧ ∀ r : ℕ+, ∃ q : ℕ, q.Prime ∧ Erdos1055.IsOfClass r q ∧
    (q : ℝ) ≤ M ^ (r : ℕ)) →
  ∃ M, ∀ r, (Erdos1055.p r : ℝ) ^ (1 / r : ℝ) ≤ M

def H2 : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ r : ℕ+, ∃ q : ℕ, q.Prime ∧ Erdos1055.IsOfClass r q ∧
    (q : ℝ) ≤ M ^ (r : ℕ)

theorem main : H1 → H2 → type_of% @Erdos1055.erdos_1055.variants.selfridge_limit :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1055_erdos_1055_variants_selfridge_limit_R1
