import FormalConjectures.ErdosProblems.«1055»

/-!
Reduction for `Erdos1055.erdos_1055.variants.erdos_limit` (`R1`).
-/

-- Reduction Erdos1055.erdos_1055.variants.erdos_limit.R1
-- Credit: @webtrading111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1055_erdos_1055_variants_erdos_limit_R1

def H1 : Prop :=
  (∀ M : ℝ, 0 < M → ∀ᶠ r : ℕ+ in Filter.atTop, ∀ q : ℕ, q.Prime → Erdos1055.IsOfClass r q →
    M ^ (r : ℕ) ≤ (q : ℝ)) →
  Filter.atTop.Tendsto (fun r ↦ (Erdos1055.p r : ℝ) ^ (1 / r : ℝ)) Filter.atTop

def H2 : Prop :=
  ∀ M : ℝ, 0 < M → ∀ᶠ r : ℕ+ in Filter.atTop, ∀ q : ℕ, q.Prime → Erdos1055.IsOfClass r q →
    M ^ (r : ℕ) ≤ (q : ℝ)

theorem main : H1 → H2 → type_of% @Erdos1055.erdos_1055.variants.erdos_limit :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1055_erdos_1055_variants_erdos_limit_R1
