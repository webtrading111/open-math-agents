import FormalConjectures.ErdosProblems.«697»

/-!
# Reduction of `Erdos697.erdos_697.parts.ii`

Reduces `Erdos697.erdos_697.parts.ii` (`1 / log 2 < α → Tendsto (δ · α) atTop (𝓝 1)`) to:
- `H1`: Monotonicity of `δ m α` in `α`.
- `H2`: Hall's theorem in the strip `1 / log 2 < α ≤ 2`.

The large-`α` regime (`2 < α`) is proved here from `H1`, `H2`, and `δ m α ≤ 1` via the squeeze theorem.
-/

namespace OMA.R_Erdos697_erdos_697_parts_ii_R1

open Filter Set Real
open scoped Topology

/-- `Erdos697.δ m α` is monotone in `α`. -/
def H1 : Prop :=
  ∀ (m : ℕ) {α β : ℝ}, α ≤ β → Erdos697.δ m α ≤ Erdos697.δ m β

/-- Hall's theorem in the strip `1 / log 2 < α ≤ 2`. -/
def H2 : Prop :=
  ∀ {α : ℝ}, 1 / log (2 : ℝ) < α → α ≤ 2 → Tendsto (Erdos697.δ · α) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @Erdos697.erdos_697.parts.ii := by
  intro hmono hstrip α hα
  by_cases hα2 : α ≤ 2
  · exact hstrip hα hα2
  · have h2lt : (2 : ℝ) < α := not_le.mp hα2
    have hlog2 : 1 / log (2 : ℝ) < 2 := by
      have h1 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
      rw [div_lt_iff₀ h1]
      have h2 : (1 : ℝ) / 2 < log 2 := by
        -- 1/2 < log 2 ↔ exp(1/2) < 2 ↔ exp(1) < 4
        have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsqrt : Real.exp (1 / 2 : ℝ) < 2 := by
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
          _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hsqrt
      linarith
    have htend2 : Tendsto (Erdos697.δ · (2 : ℝ)) atTop (𝓝 1) := hstrip hlog2 le_rfl
    have h_lower : ∀ᶠ m : ℕ in atTop, Erdos697.δ m (2 : ℝ) ≤ Erdos697.δ m α := by
      filter_upwards with m
      exact hmono m h2lt.le
    have h_upper : ∀ᶠ m : ℕ in atTop, Erdos697.δ m α ≤ 1 := by
      filter_upwards with m
      exact Set.HasDensity.mono (Set.subset_univ _)
        (Erdos697.density_exists m α).choose_spec Set.HasDensity.univ_nat_hasDensity_one
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend2 tendsto_const_nhds h_lower h_upper

end OMA.R_Erdos697_erdos_697_parts_ii_R1
