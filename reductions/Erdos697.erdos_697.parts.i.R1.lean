import FormalConjectures.ErdosProblems.«697»

/-!
# Reduction of `Erdos697.erdos_697.parts.i`

Splits `Erdos697.erdos_697.parts.i` (`α < 1 / log 2 → Tendsto (δ · α) atTop (𝓝 0)`) into:
- `H1`: The union-bound inequality `δ m α < (m ^ α + 1) / m` for `0 < m`.
- `H2`: The critical regime `1 ≤ α < 1 / log 2` (Hall 1992).

The elementary regime `α < 1` is proved here via the squeeze theorem from `H1`.
-/

namespace OMA.R_Erdos697_erdos_697_parts_i_R1

open Filter Set Real
open scoped Topology

/-- The elementary upper bound `δ m α < (m ^ α + 1) / m` for `m > 0`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (α : ℝ), 0 < m → Erdos697.δ m α < (m ^ α + 1) / m

/-- Hall's theorem in the remaining regime `1 ≤ α < 1 / log 2`. -/
def H2 : Prop :=
  ∀ {α : ℝ}, 1 ≤ α → α < 1 / log (2 : ℝ) → Tendsto (Erdos697.δ · α) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @Erdos697.erdos_697.parts.i := by
  intro hbound hhall α hα
  by_cases hα1 : α < 1
  · have h_nonneg : ∀ᶠ m : ℕ in atTop, (0 : ℝ) ≤ Erdos697.δ m α := by
      filter_upwards with m
      exact Set.HasDensity.nonneg (Erdos697.density_exists m α).choose_spec
    have h_upper : ∀ᶠ m : ℕ in atTop, Erdos697.δ m α ≤ ((m : ℝ) ^ (α - 1) + (m : ℝ)⁻¹) := by
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hlt := (hbound m α hm).le
      have heq : ((m : ℝ) ^ α + 1) / m = (m : ℝ) ^ (α - 1) + (m : ℝ)⁻¹ := by
        rw [add_div, Real.rpow_sub hm_pos, Real.rpow_one, one_div]
      exact hlt.trans_eq heq
    have h_tend_zero : Tendsto (fun m : ℕ => (m : ℝ) ^ (α - 1) + (m : ℝ)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (α - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).comp tendsto_natCast_atTop_atTop
          |>.congr (fun m => by simp)
      have h2 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend_zero h_nonneg h_upper
  · exact hhall (not_lt.mp hα1) hα

end OMA.R_Erdos697_erdos_697_parts_i_R1
