import FormalConjectures.ErdosProblems.«961»

/-!
# Upper bound `f(k) < 3 k / log k` (Erdős 1955)

Reduces `Erdos961.erdos_961.variants.erdos_upper_bound` to:
- `H1`: Chebyshev's upper bound `π(k) ≤ 1.4 * k / log k` for sufficiently large `k`.
- `H2`: The small-`m` regime `k + 1 ≤ m < n^2` for `n = ⌊2.9 * k / log k⌋`.

The large-`m` regime (`m ≥ n^2`) is proved here via the Erdős–Selfridge `p`-adic valuation
product argument: removing one element maximizing `v_p(i)` per prime `p ≤ k` leaves
`S ⊆ [m, m + n)` with `(∏ i ∈ S, i) ∣ (n - 1)!`, forcing `m < n^2`.
-/

namespace OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1

open Filter Real Finset

private lemma card_filter_dvd_Ico_sub_one_le {m n d : ℕ} (hd : 0 < d) {x₀ : ℕ}
    (hx₀ : x₀ ∈ Finset.Ico m (m + n)) (hdx₀ : d ∣ x₀) :
    ((Finset.Ico m (m + n)).filter (fun x => x ≠ x₀ ∧ d ∣ x)).card ≤ (n - 1) / d := by
  let S := (Finset.Ico m (m + n)).filter (fun x => x ≠ x₀ ∧ d ∣ x)
  change S.card ≤ (n - 1) / d
  by_cases hS : S.Nonempty
  · let T := S ∪ {x₀}
    have hT_sub : T ⊆ Finset.Ico m (m + n) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxx₀
      · exact (Finset.mem_filter.mp hxS).1
      · rw [Finset.mem_singleton.mp hxx₀]; exact hx₀
    have hx₀_not_S : x₀ ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hT_card : T.card = S.card + 1 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hx₀_not_S),
        Finset.card_singleton]
    have hT_dvd : ∀ x ∈ T, d ∣ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxx₀
      · exact (Finset.mem_filter.mp hxS).2.2
      · rw [Finset.mem_singleton.mp hxx₀]; exact hdx₀
    have hT_ne : T.Nonempty := ⟨x₀, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    obtain ⟨a, ha, hamin⟩ := T.exists_min_image id hT_ne
    obtain ⟨b, hb, hbamax⟩ := T.exists_max_image id hT_ne
    have h_inj : Set.InjOn (· / d) (T : Set ℕ) := by
      intro x hx y hy hxy
      obtain ⟨kx, rfl⟩ := hT_dvd x hx
      obtain ⟨ky, rfl⟩ := hT_dvd y hy
      simp only [Nat.mul_div_cancel_left _ hd] at hxy
      rw [hxy]
    have h_img : T.image (· / d) ⊆ Finset.Icc (a / d) (b / d) := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (hamin x hx), Nat.div_le_div_right (hbamax x hx)⟩
    have hab_div : a / d ≤ b / d := Nat.div_le_div_right (hamin b hb)
    have h_le : T.card ≤ b / d - a / d + 1 := by
      calc T.card = (T.image (· / d)).card := (Finset.card_image_of_injOn h_inj).symm
        _ ≤ (Finset.Icc (a / d) (b / d)).card := Finset.card_le_card h_img
        _ = b / d - a / d + 1 := by rw [Nat.card_Icc]; omega
    obtain ⟨ka, hka⟩ := hT_dvd a ha
    obtain ⟨kb, hkb⟩ := hT_dvd b hb
    have hba_div : b / d - a / d = (b - a) / d := by
      rw [hka, hkb, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ hd,
        Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
    have ha_mem := Finset.mem_Ico.mp (hT_sub ha)
    have hb_mem := Finset.mem_Ico.mp (hT_sub hb)
    have hba_le : b - a ≤ n - 1 := by omega
    have hdiv_le : (b - a) / d ≤ (n - 1) / d := Nat.div_le_div_right hba_le
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma padicValNat_le_card_pow_dvd {p x B : ℕ} (_hp : p.Prime) (hx : 0 < x)
    (hB : x < p ^ (B + 1)) :
    padicValNat p x ≤ (Finset.Icc 1 B).sum (fun a => if p ^ a ∣ x then 1 else 0) := by
  have hle : padicValNat p x ≤ B := by
    by_contra! hgt
    have hdvd : p ^ (B + 1) ∣ x :=
      (pow_dvd_pow p hgt).trans (pow_padicValNat_dvd)
    exact absurd (Nat.le_of_dvd hx hdvd) (not_le_of_gt hB)
  have hsub : Finset.Icc 1 (padicValNat p x) ⊆ (Finset.Icc 1 B).filter (fun a => p ^ a ∣ x) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc]
    have ha' := Finset.mem_Icc.mp ha
    exact ⟨⟨ha'.1, ha'.2.trans hle⟩, (pow_dvd_pow p ha'.2).trans pow_padicValNat_dvd⟩
  calc padicValNat p x = (Finset.Icc 1 (padicValNat p x)).card := by simp
    _ ≤ ((Finset.Icc 1 B).filter (fun a => p ^ a ∣ x)).card := Finset.card_le_card hsub
    _ = (Finset.Icc 1 B).sum (fun a => if p ^ a ∣ x then 1 else 0) := by
      rw [Finset.card_filter]

/-- Chebyshev's upper bound `π(k) ≤ 1.4 * k / log k` for all sufficiently large `k`. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, (Nat.primeCounting k : ℝ) ≤ 1.4 * (k : ℝ) / Real.log k

/-- Small-`m` regime (`k + 1 ≤ m < n^2`) for `n = ⌊2.9 * k / log k⌋`. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let n := Nat.floor (2.9 * (k : ℝ) / Real.log k)
    ∀ m : ℕ, k + 1 ≤ m → m < n ^ 2 →
      ∃ i ∈ Set.Ico m (m + n), i ∉ Nat.smoothNumbers (k + 1)

open scoped Classical in
theorem main : H1 → H2 → type_of% @Erdos961.erdos_961.variants.erdos_upper_bound := by
  intro hpi hsmall
  have hlog_pos : ∀ᶠ k : ℕ in atTop, 0 < Real.log k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hdiv_ge : ∀ᶠ k : ℕ in atTop, 20 ≤ (k : ℝ) / Real.log k := by
    filter_upwards [eventually_ge_atTop 1600, hlog_pos] with k hk hlog
    have hsqrt_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
    have hlog_le : Real.log k ≤ 2 * Real.sqrt k := by
      have h1 : Real.log (Real.sqrt k) ≤ Real.sqrt k - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log k = 2 * Real.log (Real.sqrt k) := by
        rw [← Real.log_rpow hsqrt_pos, show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast,
          Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ k))]
      linarith
    have hsqrt_ge : (40 : ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (by omega : 40 ^ 2 ≤ k)
    rw [le_div_iff₀ hlog]
    have hmul : (20 : ℝ) * Real.log k ≤ 40 * Real.sqrt k := by linarith
    have hsq : 40 * Real.sqrt k ≤ Real.sqrt k * Real.sqrt k :=
      mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
    have hkk : Real.sqrt k * Real.sqrt k = (k : ℝ) :=
      Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ k))
    linarith
  have hn_large : ∀ᶠ k : ℕ in atTop,
      2 * (Nat.floor (2.9 * (k : ℝ) / Real.log k) - (Nat.primeCounting k : ℝ)) >
        (Nat.floor (2.9 * (k : ℝ) / Real.log k) : ℝ) ∧
      1 ≤ Nat.floor (2.9 * (k : ℝ) / Real.log k) := by
    filter_upwards [hpi, hlog_pos, hdiv_ge] with k hk_pi hk_log hk_div
    set n := Nat.floor (2.9 * (k : ℝ) / Real.log k)
    have hn_gt : 2.9 * (k : ℝ) / Real.log k - 1 < n := Nat.sub_one_lt_floor _
    have hdiv_eq : 2.9 * (k : ℝ) / Real.log k = 2.9 * ((k : ℝ) / Real.log k) := by ring
    have hn1 : 1 ≤ n := by
      have hlt : (0 : ℝ) < n := by linarith
      exact Nat.pos_of_ne_zero (by intro h0; rw [h0] at hlt; simp at hlt)
    refine ⟨?_, hn1⟩
    have hle_n : (n : ℝ) ≤ 2.9 * (k : ℝ) / Real.log k := Nat.floor_le (by positivity)
    have hdiv_eq2 : 1.4 * (k : ℝ) / Real.log k = 1.4 * ((k : ℝ) / Real.log k) := by ring
    linarith
  filter_upwards [hpi, hsmall, hlog_pos, hn_large, eventually_ge_atTop 2] with
      k hk_pi hk_small hk_log ⟨hn_half, hn1⟩ hk2
  set n := Nat.floor (2.9 * (k : ℝ) / Real.log k)
  have hk_pos : 0 < k := by omega
  have hprop : Erdos961.Erdos961Prop k n := by
    intro m hm
    by_cases hm_lt : m < n ^ 2
    · exact hk_small m hm hm_lt
    · have hm_ge : n ^ 2 ≤ m := Nat.le_of_not_lt hm_lt
      by_contra! h_all_smooth
      let I := Finset.Ico m (m + n)
      have hI_ne : I.Nonempty := ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      let P := Nat.primesLE k
      have hP_card : P.card = Nat.primeCounting k := Nat.primesLE_card_eq_primeCounting k
      have hI_pos : ∀ i ∈ I, 0 < i := by
        intro i hi
        have := (Finset.mem_Ico.mp hi).1
        omega
      have hex_max : ∀ p ∈ P, ∃ i₀ ∈ I, ∀ i ∈ I, padicValNat p i ≤ padicValNat p i₀ :=
        fun p _ => I.exists_max_image (padicValNat p) hI_ne
      choose ip hip_mem hip_max using fun p (hp : p ∈ P) => hex_max p hp
      let Del : Finset ℕ := P.attach.image (fun p => ip p.1 p.2)
      have hDel_card : Del.card ≤ P.card := by
        calc Del.card ≤ P.attach.card := Finset.card_image_le
          _ = P.card := Finset.card_attach
      let S := I \ Del
      have hDel_le : Del.card ≤ Nat.primeCounting k := hDel_card.trans hP_card.le
      have hS_card : n - Nat.primeCounting k ≤ S.card := by
        change n - Nat.primeCounting k ≤ (I \ Del).card
        have hI_card : I.card = n := by simp [I]
        have hsub := Finset.card_sdiff_add_card_inter I Del
        have hinter : (I ∩ Del).card ≤ Del.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hprod_pos : 0 < ∏ i ∈ S, i :=
        Finset.prod_pos (fun i hi => hI_pos i (Finset.sdiff_subset hi))
      have hprod_dvd : (∏ i ∈ S, i) ∣ (n - 1).factorial := by
        rw [← Nat.factorization_le_iff_dvd hprod_pos.ne' (Nat.factorial_pos _).ne']
        intro p
        by_cases hpP : p ∈ P
        · have hp : p.Prime := Nat.prime_of_mem_primesLE hpP
          have : Fact p.Prime := ⟨hp⟩
          rw [Nat.factorization_prod (fun i hi => (hI_pos i (Finset.sdiff_subset hi)).ne')]
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_def _ hp]
          let B := max (Nat.log p (m + n)) (Nat.log p (n - 1))
          have hI_lt : ∀ i ∈ I, i < p ^ (B + 1) := by
            intro i hi
            have h1 : i < m + n := (Finset.mem_Ico.mp hi).2
            have h2 : m + n < p ^ (Nat.log p (m + n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
            have h3 : p ^ (Nat.log p (m + n) + 1) ≤ p ^ (B + 1) :=
              Nat.pow_le_pow_right hp.pos (by omega)
            omega
          have hsum_le : ∑ i ∈ S, padicValNat p i ≤
              ∑ i ∈ S, (Finset.Icc 1 B).sum (fun a => if p ^ a ∣ i then 1 else 0) :=
            Finset.sum_le_sum (fun i hi =>
              padicValNat_le_card_pow_dvd hp (hI_pos i (Finset.sdiff_subset hi))
                (hI_lt i (Finset.sdiff_subset hi)))
          rw [Finset.sum_comm] at hsum_le
          let x₀ := ip p hpP
          have hx₀_mem : x₀ ∈ I := hip_mem p hpP
          have hx₀_del : x₀ ∈ Del := Finset.mem_image.mpr ⟨⟨p, hpP⟩, Finset.mem_attach _ _, rfl⟩
          have hS_sub_ne : S ⊆ I.filter (· ≠ x₀) := by
            intro i hi
            rw [Finset.mem_sdiff] at hi
            exact Finset.mem_filter.mpr ⟨hi.1, fun heq => hi.2 (heq ▸ hx₀_del)⟩
          have hterm_le : ∀ a ∈ Finset.Icc 1 B,
              (∑ i ∈ S, (if p ^ a ∣ i then 1 else 0)) ≤ (n - 1) / p ^ a := by
            intro a _
            by_cases hpa_x₀ : p ^ a ∣ x₀
            · have hle1 : (∑ i ∈ S, (if p ^ a ∣ i then 1 else 0)) ≤
                  (I.filter (fun i => i ≠ x₀ ∧ p ^ a ∣ i)).card := by
                rw [← Finset.card_filter]
                apply Finset.card_le_card
                intro i hi
                rw [Finset.mem_filter] at hi ⊢
                exact ⟨(Finset.mem_filter.mp (hS_sub_ne hi.1)).1,
                  (Finset.mem_filter.mp (hS_sub_ne hi.1)).2, hi.2⟩
              exact hle1.trans (card_filter_dvd_Ico_sub_one_le (pow_pos hp.pos a) hx₀_mem hpa_x₀)
            · have hnone : ∀ i ∈ S, ¬ p ^ a ∣ i := by
                intro i hi hdvd
                have hiI : i ∈ I := Finset.sdiff_subset hi
                have ha_le : a ≤ padicValNat p i :=
                  (padicValNat_dvd_iff_le (hI_pos i hiI).ne').mp hdvd
                have ha_le0 : a ≤ padicValNat p x₀ := ha_le.trans (hip_max p hpP i hiI)
                exact hpa_x₀ ((pow_dvd_pow p ha_le0).trans pow_padicValNat_dvd)
              have : (∑ i ∈ S, (if p ^ a ∣ i then 1 else 0)) = 0 :=
                Finset.sum_eq_zero (fun i hi => if_neg (hnone i hi))
              rw [this]; exact Nat.zero_le _
          have hfac_lt : Nat.log p (n - 1) < B + 1 :=
            Nat.lt_succ_of_le (le_max_right _ _)
          have hsum_dvd : (Finset.Icc 1 B).sum (fun a => (n - 1) / p ^ a) ≤
              padicValNat p (n - 1).factorial := by
            rw [padicValNat_factorial hfac_lt]
            apply Finset.sum_le_sum_of_subset
            intro a ha
            rw [Finset.mem_Icc] at ha
            rw [Finset.mem_Ico]
            omega
          exact (hsum_le.trans (Finset.sum_le_sum hterm_le)).trans hsum_dvd
        · by_cases hp : p.Prime
          · have hpk : k + 1 ≤ p := by
              by_contra! hle
              exact hpP (Nat.mem_primesLE.mpr ⟨by omega, hp⟩)
            have hndvd : ¬ p ∣ ∏ i ∈ S, i := by
              intro hdvd
              obtain ⟨i, hiS, hpi⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
              have hi_smooth : i ∈ Nat.smoothNumbers (k + 1) :=
                h_all_smooth i (Finset.mem_Ico.mp (Finset.sdiff_subset hiS))
              rw [Nat.mem_smoothNumbers] at hi_smooth
              have hlt : p < k + 1 :=
                hi_smooth.2 p (Nat.mem_primeFactorsList (hI_pos i (Finset.sdiff_subset hiS)).ne' |>.mpr ⟨hp, hpi⟩)
              omega
            rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
            exact Nat.zero_le _
          · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
            exact Nat.zero_le _
      have hprod_le : ∏ i ∈ S, i ≤ (n - 1).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) hprod_dvd
      have hfac_le : (n - 1).factorial ≤ n ^ n := by
        calc (n - 1).factorial ≤ n.factorial := Nat.factorial_le (by omega)
          _ ≤ n ^ n := Nat.factorial_le_pow n
      have hm_pow_le : m ^ S.card ≤ ∏ i ∈ S, i := by
        calc m ^ S.card = ∏ _i ∈ S, m := by simp
          _ ≤ ∏ i ∈ S, i := Finset.prod_le_prod' (fun i hi => (Finset.mem_Ico.mp (Finset.sdiff_subset hi)).1)
      have hpow_le : (n ^ 2) ^ S.card ≤ n ^ n := by
        calc (n ^ 2) ^ S.card ≤ m ^ S.card := Nat.pow_le_pow_left hm_ge _
          _ ≤ ∏ i ∈ S, i := hm_pow_le
          _ ≤ (n - 1).factorial := hprod_le
          _ ≤ n ^ n := hfac_le
      rw [← pow_mul] at hpow_le
      have h2S_gt : n < 2 * S.card := by
        have h1 : (n : ℝ) < 2 * (S.card : ℝ) := by
          have hS_real : (n : ℝ) - (Nat.primeCounting k : ℝ) ≤ S.card := by
            have : n - Nat.primeCounting k ≤ S.card := hS_card
            have hle : (n : ℝ) - (Nat.primeCounting k : ℝ) ≤ ((n - Nat.primeCounting k : ℕ) : ℝ) := by
              by_cases hle' : Nat.primeCounting k ≤ n
              · rw [Nat.cast_sub hle']
              · push Not at hle'
                rw [Nat.sub_eq_zero_of_le hle'.le]
                simp; linarith
            exact hle.trans (by exact_mod_cast this)
          linarith
        exact_mod_cast h1
      have hn_gt1 : 1 < n := by
        by_contra! hle
        have hneq : n = 1 := by omega
        rw [hneq] at hn_half
        have hp2 : 1 ≤ Nat.primeCounting k := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          exact Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hk2, Nat.prime_two⟩⟩
        have : (1 : ℝ) ≤ Nat.primeCounting k := by exact_mod_cast hp2
        norm_num at hn_half
        linarith
      have hpow_lt : n ^ n < n ^ (2 * S.card) :=
        Nat.pow_lt_pow_right hn_gt1 h2S_gt
      omega
  have hf_le : Erdos961.f k ≤ n := by
    simp only [Erdos961.f, dif_pos hk_pos]
    exact Nat.find_le hprop
  have hn_lt : (n : ℝ) < 3 * (k : ℝ) / Real.log k := by
    have h1 : (n : ℝ) ≤ 2.9 * (k : ℝ) / Real.log k := Nat.floor_le (by positivity)
    have h2 : 2.9 * (k : ℝ) / Real.log k < 3 * (k : ℝ) / Real.log k := by
      apply div_lt_div_of_pos_right _ hk_log
      have : (0 : ℝ) < k := by exact_mod_cast hk_pos
      linarith
    exact lt_of_le_of_lt h1 h2
  exact lt_of_le_of_lt (by exact_mod_cast hf_le) hn_lt

end OMA.R_Erdos961_erdos_961_variants_erdos_upper_bound_R1
