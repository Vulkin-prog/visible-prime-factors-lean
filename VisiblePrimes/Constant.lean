module

public import VisiblePrimes.BasisData
public import VisiblePrimes.LocalLimit

/-! # A finite positive constant and simultaneous limits of the numerator -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem panel_mono {n m : ℕ} (h : n≤m) : panel n⊆panel m := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hc,hd⟩ := Nat.mem_primesLE.mp ha
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hc.trans h,hd⟩,hb⟩

theorem partial_mono : Monotone partialFee := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (panel_mono h) fun _ _ _ => sq_nonneg _

theorem fee_fixed {u : ℕ → ℝ} (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun j => ∑ p∈panel n,fee (u j) p) atTop (𝓝 (partialFee n)) :=
  tendsto_finsetSum _ fun _ hp => fee_limit hu h (mem_filter.mp hp).2

theorem partial_le (n : ℕ) : partialFee n ≤ 72 := by
  let u (j : ℕ) := 1/((j:ℝ)+1)
  have hu (j : ℕ) : 0<u j := by unfold u;positivity
  apply le_of_tendsto (fee_fixed hu tendsto_one_div_add_atTop_nhds_zero_nat n)
  filter_upwards with j
  simp only [fee,←sum_div]
  exact (div_le_iff₀ (hu j)).mpr (erasure_sum (hu j).le _ (fun p hp => (mem_filter.mp hp).2))

theorem price_bdd : BddAbove (Set.range partialFee) := by
  refine ⟨72,?_⟩
  rintro _ ⟨n,rfl⟩
  exact partial_le n

/-- Convergence of the odd-prime series. -/
theorem price_limit : Tendsto partialFee atTop (𝓝 priceConstant) := by
  exact tendsto_atTop_ciSup partial_mono price_bdd

theorem price_positive : 0<priceConstant := by
  apply lt_of_lt_of_le _ (le_ciSup price_bdd 3)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨3,panel_three le_rfl,by
    unfold localFee;norm_num;exact pow_pos (log_pos (by norm_num)) _⟩

/-- The cutoff only needs to diverge, in any relation to s. -/
theorem moving_fee {u : ℕ → ℝ} {N : ℕ → ℕ} (hu : ∀ j,0<u j)
    (h : Tendsto u atTop (𝓝 0)) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ∑ p∈panel (N j),fee (u j) p) atTop (𝓝 priceConstant) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup hx
    filter_upwards [(fee_fixed hu h n).eventually (lt_mem_nhds hn),
      hN.eventually (eventually_ge_atTop n)] with j hj hj'
    apply lt_of_lt_of_le hj
    refine sum_le_sum_of_subset_of_nonneg (panel_mono hj') fun p hp _ => ?_
    have he := (mem_filter.mp hp).2
    exact div_nonneg (mul_nonneg (mark_pos he (hu j).le).le
      (inclusion_range he (hu j).le).1) (hu j).le
  intro x hx
  filter_upwards with j
  exact lt_of_le_of_lt ((sum_le_sum fun p hp => fee_le (hu j) (mem_filter.mp hp).2).trans
    (le_ciSup price_bdd (N j))) hx

end
end VisiblePrimes
end
