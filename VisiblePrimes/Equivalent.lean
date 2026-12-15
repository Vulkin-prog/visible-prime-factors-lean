module

public import VisiblePrimes.Constant

/-! # Equivalent valid without a relation between the two parameters -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

variable {n p : ℕ} {s x y : ℝ}

variable {u : ℕ → ℝ} {N : ℕ → ℕ}

theorem moving_marks (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => markCount (u j) (N j)) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually (eventually_gt_atTop (x+22)))).exists
  have he : Tendsto (fun j => log k*damp (u j) k) atTop (𝓝 (log k)) := by
    have ht : Tendsto (fun j => damp (u j) k) atTop (𝓝 1) := by
      simpa only [damp,neg_zero,zero_mul,exp_zero] using!
        (Real.continuous_exp.tendsto _).comp (h.neg.mul_const (log k))
    simpa using ht.const_mul (log k)
  filter_upwards [he.eventually (lt_mem_nhds hk'),hN.eventually (eventually_ge_atTop k)]
    with j hj hj'
  apply le_trans _ (mark_mono (hu j).le hj')
  apply le_of_mul_le_mul_left _ (hu j)
  linarith [(abs_le.mp (mark_uniform (hu j).le hk)).1,
    (le_div_iff₀ (hu j)).mp (slope_bound (hu j) k).1,mul_lt_mul_of_pos_left hj (hu j)]

theorem normalizing_ratio (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (1-damp (u j) (N j))/(u j*markCount (u j) (N j)))
      atTop (𝓝 1) := by
  have hM := moving_marks hu h hN
  have hx := (tendsto_const_nhds (x:=(22:ℝ))).div_atTop hM
  apply Metric.tendsto_nhds.mpr
  intro d hd
  filter_upwards [hx.eventually (gt_mem_nhds hd),hM.eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_gt_atTop 0)] with j hj hm hn
  have hp := mul_pos (hu j) hm
  rw [Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
  apply lt_of_le_of_lt _ hj
  rw [div_le_div_iff₀ hp hm]
  linarith [mul_le_mul_of_nonneg_right (mark_uniform (hu j).le hn) hm.le]

/-- Exact leading constant for the cost of treating the mark and the unmarked pool
as independent. This also covers cutoffs below the critical scale. -/
theorem erasure_equivalent (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => erasureCost (u j) (sites (N j)) *
      (1-damp (u j) (N j))/u j^2) atTop (𝓝 priceConstant) := by
  have ht := (moving_fee hu h hN).mul (normalizing_ratio hu h hN)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_ge_atTop 3)] with j hj
  rw [panel_price (hu j).le hj]
  simp only [fee,←sum_div]
  ring

end
end VisiblePrimes
end
