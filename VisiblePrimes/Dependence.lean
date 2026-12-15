module

public import VisiblePrimes.Third

/-! # Sharp quadratic order of the dependence on the mark -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

variable {n p : ℕ} {s x y : ℝ}

theorem erasure_nn {ι : Type} [Fintype ι] (s : ℝ) (P : ι → ℕ) :
    0≤erasureCost s P := tv_nn _ _


/-- The same mark cost works at any finite cutoff before normalization. -/
theorem erasure_bracket (hs : 0<s) (hu : s≤1/44) (hn : 3≤n) :
    s/36 ≤ erasureCost s (sites n)*markCount s n ∧
    erasureCost s (sites n)*markCount s n ≤ 72*s := by
  let : Nonempty ↥(panel n) := ⟨⟨3,panel_three hn⟩⟩
  have hc : 0<markCount s n := by
    rw [←panel_total]
    exact sum_pos (fun i _ => mark_pos (sites_mem n i) hs.le) univ_nonempty
  rw [panel_price hs.le hn,div_mul_cancel₀ _ hc.ne']
  refine ⟨(third_mark hs.le hu).trans ?_,
    erasure_sum hs.le _ (fun _ h => (mem_filter.mp h).2)⟩
  exact single_le_sum (fun p hp =>
    mul_nonneg (mark_pos (mem_filter.mp hp).2 hs.le).le
      (inclusion_range (mem_filter.mp hp).2 hs.le).1) (panel_three hn)

/-- Sharp order. Whenever the exponential tail is at most one quarter,
the true distance is quadratic in s, uniformly in the cutoff. -/
theorem erasure_order (hs : 0<s) (hu : s≤1/88) (hn : 3≤n) (hd : damp s n≤1/4) :
    s^2/45 ≤ erasureCost s (sites n) ∧ erasureCost s (sites n) ≤ 144*s^2 := by
  obtain ⟨h1,h2⟩ := erasure_bracket hs (by linarith) hn
  obtain ⟨h3,h4⟩ := abs_le.mp (mark_uniform hs.le (by omega : 0<n))
  have h5 : 1/2≤s*markCount s n := by linarith
  have h6 : s*markCount s n≤5/4 := by linarith [damp_pos s n]
  have h0 : 0≤erasureCost s (sites n) := erasure_nn _ _
  constructor
  · linarith [mul_le_mul_of_nonneg_left h6 h0,mul_le_mul_of_nonneg_left h1 hs.le]
  linarith [mul_le_mul_of_nonneg_left h5 h0,mul_le_mul_of_nonneg_left h2 hs.le]

end
end VisiblePrimes
end
