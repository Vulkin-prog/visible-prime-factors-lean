module

public import VisiblePrimes.Averages

/-! # Uniform vanishing and convergence in mean to the exact bounded-scale profile -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section


variable {d n : ℕ → ℕ} {q e : ∀ j,Fin (d j) → ℝ}
variable {p K : ∀ j,Fin (d j) → Fin (n j) → ℝ}
variable {m S h : ℕ → ℝ}

/-- Corollary 6.2, large windows. Both sample and row counts may vary.
Only the conditional Kolmogorov input is needed. -/
theorem widening (hq : ∀ j,Law (q j)) (hp : ∀ j a,Law (p j a))
    (hh : ∀ j,0<h j) (hs : ∀ j,0<S j)
    (hK : ∀ j a,ApproxNormal (p j a) (standardize (K j a) (m j) (S j)) (e j a))
    (he : Tendsto (fun j => ∑ a,q j a*e j a) atTop (𝓝 0))
    (hl : Tendsto (fun j => h j*S j) atTop atTop) :
    Tendsto (fun j => ∑ a,q j a*worst (p j a) (K j a) (h j)) atTop (𝓝 0) := by
  have hu := ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop hl).add (he.const_mul 20)
  simp only [mul_zero,add_zero] at hu
  exact squeeze_zero (fun j => sum_nonneg fun a _ =>
    mul_nonneg ((hq j).1 a) (worst_nn (hp j a) _ (hh j)))
    (fun j => averaged_rate (hq j) (hp j) (hh j) (hs j) (hK j)) hu

/-- Corollary 6.2, bounded scales including zero. The absolute value is inside
the row average, and the limit is the strictly positive profile in the paper. -/
theorem bounded_scale (hq : ∀ j,Law (q j)) (hp : ∀ j a,Law (p j a))
    (hh : ∀ j,0<h j) (hs : ∀ j,0<S j)
    (hK : ∀ j a,ApproxNormal (p j a) (standardize (K j a) (m j) (S j)) (e j a))
    (he : Tendsto (fun j => ∑ a,q j a*e j a) atTop (𝓝 0))
    (c : ℝ) (hl : Tendsto (fun j => h j*S j) atTop (𝓝 c)) :
    Tendsto (fun j => ∑ a,q j a*|window (p j a) (K j a) (fun _ => 1) 0 (h j)-profile c|)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨R,hR,hsmall⟩ := normal_cutoff hδ
  have ht := ((tendsto_const_nhds (x:=8*tails normal R)).add
    (((hl.pow 2).sub_const (c^2)).abs)).add (((hl.const_mul (4*R)).const_add 8).mul he)
  simp only [sub_self,abs_zero,add_zero,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hsmall)] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun a _ =>
    mul_nonneg ((hq j).1 a) (abs_nonneg _))]
  exact (averaged_profile (hq j) (hp j) (hh j) (hs j) (hK j) hR c).trans_lt hj

end
end VisiblePrimes
end
