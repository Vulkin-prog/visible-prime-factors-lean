module

public import VisiblePrimes.Fubini

/-! # Kolmogorov control of the characteristic function -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

open ProbabilityTheory

theorem empirical_kernel (w A : ι → ℝ) (s t : ℝ) :
    (empirical w A s:ℂ)*slope t s = ∑ i,(w i:ℂ)*piece t (A i) s := by
  unfold empirical
  rw [Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold piece
  split <;> simp

theorem empirical_integrable (w A : ι → ℝ) (t R : ℝ) :
    Integrable (fun s => (empirical w A s:ℂ)*slope t s)
      (volume.restrict (Set.Ioc (-R) R)) := by
  simp_rw [empirical_kernel]
  exact integrable_finsetSum _ fun i _ => (piece_integrable _ _ _).const_mul _

theorem empirical_clip (hw : Law w) (A : ι → ℝ) (t R : ℝ) :
    ‖signal (fun i => (w i:ℂ)) A t - clipped (empirical w A) t R‖ ≤
      2*tails (empirical w A) R := by
  have h : signal (fun i => (w i:ℂ)) A t - clipped (empirical w A) t R =
      ∑ i,(w i:ℂ)*delta t R (A i) := by
    have he (i : ι) : wave (A i) t=wave t (A i) := by rw [wave,wave,mul_comm (A i)]
    simp only [signal,he,clipped,empirical_kernel,delta,mul_add,mul_sub,
      sum_add_distrib,sum_sub_distrib]
    rw [integral_finsetSum _ (fun i _ => (piece_integrable _ _ _).const_mul _),
      ←sum_mul,←Complex.ofReal_sum,hw.2,Complex.ofReal_one,one_mul]
    simp_rw [integral_const_mul]
    ring
  rw [h]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i,2*((if A i≤-R then w i else 0)+(w i-(if A i≤R then w i else 0))) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.1 i)]
      apply (mul_le_mul_of_nonneg_left (delta_bound t R (A i)) (hw.1 i)).trans
      split_ifs <;> exact le_of_eq (by ring)
    _ = _ := by rw [←mul_sum,sum_add_distrib,sum_sub_distrib,hw.2];rfl

theorem clipped_difference (hA : ApproxNormal w A ε) (t : ℝ) (hr : 0≤R) :
    ‖clipped (empirical w A) t R - clipped normal t R‖ ≤ 2*R*|t| *ε := by
  rw [clipped,clipped,sub_sub_sub_cancel_left,←integral_sub
    (normal_integrable t R) (empirical_integrable w A t R)]
  apply (norm_integral_le_of_norm_le
    (integrable_const (μ:=volume.restrict (Set.Ioc (-R) R)) (ε*|t|)) ?_).trans
  · rw [←intervalIntegral.integral_of_le (neg_le_self hr),intervalIntegral.integral_const,
      smul_eq_mul]
    exact le_of_eq (by ring)
  filter_upwards with s
  rw [←sub_mul,norm_mul,slope_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hA s) (abs_nonneg _)

/-- Fixed-frequency estimate with explicit loss in the truncation radius. -/
theorem fourier_test (hw : Law w) (hA : ApproxNormal w A ε) (t : ℝ) (hr : 0≤R) :
    ‖signal (fun i => (w i:ℂ)) A t - charFun (gaussianReal 0 1) t‖ ≤
      4*tails normal R+(4+2*R*|t|)*ε := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (clipped (empirical w A) t R) _).trans
  have hg := gaussian_clip t R
  rw [norm_sub_rev] at hg
  have he : tails (empirical w A) R ≤ tails normal R+2*ε := by
    unfold tails
    linarith [(abs_le.mp (hA R)).1,(abs_le.mp (hA (-R))).2]
  linarith [empirical_clip hw A t R,clipped_difference hA t hr,
    norm_sub_le_norm_sub_add_norm_sub (clipped (empirical w A) t R)
      (clipped normal t R) (charFun (gaussianReal 0 1) t)]

end
end VisiblePrimes
end
