module

public import VisiblePrimes.Profile

/-! # A finite error bound for the converse, uniform down to scale zero -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

open ProbabilityTheory

theorem centered_norm (w K : ι → ℝ) (m h r : ℝ) (hs : 0<S) :
    ‖signal (fun i => (w i:ℂ)) (fun i => h*K i) r‖ =
    ‖signal (fun i => (w i:ℂ)) (standardize K m S) (h*S*r)‖ := by
  have he (i : ι) : wave (h*K i) r = wave (standardize K m S i) (h*S*r)*wave (h*m) r := by
    rw [wave,wave,wave,←Complex.exp_add,←add_mul,←Complex.ofReal_add]
    unfold standardize
    congr 3
    field_simp
    ring
  simp only [signal,he,←mul_assoc,←sum_mul,norm_mul,wave_norm,mul_one]

theorem pointwise_profile (hw : Law w) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (hR : 0≤R) (c r : ℝ) (hr : |r|≤1) :
    |‖signal (fun i => (w i:ℂ)) (fun i => h*K i) r‖^2-exp (-(c*r)^2)| ≤
      8*tails normal R+(8+4*R*(h*S))*ε+|(h*S)^2-c^2| := by
  rw [centered_norm w K m h r hs]
  apply (abs_sub_le _ (exp (-(h*S*r)^2)) _).trans
  refine add_le_add ?_ (profile_lip _ _ _ hr)
  rw [←gaussian_power]
  apply (square_lip _ _ (signal_unit hw _ _) (norm_charFun_le_one _)).trans
  have he := (abs_nonneg _).trans (hK 0)
  have hl : |h*S*r| ≤ h*S := by
    rw [abs_mul,abs_of_pos (mul_pos hh hs)]
    exact mul_le_of_le_one_right (mul_pos hh hs).le hr
  linarith [fourier_test hw hK (h*S*r) hR,
    mul_le_mul_of_nonneg_right hl (mul_nonneg hR he)]

/-- Bounded-scale comparison with the exact integral, for any target c and radius R. -/
theorem window_profile (hw : Law w) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (hR : 0≤R) (c : ℝ) :
    |window w K (fun _ => 1) 0 h-profile c| ≤
      8*tails normal R+(8+4*R*(h*S))*ε+|(h*S)^2-c^2| := by
  let f (r : ℝ) := ‖signal (fun i => (w i:ℂ)) (fun i => h*K i) r‖^2
  let g (r : ℝ) := exp (-(c*r)^2)
  have hf : Continuous f := (signal_cont _ _).norm.pow _
  have hg : Continuous g := by unfold g;fun_prop
  rw [central_window _ _ hh,central,energy,profile_full,←sub_div,abs_div,
    abs_of_pos (two_pos : (0:ℝ)<2),div_le_iff₀ two_pos]
  change |(∫ r in (-1:ℝ)..1,f r) - (∫ r in (-1:ℝ)..1,g r)| ≤ _
  have h1 : (-1:ℝ)≤1 := by norm_num
  rw [←intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs h1).trans
  refine (intervalIntegral.integral_mono_on h1 ((hf.sub hg).abs.intervalIntegrable _ _)
    intervalIntegrable_const (fun r hr => pointwise_profile hw hh hs hK hR c r
      (abs_le.mpr hr))).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by ring)

end
end VisiblePrimes
end
