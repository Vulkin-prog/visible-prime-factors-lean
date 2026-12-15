module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Test

/-! # The bounded-scale profile and its continuity estimate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

open ProbabilityTheory

theorem profile_positive (c : ℝ) : 0<profile c := by
  exact intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun _ _ => (exp_pos _).le)
    ⟨0,⟨le_rfl,zero_le_one⟩,exp_pos _⟩

theorem profile_full (c : ℝ) :
    profile c = (∫ r in (-1:ℝ)..1,exp (-(c*r)^2))/2 := by
  let f (r : ℝ) := exp (-(c*r)^2)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (show Continuous f by unfold f;fun_prop).intervalIntegrable _ _
  have he : (∫ r in (-1:ℝ)..0,f r)=(∫ r in (0:ℝ)..1,f r) := by
    have hn := intervalIntegral.integral_comp_neg (a:=0) (b:=1) f
    simp only [neg_zero] at hn
    rw [←hn]
    simp [f]
  change (∫ r in (0:ℝ)..1,f r) = (∫ r in (-1:ℝ)..1,f r)/2
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1),he]
  ring

theorem exp_lip_right (ha : 0≤a) (_hb : 0≤b) :
    exp (-a)-exp (-b) ≤ |a-b| := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos (-a)).le
  rw [←exp_add,show a-b + -a = -b by ring] at h
  have hu := mul_le_mul_of_nonneg_right (neg_le_abs (a-b)) (exp_pos (-a)).le
  linarith [mul_le_of_le_one_right (abs_nonneg (a-b)) (exp_le_one_iff.mpr (neg_nonpos.mpr ha))]

theorem profile_lip (a b r : ℝ) (hr : |r|≤1) :
    |exp (-(a*r)^2)-exp (-(b*r)^2)| ≤ |a^2-b^2| := by
  have h : |(a*r)^2-(b*r)^2|≤|a^2-b^2| := by
    rw [mul_pow,mul_pow,←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [←sq_abs];nlinarith [abs_nonneg r])
  have h' := exp_lip_right (sq_nonneg (b*r)) (sq_nonneg (a*r))
  rw [abs_sub_comm] at h'
  exact abs_sub_le_iff.mpr ⟨(exp_lip_right (sq_nonneg _) (sq_nonneg _)).trans h,h'.trans h⟩

theorem gaussian_power (t : ℝ) :
    ‖charFun (gaussianReal 0 1) t‖^2 = exp (-t^2) := by
  rw [charFun_gaussianReal,Complex.norm_exp,pow_two,←exp_add]
  congr 1
  simp [sq]
  ring

theorem signal_unit (hw : Law w) (A : ι → ℝ) (t : ℝ) :
    ‖signal (fun i => (w i:ℂ)) A t‖≤1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hw.1 _),hw.2,le_refl]

theorem square_lip (x y : ℂ) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    |‖x‖^2-‖y‖^2|≤2*‖x-y‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖+‖y‖)]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le x y) (abs_nonneg _) two_pos.le

end
end VisiblePrimes
end
