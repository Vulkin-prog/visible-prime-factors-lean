module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Geometry

/-! # Uniform reduction of all bounded multipliers to the central unweighted window -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem outer_estimate (hw : ∀ i,‖Z i‖≤w i) (A : ι → ℝ) :
    energy Z A ≤ pairCost w A := by
  have h := (box_upper Z A).trans (large_box hw A)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<4)
  apply h.trans
  unfold pairCost
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun z _ => by unfold envelope;ring)

theorem sinc_double (x : ℝ) : sinc (2*x) = sinc x*cos x := by
  by_cases h : x=0
  · simp [h]
  rw [sinc_of_ne_zero (mul_ne_zero two_ne_zero h),sinc_of_ne_zero h,sin_two_mul]
  ring

theorem sinc_smaller (x : ℝ) : |sinc (2*x)| ≤ |sinc x| := by
  rw [sinc_double,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)

theorem compare_kernel (x : ℝ) : envelope x ≤ 2*sinc (x/2)^2 := by
  have h : |sinc x|≤|sinc (x/2)| := by simpa only [show 2*(x/2)=x by ring] using sinc_smaller (x/2)
  rw [envelope,←sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ((sinc_smaller x).trans h) h (abs_nonneg _) (abs_nonneg _)) (by norm_num)

/-- Four times the central unweighted energy bounds all bounded modulations.
This holds for every real-valued statistic on a finite sample. -/
theorem central_control (hw : ∀ i,‖Z i‖≤w i) (A : ι → ℝ) :
    energy Z A ≤ 4*central w A := by
  have hw' (i : ι) : 0≤w i := (norm_nonneg _).trans (hw i)
  apply (outer_estimate hw A).trans
  have h := box_lower (fun i => (w i:ℂ)) A
  rw [small_box] at h
  unfold central
  rw [show (4:ℝ)=2*2 by norm_num,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  exact (mul_le_mul_of_nonneg_left (compare_kernel _) (mul_nonneg (hw' z.1) (hw' z.2))).trans
    (le_of_eq (by ring))

theorem lower_kernel {x : ℝ} (h : |x|≤1) : 3/4 ≤ sinc (x/2)^2 := by
  have hu : |x/2|≤1/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];gcongr
  have hc : cos (x/2) ≤ sinc (x/2) := cos_le_sinc (by linarith [two_le_pi])
  have he : (x/2)^2 ≤ 1/4 := by rw [←sq_abs];nlinarith [abs_nonneg (x/2)]
  nlinarith [one_sub_sq_div_two_le_cos (x:=x/2)]

/-- Substantial local concentrations always force nonzero central energy. -/
theorem collision_lower (hw : ∀ i,0≤w i) (A : ι → ℝ) :
    3/8*closePairs w A ≤ central w A := by
  have h := box_lower (fun i => (w i:ℂ)) A
  rw [small_box] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  apply le_trans _ h
  rw [←mul_assoc,closePairs,mul_sum]
  apply sum_le_sum
  intro z _
  split
  · rw [show (2:ℝ)*(3/8)=3/4 by norm_num,mul_comm (3/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (lower_kernel ‹_›) (mul_nonneg (hw _) (hw _))
  · rw [mul_zero];exact mul_nonneg (mul_nonneg (hw _) (hw _)) (sq_nonneg _)

end
end VisiblePrimes
end
