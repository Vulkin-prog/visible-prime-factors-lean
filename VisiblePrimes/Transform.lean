module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Wave

/-! # Exact double-window transform on arbitrary finite samples -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem column_transform (Z : ι → ℂ) (A : ι → ℝ) (t S : ℝ) :
    ((∫ u in -S..S, ‖signal Z A (t+u)‖^2 : ℝ):ℂ) =
    ∑ z : ι × ι, (pair Z z * (edge S (A z.1-A z.2):ℂ)) * wave (A z.1-A z.2) t := by
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [signal_square,wave_add,←mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro z _
    rw [intervalIntegral.integral_const_mul,wave_integral]
    unfold edge pair
    ring
  · exact fun z _ => (continuous_const.mul (wave_cont _)).intervalIntegrable ..

theorem inner_cont (Z : ι → ℂ) (A : ι → ℝ) (S : ℝ) :
    Continuous (fun t => ∫ u in -S..S, ‖signal Z A (t+u)‖^2) := by
  have h : Continuous (fun t => ((∫ u in -S..S, ‖signal Z A (t+u)‖^2:ℝ):ℂ)) := by
    simp_rw [column_transform]
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (wave_cont _)
  exact Complex.continuous_re.comp h

/-- On the diagonal each coefficient is multiplied by exactly the area. -/
theorem box_transform (Z : ι → ℂ) (A : ι → ℝ) (R S : ℝ) :
    (box Z A R S:ℂ) =
    ∑ z : ι × ι, pair Z z * (edge S (A z.1-A z.2):ℂ) * (edge R (A z.1-A z.2):ℂ) := by
  rw [box,←intervalIntegral.integral_ofReal]
  simp_rw [column_transform]
  rw [intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl fun z _ => by rw [intervalIntegral.integral_const_mul,wave_integral];rfl
  · exact fun z _ => (continuous_const.mul (wave_cont _)).intervalIntegrable ..

/-- Real nonnegative input at the central frequency. -/
theorem small_box (w A : ι → ℝ) :
    box (fun i => (w i:ℂ)) A (1/2) (1/2) =
      ∑ z : ι × ι,w z.1*w z.2*sinc ((A z.1-A z.2)/2)^2 := by
  apply Complex.ofReal_injective
  rw [box_transform,Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  simp [pair,edge]
  ring_nf

theorem large_box (hw : ∀ i,‖Z i‖ ≤ w i) (A : ι → ℝ) :
    box Z A 1 2 ≤ ∑ z : ι × ι,
      w z.1*w z.2 * (8*(|sinc (2*(A z.1-A z.2))| * |sinc (A z.1-A z.2)|)) := by
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs,←Complex.norm_real,box_transform]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro z _
  simp only [pair,edge,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<2),mul_one,mul_comm (A z.1-A z.2) 2]
  have hr := mul_le_mul (hw z.1) (hw z.2) (norm_nonneg _) ((norm_nonneg _).trans (hw z.1))
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity))
  exact le_of_eq (by ring)

end
end VisiblePrimes
end
