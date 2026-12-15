module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Window

/-! # The true Gaussian CDF and cell concentrations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

open ProbabilityTheory

theorem normal_density (x : ℝ) : gaussianPDFReal 0 1 x ≤ 2/5 := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have h : 5/2≤√(2*π) := by
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    linarith [pi_gt_d2]
  refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) two_pos.le))).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

theorem normal_increment (hab : a ≤ b) : normal b-normal a ≤ 2/5*(b-a) := by
  rw [normal,normal,cdf_eq_real,cdf_eq_real,←measureReal_sdiff (Set.Iic_subset_Iic.mpr hab)
    measurableSet_Iic,Set.Iic_sdiff_Iic,Measure.real,
    gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    ←intervalIntegral.integral_of_le hab]
  have hc : IntervalIntegrable (gaussianPDFReal 0 1) volume a b :=
    (integrable_gaussianPDFReal _ _).intervalIntegrable
  apply (intervalIntegral.integral_mono_on hab hc (intervalIntegrable_const)
    (fun x _ => normal_density x)).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem empirical_cell (hw : Law w) (hA : ApproxNormal w A ε)
    (hab : a≤b) (U : Finset ι) (hu : ∀ i∈U,A i∈Set.Icc a b) :
    ∑ i∈U,w i ≤ 2/5*(b-a)+2*ε := by
  apply le_of_forall_pos_le_add
  intro d hd
  have h : ∑ i∈U,w i ≤ empirical w A b - empirical w A (a-d) := by
    rw [empirical,empirical,←sum_sub_distrib]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ U) ?_)
    · intro i hi
      rw [ite_eq_left (hu i hi).2,ite_eq_right (by linarith [(hu i hi).1] : ¬A i≤a-d)]
      simp
    intro i _ _
    split_ifs <;> linarith [hw.1 i]
  linarith [normal_increment (show a-d≤b by linarith),
    (abs_le.mp (hA b)).2,(abs_le.mp (hA (a-d))).1]

end
end VisiblePrimes
end
