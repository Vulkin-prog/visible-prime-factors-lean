module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Clip

/-! # Gaussian clipping via integration of the distribution function -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

open ProbabilityTheory
local notation "γ" => gaussianReal 0 1

theorem piece_product (t R : ℝ) :
    Integrable (Function.uncurry (piece t)) (Measure.prod γ (volume.restrict (Set.Ioc (-R) R))) := by
  apply (integrable_const |t|).mono'
  · unfold Function.uncurry piece
    exact (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((slope_cont t).measurable.comp measurable_snd) measurable_const).aestronglyMeasurable
  filter_upwards with x
  unfold Function.uncurry piece
  split
  · exact (slope_norm _ _).le
  exact (norm_zero.trans_le (abs_nonneg _))

theorem normal_piece (t s : ℝ) :
    ∫ x,piece t x s ∂γ = (normal s:ℂ)*slope t s := by
  change ∫ x,(Set.Iic s).indicator (fun _ => slope t s) x ∂γ = _
  rw [integral_indicator_const _ measurableSet_Iic,normal,cdf_eq_real,Complex.real_smul]

theorem normal_integrable (t R : ℝ) :
    Integrable (fun s => (normal s:ℂ)*slope t s) (volume.restrict (Set.Ioc (-R) R)) := by
  simp_rw [←normal_piece]
  exact (piece_product t R).integral_prod_right

theorem integral_wave (t : ℝ) : ∫ x,wave t x ∂γ = charFun γ t := by
  simp only [wave,Complex.ofReal_mul,charFun_apply_real]

theorem wave_probability (t : ℝ) : Integrable (wave t) γ := by
  exact (integrable_const (1:ℝ)).mono' (wave_cont _).aestronglyMeasurable
    (Eventually.of_forall fun x => (wave_norm _ _).le)

theorem delta_gaussian (t R : ℝ) :
    ∫ x,delta t R x ∂γ = charFun γ t - clipped normal t R := by
  have hi : Integrable (fun x => wave t x-wave t R) γ :=
    (wave_probability t).sub (integrable_const _)
  have hj : Integrable (fun x => ∫ s in Set.Ioc (-R) R,piece t x s) γ :=
    (piece_product t R).integral_prod_left
  unfold delta
  rw [integral_add hi hj,
    integral_sub (wave_probability t) (integrable_const _),integral_const,
    integral_wave,probReal_univ,one_smul,integral_integral_swap (piece_product t R)]
  simp_rw [normal_piece]
  unfold clipped
  ring

theorem indicator_normal (a : ℝ) :
    ∫ x : ℝ,(if x≤a then (1:ℝ) else 0) ∂γ = normal a := by
  change ∫ x,(Set.Iic a).indicator (fun _ => (1:ℝ)) x ∂γ = _
  rw [integral_indicator_const _ measurableSet_Iic,normal,cdf_eq_real,smul_eq_mul,mul_one]

/-- Explicit tail cost, also valid for a zero truncation radius. -/
theorem gaussian_clip (t R : ℝ) :
    ‖charFun γ t - clipped normal t R‖ ≤ 2*tails normal R := by
  rw [←delta_gaussian]
  have hi (a : ℝ) : Integrable (fun x => if x≤a then (1:ℝ) else 0) γ :=
    (integrable_const _).indicator measurableSet_Iic
  apply (norm_integral_le_of_norm_le
    (((hi (-R)).add ((integrable_const (1:ℝ)).sub (hi R))).const_mul (2:ℝ))
    (Eventually.of_forall (delta_bound t R))).trans
  have hj : Integrable (fun x => 1-(if x≤R then (1:ℝ) else 0)) γ :=
    (integrable_const _).sub (hi R)
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [integral_const_mul,integral_add (hi _) hj,
    integral_sub (integrable_const _) (hi _),integral_const,probReal_univ,one_smul,
    indicator_normal,indicator_normal,tails]

end
end VisiblePrimes
end
