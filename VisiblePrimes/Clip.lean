module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Rate

/-! # Clipping a Fourier test with correct treatment of boundary atoms -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem slope_norm (t s : ℝ) : ‖slope t s‖=|t| := by
  simp [slope,wave_norm]

theorem slope_cont (t : ℝ) : Continuous (slope t) :=
  (wave_cont t).mul continuous_const

theorem slope_primitive (t x : ℝ) : HasDerivAt (wave t) (slope t x) x := by
  simpa only [wave,slope,mul_one] using!
    ((((hasDerivAt_id' x).const_mul t).ofReal_comp).mul_const Complex.I).cexp

theorem piece_integrable (t R x : ℝ) :
    Integrable (piece t x) (volume.restrict (Set.Ioc (-R) R)) :=
  ((slope_cont t).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ici

theorem piece_integral (t R x : ℝ) :
    ∫ s in Set.Ioc (-R) R,piece t x s = ∫ s in Set.Ioc (max (-R) x) R,slope t s := by
  change ∫ s in Set.Ioc (-R) R,(Set.Ici x).indicator (slope t) s = _
  rw [setIntegral_indicator measurableSet_Ici,←Set.Ioc_inter_Ioi]
  apply setIntegral_congr_set
  filter_upwards [Ioi_ae_eq_Ici (a:=x) (μ:=volume)] with s hs
  exact and_congr Iff.rfl hs.symm

theorem delta_eval (t R x : ℝ) :
    delta t R x = wave t x-wave t (min (max (-R) x) R) := by
  rw [delta,piece_integral]
  rcases le_total (max (-R) x) R with h|h
  · rw [min_eq_left h,←intervalIntegral.integral_of_le h,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => slope_primitive t s)
        ((slope_cont t).intervalIntegrable _ _)]
    ring
  rw [min_eq_right h,Set.Ioc_eq_empty_of_le h,setIntegral_empty,add_zero]

theorem delta_bound (t R x : ℝ) :
    ‖delta t R x‖ ≤ 2*((if x≤-R then 1 else 0)+(1-(if x≤R then 1 else 0))) := by
  rw [delta_eval]
  have h := norm_sub_le (wave t x) (wave t (min (max (-R) x) R))
  simp only [wave_norm] at h
  split_ifs with ha hb
  · linarith
  · linarith
  · rw [max_eq_right (le_of_not_ge ha),min_eq_left (by assumption),sub_self,norm_zero];norm_num
  · linarith

end
end VisiblePrimes
end
