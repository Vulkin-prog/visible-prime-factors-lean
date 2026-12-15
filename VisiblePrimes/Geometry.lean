module

public import VisiblePrimes.Transform

/-! # Boxes inside and outside a single frequency window -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem energy_nn (Z : ι → ℂ) (A : ι → ℝ) : 0≤energy Z A := by
  exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _))
    (by norm_num)

theorem cover_shift (Z : ι → ℂ) (A : ι → ℝ) (t : ℝ) (ht : t∈Set.Icc (-1:ℝ) 1) :
    (∫ u in (-1:ℝ)..1, ‖signal Z A u‖^2) ≤ ∫ u in (-2:ℝ)..2, ‖signal Z A (t+u)‖^2 := by
  rw [intervalIntegral.integral_comp_add_left (fun u => ‖signal Z A u‖^2)]
  exact intervalIntegral.integral_mono_interval (by linarith [ht.2]) (by norm_num)
    (by linarith [ht.1]) (Eventually.of_forall fun _ => sq_nonneg _)
    (((signal_cont Z A).norm.pow 2).intervalIntegrable ..)

theorem inner_shift (Z : ι → ℂ) (A : ι → ℝ) (t : ℝ)
    (ht : t∈Set.Icc (-(1/2):ℝ) (1/2)) :
    (∫ u in (-(1/2):ℝ)..(1/2), ‖signal Z A (t+u)‖^2) ≤ ∫ u in (-1:ℝ)..1, ‖signal Z A u‖^2 := by
  rw [intervalIntegral.integral_comp_add_left (fun u => ‖signal Z A u‖^2)]
  exact intervalIntegral.integral_mono_interval (by linarith [ht.1]) (by linarith)
    (by linarith [ht.2]) (Eventually.of_forall fun _ => sq_nonneg _)
    (((signal_cont Z A).norm.pow 2).intervalIntegrable ..)

/-- Outer rectangle, used for the upper bound, without an absolute value on a single sinc. -/
theorem box_upper (Z : ι → ℂ) (A : ι → ℝ) : 4*energy Z A ≤ box Z A 1 2 := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-1:ℝ)≤1)
    intervalIntegrable_const ((inner_cont Z A 2).intervalIntegrable ..) (cover_shift Z A)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  unfold energy box
  linarith

/-- Inner square, used to certify a positive lower bound by pair concentration. -/
theorem box_lower (Z : ι → ℂ) (A : ι → ℝ) : box Z A (1/2) (1/2) ≤ 2*energy Z A := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-(1/2):ℝ)≤1/2)
    ((inner_cont Z A (1/2)).intervalIntegrable ..) intervalIntegrable_const (inner_shift Z A)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  unfold energy box
  linarith

end
end VisiblePrimes
end
