module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Rows

/-! # Scaled characteristic functions and the exact rectangular Fourier transform -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem wave_norm (d t : ℝ) : ‖wave d t‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (d t u : ℝ) : wave d (t+u)=wave d t * wave d u := by
  unfold wave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_diff (a b t : ℝ) :
    wave a t * (starRingEnd ℂ) (wave b t) = wave (a-b) t := by
  unfold wave
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp [sub_eq_add_neg,add_mul]

theorem wave_cont (d : ℝ) : Continuous (wave d) := by unfold wave;fun_prop

theorem signal_cont (Z : ι → ℂ) (A : ι → ℝ) : Continuous (signal Z A) := by
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (wave_cont (A i)))

/-- Box transform, including frequency zero and both signs. -/
theorem wave_integral (d R : ℝ) :
    ∫ t in -R..R,wave d t = ((2*R*sinc (d*R):ℝ):ℂ) := by
  by_cases hd : d=0
  · subst d
    simp [wave,intervalIntegral.integral_const,Complex.real_smul]
    ring
  change (∫ t in -R..R, (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)) (d*t)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)) hd,mul_neg,integral_exp_mul_I_eq_sinc,
    Complex.real_smul]
  push_cast
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd
  field_simp

/-- Each off-diagonal entry uses the difference, with a conjugate on the right. -/
theorem signal_square (Z : ι → ℂ) (A : ι → ℝ) (t : ℝ) :
    ((‖signal Z A t‖^2:ℝ):ℂ) = ∑ z : ι × ι,
      Z z.1*(starRingEnd ℂ) (Z z.2)*wave (A z.1-A z.2) t := by
  rw [Complex.sq_norm,←Complex.mul_conj,signal,map_sum,sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul,←wave_diff];ring

end
end VisiblePrimes
end
