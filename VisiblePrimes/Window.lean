module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Collisions

/-! # Conditional windows in the original frequency variable -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

/-- Moving the centre only modulates the weights. -/
theorem window_energy (w K : ι → ℝ) (Z : ι → ℂ) (a : ℝ) (hh : 0<h) :
    window w K Z a h = energy (fun i => (w i:ℂ)*Z i*wave (K i) a) (fun i => h*K i) := by
  let f (t : ℝ) := ‖∑ i,(w i:ℂ)*Z i*wave (K i) (a+t)‖^2
  have he (t : ℝ) : ‖signal (fun i => (w i:ℂ)*Z i*wave (K i) a) (fun i => h*K i) t‖^2 =
      f (h*t) := by
    unfold signal f
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [wave_add,←mul_assoc]
    congr 1
    unfold wave
    rw [show h*K i*t=K i*(h*t) by ring]
  simp only [energy,he]
  rw [intervalIntegral.integral_comp_mul_left f hh.ne',smul_eq_mul,mul_neg_one,mul_one]
  change (∫ t in -h..h, f t)/(2*h)=_
  field_simp

theorem central_window (w K : ι → ℝ) (hh : 0<h) :
    window w K (fun _ => 1) 0 h = central w (fun i => h*K i) := by
  rw [window_energy _ _ _ _ hh]
  simp [central,wave]

theorem modulated_le (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ) (a : ℝ) (i : ι) :
    ‖(w i:ℂ)*Z i*wave (K i) a‖ ≤ w i := by
  rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hw.1 i)]
  exact mul_le_of_le_one_right (hw.1 i) (hz i)

/-- Comparing all centres and multipliers with one unmodulated test. -/
theorem compare_windows (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ)
    (a : ℝ) (hh : 0<h) :
    window w K Z a h ≤ 4*window w K (fun _ => 1) 0 h := by
  rw [central_window _ _ hh,window_energy _ _ _ _ hh]
  exact central_control (modulated_le hw hz K a) _

/-- A two-sided diagnostic with no assumptions on the limiting distribution. -/
theorem pair_criterion (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ)
    (a : ℝ) (hh : 0<h) :
    3/8*closePairs w (fun i => h*K i) ≤ window w K (fun _ => 1) 0 h ∧
    window w K Z a h ≤ 10*sameCell w (fun i => h*K i) ∧
    sameCell w (fun i => h*K i) ≤ closePairs w (fun i => h*K i) := by
  rw [central_window _ _ hh,window_energy _ _ _ _ hh]
  exact ⟨collision_lower hw.1 _,(outer_estimate (modulated_le hw hz K a) _).trans
    (collision_cost hw.1 _),sameCell_le hw.1 _⟩

end
end VisiblePrimes
end
