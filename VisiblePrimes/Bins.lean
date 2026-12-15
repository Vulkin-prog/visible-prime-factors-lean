module

public import VisiblePrimes.Majorant

/-! # Product kernel bound between cells and its quadratic form -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem envelope_uniform (x : ℝ) : envelope x ≤ 2 := by
  unfold envelope
  exact mul_le_of_le_one_right two_pos.le
    ((mul_le_mul_of_nonneg_right (abs_sinc_le_one _) (abs_nonneg _)).trans
      (by simpa using abs_sinc_le_one x))

theorem envelope_decay {x : ℝ} (h : 0<x) : envelope x ≤ 1/x^2 := by
  rw [envelope,sinc_of_ne_zero (by positivity : 2*x≠0),sinc_of_ne_zero h.ne',
    abs_div, abs_div,abs_of_pos (by positivity : 0<2*x),abs_of_pos h]
  calc
    _ ≤ 2 * (1/(2*x) * (1/x)) := by gcongr <;> apply abs_sin_le_one
    _ = _ := by field_simp

theorem envelope_cell_le {x y : ℝ} (h : ⌊y⌋≤⌊x⌋) :
    envelope (x-y) ≤ cellWeight (⌊x⌋-⌊y⌋) := by
  rcases le_or_gt (⌊x⌋-⌊y⌋) 1 with h1|h1
  · rw [weight_small (by omega) h1];exact envelope_uniform _
  rw [weight_big h1]
  have hj : (2:ℝ)≤((⌊x⌋-⌊y⌋:ℤ):ℝ) := by exact_mod_cast (show 2≤⌊x⌋-⌊y⌋ by omega)
  push_cast at hj ⊢
  have h2 : (⌊x⌋:ℝ)-⌊y⌋-1 < x-y := by linarith [Int.floor_le x,Int.lt_floor_add_one y]
  apply (envelope_decay (by linarith : 0<x-y)).trans
  rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (mul_pos (by linarith) (by linarith))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show (0:ℝ)≤(⌊x⌋:ℝ)-⌊y⌋-1 by linarith),
    pow_le_pow_left₀ (show (0:ℝ)≤(⌊x⌋:ℝ)-⌊y⌋-1 by linarith) h2.le 2]

theorem envelope_cell (x y : ℝ) : envelope (x-y) ≤ cellWeight (⌊x⌋-⌊y⌋) := by
  rcases le_total ⌊y⌋ ⌊x⌋ with h|h
  · exact envelope_cell_le h
  rw [←weight_even,neg_sub,show x-y=-(y-x) by ring,envelope,mul_neg,sinc_neg,sinc_neg]
  exact envelope_cell_le h

theorem quadratic_form (s : Finset ℤ) (p : ℤ → ℝ) :
    ∑ a∈s,∑ b∈s,p a*p b*cellWeight (a-b) ≤ 10*∑ a∈s,p a^2 := by
  have h : ∑ a∈s,∑ b∈s,p a^2*cellWeight (a-b) ≤ 10*∑ a∈s,p a^2 := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [←mul_sum,mul_comm (10:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum fun b _ => le_of_eq (show cellWeight (a-b)=cellWeight (b-a) by
        rw [←weight_even,neg_sub])).trans (row_bound s a)) (sq_nonneg _)
  have h' : ∑ a∈s,∑ b∈s,p b^2*cellWeight (a-b) ≤ 10*∑ a∈s,p a^2 := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) h
    rw [←weight_even (b-a),neg_sub]
  have he : ∑ a∈s,∑ b∈s,p a*p b*cellWeight (a-b) ≤
      ∑ a∈s,∑ b∈s,(p a^2*cellWeight (a-b)+p b^2*cellWeight (a-b)) / 2 := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    linarith [mul_nonneg (sq_nonneg (p a-p b)) (weight_pos (a-b)).le]
  simp only [←sum_div,sum_add_distrib] at he
  linarith

end
end VisiblePrimes
end
