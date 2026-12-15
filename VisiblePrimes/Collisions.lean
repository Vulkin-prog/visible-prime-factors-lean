module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Bins

/-! # Exact criterion for decay of a whole family of windows -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem cell_mul (w A : ι → ℝ) (f : ℤ → ℝ) :
    ∑ a∈cells A,cell w A a*f a = ∑ i,w i*f ⌊A i⌋ := by
  refine sum_image' (fun i => w i*f ⌊A i⌋) ?_
  intro i _
  rw [cell,sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem cell_sum (w A : ι → ℝ) : ∑ a∈cells A,cell w A a = ∑ i,w i := by
  simpa using cell_mul w A (fun _ => 1)

theorem collision_cost (hw : ∀ i,0≤w i) (A : ι → ℝ) :
    pairCost w A ≤ 10 * sameCell w A := by
  apply le_trans _ (quadratic_form (cells A) (cell w A))
  have h (a : ℤ) :
      ∑ b∈cells A,cell w A a*cell w A b*cellWeight (a-b) =
        cell w A a*(∑ j,w j*cellWeight (a-⌊A j⌋)) := by
    rw [←cell_mul w A (fun b => cellWeight (a-b)),mul_sum]
    simp_rw [mul_assoc]
  simp_rw [h]
  rw [cell_mul w A (fun a => ∑ j,w j*cellWeight (a-⌊A j⌋)),pairCost,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (envelope_cell _ _) (mul_nonneg (hw _) (hw _))

theorem sameCell_le (hw : ∀ i,0≤w i) (A : ι → ℝ) :
    sameCell w A ≤ closePairs w A := by
  unfold sameCell
  simp_rw [pow_two]
  rw [cell_mul w A (cell w A),closePairs,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [cell,sum_filter,mul_sum]
  refine sum_le_sum fun j _ => ?_
  dsimp only
  by_cases h : ⌊A j⌋=⌊A i⌋
  · have h' : |A i-A j|≤1 := by
      have h1 := Int.floor_le (A j)
      have h2 := Int.lt_floor_add_one (A j)
      rw [h] at h1 h2
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (A i),Int.lt_floor_add_one (A i)]
    rw [ite_eq_left h,ite_eq_left h']
  rw [ite_eq_right h,mul_zero]
  split <;> first | exact mul_nonneg (hw _) (hw _) | exact le_rfl

/-- No smoothness, scale, Gaussian limit, or spacing assumption. -/
theorem collision_control (hw : ∀ i,‖Z i‖≤w i) (A : ι → ℝ) :
    energy Z A ≤ 10 * closePairs w A := by
  have hp (i : ι) := (norm_nonneg _).trans (hw i)
  exact ((outer_estimate hw A).trans (collision_cost hp A)).trans
    (mul_le_mul_of_nonneg_left (sameCell_le hp A) (by norm_num))

end
end VisiblePrimes
end
