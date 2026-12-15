module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Tilting

/-! # Exact dependence cost for the mark and its erased pool -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι : Type} [Fintype ι] {P : ι → ℕ} {s : ℝ}

theorem cleared_law (hp : ∀ i,3≤P i) (hs : 0≤s) (r : ι) : Law (cleared s P r) := by
  apply pool_law
  intro i
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact Set.Ico_subset_Icc_self (inclusion_range (hp i) hs)

theorem pool_split (s : ℝ) (P : ι → ℕ) (r : ι) :
    pool (fun i => inclusion s (P i)) =
      censor (inclusion s (P r)) (cleared s P r) (markedRow s P r) := by
  funext x
  have hu (b : ℝ) :
      pool (fun i => if i=r then b else inclusion s (P i)) x =
        coin b (x r)*∏ i∈univ.erase r,coin (inclusion s (P i)) (x i) := by
    rw [pool,←mul_prod_erase _ _ (mem_univ r),ite_eq_left rfl]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1])
  rw [censor,cleared,markedRow,hu,hu,pool,←mul_prod_erase _ _ (mem_univ r)]
  cases x r <;> simp [coin]

theorem row_erasure (hp : ∀ i,3≤P i) (hs : 0≤s) (r : ι) :
    tv (pool (fun i => inclusion s (P i))) (cleared s P r) = inclusion s (P r) := by
  rw [pool_split s P r]
  refine censor_loss (inclusion_range (hp r) hs).1 (cleared_law hp hs r)
    (marked_row_law hp hs r) ?_
  intro x
  cases hx : x r
  · exact Or.inr (forced_bit s P r x hx)
  exact Or.inl (prod_eq_zero (mem_univ r) (by simp [hx,coin]))

/-- Exact cost in total variation, equal to the probability of erasing a success. -/
theorem erasure_price [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) :
    tv (unforced s P) (restLaw s P) =
    (∑ i,mark s (P i)*inclusion s (P i))/markSum s P := by
  rw [unforced,restLaw,same_rows (mark_law hp hs).1,sum_div]
  exact sum_congr rfl fun i _ => by rw [row_erasure hp hs,markLaw,div_mul_eq_mul_div]

end
end VisiblePrimes
end
