module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Condition

/-! # Disintegrating joint errors without dividing by a rare row -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

theorem table_law (hw : Law w) (h : ∀ i, Law (K i)) : Law (table w K) := by
  refine ⟨fun z => mul_nonneg (hw.1 _) ((h _).1 _),?_⟩
  simp only [table,Fintype.sum_prod_type,←mul_sum,fun i => (h i).2,mul_one,hw.2]

/-- For common priors the mean conditional discrepancy is exactly joint variation. -/
theorem same_rows (hw : ∀ i,0≤w i) (K M : ι → α → ℝ) :
    tv (table w K) (table w M)=∑ i,w i*tv (K i) (M i) := by
  simp only [tv,table,Fintype.sum_prod_type,←mul_sub,abs_mul,abs_of_nonneg (hw _),
    ←mul_sum,div_eq_mul_inv,←mul_assoc,←sum_mul]

theorem prior_tv (u v : ι → ℝ) (h : ∀ i, Law (M i)) :
    tv (table u M) (table v M)=tv u v := by
  unfold tv
  rw [Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun i _ => by
    simp only [table,←sub_mul,abs_mul,abs_of_nonneg ((h i).1 _),←mul_sum,(h i).2,mul_one]

theorem forget_column (u v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i)) :
    tv u v ≤ tv (table u K) (table v M) := by
  unfold tv
  rw [Fintype.sum_prod_type]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply le_trans _ (abs_sum_le_sum_abs _ _)
  simp only [table,sum_sub_distrib,←mul_sum,(h i).2,(g i).2,mul_one,le_refl]

/-- The comparison uses the actual row weights even with a different reference prior. -/
theorem mean_rows (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i)) :
    (∑ i,w i*tv (K i) (M i)) ≤ 2*tv (table w K) (table v M) := by
  rw [←same_rows hw.1]
  have ht := tv_triangle (table w K) (table v M) (table w M)
  rw [prior_tv v w g,tv_swap v w] at ht
  linarith [forget_column w v h g]

/-- Even the projection may be selected separately at every observed cofactor.
A pointwise maximizing choice gives the supremum over any finite family. -/
theorem adaptive_rows (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i))
    (R : ι → α → β → ℝ) (hr : ∀ i,Transition (R i)) :
    (∑ i,w i*tv (send (K i) (R i)) (send (M i) (R i))) ≤
      2*tv (table w K) (table v M) :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (tv_contract (hr i) _ _) (hw.1 i)).trans
    (mean_rows hw v h g)

omit [Fintype γ] in
/-- The mean of the row-wise maximum, including arbitrary randomized post-processing. -/
theorem row_maximum (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i))
    (R : γ → ι → α → β → ℝ) (hr : ∀ j i,Transition (R j i)) (S : Finset γ) (hs : S.Nonempty) :
    (∑ i,w i*S.sup' hs (fun j => tv (send (K i) (R j i)) (send (M i) (R j i)))) ≤
      2*tv (table w K) (table v M) := by
  apply le_trans _ (mean_rows hw v h g)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sup'_le _ _ fun j _ => tv_contract (hr j i) _ _) (hw.1 i)

end
end VisiblePrimes
end
