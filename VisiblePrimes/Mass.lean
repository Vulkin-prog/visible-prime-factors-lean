module

public import VisiblePrimes.BasisData

/-! # A calculus for finite masses, including defective laws -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

theorem gap_nn (p q : α → ℝ) : 0≤gap p q := sum_nonneg fun _ _ => le_max_right _ _

theorem tv_nn (p q : α → ℝ) : 0≤tv p q := by unfold tv;positivity

/-- Keep the unequal-mass correction explicitly. -/
theorem signed_gap (p q : α → ℝ) : 2*gap p q = 2*tv p q + ∑ x,p x - ∑ x,q x := by
  unfold gap tv
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),mul_sum,←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun x _ => by
    rcases le_total (p x) (q x) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)];ring

theorem tv_gap (hp : Law p) (hq : Law q) : tv p q=gap p q := by
  linarith [signed_gap p q,hp.2,hq.2]

theorem tv_swap (p q : α → ℝ) : tv p q=tv q p := by
  simp only [tv,abs_sub_comm (p _) (q _)]

theorem tv_triangle (p q r : α → ℝ) : tv p r≤tv p q+tv q r := by
  unfold tv
  rw [←add_div,←sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => abs_sub_le _ _ _) (by norm_num)

theorem gap_triangle (p q r : α → ℝ) : gap p r≤gap p q+gap q r := by
  linarith [signed_gap p r,signed_gap p q,signed_gap q r,tv_triangle p q r]

theorem event_le (p q : α → ℝ) (G : α → Prop) :
    mass p G - mass q G ≤ gap p q := by
  unfold mass gap
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro x _
  simp only [part]
  split
  · exact le_max_left _ _
  · simp

/-- A single event attains the excess, even at unequal masses. -/
theorem distinguishing (p q : α → ℝ) :
    ∃ G, mass p G - mass q G = gap p q := by
  refine ⟨fun x => q x≤p x,?_⟩
  unfold mass gap
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [part]
  split
  · exact (max_eq_left (by linarith : 0≤p x-q x)).symm
  · rw [max_eq_right (by linarith : p x-q x≤0),sub_self]

/-- No mass matching of the deleted inputs is required. -/
theorem gap_contract (h : Transition K) (u v : ι → ℝ) :
    gap (send u K) (send v K) ≤ gap u v := by
  apply le_trans (b:=∑ x,∑ i,max (u i-v i) 0 * K i x)
  · apply sum_le_sum
    intro x _
    simp only [send,←sum_sub_distrib]
    apply max_le
    · apply sum_le_sum
      intro i _
      rw [←sub_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (h.1 i x)
    · exact sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (h.1 i x)
  rw [sum_comm]
  exact sum_le_sum fun i _ => by
    rw [←mul_sum]
    exact mul_le_of_le_one_right (le_max_right _ _) (h.2 i)

theorem tv_contract (h : Transition K) (u v : ι → ℝ) :
    tv (send u K) (send v K) ≤ tv u v := by
  have h' (p q : α → ℝ) : 2*tv p q = gap p q+gap q p := by
    linarith [signed_gap p q,signed_gap q p,tv_swap p q]
  linarith [h' (send u K) (send v K), signed_gap u v,signed_gap v u,tv_swap u v,
    gap_contract h u v,gap_contract h v u]

end
end VisiblePrimes
end
