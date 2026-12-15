module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Comparison

/-! # An integer majorant with telescoping row sum ten -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem reflect_weight (j : ℤ) : cumulative (-1-j) = -cumulative j := by
  unfold cumulative
  rw [show -1-(-1-j)=j by ring]
  split_ifs <;> first | omega | ring

theorem weight_even (j : ℤ) : cellWeight (-j) = cellWeight j := by
  unfold cellWeight
  rw [show -j = -1-(j-1) by ring,reflect_weight,show -1-(j-1)-1 = -1-j by ring,
    reflect_weight]
  ring

theorem weight_small {j : ℤ} (hj : 0≤j) (h : j≤1) : cellWeight j = 2 := by
  interval_cases j <;> norm_num [cellWeight,cumulative,halfMass]

theorem weight_big {j : ℤ} (h : 1<j) :
    cellWeight j = 2/((j:ℝ)*(j-1)) := by
  simp only [cellWeight,cumulative,halfMass,ite_eq_left (by omega : 0≤j),
    ite_eq_left (by omega : 0≤j-1),ite_eq_right (by omega : j≠0),ite_eq_right (by omega : j-1≠0)]
  push_cast
  have h' : (1:ℝ)<j := by exact_mod_cast h
  have h2 : (0:ℝ)<j-1 := by linarith
  field_simp
  ring

theorem weight_pos_of_nonneg {j : ℤ} (hj : 0≤j) : 0<cellWeight j := by
  rcases le_or_gt j 1 with h|h
  · rw [weight_small hj h];norm_num
  rw [weight_big h]
  have h' : (1:ℝ)<j := by exact_mod_cast h
  exact div_pos two_pos (mul_pos (by linarith) (by linarith))

theorem weight_pos (j : ℤ) : 0<cellWeight j := by
  rcases le_total 0 j with h|h
  · exact weight_pos_of_nonneg h
  rw [←weight_even]
  exact weight_pos_of_nonneg (by omega)

theorem cumulative_mono : Monotone cumulative := by
  apply monotone_int_of_le_succ
  intro j
  have h := weight_pos (j+1)
  rw [cellWeight,add_sub_cancel_right] at h
  exact (sub_pos.mp h).le

theorem cumulative_bound (j : ℤ) : cumulative j ≤ 5 := by
  apply (cumulative_mono (le_max_left j 0)).trans
  rw [cumulative,ite_eq_left (le_max_right _ _),halfMass]
  split
  · norm_num
  exact sub_le_self _ (div_nonneg two_pos.le (by exact_mod_cast le_max_right j 0))

theorem row_bound (s : Finset ℤ) (a : ℤ) :
    ∑ b ∈ s,cellWeight (b-a) ≤ 10 := by
  suffices ∀ r : ℤ,(∀ b∈s,b≤r) → ∑ b ∈ s,cellWeight (b-a) ≤ cumulative (r-a)+5 by
    obtain ⟨r,hr⟩ := s.bddAbove
    exact (this r fun _ h => hr h).trans (by linarith [cumulative_bound (r-a)])
  induction s using Finset.induction_on_max with
  | empty =>
    intro r _
    rw [sum_empty]
    linarith [reflect_weight (r-a),cumulative_bound (-1-(r-a))]
  | insert x s hx ih =>
    intro r hr
    have hn : x ∉ s := fun h => (hx x h).false
    have hb := ih (x-1) fun b hb => by have := hx b hb;omega
    have hxr := hr x (mem_insert_self _ _)
    rw [sum_insert hn,cellWeight,show x-a-1=x-1-a by ring]
    linarith [cumulative_mono (show x-a≤r-a by omega)]

end
end VisiblePrimes
end
