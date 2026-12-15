module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Cutoff
public import VisiblePrimes.Projection

/-! # The marked reference law as a product of actual Bernoulli probabilities -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι : Type} [Fintype ι] {P : ι → ℕ} {s : ℝ}

theorem pool_law {q : ι → ℝ} (hq : ∀ i,q i∈Set.Icc (0:ℝ) 1) : Law (pool q) := by
  refine ⟨fun x => prod_nonneg fun i _ => (coin_law (hq i).1 (hq i).2).1 _,?_⟩
  unfold pool
  rw [←Fintype.prod_sum (fun i b => coin (q i) b)]
  simp_rw [fun i => (coin_law (hq i).1 (hq i).2).2,prod_const_one]

theorem mark_law [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) : Law (markLaw s P) := by
  have h : 0<markSum s P := sum_pos (fun i _ => mark_pos (hp i) hs) univ_nonempty
  exact ⟨fun i => (div_pos (mark_pos (hp i) hs) h).le,by
    unfold markLaw;rw [←sum_div];exact div_self h.ne'⟩

theorem marked_row_law (hp : ∀ i,3≤P i) (hs : 0≤s) (r : ι) : Law (markedRow s P r) := by
  apply pool_law
  intro i
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact Set.Ico_subset_Icc_self (inclusion_range (hp i) hs)

theorem model_law [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) : Law (model s P) := by
  exact table_law (mark_law hp hs) (marked_row_law hp hs)

theorem forced_bit (s : ℝ) (P : ι → ℕ) (r : ι) (x : ι → Bool) (hx : x r=false) :
    markedRow s P r x = 0 := by
  exact prod_eq_zero (mem_univ r) (by simp [hx,coin])

end
end VisiblePrimes
end
