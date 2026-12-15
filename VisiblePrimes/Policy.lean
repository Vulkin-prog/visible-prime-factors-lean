module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Deck

/-! # Randomized adaptive prefix rules and the common defective channel -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}
variable {c : List ℕ → ℝ} {e : List ℕ → α} {S : Finset ℕ} {l : List ℕ} {m X : ℕ}

theorem reach_step (c : List ℕ → ℝ) (x : ℕ) (l : List ℕ) :
    reach c (x::l)=reach c l*c l := rfl

omit [Fintype α] in
theorem early_step (c : List ℕ → ℝ) (e : List ℕ → α) (x : ℕ) (l : List ℕ) (z : α) :
    early c e (x::l) z = trial c e l z := rfl

theorem reach_nn (h : Policy c) (l : List ℕ) : 0≤reach c l := by
  induction l with
  | nil => exact zero_le_one
  | cons x l ih => exact mul_nonneg ih (h l).1

omit [Fintype α] in
theorem early_nn (h : Policy c) (e : List ℕ → α) (l : List ℕ) (z : α) :
    0≤early c e l z := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [early_step,trial]
    apply add_nonneg ih
    split
    · exact mul_nonneg (reach_nn h l) (sub_nonneg.mpr (h l).2)
    · exact le_rfl

theorem early_total (c : List ℕ → ℝ) (e : List ℕ → α) (l : List ℕ) :
    (∑ z,early c e l z)+reach c l=1 := by
  induction l with
  | nil => simp [early,reach]
  | cons x l ih =>
    simp only [early_step,trial,reach_step,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    linarith

theorem finish_law (h : Policy c) (e : List ℕ → α) (l : List ℕ) :
    Law (finish c e l) := by
  constructor
  · intro z
    exact add_nonneg (early_nn h _ _ _) (by split;exact reach_nn h l;exact le_rfl)
  · simpa [finish,sum_add_distrib] using early_total c e l

/-- Exact missing mass is the probability of asking for the last factor. -/
theorem trial_total (c : List ℕ → ℝ) (e : List ℕ → α) (l : List ℕ) :
    (∑ z,trial c e l z) + reach c l*c l = 1 := by
  simp only [trial,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  linarith [early_total c e l]

omit [Fintype α] in
theorem trial_nn (h : Policy c) (e : List ℕ → α) (l : List ℕ) (z : α) :
    0≤trial c e l z := early_nn h e (0::l) z

theorem average_sum (S : Finset ℕ) (f : List ℕ → α → ℝ) :
    (∑ z, orderMean S (fun l => f l z)) = orderMean S (fun l => ∑ z, f l z) := by
  simp only [orderMean,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

theorem average_one (S : Finset ℕ) : orderMean S (fun _ => 1)=1 := by
  have hn : 0<(S.card.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos S.card
  simp [orderMean,orders_count,hn.ne']

theorem simulate_bound (h : Policy c) (e : List ℕ → α) (S : Finset ℕ) :
    (∀ z,0≤simulate c e S z) ∧ ∑ z,simulate c e S z ≤ 1 := by
  refine ⟨fun z => div_nonneg (sum_nonneg fun _ _ => trial_nn h e _ z) (by positivity),?_⟩
  unfold simulate
  rw [average_sum]
  apply le_trans _ (average_one S).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun l _ => by linarith [trial_total c e l,mul_nonneg (reach_nn h l) (h l).1]

theorem display_law (h : Policy c) (e : List ℕ → α) (S : Finset ℕ) :
    Law (displayLaw c e S) := by
  refine ⟨fun z => div_nonneg (sum_nonneg fun l _ => (finish_law h e l).1 z) (by positivity),?_⟩
  unfold displayLaw
  rw [average_sum]
  simpa only [fun l => (finish_law h e l).2] using average_one S

end
end VisiblePrimes
end
