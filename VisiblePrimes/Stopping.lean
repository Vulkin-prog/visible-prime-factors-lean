module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Mass

/-! # An exact stopping identity and two different sources of error -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

/-- Exact identity. Only the directed discrepancy on the incomplete side is needed. -/
theorem stopping_identity (hp : Law p) (hq : Law q) (G : α → Prop) :
    tv p q + overlap G p q =
      mass p G + gap (part (fun x => ¬G x) p) (part (fun x => ¬G x) q) := by
  rw [tv_gap hp hq]
  unfold overlap mass gap
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : G x
  · simp only [part,h,ite_true,not_true,ite_false,sub_self,max_self,add_zero]
    rcases le_total (p x) (q x) with l|l
    · rw [min_eq_left l,max_eq_right (sub_nonpos.mpr l),zero_add]
    · rw [min_eq_right l,max_eq_left (sub_nonneg.mpr l),sub_add_cancel]
  · simp [part,h]

/-- The separating test may see just a single bit of the recovered origin. -/
theorem completed (hp : Law p) (hq : Law q) (G E : α → Prop) :
    mass p G - (mass p (fun x => G x ∧ ¬E x)+mass q (fun x => G x ∧ E x)) ≤ tv p q := by
  have he : overlap G p q ≤ mass p (fun x => G x ∧ ¬E x)+mass q (fun x => G x ∧ E x) := by
    unfold overlap mass
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases h : G x <;> by_cases e : E x <;> simp [h,e,part]
  linarith [stopping_identity hp hq G,gap_nn (part (fun x => ¬G x) p) (part (fun x => ¬G x) q)]

/-- Bad inputs on the second side can be dropped at no cost for the upper bound. -/
theorem incomplete (hp : Law p) (hq : Law q) (G : α → Prop)
    (h : Transition K) (u v : ι → ℝ)
    (h₁ : gap (part (fun x => ¬G x) p) (send u K) ≤ ε)
    (h₂ : ∀ x, send v K x ≤ part (fun x => ¬G x) q x) :
    tv p q ≤ mass p G + gap u v + ε := by
  have hn : 0≤overlap G p q :=
    sum_nonneg fun x _ => by split; exact le_min (hp.1 x) (hq.1 x);exact le_rfl
  have hz : gap (send v K) (part (fun x => ¬G x) q)=0 :=
    sum_eq_zero fun x _ => max_eq_right (sub_nonpos.mpr (h₂ x))
  linarith [stopping_identity hp hq G,gap_contract h u v,
    gap_triangle (part (fun x => ¬G x) p) (send u K) (part (fun x => ¬G x) q),
    gap_triangle (send u K) (send v K) (part (fun x => ¬G x) q)]

/-- The worse of the two one-sided errors suffices, uniformly over all stopping rules. -/
theorem adaptive (hp : Law p) (hq : Law q) (G E : α → Prop)
    (h : Transition K) (u v : ι → ℝ)
    (h₁ : gap (part (fun x => ¬G x) p) (send u K) ≤ ε)
    (h₂ : ∀ x, send v K x ≤ part (fun x => ¬G x) q x) :
    |tv p q - mass p G| ≤ max (gap u v+ε)
      (mass p (fun x => G x ∧ ¬E x) + mass q (fun x => G x ∧ E x)) := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_right _ _)).trans (by linarith [completed hp hq G E]),
    le_trans (by linarith [incomplete hp hq G h u v h₁ h₂]) (le_max_left _ _)⟩

end
end VisiblePrimes
end
