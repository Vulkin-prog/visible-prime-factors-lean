module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Mass

/-! # A sharp constant for conditioning, even when the event masses differ -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

theorem part_gap (u v : α → ℝ) (G : α → Prop) :
    gap (part G u) (part G v) ≤ gap u v := by
  apply sum_le_sum
  intro x _
  by_cases h : G x <;> simp [part,h]

theorem scaled_gap (ha : 0≤a) (h : b≤a) (hq : Law q) (p : α → ℝ) :
    a*gap p q ≤ gap (fun x => a*p x) (fun x => b*q x) := by
  unfold gap
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_max_of_nonneg _ _ ha,mul_zero,mul_sub]
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h (hq.1 x)) _) le_rfl

theorem side_condition {u v : α → ℝ} {G : α → Prop}
    (hu : Law u) (hv : Law v) (hp : OnEvent u G a p) (hq : OnEvent v G b q) (h : b≤a) :
    a*tv p q ≤ tv u v := by
  rw [tv_gap hp.2.1 hq.2.1,tv_gap hu hv]
  apply le_trans _ (part_gap u v G)
  rw [funext hp.2.2,funext hq.2.2]
  exact scaled_gap hp.1 h hq.2.1 _

/-- Conditioning costs at most the reciprocal of the larger event mass.
This improves the factor two in the last paragraph on the exterior mark. -/
theorem sharp_condition {u v : α → ℝ} {G : α → Prop}
    (hu : Law u) (hv : Law v) (hp : OnEvent u G a p) (hq : OnEvent v G b q) :
    max a b*tv p q ≤ tv u v := by
  rcases le_total b a with h|h
  · rw [max_eq_left h]
    exact side_condition hu hv hp hq h
  · rw [max_eq_right h,tv_swap p q,tv_swap u v]
    exact side_condition hv hu hq hp h

/-- Exact cost of forcing visibility when the other component is disjoint. -/
theorem censor_loss (ha : 0≤a) (hp : Law p) (hq : Law q)
    (hd : ∀ x,p x=0 ∨ q x=0) : tv (censor a p q) p = a := by
  have he (x : α) : |censor a p q x-p x|=a*(p x+q x) := by
    unfold censor
    rcases hd x with h|h
    · rw [h];simp [abs_of_nonneg ha,abs_of_nonneg (hq.1 x)]
    · rw [h,show (1-a)*p x+a*0-p x= -(a*p x) by ring,abs_neg,
        abs_of_nonneg (mul_nonneg ha (hp.1 x)),add_zero]
  unfold tv
  simp only [he,←mul_sum,sum_add_distrib,hp.2,hq.2]
  ring

/-- A common approximation error gives an additive error for the full visibility profile. -/
theorem censor_profile (ha : 0≤a) (hp : Law p) (hq : Law q)
    (hd : ∀ x,p x=0 ∨ q x=0) (r : α → ℝ) :
    |tv r p - a| ≤ tv r (censor a p q) := by
  have he := censor_loss ha hp hq hd
  have h₁ := tv_triangle r (censor a p q) p
  have h₂ := tv_triangle (censor a p q) r p
  rw [tv_swap (censor a p q) r] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end VisiblePrimes
end
