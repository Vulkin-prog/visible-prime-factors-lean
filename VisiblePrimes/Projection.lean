module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Sharp

/-! # Recovering exact exterior marks and projecting to all smaller cutoffs -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

/-- Giving exterior marks their exact names costs nothing against a visible reference. -/
theorem exact_labels {u v : α ⊕ β → ℝ} (hu : ∀ z,0≤u z)
    (hz : ∀ y,v (.inr y)=0) : tv (hide u) (hide v) = tv u v := by
  simp only [tv,Fintype.sum_option,Fintype.sum_sum_type,hide,hz,sum_const_zero,sub_zero,
    abs_of_nonneg (sum_nonneg (fun _ _ => hu (.inr _))),abs_of_nonneg (hu (.inr _))]
  rw [add_comm]

theorem probability_bound (hp : Law p) (hq : Law q) : tv p q ≤ 1 := by
  rw [tv_gap hp hq,←hp.2]
  exact sum_le_sum fun x _ =>
    max_le (sub_le_self _ (hq.1 _)) (hp.1 _)

/-- Convexity in the target gives a smaller joint error than an additive bound. -/
theorem mixture_tv (p q r : α → ℝ) (ha : 0≤a) (hb : a≤1) :
    tv p (censor a q r) ≤ (1-a)*tv p q + a*tv p r := by
  unfold tv
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,mul_sum,mul_sum,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro x _
  rw [show p x-censor a q r x=(1-a)*(p x-q x)+a*(p x-r x) by unfold censor;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr hb)]

/-- Uniform over all projections, with the exact exterior probability a at the large cutoff. -/
theorem projected {u v r : α ⊕ β → ℝ} (hu : Law u) (hr : Law r)
    (hz : ∀ y,v (.inr y)=0) (ha : 0≤a) (hb : a≤1)
    (H : α ⊕ β → γ → ℝ) (hh : Transition H) :
    tv (send u H) (send (censor a v r) H) ≤ (1-a)*tv (hide u) (hide v)+a := by
  rw [exact_labels hu.1 hz]
  apply (tv_contract hh _ _).trans
  apply (mixture_tv _ _ _ ha hb).trans
  exact add_le_add le_rfl (mul_le_of_le_one_right ha (probability_bound hu hr))

/-- A finite error envelope simultaneously handles naming, censoring and conditioning. -/
theorem visible_distance {u v r : α ⊕ β → ℝ} (hu : Law u) (hr : Law r)
    (hz : ∀ y,v (.inr y)=0) (ha : 0≤a) (hb : a≤1)
    (H : α ⊕ β → γ → ℝ) (hh : Transition H)
    {p q : γ → ℝ} (hp : Law p) (hq : Law q) (hd : ∀ x,p x=0 ∨ q x=0)
    (hδ : 0≤b) (he : send (censor a v r) H = censor b p q) :
    |tv (send u H) p - b| ≤ (1-a)*tv (hide u) (hide v)+a := by
  have ht := projected hu hr hz ha hb H hh
  rw [he] at ht
  exact (censor_profile hδ hp hq hd _).trans ht

end
end VisiblePrimes
end
