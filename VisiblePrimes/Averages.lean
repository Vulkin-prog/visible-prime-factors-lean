module

public import VisiblePrimes.Converse

/-! # Mean errors over arbitrary conditional rows -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

variable {q e : α → ℝ} {p L : α → ι → ℝ}

theorem averaged_le (hq : Law q) (e : α → ℝ) (f : α → ℝ) (a b : ℝ)
    (hf : ∀ d,f d ≤ a+b*e d) :
    ∑ d,q d*f d ≤ a+b*∑ d,q d*e d := by
  apply (sum_le_sum (s:=univ) fun d _ => mul_le_mul_of_nonneg_left (hf d) (hq.1 d)).trans
  simp only [mul_add,sum_add_distrib,←sum_mul,hq.2,one_mul]
  rw [mul_sum]
  exact le_of_eq (by congr 1; exact sum_congr rfl fun d _ => by ring)

/-- The mean of the per-row suprema, with completely free conditional multipliers. -/
theorem averaged_rate (hq : Law q) (hp : ∀ d,Law (p d)) (hh : 0<h) (hs : 0<S)
    (hL : ∀ d,ApproxNormal (p d) (standardize (L d) m S) (e d)) :
    ∑ d,q d*worst (p d) (L d) h ≤ 4/(h*S)+20*∑ d,q d*e d := by
  exact averaged_le hq _ _ _ _ fun d => worst_rate (hp d) hh hs (hL d)

/-- Mean absolute error of the unweighted test. -/
theorem averaged_profile (hq : Law q) (hp : ∀ d,Law (p d)) (hh : 0<h) (hs : 0<S)
    (hL : ∀ d,ApproxNormal (p d) (standardize (L d) m S) (e d)) (hR : 0≤R) (c : ℝ) :
    ∑ d,q d*|window (p d) (L d) (fun _ => 1) 0 h-profile c| ≤
      (8*tails normal R+|(h*S)^2-c^2|)+(8+4*R*(h*S))*∑ d,q d*e d := by
  exact averaged_le hq _ _ _ _ (fun d => by
    linarith [window_profile (hp d) hh hs (hL d) hR c])

/-- Arbitrarily small two-sided tails for the actual Gaussian law. -/
theorem normal_cutoff {d : ℝ} (hd : 0<d) : ∃ R : ℝ,0≤R ∧ 8*tails normal R<d := by
  have h : Tendsto (tails normal) atTop (𝓝 (0:ℝ)) := by
    have ha : Tendsto (fun r => normal (-r)) atTop (𝓝 0) :=
      (ProbabilityTheory.tendsto_cdf_atBot _).comp tendsto_neg_atTop_atBot
    have hb : Tendsto normal atTop (𝓝 1) := ProbabilityTheory.tendsto_cdf_atTop _
    simpa only [sub_self,add_zero] using! ha.add (tendsto_const_nhds (x:=(1:ℝ)) |>.sub hb)
  exact ((eventually_ge_atTop 0).and (h.eventually (gt_mem_nhds
    (show 0<d/8 by positivity)))).exists.imp fun _ h => ⟨h.1,by linarith [h.2]⟩

end
end VisiblePrimes
end
