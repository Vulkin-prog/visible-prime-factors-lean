module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Dependence

/-! # The exact small-s coefficient at a prime -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem slope_bound (hs : 0<s) (p : ℕ) :
    log p*damp s p ≤ (1-damp s p)/s ∧ (1-damp s p)/s ≤ log p := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (s*log p)) (damp_pos s p).le
  unfold damp at h ⊢
  rw [←exp_add,show s*log p+ -s*log p=0 by ring,exp_zero] at h
  rw [le_div_iff₀ hs,div_le_iff₀ hs]
  constructor <;> linarith [add_one_le_exp (-s*log p)]

theorem fee_eq (s : ℝ) (p : ℕ) :
    fee s p=(log p*damp s p)*((1-damp s p)/s)/(((p:ℝ)-1-damp s p)^2) := by
  unfold fee mark inclusion
  rw [div_mul_div_comm,div_right_comm,pow_two]
  ring

theorem fee_le (hs : 0<s) (hp : 3≤p) : fee s p≤localFee p := by
  have h : (2:ℝ)<p := by exact_mod_cast (show 2<p by omega)
  rw [fee_eq,localFee,div_pow,sq (log _)]
  have hpos := log_natCast_nonneg p
  have ht := damp_le hs.le p
  refine div_le_div₀ (mul_nonneg hpos hpos) ?_ (pow_pos (by linarith) _) ?_
  · exact mul_le_mul (mul_le_of_le_one_right hpos ht) (slope_bound hs p).2
      (div_nonneg (sub_nonneg.mpr ht) hs.le) hpos
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem fee_limit {u : ℕ → ℝ} (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0)) (hp : 3≤p) :
    Tendsto (fun j => fee (u j) p) atTop (𝓝 (localFee p)) := by
  have he : Tendsto (fun j => damp (u j) p) atTop (𝓝 1) := by
    simpa only [damp,neg_zero,zero_mul,exp_zero] using! (Real.continuous_exp.tendsto _).comp (h.neg.mul_const (log p))
  have hd : Tendsto (fun j => (1-damp (u j) p)/u j) atTop (𝓝 (log p)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using he.const_mul (log p)) tendsto_const_nhds
    · exact fun j => (slope_bound (hu j) p).1
    exact fun j => (slope_bound (hu j) p).2
  have ha : (2:ℝ)<p := by exact_mod_cast (show 2<p by omega)
  have hf := ((he.const_mul (log p)).mul hd).div
    (((tendsto_const_nhds (x:=(p:ℝ)-1)).sub he).pow 2) (pow_ne_zero _ (by linarith))
  simp_rw [fee_eq]
  simpa only [mul_one,←sq,show (p:ℝ)-1-1=p-2 by ring,localFee,div_pow] using! hf

end
end VisiblePrimes
end
