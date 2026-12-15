module

public import VisiblePrimes.Factorial

/-! # An elementary two-sided Mertens estimate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

variable {n p : ℕ} {s x y : ℝ}

theorem upper_log_weights (hn : 0<n) : logWeights n ≤ log n+3 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h : (n:ℝ)*logWeights n ≤ log n.factorial + Chebyshev.theta n := by
    rw [logWeights,mul_sum,factorial_expand,Chebyshev.theta_eq_sum_primesLE_log,
      ←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hle := mul_le_mul_of_nonneg_right
      (valuation_lower (Nat.mem_primesLE.mp hp).2 n) (log_natCast_nonneg p)
    rw [←mul_div_assoc,mul_div_right_comm]
    linarith
  have he := Chebyshev.theta_le_log4_mul_x hn'.le
  have hl := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  apply le_of_mul_le_mul_left _ hn'
  linarith [factorial_below n,mul_le_mul_of_nonneg_right hl hn'.le]

theorem lower_log_weights (hn : 0<n) : log n-5 ≤ logWeights n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h : log n.factorial ≤ (n:ℝ)*(logWeights n+∑ p∈n.primesLE,correction p) := by
    rw [factorial_expand,logWeights,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have h1 : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
    have h2 : (0:ℝ)<p-1 := by linarith
    apply (mul_le_mul_of_nonneg_right (valuation_upper hp' n) (log_natCast_nonneg _)).trans
    unfold correction
    exact le_of_eq (by field_simp;ring)
  apply le_of_mul_le_mul_left _ hn'
  linarith [factorial_above hn,mul_le_mul_of_nonneg_left (correction_sum n) hn'.le]

/-- No prime-number theorem or asymptotic error symbol. -/
theorem first_mertens (hn : 0<n) : |logWeights n-log n|≤5 := by
  rw [abs_le]
  constructor <;> linarith [upper_log_weights hn,lower_log_weights hn]

end
end VisiblePrimes
end
