module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Correction

/-! # Elementary factorial bounds and the full first-prime average -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem factorial_expand (n : ℕ) :
    log n.factorial = ∑ p∈n.primesLE,(n.factorial.factorization p:ℝ)*log p := by
  have h : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨(Nat.Prime.dvd_factorial h.1).mp h.2.1,h.1⟩,
      fun h => ⟨h.2,(Nat.Prime.dvd_factorial h.2).mpr h.1,n.factorial_ne_zero⟩⟩
  have he : (n.factorial:ℝ) = ∏ p∈n.primesLE,(p:ℝ)^n.factorial.factorization p := by
    rw [←h]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero)
  have hn (p) (hp : p∈n.primesLE) : (p:ℝ)^n.factorial.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)
  exact (congrArg log he).trans (by rw [log_prod hn];simp_rw [log_pow])

theorem factorial_below (n : ℕ) :
    log n.factorial ≤ (n:ℝ)*log n := by
  rw [←log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)

theorem factorial_above (hn : 0<n) :
    (n:ℝ)*log n - n ≤ log n.factorial := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have he := log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hp.ne'] at he
    have h1 := mul_le_mul_of_nonneg_left he hp.le
    rw [mul_sub (n:ℝ) (_/_),mul_div_cancel₀ _ hp.ne',mul_one] at h1
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    push_cast
    linarith

theorem valuation_lower (hp : p.Prime) (n : ℕ) :
    (n:ℝ)/p≤(n.factorial.factorization p:ℝ)+1 := by
  have h1 : n/p≤n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b:=Nat.log p n+2) (by omega)]
    simpa using single_le_sum (f:=fun k => n/p^k) (fun _ _ => Nat.zero_le _)
      (show 1∈Ico 1 (Nat.log p n+2) by simp)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hp.pos).le.trans (Nat.mul_le_mul_left p
    (Nat.succ_le_succ h1))

theorem valuation_upper (hp : p.Prime) (n : ℕ) :
    (n.factorial.factorization p:ℝ)≤(n:ℝ)/((p:ℝ)-1) := by
  have h : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have h' : n.factorial.factorization p*(p-1)≤n :=
    (Nat.le_div_iff_mul_le (by have := hp.two_le;omega : 0 < p-1)).mp
      (Nat.factorization_factorial_le_div_pred hp n)
  rw [le_div_iff₀ (by linarith)]
  have he : (n.factorial.factorization p:ℝ)*((p-1:ℕ):ℝ)≤n := by exact_mod_cast h'
  rwa [Nat.cast_sub hp.one_lt.le,Nat.cast_one] at he

end
end VisiblePrimes
end
