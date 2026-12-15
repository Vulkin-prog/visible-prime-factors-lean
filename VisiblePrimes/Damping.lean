module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Mertens

/-! # Uniform partial summation in elementary exponential coordinates -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem damp_pos (s : ℝ) (p : ℕ) : 0<damp s p := exp_pos _

theorem damp_le (hs : 0≤s) (p : ℕ) : damp s p≤1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (log_natCast_nonneg _))

theorem damp_drop (hs : 0≤s) (hn : 0<n) : damp s (n+1)≤damp s n := by
  have h1 : (0:ℝ)<n := by exact_mod_cast hn
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_le_log h1 (by
    exact_mod_cast n.le_succ)) (neg_nonpos.mpr hs))

theorem log_step (hn : 0<n) : log (n+1:ℕ)-log n ≤ 1 := by
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have h2 : (0:ℝ)<n := by linarith
  rw [Nat.cast_succ,←log_div (by positivity) (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ h2]
  linarith

theorem damp_step (hs : 0≤s) (hn : 0<n) :
    |damp s n-damp s (n+1)-s*damp s (n+1)*(log (n+1:ℕ)-log n)| ≤
      s*(damp s n-damp s (n+1)) := by
  let d := log (n+1:ℕ)-log n
  have hlow := mul_le_mul_of_nonneg_right (add_one_le_exp (s*d)) (damp_pos s (n+1)).le
  have hupp := mul_le_mul_of_nonneg_right (add_one_le_exp (-s*d)) (damp_pos s n).le
  have hmul := mul_le_mul_of_nonneg_left (log_step hn)
    (mul_nonneg hs (sub_nonneg.mpr (damp_drop hs hn)))
  unfold damp at hlow hupp hmul ⊢
  unfold d at hlow hupp
  rw [←exp_add,show s*(log (n+1:ℕ)-log n)+ -s*log (n+1:ℕ)= -s*log n by ring] at hlow
  rw [←exp_add,show -s*(log (n+1:ℕ)-log n)+ -s*log n= -s*log (n+1:ℕ) by ring] at hupp
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem mass_step (s : ℝ) (n : ℕ) :
    mainMass s (n+1) = mainMass s n + damp s (n+1)*(logWeights (n+1)-logWeights n) := by
  unfold mainMass logWeights
  have h : n+1∉n.primesLE := by simp [Nat.mem_primesLE]
  rw [Nat.primesLE_succ]
  split
  · rw [sum_insert h,sum_insert h];ring
  ring

end
end VisiblePrimes
end
