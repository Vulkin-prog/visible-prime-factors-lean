module

public import VisiblePrimes.BasisData

/-! # Explicit prime-power correction by a telescoping square-root bound -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem gap_root (hx : 0<x) (hy : 0<y) (h : y^2-x^2=1) :
    2/(y^2*y) ≤ 4*(1/x-1/y) := by
  have h1 : x≤y := by nlinarith
  have h2 : 1 ≤ 2*y*(y-x) := by nlinarith [sq_nonneg (y-x)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 hy.le]

theorem correction_le (h : 2≤p) :
    correction p ≤ 4*(1/√((p:ℝ)-1)-1/√p) := by
  have hp : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hpos : 0<(p:ℝ) := by linarith
  have hprev : 0<(p:ℝ)-1 := by linarith
  have h1 := sqrt_pos_of_pos hpos
  have he := sq_sqrt hpos.le
  apply le_trans _ (gap_root (sqrt_pos_of_pos hprev) h1
    (by rw [he,sq_sqrt hprev.le];ring))
  rw [he,correction]
  have hl := log_le_sub_one_of_pos h1
  rw [log_sqrt hpos.le] at hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0<(p:ℝ)⁻¹)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl h1.le]

theorem correction_sum (n : ℕ) : ∑ p∈n.primesLE,correction p ≤ 4 := by
  have h0 : (0:ℝ)≤1/√n := by positivity
  by_cases hn : n=0
  · simp [hn,Nat.primesLE_eq_filter_range,sum_filter,Nat.not_prime_zero]
  let f (j : ℕ) := -4/√j
  have he : ∑ i∈Ico 1 n,(f (i+1)-f i) = f n-f 1 := sum_Ico_sub _ (by omega)
  calc
    _ ≤ ∑ p∈Ico 2 (n+1),correction p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
        exact mem_Ico.mpr ⟨hp.two_le,hl.trans_lt (Nat.lt_succ_self _)⟩
      intro p hp _
      have hg : (1:ℝ)≤p := by exact_mod_cast (show 1≤p from one_le_two.trans (mem_Ico.mp hp).1)
      exact div_nonneg (log_natCast_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hg))
    _ ≤ ∑ i∈Ico 1 n,(f (i+1)-f i) := by
      rw [←sum_Ico_add' correction 1 n 1]
      refine sum_le_sum fun i hi => ?_
      apply (correction_le (by have := (mem_Ico.mp hi).1;omega)).trans
      simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,f]
      exact le_of_eq (by ring)
    _ ≤ _ := by rw [he];simp [f];exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

end
end VisiblePrimes
end
