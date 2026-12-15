module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Abel

/-! # The actual odd-prime mark and its local correction -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem mark_den (hp : 3≤p) (hs : 0≤s) : 0<(p:ℝ)-1-damp s p := by
  have hh : (3:ℝ)≤p := by exact_mod_cast hp
  linarith [damp_le hs p]

theorem mark_pos (hp : 3≤p) (hs : 0≤s) : 0<mark s p := by
  exact div_pos (mul_pos (log_pos (by exact_mod_cast (show 1<p by omega))) (damp_pos s p))
    (mark_den hp hs)

theorem inclusion_range (hp : 3≤p) (hs : 0≤s) : inclusion s p ∈ Set.Ico (0:ℝ) 1 := by
  have hh : (3:ℝ)≤p := by exact_mod_cast hp
  exact ⟨div_nonneg (sub_nonneg.mpr (damp_le hs p)) (mark_den hp hs).le,
    (div_lt_one (mark_den hp hs)).mpr (by linarith)⟩

theorem mark_correction (hp : p.Prime) (hs : 0≤s) :
    |(if 3≤p then mark s p else 0)-damp s p*(log p / p)| ≤ 4*correction p := by
  split
  next h =>
    let t := damp s p
    have ht : t≤1 := damp_le hs p
    have ht' : 0<t := damp_pos s p
    have hh : (3:ℝ)≤p := by exact_mod_cast h
    have h1 : (0:ℝ)<p := by linarith
    have h2 : 0<(p:ℝ)-1 := by linarith
    have h3 : 0<(p:ℝ)-1-t := mark_den h hs
    have he : mark s p - damp s p*(log p/p) =
        correction p * (t*(1+t)*((p:ℝ)-1)/((p:ℝ)-1-t)) := by
      unfold mark correction
      change log p*t/((p:ℝ)-1-t)-t*(log p/p) = _
      field_simp
      ring
    have h4 : t*(1+t)≤2 := by nlinarith
    rw [he,abs_of_nonneg, mul_comm (4:ℝ)]
    · refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (log_natCast_nonneg _) (by positivity))
      rw [div_le_iff₀ h3]
      linarith [mul_le_mul_of_nonneg_right h4 h2.le]
    exact mul_nonneg (div_nonneg (log_natCast_nonneg _) (by positivity)) (by positivity)
  next h =>
    obtain rfl : p = 2 := by have := hp.two_le;omega
    rw [zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (damp_pos _ _).le
      (div_nonneg (log_natCast_nonneg _) (by positivity)))]
    apply (mul_le_of_le_one_left (div_nonneg (log_natCast_nonneg _) (by positivity))
      (damp_le hs _)).trans
    norm_num [correction]
    linarith [log_pos one_lt_two]

/-- Uniform C_s(n) estimate with an explicit error and no restriction s≤1. -/
theorem mark_uniform (hs : 0≤s) (hn : 0<n) :
    |s*markCount s n-(1-damp s n)|≤22*s := by
  have h : |markCount s n-mainMass s n|≤4*4 := by
    rw [markCount,mainMass,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp =>
      mark_correction (Nat.mem_primesLE.mp hp).2 hs).trans (by
        rw [←mul_sum];linarith [correction_sum n]))
  apply (abs_sub_le _ (s*mainMass s n) _).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg hs]
  linarith [mul_le_mul_of_nonneg_left h hs,damped_mertens hs hn]

end
end VisiblePrimes
end
