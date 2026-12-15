module

public import VisiblePrimes.Erasure

/-! # A summable majorant for the erasure cost -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

variable {n p : ℕ} {s x y : ℝ}

theorem log_square_bound (hp : 1≤p) : (log p)^2 ≤ 4*√p := by
  have h : (0:ℝ)<p := by exact_mod_cast hp
  have hq := sqrt_pos_of_pos h
  have hq' := sqrt_pos_of_pos hq
  have h1 := log_le_sub_one_of_pos (show 0<√(√(p:ℝ))/2 by positivity)
  rw [log_div hq'.ne' two_ne_zero,log_sqrt hq.le,log_sqrt h.le] at h1
  have hl : log p≤2*√(√p) := by linarith [log_le_sub_one_of_pos two_pos]
  refine (pow_le_pow_left₀ (log_natCast_nonneg _) hl 2).trans ?_
  rw [mul_pow,sq_sqrt hq.le];norm_num

theorem erasure_term (hp : 3≤p) (hs : 0≤s) :
    mark s p*inclusion s p ≤ 72*s*(1/√((p:ℝ)-1)-1/√p) := by
  have hp' : (3:ℝ)≤p := by exact_mod_cast hp
  have h1 : (0:ℝ)<p := by linarith
  have h2 : 0<(p:ℝ)-1 := by linarith
  have h3 := mark_den hp hs
  have h4 := sqrt_pos_of_pos h1
  have h5 := gap_root (sqrt_pos_of_pos h2) h4 (by rw [sq_sqrt h2.le,sq_sqrt h1.le];ring)
  have h6 := damp_le hs p
  have h7 := damp_pos s p
  have hd : 1-damp s p ≤ s*log p := by
    unfold damp
    linarith [add_one_le_exp (-s*log p)]
  let D := (p:ℝ)-1-damp s p
  have hD : (p:ℝ)≤3*D := by unfold D;linarith
  calc
    _ ≤ log p/D * (s*log p/D) := by
      refine mul_le_mul ?_ (div_le_div_of_nonneg_right hd h3.le)
        (inclusion_range hp hs).1 (div_nonneg (log_natCast_nonneg _) h3.le)
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (log_natCast_nonneg _) h6) h3.le
    _ = s*log p^2/D^2 := by rw [div_mul_div_comm,pow_two D];ring
    _ ≤ s*(4*√p)/((p:ℝ)/3)^2 := by
      have : (0:ℝ)<D := h3
      gcongr
      · exact log_square_bound (by omega)
      linarith
    _ = 18*s*(2/(√p^2*√p)) := by
      rw [sq_sqrt h1.le]
      field_simp
      rw [sq_sqrt h1.le]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h5 hs]

theorem erasure_sum (hs : 0≤s) (S : Finset ℕ) (hp : ∀ p∈S,3≤p) :
    ∑ p∈S,mark s p*inclusion s p ≤ 72*s := by
  suffices ∀ n : ℕ,1≤n → (∀ p∈S,p≤n) →
      ∑ p∈S,mark s p*inclusion s p ≤ 72*s*(1-1/√n) by
    obtain ⟨n,hn⟩ := S.bddAbove
    exact (this (max 1 n) (le_max_left _ _)
      (fun _ h => (hn h).trans (le_max_right _ _))).trans
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  induction S using Finset.induction_on_max with
  | empty =>
    intro n hn _
    rw [sum_empty]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (one_div_le_one_div_of_le one_pos (one_le_sqrt.mpr (by exact_mod_cast hn)) |>.trans
        (by simp)))
  | insert p S h ih =>
    intro n hn hu
    have hpn := hu p (mem_insert_self _ _)
    have hpe := hp p (mem_insert_self _ _)
    have hi := ih (fun i hi => hp i (mem_insert_of_mem hi)) (p-1)
      (by omega) (fun i hi => by have := h i hi;omega)
    rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one] at hi
    have hq : 1/√(n:ℝ) ≤ 1/√(p:ℝ) :=
      one_div_le_one_div_of_le (sqrt_pos_of_pos (by exact_mod_cast (show 0<p by omega)))
        (sqrt_le_sqrt (by exact_mod_cast hpn))
    rw [sum_insert (fun h' => (h p h').false)]
    linarith [erasure_term hpe hs, mul_le_mul_of_nonneg_left hq hs]

end
end VisiblePrimes
end
