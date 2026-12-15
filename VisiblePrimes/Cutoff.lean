module

public import VisiblePrimes.Exterior
public import VisiblePrimes.Windows

/-! # Uniform control at every real cutoff, before an arithmetic approximation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section

variable {n p : ℕ} {s x y : ℝ}

theorem damp_real (hs : 0<s) (hy : 1≤y) :
    |damp s ⌊y⌋₊ - exp (-s*log y)| ≤ s := by
  let n := ⌊y⌋₊
  have hn : 0<n := Nat.floor_pos.mpr hy
  have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have h1 := log_le_log hp (Nat.floor_le (by linarith : 0≤y))
  have h2 : log y ≤ log (n+1:ℕ) := by
    apply log_le_log (by linarith)
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one y).le
  have h3 : exp (-s*log y)≤damp s n :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_right (add_one_le_exp (-s*(log y-log n))) (damp_pos s n).le
  unfold damp at h4
  rw [←exp_add,show -s*(log y-log n)+ -s*log n= -s*log y by ring] at h4
  rw [abs_of_nonneg (sub_nonneg.mpr h3)]
  change damp s n-exp (-s*log y) ≤ s
  have h5 := mul_le_of_le_one_right (damp_pos s n).le
    (show log y -log n≤1 by linarith [log_step hn])
  have h6 := mul_le_mul_of_nonneg_left (h5.trans (damp_le hs.le n)) hs.le
  unfold damp at h6 ⊢
  linarith

/-- Uniform exponential exterior profile at all real cutoffs. -/
theorem exterior_real (hs : 0<s) (hu : s≤1/44) (hy : 1≤y) :
    |exterior s y-exp (-s*log y)|≤89*s := by
  apply (abs_sub_le _ (damp s ⌊y⌋₊) _).trans
  unfold exterior
  linarith [exterior_nat hs hu (Nat.floor_pos.mpr hy),damp_real hs hy]

/-- Vanishing exterior cost for any widening sequence. -/
theorem exterior_vanish {s y : ℕ → ℝ} (hs : ∀ n,0<s n) (hy : ∀ n,1≤y n)
    (h : Tendsto s atTop (𝓝 0)) (hw : Tendsto (fun n => s n*log (y n)) atTop atTop) :
    Tendsto (fun n => exterior (s n) (y n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => exp (-(s n)*log (y n))) atTop (𝓝 0) := by
    simp_rw [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hw)
  have hh := (h.const_mul 89)
  rw [mul_zero] at hh
  have hb := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/44))
  have hξ : Tendsto (fun n => exterior (s n) (y n)-exp (-(s n)*log (y n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hh.neg) hh
    · exact hb.mono fun n hn => (abs_le.mp (exterior_real (hs n) hn.le (hy n))).1
    exact hb.mono fun n hn => (abs_le.mp (exterior_real (hs n) hn.le (hy n))).2
  simpa using hξ.add he

end
end VisiblePrimes
end
