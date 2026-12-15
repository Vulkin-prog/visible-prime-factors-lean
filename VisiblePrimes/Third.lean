module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Pricing

/-! # A single coordinate forces the quadratic order of erasure -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem third_mark (hs : 0≤s) (hu : s≤1/44) :
    s/36≤mark s 3 * inclusion s 3 := by
  have hh : log (3:ℝ)≤2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hl : 2/3≤log (3:ℝ) := by
    have h := log_le_sub_one_of_pos (show 0<(3:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have h1 : 1/2≤damp s 3 := by
    unfold damp
    norm_num
    linarith [add_one_le_exp (-(s*log 3)),mul_le_mul_of_nonneg_left hh hs]
  have h2 : 1-damp s 3≥s*log 3*damp s 3 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (s*log 3)) (damp_pos s 3).le
    unfold damp at h ⊢
    norm_num at h ⊢
    rw [←exp_add,add_neg_cancel,exp_zero] at h
    linarith
  have h3 := mark_den (p:=3) le_rfl hs
  have h4 : 1/6≤mark s 3 := by
    rw [mark,le_div_iff₀ h3]
    norm_num
    linarith [mul_le_mul hl h1 (by norm_num) (by linarith)]
  have h5 : s/6 ≤ inclusion s 3 := by
    rw [inclusion,le_div_iff₀ h3]
    norm_num
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hl h1 (by norm_num) (by linarith)) hs,
      mul_nonneg hs (damp_pos s 3).le]
  apply le_trans _ (mul_le_mul h4 h5 (by positivity) (by linarith))
  exact le_of_eq (by ring)

theorem sites_mem (n : ℕ) (i : ↥(panel n)) : 3≤sites n i :=
  (mem_filter.mp i.property).2

theorem panel_total (s : ℝ) (n : ℕ) : markSum s (sites n)=markCount s n := by
  unfold markSum sites markCount
  rw [←sum_filter]
  exact sum_attach _ (fun i => mark s i)

theorem panel_three (hn : 3≤n) : 3∈panel n :=
  mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hn,by decide⟩,le_rfl⟩

theorem panel_price (hs : 0≤s) (hn : 3≤n) :
    erasureCost s (sites n) =
    (∑ p∈panel n,mark s p*inclusion s p)/markCount s n := by
  let : Nonempty ↥(panel n) := ⟨⟨3,panel_three hn⟩⟩
  refine (erasure_price (sites_mem n) hs).trans ?_
  rw [panel_total]
  exact congrArg (·/markCount s n) (sum_attach _ (fun p => mark s p*inclusion s p))

end
end VisiblePrimes
end
