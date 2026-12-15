module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Mark

/-! # Normalizing all odd primes and uniform costs of censoring -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem mark_mono (hs : 0≤s) : Monotone (markCount s) := by
  intro m n h
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩
  intro p _ _
  split
  · exact (mark_pos ‹_› hs).le
  exact le_rfl

theorem mark_bdd (hs : 0<s) : BddAbove (Set.range (markCount s)) := by
  refine ⟨(1+22*s)/s,?_⟩
  rintro _ ⟨n,rfl⟩
  apply (mark_mono hs.le n.le_succ).trans
  rw [le_div_iff₀ hs]
  linarith [(abs_le.mp (mark_uniform hs.le (Nat.succ_pos n))).2,damp_pos s (n+1)]

theorem mark_limit (hs : 0<s) :
    Tendsto (markCount s) atTop (𝓝 (totalMark s)) := by
  exact tendsto_atTop_ciSup (mark_mono hs.le) (mark_bdd hs)

theorem total_positive (hs : 0<s) : 0<totalMark s := by
  apply lt_of_lt_of_le _ (le_ciSup (mark_bdd hs) 3)
  apply sum_pos'
  · intro p _
    split
    · exact (mark_pos ‹_› hs.le).le
    exact le_rfl
  exact ⟨3,Nat.mem_primesLE.mpr ⟨le_rfl,by decide⟩,by
    rw [ite_eq_left le_rfl]
    exact mark_pos le_rfl hs.le⟩

theorem damp_limit (hs : 0<s) : Tendsto (damp s) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_neg_of_pos hs))

theorem total_error (hs : 0<s) : |s*totalMark s-1|≤22*s := by
  have h := ((mark_limit hs).const_mul s).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (damp_limit hs))
  rw [sub_zero] at h
  exact le_of_tendsto h.abs ((eventually_gt_atTop 0).mono fun _ hn => mark_uniform hs.le hn)

theorem exterior_nat (hs : 0<s) (hu : s≤1/44) (hn : 0<n) :
    |(1-markCount s n/totalMark s)-damp s n| ≤ 88*s := by
  have ht := total_error hs
  have h1 := (abs_le.mp ht).1
  have he : 1/2 ≤ s*totalMark s := by linarith
  have hd : |1-damp s n|≤1 := by
    rw [abs_le]
    constructor <;> linarith [damp_pos s n,damp_le hs.le n]
  have ha : |(s*totalMark s-1)*(1-damp s n)|≤22*s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans ht
  have hc := mark_uniform hs.le hn
  have hm : 0<s*totalMark s := by linarith
  have hf := total_positive hs
  apply le_of_mul_le_mul_left _ hm
  rw [←abs_of_pos hm,←abs_mul,abs_of_pos hm]
  have h2 : s*totalMark s*(1-markCount s n/totalMark s-damp s n) =
      (s*totalMark s-1)*(1-damp s n)-(s*markCount s n-(1-damp s n)) := by
    field_simp
    ring
  rw [h2]
  linarith [abs_sub ((s*totalMark s-1)*(1-damp s n)) (s*markCount s n-(1-damp s n)),
    mul_le_mul_of_nonneg_right he hs.le]

end
end VisiblePrimes
end
