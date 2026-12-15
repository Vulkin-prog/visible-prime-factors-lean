module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Damping

/-! # Endpoint compensation and a bound uniform in the cutoff -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {n p : ℕ} {s x y : ℝ}

theorem compensated (hs : 0≤s) (hn : 0<n) :
    |compError s n|≤6*s*(1-damp s n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have he : Nat.primesLE 1 = ∅ := by
      ext p
      rw [Nat.mem_primesLE]
      simp only [notMem_empty,iff_false]
      rintro ⟨hp,hq⟩
      exact hq.one_lt.not_ge hp
    simp [compError,mainMass,logWeights,he,damp]
  | succ n hn ih =>
    have hm := mul_le_mul_of_nonneg_left (first_mertens hn)
      (mul_nonneg hs (sub_nonneg.mpr (damp_drop hs hn)))
    have h := damp_step hs hn
    have hg := abs_le.mp ih
    have hm' := abs_le.mp (show |s*(damp s n-damp s (n+1))*(logWeights n-log n)|
        ≤ s*(damp s n-damp s (n+1))*5 by
      rw [abs_mul,abs_of_nonneg (mul_nonneg hs (sub_nonneg.mpr (damp_drop hs hn)))]
      exact hm)
    have ht := abs_le.mp h
    unfold compError at hg ⊢
    rw [mass_step,abs_le]
    constructor <;> linarith only [hg.1,hg.2,hm'.1,hm'.2,ht.1,ht.2]

/-- Weighted first-prime estimate for every nonnegative s and every endpoint. -/
theorem damped_mertens (hs : 0≤s) (hn : 0<n) :
    |s*mainMass s n-(1-damp s n)|≤6*s := by
  have h := compensated hs hn
  have he : |s*damp s n*(logWeights n-log n)|≤s*damp s n*5 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hs (damp_pos s n).le)]
    exact mul_le_mul_of_nonneg_left (first_mertens hn) (mul_nonneg hs (damp_pos s n).le)
  have hu := abs_le.mp he
  have hv := abs_le.mp h
  unfold compError at hv
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hs (damp_pos s n).le]

end
end VisiblePrimes
end
