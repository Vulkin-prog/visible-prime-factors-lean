module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Bernoulli

/-! # Direct primewise tilt, including the prescribed mark -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι : Type} [Fintype ι] {P : ι → ℕ} {s : ℝ}

theorem tilt_factor {p : ℕ} (hp : 3≤p) (hs : 0≤s) (b x : Bool) :
    coin (1/((p:ℝ)-1)) x * tiltBit s p b x =
    (1-damp s p/((p:ℝ)-1))*(if b then mark s p else 1)*
      coin (if b then 1 else inclusion s p) x := by
  have h' : (3:ℝ)≤p := by exact_mod_cast hp
  have h1 : (0:ℝ)<p-1 := by linarith
  have h2 := mark_den hp hs
  cases b <;> cases x <;> simp [coin,tiltBit,mark,inclusion] <;> field_simp
  ring

theorem tilt_separate (hp : ∀ i,3≤P i) (hs : 0≤s) (z : ι × (ι → Bool)) :
    raw s P z = normalizer s P*mark s (P z.1)*markedRow s P z.1 z.2 := by
  rw [raw,pool,←prod_mul_distrib]
  simp_rw [fun i => tilt_factor (hp i) hs]
  simp only [decide_eq_true_eq,prod_mul_distrib,Fintype.prod_ite_eq',markedRow,pool,normalizer]

/-- Exact finite version of the model normalization in Section 5. -/
theorem tilt_exact (hp : ∀ i,3≤P i) (hs : 0≤s) :
    ∑ z,raw s P z = normalizer s P*markSum s P := by
  simp only [Fintype.sum_prod_type,tilt_separate hp hs,←mul_sum,
    fun i => (marked_row_law hp hs i).2,mul_one,markSum]

/-- The product model gives exactly the relative weights of all marked lists. -/
theorem tilt_model [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) (z : ι × (ι → Bool)) :
    raw s P z = (∑ y,raw s P y)*model s P z := by
  have h : 0<markSum s P := sum_pos (fun i _ => mark_pos (hp i) hs) univ_nonempty
  rw [tilt_separate hp hs,tilt_exact hp hs,model,table,markLaw]
  field_simp

end
end VisiblePrimes
end
