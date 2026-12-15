module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Rows

/-! # Sharpness of the distinct conditioning and disintegration constants -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

theorem outside_law (hp : Law p) (ha : 0≤a) (hb : a≤1) : Law (outside a p) := by
  constructor
  · rintro (_|x)
    · exact sub_nonneg.mpr hb
    · exact mul_nonneg ha (hp.1 _)
  · simp [Fintype.sum_option,outside,←mul_sum,hp.2]

/-- Equality for arbitrary given conditional laws at any common event probability. -/
theorem outside_exact (ha : 0≤a) (p q : α → ℝ) :
    tv (outside a p) (outside a q) = a*tv p q := by
  simp only [tv,Fintype.sum_option,outside,sub_self,abs_zero,zero_add,
    ←mul_sub,abs_mul,abs_of_nonneg ha,←mul_sum]
  ring

theorem coin_law (ha : 0≤a) (hb : a≤1) : Law (coin a) := by
  constructor
  · intro x;unfold coin;split;assumption;linarith
  · simp [coin]

theorem coin_tv (a b : ℝ) : tv (coin a) (coin b) = |a-b| := by
  simp [tv,coin,abs_sub_comm b a]

theorem tilted_law (ha : 0≤a) (hb : a≤1) (i : Bool) : Law (tilted a i) := by
  apply coin_law <;> split <;> nlinarith [sq_nonneg (a-1)]

theorem joint_cost (ha : 0≤a) :
    tv (table (coin (1/2)) (tilted a)) (table (coin ((1-a)/2)) (fun _ => coin a)) = a/2 := by
  simp only [tv,Fintype.sum_prod_type,Fintype.sum_bool,table,coin,tilted,
    Bool.false_eq_true,ite_true,ite_false]
  ring_nf
  simp [abs_of_nonneg ha,abs_mul]
  ring

theorem row_cost (ha : 0≤a) (hb : a≤1) :
    (∑ i,coin (1/2) i * tv (tilted a i) (coin a)) = a*(1-a) := by
  simp only [Fintype.sum_bool,tilted,coin_tv,coin,Bool.false_eq_true,ite_true,ite_false]
  rw [abs_of_nonneg (by nlinarith : 0≤2*a-a^2-a),abs_of_nonpos (by nlinarith : a^2-a≤0)]
  ring

/-- No constant below two is valid for mean disintegration with unequal priors,
even for a product reference on two cofactor values and two possible outputs. -/
theorem disintegration_sharp (b : ℝ) (hb : b<2) :
    ∃ (u v : Bool → ℝ) (K : Bool → Bool → ℝ) (p : Bool → ℝ),
    Law u ∧ Law v ∧ (∀ i,Law (K i)) ∧ Law p ∧
      b*tv (table u K) (table v (fun _ => p)) < ∑ i,u i*tv (K i) p := by
  let a := min (1/2) ((2-b)/4)
  have ha : 0<a := lt_min (by norm_num) (by linarith)
  have hl : a≤1 := (min_le_left _ _).trans (by norm_num)
  have hx : b<2*(1-a) := by linarith [show a≤(2-b)/4 from min_le_right _ _]
  refine ⟨_,_,_,_,coin_law (a:=1/2) (by norm_num) (by norm_num),
    coin_law (a:=(1-a)/2) (by linarith) (by linarith),
    tilted_law ha.le hl,coin_law ha.le hl,?_⟩
  rw [joint_cost ha.le,row_cost ha.le hl]
  linarith [mul_lt_mul_of_pos_left hx ha]

end
end VisiblePrimes
end
