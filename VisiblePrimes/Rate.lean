module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Normal

/-! # A linear inverse-window rate from Kolmogorov error -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

open MeasureTheory
variable {ι α : Type} [Fintype ι] [Fintype α]
variable {w : ι → ℝ} {Z : ι → ℂ} {A K : ι → ℝ} {R S h m ε a b : ℝ}

theorem cell_rate (hw : Law w) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (k : ℤ) :
    cell w (fun i => h*K i) k ≤ 2/5/(h*S)+2*ε := by
  let a := ((k:ℝ)/h-m)/S
  let b := (((k:ℝ)+1)/h-m)/S
  have he : b-a=1/(h*S) := by unfold a b;field_simp;ring
  have hab : a≤b := sub_nonneg.mp (he.symm ▸ (by positivity : 0≤1/(h*S)))
  rw [show 2/5/(h*S)=2/5*(b-a) by rw [he];ring]
  refine empirical_cell hw hK hab _ ?_
  intro i hi
  have hi' : ⌊h*K i⌋=k := (mem_filter.mp hi).2
  have h1 := Int.floor_le (h*K i)
  have h2 := Int.lt_floor_add_one (h*K i)
  rw [hi',mul_comm h] at h1 h2
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right ((div_le_iff₀ hh).mpr h1) _) hs.le,
    div_le_div_of_nonneg_right (sub_le_sub_right ((le_div_iff₀ hh).mpr h2.le) _) hs.le⟩

/-- Inverse first power of scaled width, uniformly over multipliers and centres. -/
theorem window_rate (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (a : ℝ) :
    window w K Z a h ≤ 4/(h*S)+20*ε := by
  apply (pair_criterion hw hz K a hh).2.1.trans
  let A := fun i => h*K i
  have hc : sameCell w A ≤ 2/5/(h*S)+2*ε := by
    unfold sameCell
    calc
      _ ≤ ∑ k∈cells A,cell w A k*(2/5/(h*S)+2*ε) := by
        refine sum_le_sum fun k _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (cell_rate hw hh hs hK _)
          (sum_nonneg fun i _ => hw.1 i)
      _ = _ := by rw [←sum_mul,cell_sum,hw.2,one_mul]
  change 10*sameCell w A≤_
  simp only [div_eq_mul_inv] at hc ⊢
  linarith

theorem worst_rate (hw : Law w) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) :
    worst w K h ≤ 4/(h*S)+20*ε := by
  apply csSup_le
  · exact ⟨_,fun _ => 1,0,fun _ => by simp,rfl⟩
  rintro _ ⟨Z,a,hz,rfl⟩
  exact window_rate hw hz hh hs hK a

theorem fixed_le_worst (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ)
    (a : ℝ) (hh : 0<h) : window w K Z a h ≤ worst w K h := by
  apply le_csSup
  · refine ⟨4*window w K (fun _ => 1) 0 h,?_⟩
    rintro _ ⟨Z',a',hz',rfl⟩
    exact compare_windows hw hz' K a' hh
  exact ⟨Z,a,hz,rfl⟩

theorem worst_nn (hw : Law w) (K : ι → ℝ) (hh : 0<h) : 0≤worst w K h := by
  apply le_trans _ (fixed_le_worst (Z:=fun _ => 1) hw (fun _ => by simp) K 0 hh)
  rw [central_window _ _ hh]
  exact energy_nn _ _

end
end VisiblePrimes
end
