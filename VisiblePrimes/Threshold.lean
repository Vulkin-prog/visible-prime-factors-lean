module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Policy

/-! # Threshold recognition and exact simulation after the second deletion -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}
variable {c : List ℕ → ℝ} {e : List ℕ → α} {S : Finset ℕ} {l : List ℕ} {m X : ℕ}

/-- A squarefree marked origin in the sampling dyad gives exactly this window. -/
theorem prime_window {n : ℕ} (hn : Squarefree n) (hl : X<n) (hu : n≤2*X)
    (hm : m∈n.primeFactors) : Window X m (n.primeFactors.erase m) := by
  have he : (m * ∏ p∈n.primeFactors.erase m,p)=n :=
    (mul_prod_erase n.primeFactors id hm).trans (Nat.prod_primeFactors_of_squarefree hn)
  unfold Window
  rw [he]
  exact ⟨hl,hu,fun p hp => (Nat.mem_primeFactors.mp (mem_of_mem_erase hp)).1.two_le⟩

theorem order_prod (hl : l∈orders S) : l.prod = ∏ p∈S,p := by
  have hp := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  exact hp.prod_eq.trans S.prod_toList

theorem suffix_small {x : ℕ} (hb : m*(x::l).prod≤2*X) (hx : 2≤x) :
    m*l.prod≤X := by
  rw [List.prod_cons,←mul_assoc,mul_comm m, mul_assoc] at hb
  have := (Nat.mul_le_mul_right (m*l.prod) hx).trans hb
  omega

omit [Fintype α] in
theorem early_vanish (G : α → Prop) (c : List ℕ → ℝ)
    (he : ∀ l,G (e l) ↔ X < m*l.prod) (hb : m*l.prod ≤ 2*X)
    (hs : ∀ x∈l,2≤x) {z : α} (hz : G z) : early c e l z=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h := suffix_small hb (hs x (by simp))
    have hne : e l ≠ z := fun eq => (not_lt.mpr h) ((he l).mp (eq.symm ▸ hz))
    rw [early_step,trial,ite_eq_right hne,add_zero]
    exact ih (by omega) (fun a ha => hs a (by simp [ha]))

omit [Fintype α] in
/-- On a full order, discarding completed outputs leaves exactly the early mass. -/
theorem part_finish (G : α → Prop) (c : List ℕ → ℝ)
    (he : ∀ l,G (e l) ↔ X < m*l.prod) (hw : Window X m S)
    (hl : l∈orders S) (z : α) :
    part (fun x => ¬G x) (finish c e l) z = early c e l z := by
  have h := order_prod hl
  have hg := (he l).mpr (by rw [h];exact hw.1)
  by_cases hz : G z
  · have hs : ∀ x∈l,2≤x := fun x hx => hw.2.2 x (by
      rw [← (mem_orders.mp hl).2];exact List.mem_toFinset.mpr hx)
    rw [early_vanish G c he (by rw [h];exact hw.2.1) hs hz]
    simp [part,hz]
  · have hne : e l≠z := fun h => hz (h ▸ hg)
    simp [part,hz,finish,hne]

omit [Fintype α] in
/-- The common incomplete submeasure is simulated using only the remaining set.
The empty deck has no possible deletion. -/
theorem deletion (G : α → Prop) (c : List ℕ → ℝ)
    (he : ∀ l,G (e l) ↔ X < m*l.prod) (hw : Window X m S) (z : α) :
    part (fun x => ¬G x) (displayLaw c e S) z =
      (∑ x∈S,simulate c e (S.erase x) z)/(S.card:ℝ) := by
  have hh : part (fun x => ¬G x) (displayLaw c e S) z =
      orderMean S (fun l => early c e l z) := by
    unfold part displayLaw orderMean
    by_cases hz : G z
    · simp only [hz,not_true,ite_false]
      rw [sum_eq_zero (fun l hl => (part_finish G c he hw hl z).symm.trans
        (by simp [part,hz])),zero_div]
    · simp only [hz,not_false_eq_true,ite_true]
      congr 1
      exact sum_congr rfl fun l hl => by simpa only [part,hz,not_false_eq_true,ite_true]
        using (part_finish G c he hw hl z)
  rw [hh]
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    simp [orderMean,orders,early]
  · rw [last_first h]
    rfl

end
end VisiblePrimes
end
