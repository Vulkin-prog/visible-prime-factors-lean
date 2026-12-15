module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Threshold

/-! # Combining marked rows with common information after deletion -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

/-- Mixtures retain the normalization of the arithmetic sample. -/
theorem mix_law (hw : Law w) (hk : ∀ i, Law (K i)) : Law (send w K) := by
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hk i).1 x),?_⟩
  unfold send
  rw [sum_comm]
  simp only [←mul_sum,fun i => (hk i).2,mul_one,hw.2]

theorem erase_sum (S : Finset ℕ) (label : ℕ → β) (H : β → ℝ) :
    (∑ z,eraseRow S label z * H z)=(∑ x∈S,H (label x))/(S.card:ℝ) := by
  simp only [eraseRow,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  simp [mul_comm]

omit [Fintype α] in
theorem erase_pool (w : ι → ℝ) (S : ι → Finset ℕ) (label : ι → ℕ → β)
    (H : β → α → ℝ) (z : α) :
    send (deleted w S label) H z =
      ∑ i, w i * ((∑ x∈S i,H (label i x) z)/(#(S i):ℝ)) := by
  unfold deleted send
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_assoc,←mul_sum]
  exact congrArg (w i * ·) (erase_sum _ _ (fun j => H j z))

omit [Fintype α] in
/-- Conditional on the retained key, the same simulation works at all origins.
An extra interval label can be part of the key. -/
theorem exact_simulation (X : ℕ) (G : α → Prop) (w : ι → ℝ) (m : ι → ℕ)
    (S : ι → Finset ℕ) (label : ι → ℕ → β) (C : ι → List ℕ → ℝ)
    (E : ι → List ℕ → α) (H : β → α → ℝ)
    (hw : ∀ i, Window X (m i) (S i))
    (he : ∀ i l,G (E i l) ↔ X < m i*l.prod)
    (hH : ∀ i,∀ x∈S i, H (label i x) = simulate (C i) (E i) ((S i).erase x)) :
    part (fun z => ¬G z) (send w (fun i => displayLaw (C i) (E i) (S i))) =
      send (deleted w S label) H := by
  funext z
  rw [erase_pool]
  have hs (i : ι) : (∑ x∈S i,H (label i x) z)/(#(S i):ℝ) =
      part (fun z => ¬G z) (displayLaw (C i) (E i) (S i)) z := by
    rw [deletion G _ (he i) (hw i)]
    congr 1
    exact sum_congr rfl fun x hx => by rw [hH i x hx]
  simp only [hs,send,part]
  split <;> simp

/-- Integrated upper bound including the arithmetic deletion map, order and stopping policy. -/
theorem stopping_upper (X : ℕ) (G : α → Prop) (u v : ι → ℝ) (m : ι → ℕ)
    (S : ι → Finset ℕ) (label : ι → ℕ → β) (C : ι → List ℕ → ℝ)
    (E : ι → List ℕ → α) (H : β → α → ℝ)
    (hu : Law u) (hv : Law v) (hc : ∀ i,Policy (C i)) (ht : Transition H)
    (hw : ∀ i, Window X (m i) (S i))
    (he : ∀ i l,G (E i l) ↔ X < m i*l.prod)
    (hH : ∀ i,∀ x∈S i, H (label i x) = simulate (C i) (E i) ((S i).erase x)) :
    tv (send u (fun i => displayLaw (C i) (E i) (S i)))
       (send v (fun i => displayLaw (C i) (E i) (S i))) ≤
    mass (send u (fun i => displayLaw (C i) (E i) (S i))) G +
      gap (deleted u S label) (deleted v S label) := by
  have hl (i : ι) := display_law (hc i) (E i) (S i)
  have hi (w : ι → ℝ) := exact_simulation X G w m S label C E H hw he hH
  rw [←add_zero (_+_)]
  apply incomplete (mix_law hu hl) (mix_law hv hl) G ht
  · rw [hi]
    simp [gap]
  · rw [hi]
    exact fun _ => le_rfl

end
end VisiblePrimes
end
