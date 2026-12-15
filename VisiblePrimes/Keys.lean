module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Delete

/-! # The exact two-integer deletion key -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

theorem factors_div {n d : ℕ} (hs : Squarefree n) (hd : d∈n.primeFactors) :
    (n/d).primeFactors = n.primeFactors.erase d := by
  have he : n/d = ∏ q∈n.primeFactors.erase d,q := by
    exact Nat.div_eq_of_eq_mul_left (Nat.mem_primeFactors.mp hd).1.pos
      ((prod_erase_mul n.primeFactors id hd).trans (Nat.prod_primeFactors_of_squarefree hs)).symm
  rw [he]
  exact Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (mem_of_mem_erase hp)).1)

/-- The key observed in the paper is enough to reconstruct the entire input of the simulation. -/
theorem reconstruct {m n d : ℕ} (hs : Squarefree n) (hd : d∈n.primeFactors) :
    (n/d).primeFactors.erase m = (n.primeFactors.erase m).erase d := by
  rw [factors_div hs hd,erase_right_comm]

omit [Fintype β] in
theorem key_transition (A B : β → ℕ) (C : ℕ → List ℕ → ℝ) (E : ℕ → List ℕ → α)
    (hc : ∀ m,Policy (C m)) : Transition (fromKey A B C E) :=
  ⟨fun _ => (simulate_bound (hc _) _ _).1,fun _ => (simulate_bound (hc _) _ _).2⟩

/-- Actual squarefree data, any finite encoding retaining the quotient and initial prime.
No row-size or prior restriction beyond the sampling interval and normalization. -/
theorem squarefree_stopping (X : ℕ) (G : α → Prop) (u v : ι → ℝ) (n m : ι → ℕ)
    (label : ι → ℕ → β) (A B : β → ℕ) (C : ℕ → List ℕ → ℝ) (E : ℕ → List ℕ → α)
    (hu : Law u) (hv : Law v) (hc : ∀ m,Policy (C m))
    (hs : ∀ i,Squarefree (n i)) (hl : ∀ i,X<n i) (hh : ∀ i,n i≤2*X)
    (hm : ∀ i,m i∈(n i).primeFactors)
    (he : ∀ m l,G (E m l) ↔ X < m*l.prod)
    (hk : ∀ i,∀ x∈(n i).primeFactors.erase (m i), A (label i x) = n i/x ∧ B (label i x)=m i) :
    let S := fun i => (n i).primeFactors.erase (m i)
    let D := fun i => displayLaw (C (m i)) (E (m i)) (S i)
    tv (send u D) (send v D) ≤ mass (send u D) G + gap (deleted u S label) (deleted v S label) := by
  dsimp only
  apply stopping_upper X G u v m _ label (C ∘ m) (E ∘ m) (fromKey A B C E) hu hv
    (fun i => hc (m i)) (key_transition A B C E hc)
    (fun i => prime_window (hs i) (hl i) (hh i) (hm i)) (fun i => he (m i))
  intro i x hx
  obtain ⟨ha,hb⟩ := hk i x hx
  simp only [fromKey,ha,hb,reconstruct (hs i) (mem_of_mem_erase hx),Function.comp_apply]

end
end VisiblePrimes
end
