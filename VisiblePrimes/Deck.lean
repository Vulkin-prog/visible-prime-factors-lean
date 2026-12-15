module

public import VisiblePrimes.BasisData
public import VisiblePrimes.Stopping

/-! # Uniform ordering by drawing the hidden last label first -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
public section

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable {p q r : α → ℝ} {w : ι → ℝ} {M K : ι → α → ℝ} {a b ε : ℝ}

theorem mem_orders {S : Finset ℕ} {l : List ℕ} :
    l∈orders S ↔ l.Nodup ∧ l.toFinset = S := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr S.nodup_toList,by ext i;simp [h.mem_iff]⟩
  · rintro ⟨hl,hs⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hl S.nodup_toList (by simp [hs])

theorem orders_count (S : Finset ℕ) : #(orders S) = S.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations,length_toList]

theorem last_orders {x : ℕ} {l : List ℕ} {S : Finset ℕ} :
    x::l ∈ orders S ↔ x∈S ∧ l∈orders (S.erase x) := by
  simp only [mem_orders,List.nodup_cons,List.toFinset_cons]
  constructor
  · rintro ⟨⟨h,hl⟩,rfl⟩
    exact ⟨mem_insert_self ..,hl,by simp [h]⟩
  · rintro ⟨hx,hl,he⟩
    exact ⟨⟨fun h => (notMem_erase x S) (he ▸ List.mem_toFinset.mpr h),hl⟩,he ▸ insert_erase hx⟩

theorem last_sum {S : Finset ℕ} (h : S.Nonempty) (f : List ℕ → ℝ) :
    ∑ l ∈ orders S,f l = ∑ x ∈ S,∑ l ∈ orders (S.erase x),f (x::l) := by
  symm
  rw [sum_sigma' S (fun x => orders (S.erase x)) (fun x l => f (x::l))]
  apply sum_bij (fun a _ => a.1::a.2)
  · exact fun a ha => last_orders.mpr (mem_sigma.mp ha)
  · rintro ⟨x,l⟩ _ ⟨y,m⟩ _ he
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  · rintro (_|⟨x,l⟩) hl
    · have hh := (mem_orders.mp hl).2
      simp [←hh] at h
    · exact ⟨⟨x,l⟩,mem_sigma.mpr (last_orders.mp hl),rfl⟩
  · exact fun _ _ => rfl

/-- Exact disintegration of uniform order. No replacement and no independence assumption. -/
theorem last_first {S : Finset ℕ} (h : S.Nonempty) (f : List ℕ → ℝ) :
    orderMean S f =
      (∑ x∈S,orderMean (S.erase x) (fun l => f (x::l)))/(S.card:ℝ) := by
  unfold orderMean
  rw [last_sum h]
  have hc : S.card.factorial = (S.card-1).factorial*S.card := by
    have hi := Nat.factorial_succ (S.card-1)
    rw [Nat.sub_add_cancel (card_pos.mpr h),Nat.mul_comm] at hi
    exact hi
  rw [hc,Nat.cast_mul,div_mul_eq_div_div]
  congr 1
  simp only [div_eq_mul_inv]
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [card_erase_of_mem hx]

end
end VisiblePrimes
end
