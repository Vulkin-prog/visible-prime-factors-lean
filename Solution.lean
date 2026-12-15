module

public import VisiblePrimes

/-! # Proofs of the advertised statements -/

open Finset Real Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section
variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]

/-- Exact identity. Only the directed discrepancy on the incomplete side is needed. -/
theorem Results.stopping_identity {p q : α → ℝ} (hp : Law p) (hq : Law q) (G : α → Prop) :
    tv p q + overlap G p q =
      mass p G + gap (part (fun x => ¬G x) p) (part (fun x => ¬G x) q) :=
  VisiblePrimes.stopping_identity hp hq G

/-- The worse of the two one-sided errors suffices, uniformly over all stopping rules. -/
theorem Results.adaptive {p q : α → ℝ} {K : ι → α → ℝ} {ε : ℝ} (hp : Law p) (hq : Law q) (G E : α → Prop)
    (h : Transition K) (u v : ι → ℝ)
    (h₁ : gap (part (fun x => ¬G x) p) (send u K) ≤ ε)
    (h₂ : ∀ x, send v K x ≤ part (fun x => ¬G x) q x) :
    |tv p q - mass p G| ≤ max (gap u v+ε)
      (mass p (fun x => G x ∧ ¬E x) + mass q (fun x => G x ∧ E x)) :=
  VisiblePrimes.adaptive hp hq G E h u v h₁ h₂

/-- Factorial normalization for the uniform deck of unmarked primes. -/
theorem Results.orders_count  (S : Finset ℕ) : #(orders S) = S.card.factorial :=
  VisiblePrimes.orders_count S

/-- Exact disintegration of uniform order. No replacement and no independence assumption. -/
theorem Results.last_first  {S : Finset ℕ} (h : S.Nonempty) (f : List ℕ → ℝ) :
    orderMean S f =
      (∑ x∈S,orderMean (S.erase x) (fun l => f (x::l)))/(S.card:ℝ) :=
  VisiblePrimes.last_first h f

/-- The random stopping display is a probability measure. -/
theorem Results.display_law {c : List ℕ → ℝ} (h : Policy c) (e : List ℕ → α) (S : Finset ℕ) :
    Law (displayLaw c e S) :=
  VisiblePrimes.display_law h e S

omit [Fintype α] in
/-- The common incomplete submeasure is simulated using only the remaining set.
The empty deck has no possible deletion. -/
theorem Results.deletion {e : List ℕ → α} {S : Finset ℕ}  {m X : ℕ} (G : α → Prop) (c : List ℕ → ℝ)
    (he : ∀ l,G (e l) ↔ X < m*l.prod) (hw : Window X m S) (z : α) :
    part (fun x => ¬G x) (displayLaw c e S) z =
      (∑ x∈S,simulate c e (S.erase x) z)/(S.card:ℝ) :=
  VisiblePrimes.deletion G c he hw z

omit [Fintype α] in
/-- Conditional on the retained key, the same simulation works at all origins.
An extra interval label can be part of the key. -/
theorem Results.exact_simulation  (X : ℕ) (G : α → Prop) (w : ι → ℝ) (m : ι → ℕ)
    (S : ι → Finset ℕ) (label : ι → ℕ → β) (C : ι → List ℕ → ℝ)
    (E : ι → List ℕ → α) (H : β → α → ℝ)
    (hw : ∀ i, Window X (m i) (S i))
    (he : ∀ i l,G (E i l) ↔ X < m i*l.prod)
    (hH : ∀ i,∀ x∈S i, H (label i x) = simulate (C i) (E i) ((S i).erase x)) :
    part (fun z => ¬G z) (send w (fun i => displayLaw (C i) (E i) (S i))) =
      send (deleted w S label) H :=
  VisiblePrimes.exact_simulation X G w m S label C E H hw he hH

/-- Integrated upper bound including the arithmetic deletion map, order and stopping policy. -/
theorem Results.stopping_upper  (X : ℕ) (G : α → Prop) (u v : ι → ℝ) (m : ι → ℕ)
    (S : ι → Finset ℕ) (label : ι → ℕ → β) (C : ι → List ℕ → ℝ)
    (E : ι → List ℕ → α) (H : β → α → ℝ)
    (hu : Law u) (hv : Law v) (hc : ∀ i,Policy (C i)) (ht : Transition H)
    (hw : ∀ i, Window X (m i) (S i))
    (he : ∀ i l,G (E i l) ↔ X < m i*l.prod)
    (hH : ∀ i,∀ x∈S i, H (label i x) = simulate (C i) (E i) ((S i).erase x)) :
    tv (send u (fun i => displayLaw (C i) (E i) (S i)))
       (send v (fun i => displayLaw (C i) (E i) (S i))) ≤
    mass (send u (fun i => displayLaw (C i) (E i) (S i))) G +
      gap (deleted u S label) (deleted v S label) :=
  VisiblePrimes.stopping_upper X G u v m S label C E H hu hv hc ht hw he hH

/-- The key observed in the paper is enough to reconstruct the entire input of the simulation. -/
theorem Results.reconstruct  {m n d : ℕ} (hs : Squarefree n) (hd : d∈n.primeFactors) :
    (n/d).primeFactors.erase m = (n.primeFactors.erase m).erase d :=
  VisiblePrimes.reconstruct hs hd

/-- Actual squarefree data, any finite encoding retaining the quotient and initial prime.
No row-size or prior restriction beyond the sampling interval and normalization. -/
theorem Results.squarefree_stopping  (X : ℕ) (G : α → Prop) (u v : ι → ℝ) (n m : ι → ℕ)
    (label : ι → ℕ → β) (A B : β → ℕ) (C : ℕ → List ℕ → ℝ) (E : ℕ → List ℕ → α)
    (hu : Law u) (hv : Law v) (hc : ∀ m,Policy (C m))
    (hs : ∀ i,Squarefree (n i)) (hl : ∀ i,X<n i) (hh : ∀ i,n i≤2*X)
    (hm : ∀ i,m i∈(n i).primeFactors)
    (he : ∀ m l,G (E m l) ↔ X < m*l.prod)
    (hk : ∀ i,∀ x∈(n i).primeFactors.erase (m i), A (label i x) = n i/x ∧ B (label i x)=m i) :
    let S := fun i => (n i).primeFactors.erase (m i)
    let D := fun i => displayLaw (C (m i)) (E (m i)) (S i)
    tv (send u D) (send v D) ≤ mass (send u D) G + gap (deleted u S label) (deleted v S label) :=
  VisiblePrimes.squarefree_stopping X G u v n m label A B C E hu hv hc hs hl hh hm he hk

/-- Conditioning costs at most the reciprocal of the larger event mass.
This improves the factor two in the last paragraph on the exterior mark. -/
theorem Results.sharp_condition {p q : α → ℝ} {a b : ℝ} {u v : α → ℝ} {G : α → Prop}
    (hu : Law u) (hv : Law v) (hp : OnEvent u G a p) (hq : OnEvent v G b q) :
    max a b*tv p q ≤ tv u v :=
  VisiblePrimes.sharp_condition hu hv hp hq

/-- Equality for arbitrary given conditional laws at any common event probability. -/
theorem Results.outside_exact {a : ℝ} (ha : 0≤a) (p q : α → ℝ) :
    tv (outside a p) (outside a q) = a*tv p q :=
  VisiblePrimes.outside_exact ha p q

/-- For common priors the mean conditional discrepancy is exactly joint variation. -/
theorem Results.same_rows {w : ι → ℝ} (hw : ∀ i,0≤w i) (K M : ι → α → ℝ) :
    tv (table w K) (table w M)=∑ i,w i*tv (K i) (M i) :=
  VisiblePrimes.same_rows hw K M

/-- The comparison uses the actual row weights even with a different reference prior. -/
theorem Results.mean_rows {w : ι → ℝ} {M K : ι → α → ℝ} (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i)) :
    (∑ i,w i*tv (K i) (M i)) ≤ 2*tv (table w K) (table v M) :=
  VisiblePrimes.mean_rows hw v h g

/-- Even the projection may be selected separately at every observed cofactor.
A pointwise maximizing choice gives the supremum over any finite family. -/
theorem Results.adaptive_rows {w : ι → ℝ} {M K : ι → α → ℝ} (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i))
    (R : ι → α → β → ℝ) (hr : ∀ i,Transition (R i)) :
    (∑ i,w i*tv (send (K i) (R i)) (send (M i) (R i))) ≤
      2*tv (table w K) (table v M) :=
  VisiblePrimes.adaptive_rows hw v h g R hr

omit [Fintype γ] in
/-- The mean of the row-wise maximum, including arbitrary randomized post-processing. -/
theorem Results.row_maximum {w : ι → ℝ} {M K : ι → α → ℝ} (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i))
    (R : γ → ι → α → β → ℝ) (hr : ∀ j i,Transition (R j i)) (S : Finset γ) (hs : S.Nonempty) :
    (∑ i,w i*S.sup' hs (fun j => tv (send (K i) (R j i)) (send (M i) (R j i)))) ≤
      2*tv (table w K) (table v M) :=
  VisiblePrimes.row_maximum hw v h g R hr S hs

/-- No constant below two is valid for mean disintegration with unequal priors,
even for a product reference on two cofactor values and two possible outputs. -/
theorem Results.disintegration_sharp   (b : ℝ) (hb : b<2) :
    ∃ (u v : Bool → ℝ) (K : Bool → Bool → ℝ) (p : Bool → ℝ),
    Law u ∧ Law v ∧ (∀ i,Law (K i)) ∧ Law p ∧
      b*tv (table u K) (table v (fun _ => p)) < ∑ i,u i*tv (K i) p :=
  VisiblePrimes.disintegration_sharp b hb

/-- Giving exterior marks their exact names costs nothing against a visible reference. -/
theorem Results.exact_labels  {u v : α ⊕ β → ℝ} (hu : ∀ z,0≤u z)
    (hz : ∀ y,v (.inr y)=0) : tv (hide u) (hide v) = tv u v :=
  VisiblePrimes.exact_labels hu hz

/-- Uniform over all projections, with the exact exterior probability a at the large cutoff. -/
theorem Results.projected {a : ℝ} {u v r : α ⊕ β → ℝ} (hu : Law u) (hr : Law r)
    (hz : ∀ y,v (.inr y)=0) (ha : 0≤a) (hb : a≤1)
    (H : α ⊕ β → γ → ℝ) (hh : Transition H) :
    tv (send u H) (send (censor a v r) H) ≤ (1-a)*tv (hide u) (hide v)+a :=
  VisiblePrimes.projected hu hr hz ha hb H hh

/-- A finite error envelope simultaneously handles naming, censoring and conditioning. -/
theorem Results.visible_distance {a b : ℝ} {u v r : α ⊕ β → ℝ} (hu : Law u) (hr : Law r)
    (hz : ∀ y,v (.inr y)=0) (ha : 0≤a) (hb : a≤1)
    (H : α ⊕ β → γ → ℝ) (hh : Transition H)
    {p q : γ → ℝ} (hp : Law p) (hq : Law q) (hd : ∀ x,p x=0 ∨ q x=0)
    (hδ : 0≤b) (he : send (censor a v r) H = censor b p q) :
    |tv (send u H) p - b| ≤ (1-a)*tv (hide u) (hide v)+a :=
  VisiblePrimes.visible_distance hu hr hz ha hb H hh hp hq hd hδ he

/-- Box transform, including frequency zero and both signs. -/
theorem Results.wave_integral  (d R : ℝ) :
    ∫ t in -R..R,wave d t = ((2*R*sinc (d*R):ℝ):ℂ) :=
  VisiblePrimes.wave_integral d R

/-- On the diagonal each coefficient is multiplied by exactly the area. -/
theorem Results.box_transform  (Z : ι → ℂ) (A : ι → ℝ) (R S : ℝ) :
    (box Z A R S:ℂ) =
    ∑ z : ι × ι, pair Z z * (edge S (A z.1-A z.2):ℂ) * (edge R (A z.1-A z.2):ℂ) :=
  VisiblePrimes.box_transform Z A R S

/-- Inner square, used to certify a positive lower bound by pair concentration. -/
theorem Results.box_lower  (Z : ι → ℂ) (A : ι → ℝ) : box Z A (1/2) (1/2) ≤ 2*energy Z A :=
  VisiblePrimes.box_lower Z A

/-- Outer rectangle, used for the upper bound, without an absolute value on a single sinc. -/
theorem Results.box_upper  (Z : ι → ℂ) (A : ι → ℝ) : 4*energy Z A ≤ box Z A 1 2 :=
  VisiblePrimes.box_upper Z A

/-- Four times the central unweighted energy bounds all bounded modulations.
This holds for every real-valued statistic on a finite sample. -/
theorem Results.central_control {w : ι → ℝ} {Z : ι → ℂ} (hw : ∀ i,‖Z i‖≤w i) (A : ι → ℝ) :
    energy Z A ≤ 4*central w A :=
  VisiblePrimes.central_control hw A

/-- Substantial local concentrations always force nonzero central energy. -/
theorem Results.collision_lower {w : ι → ℝ} (hw : ∀ i,0≤w i) (A : ι → ℝ) :
    3/8*closePairs w A ≤ central w A :=
  VisiblePrimes.collision_lower hw A

/-- Uniform row sum for the symmetric majorant of the product kernel. -/
theorem Results.row_bound  (s : Finset ℤ) (a : ℤ) :
    ∑ b ∈ s,cellWeight (b-a) ≤ 10 :=
  VisiblePrimes.row_bound s a

/-- Diagonal control of the quadratic form for any finite collection of cells. -/
theorem Results.quadratic_form  (s : Finset ℤ) (p : ℤ → ℝ) :
    ∑ a∈s,∑ b∈s,p a*p b*cellWeight (a-b) ≤ 10*∑ a∈s,p a^2 :=
  VisiblePrimes.quadratic_form s p

/-- No smoothness, scale, Gaussian limit, or spacing assumption. -/
theorem Results.collision_control {w : ι → ℝ} {Z : ι → ℂ} (hw : ∀ i,‖Z i‖≤w i) (A : ι → ℝ) :
    energy Z A ≤ 10 * closePairs w A :=
  VisiblePrimes.collision_control hw A

/-- Moving the centre only modulates the weights. -/
theorem Results.window_energy {h : ℝ} (w K : ι → ℝ) (Z : ι → ℂ) (a : ℝ) (hh : 0<h) :
    window w K Z a h = energy (fun i => (w i:ℂ)*Z i*wave (K i) a) (fun i => h*K i) :=
  VisiblePrimes.window_energy w K Z a hh

/-- Comparing all centres and multipliers with one unmodulated test. -/
theorem Results.compare_windows {w : ι → ℝ} {Z : ι → ℂ} {h : ℝ} (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ)
    (a : ℝ) (hh : 0<h) :
    window w K Z a h ≤ 4*window w K (fun _ => 1) 0 h :=
  VisiblePrimes.compare_windows hw hz K a hh

/-- A two-sided diagnostic with no assumptions on the limiting distribution. -/
theorem Results.pair_criterion {w : ι → ℝ} {Z : ι → ℂ} {h : ℝ} (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ)
    (a : ℝ) (hh : 0<h) :
    3/8*closePairs w (fun i => h*K i) ≤ window w K (fun _ => 1) 0 h ∧
    window w K Z a h ≤ 10*sameCell w (fun i => h*K i) ∧
    sameCell w (fun i => h*K i) ≤ closePairs w (fun i => h*K i) :=
  VisiblePrimes.pair_criterion hw hz K a hh

/-- Pointwise upper bound by two fifths for the standard Gaussian density. -/
theorem Results.normal_density  (x : ℝ) : gaussianPDFReal 0 1 x ≤ 2/5 :=
  VisiblePrimes.normal_density x

/-- Lipschitz control of the Gaussian CDF. -/
theorem Results.normal_increment {a b : ℝ} (hab : a ≤ b) : normal b-normal a ≤ 2/5*(b-a) :=
  VisiblePrimes.normal_increment hab

/-- A closed interval, including atoms at either boundary, with Kolmogorov error. -/
theorem Results.empirical_cell {w : ι → ℝ} {A : ι → ℝ} {ε a b : ℝ} (hw : Law w) (hA : ApproxNormal w A ε)
    (hab : a≤b) (U : Finset ι) (hu : ∀ i∈U,A i∈Set.Icc a b) :
    ∑ i∈U,w i ≤ 2/5*(b-a)+2*ε :=
  VisiblePrimes.empirical_cell hw hA hab U hu

/-- Inverse first power of scaled width, uniformly over multipliers and centres. -/
theorem Results.window_rate {w : ι → ℝ} {Z : ι → ℂ} {K : ι → ℝ} {S h m ε : ℝ} (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (a : ℝ) :
    window w K Z a h ≤ 4/(h*S)+20*ε :=
  VisiblePrimes.window_rate hw hz hh hs hK a

/-- The mean of the per-row suprema, with completely free conditional multipliers. -/
theorem Results.averaged_rate {S h m : ℝ} {q e : α → ℝ} {p L : α → ι → ℝ} (hq : Law q) (hp : ∀ d,Law (p d)) (hh : 0<h) (hs : 0<S)
    (hL : ∀ d,ApproxNormal (p d) (standardize (L d) m S) (e d)) :
    ∑ d,q d*worst (p d) (L d) h ≤ 4/(h*S)+20*∑ d,q d*e d :=
  VisiblePrimes.averaged_rate hq hp hh hs hL

/-- Corollary 6.2, large windows. Both sample and row counts may vary.
Only the conditional Kolmogorov input is needed. -/
theorem Results.widening {d n : ℕ → ℕ} {q e : ∀ j,Fin (d j) → ℝ} {p K : ∀ j,Fin (d j) → Fin (n j) → ℝ} {m S h : ℕ → ℝ} (hq : ∀ j,Law (q j)) (hp : ∀ j a,Law (p j a))
    (hh : ∀ j,0<h j) (hs : ∀ j,0<S j)
    (hK : ∀ j a,ApproxNormal (p j a) (standardize (K j a) (m j) (S j)) (e j a))
    (he : Tendsto (fun j => ∑ a,q j a*e j a) atTop (𝓝 0))
    (hl : Tendsto (fun j => h j*S j) atTop atTop) :
    Tendsto (fun j => ∑ a,q j a*worst (p j a) (K j a) (h j)) atTop (𝓝 0) :=
  VisiblePrimes.widening hq hp hh hs hK he hl

/-- Fixed-frequency estimate with explicit loss in the truncation radius. -/
theorem Results.fourier_test {w : ι → ℝ} {A : ι → ℝ} {R ε : ℝ} (hw : Law w) (hA : ApproxNormal w A ε) (t : ℝ) (hr : 0≤R) :
    ‖signal (fun i => (w i:ℂ)) A t - charFun (gaussianReal 0 1) t‖ ≤
      4*tails normal R+(4+2*R*|t|)*ε :=
  VisiblePrimes.fourier_test hw hA t hr

/-- The central limit profile is positive at all finite scales. -/
theorem Results.profile_positive  (c : ℝ) : 0<profile c :=
  VisiblePrimes.profile_positive c

/-- Bounded-scale comparison with the exact integral, for any target c and radius R. -/
theorem Results.window_profile {w : ι → ℝ} {K : ι → ℝ} {R S h m ε : ℝ} (hw : Law w) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (hR : 0≤R) (c : ℝ) :
    |window w K (fun _ => 1) 0 h-profile c| ≤
      8*tails normal R+(8+4*R*(h*S))*ε+|(h*S)^2-c^2| :=
  VisiblePrimes.window_profile hw hh hs hK hR c

/-- Mean absolute error of the unweighted test. -/
theorem Results.averaged_profile {R S h m : ℝ} {q e : α → ℝ} {p L : α → ι → ℝ} (hq : Law q) (hp : ∀ d,Law (p d)) (hh : 0<h) (hs : 0<S)
    (hL : ∀ d,ApproxNormal (p d) (standardize (L d) m S) (e d)) (hR : 0≤R) (c : ℝ) :
    ∑ d,q d*|window (p d) (L d) (fun _ => 1) 0 h-profile c| ≤
      (8*tails normal R+|(h*S)^2-c^2|)+(8+4*R*(h*S))*∑ d,q d*e d :=
  VisiblePrimes.averaged_profile hq hp hh hs hL hR c

/-- Corollary 6.2, bounded scales including zero. The absolute value is inside
the row average, and the limit is the strictly positive profile in the paper. -/
theorem Results.bounded_scale {d n : ℕ → ℕ} {q e : ∀ j,Fin (d j) → ℝ} {p K : ∀ j,Fin (d j) → Fin (n j) → ℝ} {m S h : ℕ → ℝ} (hq : ∀ j,Law (q j)) (hp : ∀ j a,Law (p j a))
    (hh : ∀ j,0<h j) (hs : ∀ j,0<S j)
    (hK : ∀ j a,ApproxNormal (p j a) (standardize (K j a) (m j) (S j)) (e j a))
    (he : Tendsto (fun j => ∑ a,q j a*e j a) atTop (𝓝 0))
    (c : ℝ) (hl : Tendsto (fun j => h j*S j) atTop (𝓝 c)) :
    Tendsto (fun j => ∑ a,q j a*|window (p j a) (K j a) (fun _ => 1) 0 (h j)-profile c|)
      atTop (𝓝 0) :=
  VisiblePrimes.bounded_scale hq hp hh hs hK he c hl

/-- A uniform bound for the prime-power correction by a telescoping majorant. -/
theorem Results.correction_sum  (n : ℕ) : ∑ p∈n.primesLE,correction p ≤ 4 :=
  VisiblePrimes.correction_sum n

/-- No prime-number theorem or asymptotic error symbol. -/
theorem Results.first_mertens {n : ℕ} (hn : 0<n) : |logWeights n-log n|≤5 :=
  VisiblePrimes.first_mertens hn

/-- Weighted first-prime estimate for every nonnegative s and every endpoint. -/
theorem Results.damped_mertens {n : ℕ} {s : ℝ} (hs : 0≤s) (hn : 0<n) :
    |s*mainMass s n-(1-damp s n)|≤6*s :=
  VisiblePrimes.damped_mertens hs hn

/-- Uniform C_s(n) estimate with an explicit error and no restriction s≤1. -/
theorem Results.mark_uniform {n : ℕ} {s : ℝ} (hs : 0≤s) (hn : 0<n) :
    |s*markCount s n-(1-damp s n)|≤22*s :=
  VisiblePrimes.mark_uniform hs hn

/-- Convergence of the normalization over all odd primes. -/
theorem Results.mark_limit {s : ℝ} (hs : 0<s) :
    Tendsto (markCount s) atTop (𝓝 (totalMark s)) :=
  VisiblePrimes.mark_limit hs

/-- Positive total weight of all possible marks. -/
theorem Results.total_positive {s : ℝ} (hs : 0<s) : 0<totalMark s :=
  VisiblePrimes.total_positive hs

/-- Normalization error on the entire infinite panel. -/
theorem Results.total_error {s : ℝ} (hs : 0<s) : |s*totalMark s-1|≤22*s :=
  VisiblePrimes.total_error hs

/-- Uniform exponential exterior profile at all real cutoffs. -/
theorem Results.exterior_real {s y : ℝ} (hs : 0<s) (hu : s≤1/44) (hy : 1≤y) :
    |exterior s y-exp (-s*log y)|≤89*s :=
  VisiblePrimes.exterior_real hs hu hy

/-- Vanishing exterior cost for any widening sequence. -/
theorem Results.exterior_vanish  {s y : ℕ → ℝ} (hs : ∀ n,0<s n) (hy : ∀ n,1≤y n)
    (h : Tendsto s atTop (𝓝 0)) (hw : Tendsto (fun n => s n*log (y n)) atTop atTop) :
    Tendsto (fun n => exterior (s n) (y n)) atTop (𝓝 0) :=
  VisiblePrimes.exterior_vanish hs hy h hw

/-- The reference model of marked lists is a probability. -/
theorem Results.model_law {P : ι → ℕ} {s : ℝ} [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) : Law (model s P) :=
  VisiblePrimes.model_law hp hs

/-- Exact finite version of the model normalization in Section 5. -/
theorem Results.tilt_exact {P : ι → ℕ} {s : ℝ} (hp : ∀ i,3≤P i) (hs : 0≤s) :
    ∑ z,raw s P z = normalizer s P*markSum s P :=
  VisiblePrimes.tilt_exact hp hs

/-- The product model gives exactly the relative weights of all marked lists. -/
theorem Results.tilt_model {P : ι → ℕ} {s : ℝ} [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) (z : ι × (ι → Bool)) :
    raw s P z = (∑ y,raw s P y)*model s P z :=
  VisiblePrimes.tilt_model hp hs z

/-- Bernoulli decomposition at the marked bit. -/
theorem Results.pool_split  (s : ℝ) (P : ι → ℕ) (r : ι) :
    pool (fun i => inclusion s (P i)) =
      censor (inclusion s (P r)) (cleared s P r) (markedRow s P r) :=
  VisiblePrimes.pool_split s P r

/-- Exact cost in total variation, equal to the probability of erasing a success. -/
theorem Results.erasure_price {P : ι → ℕ} {s : ℝ} [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) :
    tv (unforced s P) (restLaw s P) =
    (∑ i,mark s (P i)*inclusion s (P i))/markSum s P :=
  VisiblePrimes.erasure_price hp hs

/-- Sharp order. Whenever the exponential tail is at most one quarter,
the true distance is quadratic in s, uniformly in the cutoff. -/
theorem Results.erasure_order {n : ℕ} {s : ℝ} (hs : 0<s) (hu : s≤1/88) (hn : 3≤n) (hd : damp s n≤1/4) :
    s^2/45 ≤ erasureCost s (sites n) ∧ erasureCost s (sites n) ≤ 144*s^2 :=
  VisiblePrimes.erasure_order hs hu hn hd

/-- Convergence of the odd-prime series. -/
theorem Results.price_limit  : Tendsto partialFee atTop (𝓝 priceConstant) :=
  VisiblePrimes.price_limit

/-- Positivity follows already from the first odd prime. -/
theorem Results.price_positive  : 0<priceConstant :=
  VisiblePrimes.price_positive

/-- Divergence for every pair of widening cutoffs and vanishing positive exponents. -/
theorem Results.moving_marks {u : ℕ → ℝ} {N : ℕ → ℕ} (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => markCount (u j) (N j)) atTop atTop :=
  VisiblePrimes.moving_marks hu h hN

/-- Exact leading constant for the cost of treating the mark and the unmarked pool
as independent. This also covers cutoffs below the critical scale. -/
theorem Results.erasure_equivalent {u : ℕ → ℝ} {N : ℕ → ℕ} (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => erasureCost (u j) (sites (N j)) *
      (1-damp (u j) (N j))/u j^2) atTop (𝓝 priceConstant) :=
  VisiblePrimes.erasure_equivalent hu h hN

end
end VisiblePrimes
end
