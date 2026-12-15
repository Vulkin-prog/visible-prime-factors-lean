module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact observations, marked prime pools and frequency windows

The independent statement file uses Mathlib only.
-/

open Finset Real Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology
noncomputable section
namespace VisiblePrimes
@[expose] public section
variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]

/-- Probability density with respect to counting measure. -/
def Law (p : α → ℝ) := (∀ x,0≤p x) ∧ ∑ x,p x=1

/-- The largest signed excess over events. -/
def gap (p q : α → ℝ) := ∑ x,max (p x-q x) 0

/-- The article uses half of the full absolute sum. -/
def tv (p q : α → ℝ) := (∑ x,|p x-q x|)/2

/-- Restriction, without a change of normalizing constant. -/
def part (G : α → Prop) (p : α → ℝ) (x : α) := if G x then p x else 0

/-- Event mass. -/
def mass (p : α → ℝ) (G : α → Prop) := ∑ x,part G p x

/-- Common subprobability transition, with the loss depending on the input. -/
def Transition (K : ι → α → ℝ) := (∀ i x,0≤K i x) ∧ ∀ i, ∑ x,K i x≤1

/-- Apply a transition to a possibly defective input. -/
def send (w : ι → ℝ) (K : ι → α → ℝ) (x : α) := ∑ i,w i*K i x

/-- Mass shared on the completed transcripts. -/
def overlap (G : α → Prop) (p q : α → ℝ) := ∑ x, if G x then min (p x) (q x) else 0

/-- All orders of the unmarked primes. The list is stored last observation first. -/
def orders (S : Finset ℕ) := S.toList.permutations.toFinset

/-- Expectation over all linear orders of S. -/
def orderMean (S : Finset ℕ) (f : List ℕ → ℝ) :=
    (∑ l∈orders S,f l)/(S.card.factorial:ℝ)

/-- Continuation probability given that this prefix has been reached. -/
def Policy (c : List ℕ → ℝ) := ∀ l,0≤c l ∧ c l≤1

/-- Probability that a prefix is reached. Histories are stored in reverse order. -/
def reach (c : List ℕ → ℝ) (l : List ℕ) : ℝ :=
  List.recOn (motive:=fun _ => ℝ) l 1 (fun _ t r => r*c t)

/-- Mass which stops voluntarily before this prefix has been reached. -/
def early (c : List ℕ → ℝ) (e : List ℕ → α) (l : List ℕ) (z : α) : ℝ :=
  List.recOn (motive:=fun _ => ℝ) l 0
    (fun _ t r => r + if e t=z then reach c t * (1-c t) else 0)

/-- Retain a transcript only when the policy does not request the hidden last label. -/
def trial (c : List ℕ → ℝ) (e : List ℕ → α) (l : List ℕ) (z : α) :=
  early c e l z + if e l=z then reach c l * (1-c l) else 0

/-- On the actual list the process ends automatically upon exhaustion. -/
def finish (c : List ℕ → ℝ) (e : List ℕ → α) (l : List ℕ) (z : α) :=
  early c e l z + if e l=z then reach c l else 0

/-- Averages over retained labels without learning the hidden one. -/
def simulate (c : List ℕ → ℝ) (e : List ℕ → α) (S : Finset ℕ) (z : α) :=
  orderMean S (fun l => trial c e l z)

/-- Probability of each output under a uniform order. -/
def displayLaw (c : List ℕ → ℝ) (e : List ℕ → α) (S : Finset ℕ) (z : α) :=
  orderMean S (fun l => finish c e l z)

/-- Origins expressed as an initial mark and the set of remaining factors. -/
def Window (X m : ℕ) (S : Finset ℕ) :=
  (X < m * ∏ p∈S,p) ∧ (m * ∏ p∈S,p) ≤ 2*X ∧ ∀ p∈S,2≤p

/-- The last-label channel on one squarefree row. Empty rows lose their mass. -/
def eraseRow (S : Finset ℕ) (label : ℕ → β) (z : β) :=
  (∑ x∈S, if label x=z then (1:ℝ) else 0)/(S.card:ℝ)

/-- The actual input to the common kernel. Distinct rows can yield the same key. -/
def deleted (w : ι → ℝ) (S : ι → Finset ℕ) (label : ι → ℕ → β) :=
  send w (fun i => eraseRow (S i) (label i))

/-- The two pieces of information in the key are the observed quotient and the original mark. -/
def fromKey (A B : β → ℕ) (C : ℕ → List ℕ → ℝ) (E : ℕ → List ℕ → α) (j : β) :=
  simulate (C (B j)) (E (B j)) ((A j).primeFactors.erase (B j))

/-- The two unnormalized conditional parts with the same event labels. -/
def OnEvent (u : α → ℝ) (G : α → Prop) (a : ℝ) (p : α → ℝ) :=
  0≤a ∧ Law p ∧ ∀ x,part G u x=a*p x

/-- A visible mark and a disjoint exterior component. -/
def censor (a : ℝ) (p q : α → ℝ) (x : α) := (1-a)*p x + a*q x

/-- A finite joint law expressed by its rows. -/
def table (w : ι → ℝ) (K : ι → α → ℝ) (z : ι × α) := w z.1 * K z.1 z.2

/-- Add one exterior atom, retaining probability a of the given law. -/
def outside (a : ℝ) (p : α → ℝ) (x : Option α) :=
  match x with
  | none => 1-a
  | some y => a*p y

/-- Bernoulli law on the two labels. -/
def coin (a : ℝ) (x : Bool) := if x then a else 1-a

/-- In these two rows a rare event carries all discrepancies of the joint law. -/
def tilted (a : ℝ) (i : Bool) := coin (if i then 2*a-a^2 else a^2)

/-- Collapse all exact exterior labels to one symbol. -/
def hide (p : α ⊕ β → ℝ) (x : Option α) :=
  match x with
  | none => ∑ y,p (.inr y)
  | some y => p (.inl y)

/-- A single angular frequency. -/
def wave (d t : ℝ) := Complex.exp (((d*t:ℝ):ℂ)*Complex.I)

/-- Arbitrary complex weights. The window width is absorbed in A. -/
def signal (Z : ι → ℂ) (A : ι → ℝ) (t : ℝ) := ∑ i,Z i*wave (A i) t

/-- Mean energy on the normalized interval. -/
def energy (Z : ι → ℂ) (A : ι → ℝ) :=
  (∫ t in (-1:ℝ)..1, ‖signal Z A t‖^2)/2

/-- Two translations without normalizing the area. -/
def box (Z : ι → ℂ) (A : ι → ℝ) (R S : ℝ) :=
  ∫ t in -R..R, ∫ u in -S..S, ‖signal Z A (t+u)‖^2

/-- Coefficient of the pair (i,j) at the difference of the two sample values. -/
def pair (Z : ι → ℂ) (z : ι × ι) := Z z.1 * (starRingEnd ℂ) (Z z.2)

/-- Half-width R symmetric box integral. -/
def edge (R d : ℝ) := 2*R*sinc (d*R)

/-- Difference frequency and its product kernel for the outer rectangle. -/
def envelope (x : ℝ) := 2 * (|sinc (2*x)| * |sinc x|)

/-- Uniform bound used to compare two windows. -/
def pairCost (w A : ι → ℝ) :=
  ∑ z : ι × ι,w z.1*w z.2*envelope (A z.1-A z.2)

/-- Central window, with no extra multiplier. -/
def central (w A : ι → ℝ) := energy (fun i => (w i:ℂ)) A

/-- Collision probability for two independent copies at normalized distance at most one. -/
def closePairs (w A : ι → ℝ) :=
  ∑ z : ι × ι,if |A z.1-A z.2|≤1 then w z.1*w z.2 else 0

/-- Right half of the cumulative mass. -/
def halfMass (j : ℤ) : ℝ := if j=0 then 1 else 5-2/(j:ℝ)

/-- Odd reflection in the midpoint between consecutive bins. -/
def cumulative (j : ℤ) : ℝ := if 0≤j then halfMass j else -halfMass (-1-j)

/-- A symmetric, nonnegative majorant for the kernel between two unit bins. -/
def cellWeight (j : ℤ) := cumulative j - cumulative (j-1)

/-- Occupied cells of unit length. -/
def cells (A : ι → ℝ) := univ.image fun i => ⌊A i⌋

/-- Cell masses, including atoms at the left endpoint. -/
def cell (w A : ι → ℝ) (a : ℤ) := ∑ i with ⌊A i⌋=a,w i

/-- Probability for two independent observations to be in the same unit cell. -/
def sameCell (w A : ι → ℝ) := ∑ a∈cells A,cell w A a ^ 2

/-- The paper's window. Z is fixed throughout the integral. -/
def window (w K : ι → ℝ) (Z : ι → ℂ) (a h : ℝ) :=
  (∫ t in -h..h, ‖∑ i,(w i:ℂ)*Z i*wave (K i) (a+t)‖^2)/(2*h)

/-- The standard Gaussian distribution function. -/
def normal (t : ℝ) := cdf (gaussianReal 0 1) t

/-- The finite distribution function, with the same convention at atoms. -/
def empirical (w A : ι → ℝ) (t : ℝ) := ∑ i,if A i≤t then w i else 0

/-- An upper bound on Kolmogorov distance, uniform over the real line. -/
def ApproxNormal (w A : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ t, |empirical w A t - normal t| ≤ ε

/-- Centre and scale the statistic before assessing normal approximation. -/
def standardize (K : ι → ℝ) (m S : ℝ) (i : ι) := (K i-m)/S

/-- Even the choice of multiplier can be optimized within each row. -/
def worst (w K : ι → ℝ) (h : ℝ) := sSup
  {u | ∃ (Z : ι → ℂ) (a : ℝ),(∀ i,‖Z i‖≤1) ∧ u=window w K Z a h}

/-- Derivative in the sample variable. -/
def slope (t s : ℝ) := wave t s * ((t:ℂ)*Complex.I)

/-- The distribution function kernel for a single observation. -/
def piece (t x s : ℝ) := if x≤s then slope t s else 0

/-- Remainder in the clipped test identity. -/
def delta (t R x : ℝ) :=
  wave t x - wave t R + ∫ s in Set.Ioc (-R) R,piece t x s

/-- The two outside probabilities in the CDF convention. -/
def tails (F : ℝ → ℝ) (R : ℝ) := F (-R) + (1-F R)

/-- The test computed from a distribution function on a compact interval. -/
def clipped (F : ℝ → ℝ) (t R : ℝ) :=
  wave t R - ∫ s in Set.Ioc (-R) R,(F s:ℂ)*slope t s

/-- The central limit profile for a finite limit of h times the standard deviation. -/
def profile (c : ℝ) := ∫ r in (0:ℝ)..1, exp (-(c*r)^2)

/-- Upper budget covering all higher powers of the prime. -/
def correction (p : ℕ) := log p / ((p:ℝ)*(p-1))

/-- Sum of log p over p, before removing 2. -/
def logWeights (n : ℕ) := ∑ p∈n.primesLE,log p/(p:ℝ)

/-- p^{-s}, also used at consecutive integer endpoints. -/
def damp (s : ℝ) (p : ℕ) := exp (-s*log p)

/-- Prime sum without local corrections. -/
def mainMass (s : ℝ) (n : ℕ) := ∑ p∈n.primesLE,damp s p*(log p/p)

/-- Partial summation remainder, with the endpoint term kept separate. -/
def compError (s : ℝ) (n : ℕ) :=
  s*mainMass s n-(1-damp s n)-s*damp s n*(logWeights n-log n)

/-- Unnormalized mark for p at least three. -/
def mark (s : ℝ) (p : ℕ) := log p*damp s p/((p:ℝ)-1-damp s p)

/-- Inclusion probability of an unmarked prime. -/
def inclusion (s : ℝ) (p : ℕ) := (1-damp s p)/((p:ℝ)-1-damp s p)

/-- The mark count C_s(n), without the prime 2. -/
def markCount (s : ℝ) (n : ℕ) :=
  ∑ p∈n.primesLE,if 3≤p then mark s p else 0

/-- C_s(infinity). Monotonicity and boundedness are proved below. -/
def totalMark (s : ℝ) := ⨆ n,markCount s n

/-- The probability of an exterior mark at real cutoff y. -/
def exterior (s y : ℝ) := 1-markCount s ⌊y⌋₊/totalMark s

/-- Product of Boolean coordinates. -/
def pool (q : ι → ℝ) (x : ι → Bool) := ∏ i,coin (q i) (x i)

/-- Total mark mass on a finite prime panel. -/
def markSum (s : ℝ) (P : ι → ℕ) := ∑ i,mark s (P i)

/-- Probability of a designated mark. -/
def markLaw (s : ℝ) (P : ι → ℕ) (r : ι) := mark s (P r)/markSum s P

/-- The mark is forced, all other coordinates remain independent. -/
def markedRow (s : ℝ) (P : ι → ℕ) (r : ι) :=
  pool (fun i => if i=r then 1 else inclusion s (P i))

/-- Model of the article at a finite cutoff. -/
def model (s : ℝ) (P : ι → ℕ) := table (markLaw s P) (markedRow s P)

/-- Exact law of the independent pool before forcing the marked bit. -/
def unforced (s : ℝ) (P : ι → ℕ) :=
  table (markLaw s P) (fun _ => pool (fun i => inclusion s (P i)))

/-- Euler product Z, before differentiating. -/
def normalizer (s : ℝ) (P : ι → ℕ) :=
  ∏ i,(1-damp s (P i)/((P i:ℝ)-1))

/-- Weight of the bit at p under the marked summand or the ordinary factor. -/
def tiltBit (s : ℝ) (p : ℕ) (designated x : Bool) :=
  if designated then (if x then log p*damp s p else 0)
  else (if x then 1-damp s p else 1)

/-- Direct marked summand times the initial divisibility law. -/
def raw (s : ℝ) (P : ι → ℕ) (z : ι × (ι → Bool)) :=
  pool (fun i => 1/((P i:ℝ)-1)) z.2 *
  ∏ i,tiltBit s (P i) (decide (i=z.1)) (z.2 i)

/-- The unmarked list, with the position of r set to zero. -/
def cleared (s : ℝ) (P : ι → ℕ) (r : ι) :=
  pool (fun i => if i=r then 0 else inclusion s (P i))

/-- Joint law of the exact mark and its remaining list. -/
def restLaw (s : ℝ) (P : ι → ℕ) := table (markLaw s P) (cleared s P)

/-- All odd primes through an integer cutoff. -/
def panel (n : ℕ) := n.primesLE.filter (fun p => 3≤p)

/-- Naming the coordinates of this particular panel. -/
def sites (n : ℕ) (i : ↥(panel n)) := i.val

/-- Variation distance on the joint space, before specializing the index type. -/
def erasureCost {ι : Type} [Fintype ι] (s : ℝ) (P : ι → ℕ) :=
  tv (unforced s P) (restLaw s P)

/-- Cost per prime before division by C_s. -/
def fee (s : ℝ) (p : ℕ) := mark s p*inclusion s p/s

/-- Coefficient of its linear term. -/
def localFee (p : ℕ) := (log p/((p:ℝ)-2))^2

/-- Increasing finite approximations to the dependence constant. -/
def partialFee (n : ℕ) := ∑ p∈panel n,localFee p

/-- The odd-prime sum of (log p/(p-2))². -/
def priceConstant := ⨆ n,partialFee n

/-- Exact identity. Only the directed discrepancy on the incomplete side is needed. -/
theorem Results.stopping_identity {p q : α → ℝ} (hp : Law p) (hq : Law q) (G : α → Prop) :
    tv p q + overlap G p q =
      mass p G + gap (part (fun x => ¬G x) p) (part (fun x => ¬G x) q) := by sorry

/-- The worse of the two one-sided errors suffices, uniformly over all stopping rules. -/
theorem Results.adaptive {p q : α → ℝ} {K : ι → α → ℝ} {ε : ℝ} (hp : Law p) (hq : Law q) (G E : α → Prop)
    (h : Transition K) (u v : ι → ℝ)
    (h₁ : gap (part (fun x => ¬G x) p) (send u K) ≤ ε)
    (h₂ : ∀ x, send v K x ≤ part (fun x => ¬G x) q x) :
    |tv p q - mass p G| ≤ max (gap u v+ε)
      (mass p (fun x => G x ∧ ¬E x) + mass q (fun x => G x ∧ E x)) := by sorry

/-- Factorial normalization for the uniform deck of unmarked primes. -/
theorem Results.orders_count  (S : Finset ℕ) : #(orders S) = S.card.factorial := by sorry

/-- Exact disintegration of uniform order. No replacement and no independence assumption. -/
theorem Results.last_first  {S : Finset ℕ} (h : S.Nonempty) (f : List ℕ → ℝ) :
    orderMean S f =
      (∑ x∈S,orderMean (S.erase x) (fun l => f (x::l)))/(S.card:ℝ) := by sorry

/-- The random stopping display is a probability measure. -/
theorem Results.display_law {c : List ℕ → ℝ} (h : Policy c) (e : List ℕ → α) (S : Finset ℕ) :
    Law (displayLaw c e S) := by sorry

omit [Fintype α] in
/-- The common incomplete submeasure is simulated using only the remaining set.
The empty deck has no possible deletion. -/
theorem Results.deletion {e : List ℕ → α} {S : Finset ℕ}  {m X : ℕ} (G : α → Prop) (c : List ℕ → ℝ)
    (he : ∀ l,G (e l) ↔ X < m*l.prod) (hw : Window X m S) (z : α) :
    part (fun x => ¬G x) (displayLaw c e S) z =
      (∑ x∈S,simulate c e (S.erase x) z)/(S.card:ℝ) := by sorry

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
      send (deleted w S label) H := by sorry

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
      gap (deleted u S label) (deleted v S label) := by sorry

/-- The key observed in the paper is enough to reconstruct the entire input of the simulation. -/
theorem Results.reconstruct  {m n d : ℕ} (hs : Squarefree n) (hd : d∈n.primeFactors) :
    (n/d).primeFactors.erase m = (n.primeFactors.erase m).erase d := by sorry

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
    tv (send u D) (send v D) ≤ mass (send u D) G + gap (deleted u S label) (deleted v S label) := by sorry

/-- Conditioning costs at most the reciprocal of the larger event mass.
This improves the factor two in the last paragraph on the exterior mark. -/
theorem Results.sharp_condition {p q : α → ℝ} {a b : ℝ} {u v : α → ℝ} {G : α → Prop}
    (hu : Law u) (hv : Law v) (hp : OnEvent u G a p) (hq : OnEvent v G b q) :
    max a b*tv p q ≤ tv u v := by sorry

/-- Equality for arbitrary given conditional laws at any common event probability. -/
theorem Results.outside_exact {a : ℝ} (ha : 0≤a) (p q : α → ℝ) :
    tv (outside a p) (outside a q) = a*tv p q := by sorry

/-- For common priors the mean conditional discrepancy is exactly joint variation. -/
theorem Results.same_rows {w : ι → ℝ} (hw : ∀ i,0≤w i) (K M : ι → α → ℝ) :
    tv (table w K) (table w M)=∑ i,w i*tv (K i) (M i) := by sorry

/-- The comparison uses the actual row weights even with a different reference prior. -/
theorem Results.mean_rows {w : ι → ℝ} {M K : ι → α → ℝ} (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i)) :
    (∑ i,w i*tv (K i) (M i)) ≤ 2*tv (table w K) (table v M) := by sorry

/-- Even the projection may be selected separately at every observed cofactor.
A pointwise maximizing choice gives the supremum over any finite family. -/
theorem Results.adaptive_rows {w : ι → ℝ} {M K : ι → α → ℝ} (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i))
    (R : ι → α → β → ℝ) (hr : ∀ i,Transition (R i)) :
    (∑ i,w i*tv (send (K i) (R i)) (send (M i) (R i))) ≤
      2*tv (table w K) (table v M) := by sorry

omit [Fintype γ] in
/-- The mean of the row-wise maximum, including arbitrary randomized post-processing. -/
theorem Results.row_maximum {w : ι → ℝ} {M K : ι → α → ℝ} (hw : Law w) (v : ι → ℝ) (h : ∀ i, Law (K i)) (g : ∀ i, Law (M i))
    (R : γ → ι → α → β → ℝ) (hr : ∀ j i,Transition (R j i)) (S : Finset γ) (hs : S.Nonempty) :
    (∑ i,w i*S.sup' hs (fun j => tv (send (K i) (R j i)) (send (M i) (R j i)))) ≤
      2*tv (table w K) (table v M) := by sorry

/-- No constant below two is valid for mean disintegration with unequal priors,
even for a product reference on two cofactor values and two possible outputs. -/
theorem Results.disintegration_sharp   (b : ℝ) (hb : b<2) :
    ∃ (u v : Bool → ℝ) (K : Bool → Bool → ℝ) (p : Bool → ℝ),
    Law u ∧ Law v ∧ (∀ i,Law (K i)) ∧ Law p ∧
      b*tv (table u K) (table v (fun _ => p)) < ∑ i,u i*tv (K i) p := by sorry

/-- Giving exterior marks their exact names costs nothing against a visible reference. -/
theorem Results.exact_labels  {u v : α ⊕ β → ℝ} (hu : ∀ z,0≤u z)
    (hz : ∀ y,v (.inr y)=0) : tv (hide u) (hide v) = tv u v := by sorry

/-- Uniform over all projections, with the exact exterior probability a at the large cutoff. -/
theorem Results.projected {a : ℝ} {u v r : α ⊕ β → ℝ} (hu : Law u) (hr : Law r)
    (hz : ∀ y,v (.inr y)=0) (ha : 0≤a) (hb : a≤1)
    (H : α ⊕ β → γ → ℝ) (hh : Transition H) :
    tv (send u H) (send (censor a v r) H) ≤ (1-a)*tv (hide u) (hide v)+a := by sorry

/-- A finite error envelope simultaneously handles naming, censoring and conditioning. -/
theorem Results.visible_distance {a b : ℝ} {u v r : α ⊕ β → ℝ} (hu : Law u) (hr : Law r)
    (hz : ∀ y,v (.inr y)=0) (ha : 0≤a) (hb : a≤1)
    (H : α ⊕ β → γ → ℝ) (hh : Transition H)
    {p q : γ → ℝ} (hp : Law p) (hq : Law q) (hd : ∀ x,p x=0 ∨ q x=0)
    (hδ : 0≤b) (he : send (censor a v r) H = censor b p q) :
    |tv (send u H) p - b| ≤ (1-a)*tv (hide u) (hide v)+a := by sorry

/-- Box transform, including frequency zero and both signs. -/
theorem Results.wave_integral  (d R : ℝ) :
    ∫ t in -R..R,wave d t = ((2*R*sinc (d*R):ℝ):ℂ) := by sorry

/-- On the diagonal each coefficient is multiplied by exactly the area. -/
theorem Results.box_transform  (Z : ι → ℂ) (A : ι → ℝ) (R S : ℝ) :
    (box Z A R S:ℂ) =
    ∑ z : ι × ι, pair Z z * (edge S (A z.1-A z.2):ℂ) * (edge R (A z.1-A z.2):ℂ) := by sorry

/-- Inner square, used to certify a positive lower bound by pair concentration. -/
theorem Results.box_lower  (Z : ι → ℂ) (A : ι → ℝ) : box Z A (1/2) (1/2) ≤ 2*energy Z A := by sorry

/-- Outer rectangle, used for the upper bound, without an absolute value on a single sinc. -/
theorem Results.box_upper  (Z : ι → ℂ) (A : ι → ℝ) : 4*energy Z A ≤ box Z A 1 2 := by sorry

/-- Four times the central unweighted energy bounds all bounded modulations.
This holds for every real-valued statistic on a finite sample. -/
theorem Results.central_control {w : ι → ℝ} {Z : ι → ℂ} (hw : ∀ i,‖Z i‖≤w i) (A : ι → ℝ) :
    energy Z A ≤ 4*central w A := by sorry

/-- Substantial local concentrations always force nonzero central energy. -/
theorem Results.collision_lower {w : ι → ℝ} (hw : ∀ i,0≤w i) (A : ι → ℝ) :
    3/8*closePairs w A ≤ central w A := by sorry

/-- Uniform row sum for the symmetric majorant of the product kernel. -/
theorem Results.row_bound  (s : Finset ℤ) (a : ℤ) :
    ∑ b ∈ s,cellWeight (b-a) ≤ 10 := by sorry

/-- Diagonal control of the quadratic form for any finite collection of cells. -/
theorem Results.quadratic_form  (s : Finset ℤ) (p : ℤ → ℝ) :
    ∑ a∈s,∑ b∈s,p a*p b*cellWeight (a-b) ≤ 10*∑ a∈s,p a^2 := by sorry

/-- No smoothness, scale, Gaussian limit, or spacing assumption. -/
theorem Results.collision_control {w : ι → ℝ} {Z : ι → ℂ} (hw : ∀ i,‖Z i‖≤w i) (A : ι → ℝ) :
    energy Z A ≤ 10 * closePairs w A := by sorry

/-- Moving the centre only modulates the weights. -/
theorem Results.window_energy {h : ℝ} (w K : ι → ℝ) (Z : ι → ℂ) (a : ℝ) (hh : 0<h) :
    window w K Z a h = energy (fun i => (w i:ℂ)*Z i*wave (K i) a) (fun i => h*K i) := by sorry

/-- Comparing all centres and multipliers with one unmodulated test. -/
theorem Results.compare_windows {w : ι → ℝ} {Z : ι → ℂ} {h : ℝ} (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ)
    (a : ℝ) (hh : 0<h) :
    window w K Z a h ≤ 4*window w K (fun _ => 1) 0 h := by sorry

/-- A two-sided diagnostic with no assumptions on the limiting distribution. -/
theorem Results.pair_criterion {w : ι → ℝ} {Z : ι → ℂ} {h : ℝ} (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (K : ι → ℝ)
    (a : ℝ) (hh : 0<h) :
    3/8*closePairs w (fun i => h*K i) ≤ window w K (fun _ => 1) 0 h ∧
    window w K Z a h ≤ 10*sameCell w (fun i => h*K i) ∧
    sameCell w (fun i => h*K i) ≤ closePairs w (fun i => h*K i) := by sorry

/-- Pointwise upper bound by two fifths for the standard Gaussian density. -/
theorem Results.normal_density  (x : ℝ) : gaussianPDFReal 0 1 x ≤ 2/5 := by sorry

/-- Lipschitz control of the Gaussian CDF. -/
theorem Results.normal_increment {a b : ℝ} (hab : a ≤ b) : normal b-normal a ≤ 2/5*(b-a) := by sorry

/-- A closed interval, including atoms at either boundary, with Kolmogorov error. -/
theorem Results.empirical_cell {w : ι → ℝ} {A : ι → ℝ} {ε a b : ℝ} (hw : Law w) (hA : ApproxNormal w A ε)
    (hab : a≤b) (U : Finset ι) (hu : ∀ i∈U,A i∈Set.Icc a b) :
    ∑ i∈U,w i ≤ 2/5*(b-a)+2*ε := by sorry

/-- Inverse first power of scaled width, uniformly over multipliers and centres. -/
theorem Results.window_rate {w : ι → ℝ} {Z : ι → ℂ} {K : ι → ℝ} {S h m ε : ℝ} (hw : Law w) (hz : ∀ i,‖Z i‖≤1) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (a : ℝ) :
    window w K Z a h ≤ 4/(h*S)+20*ε := by sorry

/-- The mean of the per-row suprema, with completely free conditional multipliers. -/
theorem Results.averaged_rate {S h m : ℝ} {q e : α → ℝ} {p L : α → ι → ℝ} (hq : Law q) (hp : ∀ d,Law (p d)) (hh : 0<h) (hs : 0<S)
    (hL : ∀ d,ApproxNormal (p d) (standardize (L d) m S) (e d)) :
    ∑ d,q d*worst (p d) (L d) h ≤ 4/(h*S)+20*∑ d,q d*e d := by sorry

/-- Corollary 6.2, large windows. Both sample and row counts may vary.
Only the conditional Kolmogorov input is needed. -/
theorem Results.widening {d n : ℕ → ℕ} {q e : ∀ j,Fin (d j) → ℝ} {p K : ∀ j,Fin (d j) → Fin (n j) → ℝ} {m S h : ℕ → ℝ} (hq : ∀ j,Law (q j)) (hp : ∀ j a,Law (p j a))
    (hh : ∀ j,0<h j) (hs : ∀ j,0<S j)
    (hK : ∀ j a,ApproxNormal (p j a) (standardize (K j a) (m j) (S j)) (e j a))
    (he : Tendsto (fun j => ∑ a,q j a*e j a) atTop (𝓝 0))
    (hl : Tendsto (fun j => h j*S j) atTop atTop) :
    Tendsto (fun j => ∑ a,q j a*worst (p j a) (K j a) (h j)) atTop (𝓝 0) := by sorry

/-- Fixed-frequency estimate with explicit loss in the truncation radius. -/
theorem Results.fourier_test {w : ι → ℝ} {A : ι → ℝ} {R ε : ℝ} (hw : Law w) (hA : ApproxNormal w A ε) (t : ℝ) (hr : 0≤R) :
    ‖signal (fun i => (w i:ℂ)) A t - charFun (gaussianReal 0 1) t‖ ≤
      4*tails normal R+(4+2*R*|t|)*ε := by sorry

/-- The central limit profile is positive at all finite scales. -/
theorem Results.profile_positive  (c : ℝ) : 0<profile c := by sorry

/-- Bounded-scale comparison with the exact integral, for any target c and radius R. -/
theorem Results.window_profile {w : ι → ℝ} {K : ι → ℝ} {R S h m ε : ℝ} (hw : Law w) (hh : 0<h) (hs : 0<S)
    (hK : ApproxNormal w (standardize K m S) ε) (hR : 0≤R) (c : ℝ) :
    |window w K (fun _ => 1) 0 h-profile c| ≤
      8*tails normal R+(8+4*R*(h*S))*ε+|(h*S)^2-c^2| := by sorry

/-- Mean absolute error of the unweighted test. -/
theorem Results.averaged_profile {R S h m : ℝ} {q e : α → ℝ} {p L : α → ι → ℝ} (hq : Law q) (hp : ∀ d,Law (p d)) (hh : 0<h) (hs : 0<S)
    (hL : ∀ d,ApproxNormal (p d) (standardize (L d) m S) (e d)) (hR : 0≤R) (c : ℝ) :
    ∑ d,q d*|window (p d) (L d) (fun _ => 1) 0 h-profile c| ≤
      (8*tails normal R+|(h*S)^2-c^2|)+(8+4*R*(h*S))*∑ d,q d*e d := by sorry

/-- Corollary 6.2, bounded scales including zero. The absolute value is inside
the row average, and the limit is the strictly positive profile in the paper. -/
theorem Results.bounded_scale {d n : ℕ → ℕ} {q e : ∀ j,Fin (d j) → ℝ} {p K : ∀ j,Fin (d j) → Fin (n j) → ℝ} {m S h : ℕ → ℝ} (hq : ∀ j,Law (q j)) (hp : ∀ j a,Law (p j a))
    (hh : ∀ j,0<h j) (hs : ∀ j,0<S j)
    (hK : ∀ j a,ApproxNormal (p j a) (standardize (K j a) (m j) (S j)) (e j a))
    (he : Tendsto (fun j => ∑ a,q j a*e j a) atTop (𝓝 0))
    (c : ℝ) (hl : Tendsto (fun j => h j*S j) atTop (𝓝 c)) :
    Tendsto (fun j => ∑ a,q j a*|window (p j a) (K j a) (fun _ => 1) 0 (h j)-profile c|)
      atTop (𝓝 0) := by sorry

/-- A uniform bound for the prime-power correction by a telescoping majorant. -/
theorem Results.correction_sum  (n : ℕ) : ∑ p∈n.primesLE,correction p ≤ 4 := by sorry

/-- No prime-number theorem or asymptotic error symbol. -/
theorem Results.first_mertens {n : ℕ} (hn : 0<n) : |logWeights n-log n|≤5 := by sorry

/-- Weighted first-prime estimate for every nonnegative s and every endpoint. -/
theorem Results.damped_mertens {n : ℕ} {s : ℝ} (hs : 0≤s) (hn : 0<n) :
    |s*mainMass s n-(1-damp s n)|≤6*s := by sorry

/-- Uniform C_s(n) estimate with an explicit error and no restriction s≤1. -/
theorem Results.mark_uniform {n : ℕ} {s : ℝ} (hs : 0≤s) (hn : 0<n) :
    |s*markCount s n-(1-damp s n)|≤22*s := by sorry

/-- Convergence of the normalization over all odd primes. -/
theorem Results.mark_limit {s : ℝ} (hs : 0<s) :
    Tendsto (markCount s) atTop (𝓝 (totalMark s)) := by sorry

/-- Positive total weight of all possible marks. -/
theorem Results.total_positive {s : ℝ} (hs : 0<s) : 0<totalMark s := by sorry

/-- Normalization error on the entire infinite panel. -/
theorem Results.total_error {s : ℝ} (hs : 0<s) : |s*totalMark s-1|≤22*s := by sorry

/-- Uniform exponential exterior profile at all real cutoffs. -/
theorem Results.exterior_real {s y : ℝ} (hs : 0<s) (hu : s≤1/44) (hy : 1≤y) :
    |exterior s y-exp (-s*log y)|≤89*s := by sorry

/-- Vanishing exterior cost for any widening sequence. -/
theorem Results.exterior_vanish  {s y : ℕ → ℝ} (hs : ∀ n,0<s n) (hy : ∀ n,1≤y n)
    (h : Tendsto s atTop (𝓝 0)) (hw : Tendsto (fun n => s n*log (y n)) atTop atTop) :
    Tendsto (fun n => exterior (s n) (y n)) atTop (𝓝 0) := by sorry

/-- The reference model of marked lists is a probability. -/
theorem Results.model_law {P : ι → ℕ} {s : ℝ} [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) : Law (model s P) := by sorry

/-- Exact finite version of the model normalization in Section 5. -/
theorem Results.tilt_exact {P : ι → ℕ} {s : ℝ} (hp : ∀ i,3≤P i) (hs : 0≤s) :
    ∑ z,raw s P z = normalizer s P*markSum s P := by sorry

/-- The product model gives exactly the relative weights of all marked lists. -/
theorem Results.tilt_model {P : ι → ℕ} {s : ℝ} [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) (z : ι × (ι → Bool)) :
    raw s P z = (∑ y,raw s P y)*model s P z := by sorry

/-- Bernoulli decomposition at the marked bit. -/
theorem Results.pool_split  (s : ℝ) (P : ι → ℕ) (r : ι) :
    pool (fun i => inclusion s (P i)) =
      censor (inclusion s (P r)) (cleared s P r) (markedRow s P r) := by sorry

/-- Exact cost in total variation, equal to the probability of erasing a success. -/
theorem Results.erasure_price {P : ι → ℕ} {s : ℝ} [Nonempty ι] (hp : ∀ i,3≤P i) (hs : 0≤s) :
    tv (unforced s P) (restLaw s P) =
    (∑ i,mark s (P i)*inclusion s (P i))/markSum s P := by sorry

/-- Sharp order. Whenever the exponential tail is at most one quarter,
the true distance is quadratic in s, uniformly in the cutoff. -/
theorem Results.erasure_order {n : ℕ} {s : ℝ} (hs : 0<s) (hu : s≤1/88) (hn : 3≤n) (hd : damp s n≤1/4) :
    s^2/45 ≤ erasureCost s (sites n) ∧ erasureCost s (sites n) ≤ 144*s^2 := by sorry

/-- Convergence of the odd-prime series. -/
theorem Results.price_limit  : Tendsto partialFee atTop (𝓝 priceConstant) := by sorry

/-- Positivity follows already from the first odd prime. -/
theorem Results.price_positive  : 0<priceConstant := by sorry

/-- Divergence for every pair of widening cutoffs and vanishing positive exponents. -/
theorem Results.moving_marks {u : ℕ → ℝ} {N : ℕ → ℕ} (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => markCount (u j) (N j)) atTop atTop := by sorry

/-- Exact leading constant for the cost of treating the mark and the unmarked pool
as independent. This also covers cutoffs below the critical scale. -/
theorem Results.erasure_equivalent {u : ℕ → ℝ} {N : ℕ → ℕ} (hu : ∀ j,0<u j) (h : Tendsto u atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => erasureCost (u j) (sites (N j)) *
      (1-damp (u j) (N j))/u j^2) atTop (𝓝 priceConstant) := by sorry

end
end VisiblePrimes
end
