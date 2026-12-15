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

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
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

end
end VisiblePrimes
end
