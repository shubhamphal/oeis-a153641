module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

@[expose] public section

namespace OeisA153641

/-- The Euler (secant) numbers `E_n` (OEIS A122045): `E_0 = 1`, `E_n = 0` for odd `n`, and
`E_n = -∑_{k=0}^{n-1} C(n, k) * E_k` for positive even `n`, with `sech(t) = ∑ E_n t^n / n!`. -/
noncomputable def eulerSecant (n : ℕ) : ℤ :=
  Nat.strongRecOn n fun m ih =>
    if m = 0 then 1
    else if m % 2 = 1 then 0
    else -((Finset.range m).attach.sum fun kh =>
      (m.choose kh.1 : ℤ) * ih kh.1 (Finset.mem_range.mp kh.2))

/-- The `n`-th integral Swiss-Knife polynomial `W_n(X) = ∑_{k=0}^n C(n, k) * E_k * X^(n - k)` in
`ℤ[X]`. -/
noncomputable def swissKnifeIntPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℤ) * eulerSecant k) * Polynomial.X ^ (n - k)

/-- Entry `T(n, k) = C(n, 2k) * E_{2k}` (`0 ≤ k ≤ n / 2`) of the OEIS A153641 triangle of nonzero
coefficients of the Swiss-Knife polynomial `W_n(X)` in descending degree `X^(n - 2k)`. -/
noncomputable def swissKnifeTriangle (n k : ℕ) : ℤ :=
  (n.choose (2 * k) : ℤ) * eulerSecant (2 * k)

/-- The `n`-th real Swiss-Knife polynomial `W_n(X) = ∑_{k=0}^n C(n, k) * E_k * X^(n - k) ∈ ℝ[X]`. -/
noncomputable def swissKnifePoly (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℝ) * (eulerSecant k : ℝ)) * Polynomial.X ^ (n - k)

/-- Peter Bala's trigonometric weight `d_n = (1 / 2^((n - 1) / 2)) * cos((n + 1) * π / 4)`. -/
noncomputable def balaWeight (n : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * Real.cos (((n : ℝ) + 1) * Real.pi / 4)

/-- Exact mod-4 dyadic rational form of Bala's weight `d_n`: `(-1)^q / 2^(2q)` for `n = 4q`,
`0` for `n = 4q + 1`, and `(-1)^(q + 1) / 2^(2q + 1)` for `n = 4q + 2` or `n = 4q + 3`. -/
def balaRatWeight (n : ℕ) : ℚ :=
  if n % 4 = 0 then (-1 : ℚ) ^ (n / 4) / (2 : ℚ) ^ (n / 2)
  else if n % 4 = 1 then 0
  else (-1 : ℚ) ^ (n / 4 + 1) / (2 : ℚ) ^ (2 * (n / 4) + 1)

/-- Kwang-Wu Chen's 2001 initial sequence `a_{0, m} = (-1)^⌊m / 4⌋ * 2^(-⌊m / 2⌋) * [4 ∤ (m + 1)]`,
satisfying `d_0 = a_{0, 0}` and `d_{k+1} = a_{0, k+1} - a_{0, k}`. -/
def chenWeight (m : ℕ) : ℚ :=
  if (m + 1) % 4 = 0 then 0
  else (-1 : ℚ) ^ (m / 4) / (2 : ℚ) ^ (m / 2)

/-- The formal power series reciprocal `1 / (1 - (k + X) * t)` in `(ℝ[X])[[t]]`. -/
noncomputable def balaLinearRecip (k : ℕ) : PowerSeries (Polynomial ℝ) :=
  PowerSeries.invOfUnit
    (1 - PowerSeries.C (Polynomial.C (k : ℝ) + Polynomial.X) * PowerSeries.X) 1

/-- The `n`-th inner finite-difference formal power series
`R_n(X, t) = ∑_{k=0}^n (-1)^k * C(n, k) / (1 - (k + X) * t)` in `(ℝ[X])[[t]]`. -/
noncomputable def balaInnerOgf (n : ℕ) : PowerSeries (Polynomial ℝ) :=
  ∑ k ∈ Finset.range (n + 1),
    PowerSeries.C (Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ))) * balaLinearRecip k

/-- The `n`-th outer summand `d_n * R_n(X, t)` of Peter Bala's two-variable o.g.f. in
`(ℝ[X])[[t]]`. -/
noncomputable def balaOgfTerm (n : ℕ) : PowerSeries (Polynomial ℝ) :=
  PowerSeries.C (Polynomial.C (balaWeight n)) * balaInnerOgf n

/-- The two-variable formal ordinary generating function `∑_{m ≥ 0} W_m(X) * t^m` in
`(ℝ[X])[[t]]`. -/
noncomputable def swissKnifeOgf : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk swissKnifePoly

/-- The `n`-th real analytic summand
`d_n * ∑_{k=0}^n (-1)^k * C(n, k) / (1 - (k + x) * t)` of Bala's series at `(x, t) ∈ ℝ²`. -/
noncomputable def balaAnalyticTerm (x t : ℝ) (n : ℕ) : ℝ :=
  balaWeight n *
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) / (1 - ((k : ℝ) + x) * t)

/-- The global meromorphic Borel resummation `F(x, t) = ∑'_{n=0}^∞ balaAnalyticTerm x t n`. -/
noncomputable def balaResummation (x t : ℝ) : ℝ :=
  ∑' n : ℕ, balaAnalyticTerm x t n

/-- Monic formal orthogonal polynomial family associated to the Swiss-Knife moment functional
`u^n ↦ W_n(x)`: `P_0 = 1`, `P_1 = u - x`, and `P_{m+2} = (u - x) P_{m+1} + (m + 1)^2 P_m`. -/
noncomputable def swissKnifeOrthPoly (x : ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C x
  | m + 2 =>
      (Polynomial.X - Polynomial.C x) * swissKnifeOrthPoly x (m + 1) +
        Polynomial.C (((m + 1 : ℕ) : ℚ) ^ 2) * swissKnifeOrthPoly x m

/-- Auxiliary backward tail of Bala's continued J-fraction at depth `j` starting from `start`. -/
noncomputable def jfracTail (x : ℚ) : ℕ → ℕ → PowerSeries ℚ
  | _, 0 => 0
  | s, j + 1 =>
      PowerSeries.C ((s : ℚ) ^ 2) * PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (1 - PowerSeries.C x * PowerSeries.X + jfracTail x (s + 1) j) 1

/-- The `K`-th convergent `z / (1 - x z + 1^2 z^2 / (1 - x z + ... + K^2 z^2 / (1 - x z)))` of
Peter Bala's March 11, 2012 continued J-fraction in `ℚ[[z]]`. -/
noncomputable def swissKnifeJFrac (x : ℚ) (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.X *
    PowerSeries.invOfUnit (1 - PowerSeries.C x * PowerSeries.X + jfracTail x 1 K) 1

/-- The `(m + 1) × (m + 1)` Swiss-Knife Hankel matrix `(W_{i+j}(x))_{0 ≤ i, j ≤ m}` over `ℚ`. -/
noncomputable def swissKnifeHankel (x : ℚ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  fun i j => (swissKnifeIntPoly (i.1 + j.1)).eval₂ (Int.castRingHom ℚ) x

/-- The non-principal Dirichlet character `χ_4` modulo `4` (`0, 1, 0, -1` on `0, 1, 2, 3 mod 4`). -/
def dirichletChi4 (j : ℕ) : ℤ :=
  if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0

/-- The exponentiated odd von Mangoldt function `exp(Λ_odd(n))` (OEIS A155457): equal to `p` when
`n = p^a` for an odd prime `p` and `a ≥ 1`, and equal to `1` otherwise. -/
def oddVonMangoldtExp (n : ℕ) : ℕ :=
  if 2 ≤ n ∧ n.minFac ≠ 2 ∧
      ((Finset.range (n + 1)).filter fun p => p.Prime ∧ p ∣ n).card = 1
  then n.minFac else 1

/-- Greatest common divisor of all coefficients of the decapitated Swiss-Knife polynomial
`W_n(X) - X^n` (i.e., `gcd_{0 ≤ j < n} |[X^j] W_n(X)|`). -/
noncomputable def decapitatedSwissKnifeGcd (n : ℕ) : ℕ :=
  (Finset.range n).fold Nat.gcd 0 fun j => ((swissKnifeIntPoly n).coeff j).natAbs

/-- **Algebraic Structure, Triangle Recovery, and Exponential Generating Function of the
Swiss-Knife Polynomials.** The polynomials `W_n(X)` have integer coefficients casting to
`swissKnifePoly n`, recover the OEIS A153641 nonzero-coefficient triangle
`T(n, k) = C(n, 2k) E_{2k}`
with vanishing alternate coefficients, satisfy parity `W_n(-x) = (-1)^n W_n(x)`, Appell
differentiation `W_{n+1}'(X) = (n + 1) W_n(X)`, the central difference identity
`W_n(x + 1) + W_n(x - 1) = 2 x^n`, and the Cauchy-product exponential generating function
`cosh(t) * ∑ W_n(x) t^n / n! = exp(x t)` (`∑_{k ≤ n} [2 ∣ (n - k)] C(n, k) W_k(x) = x^n`). -/
theorem swissKnifeIntPoly_basic_and_egf :
    (∀ n : ℕ, swissKnifePoly n = (swissKnifeIntPoly n).map (Int.castRingHom ℝ)) ∧
    (∀ n k : ℕ, 2 * k ≤ n →
      (swissKnifeIntPoly n).coeff (n - 2 * k) = swissKnifeTriangle n k) ∧
    (∀ n k : ℕ, 2 * k + 1 ≤ n →
      (swissKnifeIntPoly n).coeff (n - (2 * k + 1)) = 0) ∧
    (∀ (n : ℕ) (x : ℝ), (swissKnifePoly n).eval (-x) = (-1 : ℝ) ^ n * (swissKnifePoly n).eval x) ∧
    (∀ n : ℕ, (swissKnifeIntPoly (n + 1)).derivative =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * swissKnifeIntPoly n) ∧
    (∀ (n : ℕ) (x : ℝ),
      (swissKnifePoly n).eval (x + 1) + (swissKnifePoly n).eval (x - 1) = 2 * x ^ n) ∧
    (∀ (n : ℕ) (x : ℝ),
      ∑ k ∈ Finset.range (n + 1),
        (if (n - k) % 2 = 0 then (n.choose k : ℝ) * (swissKnifePoly k).eval x else 0) = x ^ n) := by
  sorry

/-- **Exact Algebraicity, Chen Backward-Difference Relation, Recurrence, and Rational Generating
Function of Bala's Weights.** For every `n ≥ 0`, Bala's trigonometric weight `balaWeight n` equals
the dyadic rational `balaRatWeight n` (vanishing if and only if `n ≡ 1 (mod 4)`), satisfies the
backward-difference relation `d_0 = a_{0, 0}`, `d_{k+1} = a_{0, k+1} - a_{0, k}` with Chen's 2001
sequence `chenWeight`, obeys `2 d_{n+2} - 2 d_{n+1} + d_n = 0` and `|d_n| ≤ √2 * (1 / √2)^n`, and
has convergent rational generating function `∑_{n ≥ 0} d_n u^n = 2(1 - u) / (2 - 2u + u^2)` on
`|u| < √2`. -/
theorem balaWeight_eq_rat_and_recurrence :
    (∀ n : ℕ, balaWeight n = (balaRatWeight n : ℝ)) ∧
    (∀ n : ℕ, balaWeight n = 0 ↔ n % 4 = 1) ∧
    (balaRatWeight 0 = chenWeight 0 ∧
      ∀ k : ℕ, balaRatWeight (k + 1) = chenWeight (k + 1) - chenWeight k) ∧
    (∀ n : ℕ, 2 * balaWeight (n + 2) - 2 * balaWeight (n + 1) + balaWeight n = 0) ∧
    (∀ n : ℕ, |balaWeight n| ≤ Real.sqrt 2 * (1 / Real.sqrt 2) ^ n) ∧
    (∀ u : ℝ, |u| < Real.sqrt 2 →
      HasSum (fun n : ℕ => balaWeight n * u ^ n) (2 * (1 - u) / (2 - 2 * u + u ^ 2))) := by
  sorry

/-- **Analytic `sech` and Rational Substitution Identities for Bala's Weights.** For every `s ∈ ℝ`
with `|1 - s| < √2` (in particular every `s ∈ [0, 1]`), `∑_{n ≥ 0} d_n (1 - s)^n = 2s / (1 + s^2)`;
specializing `s = exp(t)` gives `∑_{k ≥ 0} d_k (1 - exp(t))^k = (cosh t)⁻¹ = sech(t)` for every
`t ∈ ℝ` with `|1 - exp(t)| < √2` (equivalently `t < log(1 + √2)`). -/
theorem balaWeight_sech_identity :
    (∀ s : ℝ, |1 - s| < Real.sqrt 2 →
      HasSum (fun n : ℕ => balaWeight n * (1 - s) ^ n) (2 * s / (1 + s ^ 2))) ∧
    (∀ t : ℝ, |1 - Real.exp t| < Real.sqrt 2 →
      HasSum (fun k : ℕ => balaWeight k * (1 - Real.exp t) ^ k) ((Real.cosh t)⁻¹)) := by
  sorry

/-- **Resolution of Peter Bala's Explicit Double-Sum Conjecture for the Swiss-Knife Polynomials
(OEIS A153641, Part 2).** For every `n ≥ 0`, both the polynomial identity in `ℝ[X]` and the
pointwise identity for all `x ∈ ℝ` hold:
`W_n(x) = ∑_{k=0}^n 2^(-(k - 1) / 2) cos((k + 1) π / 4) ∑_{j=0}^k (-1)^j C(k, j) (j + x)^n`. -/
theorem swissKnife_bala_double_sum :
    (∀ (n : ℕ) (x : ℝ),
      (swissKnifePoly n).eval x =
        ∑ k ∈ Finset.range (n + 1),
          1 / (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * Real.cos (((k : ℝ) + 1) * Real.pi / 4) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((j : ℝ) + x) ^ n) ∧
    (∀ n : ℕ, swissKnifePoly n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (balaWeight k) *
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℝ) ^ j * (k.choose j : ℝ)) *
            (Polynomial.C (j : ℝ) + Polynomial.X) ^ n) := by
  sorry

/-- **Stirling Second-Kind Expansion and Equivalence with the Chen-Luschny Representation.** For
every `n ≥ 0` and `x ∈ ℝ`: (1) `E_n = ∑_{k=0}^n (-1)^k k! S(n, k) d_k` and
`W_n(x) = ∑_{r=0}^n C(n, r) x^(n - r) ∑_{k=0}^r (-1)^k k! S(r, k) d_k`; (2) `W_n(x)` equals
Kwang-Wu Chen's shifted formula using `chenWeight k = (-1)^⌊k / 4⌋ 2^(-⌊k / 2⌋) [4 ∤ (k + 1)]`
at `(x + v - 1)^n` as well as Luschny's corrected `(x + v + 1)^n` representation with sign
`(-1)^⌊(k + 1) / 4⌋ 2^(-⌊k / 2⌋) [4 ∤ (k + 1)]`. -/
theorem swissKnife_stirling_and_chen_luschny :
    (∀ n : ℕ, (eulerSecant n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (k.factorial : ℝ) * (Nat.stirlingSecond n k : ℝ) * balaWeight k) ∧
    (∀ (n : ℕ) (x : ℝ), (swissKnifePoly n).eval x =
      ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * x ^ (n - r) *
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ k * (k.factorial : ℝ) * (Nat.stirlingSecond r k : ℝ) * balaWeight k) ∧
    (∀ (n : ℕ) (x : ℝ), (swissKnifePoly n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (if (k + 1) % 4 = 0 then (0 : ℝ)
         else (-1 : ℝ) ^ ((k + 1) / 4) / (2 : ℝ) ^ (k / 2)) *
        ∑ v ∈ Finset.range (k + 1), (-1 : ℝ) ^ v * (k.choose v : ℝ) * (x + (v : ℝ) + 1) ^ n) := by
  sorry

/-- **Euler-Pochhammer Rational Identity and `(t)`-Adic Valuation of Bala's Inner Sums.** For
every `n ≥ 0`, the inner formal power series `R_n(X, t) = balaInnerOgf n` satisfies
`(∏_{k=0}^n (1 - (k + X) t)) * R_n(X, t) = n! (-t)^n` in `(ℝ[X])[[t]]`, and vanishes to order at
least `t^n` (`[t^m] R_n(X, t) = 0` for all `m < n`, with `[t^n] R_n(X, t) = (-1)^n n!`). -/
theorem balaInnerOgf_pochhammer_and_valuation :
    (∀ n : ℕ,
      (∏ k ∈ Finset.range (n + 1),
        (1 - PowerSeries.C (Polynomial.C (k : ℝ) + Polynomial.X) * PowerSeries.X)) *
        balaInnerOgf n =
      PowerSeries.C (Polynomial.C ((n.factorial : ℝ) * (-1 : ℝ) ^ n)) * PowerSeries.X ^ n) ∧
    (∀ n m : ℕ, m < n → PowerSeries.coeff m (balaInnerOgf n) = 0) ∧
    (∀ n : ℕ, PowerSeries.coeff n (balaInnerOgf n) =
      Polynomial.C ((-1 : ℝ) ^ n * (n.factorial : ℝ))) := by
  sorry

/-- **Resolution of Peter Bala's Two-Variable Ordinary Generating Function Conjecture
(OEIS A153641, Part 1).** In the bivariate formal power series ring `(ℝ[X])[[t]]`, the truncated
series `∑_{n=0}^N balaOgfTerm n` agrees with `swissKnifeOgf = ∑_{m ≥ 0} W_m(X) t^m` on every
coefficient `t^m` with `m ≤ N` (equivalently, the difference lies in `(t)^(N + 1)` for every
`N ≥ 0`, establishing coefficientwise `(t)`-adic convergence to `swissKnifeOgf`). -/
theorem swissKnife_bala_formal_ogf :
    (∀ m N : ℕ, m ≤ N →
      PowerSeries.coeff m (∑ n ∈ Finset.range (N + 1), balaOgfTerm n) =
        PowerSeries.coeff m swissKnifeOgf) ∧
    (∀ N : ℕ,
      swissKnifeOgf - (∑ n ∈ Finset.range (N + 1), balaOgfTerm n) ∈
        (Ideal.span ({PowerSeries.X} : Set (PowerSeries (Polynomial ℝ)))) ^ (N + 1)) := by
  sorry

/-- **Global Geometric Convergence and Euler-Pochhammer Representation of Bala's Series.** For
every `(x, t) ∈ ℝ²` avoiding the lattice of linear denominators `1 - (k + x) t = 0` (`k ∈ ℕ`):
(1) each inner finite-difference sum equals `n! (-t)^n / ∏_{k=0}^n (1 - (k + x) t)`; and
(2) whenever `t ≠ 0`, Bala's series `∑_{n ≥ 0} balaAnalyticTerm x t n` converges absolutely on all
of `ℝ²` (defining `balaResummation x t`). -/
theorem balaAnalytic_summable :
    (∀ (x t : ℝ) (n : ℕ), (∀ k ∈ Finset.range (n + 1), 1 - ((k : ℝ) + x) * t ≠ 0) →
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) / (1 - ((k : ℝ) + x) * t)) =
        (n.factorial : ℝ) * (-t) ^ n /
          ∏ k ∈ Finset.range (n + 1), (1 - ((k : ℝ) + x) * t)) ∧
    (∀ x t : ℝ, t ≠ 0 → (∀ k : ℕ, 1 - ((k : ℝ) + x) * t ≠ 0) →
      Summable (fun n : ℕ => |balaAnalyticTerm x t n|) ∧
      Summable (balaAnalyticTerm x t)) := by
  sorry

/-- **Global Conditional Partial-Fraction Expansion, Integral Representation, and Shift Equation
of Bala's Meromorphic Borel Resummation.** For every `(x, t) ∈ ℝ²` with `t ≠ 0` and
`1 - (k + x) t ≠ 0` for all `k ∈ ℕ`:
(1) `balaResummation x t` equals the conditional alternating partial-fraction limit
`lim_{R → ∞} 2 ∑_{r=0}^{R-1} (-1)^r / (1 - (x + 2r + 1) t)`;
(2) `balaResummation x t + balaResummation (x + 2) t = 2 / (1 - (x + 1) t)`; and
(3) when `0 < x - 1 / t`, `balaResummation x t = -(2 / t) ∫_0^1 s^(x - 1 / t) / (1 + s^2) ds`. -/
theorem balaResummation_partial_fractions :
    (∀ x t : ℝ, t ≠ 0 → (∀ k : ℕ, 1 - ((k : ℝ) + x) * t ≠ 0) →
      Filter.Tendsto
        (fun R : ℕ => 2 * ∑ r ∈ Finset.range R,
          (-1 : ℝ) ^ r / (1 - (x + 2 * (r : ℝ) + 1) * t))
        Filter.atTop (nhds (balaResummation x t))) ∧
    (∀ x t : ℝ, t ≠ 0 → (∀ k : ℕ, 1 - ((k : ℝ) + x) * t ≠ 0) →
      balaResummation x t + balaResummation (x + 2) t = 2 / (1 - (x + 1) * t)) ∧
    (∀ x t : ℝ, t ≠ 0 → 0 < x - 1 / t →
      balaResummation x t =
        -(2 / t) * ∫ s in Set.Ioc (0 : ℝ) 1, s ^ (x - 1 / t) / (1 + s ^ 2)) := by
  sorry

/-- **Exact Half-Pole Cancellation of Bala's Meromorphic Borel Resummation: Removable Even Nodes
and Simple Odd Poles with Exact Residues.** Although the individual rational terms of
`balaResummation x t` have poles at every node `t = 1 / (x + k)` (`k ∈ ℕ`, `x + k ≠ 0`),
summation against `balaWeight n` cancels every second pole:
(1) at every even node `t₀ = 1 / (x + 2r)` with `x + 2r ≠ 0`, `balaResummation x` has a removable
singularity with exact finite punctured limit
`-(x + 2r) * (-1)^r * (π / 2 + 2 ∑_{m=0}^{r-1} (-1)^m / (2m + 1))`; and
(2) at every odd node `t₀ = 1 / (x + 2r + 1)` with `x + 2r + 1 ≠ 0`, `balaResummation x` has a
genuine simple pole of exact nonzero residue `-2 (-1)^r / (x + 2r + 1)` (with
`|balaResummation x t| → +∞` as `t → t₀`, `t ≠ t₀`). -/
theorem balaResummation_half_pole_cancellation :
    (∀ (x : ℝ) (r : ℕ), x + 2 * (r : ℝ) ≠ 0 →
      Filter.Tendsto (balaResummation x)
        (nhdsWithin (1 / (x + 2 * (r : ℝ))) ({1 / (x + 2 * (r : ℝ))}ᶜ))
        (nhds (-(x + 2 * (r : ℝ)) * (-1 : ℝ) ^ r *
          (Real.pi / 2 + 2 * ∑ m ∈ Finset.range r, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1))))) ∧
    (∀ (x : ℝ) (r : ℕ), x + 2 * (r : ℝ) + 1 ≠ 0 →
      Filter.Tendsto
        (fun t : ℝ => (t - 1 / (x + 2 * (r : ℝ) + 1)) * balaResummation x t)
        (nhdsWithin (1 / (x + 2 * (r : ℝ) + 1)) ({1 / (x + 2 * (r : ℝ) + 1)}ᶜ))
        (nhds (-2 * (-1 : ℝ) ^ r / (x + 2 * (r : ℝ) + 1))) ∧
      Filter.Tendsto (fun t : ℝ => |balaResummation x t|)
        (nhdsWithin (1 / (x + 2 * (r : ℝ) + 1)) ({1 / (x + 2 * (r : ℝ) + 1)}ᶜ))
        Filter.atTop) := by
  sorry

/-- **Exact Laplace-Borel Resummation Identity for `t < 0`.** For every `t < 0` and `x > 1 / t - 1`
(with `1 - x t ≠ 0`, which is automatic whenever `x > 1 / t`, and in particular for all `x ≥ 0`),
all denominators `1 - (k + x) t` (`k ∈ ℕ`) are nonzero, the Laplace-Borel transform
`∫_0^∞ exp(-u) exp(x t u) / cosh(t u) du` converges absolutely, and it equals
`balaResummation x t`. -/
theorem balaResummation_laplace_borel :
    ∀ x t : ℝ, t < 0 → 1 / t - 1 < x → 1 - x * t ≠ 0 →
      (∀ k : ℕ, 1 - ((k : ℝ) + x) * t ≠ 0) ∧
      MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u)) (Set.Ioi 0) ∧
      balaResummation x t =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u) := by
  sorry

/-- **Exact Non-Perturbative Stokes Discontinuity Across `t = 0` for `t > 0`.** For every `t > 0`
and `x < 1 / t + 1` avoiding `1 - (k + x) t = 0` (`k ∈ ℕ`), both `balaResummation x t` and the
Laplace-Borel integral `∫_0^∞ exp(-u) exp(x t u) / cosh(t u) du` converge simultaneously, yet
they differ by the exact non-perturbative transseries jump
`-π / (t * cos((π / 2) * (1 / t - x)))` (with `cos((π / 2) * (1 / t - x)) ≠ 0`). -/
theorem balaResummation_stokes_jump :
    ∀ x t : ℝ, 0 < t → x < 1 / t + 1 → (∀ k : ℕ, 1 - ((k : ℝ) + x) * t ≠ 0) →
      MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u)) (Set.Ioi 0) ∧
      Real.cos (Real.pi / 2 * (1 / t - x)) ≠ 0 ∧
      balaResummation x t -
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u)) =
        -Real.pi / (t * Real.cos (Real.pi / 2 * (1 / t - x))) := by
  sorry

/-- **Stieltjes Moments, Dirichlet Beta Formula, Strict Alternating Sign, Factorial Growth, and
Universal Divergence of the Formal Swiss-Knife O.G.F.**
(1) For every `m ≥ 0`, `(-1)^m E_{2m} = ∫_0^∞ w^(2m) / cosh(π w / 2) dw > 0`, equals the Dirichlet
beta limit `lim_{R → ∞} 2 (2m)! (2 / π)^(2m + 1) ∑_{r=0}^{R-1} (-1)^r / (2r + 1)^(2m + 1)`, and
satisfies `(-1)^m E_{2m} > (2m)! (2 / π)^(2m + 1)`;
(2) for every `x ∈ ℝ` and every `t ≠ 0`, the raw formal ordinary generating function
`∑_{m ≥ 0} W_m(x) t^m` diverges (`¬ Summable`). -/
theorem eulerSecant_dirichlet_beta_and_ogf_divergence :
    (∀ m : ℕ,
      (-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ) =
        ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * m) / Real.cosh (Real.pi * w / 2)) ∧
    (∀ m : ℕ,
      Filter.Tendsto
        (fun R : ℕ => 2 * ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) *
          ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1) ^ (2 * m + 1))
        Filter.atTop (nhds ((-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ)))) ∧
    (∀ m : ℕ,
      ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) <
        (-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ)) ∧
    (∀ x t : ℝ, t ≠ 0 → ¬Summable (fun m : ℕ => (swissKnifePoly m).eval x * t ^ m)) := by
  sorry

/-- **Exact Stieltjes Representation, Strict Alternating Optimal-Truncation Sandwich, and
Two-Variable All-Order Poincare Asymptotic Expansion of Bala's Resummation.**
(1) For every `t < 0`, `balaResummation 0 t = ∫_0^∞ ((1 + t^2 w^2) cosh(π w / 2))⁻¹ dw`;
(2) for every `t < 0` and `M ≥ 0`, the truncation error
`R_{2M}(t) = balaResummation 0 t - ∑_{m=0}^{2M - 1} W_m(0) t^m` has exact alternating sign
`(-1)^M R_{2M}(t) > 0` and is strictly bounded by the first omitted term
`|R_{2M}(t)| < |E_{2M}| |t|^(2M)`; and
(3) for every `x ∈ ℝ` and every truncation order `N ≥ 0`, `balaResummation x t` satisfies the
all-order Poincare asymptotic expansion
`lim_{t → 0⁻} (balaResummation x t - ∑_{m=0}^{N - 1} W_m(x) t^m) / t^N = W_N(x)`. -/
theorem balaResummation_poincare_asymptotic :
    (∀ t : ℝ, t < 0 →
      balaResummation 0 t =
        ∫ w in Set.Ioi (0 : ℝ), 1 / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))) ∧
    (∀ (t : ℝ) (M : ℕ), t < 0 →
      0 < (-1 : ℝ) ^ M *
        (balaResummation 0 t - ∑ m ∈ Finset.range (2 * M), (swissKnifePoly m).eval 0 * t ^ m) ∧
      |balaResummation 0 t - ∑ m ∈ Finset.range (2 * M), (swissKnifePoly m).eval 0 * t ^ m| <
        |(eulerSecant (2 * M) : ℝ)| * |t| ^ (2 * M)) ∧
    (∀ (x : ℝ) (N : ℕ),
      Filter.Tendsto
        (fun t : ℝ =>
          (balaResummation x t - ∑ m ∈ Finset.range N, (swissKnifePoly m).eval x * t ^ m) / t ^ N)
        (nhdsWithin 0 (Set.Iio 0))
        (nhds ((swissKnifePoly N).eval x))) := by
  sorry

/-- **Formal Orthogonality of the Swiss-Knife Polynomial Sequence.** For every `x ∈ ℚ` and
`m ≥ 0`, `swissKnifeOrthPoly x m` is monic of degree `m`, and with respect to the Swiss-Knife
moment functional `L_x(∑ c_i u^i) = ∑ c_i W_i(x)` satisfies exact orthogonality
`L_x(P_m P_k) = (-1)^m (m!)^2 δ_{m, k}` for all `m, k ≥ 0`. -/
theorem swissKnifeOrthPoly_orthogonality :
    (∀ (x : ℚ) (m : ℕ),
      (swissKnifeOrthPoly x m).natDegree = m ∧ (swissKnifeOrthPoly x m).Monic) ∧
    (∀ (x : ℚ) (m k : ℕ),
      ((swissKnifeOrthPoly x m * swissKnifeOrthPoly x k).sum fun i c =>
        c * (swissKnifeIntPoly i).eval₂ (Int.castRingHom ℚ) x) =
      if m = k then (-1 : ℚ) ^ m * (m.factorial : ℚ) ^ 2 else 0) := by
  sorry

/-- **Peter Bala's March 11, 2012 Continued J-Fraction for the Swiss-Knife Polynomials with Sharp
Leading Defect.** For every `x ∈ ℚ` and convergent depth `K ≥ 0`, the `K`-th J-fraction convergent
`swissKnifeJFrac x K = z / (1 - x z + 1^2 z^2 / (1 - x z + ... + K^2 z^2 / (1 - x z)))` in `ℚ[[z]]`
matches the shifted Swiss-Knife o.g.f. `∑_{n ≥ 0} W_n(x) z^(n + 1)` on every coefficient `z^m` with
`0 ≤ m ≤ 2K + 2`, and exhibits the exact `x`-independent leading truncation defect
`W_{2K + 2}(x) - [z^(2K + 3)] (swissKnifeJFrac x K) = (-1)^(K + 1) ((K + 1)!)^2`. -/
theorem swissKnife_bala_jfraction :
    (∀ (x : ℚ) (K m : ℕ), m ≤ 2 * K + 2 →
      PowerSeries.coeff m (swissKnifeJFrac x K) =
        if m = 0 then 0 else (swissKnifeIntPoly (m - 1)).eval₂ (Int.castRingHom ℚ) x) ∧
    (∀ (x : ℚ) (K : ℕ),
      (swissKnifeIntPoly (2 * K + 2)).eval₂ (Int.castRingHom ℚ) x -
        PowerSeries.coeff (2 * K + 3) (swissKnifeJFrac x K) =
        (-1 : ℚ) ^ (K + 1) * (((K + 1).factorial : ℕ) : ℚ) ^ 2) := by
  sorry

/-- **Exact `x`-Independent Superfactorial Hankel Determinants of the Swiss-Knife Polynomials.**
For every `x ∈ ℚ` and every `m ≥ 0`,
`det(W_{i+j}(x))_{0 ≤ i, j ≤ m} = (-1)^(m (m + 1) / 2) * ∏_{k=0}^{m-1} ((k + 1)!)^2`. -/
theorem swissKnifeHankel_det :
    ∀ (x : ℚ) (m : ℕ),
      (swissKnifeHankel x m).det =
        (-1 : ℚ) ^ (m * (m + 1) / 2) *
          ∏ k ∈ Finset.range m, (((k + 1).factorial : ℕ) : ℚ) ^ 2 := by
  sorry

/-- **Unified Swiss-Knife Evaluations (Peter Luschny, Dec 29, 2008): Bernoulli-Polynomial Formula,
Secant, Tangent/Bernoulli, Genocchi, and Twisted Dirichlet `χ_4` Power Sums.**
(1) `W_n(0) = E_n` for all `n ≥ 0`;
(2) `W_n(x) = 4^(n + 1) / (2 (n + 1)) * (B_{n+1}((x + 3) / 4) - B_{n+1}((x + 1) / 4))` for all
`n ≥ 0` and `x ∈ ℚ`;
(3) `n W_{n-1}(1) = (4^n - 2^n) B_n` for all `n ≥ 2` (recovering the Bernoulli and tangent numbers);
(4) `(n + 1) W_n(-1) = 2^(n + 1) (1 - 2^(n + 1)) B_{n+1}` for all `n ≥ 0` (recovering the Genocchi
numbers); and
(5) `2 ∑_{j=0}^{4N - 1} χ_4(j) j^k = W_k(0) - W_k(4N)` for all `N, k ≥ 0`. -/
theorem swissKnife_bernoulli_and_special_values :
    (∀ n : ℕ, (swissKnifeIntPoly n).eval 0 = eulerSecant n) ∧
    (∀ (n : ℕ) (x : ℚ),
      (swissKnifeIntPoly n).eval₂ (Int.castRingHom ℚ) x =
        (4 : ℚ) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℚ)) *
          ((Polynomial.bernoulli (n + 1)).eval ((x + 3) / 4) -
            (Polynomial.bernoulli (n + 1)).eval ((x + 1) / 4))) ∧
    (∀ n : ℕ, 2 ≤ n →
      (n : ℚ) * (swissKnifeIntPoly (n - 1)).eval₂ (Int.castRingHom ℚ) 1 =
        ((4 : ℚ) ^ n - (2 : ℚ) ^ n) * bernoulli n) ∧
    (∀ n : ℕ,
      ((n + 1 : ℕ) : ℚ) * (swissKnifeIntPoly n).eval₂ (Int.castRingHom ℚ) (-1) =
        (2 : ℚ) ^ (n + 1) * (1 - (2 : ℚ) ^ (n + 1)) * bernoulli (n + 1)) ∧
    (∀ N k : ℕ,
      2 * (∑ j ∈ Finset.range (4 * N), dirichletChi4 j * (j : ℤ) ^ k) =
        (swissKnifeIntPoly k).eval 0 - (swissKnifeIntPoly k).eval (4 * (N : ℤ))) := by
  sorry

/-- **Parity, Kummer Congruence, and Sylvester-Stern Congruence for the Euler Secant Numbers.**
(1) Every even-indexed Euler secant number `E_{2m}` (`m ≥ 0`) is odd;
(2) (Kummer, 1851) for every odd prime `p` and `m₁, m₂ ≥ 1` with `2 m₁ ≡ 2 m₂ (mod p - 1)`,
`p ∣ (E_{2 m₁} - E_{2 m₂})`; and
(3) (Sylvester-Stern) for every odd prime `p`, `E_{p - 1} ≡ 0 (mod p)` if `p ≡ 1 (mod 4)` and
`E_{p - 1} ≡ 2 (mod p)` if `p ≡ 3 (mod 4)`. -/
theorem eulerSecant_odd_and_kummer_congruence :
    (∀ m : ℕ, eulerSecant (2 * m) % 2 ≠ 0) ∧
    (∀ p m₁ m₂ : ℕ, p.Prime → p ≠ 2 → 1 ≤ m₁ → 1 ≤ m₂ →
      2 * m₁ ≡ 2 * m₂ [MOD (p - 1)] →
      (p : ℤ) ∣ eulerSecant (2 * m₁) - eulerSecant (2 * m₂)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (p : ℤ) ∣ eulerSecant (p - 1) - (if p % 4 = 1 then 0 else 2)) := by
  sorry

/-- **Peter Luschny's Decapitated Swiss-Knife von Mangoldt GCD Theorem (Dec 16, 2009;
OEIS A155457).** For every `n ≥ 2`, the greatest common divisor of all coefficients of the
decapitated Swiss-Knife polynomial `W_n(X) - X^n` equals the exponentiated odd von Mangoldt
function `oddVonMangoldtExp n` (equal to `p` when `n = p^a` is an odd prime power with `a ≥ 1`,
and `1` otherwise). -/
theorem decapitatedSwissKnifeGcd_eq_oddVonMangoldt :
    ∀ n : ℕ, 2 ≤ n → decapitatedSwissKnifeGcd n = oddVonMangoldtExp n := by
  sorry

end OeisA153641

end
