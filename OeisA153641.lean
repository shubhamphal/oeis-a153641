module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The Swiss-Knife Polynomials: Formal Generating Function, Global Meromorphic Borel Resummation,
Stokes Discontinuity, Continued J-Fraction, and Arithmetic

We resolve the two-part open conjecture posed by Peter Bala on October 3, 2016 in OEIS entry
A153641 (authored by Peter Luschny, December 29, 2008) for the Swiss-Knife polynomials `W_n(x)`
defined by `exp(x * t) * sech(t) = ∑_{n ≥ 0} W_n(x) * t^n / n!`, and establish the surrounding
analytic, combinatorial, and arithmetic theory:

1. **Algebraic foundations, exponential generating function, and Bala weights (Section 1):**
   Integrality, monicity, parity, Appell derivative, difference equation `W_n(x + 1) + W_n(x - 1) =
   2 x^n`, OEIS A153641 nonzero-coefficient triangle, formal and analytic e.g.f.
   `exp(x * t) * sech(t)`, exact mod-4 dyadic rational evaluation of
   `d_n = 2^(-(n - 1) / 2) * cos((n + 1) * π / 4)`, backward-difference relation to Kwang-Wu
   Chen's 2001 sequence, rational o.g.f. `2(1 - u) / (2 - 2u + u^2)`, and `sech(t)` expansion.
2. **Resolution of Peter Bala's two-part conjecture (Section 2):**
   Proof of the explicit double-sum formula for `W_n(x)`, its Stirling second-kind expansion and
   equivalence with the corrected Chen-Luschny representation, the Euler-Pochhammer rational
   identity `∑_{k=0}^n (-1)^k C(n, k) / (1 - (k + X) t) = n! (-t)^n / ∏_{k=0}^n (1 - (k + X) t)`,
   and coefficientwise `(t)`-adic stabilization of Bala's two-variable ordinary generating function
   to `∑_{m ≥ 0} W_m(X) * t^m` modulo `t^(N + 1)` for every `N ≥ 0`.
3. **Global meromorphic Borel resummation, half-pole cancellation, Poincare asymptotics, and
   Stokes jump (Section 3):**
   Proof that the raw formal o.g.f. `∑ W_m(x) t^m` diverges for all `x ∈ ℝ` and all `t ≠ 0`,
   whereas Bala's series `F(x, t)` converges absolutely at geometric rate `2^(-n / 2)` for every
   `(x, t) ∈ ℝ²` with `t ≠ 0` and `1 - (k + x) t ≠ 0` (`∀ k ∈ ℕ`), sums to the conditional
   alternating partial-fraction expansion `lim_{R → ∞} 2 ∑_{r < R} (-1)^r / (1 - (x + 2r + 1) t)`,
   exhibits exact half-pole cancellation (removable singularities at all even nodes
   `t = 1 / (x + 2r)` and genuine simple poles of exact residue `-2 (-1)^r / (x + 2r + 1)` at all
   odd nodes `t = 1 / (x + 2r + 1)`), equals the Laplace-Borel integral
   `∫_0^∞ exp(-u) exp(x t u) sech(t u) du` for `t < 0` and `x > 1 / t - 1` (with strict
   alternating all-order Poincare remainder `< |E_{2M}| |t|^(2M)` at `x = 0`), and exhibits the
   exact non-perturbative Stokes discontinuity `-π / (t * cos((π / 2) * (1 / t - x)))` for `t > 0`
   and `x < 1 / t + 1`.
4. **Formal orthogonal polynomials, continued J-fraction, and superfactorial Hankel determinants
   (Section 4):**
   Orthogonality `L_x(P_m P_k) = (-1)^m (m!)^2 δ_{m, k}` for `P_{m+1}(u) = (u - x) P_m(u) +
   m^2 P_{m-1}(u)`, Bala's March 11, 2012 J-fraction to order `mod z^(2K + 3)` with sharp
   leading defect `(-1)^(K + 1) ((K + 1)!)^2`, and the `x`-independent Hankel determinant
   `det(W_{i+j}(x))_{0 ≤ i, j ≤ m} = (-1)^(m(m + 1) / 2) ∏_{k=1}^m (k!)^2`.
5. **Unified Swiss-Knife evaluations, Kummer and Sylvester-Stern congruences, and von Mangoldt
   decapitated GCD law (Section 5):**
   Bernoulli-polynomial representation, Bernoulli/Genocchi/secant/twisted `χ_4` power-sum
   identities, parity and Kummer/Sylvester-Stern mod-`p` congruences for `E_{2m}`, and Luschny's
   December 16, 2009 von Mangoldt GCD identity `gcd(coeffs(W_n(X) - X^n)) = exp(Λ_odd(n))`
   (OEIS A155457) for all `n ≥ 2`.
-/

@[expose] public section

namespace OeisA153641

/-! ### Public Definitions -/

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

/-! ### Section 1. Algebraic Foundations, Exponential Generating Function, and Bala Weights -/

private lemma eulerSecant_unfold (n : ℕ) :
    eulerSecant n =
      if n = 0 then 1
      else if n % 2 = 1 then 0
      else -∑ k ∈ Finset.range n, (n.choose k : ℤ) * eulerSecant k := by
  conv_lhs => unfold eulerSecant
  rw [Nat.strongRecOn, WellFounded.fix_eq]
  split_ifs
  · rfl
  · rfl
  · simp only [neg_inj]
    conv_rhs => rw [← Finset.sum_attach (Finset.range n)]
    rfl

private lemma eulerSecant_zero : eulerSecant 0 = 1 := by
  rw [eulerSecant_unfold]; simp

private lemma eulerSecant_odd {n : ℕ} (hn : n % 2 = 1) : eulerSecant n = 0 := by
  rw [eulerSecant_unfold]; simp [show n ≠ 0 by omega, hn]

private lemma eulerSecant_even_pos {n : ℕ} (hn0 : n ≠ 0) (hn : n % 2 = 0) :
    eulerSecant n = -∑ k ∈ Finset.range n, (n.choose k : ℤ) * eulerSecant k := by
  rw [eulerSecant_unfold, if_neg hn0, if_neg (by omega)]

private lemma eulerSecant_even_sum {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.range (2 * m + 1), ((2 * m).choose k : ℤ) * eulerSecant k = 0 := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    eulerSecant_even_pos (by omega) (by omega)]
  ring

private lemma eulerSecant_alt_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℤ) * eulerSecant k * (1 + (-1 : ℤ) ^ (n - k)) =
        if n = 0 then 2 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [eulerSecant_zero]
  · rw [if_neg hn0]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hterm : ∀ k ∈ Finset.range (2 * m + 1),
          ((2 * m).choose k : ℤ) * eulerSecant k * (1 + (-1 : ℤ) ^ (2 * m - k)) =
            2 * (((2 * m).choose k : ℤ) * eulerSecant k) := by
        intro k hk
        have hkle : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · have hev : Even (2 * m - 2 * j) := ⟨m - j, by omega⟩
          rw [hev.neg_one_pow]; ring
        · rw [eulerSecant_odd (by omega)]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        eulerSecant_even_sum (by omega), mul_zero]
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hkle : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · have hodd : Odd (2 * m + 1 - 2 * j) := ⟨m - j, by omega⟩
        rw [hodd.neg_one_pow]; ring
      · rw [eulerSecant_odd (by omega)]; ring

private lemma eulerSecant_small :
    eulerSecant 0 = 1 ∧ eulerSecant 1 = 0 ∧ eulerSecant 2 = -1 ∧
    eulerSecant 3 = 0 ∧ eulerSecant 4 = 5 ∧ eulerSecant 5 = 0 ∧
    eulerSecant 6 = -61 := by
  have h0 : eulerSecant 0 = 1 := eulerSecant_zero
  have h1 : eulerSecant 1 = 0 := eulerSecant_odd (by omega)
  have h2 : eulerSecant 2 = -1 := by
    rw [eulerSecant_even_pos (by omega) (by omega)]
    simp [Finset.sum_range_succ, h0, h1]
  have h3 : eulerSecant 3 = 0 := eulerSecant_odd (by omega)
  have h4 : eulerSecant 4 = 5 := by
    rw [eulerSecant_even_pos (by omega) (by omega)]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, Nat.choose]
  have h5 : eulerSecant 5 = 0 := eulerSecant_odd (by omega)
  have h6 : eulerSecant 6 = -61 := by
    rw [eulerSecant_even_pos (by omega) (by omega)]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5, Nat.choose]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private noncomputable def swissKnifeRatEval (n : ℕ) (x : ℚ) : ℚ :=
  (swissKnifeIntPoly n).eval₂ (Int.castRingHom ℚ) x

private lemma swissKnifeRatEval_eq (n : ℕ) (x : ℚ) :
    swissKnifeRatEval n x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (eulerSecant k : ℚ) * x ^ (n - k) := by
  unfold swissKnifeRatEval swissKnifeIntPoly
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    simp

private lemma swissKnifePoly_eval (n : ℕ) (x : ℝ) :
    (swissKnifePoly n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (eulerSecant k : ℝ) * x ^ (n - k) := by
  simp [swissKnifePoly, Polynomial.eval_finsetSum]

private lemma swissKnifePoly_eq_map (n : ℕ) :
    swissKnifePoly n = (swissKnifeIntPoly n).map (Int.castRingHom ℝ) := by
  simp [swissKnifePoly, swissKnifeIntPoly, Polynomial.map_sum]

private lemma swissKnifePoly_eval_rat (n : ℕ) (x : ℚ) :
    (swissKnifePoly n).eval (x : ℝ) = (swissKnifeRatEval n x : ℝ) := by
  simp [swissKnifePoly_eval, swissKnifeRatEval_eq]

private lemma swissKnifeIntPoly_coeff (n j : ℕ) :
    (swissKnifeIntPoly n).coeff j =
      if j ≤ n then (n.choose (n - j) : ℤ) * eulerSecant (n - j) else 0 := by
  simp only [swissKnifeIntPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hjn
  · have hmem : n - j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n - j)]
    · rw [if_pos (by omega)]
    · intro k hk hne
      have hkl : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [if_neg (by omega)]
    · intro h; exact (h hmem).elim
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [if_neg (by omega)]

private lemma swissKnife_add_eval {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (eulerSecant k : R) * (x + y) ^ (n - k) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
        (∑ i ∈ Finset.range (j + 1), (j.choose i : R) * (eulerSecant i : R) * x ^ (j - i)) *
        y ^ (n - j) := by
  calc ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (eulerSecant k : R) * (x + y) ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - k + 1),
          (n.choose k : R) * ((n - k).choose m : R) * (eulerSecant k : R) *
            x ^ m * y ^ (n - k - m) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1),
          (n.choose j : R) * (j.choose i : R) * (eulerSecant i : R) *
            x ^ (j - i) * y ^ (n - j) := by
        symm
        calc ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1),
              (n.choose j : R) * (j.choose i : R) * (eulerSecant i : R) *
                x ^ (j - i) * y ^ (n - j)
            = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico i (n + 1),
                (n.choose j : R) * (j.choose i : R) * (eulerSecant i : R) *
                  x ^ (j - i) * y ^ (n - j) := by
              rw [Finset.sum_sigma', Finset.sum_sigma']
              refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
              · rintro ⟨j, i⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
                omega
              · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
                simp only [Sigma.mk.injEq, heq_eq_eq] at h
                exact Sigma.ext h.2 (heq_of_eq h.1)
              · rintro ⟨i, j⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
                exact ⟨⟨j, i⟩, by simp [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
              · rintro ⟨j, i⟩ _; rfl
          _ = _ := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
              · intro j₁ hj₁ j₂ hj₂ h
                simp only [Finset.mem_Ico] at hj₁ hj₂; omega
              · intro m hm
                have hmn : m ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
                exact ⟨k + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj
                simp only [Finset.mem_Ico] at hj
                have hch : n.choose j * j.choose k = n.choose k * (n - k).choose (j - k) :=
                  Nat.choose_mul (by omega)
                have hchr : (n.choose j : R) * (j.choose k : R) =
                    (n.choose k : R) * ((n - k).choose (j - k) : R) := by
                  simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hch
                have hsub : n - k - (j - k) = n - j := by omega
                rw [hsub]
                calc (n.choose j : R) * (j.choose k : R) * (eulerSecant k : R) *
                      x ^ (j - k) * y ^ (n - j)
                    = ((n.choose j : R) * (j.choose k : R)) * (eulerSecant k : R) *
                        x ^ (j - k) * y ^ (n - j) := by ring
                  _ = ((n.choose k : R) * ((n - k).choose (j - k) : R)) * (eulerSecant k : R) *
                        x ^ (j - k) * y ^ (n - j) := by rw [hchr]
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring

private lemma swissKnife_diff_eq {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (eulerSecant k : R) * (x + 1) ^ (n - k)) +
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (eulerSecant k : R) * (x - 1) ^ (n - k)) =
      2 * x ^ n := by
  have h1 := swissKnife_add_eval n (1 : R) x
  have h2 := swissKnife_add_eval n (-1 : R) x
  have hrw1 : x + 1 = 1 + x := add_comm x 1
  have hrw2 : x - 1 = -1 + x := by ring
  rw [hrw1, h1, hrw2, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (n.choose j : R) *
        (∑ i ∈ Finset.range (j + 1), (j.choose i : R) * (eulerSecant i : R) * (1 : R) ^ (j - i)) *
        x ^ (n - j) +
      (n.choose j : R) *
        (∑ i ∈ Finset.range (j + 1), (j.choose i : R) * (eulerSecant i : R) * (-1 : R) ^ (j - i)) *
        x ^ (n - j) =
      if j = 0 then 2 * x ^ n else 0 := by
    intro j _
    have hsum : (∑ i ∈ Finset.range (j + 1),
          (j.choose i : R) * (eulerSecant i : R) * (1 + (-1 : R) ^ (j - i))) =
        if j = 0 then 2 else 0 := by
      have hz := congrArg (Int.cast : ℤ → R) (eulerSecant_alt_sum j)
      simpa using hz
    have hcomb :
        (∑ i ∈ Finset.range (j + 1), (j.choose i : R) * (eulerSecant i : R) * (1 : R) ^ (j - i)) +
        (∑ i ∈ Finset.range (j + 1), (j.choose i : R) * (eulerSecant i : R) * (-1 : R) ^ (j - i)) =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : R) * (eulerSecant i : R) * (1 + (-1 : R) ^ (j - i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [one_pow]; ring
    calc _ = (n.choose j : R) *
          ((∑ i ∈ Finset.range (j + 1),
              (j.choose i : R) * (eulerSecant i : R) * (1 : R) ^ (j - i)) +
           (∑ i ∈ Finset.range (j + 1),
              (j.choose i : R) * (eulerSecant i : R) * (-1 : R) ^ (j - i))) * x ^ (n - j) := by
          ring
      _ = (n.choose j : R) * (if j = 0 then (2 : R) else 0) * x ^ (n - j) := by rw [hcomb, hsum]
      _ = if j = 0 then 2 * x ^ n else 0 := by
          split_ifs with hj
          · subst hj; simp
          · ring
  rw [Finset.sum_congr rfl hterm]
  simp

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
  refine ⟨swissKnifePoly_eq_map, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k hk
    rw [swissKnifeIntPoly_coeff, if_pos (by omega), show n - (n - 2 * k) = 2 * k by omega]
    rfl
  · intro n k hk
    rw [swissKnifeIntPoly_coeff, if_pos (by omega),
      show n - (n - (2 * k + 1)) = 2 * k + 1 by omega, eulerSecant_odd (by omega), mul_zero]
  · intro n x
    rw [swissKnifePoly_eval, swissKnifePoly_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hsign : (-1 : ℝ) ^ (n - 2 * j) = (-1 : ℝ) ^ n := by
        have h : n = (n - 2 * j) + 2 * j := by omega
        conv_rhs => rw [h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [neg_eq_neg_one_mul x, mul_pow, hsign]; ring
    · rw [eulerSecant_odd (by omega)]; simp
  · intro n
    ext j
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
      swissKnifeIntPoly_coeff, swissKnifeIntPoly_coeff]
    by_cases hjn : j ≤ n
    · rw [if_pos (by omega), if_pos hjn, show n + 1 - (j + 1) = n - j by omega]
      have hch : (n + 1).choose (n - j) * (j + 1) = (n + 1) * n.choose (n - j) := by
        have h1 := Nat.add_one_mul_choose_eq n j
        rw [← Nat.choose_symm hjn,
          show (n + 1).choose (j + 1) = (n + 1).choose (n - j) by
            rw [← Nat.choose_symm (show j + 1 ≤ n + 1 by omega), Nat.succ_sub_succ_eq_sub]] at h1
        linarith
      have hchz : (((n + 1).choose (n - j) : ℤ) * ((j + 1 : ℕ) : ℤ)) =
          ((n + 1 : ℕ) : ℤ) * (n.choose (n - j) : ℤ) := by exact_mod_cast hch
      push_cast at hchz ⊢
      linarith [congrArg (fun z : ℤ => z * eulerSecant (n - j)) hchz]
    · rw [if_neg (by omega), if_neg hjn]; ring
  · intro n x
    rw [swissKnifePoly_eval, swissKnifePoly_eval]
    exact swissKnife_diff_eq n x
  · intro n x
    have hdiff := swissKnife_diff_eq n x
    have hpair : ∀ k ∈ Finset.range (n + 1),
        (if (n - k) % 2 = 0 then (n.choose k : ℝ) * (swissKnifePoly k).eval x else 0) =
          (1 / 2 : ℝ) * ((n.choose k : ℝ) * (swissKnifePoly k).eval x *
            ((1 : ℝ) ^ (n - k) + (-1 : ℝ) ^ (n - k))) := by
      intro k _
      rcases Nat.even_or_odd' (n - k) with ⟨j, he | ho⟩
      · rw [he, if_pos (by omega), Even.neg_one_pow ⟨j, by omega⟩, one_pow]; ring
      · rw [ho, if_neg (by omega), Odd.neg_one_pow ⟨j, by omega⟩, one_pow]; ring
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    have h1 := swissKnife_add_eval n x (1 : ℝ)
    have h2 := swissKnife_add_eval n x (-1 : ℝ)
    have hsum : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (swissKnifePoly k).eval x *
          ((1 : ℝ) ^ (n - k) + (-1 : ℝ) ^ (n - k)) = 2 * x ^ n := by
      simp only [swissKnifePoly_eval]
      rw [show x + (-1 : ℝ) = x - 1 by ring] at h2
      linarith [hdiff, h1, h2,
        (show ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) *
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (eulerSecant i : ℝ) * x ^ (k - i)) *
              ((1 : ℝ) ^ (n - k) + (-1 : ℝ) ^ (n - k)) =
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) *
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (eulerSecant i : ℝ) * x ^ (k - i)) *
              (1 : ℝ) ^ (n - k)) +
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) *
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (eulerSecant i : ℝ) * x ^ (k - i)) *
              (-1 : ℝ) ^ (n - k)) from by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring),
        (show x - 1 = x + (-1) by ring)]
    rw [hsum]; ring

private lemma cos_nat_add_one_mul_pi_div_four (n : ℕ) :
    Real.cos (((n : ℝ) + 1) * Real.pi / 4) =
      if n % 4 = 0 then (-1 : ℝ) ^ (n / 4) * (Real.sqrt 2 / 2)
      else if n % 4 = 1 then 0
      else if n % 4 = 2 then (-1 : ℝ) ^ (n / 4 + 1) * (Real.sqrt 2 / 2)
      else (-1 : ℝ) ^ (n / 4 + 1) := by
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  set q := n / 4
  set r := n % 4
  have hr : r < 4 := Nat.mod_lt n (by omega)
  have harg : ((n : ℝ) + 1) * Real.pi / 4 =
      ((r : ℝ) + 1) * Real.pi / 4 + (q : ℝ) * Real.pi := by
    have hn : (n : ℝ) = 4 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdecomp
    rw [hn]; ring
  rw [harg, Real.cos_add_nat_mul_pi]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with h | h | h | h
  · simp [h, Real.cos_pi_div_four, mul_comm]
  · simp [h, show ((1 : ℝ) + 1) * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · have hc : Real.cos (((2 : ℝ) + 1) * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show ((2 : ℝ) + 1) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    simp [h, hc, pow_succ]
  · have hc : Real.cos (((3 : ℝ) + 1) * Real.pi / 4) = -1 := by
      rw [show ((3 : ℝ) + 1) * Real.pi / 4 = Real.pi by ring, Real.cos_pi]
    simp [h, hc, pow_succ]

private lemma balaWeight_eq_rat (n : ℕ) : balaWeight n = (balaRatWeight n : ℝ) := by
  unfold balaWeight balaRatWeight
  rw [cos_nat_add_one_mul_pi_div_four]
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  set q := n / 4
  set r := n % 4
  have hr : r < 4 := Nat.mod_lt n (by omega)
  have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with hr0 | hr1 | hr2 | hr3
  · have hn : (n : ℝ) = 4 * (q : ℝ) := by
      have : n = 4 * q := by omega
      exact_mod_cast this
    have hndiv : n / 2 = 2 * q := by omega
    simp only [hr0, ↓reduceIte, hndiv, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat]
    rw [hn, show (4 * (q : ℝ) - 1) / 2 = (2 * (q : ℝ)) - 1 / 2 by ring,
      Real.rpow_sub h2pos, show (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← hsqrt]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr h2pos
    have hp2 : (2 : ℝ) ^ (2 * q) ≠ 0 := by positivity
    field_simp
    exact Real.sq_sqrt h2pos.le
  · simp [hr1]
  · have hn : (n : ℝ) = 4 * (q : ℝ) + 2 := by
      have : n = 4 * q + 2 := by omega
      exact_mod_cast this
    simp only [hr2, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte,
      Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
    rw [hn, show (4 * (q : ℝ) + 2 - 1) / 2 = (2 * (q : ℝ)) + 1 / 2 by ring,
      Real.rpow_add h2pos, show (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← hsqrt]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr h2pos
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2pos.le
    field_simp
    rw [pow_succ (2 : ℝ) (2 * q)]
  · have hn : (n : ℝ) = 4 * (q : ℝ) + 3 := by
      have : n = 4 * q + 3 := by omega
      exact_mod_cast this
    simp only [hr3, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega, show ¬(3 = 2) by omega,
      ↓reduceIte, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
    rw [hn, show (4 * (q : ℝ) + 3 - 1) / 2 = ((2 * q + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring

private lemma balaRatWeight_rec (n : ℕ) :
    2 * balaRatWeight (n + 2) - 2 * balaRatWeight (n + 1) + balaRatWeight n = 0 := by
  unfold balaRatWeight
  set q := n / 4
  set r := n % 4
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with h | h | h | h
  · have hq1 : (n + 1) / 4 = q := by omega
    have hq2 : (n + 2) / 4 = q := by omega
    have hnd : n / 2 = 2 * q := by omega
    simp only [h, show (n + 1) % 4 = 1 by omega, show (n + 2) % 4 = 2 by omega, hq1, hq2, hnd]
    simp only [↓reduceIte, show ¬(1 = 0) by omega, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega]
    rw [pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]; field_simp; ring
  · have hq1 : (n + 1) / 4 = q := by omega
    have hq2 : (n + 2) / 4 = q := by omega
    simp only [h, show (n + 1) % 4 = 2 by omega, show (n + 2) % 4 = 3 by omega, hq1, hq2]
    simp only [↓reduceIte, show ¬(1 = 0) by omega, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega,
      show ¬(3 = 0) by omega, show ¬(3 = 1) by omega]
    ring
  · have hq1 : (n + 1) / 4 = q := by omega
    have hq2 : (n + 2) / 4 = q + 1 := by omega
    have hn2 : (n + 2) / 2 = 2 * q + 2 := by omega
    simp only [h, show (n + 1) % 4 = 3 by omega, show (n + 2) % 4 = 0 by omega, hq1, hq2, hn2]
    simp only [↓reduceIte, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega,
      show ¬(3 = 0) by omega, show ¬(3 = 1) by omega]
    rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, pow_succ (2 : ℚ)]; field_simp; ring
  · have hq1 : (n + 1) / 4 = q + 1 := by omega
    have hq2 : (n + 2) / 4 = q + 1 := by omega
    have hn1 : (n + 1) / 2 = 2 * q + 2 := by omega
    simp only [h, show (n + 1) % 4 = 0 by omega, show (n + 2) % 4 = 1 by omega, hq1, hq2, hn1]
    simp only [↓reduceIte, show ¬(1 = 0) by omega, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega]
    rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, pow_succ (2 : ℚ)]; field_simp; ring

private lemma balaWeight_rec (n : ℕ) :
    2 * balaWeight (n + 2) - 2 * balaWeight (n + 1) + balaWeight n = 0 := by
  simp only [balaWeight_eq_rat]
  exact_mod_cast balaRatWeight_rec n

private lemma balaWeight_abs_le (n : ℕ) :
    |balaWeight n| ≤ Real.sqrt 2 * (1 / Real.sqrt 2) ^ n := by
  unfold balaWeight
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr h2pos
  rw [abs_mul, abs_of_pos (by positivity)]
  have hcos : |Real.cos (((n : ℝ) + 1) * Real.pi / 4)| ≤ 1 := Real.abs_cos_le_one _
  have hpow : 1 / (2 : ℝ) ^ (((n : ℝ) - 1) / 2) = Real.sqrt 2 * (1 / Real.sqrt 2) ^ n := by
    rw [show ((n : ℝ) - 1) / 2 = (1 / 2 : ℝ) * (n : ℝ) - 1 / 2 by ring,
      Real.rpow_sub h2pos, Real.rpow_mul h2pos.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow 2,
      one_div_pow]
    field_simp
  rw [hpow]
  exact mul_le_of_le_one_right (by positivity) hcos

private lemma balaRatWeight_chen_diff :
    balaRatWeight 0 = chenWeight 0 ∧
    ∀ k : ℕ, balaRatWeight (k + 1) = chenWeight (k + 1) - chenWeight k := by
  refine ⟨by norm_num [balaRatWeight, chenWeight], fun k => ?_⟩
  unfold balaRatWeight chenWeight
  set q := k / 4
  set r := k % 4
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with h | h | h | h
  · simp [show k / 2 = 2 * q by omega, show (k + 1) / 2 = 2 * q by omega,
      show (k + 1) / 4 = q by omega, show (k + 1) % 4 = 1 by omega,
      show (k + 1 + 1) % 4 = 2 by omega]
  · simp only [show k / 2 = 2 * q by omega, show (k + 1) / 2 = 2 * q + 1 by omega,
      show (k + 1) / 4 = q by omega, show (k + 1) % 4 = 2 by omega,
      show (k + 1 + 1) % 4 = 3 by omega,
      ↓reduceIte, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, show ¬(3 = 0) by omega]
    rw [pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]; field_simp; ring
  · simp only [show k / 2 = 2 * q + 1 by omega, show (k + 1) / 4 = q by omega,
      show (k + 1) % 4 = 3 by omega, show (k + 1 + 1) % 4 = 0 by omega,
      ↓reduceIte, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega]
    rw [pow_succ (-1 : ℚ)]; ring
  · simp [show (k + 1) / 4 = q + 1 by omega, show (k + 1) / 2 = 2 * q + 2 by omega,
      show (k + 1) % 4 = 0 by omega, show (k + 1 + 1) % 4 = 1 by omega]

private lemma balaWeight_ogf_hasSum {u : ℝ} (hu : |u| < Real.sqrt 2) :
    HasSum (fun n : ℕ => balaWeight n * u ^ n) (2 * (1 - u) / (2 - 2 * u + u ^ 2)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr h2pos
  have hr_lt : |u| / Real.sqrt 2 < 1 := (div_lt_one hs2pos).mpr hu
  have hsumm : Summable fun n : ℕ => balaWeight n * u ^ n := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left (Real.sqrt 2)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, div_pow]
    calc |balaWeight n| * |u| ^ n
        ≤ Real.sqrt 2 * (1 / Real.sqrt 2) ^ n * |u| ^ n :=
          mul_le_mul_of_nonneg_right (balaWeight_abs_le n) (by positivity)
      _ = Real.sqrt 2 * (|u| ^ n / Real.sqrt 2 ^ n) := by rw [one_div_pow]; ring
  have hd0 : balaWeight 0 = 1 := by rw [balaWeight_eq_rat]; norm_num [balaRatWeight]
  have hd1 : balaWeight 1 = 0 := by rw [balaWeight_eq_rat]; norm_num [balaRatWeight]
  have htel : ∀ N : ℕ, (2 - 2 * u + u ^ 2) * (∑ n ∈ Finset.range (N + 2), balaWeight n * u ^ n) =
      2 * (1 - u) - (2 * balaWeight (N + 2) - u * balaWeight (N + 1)) * u ^ (N + 2) := by
    intro N
    induction N with
    | zero =>
      have hd2 : balaWeight 2 = -1 / 2 := by rw [balaWeight_eq_rat]; norm_num [balaRatWeight]
      simp [Finset.sum_range_succ, hd0, hd1, hd2]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ _ (N + 2), mul_add, ih]
      have hrec := balaWeight_rec (N + 1)
      rw [show N + 1 + 2 = N + 3 by omega, show N + 1 + 1 = N + 2 by omega] at hrec
      rw [show N + 2 + 1 = N + 3 by omega]
      linear_combination u ^ (N + 3) * hrec
  have hrem : Filter.Tendsto
      (fun N : ℕ => (2 * balaWeight (N + 2) - u * balaWeight (N + 1)) * u ^ (N + 2))
      Filter.atTop (nhds 0) := by
    have hgeom : Filter.Tendsto (fun N : ℕ => (|u| / Real.sqrt 2) ^ N)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa using hgeom.const_mul ((2 + |u| * Real.sqrt 2) * (|u| ^ 2 / Real.sqrt 2)))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hb2 := balaWeight_abs_le (N + 2)
    have hb1 := balaWeight_abs_le (N + 1)
    have htri : |2 * balaWeight (N + 2) - u * balaWeight (N + 1)| ≤
        2 * |balaWeight (N + 2)| + |u| * |balaWeight (N + 1)| := by
      calc |2 * balaWeight (N + 2) - u * balaWeight (N + 1)|
          ≤ |2 * balaWeight (N + 2)| + |u * balaWeight (N + 1)| := abs_sub _ _
        _ = 2 * |balaWeight (N + 2)| + |u| * |balaWeight (N + 1)| := by
            rw [abs_mul, abs_mul, abs_of_pos h2pos]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2pos.le
    calc |2 * balaWeight (N + 2) - u * balaWeight (N + 1)| * |u| ^ (N + 2)
        ≤ (2 * (Real.sqrt 2 * (1 / Real.sqrt 2) ^ (N + 2)) +
            |u| * (Real.sqrt 2 * (1 / Real.sqrt 2) ^ (N + 1))) * |u| ^ (N + 2) :=
          mul_le_mul_of_nonneg_right (htri.trans (add_le_add
            (mul_le_mul_of_nonneg_left hb2 h2pos.le)
            (mul_le_mul_of_nonneg_left hb1 (abs_nonneg u)))) (by positivity)
      _ = (2 + |u| * Real.sqrt 2) * (|u| ^ 2 / Real.sqrt 2) * (|u| / Real.sqrt 2) ^ N := by
          have hs2ne : Real.sqrt 2 ≠ 0 := hs2pos.ne'
          have hspne : Real.sqrt 2 ^ N ≠ 0 := pow_ne_zero N hs2ne
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2pos.le
          rw [pow_succ _ (N + 1), pow_succ _ N, pow_succ |u| (N + 1), pow_succ |u| N,
            one_div_pow, div_pow]
          field_simp
  have hden : 0 < 2 - 2 * u + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hmul1 : Filter.Tendsto
      (fun N : ℕ => (2 - 2 * u + u ^ 2) * ∑ n ∈ Finset.range (N + 2), balaWeight n * u ^ n)
      Filter.atTop (nhds ((2 - 2 * u + u ^ 2) * ∑' n, balaWeight n * u ^ n)) :=
    (hsumm.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 2)).const_mul _
  have hmul2 : Filter.Tendsto
      (fun N : ℕ => (2 - 2 * u + u ^ 2) * ∑ n ∈ Finset.range (N + 2), balaWeight n * u ^ n)
      Filter.atTop (nhds (2 * (1 - u))) := by
    simp_rw [htel]
    simpa using tendsto_const_nhds.sub hrem
  have heq : (2 - 2 * u + u ^ 2) * (∑' n, balaWeight n * u ^ n) = 2 * (1 - u) :=
    tendsto_nhds_unique hmul1 hmul2
  have htsum : (∑' n, balaWeight n * u ^ n) = 2 * (1 - u) / (2 - 2 * u + u ^ 2) := by
    rw [eq_div_iff hden.ne']; linarith
  exact htsum ▸ hsumm.hasSum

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
  refine ⟨balaWeight_eq_rat, fun n => ?_, balaRatWeight_chen_diff, balaWeight_rec,
    balaWeight_abs_le, fun _ => balaWeight_ogf_hasSum⟩
  rw [balaWeight_eq_rat, Rat.cast_eq_zero]
  unfold balaRatWeight
  split_ifs with h0 h1
  · refine ⟨fun h => absurd h ?_, fun h => by omega⟩
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · refine ⟨fun h => absurd h ?_, fun h => (h1 h).elim⟩
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

/-- **Analytic `sech` and Rational Substitution Identities for Bala's Weights.** For every `s ∈ ℝ`
with `|1 - s| < √2` (in particular every `s ∈ [0, 1]`), `∑_{n ≥ 0} d_n (1 - s)^n = 2s / (1 + s^2)`;
specializing `s = exp(t)` gives `∑_{k ≥ 0} d_k (1 - exp(t))^k = (cosh t)⁻¹ = sech(t)` for every
`t ∈ ℝ` with `|1 - exp(t)| < √2` (equivalently `t < log(1 + √2)`). -/
theorem balaWeight_sech_identity :
    (∀ s : ℝ, |1 - s| < Real.sqrt 2 →
      HasSum (fun n : ℕ => balaWeight n * (1 - s) ^ n) (2 * s / (1 + s ^ 2))) ∧
    (∀ t : ℝ, |1 - Real.exp t| < Real.sqrt 2 →
      HasSum (fun k : ℕ => balaWeight k * (1 - Real.exp t) ^ k) ((Real.cosh t)⁻¹)) := by
  refine ⟨fun s hs => ?_, fun t ht => ?_⟩
  · have h := balaWeight_ogf_hasSum hs
    have halg : 2 * (1 - (1 - s)) / (2 - 2 * (1 - s) + (1 - s) ^ 2) = 2 * s / (1 + s ^ 2) := by
      congr 1 <;> ring
    rwa [halg] at h
  · have h := balaWeight_ogf_hasSum ht
    have halg : 2 * (1 - (1 - Real.exp t)) / (2 - 2 * (1 - Real.exp t) + (1 - Real.exp t) ^ 2) =
        (Real.cosh t)⁻¹ := by
      rw [Real.cosh_eq]
      have he : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
      have hpos : 0 < Real.exp t := Real.exp_pos t
      have hden : 0 < 1 + Real.exp t ^ 2 := by positivity
      rw [he, show 2 * (1 - (1 - Real.exp t)) = 2 * Real.exp t by ring,
        show 2 - 2 * (1 - Real.exp t) + (1 - Real.exp t) ^ 2 = 1 + Real.exp t ^ 2 by ring]
      field_simp
      ring
    rwa [halg] at h

/-! ### Section 2. Resolution of Peter Bala's Two-Part Conjecture (OEIS A153641) -/

private lemma alt_binom_stirling (k n : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j : ℤ) ^ n =
      (-1 : ℤ) ^ k * (k.factorial : ℤ) * (Nat.stirlingSecond n k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.stirlingSecond_zero]
    | succ k =>
      simp only [pow_zero, mul_one, Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero]
      have h := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero k)
      simpa [mul_comm] using h
  | succ n ih =>
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      have hterm : ∀ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ j * ((k + 1).choose j : ℤ) * (j : ℤ) ^ (n + 1) =
            if j = 0 then 0
            else -((k + 1 : ℕ) : ℤ) *
              ((-1 : ℤ) ^ (j - 1) * (k.choose (j - 1) : ℤ) * (j : ℤ) ^ n) := by
        intro j _
        cases j with
        | zero => simp
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hch : (k + 1).choose (j + 1) * (j + 1) = (k + 1) * k.choose j := by
            linarith [Nat.add_one_mul_choose_eq k j, mul_comm (j + 1) ((k + 1).choose (j + 1))]
          have hchz : ((k + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) =
              ((k + 1 : ℕ) : ℤ) * (k.choose j : ℤ) := by exact_mod_cast hch
          rw [pow_succ (-1 : ℤ) j, pow_succ (↑(j + 1) : ℤ) n]
          push_cast at hchz ⊢
          calc (-1 : ℤ) ^ j * -1 * ((k + 1).choose (j + 1) : ℤ) *
                (((j : ℤ) + 1) ^ n * ((j : ℤ) + 1))
              = -(-1 : ℤ) ^ j * (((k + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1)) *
                  ((j : ℤ) + 1) ^ n := by ring
            _ = -(-1 : ℤ) ^ j * (((k : ℤ) + 1) * (k.choose j : ℤ)) * ((j : ℤ) + 1) ^ n := by
                  rw [hchz]
            _ = -((k : ℤ) + 1) * ((-1 : ℤ) ^ j * (k.choose j : ℤ) * ((j : ℤ) + 1) ^ n) := by
                  ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ', if_pos rfl, add_zero]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← Finset.mul_sum]
      have hpas : ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((j + 1 : ℕ) : ℤ) ^ n =
            ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j : ℤ) ^ n -
              ∑ j ∈ Finset.range (k + 2),
                (-1 : ℤ) ^ j * ((k + 1).choose j : ℤ) * (j : ℤ) ^ n := by
        rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ j * ((k + 1).choose j : ℤ) * (j : ℤ) ^ n)]
        have h0 := Finset.sum_range_succ'
          (fun j => (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j : ℤ) ^ n) (k + 1)
        have hlast := Finset.sum_range_succ
          (fun j => (-1 : ℤ) ^ j * (k.choose j : ℤ) * (j : ℤ) ^ n) (k + 1)
        rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlast
        have hsp : ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) ^ n =
            -(∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ j * (k.choose j : ℤ) * ((j + 1 : ℕ) : ℤ) ^ n) +
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (j + 1) * (k.choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) ^ n := by
          simp only [Nat.choose_succ_succ, Nat.cast_add]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ (-1 : ℤ)]; ring
        rw [hsp, Nat.choose_zero_right] at *
        linarith
      rw [hpas, ih k, ih (k + 1), Nat.factorial_succ, pow_succ (-1 : ℤ) k]
      push_cast; ring

private lemma alt_binom_poly_vanish {R : Type*} [CommRing R] {k m : ℕ} (hmk : m < k) (x : R) :
    ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * ((j : R) + x) ^ m = 0 := by
  have hexp : ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * ((j : R) + x) ^ m =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : R) * x ^ (m - i) *
        (∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * (j : R) ^ i) := by
    calc ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * ((j : R) + x) ^ m
        = ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (m + 1),
            (m.choose i : R) * x ^ (m - i) * ((-1 : R) ^ j * (k.choose j : R) * (j : R) ^ i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  rw [hexp]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : i < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hmk
  have hz : ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * (k.choose j : R) * (j : R) ^ i = 0 := by
    have h := congrArg (Int.cast : ℤ → R) (alt_binom_stirling k i)
    rw [Nat.stirlingSecond_eq_zero_of_lt hik] at h
    simpa using h
  rw [hz, mul_zero]

private lemma eulerSecant_eq_bala_sum (n : ℕ) :
    (eulerSecant n : ℚ) =
      ∑ k ∈ Finset.range (n + 1), balaRatWeight k *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ n := by
  -- Verify the recurrence for the Bala sum B(n) via 2 d_{k+2} - 2 d_{k+1} + d_k = 0
  let F : ℕ → ℕ → ℚ := fun m k =>
    ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ m
  have hF_van : ∀ m k : ℕ, m < k → F m k = 0 := fun m k hmk => by
    simpa [F] using alt_binom_poly_vanish hmk (0 : ℚ)
  -- Pascal shift: ∑_{r=0}^m C(m, r) F r k = F m k - F m (k + 1)
  have hF_shift1 : ∀ m k : ℕ,
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * ((j : ℚ) + 1) ^ m =
        F m k - F m (k + 1) := fun m k => by
    have h1 := Finset.sum_range_succ'
      (fun j => (-1 : ℚ) ^ j * ((k + 1).choose j : ℚ) * (j : ℚ) ^ m) (k + 1)
    have h0 := Finset.sum_range_succ'
      (fun j => (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ m) (k + 1)
    have hlast := Finset.sum_range_succ
      (fun j => (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ m) (k + 1)
    rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlast
    have hsp : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) ^ m =
        -(∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ j * (k.choose j : ℚ) * ((j : ℚ) + 1) ^ m) +
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ (j + 1) * (k.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) ^ m := by
      simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ (-1 : ℚ)]; ring
    simp only [F, Nat.choose_zero_right] at h1 h0 hlast ⊢
    linarith
  have hF_shift2 : ∀ m k : ℕ,
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * ((j : ℚ) + 2) ^ m =
        F m k - 2 * F m (k + 1) + F m (k + 2) := fun m k => by
    have hA : ∀ a : ℕ,
        ∑ j ∈ Finset.range (a + 1), (-1 : ℚ) ^ j * (a.choose j : ℚ) * ((j : ℚ) + 2) ^ m =
          (∑ j ∈ Finset.range (a + 1), (-1 : ℚ) ^ j * (a.choose j : ℚ) * ((j : ℚ) + 1) ^ m) -
          (∑ j ∈ Finset.range (a + 2),
            (-1 : ℚ) ^ j * ((a + 1).choose j : ℚ) * ((j : ℚ) + 1) ^ m) := fun a => by
      have h1 := Finset.sum_range_succ'
        (fun j => (-1 : ℚ) ^ j * ((a + 1).choose j : ℚ) * ((j : ℚ) + 1) ^ m) (a + 1)
      have h0 := Finset.sum_range_succ'
        (fun j => (-1 : ℚ) ^ j * (a.choose j : ℚ) * ((j : ℚ) + 1) ^ m) (a + 1)
      have hlast := Finset.sum_range_succ
        (fun j => (-1 : ℚ) ^ j * (a.choose j : ℚ) * ((j : ℚ) + 1) ^ m) (a + 1)
      rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlast
      have hsp : ∑ j ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (j + 1) * ((a + 1).choose (j + 1) : ℚ) * (((j + 1 : ℕ) : ℚ) + 1) ^ m =
          -(∑ j ∈ Finset.range (a + 1),
            (-1 : ℚ) ^ j * (a.choose j : ℚ) * ((j : ℚ) + 2) ^ m) +
          ∑ j ∈ Finset.range (a + 1),
            (-1 : ℚ) ^ (j + 1) * (a.choose (j + 1) : ℚ) * (((j + 1 : ℕ) : ℚ) + 1) ^ m := by
        simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          rw [pow_succ (-1 : ℚ), show (j : ℚ) + 1 + 1 = (j : ℚ) + 2 by ring]; ring
      simp only [Nat.choose_zero_right] at h1 h0 hlast
      linarith
    rw [hA k, hF_shift1 m k, hF_shift1 m (k + 1)]; ring
  -- Fundamental identity: B(m) + ∑_{r=0}^m C(m, r) 2^(m - r) B(r) = 2
  let B : ℕ → ℚ := fun m => ∑ k ∈ Finset.range (m + 1), balaRatWeight k * F m k
  have hB_eq : ∀ m : ℕ,
      B m + ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * B r =
        2 * (1 : ℚ) ^ m := by
    intro m
    have hsum2 : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * B r =
        ∑ k ∈ Finset.range (m + 1), balaRatWeight k *
          (F m k - 2 * F m (k + 1) + F m (k + 2)) := by
      have hext : ∀ r ∈ Finset.range (m + 1),
          (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * B r =
            ∑ k ∈ Finset.range (m + 1),
              balaRatWeight k * ((m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * F r k) := by
        intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hBr : B r = ∑ k ∈ Finset.range (m + 1), balaRatWeight k * F r k := by
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrm)) fun k _ hkr => ?_
          have hrk : r < k := by simp only [Finset.mem_range] at hkr; omega
          rw [hF_van r k hrk, mul_zero]
        rw [hBr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl hext, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← hF_shift2 m k]
      congr 1
      calc ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * F r k
          = ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) *
              ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * (j : ℚ) ^ r * (2 : ℚ) ^ (m - r) := by
            simp only [F, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun r _ => by ring
        _ = _ := Finset.sum_congr rfl fun j _ => by
            congr 1; rw [add_pow]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsum2]
    change ∑ k ∈ Finset.range (m + 1), balaRatWeight k * F m k + _ = _
    rw [← Finset.sum_add_distrib]
    -- Telescope ∑_{k=0}^m d_k (2 F m k - 2 F m (k+1) + F m (k+2)) to boundary terms
    have htel : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1),
          (balaRatWeight k * F m k + balaRatWeight k * (F m k - 2 * F m (k + 1) + F m (k + 2))) =
        2 * F m 0 - 2 * F m 1 -
          2 * balaRatWeight (N + 1) * F m (N + 1) +
          balaRatWeight N * F m (N + 2) := by
      intro N
      induction N with
      | zero =>
        have hd0 : balaRatWeight 0 = 1 := by norm_num [balaRatWeight]
        have hd1 : balaRatWeight 1 = 0 := by norm_num [balaRatWeight]
        simp only [Finset.range_one, Finset.sum_singleton, zero_add, hd0, hd1]
        ring
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hrec := balaRatWeight_rec N
        linear_combination F m (N + 2) * hrec
    rw [htel m, hF_van m (m + 1) (by omega), hF_van m (m + 2) (by omega)]
    have hF01 : F m 0 - F m 1 = 1 := by
      have hs := hF_shift1 m 0
      simpa [F] using hs.symm
    rw [one_pow]; linarith
  -- Also (eulerSecant m : ℚ) satisfies the EXACT same triangular linear equation!
  have hE_eq : ∀ m : ℕ,
      (eulerSecant m : ℚ) +
        ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * (eulerSecant r : ℚ) =
        2 * (1 : ℚ) ^ m := fun m => by
    have hd := swissKnife_diff_eq m (1 : ℚ)
    simp only [sub_self] at hd
    have hzero : ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) * (eulerSecant k : ℚ) * (0 : ℚ) ^ (m - k) = (eulerSecant m : ℚ) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k hk hne
        have hkm : k < m := by simp only [Finset.mem_range] at hk; omega
        rw [zero_pow (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
    rw [hzero, show (1 : ℚ) + 1 = 2 by norm_num] at hd
    have hcomm : ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) * (eulerSecant k : ℚ) * (2 : ℚ) ^ (m - k) =
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * (eulerSecant r : ℚ) :=
      Finset.sum_congr rfl fun r _ => by ring
    linarith
  -- Conclude (eulerSecant n : ℚ) = B n by strong induction on n!
  change (eulerSecant n : ℚ) = B n
  induction n using Nat.strong_induction_on with
  | h m ih =>
    have h1 := hE_eq m
    have h2 := hB_eq m
    rw [Finset.sum_range_succ] at h1 h2
    have hprev : ∑ r ∈ Finset.range m, (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * (eulerSecant r : ℚ) =
        ∑ r ∈ Finset.range m, (m.choose r : ℚ) * (2 : ℚ) ^ (m - r) * B r :=
      Finset.sum_congr rfl fun r hr => by rw [ih r (Finset.mem_range.mp hr)]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] at h1 h2
    linarith

private lemma swissKnifeRatEval_eq_bala (n : ℕ) (x : ℚ) :
    swissKnifeRatEval n x =
      ∑ k ∈ Finset.range (n + 1), balaRatWeight k *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * ((j : ℚ) + x) ^ n := by
  rw [swissKnifeRatEval_eq]
  calc ∑ r ∈ Finset.range (n + 1), (n.choose r : ℚ) * (eulerSecant r : ℚ) * x ^ (n - r)
      = ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          balaRatWeight k * ((n.choose r : ℚ) * x ^ (n - r) *
            ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ r) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [eulerSecant_eq_bala_sum r]
        have hext : (∑ k ∈ Finset.range (r + 1), balaRatWeight k *
              ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ r) =
            ∑ k ∈ Finset.range (n + 1), balaRatWeight k *
              ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ r := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkr => ?_
          have hrk : r < k := by simp only [Finset.mem_range] at hkr; omega
          have hv := alt_binom_poly_vanish hrk (0 : ℚ)
          simp only [add_zero] at hv
          rw [hv, mul_zero]
        rw [hext, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        calc ∑ r ∈ Finset.range (n + 1), (n.choose r : ℚ) * x ^ (n - r) *
              ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) * (j : ℚ) ^ r
            = ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ j * (k.choose j : ℚ) *
                ∑ r ∈ Finset.range (n + 1),
                  (n.choose r : ℚ) * (j : ℚ) ^ r * x ^ (n - r) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun r _ => by ring
          _ = _ := Finset.sum_congr rfl fun j _ => by
                congr 1; rw [add_pow]; exact Finset.sum_congr rfl fun r _ => by ring

private lemma swissKnifePoly_eq_bala_poly (n : ℕ) :
    swissKnifePoly n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (balaWeight k) *
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((-1 : ℝ) ^ j * (k.choose j : ℝ)) *
            (Polynomial.C (j : ℝ) + Polynomial.X) ^ n := by
  have heval : ∀ x : ℝ, (swissKnifePoly n).eval x =
      ∑ k ∈ Finset.range (n + 1), balaWeight k *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((j : ℝ) + x) ^ n := by
    intro x
    rw [swissKnifePoly_eval]
    simp only [balaWeight_eq_rat]
    calc ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (eulerSecant r : ℝ) * x ^ (n - r)
        = ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (balaRatWeight k : ℝ) * ((n.choose r : ℝ) * x ^ (n - r) *
              ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (j : ℝ) ^ r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hEr : (eulerSecant r : ℝ) =
              ∑ k ∈ Finset.range (r + 1), (balaRatWeight k : ℝ) *
                ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (j : ℝ) ^ r := by
            have hq := congrArg (Rat.cast : ℚ → ℝ) (eulerSecant_eq_bala_sum r)
            simpa using hq
          have hext : (eulerSecant r : ℝ) =
              ∑ k ∈ Finset.range (n + 1), (balaRatWeight k : ℝ) *
                ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (j : ℝ) ^ r := by
            rw [hEr]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkr => ?_
            have hrk : r < k := by simp only [Finset.mem_range] at hkr; omega
            have hv := alt_binom_poly_vanish hrk (0 : ℝ)
            simp only [add_zero] at hv
            rw [hv, mul_zero]
          rw [hext, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          calc ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * x ^ (n - r) *
                ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (j : ℝ) ^ r
              = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) *
                  ∑ r ∈ Finset.range (n + 1),
                    (n.choose r : ℝ) * (j : ℝ) ^ r * x ^ (n - r) := by
                simp only [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun r _ => by ring
            _ = _ := Finset.sum_congr rfl fun j _ => by
                  congr 1; rw [add_pow]; exact Finset.sum_congr rfl fun r _ => by ring
  refine Polynomial.funext fun x => ?_
  simpa [Polynomial.eval_finsetSum] using heval x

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
  refine ⟨fun n x => ?_, swissKnifePoly_eq_bala_poly⟩
  have h := congrArg (Polynomial.eval x) (swissKnifePoly_eq_bala_poly n)
  simpa [balaWeight, Polynomial.eval_finsetSum] using h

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
  have hst : ∀ n : ℕ, (eulerSecant n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (k.factorial : ℝ) * (Nat.stirlingSecond n k : ℝ) * balaWeight k := by
    intro n
    have hq := congrArg (Rat.cast : ℚ → ℝ) (eulerSecant_eq_bala_sum n)
    simp only [Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast, ← balaWeight_eq_rat] at hq
    rw [hq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs := congrArg (Int.cast : ℤ → ℝ) (alt_binom_stirling k n)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at hs
    rw [hs]; ring
  refine ⟨hst, fun n x => ?_, fun n x => ?_⟩
  · rw [swissKnifePoly_eval]
    refine Finset.sum_congr rfl fun r _ => by rw [hst r]; ring
  · -- Summation by parts using cL 0 = d_0 and cL (k + 1) - cL k = d_{k+1}
    let G : ℕ → ℝ := fun k =>
      ∑ v ∈ Finset.range (k + 1), (-1 : ℝ) ^ v * (k.choose v : ℝ) * ((v : ℝ) + x) ^ n
    have hG_shift : ∀ k : ℕ,
        ∑ v ∈ Finset.range (k + 1), (-1 : ℝ) ^ v * (k.choose v : ℝ) * (x + (v : ℝ) + 1) ^ n =
          G k - G (k + 1) := fun k => by
      have h1 := Finset.sum_range_succ'
        (fun v => (-1 : ℝ) ^ v * ((k + 1).choose v : ℝ) * ((v : ℝ) + x) ^ n) (k + 1)
      have h0 := Finset.sum_range_succ'
        (fun v => (-1 : ℝ) ^ v * (k.choose v : ℝ) * ((v : ℝ) + x) ^ n) (k + 1)
      have hlast := Finset.sum_range_succ
        (fun v => (-1 : ℝ) ^ v * (k.choose v : ℝ) * ((v : ℝ) + x) ^ n) (k + 1)
      rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hlast
      have hsp : ∑ v ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (v + 1) * ((k + 1).choose (v + 1) : ℝ) * (((v + 1 : ℕ) : ℝ) + x) ^ n =
          -(∑ v ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ v * (k.choose v : ℝ) * (x + (v : ℝ) + 1) ^ n) +
          ∑ v ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (v + 1) * (k.choose (v + 1) : ℝ) * (((v + 1 : ℕ) : ℝ) + x) ^ n := by
        simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          rw [pow_succ (-1 : ℝ), show (v : ℝ) + 1 + x = x + (v : ℝ) + 1 by ring]; ring
      simp only [G, Nat.choose_zero_right] at h1 h0 hlast ⊢
      linarith
    let cL : ℕ → ℚ := fun k =>
      if (k + 1) % 4 = 0 then 0 else (-1 : ℚ) ^ ((k + 1) / 4) / (2 : ℚ) ^ (k / 2)
    have hcL_diff : cL 0 = balaRatWeight 0 ∧
        ∀ k : ℕ, cL (k + 1) - cL k = balaRatWeight (k + 1) := by
      refine ⟨by norm_num [cL, balaRatWeight], fun k => ?_⟩
      simp only [cL, balaRatWeight]
      set q := k / 4; set r := k % 4
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr with h | h | h | h
      · simp [show k / 2 = 2 * q by omega, show (k + 1) / 2 = 2 * q by omega,
          show (k + 1) / 4 = q by omega, show (k + 1 + 1) / 4 = q by omega,
          show (k + 1) % 4 = 1 by omega, show (k + 1 + 1) % 4 = 2 by omega]
      · simp only [show k / 2 = 2 * q by omega, show (k + 1) / 2 = 2 * q + 1 by omega,
          show (k + 1) / 4 = q by omega, show (k + 1 + 1) / 4 = q by omega,
          show (k + 1) % 4 = 2 by omega, show (k + 1 + 1) % 4 = 3 by omega,
          ↓reduceIte, show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, show ¬(3 = 0) by omega]
        rw [pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]; field_simp; ring
      · simp only [show k / 2 = 2 * q + 1 by omega, show (k + 1) / 4 = q by omega,
          show (k + 1) % 4 = 3 by omega, show (k + 1 + 1) % 4 = 0 by omega,
          ↓reduceIte, show ¬(3 = 0) by omega, show ¬(3 = 1) by omega]
        rw [pow_succ (-1 : ℚ)]; ring
      · simp [show (k + 1) / 4 = q + 1 by omega, show (k + 1) / 2 = 2 * q + 2 by omega,
          show (k + 1 + 1) / 4 = q + 1 by omega, show (k + 1) % 4 = 0 by omega,
          show (k + 1 + 1) % 4 = 1 by omega]
    have htel : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + 1), (cL k : ℝ) * (G k - G (k + 1)) =
          (∑ k ∈ Finset.range (N + 1), (balaRatWeight k : ℝ) * G k) - (cL N : ℝ) * G (N + 1) := by
      intro N
      induction N with
      | zero => simp [hcL_diff.1]; ring
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N + 1)]
        have hd : (cL (N + 1) : ℝ) - (cL N : ℝ) = (balaRatWeight (N + 1) : ℝ) := by
          exact_mod_cast hcL_diff.2 N
        linear_combination G (N + 1) * hd
    have hcast : ∀ k : ℕ,
        (if (k + 1) % 4 = 0 then (0 : ℝ) else (-1 : ℝ) ^ ((k + 1) / 4) / (2 : ℝ) ^ (k / 2)) =
          (cL k : ℝ) := fun k => by
      simp only [cL]; split_ifs <;> simp
    simp_rw [hcast, hG_shift]
    rw [htel n, show G (n + 1) = 0 from alt_binom_poly_vanish (Nat.lt_succ_self n) x,
      mul_zero, sub_zero, (swissKnife_bala_double_sum).1 n x]
    refine Finset.sum_congr rfl fun k _ => by
      rw [← balaWeight_eq_rat]; rfl

private lemma balaLinearRecip_mul (k : ℕ) :
    (1 - PowerSeries.C (Polynomial.C (k : ℝ) + Polynomial.X) * PowerSeries.X) *
      balaLinearRecip k = 1 := by
  refine PowerSeries.mul_invOfUnit _ 1 ?_
  simp

private lemma balaLinearRecip_coeff (k m : ℕ) :
    PowerSeries.coeff m (balaLinearRecip k) = (Polynomial.C (k : ℝ) + Polynomial.X) ^ m := by
  induction m with
  | zero =>
    have h := congrArg (PowerSeries.constantCoeff) (balaLinearRecip_mul k)
    simpa using h
  | succ m ih =>
    have h := congrArg (PowerSeries.coeff (m + 1)) (balaLinearRecip_mul k)
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), sub_mul, one_mul, map_sub,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih, sub_eq_zero,
      ← pow_succ'] at h
    exact h

private lemma balaInnerOgf_coeff (n m : ℕ) :
    PowerSeries.coeff m (balaInnerOgf n) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ)) *
          (Polynomial.C (k : ℝ) + Polynomial.X) ^ m := by
  unfold balaInnerOgf
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => by
    rw [PowerSeries.coeff_C_mul, balaLinearRecip_coeff]

private lemma euler_pochhammer_partial_frac {R : Type*} [CommRing R] (n : ℕ) (a t : R) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * (n.choose k : R) *
        (∏ j ∈ (Finset.range (n + 1)).erase k, (1 - (a + (j : R)) * t)) =
      (n.factorial : R) * (-t) ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    let P : ℕ → R := fun k =>
      ∏ j ∈ (Finset.range (n + 2)).erase k, (1 - (a + (j : R)) * t)
    let Q0 : ℕ → R := fun k =>
      ∏ j ∈ (Finset.range (n + 1)).erase k, (1 - (a + (j : R)) * t)
    let Q1 : ℕ → R := fun k =>
      ∏ j ∈ (Finset.range (n + 1)).erase k, (1 - (a + 1 + (j : R)) * t)
    have hP0 : ∀ k ∈ Finset.range (n + 1), P k = (1 - (a + ((n + 1 : ℕ) : R)) * t) * Q0 k := by
      intro k hk
      have hne : n + 1 ≠ k := by simp only [Finset.mem_range] at hk; omega
      have her : (Finset.range (n + 2)).erase k =
          insert (n + 1) ((Finset.range (n + 1)).erase k) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
      have hnm : n + 1 ∉ (Finset.range (n + 1)).erase k := by simp
      simp only [P, Q0, her, Finset.prod_insert hnm]
    have hP1 : ∀ k ∈ Finset.range (n + 1), P (k + 1) = (1 - a * t) * Q1 k := by
      intro k _
      have her : (Finset.range (n + 2)).erase (k + 1) =
          insert 0 (((Finset.range (n + 1)).erase k).image Nat.succ) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          cases j with
          | zero => exact Or.inl rfl
          | succ j => exact Or.inr ⟨j, ⟨by omega, by omega⟩, rfl⟩
        · rintro (rfl | ⟨i, ⟨h1, h2⟩, rfl⟩) <;> omega
      have hnm : (0 : ℕ) ∉ ((Finset.range (n + 1)).erase k).image Nat.succ := by simp
      simp only [P, Q1, her, Finset.prod_insert hnm, Nat.cast_zero, add_zero]
      rw [Finset.prod_image (fun _ _ _ _ h => Nat.succ.inj h)]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by push_cast; ring
    change ∑ k ∈ Finset.range (n + 2), (-1 : R) ^ k * ((n + 1).choose k : R) * P k = _
    have hsplit : ∑ k ∈ Finset.range (n + 2), (-1 : R) ^ k * ((n + 1).choose k : R) * P k =
        (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P k) -
        (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P (k + 1)) := by
      rw [Finset.sum_range_succ' (fun k => (-1 : R) ^ k * ((n + 1).choose k : R) * P k)]
      have h0 := Finset.sum_range_succ' (fun k => (-1 : R) ^ k * (n.choose k : R) * P k) (n + 1)
      have hl := Finset.sum_range_succ (fun k => (-1 : R) ^ k * (n.choose k : R) * P k) (n + 1)
      rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hl
      have hsp : ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ (k + 1) * ((n + 1).choose (k + 1) : R) * P (k + 1) =
          (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * (n.choose (k + 1) : R) * P (k + 1)) -
          (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P (k + 1)) := by
        simp only [Nat.choose_succ_succ, Nat.cast_add, sub_eq_add_neg, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ (-1 : R)]; ring
      rw [hsp]
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul] at h0 hl ⊢
      rw [h0] at hl
      linear_combination hl
    rw [hsplit]
    have hs0 : ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P k =
        (1 - (a + ((n + 1 : ℕ) : R)) * t) * ((n.factorial : R) * (-t) ^ n) := by
      calc _ = ∑ k ∈ Finset.range (n + 1),
            (1 - (a + ((n + 1 : ℕ) : R)) * t) * ((-1 : R) ^ k * (n.choose k : R) * Q0 k) :=
            Finset.sum_congr rfl fun k hk => by rw [hP0 k hk]; ring
        _ = _ := by rw [← Finset.mul_sum, ih a]
    have hs1 : ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P (k + 1) =
        (1 - a * t) * ((n.factorial : R) * (-t) ^ n) := by
      calc _ = ∑ k ∈ Finset.range (n + 1),
            (1 - a * t) * ((-1 : R) ^ k * (n.choose k : R) * Q1 k) :=
            Finset.sum_congr rfl fun k hk => by rw [hP1 k hk]; ring
        _ = _ := by rw [← Finset.mul_sum, ih (a + 1)]
    rw [hs0, hs1, Nat.factorial_succ, pow_succ]
    push_cast; ring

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
  refine ⟨fun n => ?_, fun n m hmn => ?_, fun n => ?_⟩
  · unfold balaInnerOgf
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (∏ j ∈ Finset.range (n + 1),
          (1 - PowerSeries.C (Polynomial.C (j : ℝ) + Polynomial.X) * PowerSeries.X)) *
          (PowerSeries.C (Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ))) * balaLinearRecip k) =
        (-1 : PowerSeries (Polynomial ℝ)) ^ k * (n.choose k : PowerSeries (Polynomial ℝ)) *
          ∏ j ∈ (Finset.range (n + 1)).erase k,
            (1 - (PowerSeries.C Polynomial.X + (j : PowerSeries (Polynomial ℝ))) *
              PowerSeries.X) := by
      intro k hk
      rw [← Finset.mul_prod_erase _ _ hk]
      have hcomm :
          (1 - PowerSeries.C (Polynomial.C (k : ℝ) + Polynomial.X) * PowerSeries.X) *
            (∏ j ∈ (Finset.range (n + 1)).erase k,
              (1 - PowerSeries.C (Polynomial.C (j : ℝ) + Polynomial.X) * PowerSeries.X)) *
            (PowerSeries.C (Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ))) * balaLinearRecip k) =
          PowerSeries.C (Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ))) *
            ((1 - PowerSeries.C (Polynomial.C (k : ℝ) + Polynomial.X) * PowerSeries.X) *
              balaLinearRecip k) *
            (∏ j ∈ (Finset.range (n + 1)).erase k,
              (1 - PowerSeries.C (Polynomial.C (j : ℝ) + Polynomial.X) * PowerSeries.X)) := by
        ring
      rw [hcomm, balaLinearRecip_mul, mul_one]
      have hc : PowerSeries.C (Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ))) =
          (-1 : PowerSeries (Polynomial ℝ)) ^ k * (n.choose k : PowerSeries (Polynomial ℝ)) := by
        simp
      rw [hc]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by simp [add_comm]
    rw [Finset.sum_congr rfl hterm,
      euler_pochhammer_partial_frac n (PowerSeries.C Polynomial.X) PowerSeries.X]
    rw [show (-PowerSeries.X : PowerSeries (Polynomial ℝ)) =
      (-1 : PowerSeries (Polynomial ℝ)) * PowerSeries.X by ring, mul_pow]
    simp [mul_assoc]
  · rw [balaInnerOgf_coeff]
    have hv := alt_binom_poly_vanish hmn (Polynomial.X : Polynomial ℝ)
    simpa using hv
  · rw [balaInnerOgf_coeff]
    refine Polynomial.funext fun x => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hexp : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((k : ℝ) + x) ^ n =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * x ^ (n - i) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ) ^ i := by
      calc _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * x ^ (n - i) *
              ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ) ^ i) :=
            Finset.sum_congr rfl fun k _ => by
              rw [add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    rw [hexp, Finset.sum_eq_single n]
    · have hs := congrArg (Int.cast : ℤ → ℝ) (alt_binom_stirling n n)
      rw [Nat.stirlingSecond_self] at hs
      simpa using hs
    · intro i hi hne
      have hin : i < n := by simp only [Finset.mem_range] at hi; omega
      have hv := alt_binom_poly_vanish hin (0 : ℝ)
      simp only [add_zero] at hv
      rw [hv, mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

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
  have hcoeff : ∀ m N : ℕ, m ≤ N →
      PowerSeries.coeff m (∑ n ∈ Finset.range (N + 1), balaOgfTerm n) =
        PowerSeries.coeff m swissKnifeOgf := by
    intro m N hmN
    simp only [swissKnifeOgf, PowerSeries.coeff_mk, map_sum, balaOgfTerm, PowerSeries.coeff_C_mul]
    have htrunc : ∑ n ∈ Finset.range (N + 1),
        Polynomial.C (balaWeight n) * PowerSeries.coeff m (balaInnerOgf n) =
        ∑ n ∈ Finset.range (m + 1),
          Polynomial.C (balaWeight n) * PowerSeries.coeff m (balaInnerOgf n) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnm => ?_
      have hlt : m < n := by simp only [Finset.mem_range] at hnm; omega
      rw [(balaInnerOgf_pochhammer_and_valuation).2.1 n m hlt, mul_zero]
    rw [htrunc, swissKnifePoly_eq_bala_poly m]
    refine Finset.sum_congr rfl fun n _ => by rw [balaInnerOgf_coeff]
  refine ⟨hcoeff, fun N => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, hcoeff m N (by omega), sub_self]

/-! ### Section 3. Global Meromorphic Borel Resummation, Half-Pole Cancellation, Poincare
Asymptotics, and Stokes Discontinuity -/

private noncomputable def pochSum (a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((k : ℝ) + a)

private noncomputable def pochSeries (a : ℝ) : ℝ :=
  ∑' n : ℕ, balaWeight n * pochSum a n

private lemma pochSum_eq_factorial_div {a : ℝ} (n : ℕ)
    (ha : ∀ k ∈ Finset.range (n + 1), (k : ℝ) + a ≠ 0) :
    pochSum a n = (n.factorial : ℝ) / ∏ k ∈ Finset.range (n + 1), ((k : ℝ) + a) := by
  have hprod : (∏ k ∈ Finset.range (n + 1), ((k : ℝ) + a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr ha
  rw [eq_div_iff hprod, pochSum, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((k : ℝ) + a) *
        (∏ j ∈ Finset.range (n + 1), ((j : ℝ) + a)) =
      (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        ∏ j ∈ (Finset.range (n + 1)).erase k, (1 - (a - 1 + (j : ℝ)) * (-1)) := by
    intro k hk
    rw [← Finset.mul_prod_erase _ _ hk]
    have hkne : (k : ℝ) + a ≠ 0 := ha k hk
    have hmul : (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((k : ℝ) + a) *
        (((k : ℝ) + a) * ∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) + a)) =
        (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          ∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) + a) := by
      field_simp
    rw [hmul]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hterm, euler_pochhammer_partial_frac n (a - 1) (-1)]
  simp

private lemma pochSum_sub_shift {a : ℝ} (ha : ∀ k : ℕ, (k : ℝ) + a ≠ 0) (n : ℕ) :
    pochSum a n - pochSum (a + 1) n = pochSum a (n + 1) := by
  have ha1 : ∀ k ∈ Finset.range (n + 1), (k : ℝ) + (a + 1) ≠ 0 := fun k _ h0 =>
    ha (k + 1) (by push_cast; linarith)
  rw [pochSum_eq_factorial_div n (fun k _ => ha k), pochSum_eq_factorial_div n ha1,
    pochSum_eq_factorial_div (n + 1) (fun k _ => ha k)]
  set P := ∏ k ∈ Finset.range (n + 1), ((k : ℝ) + a)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => ha k
  have ha0 : a ≠ 0 := by simpa using ha 0
  have han1 : ((n + 1 : ℕ) : ℝ) + a ≠ 0 := ha (n + 1)
  have hprod_succ : (∏ k ∈ Finset.range (n + 2), ((k : ℝ) + a)) =
      P * (((n + 1 : ℕ) : ℝ) + a) := Finset.prod_range_succ _ (n + 1)
  have hprod_shift : a * (∏ k ∈ Finset.range (n + 1), ((k : ℝ) + (a + 1))) =
      P * (((n + 1 : ℕ) : ℝ) + a) := by
    have h := Finset.prod_range_succ' (fun k : ℕ => (k : ℝ) + a) (n + 1)
    rw [hprod_succ] at h
    simp only [Nat.cast_zero, zero_add] at h
    rw [h, mul_comm]
    exact congrArg (· * a) (Finset.prod_congr rfl fun k _ => by push_cast; ring)
  have hQ : (∏ k ∈ Finset.range (n + 1), ((k : ℝ) + (a + 1))) =
      P * (((n + 1 : ℕ) : ℝ) + a) / a := by
    rw [eq_div_iff ha0]; linarith
  rw [hprod_succ, hQ, Nat.factorial_succ, Nat.cast_mul]
  push_cast at han1 ⊢
  field_simp
  ring

private lemma pochSum_add_shift_two {a : ℝ} (ha : ∀ k : ℕ, (k : ℝ) + a ≠ 0) (n : ℕ) :
    pochSum a n + pochSum (a + 2) n =
      2 * pochSum a n - 2 * pochSum a (n + 1) + pochSum a (n + 2) := by
  have ha1 : ∀ k : ℕ, (k : ℝ) + (a + 1) ≠ 0 := fun k h0 =>
    ha (k + 1) (by push_cast; linarith)
  have h1 := pochSum_sub_shift ha n
  have h2 := pochSum_sub_shift ha (n + 1)
  have h3 := pochSum_sub_shift ha1 n
  rw [show a + 1 + 1 = a + 2 by ring] at h3
  linarith

private lemma pochSum_poly_bound {a : ℝ} (ha : ∀ k : ℕ, (k : ℝ) + a ≠ 0) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧
      ∀ n : ℕ, |pochSum a n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ K := by
  obtain ⟨K, hK⟩ := exists_nat_ge (1 - a)
  have hKa : 1 ≤ (K : ℝ) + a := by linarith
  let PK : ℝ := ∏ k ∈ Finset.range K, |(k : ℝ) + a|
  have hPK : 0 < PK := Finset.prod_pos fun k _ => abs_pos.mpr (ha k)
  let M : ℝ := PK⁻¹ + ∑ m ∈ Finset.range K, |pochSum a m|
  have hM : 0 < M :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hPK) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨M, K, hM, fun n => ?_⟩
  have hpow1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ K :=
    one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
  by_cases hnK : n < K
  · have hle : |pochSum a n| ≤ M := by
      have hsub : |pochSum a n| ≤ ∑ m ∈ Finset.range K, |pochSum a m| :=
        Finset.single_le_sum (f := fun m => |pochSum a m|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hnK)
      have hPKi : 0 < PK⁻¹ := inv_pos.mpr hPK
      linarith
    exact hle.trans (le_mul_of_one_le_right hM.le hpow1)
  · have hKn : K ≤ n := le_of_not_gt hnK
    rw [pochSum_eq_factorial_div n (fun k _ => ha k), abs_div,
      abs_of_nonneg (Nat.cast_nonneg n.factorial), Finset.abs_prod]
    have hsplit : (∏ k ∈ Finset.range (n + 1), |(k : ℝ) + a|) =
        PK * ∏ j ∈ Finset.range (n + 1 - K), |((K + j : ℕ) : ℝ) + a| := by
      have heq : n + 1 = K + (n + 1 - K) := by omega
      conv_lhs => rw [heq, Finset.prod_range_add]
    have htail : (((n + 1 - K).factorial : ℕ) : ℝ) ≤
        ∏ j ∈ Finset.range (n + 1 - K), |((K + j : ℕ) : ℝ) + a| := by
      induction (n + 1 - K) with
      | zero =>
        simp
      | succ m ih =>
        rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul,
          mul_comm ((m + 1 : ℕ) : ℝ)]
        have hpos : ((m + 1 : ℕ) : ℝ) ≤ ((K + m : ℕ) : ℝ) + a := by push_cast; linarith
        refine mul_le_mul ih (hpos.trans (le_abs_self _)) (by positivity) ?_
        exact Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hfac_le : n.factorial ≤ (n + 1 - K).factorial * (n + 1) ^ K := by
      have hgen : ∀ j : ℕ, j ≤ n + 1 → (n + 1 - j).factorial * (n + 1) ^ j ≥ (n + 1).factorial := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := ih (by omega)
          have hstep : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
          rw [hstep, Nat.factorial_succ] at h1
          have hmul : (n + 1 - (j + 1) + 1) ≤ n + 1 := by omega
          calc (n + 1).factorial
              ≤ ((n + 1 - (j + 1) + 1) * (n + 1 - (j + 1)).factorial) * (n + 1) ^ j := h1
            _ ≤ ((n + 1) * (n + 1 - (j + 1)).factorial) * (n + 1) ^ j :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
            _ = (n + 1 - (j + 1)).factorial * (n + 1) ^ (j + 1) := by rw [pow_succ]; ring
      exact (Nat.factorial_le (Nat.le_succ n)).trans (hgen K (by omega))
    have hden_pos : 0 < PK * (((n + 1 - K).factorial : ℕ) : ℝ) :=
      mul_pos hPK (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hden_le : PK * (((n + 1 - K).factorial : ℕ) : ℝ) ≤
        ∏ k ∈ Finset.range (n + 1), |(k : ℝ) + a| := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left htail hPK.le
    calc (n.factorial : ℝ) / (∏ k ∈ Finset.range (n + 1), |(k : ℝ) + a|)
        ≤ (n.factorial : ℝ) / (PK * (((n + 1 - K).factorial : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
      _ ≤ ((((n + 1 - K).factorial : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ K) /
            (PK * (((n + 1 - K).factorial : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hfac_le) hden_pos.le
      _ = PK⁻¹ * ((n + 1 : ℕ) : ℝ) ^ K := by
          have hfne : (((n + 1 - K).factorial : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hpne : PK ≠ 0 := hPK.ne'
          field_simp
      _ ≤ M * ((n + 1 : ℕ) : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)

private lemma summable_poly_div_sqrt_two (K d : ℕ) :
    Summable fun n : ℕ => ((n + d + 1 : ℕ) : ℝ) ^ K * (1 / Real.sqrt 2) ^ n := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (196 : ℝ) < 100 * 2 := by norm_num
  have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_lt : 1 / Real.sqrt 2 < 4 / 5 := by
    rw [div_lt_div_iff₀ hs2 (by norm_num : (0 : ℝ) < 5)]
    linarith
  refine summable_of_ratio_norm_eventually_le (r := 4 / 5) (by norm_num) ?_
  have hrat : Filter.Tendsto
      (fun n : ℕ => (((n + 1 + d + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ)) ^ K * (1 / Real.sqrt 2))
      Filter.atTop (nhds (1 ^ K * (1 / Real.sqrt 2))) := by
    refine Filter.Tendsto.mul_const _ (Filter.Tendsto.pow ?_ K)
    have hrew : ∀ n : ℕ, ((n + 1 + d + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ) =
        1 + 1 / ((n + d + 1 : ℕ) : ℝ) := fun n => by
      have hne : ((n + d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
    simp_rw [hrew]
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat d))
  rw [one_pow, one_mul] at hrat
  filter_upwards [hrat.eventually (Iio_mem_nhds hinv_lt)] with n hn
  simp only [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < ((n + 1 + d + 1 : ℕ) : ℝ) ^ K *
      (1 / Real.sqrt 2) ^ (n + 1) by positivity),
    abs_of_pos (show (0 : ℝ) < ((n + d + 1 : ℕ) : ℝ) ^ K *
      (1 / Real.sqrt 2) ^ n by positivity)]
  have hpos : 0 < ((n + d + 1 : ℕ) : ℝ) ^ K * (1 / Real.sqrt 2) ^ n := by positivity
  rw [← div_le_iff₀ hpos]
  have hdiv : ((n + 1 + d + 1 : ℕ) : ℝ) ^ K * (1 / Real.sqrt 2) ^ (n + 1) /
      (((n + d + 1 : ℕ) : ℝ) ^ K * (1 / Real.sqrt 2) ^ n) =
      (((n + 1 + d + 1 : ℕ) : ℝ) / ((n + d + 1 : ℕ) : ℝ)) ^ K * (1 / Real.sqrt 2) := by
    rw [pow_succ (1 / Real.sqrt 2) n]
    have h2 : (1 / Real.sqrt 2) ^ n ≠ 0 := by positivity
    calc ((n + 1 + d + 1 : ℕ) : ℝ) ^ K * ((1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2)) /
          (((n + d + 1 : ℕ) : ℝ) ^ K * (1 / Real.sqrt 2) ^ n)
        = (((n + 1 + d + 1 : ℕ) : ℝ) ^ K / ((n + d + 1 : ℕ) : ℝ) ^ K) *
            ((1 / Real.sqrt 2) ^ n / (1 / Real.sqrt 2) ^ n) * (1 / Real.sqrt 2) := by ring
      _ = _ := by rw [div_self h2, mul_one, ← div_pow]
  rw [hdiv]
  exact hn.le

private lemma pochSeries_summable_shift {a : ℝ} (ha : ∀ k : ℕ, (k : ℝ) + a ≠ 0) (d : ℕ) :
    Summable fun n : ℕ => |balaWeight n * pochSum a (n + d)| := by
  obtain ⟨C, K, hC, hbd⟩ := pochSum_poly_bound ha
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    ((summable_poly_div_sqrt_two K d).mul_left (Real.sqrt 2 * C))
  rw [abs_mul]
  calc |balaWeight n| * |pochSum a (n + d)|
      ≤ (Real.sqrt 2 * (1 / Real.sqrt 2) ^ n) * (C * ((n + d + 1 : ℕ) : ℝ) ^ K) :=
        mul_le_mul (balaWeight_abs_le n) (hbd (n + d)) (abs_nonneg _) (by positivity)
    _ = Real.sqrt 2 * C * (((n + d + 1 : ℕ) : ℝ) ^ K * (1 / Real.sqrt 2) ^ n) := by ring

private lemma balaAnalyticTerm_eq_poch {x t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    balaAnalyticTerm x t n = -(1 / t) * (balaWeight n * pochSum (x - 1 / t) n) := by
  unfold balaAnalyticTerm pochSum
  have hsum : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) / (1 - ((k : ℝ) + x) * t)) =
      -(1 / t) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) / ((k : ℝ) + (x - 1 / t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hden : 1 - ((k : ℝ) + x) * t = -t * ((k : ℝ) + (x - 1 / t)) := by field_simp; ring
    rw [hden]
    by_cases hk : (k : ℝ) + (x - 1 / t) = 0
    · rw [hk]; simp
    · field_simp
  rw [hsum]; ring

private lemma nonpole_iff_poch {x t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    1 - ((k : ℝ) + x) * t ≠ 0 ↔ (k : ℝ) + (x - 1 / t) ≠ 0 := by
  have hden : 1 - ((k : ℝ) + x) * t = -t * ((k : ℝ) + (x - 1 / t)) := by field_simp; ring
  rw [hden, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨neg_ne_zero.mpr ht, h⟩⟩

private lemma balaResummation_eq_poch {x t : ℝ} (ht : t ≠ 0) :
    balaResummation x t = -(1 / t) * pochSeries (x - 1 / t) := by
  unfold balaResummation pochSeries
  simp_rw [balaAnalyticTerm_eq_poch ht]
  exact tsum_mul_left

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
  refine ⟨fun x t n hne => ?_, fun x t ht hne => ?_⟩
  · have hprod : (∏ k ∈ Finset.range (n + 1), (1 - ((k : ℝ) + x) * t)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne
    rw [eq_div_iff hprod, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) / (1 - ((k : ℝ) + x) * t) *
          (∏ j ∈ Finset.range (n + 1), (1 - ((j : ℝ) + x) * t)) =
        (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          ∏ j ∈ (Finset.range (n + 1)).erase k, (1 - (x + (j : ℝ)) * t) := by
      intro k hk
      rw [← Finset.mul_prod_erase _ _ hk]
      have hk0 : 1 - ((k : ℝ) + x) * t ≠ 0 := hne k hk
      have hm : (-1 : ℝ) ^ k * (n.choose k : ℝ) / (1 - ((k : ℝ) + x) * t) *
          ((1 - ((k : ℝ) + x) * t) *
            ∏ j ∈ (Finset.range (n + 1)).erase k, (1 - ((j : ℝ) + x) * t)) =
          (-1 : ℝ) ^ k * (n.choose k : ℝ) *
            ∏ j ∈ (Finset.range (n + 1)).erase k, (1 - ((j : ℝ) + x) * t) := by
        field_simp
      rw [hm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [add_comm]
    rw [Finset.sum_congr rfl hterm, euler_pochhammer_partial_frac n x t]
  · have ha : ∀ k : ℕ, (k : ℝ) + (x - 1 / t) ≠ 0 := fun k => (nonpole_iff_poch ht k).mp (hne k)
    have hs0 := pochSeries_summable_shift ha 0
    simp only [add_zero] at hs0
    have habs : Summable fun n : ℕ => |balaAnalyticTerm x t n| := by
      have h := hs0.mul_left |-(1 / t)|
      simpa only [balaAnalyticTerm_eq_poch ht, abs_mul] using h
    exact ⟨habs, habs.of_abs⟩

private lemma pochSeries_add_two {a : ℝ} (ha : ∀ k : ℕ, (k : ℝ) + a ≠ 0) :
    pochSeries a + pochSeries (a + 2) = 2 / (a + 1) := by
  have ha2 : ∀ k : ℕ, (k : ℝ) + (a + 2) ≠ 0 := fun k h0 =>
    ha (k + 2) (by push_cast; linarith)
  have hs0 : Summable fun n : ℕ => balaWeight n * pochSum a n := by
    have h := (pochSeries_summable_shift ha 0).of_abs; simpa using h
  have hs2 : Summable fun n : ℕ => balaWeight n * pochSum (a + 2) n := by
    have h := (pochSeries_summable_shift ha2 0).of_abs; simpa using h
  have htel : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1),
        (balaWeight n * pochSum a n + balaWeight n * pochSum (a + 2) n) =
      2 * pochSum a 0 - 2 * pochSum a 1 -
        2 * balaWeight (N + 1) * pochSum a (N + 1) +
        balaWeight N * pochSum a (N + 2) := by
    intro N
    induction N with
    | zero =>
      have hd0 : balaWeight 0 = 1 := by rw [balaWeight_eq_rat]; norm_num [balaRatWeight]
      have hd1 : balaWeight 1 = 0 := by rw [balaWeight_eq_rat]; norm_num [balaRatWeight]
      have h0 := pochSum_add_shift_two ha 0
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, hd0, hd1]
      linarith
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hsh := pochSum_add_shift_two ha (N + 1)
      have hrec := balaWeight_rec N
      linear_combination balaWeight (N + 1) * hsh + pochSum a (N + 2) * hrec
  have ht2 : Filter.Tendsto (fun N : ℕ => balaWeight N * pochSum a (N + 2))
      Filter.atTop (nhds 0) := (pochSeries_summable_shift ha 2).of_abs.tendsto_atTop_zero
  have ht1' : Filter.Tendsto (fun N : ℕ => balaWeight (N + 1) * pochSum a (N + 1))
      Filter.atTop (nhds 0) :=
    (hs0.tendsto_atTop_zero).comp (Filter.tendsto_add_atTop_nat 1)
  have hbnd : Filter.Tendsto
      (fun N : ℕ => -(2 * (balaWeight (N + 1) * pochSum a (N + 1))) +
        balaWeight N * pochSum a (N + 2)) Filter.atTop (nhds 0) := by
    simpa using (ht1'.const_mul 2).neg.add ht2
  have hlim1 : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        (balaWeight n * pochSum a n + balaWeight n * pochSum (a + 2) n))
      Filter.atTop (nhds (pochSeries a + pochSeries (a + 2))) :=
    (hs0.hasSum.add hs2.hasSum).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim2 : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        (balaWeight n * pochSum a n + balaWeight n * pochSum (a + 2) n))
      Filter.atTop (nhds (2 * pochSum a 0 - 2 * pochSum a 1)) := by
    have hadd := (tendsto_const_nhds (x := 2 * pochSum a 0 - 2 * pochSum a 1)).add hbnd
    rw [add_zero] at hadd
    exact hadd.congr fun N => by rw [htel]; ring
  rw [tendsto_nhds_unique hlim1 hlim2]
  have ha0 : a ≠ 0 := by simpa using ha 0
  have ha1 : a + 1 ≠ 0 := fun h0 => ha 1 (by push_cast; linarith)
  have hr0 : pochSum a 0 = 1 / a := by simp [pochSum]
  have hr1 : pochSum a 1 = 1 / (a * (a + 1)) := by
    rw [pochSum_eq_factorial_div 1 (fun k _ => ha k)]
    simp [Finset.prod_range_succ, add_comm]
  rw [hr0, hr1]
  field_simp
  ring

private lemma pochSum_eq_beta_integral {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ (a - 1) * (1 - s) ^ n = pochSum a n := by
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      s ^ (a - 1) * (1 - s) ^ n =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * s ^ (a - 1 + (k : ℝ)) := by
    filter_upwards with s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hexp : (1 - s) ^ n =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * s ^ k := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ => by rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Real.rpow_add hs.1, Real.rpow_natCast]; ring
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_finsetSum fun k _ =>
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _]
  unfold pochSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith)]
  have hpos : a - 1 + (k : ℝ) + 1 = (k : ℝ) + a := by ring
  rw [hpos, sub_zero]
  ring

private lemma pochSeries_eq_integral {a : ℝ} (ha : 0 < a) :
    pochSeries a = 2 * ∫ s in (0 : ℝ)..1, s ^ a / (1 + s ^ 2) := by
  have hne : ∀ k : ℕ, (k : ℝ) + a ≠ 0 := fun k => by positivity
  have hs0 : Summable fun n : ℕ => balaWeight n * pochSum a n := by
    have h := (pochSeries_summable_shift hne 0).of_abs; simpa using h
  have hd_abs : Summable fun n : ℕ => |balaWeight n| := by
    have hr : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) balaWeight_abs_le
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left (Real.sqrt 2))
  let B : ℝ := ∑' n : ℕ, |balaWeight n|
  let F : ℕ → ℝ → ℝ := fun N s =>
    s ^ (a - 1) * ∑ n ∈ Finset.range N, balaWeight n * (1 - s) ^ n
  have hF_int : ∀ N : ℕ, ∫ s in (0 : ℝ)..1, F N s =
      ∑ n ∈ Finset.range N, balaWeight n * pochSum a n := fun N => by
    have hrew : ∀ s : ℝ, F N s =
        ∑ n ∈ Finset.range N, balaWeight n * (s ^ (a - 1) * (1 - s) ^ n) := fun s => by
      simp only [F, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
    · refine Finset.sum_congr rfl fun n _ => by
        rw [intervalIntegral.integral_const_mul, pochSum_eq_beta_integral ha n]
    · have hcont : ContinuousOn (fun s : ℝ => (1 - s) ^ n) (Set.uIcc 0 1) :=
        ((continuous_const.sub continuous_id).pow n).continuousOn
      have hm := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := a - 1) (by linarith)).continuousOn_mul hcont
      exact (hm.congr fun s _ => mul_comm _ _).const_mul _
  have hconv : Filter.Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..1, F N s) Filter.atTop
      (nhds (∫ s in (0 : ℝ)..1, 2 * s ^ a / (1 + s ^ 2))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => B * s ^ (a - 1)) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun N => ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      rw [Set.uIoc_of_le zero_le_one]
      refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl hs.1.ne')
        (continuousOn_finsetSum _ fun n _ =>
          continuousOn_const.mul (((continuous_const.sub continuous_id).pow n).continuousOn))
    · refine Filter.Eventually.of_forall fun N => ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hs.1 _).le
      calc |∑ n ∈ Finset.range N, balaWeight n * (1 - s) ^ n|
          ≤ ∑ n ∈ Finset.range N, |balaWeight n * (1 - s) ^ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, |balaWeight n| := Finset.sum_le_sum fun n _ => by
            have hsp : 0 < s := hs.1
            have hs1 : s ≤ 1 := hs.2
            rw [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hs1)]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (pow_le_one₀ (sub_nonneg.mpr hs1) (by linarith))
        _ ≤ B := hd_abs.sum_le_tsum (Finset.range N) fun _ _ => abs_nonneg _
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul B
    · filter_upwards with s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_lt : |1 - s| < Real.sqrt 2 := by
        rw [abs_of_nonneg (by linarith [hs.2])]
        have h1 : 1 < Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith [hs.1]
      have ht := ((balaWeight_sech_identity.1 s hs_lt).tendsto_sum_nat).const_mul (s ^ (a - 1))
      have hval : s ^ (a - 1) * (2 * s / (1 + s ^ 2)) = 2 * s ^ a / (1 + s ^ 2) := by
        have hsp : s ^ (a - 1) * s = s ^ a := by
          rw [← Real.rpow_add_one hs.1.ne']; congr 1; ring
        calc s ^ (a - 1) * (2 * s / (1 + s ^ 2))
            = 2 * (s ^ (a - 1) * s) / (1 + s ^ 2) := by ring
          _ = 2 * s ^ a / (1 + s ^ 2) := by rw [hsp]
      rwa [hval] at ht
  simp_rw [hF_int] at hconv
  have heq : pochSeries a = ∫ s in (0 : ℝ)..1, 2 * s ^ a / (1 + s ^ 2) :=
    tendsto_nhds_unique hs0.hasSum.tendsto_sum_nat hconv
  rw [heq]
  simp_rw [mul_div_assoc]
  exact intervalIntegral.integral_const_mul 2 _

private lemma geom_alt_decomp {R : Type*} [Field R] {q : R} (hq : 1 + q ≠ 0) (N : ℕ) :
    1 / (1 + q) = (∑ r ∈ Finset.range N, (-1 : R) ^ r * q ^ r) +
      (-1 : R) ^ N * q ^ N / (1 + q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (-1 : R), pow_succ q]
    field_simp
    ring

private lemma integral_rpow_div_one_add_sq_tendsto {a : ℝ} (ha : -1 < a) :
    Filter.Tendsto (fun R : ℕ => ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (a + 2 * (r : ℝ) + 1))
      Filter.atTop (nhds (∫ s in (0 : ℝ)..1, s ^ a / (1 + s ^ 2))) := by
  have hint_term : ∀ r : ℕ,
      IntervalIntegrable (fun s : ℝ => s ^ (a + 2 * (r : ℝ))) MeasureTheory.volume 0 1 :=
    fun r => intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rem : ∀ r : ℕ,
      IntervalIntegrable (fun s : ℝ => s ^ (a + 2 * (r : ℝ)) / (1 + s ^ 2))
        MeasureTheory.volume 0 1 := fun r => by
    have hcont : ContinuousOn (fun s : ℝ => (1 + s ^ 2)⁻¹) (Set.uIcc 0 1) :=
      ContinuousOn.inv₀ (continuousOn_const.add (continuousOn_id.pow 2))
        fun s _ => by positivity
    exact ((hint_term r).continuousOn_mul hcont).congr fun s _ => by
      rw [div_eq_mul_inv, mul_comm]
  have hdiff : ∀ R : ℕ, (∫ s in (0 : ℝ)..1, s ^ a / (1 + s ^ 2)) -
      (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (a + 2 * (r : ℝ) + 1)) =
      (-1 : ℝ) ^ R * ∫ s in (0 : ℝ)..1, s ^ (a + 2 * (R : ℝ)) / (1 + s ^ 2) := by
    intro R
    have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        s ^ a / (1 + s ^ 2) =
          (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * s ^ (a + 2 * (r : ℝ))) +
            (-1 : ℝ) ^ R * (s ^ (a + 2 * (R : ℝ)) / (1 + s ^ 2)) := by
      filter_upwards with s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hg := congrArg (s ^ a * ·) (geom_alt_decomp (q := s ^ 2) (by positivity) R)
      have hpow : ∀ r : ℕ, s ^ a * (s ^ 2) ^ r = s ^ (a + 2 * (r : ℝ)) := fun r => by
        rw [← pow_mul, Real.rpow_add hs.1, ← Real.rpow_natCast]; push_cast; rfl
      simp only [mul_one_div, mul_add, Finset.mul_sum] at hg
      rw [hg]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => by
          rw [← hpow r]; ring
      · rw [← hpow R]; ring
    have hsum_int : IntervalIntegrable
        (fun s : ℝ => ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r * s ^ (a + 2 * (r : ℝ)))
        MeasureTheory.volume 0 1 := by
      have h := IntervalIntegrable.sum (Finset.range R)
        (f := fun r s => (-1 : ℝ) ^ r * s ^ (a + 2 * (r : ℝ)))
        fun r _ => (hint_term r).const_mul _
      exact h.congr fun s _ => by simp
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add hsum_int ((hint_rem R).const_mul _),
      intervalIntegral.integral_finsetSum fun r _ => (hint_term r).const_mul _,
      intervalIntegral.integral_const_mul]
    have hsum : (∑ r ∈ Finset.range R,
          ∫ s in (0 : ℝ)..1, (-1 : ℝ) ^ r * s ^ (a + 2 * (r : ℝ))) =
        ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (a + 2 * (r : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, mul_one_div]
    rw [hsum]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun R : ℕ => 1 / (a + 2 * (R : ℝ) + 1))
    (fun _ => norm_nonneg _) (fun R => ?_) ?_
  · rw [norm_sub_rev, Real.norm_eq_abs, hdiff R, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
    have hle_int : |∫ s in (0 : ℝ)..1, s ^ (a + 2 * (R : ℝ)) / (1 + s ^ 2)| ≤
        ∫ s in (0 : ℝ)..1, s ^ (a + 2 * (R : ℝ)) := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (f := fun s => s ^ (a + 2 * (R : ℝ)) / (1 + s ^ 2))
        (by filter_upwards with s hs
            rw [Real.norm_eq_abs,
              abs_of_pos (div_pos (Real.rpow_pos_of_pos hs.1 _) (by positivity))]
            exact div_le_self (Real.rpow_pos_of_pos hs.1 _).le (by nlinarith [sq_nonneg s]))
        (hint_term R)
      rwa [Real.norm_eq_abs] at hn
    have heval : (∫ s in (0 : ℝ)..1, s ^ (a + 2 * (R : ℝ))) = 1 / (a + 2 * (R : ℝ) + 1) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
        sub_zero]
    exact hle_int.trans heval.le
  · refine squeeze_zero (fun R => by
        have : 0 < a + 2 * (R : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ R from Nat.cast_nonneg R]
        positivity)
      (fun R => one_div_le_one_div_of_le
        (show (0 : ℝ) < a + 1 + (R : ℝ) by linarith [show (0 : ℝ) ≤ R from Nat.cast_nonneg R])
        (by linarith [show (0 : ℝ) ≤ R from Nat.cast_nonneg R])) ?_
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_left _ (a + 1) tendsto_natCast_atTop_atTop)

private lemma pochSeries_partial_frac {a : ℝ} (ha : ∀ k : ℕ, (k : ℝ) + a ≠ 0) :
    Filter.Tendsto
      (fun R : ℕ => 2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (a + 2 * (r : ℝ) + 1))
      Filter.atTop (nhds (pochSeries a)) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (1 - a)
  have hbase : 0 < a + 2 * (M : ℝ) := by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
  have hstep : ∀ (j : ℕ) (b : ℝ), 0 < b + 2 * (j : ℝ) → (∀ k : ℕ, (k : ℝ) + b ≠ 0) →
      Filter.Tendsto
        (fun R : ℕ => 2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (b + 2 * (r : ℝ) + 1))
        Filter.atTop (nhds (pochSeries b)) := by
    intro j
    induction j with
    | zero =>
      intro a hpos _
      simp only [Nat.cast_zero, mul_zero, add_zero] at hpos
      rw [pochSeries_eq_integral hpos]
      exact (integral_rpow_div_one_add_sq_tendsto (by linarith)).const_mul 2
    | succ j ih =>
      intro a hpos ha'
      have ha2 : ∀ k : ℕ, (k : ℝ) + (a + 2) ≠ 0 := fun k h0 =>
        ha' (k + 2) (by push_cast; linarith)
      have hpos2 : 0 < a + 2 + 2 * (j : ℝ) := by push_cast at hpos; linarith
      have hih := ih (a + 2) hpos2 ha2
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have hrew : ∀ R : ℕ,
          2 * (∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r / (a + 2 * (r : ℝ) + 1)) =
            2 / (a + 1) -
              2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (a + 2 + 2 * (r : ℝ) + 1) := fun R => by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, pow_succ (-1 : ℝ), Nat.cast_succ]
        have hs : ∑ r ∈ Finset.range R,
            (-1 : ℝ) ^ r * -1 / (a + 2 * ((r : ℝ) + 1) + 1) =
            -(∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (a + 2 + 2 * (r : ℝ) + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by
            rw [show a + 2 * ((r : ℝ) + 1) + 1 = a + 2 + 2 * (r : ℝ) + 1 by ring]; ring
        rw [hs]; ring
      simp_rw [hrew]
      have heq : 2 / (a + 1) - pochSeries (a + 2) = pochSeries a := by
        linarith [pochSeries_add_two ha']
      rw [← heq]
      exact tendsto_const_nhds.sub hih
  exact hstep M a hbase ha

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
  refine ⟨fun x t ht hne => ?_, fun x t ht hne => ?_, fun x t ht hpos => ?_⟩
  · have ha : ∀ k : ℕ, (k : ℝ) + (x - 1 / t) ≠ 0 := fun k => (nonpole_iff_poch ht k).mp (hne k)
    rw [balaResummation_eq_poch ht]
    have hpf := (pochSeries_partial_frac ha).const_mul (-(1 / t))
    refine hpf.congr fun R => ?_
    show -(1 / t) * (2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (x - 1 / t + 2 * (r : ℝ) + 1)) =
      2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (1 - (x + 2 * (r : ℝ) + 1) * t)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hden : 1 - (x + 2 * (r : ℝ) + 1) * t = -t * (x - 1 / t + 2 * (r : ℝ) + 1) := by
      field_simp; ring
    have hdne : x - 1 / t + 2 * (r : ℝ) + 1 ≠ 0 := fun h0 =>
      ha (2 * r + 1) (by push_cast; linarith)
    rw [hden]; field_simp
  · have ha : ∀ k : ℕ, (k : ℝ) + (x - 1 / t) ≠ 0 := fun k => (nonpole_iff_poch ht k).mp (hne k)
    rw [balaResummation_eq_poch ht, balaResummation_eq_poch ht,
      show x + 2 - 1 / t = x - 1 / t + 2 by ring, ← mul_add, pochSeries_add_two ha]
    have hdne : x - 1 / t + 1 ≠ 0 := fun h0 => ha 1 (by push_cast; linarith)
    have hden : 1 - (x + 1) * t = -t * (x - 1 / t + 1) := by field_simp; ring
    rw [hden]; field_simp
  · rw [balaResummation_eq_poch ht, pochSeries_eq_integral hpos,
      intervalIntegral.integral_of_le zero_le_one]; ring

private lemma pochSeries_iterate {a : ℝ} (ha : ∀ k : ℕ, (k : ℝ) + a ≠ 0) (m : ℕ) :
    pochSeries a =
      (2 * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j / (a + 2 * (j : ℝ) + 1)) +
        (-1 : ℝ) ^ m * pochSeries (a + 2 * (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ham : ∀ k : ℕ, (k : ℝ) + (a + 2 * (m : ℝ)) ≠ 0 := fun k h0 =>
      ha (k + 2 * m) (by push_cast; linarith)
    have hstep : pochSeries (a + 2 * (m : ℝ)) =
        2 / (a + 2 * (m : ℝ) + 1) - pochSeries (a + 2 * (m : ℝ) + 2) := by
      linarith [pochSeries_add_two ham]
    rw [ih, hstep, Finset.sum_range_succ, pow_succ (-1 : ℝ), Nat.cast_succ,
      show a + 2 * ((m : ℝ) + 1) = a + 2 * (m : ℝ) + 2 by ring]
    ring

private lemma tendsto_integral_rpow_div_one_add_sq {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun u : ℝ => ∫ s in (0 : ℝ)..1, s ^ u / (1 + s ^ 2))
      (nhds b) (nhds (∫ s in (0 : ℝ)..1, s ^ b / (1 + s ^ 2))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Ioi_mem_nhds hb] with u hu
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    rw [Set.uIoc_of_le zero_le_one]
    exact ContinuousOn.div
      (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl hs.1.ne')
      (continuousOn_const.add (continuousOn_id.pow 2)) fun s _ => by positivity
  · filter_upwards [Ioi_mem_nhds hb] with u hu
    filter_upwards with s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.rpow_pos_of_pos hs.1 u) (by positivity))]
    exact (div_le_self (Real.rpow_pos_of_pos hs.1 u).le (by nlinarith [sq_nonneg s])).trans
      (Real.rpow_le_one hs.1.le hs.2 hu.le)
  · filter_upwards with s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact ((Real.continuousAt_const_rpow hs.1.ne').div_const (1 + s ^ 2)).tendsto

private lemma integral_sq_div_one_add_sq :
    ∫ s in (0 : ℝ)..1, s ^ (2 : ℝ) / (1 + s ^ 2) = 1 - Real.pi / 4 := by
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
      s ^ (2 : ℝ) / (1 + s ^ 2) = 1 - (1 + s ^ 2)⁻¹ := by
    filter_upwards with s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [Real.rpow_ofNat]
    have hden : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hint : IntervalIntegrable (fun s : ℝ => (1 + s ^ 2)⁻¹) MeasureTheory.volume 0 1 :=
    (Continuous.inv₀ (by continuity) fun s => by positivity).intervalIntegrable 0 1
  have harctan : ∫ s in (0 : ℝ)..1, (1 + s ^ 2)⁻¹ = Real.pi / 4 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Real.arctan (1 + s ^ 2)⁻¹ s :=
      fun s _ => Real.hasDerivAt_arctan' s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.arctan_one, Real.arctan_zero,
      sub_zero]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, harctan]
  simp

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
  have hpunct : ∀ (x : ℝ) (N : ℕ), x + (N : ℝ) ≠ 0 →
      ∀ᶠ t in nhdsWithin (1 / (x + (N : ℝ))) ({1 / (x + (N : ℝ))}ᶜ),
        t ≠ 0 ∧ |(x - 1 / t) - (-(N : ℝ))| < 1 / 2 ∧
          (∀ k : ℕ, (k : ℝ) + (x - 1 / t) ≠ 0) := by
    intro x N hN
    set t₀ : ℝ := 1 / (x + (N : ℝ))
    have ht₀ : t₀ ≠ 0 := one_div_ne_zero hN
    have hcont : Filter.Tendsto (fun t : ℝ => x - 1 / t) (nhds t₀) (nhds (-(N : ℝ))) := by
      have h : x - 1 / t₀ = -(N : ℝ) := by simp [t₀]
      rw [← h]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div continuous_id.continuousAt ht₀)
    have hev1 : ∀ᶠ t in nhdsWithin t₀ ({t₀}ᶜ), t ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds ht₀)
    have hev2 : ∀ᶠ t in nhdsWithin t₀ ({t₀}ᶜ), |(x - 1 / t) - (-(N : ℝ))| < 1 / 2 :=
      (tendsto_nhdsWithin_of_tendsto_nhds hcont).eventually
        (Metric.ball_mem_nhds (-(N : ℝ)) (by norm_num))
    have hev3 : ∀ᶠ t in nhdsWithin t₀ ({t₀}ᶜ), t ≠ t₀ := self_mem_nhdsWithin
    filter_upwards [hev1, hev2, hev3] with t ht1 ht2 ht3
    refine ⟨ht1, ht2, fun k hk => ?_⟩
    rw [abs_lt] at ht2
    by_cases hkN : k = N
    · subst hkN
      apply ht3
      have h1t : 1 / t = x + (k : ℝ) := by linarith
      have hx : t * (x + (k : ℝ)) = 1 := by rw [← h1t]; field_simp
      rw [eq_div_iff hN]; linarith
    · have hdist : (1 : ℝ) ≤ |(k : ℝ) - (N : ℝ)| := by
        rcases lt_or_gt_of_ne hkN with h | h
        · have hc : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have hc : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      rcases le_or_gt ((k : ℝ) - (N : ℝ)) 0 with hle | hgt
      · rw [abs_of_nonpos hle] at hdist; linarith
      · rw [abs_of_pos hgt] at hdist; linarith
  refine ⟨fun x r hxr => ?_, fun x r hxr => ?_⟩
  · set t₀ : ℝ := 1 / (x + 2 * (r : ℝ))
    have ht₀ : t₀ ≠ 0 := one_div_ne_zero hxr
    have ha_lim : Filter.Tendsto (fun t : ℝ => x - 1 / t)
        (nhdsWithin t₀ ({t₀}ᶜ)) (nhds (-(2 * (r : ℝ)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h : x - 1 / t₀ = -(2 * (r : ℝ)) := by simp [t₀]
      rw [← h]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div continuous_id.continuousAt ht₀)
    have hshift_lim : Filter.Tendsto
        (fun t : ℝ => pochSeries (x - 1 / t + 2 * ((r + 1 : ℕ) : ℝ)))
        (nhdsWithin t₀ ({t₀}ᶜ)) (nhds (2 * (1 - Real.pi / 4))) := by
      have hu : Filter.Tendsto (fun t : ℝ => x - 1 / t + 2 * ((r + 1 : ℕ) : ℝ))
          (nhdsWithin t₀ ({t₀}ᶜ)) (nhds 2) := by
        have h := ha_lim.add_const (2 * ((r + 1 : ℕ) : ℝ))
        have heq : -(2 * (r : ℝ)) + 2 * ((r + 1 : ℕ) : ℝ) = 2 := by push_cast; ring
        rwa [heq] at h
      have hint := ((tendsto_integral_rpow_div_one_add_sq (by norm_num : (0 : ℝ) < 2)).comp
        hu).const_mul 2
      rw [integral_sq_div_one_add_sq] at hint
      refine hint.congr' ?_
      filter_upwards [hu.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))] with t ht
      exact (pochSeries_eq_integral ht).symm
    have hsum_lim : Filter.Tendsto
        (fun t : ℝ => 2 * ∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j / (x - 1 / t + 2 * (j : ℝ) + 1))
        (nhdsWithin t₀ ({t₀}ᶜ))
        (nhds (2 * ∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j / (-(2 * (r : ℝ)) + 2 * (j : ℝ) + 1))) := by
      refine (tendsto_finsetSum _ fun j _ => ?_).const_mul 2
      have hne : -(2 * (r : ℝ)) + 2 * (j : ℝ) + 1 ≠ 0 := by
        intro h
        have h1 : (2 * (j : ℤ) - 2 * (r : ℤ) + 1 : ℝ) = 0 := by push_cast; linarith
        have h2 : 2 * (j : ℤ) - 2 * (r : ℤ) + 1 = 0 := by exact_mod_cast h1
        omega
      exact tendsto_const_nhds.div ((ha_lim.add_const _).add_const _) hne
    have hpoch_lim : Filter.Tendsto (fun t : ℝ => pochSeries (x - 1 / t))
        (nhdsWithin t₀ ({t₀}ᶜ))
        (nhds ((2 * ∑ j ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ j / (-(2 * (r : ℝ)) + 2 * (j : ℝ) + 1)) +
          (-1 : ℝ) ^ (r + 1) * (2 * (1 - Real.pi / 4)))) := by
      refine (hsum_lim.add (hshift_lim.const_mul ((-1 : ℝ) ^ (r + 1)))).congr' ?_
      have hp := hpunct x (2 * r) (by push_cast; exact hxr)
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hp
      filter_upwards [hp] with t ⟨_, _, hne⟩
      exact (pochSeries_iterate hne (r + 1)).symm
    have hinv_lim : Filter.Tendsto (fun t : ℝ => -(1 / t))
        (nhdsWithin t₀ ({t₀}ᶜ)) (nhds (-(x + 2 * (r : ℝ)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h : -(1 / t₀) = -(x + 2 * (r : ℝ)) := by simp [t₀]
      rw [← h]
      exact (tendsto_const_nhds.div continuous_id.continuousAt ht₀).neg
    have htot := (hinv_lim.mul hpoch_lim).congr' (by
      have hp := hpunct x (2 * r) (by push_cast; exact hxr)
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hp
      filter_upwards [hp] with t ⟨ht, _, _⟩
      exact (balaResummation_eq_poch ht).symm)
    have hval : (2 * ∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j / (-(2 * (r : ℝ)) + 2 * (j : ℝ) + 1)) +
        (-1 : ℝ) ^ (r + 1) * (2 * (1 - Real.pi / 4)) =
        (-1 : ℝ) ^ r *
          (Real.pi / 2 + 2 * ∑ m ∈ Finset.range r, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1)) := by
      rw [Finset.sum_range_succ]
      have hlast : -(2 * (r : ℝ)) + 2 * (r : ℝ) + 1 = 1 := by ring
      rw [hlast, div_one]
      have hrefl : ∑ j ∈ Finset.range r,
          (-1 : ℝ) ^ j / (-(2 * (r : ℝ)) + 2 * (j : ℝ) + 1) =
          (-1 : ℝ) ^ r * ∑ m ∈ Finset.range r, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => r - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
        · intro m hm
          simp only [Finset.mem_range] at hm
          exact ⟨r - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          have hjr : j < r := Finset.mem_range.mp hj
          have hsub : ((r - 1 - j : ℕ) : ℝ) = (r : ℝ) - 1 - (j : ℝ) := by
            have : j + 1 ≤ r := hjr
            have h1 : ((r - (j + 1) : ℕ) : ℝ) = (r : ℝ) - ((j : ℝ) + 1) := by
              rw [Nat.cast_sub this]; push_cast; rfl
            rw [show r - 1 - j = r - (j + 1) by omega, h1]; ring
          have hden : -(2 * (r : ℝ)) + 2 * (j : ℝ) + 1 = -(2 * ((r - 1 - j : ℕ) : ℝ) + 1) := by
            rw [hsub]; ring
          have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1 - j) = -(-1 : ℝ) ^ j := by
            have hsum : r + (r - 1 - j) + j + 1 = 2 * r := by omega
            have hp : (-1 : ℝ) ^ (r + (r - 1 - j) + j + 1) = 1 := by
              rw [hsum, pow_mul, neg_one_sq, one_pow]
            rw [pow_add, pow_add, pow_add, pow_one] at hp
            have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
            have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
            calc (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1 - j)
                = (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1 - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by
                  rw [hsq, mul_one]
              _ = -((-1 : ℝ) ^ r * (-1 : ℝ) ^ (r - 1 - j) * (-1 : ℝ) ^ j * -1) * (-1 : ℝ) ^ j := by
                  ring
              _ = -(-1 : ℝ) ^ j := by rw [hp]; ring
          rw [hden, ← mul_div_assoc, hsign, div_neg, neg_div]
      rw [hrefl, pow_succ (-1 : ℝ)]; ring
    rwa [hval, ← mul_assoc] at htot
  · set c : ℝ := x + 2 * (r : ℝ) + 1
    set t₀ : ℝ := 1 / c
    have hc : c ≠ 0 := hxr
    have ht₀ : t₀ ≠ 0 := one_div_ne_zero hc
    have ha_lim : Filter.Tendsto (fun t : ℝ => x - 1 / t)
        (nhdsWithin t₀ ({t₀}ᶜ)) (nhds (-(2 * (r : ℝ) + 1))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h : x - 1 / t₀ = -(2 * (r : ℝ) + 1) := by
        simp only [t₀, c, one_div_one_div]; ring
      rw [← h]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div continuous_id.continuousAt ht₀)
    have hshift_lim : Filter.Tendsto
        (fun t : ℝ => pochSeries (x - 1 / t + 2 * ((r + 1 : ℕ) : ℝ)))
        (nhdsWithin t₀ ({t₀}ᶜ))
        (nhds (2 * ∫ s in (0 : ℝ)..1, s ^ (1 : ℝ) / (1 + s ^ 2))) := by
      have hu : Filter.Tendsto (fun t : ℝ => x - 1 / t + 2 * ((r + 1 : ℕ) : ℝ))
          (nhdsWithin t₀ ({t₀}ᶜ)) (nhds 1) := by
        have h := ha_lim.add_const (2 * ((r + 1 : ℕ) : ℝ))
        have heq : -(2 * (r : ℝ) + 1) + 2 * ((r + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rwa [heq] at h
      have hint := ((tendsto_integral_rpow_div_one_add_sq one_pos).comp hu).const_mul 2
      refine hint.congr' ?_
      filter_upwards [hu.eventually (Ioi_mem_nhds one_pos)] with t ht
      exact (pochSeries_eq_integral ht).symm
    have hlow_lim : Filter.Tendsto
        (fun t : ℝ => 2 * ∑ j ∈ Finset.range r,
          (-1 : ℝ) ^ j / (x - 1 / t + 2 * (j : ℝ) + 1))
        (nhdsWithin t₀ ({t₀}ᶜ))
        (nhds (2 * ∑ j ∈ Finset.range r,
          (-1 : ℝ) ^ j / (-(2 * (r : ℝ) + 1) + 2 * (j : ℝ) + 1))) := by
      refine (tendsto_finsetSum _ fun j hj => ?_).const_mul 2
      have hjr : j < r := Finset.mem_range.mp hj
      have hjr : (j : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hjr
      exact tendsto_const_nhds.div ((ha_lim.add_const _).add_const _) (by linarith)
    have hdt_lim : Filter.Tendsto (fun t : ℝ => (t - t₀) * -(1 / t))
        (nhdsWithin t₀ ({t₀}ᶜ)) (nhds 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h : (t₀ - t₀) * -(1 / t₀) = 0 := by ring
      rw [← h]
      exact (continuous_id.continuousAt.sub tendsto_const_nhds).mul
        ((tendsto_const_nhds.div continuous_id.continuousAt ht₀).neg)
    have hres : Filter.Tendsto
        (fun t : ℝ => (t - t₀) * balaResummation x t)
        (nhdsWithin t₀ ({t₀}ᶜ)) (nhds (-2 * (-1 : ℝ) ^ r / c)) := by
      have hcomb := (tendsto_const_nhds (x := -2 * (-1 : ℝ) ^ r / c)).add
        (hdt_lim.mul (hlow_lim.add (hshift_lim.const_mul ((-1 : ℝ) ^ (r + 1)))))
      simp only [zero_mul, add_zero] at hcomb
      refine hcomb.congr' ?_
      have hp := hpunct x (2 * r + 1) (fun h0 => hc (by simp only [c]; push_cast at h0; linarith))
      have hcast : x + ((2 * r + 1 : ℕ) : ℝ) = c := by simp only [c]; push_cast; ring
      rw [hcast] at hp
      filter_upwards [hp, self_mem_nhdsWithin] with t ⟨ht, _, hne⟩ htne
      rw [balaResummation_eq_poch ht, pochSeries_iterate hne (r + 1), Finset.sum_range_succ]
      have hpole : (t - t₀) * -(1 / t) * (2 * ((-1 : ℝ) ^ r / (x - 1 / t + 2 * (r : ℝ) + 1))) =
          -2 * (-1 : ℝ) ^ r / c := by
        have hct : c * (t - t₀) = c * t - 1 := by simp only [t₀]; field_simp
        have hden : x - 1 / t + 2 * (r : ℝ) + 1 = c * (t - t₀) / t := by
          rw [hct]; simp only [c]; field_simp; ring
        have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr htne
        rw [hden]; field_simp
      linarith
    refine ⟨hres, ?_⟩
    have hres_pos : 0 < |-2 * (-1 : ℝ) ^ r / c| :=
      abs_pos.mpr (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) hc)
    rw [Filter.tendsto_atTop]
    intro B
    have hposB : 0 < max B 1 := lt_max_of_lt_right one_pos
    set R0 : ℝ := |-2 * (-1 : ℝ) ^ r / c| / 2
    have hR0 : 0 < R0 := half_pos hres_pos
    have hev1 := (hres.abs).eventually (Ioi_mem_nhds (show R0 < |-2 * (-1 : ℝ) ^ r / c| by
      simp only [R0]; linarith))
    filter_upwards [hev1, self_mem_nhdsWithin,
      (by
        have hc : Filter.Tendsto (fun t : ℝ => |t - t₀|)
            (nhdsWithin t₀ ({t₀}ᶜ)) (nhds 0) := by
          have h0 : |t₀ - t₀| = 0 := by simp
          rw [← h0]
          exact tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_id.sub continuous_const).abs.continuousAt)
        exact hc.eventually (Iio_mem_nhds (div_pos hR0 hposB)))] with t ht1 htne ht3
    rw [abs_mul] at ht1
    have hdpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr htne)
    have hlt : max B 1 < |balaResummation x t| := by
      have h1 : R0 / |t - t₀| < |balaResummation x t| := (div_lt_iff₀ hdpos).mpr (by linarith)
      have h2 : max B 1 < R0 / |t - t₀| := by
        rw [lt_div_iff₀ hdpos, mul_comm]
        exact (lt_div_iff₀ hposB).mp ht3
      exact h2.trans h1
    exact (le_max_left B 1).trans hlt.le

private lemma laplace_geom_tendsto {g s : ℝ} (hg : 0 < g) (hs : 0 < s) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => 2 * Real.exp (-g * u) / (1 + Real.exp (-2 * s * u))) (Set.Ioi 0) ∧
    Filter.Tendsto
      (fun R : ℕ => 2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (g + 2 * (r : ℝ) * s))
      Filter.atTop
      (nhds (∫ u in Set.Ioi (0 : ℝ),
        2 * Real.exp (-g * u) / (1 + Real.exp (-2 * s * u)))) := by
  have hint_exp : ∀ r : ℕ, MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (-(g + 2 * (r : ℝ) * s) * u)) (Set.Ioi 0) := fun r =>
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0
  have heval_exp : ∀ r : ℕ, (∫ u in Set.Ioi (0 : ℝ),
      Real.exp (-(g + 2 * (r : ℝ) * s) * u)) = 1 / (g + 2 * (r : ℝ) * s) := fun r => by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0]
    simp only [mul_zero, Real.exp_zero]
    have hd : g + 2 * (r : ℝ) * s ≠ 0 := by positivity
    field_simp
  have hint_rem : ∀ r : ℕ, MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (-(g + 2 * (r : ℝ) * s) * u) / (1 + Real.exp (-2 * s * u)))
      (Set.Ioi 0) := fun r => by
    refine MeasureTheory.Integrable.mono' (hint_exp r) ?_ ?_
    · exact (Continuous.div (by continuity) (by continuity)
        fun u => by positivity).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-2 * s * u)])
  have hint0 : MeasureTheory.IntegrableOn
      (fun u : ℝ => 2 * Real.exp (-g * u) / (1 + Real.exp (-2 * s * u))) (Set.Ioi 0) := by
    exact MeasureTheory.IntegrableOn.congr_fun ((hint_rem 0).const_mul 2)
      (fun u _ => by simp [mul_div_assoc]) measurableSet_Ioi
  refine ⟨hint0, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun R : ℕ => 2 / (g + 2 * (R : ℝ) * s))
    (fun _ => norm_nonneg _) (fun R => ?_) ?_
  · rw [norm_sub_rev]
    have hdiff : (∫ u in Set.Ioi (0 : ℝ),
          2 * Real.exp (-g * u) / (1 + Real.exp (-2 * s * u))) -
        (2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (g + 2 * (r : ℝ) * s)) =
        2 * (-1 : ℝ) ^ R * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(g + 2 * (R : ℝ) * s) * u) / (1 + Real.exp (-2 * s * u)) := by
      have hpt : ∀ u : ℝ, 2 * Real.exp (-g * u) / (1 + Real.exp (-2 * s * u)) =
          (∑ r ∈ Finset.range R,
            2 * (-1 : ℝ) ^ r * Real.exp (-(g + 2 * (r : ℝ) * s) * u)) +
          2 * (-1 : ℝ) ^ R *
            (Real.exp (-(g + 2 * (R : ℝ) * s) * u) / (1 + Real.exp (-2 * s * u))) := fun u => by
        have hq := congrArg (2 * Real.exp (-g * u) * ·)
          (geom_alt_decomp (q := Real.exp (-2 * s * u)) (by positivity) R)
        have hpow : ∀ r : ℕ, Real.exp (-g * u) * Real.exp (-2 * s * u) ^ r =
            Real.exp (-(g + 2 * (r : ℝ) * s) * u) := fun r => by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        simp only [mul_one_div, mul_add, Finset.mul_sum] at hq
        rw [hq]
        congr 1
        · exact Finset.sum_congr rfl fun r _ => by rw [← hpow r]; ring
        · rw [← hpow R]; ring
      simp_rw [hpt]
      rw [MeasureTheory.integral_add
          (MeasureTheory.integrable_finsetSum _ fun r _ => (hint_exp r).const_mul _)
          ((hint_rem R).const_mul _),
        MeasureTheory.integral_finsetSum _ fun r _ => (hint_exp r).const_mul _,
        MeasureTheory.integral_const_mul]
      have hsum : (∑ r ∈ Finset.range R,
            ∫ u in Set.Ioi (0 : ℝ),
              2 * (-1 : ℝ) ^ r * Real.exp (-(g + 2 * (r : ℝ) * s) * u)) =
          2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (g + 2 * (r : ℝ) * s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by
          rw [MeasureTheory.integral_const_mul, heval_exp r]; ring
      rw [hsum]; ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hnonneg : 0 ≤ ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(g + 2 * (R : ℝ) * s) * u) / (1 + Real.exp (-2 * s * u)) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u _ => by positivity
    rw [abs_of_nonneg hnonneg]
    have hle : (∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(g + 2 * (R : ℝ) * s) * u) / (1 + Real.exp (-2 * s * u))) ≤
        1 / (g + 2 * (R : ℝ) * s) := by
      rw [← heval_exp R]
      refine MeasureTheory.setIntegral_mono_on (hint_rem R) (hint_exp R) measurableSet_Ioi
        fun u _ => div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-2 * s * u)])
    calc 2 * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(g + 2 * (R : ℝ) * s) * u) / (1 + Real.exp (-2 * s * u))
        ≤ 2 * (1 / (g + 2 * (R : ℝ) * s)) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = 2 / (g + 2 * (R : ℝ) * s) := by ring
  · exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_left _ g
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const
          hs))

private lemma borel_integrand_eq {x t s g : ℝ} (hs : s = |t|)
    (hg : g = 1 - x * t + s) (u : ℝ) :
    Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u) =
      2 * Real.exp (-g * u) / (1 + Real.exp (-2 * s * u)) := by
  have hcosh : Real.cosh (t * u) = Real.cosh (s * u) := by
    rw [hs]
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cosh_neg]
  rw [hcosh, Real.cosh_eq, hg]
  have h1 : Real.exp (-(s * u)) = Real.exp (s * u) * Real.exp (-2 * s * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-u) * Real.exp (x * t * u) =
      Real.exp (-(1 - x * t + s) * u) * Real.exp (s * u) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  have he : Real.exp (s * u) ≠ 0 := (Real.exp_pos _).ne'
  have hd : 1 + Real.exp (-2 * s * u) ≠ 0 := by positivity
  field_simp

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
  intro x t ht hx hx0
  have hne : ∀ k : ℕ, 1 - ((k : ℝ) + x) * t ≠ 0 := by
    intro k
    cases k with
    | zero => simpa using hx0
    | succ k =>
      have hk1 : 1 / t < ((k + 1 : ℕ) : ℝ) + x := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast; linarith
      have hmul : (((k + 1 : ℕ) : ℝ) + x) * t < 1 := by
        have h := mul_lt_mul_of_neg_right hk1 ht
        rwa [one_div_mul_cancel ht.ne] at h
      linarith
  have hs : 0 < -t := neg_pos.mpr ht
  have hg : 0 < 1 - (x + 1) * t := by
    have h1 : 1 / t < x + 1 := by linarith
    have h2 := mul_lt_mul_of_neg_right h1 ht
    rw [one_div_mul_cancel ht.ne] at h2
    linarith
  have hrew : ∀ u : ℝ, Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u) =
      2 * Real.exp (-(1 - (x + 1) * t) * u) / (1 + Real.exp (-2 * (-t) * u)) :=
    borel_integrand_eq (abs_of_neg ht).symm (by ring)
  obtain ⟨hint, hlim⟩ := laplace_geom_tendsto hg hs
  simp_rw [hrew]
  refine ⟨hne, hint, ?_⟩
  have hpf := balaResummation_partial_fractions.1 x t ht.ne hne
  have hcongr : ∀ R : ℕ,
      2 * (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (1 - (x + 1) * t + 2 * (r : ℝ) * (-t))) =
      2 * (∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (1 - (x + 2 * (r : ℝ) + 1) * t)) := fun R => by
    congr 1; refine Finset.sum_congr rfl fun r _ => by congr 1; ring
  simp_rw [hcongr] at hlim
  exact tendsto_nhds_unique hpf hlim

private lemma cpow_beta_mittag_leffler {z : ℂ} (hz : |z.re| < 1) :
    Filter.Tendsto
      (fun R : ℕ => (2 : ℂ) * ∑ r ∈ Finset.range R,
        (-1 : ℂ) ^ r * (1 / (2 * (r : ℂ) + 1 - z) + 1 / (2 * (r : ℂ) + 1 + z)))
      Filter.atTop (nhds ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * z / 2))) := by
  rw [abs_lt] at hz
  set σ : ℂ := (1 - z) / 2
  have hσ_re : 0 < σ.re := by simp [σ]; linarith
  have h1σ_re : 0 < (1 - σ).re := by
    have : (1 - σ).re = (1 + z.re) / 2 := by simp [σ]; ring
    linarith
  have hrefl : (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * z / 2) =
      Complex.betaIntegral σ (1 - σ) := by
    have hsin : Complex.sin ((Real.pi : ℂ) * σ) = Complex.cos ((Real.pi : ℂ) * z / 2) := by
      have harg : (Real.pi : ℂ) * σ = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * z / 2 := by
        simp only [σ]; ring
      rw [harg, Complex.sin_pi_div_two_sub]
    have hgm := Complex.Gamma_mul_Gamma_one_sub σ
    have hbi := Complex.Gamma_mul_Gamma_eq_betaIntegral hσ_re h1σ_re
    rw [hsin] at hgm
    rw [show σ + (1 - σ) = 1 by ring, Complex.Gamma_one, one_mul] at hbi
    rw [← hgm]; exact hbi
  -- Evaluate betaIntegral σ (1 - σ) via the substitution x = s^2 / (1 + s^2) on [0, 1]
  let Bfn : ℂ → ℝ → ℂ := fun w x => (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ (-w)
  have hBint : ∀ w : ℂ, 0 < w.re → w.re < 1 →
      IntervalIntegrable (Bfn w) MeasureTheory.volume 0 1 := fun w hw0 hw1 => by
    have hnorm : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ‖Bfn w x‖ = x ^ (w.re - 1) * (1 - x) ^ (-w.re) := fun x hx => by
      simp only [Bfn, norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
        show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
      simp
    have h1 : IntervalIntegrable (Bfn w) MeasureTheory.volume 0 (1 / 2) := by
      have hdom : IntervalIntegrable (fun x : ℝ => (2 : ℝ) ^ w.re * x ^ (w.re - 1))
          MeasureTheory.volume 0 (1 / 2) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      refine hdom.mono_fun' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        rw [Set.uIoc_of_le (by norm_num)]
        intro x hx
        refine ContinuousWithinAt.mul ?_ ?_
        · exact (Complex.continuousAt_ofReal_cpow_const x (w - 1)
            (Or.inr hx.1.ne')).continuousWithinAt
        · have hc := (Complex.continuousAt_ofReal_cpow_const (1 - x) (-w)
            (Or.inr (by linarith [hx.2]))).comp (continuousAt_const.sub continuousAt_id)
          exact (hc.congr (Filter.Eventually.of_forall fun y => by simp)).continuousWithinAt
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
        rw [Set.uIoc_of_le (by norm_num)] at hx
        rw [hnorm x ⟨hx.1, by linarith [hx.2]⟩, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx.1 _).le
        have h1x : 1 / 2 ≤ 1 - x := by linarith [hx.2]
        calc (1 - x) ^ (-w.re)
            ≤ (1 / 2 : ℝ) ^ (-w.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h1x (by linarith)
          _ = (2 : ℝ) ^ w.re := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    have h2 : IntervalIntegrable (Bfn w) MeasureTheory.volume (1 / 2) 1 := by
      have hsub : IntervalIntegrable (Bfn (1 - w)) MeasureTheory.volume 0 (1 / 2) := by
        have hw'0 : 0 < (1 - w).re := by simp; linarith
        have hdom : IntervalIntegrable (fun x : ℝ => (2 : ℝ) ^ (1 - w).re * x ^ ((1 - w).re - 1))
            MeasureTheory.volume 0 (1 / 2) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
        refine hdom.mono_fun' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
          rw [Set.uIoc_of_le (by norm_num)]
          intro x hx
          refine ContinuousWithinAt.mul
            ((Complex.continuousAt_ofReal_cpow_const x _ (Or.inr hx.1.ne')).continuousWithinAt) ?_
          have hc := (Complex.continuousAt_ofReal_cpow_const (1 - x) (-(1 - w))
            (Or.inr (by linarith [hx.2]))).comp (continuousAt_const.sub continuousAt_id)
          exact (hc.congr (Filter.Eventually.of_forall fun y => by simp)).continuousWithinAt
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
          rw [Set.uIoc_of_le (by norm_num)] at hx
          have hnx : ‖Bfn (1 - w) x‖ = x ^ ((1 - w).re - 1) * (1 - x) ^ (-(1 - w).re) := by
            simp only [Bfn, norm_mul]
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
              show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hx.2])]
            simp
          rw [hnx]
          simp only [Complex.sub_re, Complex.one_re]
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx.1 _).le
          calc (1 - x) ^ (-(1 - w.re))
              ≤ (1 / 2 : ℝ) ^ (-(1 - w.re)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.2]) (by linarith)
            _ = (2 : ℝ) ^ (1 - w.re) := by
                rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      have hcomp := hsub.comp_sub_left 1
      simp only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
      refine hcomp.symm.congr fun x hx => ?_
      simp only [Bfn, show (1 - w) - 1 = -w by ring, show -(1 - w) = w - 1 by ring,
        Complex.ofReal_sub, Complex.ofReal_one, show (1 : ℂ) - (1 - (x : ℂ)) = (x : ℂ) by ring,
        mul_comm]
    exact h1.trans h2
  have hσ_lt1 : σ.re < 1 := by simp [σ]; linarith
  have h1σ_lt1 : (1 - σ).re < 1 := by simp [σ]; linarith
  have hhalf_sub : ∀ w : ℂ, 0 < w.re → w.re < 1 →
      ∫ x in (0 : ℝ)..(1 / 2), Bfn w x =
        ∫ s in (0 : ℝ)..1, (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2) := by
    intro w hw0 hw1
    let g : ℝ → ℝ := fun s => s ^ 2 / (1 + s ^ 2)
    let g' : ℝ → ℝ := fun s => 2 * s / (1 + s ^ 2) ^ 2
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
      have hd : 1 + s ^ 2 ≠ 0 := by positivity
      have h := (hasDerivAt_pow 2 s).div ((hasDerivAt_pow 2 s).const_add 1) hd
      refine h.congr_deriv ?_
      simp only [g']; field_simp; ring
    have halg : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        g' s • Bfn w (g s) = (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hd0 : 0 < 1 + s ^ 2 := by positivity
      have h1g : 1 - (g s : ℂ) = (((1 + s ^ 2)⁻¹ : ℝ) : ℂ) := by
        simp only [g, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        congr 1; field_simp; ring
      have hcpow_g : (g s : ℂ) ^ (w - 1) =
          (s : ℂ) ^ (2 * w - 2) * ((1 + s ^ 2 : ℝ) : ℂ) ^ (1 - w) := by
        have hgs : 0 < g s := by simp only [g]; positivity
        have he1 : (g s : ℂ) ^ (w - 1) = Complex.exp ((Real.log (g s) : ℂ) * (w - 1)) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hgs.ne'),
            ← Complex.ofReal_log hgs.le]
        have he2 : (s : ℂ) ^ (2 * w - 2) = Complex.exp ((Real.log s : ℂ) * (2 * w - 2)) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne'),
            ← Complex.ofReal_log hs0.le]
        have he3 : ((1 + s ^ 2 : ℝ) : ℂ) ^ (1 - w) =
            Complex.exp ((Real.log (1 + s ^ 2) : ℂ) * (1 - w)) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hd0.ne'),
            ← Complex.ofReal_log hd0.le]
        have hlog : Real.log (g s) = 2 * Real.log s - Real.log (1 + s ^ 2) := by
          simp only [g]
          rw [Real.log_div (pow_ne_zero 2 hs0.ne') hd0.ne', Real.log_pow]; push_cast; rfl
        rw [he1, he2, he3, ← Complex.exp_add, hlog]
        congr 1; push_cast; ring
      have hcpow_1g : (1 - (g s : ℂ)) ^ (-w) = ((1 + s ^ 2 : ℝ) : ℂ) ^ w := by
        rw [h1g, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hd0.ne')),
          ← Complex.ofReal_log (inv_nonneg.mpr hd0.le), Real.log_inv,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hd0.ne'),
          ← Complex.ofReal_log hd0.le]
        congr 1; push_cast; ring
      have hcpow_prod : ((1 + s ^ 2 : ℝ) : ℂ) ^ (1 - w) * ((1 + s ^ 2 : ℝ) : ℂ) ^ w =
          ((1 + s ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hd0.ne'),
          show 1 - w + w = 1 by ring, Complex.cpow_one]
      have hcpow_s : (s : ℂ) * (s : ℂ) ^ (2 * w - 2) = (s : ℂ) ^ (2 * w - 1) := by
        have h := Complex.cpow_add (1 : ℂ) (2 * w - 2) (Complex.ofReal_ne_zero.mpr hs0.ne')
        rw [Complex.cpow_one, show (1 : ℂ) + (2 * w - 2) = 2 * w - 1 by ring] at h
        exact h.symm
      simp only [Bfn, Complex.real_smul, g']
      rw [hcpow_g, hcpow_1g]
      have hdC : ((1 + s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
      have hdC2 : (1 + (s : ℂ) ^ 2) = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hgp : (((2 * s / (1 + s ^ 2) ^ 2 : ℝ)) : ℂ) =
          (2 : ℂ) * (s : ℂ) / ((1 + s ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
      rw [hgp, hdC2]
      calc (2 : ℂ) * (s : ℂ) / ((1 + s ^ 2 : ℝ) : ℂ) ^ 2 *
            ((s : ℂ) ^ (2 * w - 2) * ((1 + s ^ 2 : ℝ) : ℂ) ^ (1 - w) *
              ((1 + s ^ 2 : ℝ) : ℂ) ^ w)
          = (2 : ℂ) * ((s : ℂ) * (s : ℂ) ^ (2 * w - 2)) *
              (((1 + s ^ 2 : ℝ) : ℂ) ^ (1 - w) * ((1 + s ^ 2 : ℝ) : ℂ) ^ w) /
              ((1 + s ^ 2 : ℝ) : ℂ) ^ 2 := by ring
        _ = (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) * ((1 + s ^ 2 : ℝ) : ℂ) /
              ((1 + s ^ 2 : ℝ) : ℂ) ^ 2 := by rw [hcpow_s, hcpow_prod]
        _ = (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / ((1 + s ^ 2 : ℝ) : ℂ) := by field_simp
    have hfeps : ∀ e ∈ Set.Ioo (0 : ℝ) 1,
        ∫ x in g e..(1 / 2), Bfn w x =
          ∫ s in e..1, (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2) := by
      intro e he
      have hg1 : g 1 = 1 / 2 := by norm_num [g]
      rw [← hg1]
      have hcontB : ContinuousOn (Bfn w) (g '' Set.uIcc e 1) := by
        rintro x ⟨s, hs, rfl⟩
        rw [Set.uIcc_of_le he.2.le] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le he.1 hs.1
        have hgs0 : 0 < g s := div_pos (sq_pos_of_pos hs_pos) (by positivity)
        have hgs1 : g s < 1 := by
          simp only [g]; rw [div_lt_one (by positivity)]; linarith
        refine ContinuousWithinAt.mul
          ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hgs0.ne')).continuousWithinAt) ?_
        have hc := (Complex.continuousAt_ofReal_cpow_const (1 - g s) (-w)
          (Or.inr (by linarith))).comp (continuousAt_const.sub continuousAt_id)
        exact (hc.congr (Filter.Eventually.of_forall fun y => by simp)).continuousWithinAt
      have hcg' : Continuous g' := Continuous.div (by continuity) (by continuity)
        fun s => by positivity
      rw [← intervalIntegral.integral_deriv_smul_comp' (fun s _ => hg_deriv s)
        hcg'.continuousOn hcontB]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le he.2.le] at hs
      exact halg s ⟨he.1.trans hs.1, hs.2⟩
    have hRint : IntervalIntegrable
        (fun s : ℝ => (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2))
        MeasureTheory.volume 0 1 := by
      have hdom : IntervalIntegrable (fun s : ℝ => 2 * s ^ (2 * w.re - 1))
          MeasureTheory.volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
      refine hdom.mono_fun' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        rw [Set.uIoc_of_le zero_le_one]
        intro s hs
        refine ContinuousWithinAt.div
          (continuousWithinAt_const.mul
            ((Complex.continuousAt_ofReal_cpow_const s _ (Or.inr hs.1.ne')).continuousWithinAt))
          (continuousWithinAt_const.add
            (Complex.continuous_ofReal.continuousWithinAt.pow 2)) ?_
        have : 1 + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hd : 1 + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hd, norm_div, norm_mul, Complex.norm_ofNat,
          Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hre : (2 * w - 1).re = 2 * w.re - 1 := by
          rw [show (2 : ℂ) * w - 1 = w + w - 1 by ring]; simp; ring
        rw [hre]
        have hnum : 0 ≤ 2 * s ^ (2 * w.re - 1) := mul_nonneg (by norm_num)
          (Real.rpow_pos_of_pos hs.1 _).le
        exact div_le_self hnum (by nlinarith [sq_nonneg s])
    have hg0 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
      have h : g 0 = 0 := by simp [g]
      rw [← h]
      have hcg : Continuous g := Continuous.div (by continuity) (by continuity)
        fun s => by positivity
      have hg00 : g 0 = 0 := by simp [g]
      simpa only [hg00] using
        tendsto_nhdsWithin_of_tendsto_nhds (hcg.continuousAt (x := 0)).tendsto
    have hL : Filter.Tendsto (fun e : ℝ => ∫ x in g e..(1 / 2), Bfn w x)
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∫ x in (0 : ℝ)..(1 / 2), Bfn w x)) := by
      have ht0 : Filter.Tendsto (fun e : ℝ => ∫ x in (0 : ℝ)..g e, Bfn w x)
          (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
        have hbd : Filter.Tendsto
            (fun e : ℝ => (2 : ℝ) ^ w.re * ((g e) ^ w.re / w.re))
            (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
          have hrp : Filter.Tendsto (fun x : ℝ => x ^ w.re) (nhds 0) (nhds 0) := by
            simpa only [Real.zero_rpow hw0.ne'] using
              (Real.continuousAt_rpow_const 0 w.re (Or.inr hw0.le)).tendsto
          simpa [Real.zero_rpow hw0.ne'] using
            ((hrp.comp hg0).div_const w.re).const_mul ((2 : ℝ) ^ w.re)
        refine squeeze_zero_norm' ?_ hbd
        filter_upwards [self_mem_nhdsWithin] with e he
        have hge0 : 0 < g e := div_pos (sq_pos_of_pos he.1) (by positivity)
        have hge1 : g e ≤ 1 / 2 := by
          simp only [g]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [he.1, he.2]
        have hle := intervalIntegral.norm_integral_le_of_norm_le hge0.le
          (f := Bfn w) (g := fun x => (2 : ℝ) ^ w.re * x ^ (w.re - 1))
          (by filter_upwards with x hx
              have hx2 : x ≤ 1 / 2 := hx.2.trans hge1
              rw [show ‖Bfn w x‖ = x ^ (w.re - 1) * (1 - x) ^ (-w.re) from by
                simp only [Bfn, norm_mul]
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
                  show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
                  Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
                simp, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx.1 _).le
              calc (1 - x) ^ (-w.re) ≤ (1 / 2 : ℝ) ^ (-w.re) :=
                    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
                _ = (2 : ℝ) ^ w.re := by
                    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num),
                      inv_inv])
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          show w.re - 1 + 1 = w.re by ring, Real.zero_rpow hw0.ne', sub_zero] at hle
        exact hle
      refine (by simpa using tendsto_const_nhds.sub ht0 :
        Filter.Tendsto (fun e : ℝ => (∫ x in (0 : ℝ)..(1 / 2), Bfn w x) -
          ∫ x in (0 : ℝ)..g e, Bfn w x) _ _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      have hge : g e ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by simp only [g]; positivity, by
        simp only [g]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [he.1, he.2]⟩
      have h1 := (hBint w hw0 hw1).mono_set (show Set.uIcc (0 : ℝ) (g e) ⊆ Set.uIcc 0 1 by
        rw [Set.uIcc_of_le hge.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right (by linarith [hge.2]))
      have h2 := (hBint w hw0 hw1).mono_set (show Set.uIcc (g e) (1 / 2) ⊆ Set.uIcc 0 1 by
        rw [Set.uIcc_of_le hge.2, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hge.1 (by norm_num))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; abel
    have hR : Filter.Tendsto
        (fun e : ℝ => ∫ s in e..1, (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2))
        (nhdsWithin 0 (Set.Ioo 0 1))
        (nhds (∫ s in (0 : ℝ)..1, (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2))) := by
      have ht0 : Filter.Tendsto
          (fun e : ℝ => ∫ s in (0 : ℝ)..e,
            (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2))
          (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
        have h2w : 0 < 2 * w.re := by linarith
        have hbd : Filter.Tendsto (fun e : ℝ => 2 * (e ^ (2 * w.re) / (2 * w.re)))
            (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
          have hrp : Filter.Tendsto (fun x : ℝ => x ^ (2 * w.re))
              (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
            simpa only [Real.zero_rpow h2w.ne'] using tendsto_nhdsWithin_of_tendsto_nhds
              ((Real.continuousAt_rpow_const 0 (2 * w.re) (Or.inr h2w.le)).tendsto)
          simpa using (hrp.div_const (2 * w.re)).const_mul 2
        refine squeeze_zero_norm' ?_ hbd
        filter_upwards [self_mem_nhdsWithin] with e he
        have hle := intervalIntegral.norm_integral_le_of_norm_le
          (f := fun s : ℝ => 2 * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2)) he.1.le
          (g := fun s => 2 * s ^ (2 * w.re - 1))
          (by filter_upwards with s hs
              have hd : 1 + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
              rw [hd, norm_div, norm_mul, Complex.norm_ofNat,
                Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (by positivity)]
              have hre : (2 * w - 1).re = 2 * w.re - 1 := by
                rw [show (2 : ℂ) * w - 1 = w + w - 1 by ring]; simp; ring
              rw [hre]
              have hn0 : 0 ≤ 2 * s ^ (2 * w.re - 1) := mul_nonneg (by norm_num)
                (Real.rpow_pos_of_pos hs.1 _).le
              exact div_le_self hn0 (by nlinarith [sq_nonneg s]))
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2)
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          show 2 * w.re - 1 + 1 = 2 * w.re by ring, Real.zero_rpow h2w.ne', sub_zero] at hle
        exact hle
      refine (by simpa using tendsto_const_nhds.sub ht0 :
        Filter.Tendsto (fun e : ℝ =>
          (∫ s in (0 : ℝ)..1, (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2)) -
          ∫ s in (0 : ℝ)..e, (2 : ℂ) * (s : ℂ) ^ (2 * w - 1) / (1 + (s : ℂ) ^ 2))
          _ _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      have h1 := hRint.mono_set (by
        rw [Set.uIcc_of_le he.1.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_right he.2.le)
      have h2 := hRint.mono_set (by
        rw [Set.uIcc_of_le he.2.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left he.1.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; abel
    have hnb : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (zero_ne_one' ℝ)]; exact Set.left_mem_Icc.mpr zero_le_one)
    exact tendsto_nhds_unique hL (hR.congr' (by
      filter_upwards [self_mem_nhdsWithin] with e he; exact (hfeps e he).symm))
  have hbeta_eq : Complex.betaIntegral σ (1 - σ) =
      (∫ s in (0 : ℝ)..1, (2 : ℂ) * (s : ℂ) ^ (-z) / (1 + (s : ℂ) ^ 2)) +
      (∫ s in (0 : ℝ)..1, (2 : ℂ) * (s : ℂ) ^ z / (1 + (s : ℂ) ^ 2)) := by
    have hbi : Complex.betaIntegral σ (1 - σ) = ∫ x in (0 : ℝ)..1, Bfn σ x := by
      unfold Complex.betaIntegral Bfn
      simp [show 1 - σ - 1 = -σ by ring]
    have h1 : IntervalIntegrable (Bfn σ) MeasureTheory.volume 0 (1 / 2) :=
      (hBint σ hσ_re hσ_lt1).mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right (by norm_num))
    have h2 : IntervalIntegrable (Bfn σ) MeasureTheory.volume (1 / 2) 1 :=
      (hBint σ hσ_re hσ_lt1).mono_set (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left (by norm_num))
    rw [hbi, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have href : ∫ x in (1 / 2 : ℝ)..1, Bfn σ x = ∫ x in (0 : ℝ)..(1 / 2), Bfn (1 - σ) x := by
      have hc := intervalIntegral.integral_comp_sub_left (Bfn σ) (1 : ℝ) (a := 0) (b := 1 / 2)
      simp only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Bfn, show (1 - σ) - 1 = -σ by ring, show -(1 - σ) = σ - 1 by ring,
        Complex.ofReal_sub, Complex.ofReal_one, show (1 : ℂ) - (1 - (x : ℂ)) = (x : ℂ) by ring,
        mul_comm]
    rw [href, hhalf_sub σ hσ_re hσ_lt1, hhalf_sub (1 - σ) h1σ_re h1σ_lt1,
      show 2 * σ - 1 = -z by simp only [σ]; ring,
      show 2 * (1 - σ) - 1 = z by simp only [σ]; ring]
  have hcpow_pf : ∀ u : ℂ, -1 < u.re →
      Filter.Tendsto
        (fun R : ℕ => (2 : ℂ) * ∑ r ∈ Finset.range R, (-1 : ℂ) ^ r / (2 * (r : ℂ) + 1 + u))
        Filter.atTop
        (nhds (∫ s in (0 : ℝ)..1, (2 : ℂ) * (s : ℂ) ^ u / (1 + (s : ℂ) ^ 2))) := by
    intro u hu
    have hint_t : ∀ r : ℕ, IntervalIntegrable
        (fun s : ℝ => (s : ℂ) ^ (u + 2 * (r : ℂ))) MeasureTheory.volume 0 1 := fun r =>
      intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
    have hint_r : ∀ r : ℕ, IntervalIntegrable
        (fun s : ℝ => (s : ℂ) ^ (u + 2 * (r : ℂ)) / (1 + (s : ℂ) ^ 2))
        MeasureTheory.volume 0 1 := fun r => by
      have hc : ContinuousOn (fun s : ℝ => (1 + (s : ℂ) ^ 2)⁻¹) (Set.uIcc 0 1) := by
        refine ContinuousOn.inv₀ (continuousOn_const.add
          (Complex.continuous_ofReal.continuousOn.pow 2)) fun s _ => ?_
        have : 1 + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
      simpa only [div_eq_mul_inv] using (hint_t r).mul_continuousOn hc
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun R : ℕ => 2 / (u.re + 2 * (R : ℝ) + 1))
      (fun _ => norm_nonneg _) (fun R => ?_) ?_
    · rw [norm_sub_rev]
      have hdiff : (∫ s in (0 : ℝ)..1, (2 : ℂ) * (s : ℂ) ^ u / (1 + (s : ℂ) ^ 2)) -
          ((2 : ℂ) * ∑ r ∈ Finset.range R, (-1 : ℂ) ^ r / (2 * (r : ℂ) + 1 + u)) =
          (2 : ℂ) * (-1 : ℂ) ^ R *
            ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (u + 2 * (R : ℂ)) / (1 + (s : ℂ) ^ 2) := by
        have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc (0 : ℝ) 1 →
            (2 : ℂ) * (s : ℂ) ^ u / (1 + (s : ℂ) ^ 2) =
              (∑ r ∈ Finset.range R,
                (2 : ℂ) * (-1 : ℂ) ^ r * (s : ℂ) ^ (u + 2 * (r : ℂ))) +
              (2 : ℂ) * (-1 : ℂ) ^ R *
                ((s : ℂ) ^ (u + 2 * (R : ℂ)) / (1 + (s : ℂ) ^ 2)) := by
          filter_upwards with s hs
          rw [Set.uIoc_of_le zero_le_one] at hs
          have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
          have hdC : 1 + (s : ℂ) ^ 2 ≠ 0 := by
            have : 1 + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
            rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
          have hg := congrArg ((2 : ℂ) * (s : ℂ) ^ u * ·)
            (geom_alt_decomp (q := (s : ℂ) ^ 2) hdC R)
          have hp : ∀ r : ℕ, (s : ℂ) ^ u * ((s : ℂ) ^ 2) ^ r = (s : ℂ) ^ (u + 2 * (r : ℂ)) :=
            fun r => by
              rw [← pow_mul, Complex.cpow_add _ _ hsC, show (2 * (r : ℂ)) = ((2 * r : ℕ) : ℂ) by
                push_cast; rfl, Complex.cpow_natCast]
          simp only [mul_one_div, mul_add, Finset.mul_sum] at hg
          rw [hg]
          congr 1
          · exact Finset.sum_congr rfl fun r _ => by rw [← hp r]; ring
          · rw [← hp R]; ring
        rw [intervalIntegral.integral_congr_ae hae,
          intervalIntegral.integral_add
            ((IntervalIntegrable.sum (Finset.range R)
              (f := fun r (s : ℝ) => (2 : ℂ) * (-1 : ℂ) ^ r * (s : ℂ) ^ (u + 2 * (r : ℂ)))
              fun r _ => (hint_t r).const_mul _).congr fun s _ => by simp)
            ((hint_r R).const_mul _),
          intervalIntegral.integral_finsetSum fun r _ => (hint_t r).const_mul _,
          intervalIntegral.integral_const_mul]
        have hs : (∑ r ∈ Finset.range R,
              ∫ s in (0 : ℝ)..1, (2 : ℂ) * (-1 : ℂ) ^ r * (s : ℂ) ^ (u + 2 * (r : ℂ))) =
            (2 : ℂ) * ∑ r ∈ Finset.range R, (-1 : ℂ) ^ r / (2 * (r : ℂ) + 1 + u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by
            rw [intervalIntegral.integral_const_mul,
              integral_cpow (Or.inl (by simp; linarith)),
              Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
              Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith),
              sub_zero, show u + 2 * (r : ℂ) + 1 = 2 * (r : ℂ) + 1 + u by ring]
            ring
        rw [hs]; ring
      rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_neg, norm_one, one_pow,
        mul_one]
      have hdom_int : IntervalIntegrable (fun s : ℝ => s ^ (u.re + 2 * (R : ℝ)))
          MeasureTheory.volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hle : ‖∫ s in (0 : ℝ)..1, (s : ℂ) ^ (u + 2 * (R : ℂ)) / (1 + (s : ℂ) ^ 2)‖ ≤
          ∫ s in (0 : ℝ)..1, s ^ (u.re + 2 * (R : ℝ)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hdom_int
        filter_upwards with s hs
        have hd : 1 + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hd, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hre : (u + 2 * (R : ℂ)).re = u.re + 2 * (R : ℝ) := by simp
        rw [hre]
        exact div_le_self (Real.rpow_pos_of_pos hs.1 _).le (by nlinarith [sq_nonneg s])
      rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
        sub_zero] at hle
      calc 2 * ‖∫ s in (0 : ℝ)..1, (s : ℂ) ^ (u + 2 * (R : ℂ)) / (1 + (s : ℂ) ^ 2)‖
          ≤ 2 * (1 / (u.re + 2 * (R : ℝ) + 1)) := mul_le_mul_of_nonneg_left hle (by norm_num)
        _ = 2 / (u.re + 2 * (R : ℝ) + 1) := by ring
    · exact tendsto_const_nhds.div_atTop
        ((Filter.tendsto_atTop_add_const_left _ (u.re + 1)
          (tendsto_natCast_atTop_atTop.const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))).congr fun R => by ring)
  rw [hrefl, hbeta_eq]
  have h1 := hcpow_pf (-z) (by simp; linarith)
  have h2 := hcpow_pf z (by linarith)
  refine (h1.add h2).congr fun R => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => by rw [sub_eq_add_neg]; ring

private lemma real_sec_mittag_leffler {a : ℝ} (ha : -1 < a)
    (hodd : ∀ r : ℕ, a ≠ 2 * (r : ℝ) + 1) :
    Real.cos (Real.pi / 2 * a) ≠ 0 ∧
    Filter.Tendsto
      (fun R : ℕ => 2 * ∑ r ∈ Finset.range R,
        (-1 : ℝ) ^ r * (1 / (2 * (r : ℝ) + 1 - a) + 1 / (2 * (r : ℝ) + 1 + a)))
      Filter.atTop (nhds (Real.pi / Real.cos (Real.pi / 2 * a))) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((a + 1) / 2)
  have hstep : ∀ (k : ℕ) (u : ℝ), -1 < u → u < 2 * (k : ℝ) + 1 →
      (∀ r : ℕ, u ≠ 2 * (r : ℝ) + 1) →
      Real.cos (Real.pi / 2 * u) ≠ 0 ∧
      Filter.Tendsto
        (fun R : ℕ => 2 * ∑ r ∈ Finset.range R,
          (-1 : ℝ) ^ r * (1 / (2 * (r : ℝ) + 1 - u) + 1 / (2 * (r : ℝ) + 1 + u)))
        Filter.atTop (nhds (Real.pi / Real.cos (Real.pi / 2 * u))) := by
    intro k
    induction k with
    | zero =>
      intro a ha1 ha2 _
      simp only [Nat.cast_zero, mul_zero, zero_add] at ha2
      have hcos_pos : 0 < Real.cos (Real.pi / 2 * a) :=
        Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      refine ⟨hcos_pos.ne', ?_⟩
      have hc := (Complex.continuous_re.continuousAt.tendsto).comp
        (cpow_beta_mittag_leffler (z := (a : ℂ)) (by simp [abs_lt, ha1, ha2]))
      have htarget : ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * (a : ℂ) / 2)).re =
          Real.pi / Real.cos (Real.pi / 2 * a) := by
        have harg : (Real.pi : ℂ) * (a : ℂ) / 2 = ((Real.pi / 2 * a : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, ← Complex.ofReal_cos, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [htarget] at hc
      refine hc.congr fun R => ?_
      have hterm : ((2 : ℂ) * ∑ r ∈ Finset.range R,
          (-1 : ℂ) ^ r * (1 / (2 * (r : ℂ) + 1 - (a : ℂ)) +
            1 / (2 * (r : ℂ) + 1 + (a : ℂ)))) =
          ((2 * ∑ r ∈ Finset.range R,
            (-1 : ℝ) ^ r * (1 / (2 * (r : ℝ) + 1 - a) +
              1 / (2 * (r : ℝ) + 1 + a)) : ℝ) : ℂ) := by
        push_cast; rfl
      simp only [Function.comp_apply, hterm, Complex.ofReal_re]
    | succ k ih =>
      intro a ha1 ha2 hno
      by_cases hlt : a < 2 * (k : ℝ) + 1
      · exact ih a ha1 hlt hno
      · have hgt : 2 * (k : ℝ) + 1 < a := lt_of_le_of_ne (le_of_not_gt hlt) (hno k).symm
        set b : ℝ := a - 2
        have hb1 : -1 < b := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; simp only [b]; linarith
        have hb2 : b < 2 * (k : ℝ) + 1 := by
          simp only [b]; push_cast at ha2; linarith
        have hbno : ∀ r : ℕ, b ≠ 2 * (r : ℝ) + 1 := fun r hr => by
          have := hno (r + 1); apply this; simp only [b] at hr; push_cast; linarith
        obtain ⟨hcb, htb⟩ := ih b hb1 hb2 hbno
        have hcos : Real.cos (Real.pi / 2 * a) = -Real.cos (Real.pi / 2 * b) := by
          have : Real.pi / 2 * a = Real.pi / 2 * b + Real.pi := by simp only [b]; ring
          rw [this, Real.cos_add_pi]
        refine ⟨by rw [hcos]; exact neg_ne_zero.mpr hcb, ?_⟩
        rw [← Filter.tendsto_add_atTop_iff_nat 1]
        have htel : ∀ R : ℕ,
            (2 * ∑ r ∈ Finset.range (R + 1),
              (-1 : ℝ) ^ r * (1 / (2 * (r : ℝ) + 1 - a) + 1 / (2 * (r : ℝ) + 1 + a))) =
            -(2 * ∑ r ∈ Finset.range (R + 1),
              (-1 : ℝ) ^ r * (1 / (2 * (r : ℝ) + 1 - b) + 1 / (2 * (r : ℝ) + 1 + b))) +
            2 * (-1 : ℝ) ^ R *
              (1 / (2 * (R : ℝ) + 1 - b) + 1 / (2 * (R : ℝ) + 3 + b)) := fun R => by
          have hs1 := Finset.sum_range_succ'
            (fun r : ℕ => (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1 - a)) R
          have hs2 := Finset.sum_range_succ
            (fun r : ℕ => (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1 - b)) R
          have hs3 := Finset.sum_range_succ'
            (fun r : ℕ => (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1 + b)) R
          have hs4 := Finset.sum_range_succ
            (fun r : ℕ => (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1 + a)) R
          have hm1 : ∑ r ∈ Finset.range R, (-1 : ℝ) ^ (r + 1) / (2 * ((r + 1 : ℕ) : ℝ) + 1 - a) =
              -(∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1 - b)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => by
              rw [pow_succ (-1 : ℝ),
                show 2 * ((r + 1 : ℕ) : ℝ) + 1 - a = 2 * (r : ℝ) + 1 - b by
                  simp only [b]; push_cast; ring]
              ring
          have hm2 : ∑ r ∈ Finset.range R, (-1 : ℝ) ^ (r + 1) / (2 * ((r + 1 : ℕ) : ℝ) + 1 + b) =
              -(∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1 + a)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => by
              rw [pow_succ (-1 : ℝ),
                show 2 * ((r + 1 : ℕ) : ℝ) + 1 + b = 2 * (r : ℝ) + 1 + a by
                  simp only [b]; push_cast; ring]
              ring
          have hc0 : 1 / (1 - a) + 1 / (1 + b) = 0 := by
            have hd : 1 + b ≠ 0 := by linarith
            rw [show 1 - a = -(1 + b) by simp only [b]; ring, div_neg, neg_add_cancel]
          have hda : 2 * (R : ℝ) + 1 + a = 2 * (R : ℝ) + 3 + b := by simp only [b]; ring
          simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add] at hs1 hs3
          rw [hm1] at hs1
          rw [hm2] at hs3
          rw [hda] at hs4
          simp only [mul_add, Finset.sum_add_distrib, mul_one_div]
          rw [hs1, hs2, hs3, hs4]
          linear_combination 2 * hc0
        have hrem : Filter.Tendsto
            (fun R : ℕ => 2 * (-1 : ℝ) ^ R *
              (1 / (2 * (R : ℝ) + 1 - b) + 1 / (2 * (R : ℝ) + 3 + b)))
            Filter.atTop (nhds 0) := by
          have hr1 : Filter.Tendsto (fun R : ℕ => 1 / |2 * (R : ℝ) + 1 - b|)
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_abs_atTop_atTop.comp
              ((Filter.tendsto_atTop_add_const_right _ (1 - b)
                (tendsto_natCast_atTop_atTop.const_mul_atTop
                  (by norm_num : (0 : ℝ) < 2))).congr fun R => by ring))
          have hr2 : Filter.Tendsto (fun R : ℕ => 1 / |2 * (R : ℝ) + 3 + b|)
              Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_abs_atTop_atTop.comp
              ((Filter.tendsto_atTop_add_const_right _ (3 + b)
                (tendsto_natCast_atTop_atTop.const_mul_atTop
                  (by norm_num : (0 : ℝ) < 2))).congr fun R => by ring))
          refine squeeze_zero_norm (fun R => ?_) (by simpa using (hr1.add hr2).const_mul 2)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_pow, abs_neg, abs_one, one_pow, mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (abs_add_le _ _).trans ?_
          simp only [one_div, abs_inv]; exact le_rfl
        simp_rw [htel]
        rw [hcos, div_neg]
        simpa using ((htb.comp (Filter.tendsto_add_atTop_nat 1)).neg).add hrem
  exact hstep (M + 1) a ha (by push_cast; linarith) hodd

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
  intro x t ht hx hne
  set a : ℝ := 1 / t - x
  have ha : -1 < a := by simp only [a]; linarith
  have hodd : ∀ r : ℕ, a ≠ 2 * (r : ℝ) + 1 := fun r hr => by
    apply hne (2 * r + 1)
    have h1 : 1 / t = x + 2 * (r : ℝ) + 1 := by simp only [a] at hr; linarith
    have h2 : (x + 2 * (r : ℝ) + 1) * t = 1 := by rw [← h1, one_div_mul_cancel ht.ne']
    push_cast; linarith
  have hg : 0 < 1 - x * t + t := by
    have : 1 - x * t + t = t * (a + 1) := by simp only [a]; field_simp
    rw [this]; exact mul_pos ht (by linarith)
  have hrew : ∀ u : ℝ, Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u) =
      2 * Real.exp (-(1 - x * t + t) * u) / (1 + Real.exp (-2 * t * u)) :=
    borel_integrand_eq (abs_of_pos ht).symm rfl
  obtain ⟨hint, hlap⟩ := laplace_geom_tendsto hg ht
  obtain ⟨hcos, hsec⟩ := real_sec_mittag_leffler ha hodd
  have hpf := balaResummation_partial_fractions.1 x t ht.ne' hne
  simp_rw [hrew]
  refine ⟨hint, hcos, ?_⟩
  have hdiff_lim := hpf.sub hlap
  have hsec_mul := hsec.const_mul (-(1 / t))
  have hcongr : ∀ R : ℕ,
      (2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (1 - (x + 2 * (r : ℝ) + 1) * t)) -
      (2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (1 - x * t + t + 2 * (r : ℝ) * t)) =
      -(1 / t) * (2 * ∑ r ∈ Finset.range R,
        (-1 : ℝ) ^ r * (1 / (2 * (r : ℝ) + 1 - a) + 1 / (2 * (r : ℝ) + 1 + a))) := fun R => by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [← mul_assoc]
    have hd1 : 1 - (x + 2 * (r : ℝ) + 1) * t = -t * (2 * (r : ℝ) + 1 - a) := by
      simp only [a]; field_simp; ring
    have hd2 : 1 - x * t + t + 2 * (r : ℝ) * t = t * (2 * (r : ℝ) + 1 + a) := by
      simp only [a]; field_simp; ring
    have hne1 : 2 * (r : ℝ) + 1 - a ≠ 0 := sub_ne_zero.mpr (hodd r).symm
    have hne2 : 2 * (r : ℝ) + 1 + a ≠ 0 := by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
    have htne : t ≠ 0 := ht.ne'
    rw [hd1, hd2]; field_simp; ring
  simp_rw [hcongr] at hdiff_lim
  rw [tendsto_nhds_unique hdiff_lim hsec_mul]
  field_simp

private lemma integral_exp_mul_cos_Ioi {c : ℝ} (hc : 0 < c) (v : ℝ) :
    MeasureTheory.IntegrableOn (fun w : ℝ => Real.exp (-c * w) * Real.cos (v * w)) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0 : ℝ), Real.exp (-c * w) * Real.cos (v * w)) = c / (c ^ 2 + v ^ 2) := by
  have hden : 0 < c ^ 2 + v ^ 2 := by positivity
  have hint : MeasureTheory.IntegrableOn
      (fun w : ℝ => Real.exp (-c * w) * Real.cos (v * w)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  refine ⟨hint, ?_⟩
  let F : ℝ → ℝ := fun w =>
    Real.exp (-c * w) * (-c * Real.cos (v * w) + v * Real.sin (v * w)) / (c ^ 2 + v ^ 2)
  have hderiv : ∀ w ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (Real.exp (-c * w) * Real.cos (v * w)) w := fun w _ => by
    have he : HasDerivAt (fun y : ℝ => Real.exp (-c * y)) (-c * Real.exp (-c * w)) w := by
      have h := (Real.hasDerivAt_exp (-c * w)).comp w ((hasDerivAt_id w).const_mul (-c))
      exact h.congr_deriv (by ring)
    have hc1 : HasDerivAt (fun y : ℝ => -c * Real.cos (v * y)) (c * v * Real.sin (v * w)) w := by
      have h := (Real.hasDerivAt_cos (v * w)).comp w ((hasDerivAt_id w).const_mul v)
      exact (h.const_mul (-c)).congr_deriv (by ring)
    have hs1 : HasDerivAt (fun y : ℝ => v * Real.sin (v * y)) (v ^ 2 * Real.cos (v * w)) w := by
      have h := (Real.hasDerivAt_sin (v * w)).comp w ((hasDerivAt_id w).const_mul v)
      exact (h.const_mul v).congr_deriv (by ring)
    have hcs : HasDerivAt (fun y : ℝ => -c * Real.cos (v * y) + v * Real.sin (v * y))
        (c * v * Real.sin (v * w) + v ^ 2 * Real.cos (v * w)) w := hc1.add hs1
    have htot := (he.mul hcs).div_const (c ^ 2 + v ^ 2)
    refine htot.congr_deriv ?_
    have hd : c ^ 2 + v ^ 2 ≠ 0 := hden.ne'
    field_simp; ring
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun w : ℝ => Real.exp (-c * w)) Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)).congr fun w => by
        simp [neg_mul]
    refine squeeze_zero_norm
      (a := fun w => (c + |v|) / (c ^ 2 + v ^ 2) * Real.exp (-c * w))
      (fun w => ?_) (by simpa using hexp.const_mul ((c + |v|) / (c ^ 2 + v ^ 2)))
    simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos hden]
    have hnum : |-c * Real.cos (v * w) + v * Real.sin (v * w)| ≤ c + |v| := by
      calc |-c * Real.cos (v * w) + v * Real.sin (v * w)|
          ≤ |-c * Real.cos (v * w)| + |v * Real.sin (v * w)| := abs_add_le _ _
        _ = c * |Real.cos (v * w)| + |v| * |Real.sin (v * w)| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hc]
        _ ≤ c * 1 + |v| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hc.le)
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg v))
        _ = c + |v| := by ring
    calc Real.exp (-c * w) * |-c * Real.cos (v * w) + v * Real.sin (v * w)| / (c ^ 2 + v ^ 2)
        ≤ Real.exp (-c * w) * (c + |v|) / (c ^ 2 + v ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le) hden.le
      _ = (c + |v|) / (c ^ 2 + v ^ 2) * Real.exp (-c * w) := by ring
  have hFcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (by simp only [F]; fun_prop : Continuous F).continuousWithinAt
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hFcont hderiv hint htend]
  simp only [F, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, one_mul, add_zero]
  ring

private lemma fourier_sech_integral (v : ℝ) :
    MeasureTheory.IntegrableOn
      (fun w : ℝ => Real.cos (v * w) / Real.cosh (Real.pi * w / 2)) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0 : ℝ), Real.cos (v * w) / Real.cosh (Real.pi * w / 2)) =
      (Real.cosh v)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : ∀ w : ℝ, Real.cos (v * w) / Real.cosh (Real.pi * w / 2) =
      2 * Real.cos (v * w) * Real.exp (-(Real.pi / 2) * w) /
        (1 + Real.exp (-Real.pi * w)) := fun w => by
    rw [Real.cosh_eq, show Real.pi * w / 2 = Real.pi / 2 * w by ring,
      show Real.exp (-(Real.pi / 2 * w)) =
        Real.exp (Real.pi / 2 * w) * Real.exp (-Real.pi * w) by
        rw [← Real.exp_add]; congr 1; ring]
    have h1 : Real.exp (Real.pi / 2 * w) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : 1 + Real.exp (-Real.pi * w) ≠ 0 := by positivity
    rw [show -(Real.pi / 2) * w = -(Real.pi / 2 * w) by ring,
      Real.exp_neg (Real.pi / 2 * w)]
    field_simp
  have hint_c : ∀ r : ℕ, MeasureTheory.IntegrableOn
      (fun w : ℝ => Real.exp (-((2 * (r : ℝ) + 1) * Real.pi / 2) * w) * Real.cos (v * w))
      (Set.Ioi 0) := fun r =>
    (integral_exp_mul_cos_Ioi (by positivity) v).1
  have hint_r : ∀ r : ℕ, MeasureTheory.IntegrableOn
      (fun w : ℝ => Real.exp (-((2 * (r : ℝ) + 1) * Real.pi / 2) * w) * Real.cos (v * w) /
        (1 + Real.exp (-Real.pi * w))) (Set.Ioi 0) := fun r => by
    refine (integrableOn_exp_mul_Ioi
      (neg_lt_zero.mpr (show (0 : ℝ) < (2 * (r : ℝ) + 1) * Real.pi / 2 by positivity)) 0).mono'
      (Continuous.div (by continuity) (by continuity) fun w => by positivity).aestronglyMeasurable
      ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w _
    have hdpos : 0 < 1 + Real.exp (-Real.pi * w) := by linarith [Real.exp_pos (-Real.pi * w)]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hdpos]
    exact (div_le_self (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (by linarith [Real.exp_pos (-Real.pi * w)])).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
  have hint0 : MeasureTheory.IntegrableOn
      (fun w : ℝ => Real.cos (v * w) / Real.cosh (Real.pi * w / 2)) (Set.Ioi 0) := by
    refine MeasureTheory.IntegrableOn.congr_fun ((hint_r 0).const_mul 2)
      (fun w _ => ?_) measurableSet_Ioi
    rw [hrew w]; simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; ring
  refine ⟨hint0, ?_⟩
  let S : ℕ → ℝ := fun R => 2 * ∑ r ∈ Finset.range R,
    (-1 : ℝ) ^ r * (((2 * (r : ℝ) + 1) * Real.pi / 2) /
      (((2 * (r : ℝ) + 1) * Real.pi / 2) ^ 2 + v ^ 2))
  have hlim1 : Filter.Tendsto S Filter.atTop
      (nhds (∫ w in Set.Ioi (0 : ℝ), Real.cos (v * w) / Real.cosh (Real.pi * w / 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun R : ℕ => 4 / ((2 * (R : ℝ) + 1) * Real.pi))
      (fun _ => norm_nonneg _) (fun R => ?_) ?_
    · rw [norm_sub_rev]
      have hdiff : (∫ w in Set.Ioi (0 : ℝ), Real.cos (v * w) / Real.cosh (Real.pi * w / 2)) -
          S R = 2 * (-1 : ℝ) ^ R * ∫ w in Set.Ioi (0 : ℝ),
            Real.exp (-((2 * (R : ℝ) + 1) * Real.pi / 2) * w) * Real.cos (v * w) /
              (1 + Real.exp (-Real.pi * w)) := by
        have hpt : ∀ w : ℝ, Real.cos (v * w) / Real.cosh (Real.pi * w / 2) =
            (∑ r ∈ Finset.range R, 2 * (-1 : ℝ) ^ r *
              (Real.exp (-((2 * (r : ℝ) + 1) * Real.pi / 2) * w) * Real.cos (v * w))) +
            2 * (-1 : ℝ) ^ R *
              (Real.exp (-((2 * (R : ℝ) + 1) * Real.pi / 2) * w) * Real.cos (v * w) /
                (1 + Real.exp (-Real.pi * w))) := fun w => by
          rw [hrew w]
          have hg := congrArg (2 * Real.cos (v * w) * Real.exp (-(Real.pi / 2) * w) * ·)
            (geom_alt_decomp (q := Real.exp (-Real.pi * w)) (by positivity) R)
          have hp : ∀ r : ℕ, Real.exp (-(Real.pi / 2) * w) * Real.exp (-Real.pi * w) ^ r =
              Real.exp (-((2 * (r : ℝ) + 1) * Real.pi / 2) * w) := fun r => by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          simp only [mul_one_div, mul_add, Finset.mul_sum] at hg
          rw [hg]
          congr 1
          · exact Finset.sum_congr rfl fun r _ => by
              calc 2 * Real.cos (v * w) * Real.exp (-(Real.pi / 2) * w) *
                    ((-1 : ℝ) ^ r * Real.exp (-Real.pi * w) ^ r)
                  = 2 * (-1 : ℝ) ^ r * ((Real.exp (-(Real.pi / 2) * w) *
                      Real.exp (-Real.pi * w) ^ r) * Real.cos (v * w)) := by ring
                _ = _ := by rw [hp r]
          · calc 2 * Real.cos (v * w) * Real.exp (-(Real.pi / 2) * w) *
                  ((-1 : ℝ) ^ R * Real.exp (-Real.pi * w) ^ R / (1 + Real.exp (-Real.pi * w)))
                = 2 * (-1 : ℝ) ^ R * (((Real.exp (-(Real.pi / 2) * w) *
                    Real.exp (-Real.pi * w) ^ R) * Real.cos (v * w)) /
                    (1 + Real.exp (-Real.pi * w))) := by ring
              _ = _ := by rw [hp R]
        simp_rw [hpt]
        rw [MeasureTheory.integral_add
            (MeasureTheory.integrable_finsetSum _ fun r _ => (hint_c r).const_mul _)
            ((hint_r R).const_mul _),
          MeasureTheory.integral_finsetSum _ fun r _ => (hint_c r).const_mul _,
          MeasureTheory.integral_const_mul]
        have hs : (∑ r ∈ Finset.range R, ∫ w in Set.Ioi (0 : ℝ), 2 * (-1 : ℝ) ^ r *
              (Real.exp (-((2 * (r : ℝ) + 1) * Real.pi / 2) * w) * Real.cos (v * w))) = S R := by
          simp only [S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by
            rw [MeasureTheory.integral_const_mul,
              (integral_exp_mul_cos_Ioi (by positivity) v).2]; ring
        rw [hs]; ring
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_pow, abs_neg, abs_one, one_pow, mul_one]
      set cR : ℝ := (2 * (R : ℝ) + 1) * Real.pi / 2
      have hcR : 0 < cR := by positivity
      have hle : ‖∫ w in Set.Ioi (0 : ℝ), Real.exp (-cR * w) * Real.cos (v * w) /
            (1 + Real.exp (-Real.pi * w))‖ ≤
          ∫ w in Set.Ioi (0 : ℝ), Real.exp (-cR * w) := by
        refine MeasureTheory.norm_integral_le_of_norm_le
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hcR) 0) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w _
        have hdpos : 0 < 1 + Real.exp (-Real.pi * w) := by linarith [Real.exp_pos (-Real.pi * w)]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hdpos]
        exact (div_le_self (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
          (by linarith [Real.exp_pos (-Real.pi * w)])).trans
          (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      rw [Real.norm_eq_abs] at hle
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hcR) 0] at hle
      have hcr_eq : -Real.exp (-cR * 0) / -cR = 1 / cR := by
        have : cR ≠ 0 := hcR.ne'; simp only [mul_zero, Real.exp_zero]; field_simp
      rw [hcr_eq] at hle
      calc 2 * |∫ w in Set.Ioi (0 : ℝ), Real.exp (-cR * w) * Real.cos (v * w) /
            (1 + Real.exp (-Real.pi * w))|
          ≤ 2 * (1 / cR) := mul_le_mul_of_nonneg_left hle (by norm_num)
        _ = 4 / ((2 * (R : ℝ) + 1) * Real.pi) := by simp only [cR]; field_simp; norm_num
    · exact tendsto_const_nhds.div_atTop
        ((Filter.tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))).atTop_mul_const hpi)
  have hlim2 : Filter.Tendsto S Filter.atTop (nhds (Real.cosh v)⁻¹) := by
    set a : ℝ := 2 * v / Real.pi
    have hz : |(Complex.I * (a : ℂ)).re| < 1 := by simp
    have hc := ((Complex.continuous_re.continuousAt.tendsto).comp
      (cpow_beta_mittag_leffler hz)).const_mul (1 / Real.pi)
    have htarget : 1 / Real.pi *
        ((Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * (Complex.I * (a : ℂ)) / 2)).re =
        (Real.cosh v)⁻¹ := by
      have harg : (Real.pi : ℂ) * (Complex.I * (a : ℂ)) / 2 = (v : ℂ) * Complex.I := by
        simp only [a]
        have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
        push_cast; field_simp
      rw [harg, Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_div,
        Complex.ofReal_re]
      field_simp
    rw [htarget] at hc
    refine hc.congr fun R => ?_
    simp only [Function.comp_apply, S]
    have hsum : ((2 : ℂ) * ∑ r ∈ Finset.range R, (-1 : ℂ) ^ r *
        (1 / (2 * (r : ℂ) + 1 - Complex.I * (a : ℂ)) +
          1 / (2 * (r : ℂ) + 1 + Complex.I * (a : ℂ)))) =
        ((2 * ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r *
          (2 * (2 * (r : ℝ) + 1) / ((2 * (r : ℝ) + 1) ^ 2 + a ^ 2)) : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      set b : ℝ := 2 * (r : ℝ) + 1
      have hb : 0 < b := by positivity
      have hd1 : (b : ℂ) - Complex.I * (a : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.re h; simp at this; linarith
      have hd2 : (b : ℂ) + Complex.I * (a : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.re h; simp at this; linarith
      have hprod : ((b : ℂ) - Complex.I * (a : ℂ)) * ((b : ℂ) + Complex.I * (a : ℂ)) =
          (b : ℂ) ^ 2 + (a : ℂ) ^ 2 := by
        calc ((b : ℂ) - Complex.I * (a : ℂ)) * ((b : ℂ) + Complex.I * (a : ℂ))
            = (b : ℂ) ^ 2 - Complex.I ^ 2 * (a : ℂ) ^ 2 := by ring
          _ = (b : ℂ) ^ 2 + (a : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      have hd3 : (b : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by rw [← hprod]; exact mul_ne_zero hd1 hd2
      have hbC : (2 : ℂ) * (r : ℂ) + 1 = (b : ℂ) := by simp [b]
      rw [hbC, div_add_div _ _ hd1 hd2, hprod]
      congr 1; ring
    rw [hsum, Complex.ofReal_re, ← mul_assoc, mul_comm (1 / Real.pi) 2, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [a]
    have hpne : Real.pi ≠ 0 := hpi.ne'
    have hd1 : ((2 * (r : ℝ) + 1) * Real.pi / 2) ^ 2 + v ^ 2 ≠ 0 := by positivity
    have hd2 : (2 * (r : ℝ) + 1) ^ 2 + (2 * v / Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp
  exact tendsto_nhds_unique hlim1 hlim2

private lemma integral_pow_mul_exp_Ioi {c : ℝ} (hc : 0 < c) (n : ℕ) :
    MeasureTheory.IntegrableOn (fun w : ℝ => w ^ n * Real.exp (-c * w)) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0 : ℝ), w ^ n * Real.exp (-c * w)) = (n.factorial : ℝ) / c ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0, ?_⟩
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]; simp [one_div]
  | succ n ih =>
    have hpow_exp : Filter.Tendsto (fun u : ℝ => u ^ (n + 1) * Real.exp (-u))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero'
        (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu; positivity)
        (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
            have hs : u ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) ≤ Real.exp u :=
              (Finset.single_le_sum (f := fun i => u ^ i / (i.factorial : ℝ))
                (fun _ _ => by positivity)
                (Finset.mem_range.mpr (Nat.lt_succ_self (n + 2)))).trans
                (Real.sum_le_exp_of_nonneg hu.le (n + 3))
            change u ^ (n + 1) * Real.exp (-u) ≤ (((n + 2).factorial : ℕ) : ℝ) / u
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) hu]
            have hf : 0 < (((n + 2).factorial : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.factorial_pos _)
            have hm := (div_le_iff₀ hf).mp hs
            rw [pow_succ u (n + 1)] at hm; nlinarith)
        (tendsto_const_nhds (x := (((n + 2).factorial : ℕ) : ℝ)).div_atTop Filter.tendsto_id)
    have htend : Filter.Tendsto (fun w : ℝ => w ^ (n + 1) * Real.exp (-c * w))
        Filter.atTop (nhds 0) := by
      have h0 := hpow_exp
      have h1 := (h0.comp (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)).const_mul
        (1 / c ^ (n + 1))
      simp only [mul_zero] at h1
      refine h1.congr fun w => ?_
      simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
      have hcne : c ^ (n + 1) ≠ 0 := pow_ne_zero _ hc.ne'
      field_simp
    have hint : MeasureTheory.IntegrableOn
        (fun w : ℝ => w ^ (n + 1) * Real.exp (-c * w)) (Set.Ioi 0) := by
      have hev := hpow_exp.eventually
        (Metric.ball_mem_nhds 0 one_pos)
      obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp hev
      set B : ℝ := max (2 * A / c) 1
      have hB : 0 < B := lt_max_of_lt_right one_pos
      have hdom : MeasureTheory.IntegrableOn
          (fun w : ℝ => max (B ^ (n + 1)) ((2 / c) ^ (n + 1)) * Real.exp (-(c / 2) * w))
          (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).const_mul _
      refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Set.mem_Ioi] at hw
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hw _) (Real.exp_pos _))]
      by_cases hwB : w ≤ B
      · calc w ^ (n + 1) * Real.exp (-c * w)
            ≤ B ^ (n + 1) * Real.exp (-(c / 2) * w) := mul_le_mul
              (pow_le_pow_left₀ hw.le hwB _)
              (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (pow_nonneg hB.le _)
          _ ≤ max (B ^ (n + 1)) ((2 / c) ^ (n + 1)) * Real.exp (-(c / 2) * w) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      · have hgt : B < w := lt_of_not_ge hwB
        have hcw : A ≤ c / 2 * w := by
          have : 2 * A / c ≤ w := (le_max_left _ _).trans hgt.le
          have hm := mul_le_mul_of_nonneg_left this (half_pos hc).le
          have hsimp : c / 2 * (2 * A / c) = A := by field_simp
          linarith
        have hlt1 : (c / 2 * w) ^ (n + 1) * Real.exp (-(c / 2 * w)) ≤ 1 := by
          have h := hA (c / 2 * w) hcw
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
          exact h.le
        have hfact : w ^ (n + 1) * Real.exp (-c * w) =
            (2 / c) ^ (n + 1) * ((c / 2 * w) ^ (n + 1) * Real.exp (-(c / 2 * w))) *
              Real.exp (-(c / 2) * w) := by
          rw [mul_pow, show Real.exp (-c * w) =
            Real.exp (-(c / 2 * w)) * Real.exp (-(c / 2) * w) by
            rw [← Real.exp_add]; congr 1; ring]
          have hcne : c ≠ 0 := hc.ne'
          have h2c : (2 / c) ^ (n + 1) * (c / 2) ^ (n + 1) = 1 := by
            rw [← mul_pow, show 2 / c * (c / 2) = 1 by field_simp, one_pow]
          calc w ^ (n + 1) * (Real.exp (-(c / 2 * w)) * Real.exp (-(c / 2) * w))
              = ((2 / c) ^ (n + 1) * (c / 2) ^ (n + 1)) * w ^ (n + 1) *
                  Real.exp (-(c / 2 * w)) * Real.exp (-(c / 2) * w) := by rw [h2c]; ring
            _ = _ := by ring
        rw [hfact]
        calc (2 / c) ^ (n + 1) * ((c / 2 * w) ^ (n + 1) * Real.exp (-(c / 2 * w))) *
              Real.exp (-(c / 2) * w)
            ≤ (2 / c) ^ (n + 1) * 1 * Real.exp (-(c / 2) * w) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlt1 (by positivity)) (Real.exp_pos _).le
          _ ≤ max (B ^ (n + 1)) ((2 / c) ^ (n + 1)) * Real.exp (-(c / 2) * w) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    refine ⟨hint, ?_⟩
    let F : ℝ → ℝ := fun w => -(w ^ (n + 1) * Real.exp (-c * w)) / c
    have hF_deriv : ∀ w ∈ Set.Ioi (0 : ℝ),
        HasDerivAt F (w ^ (n + 1) * Real.exp (-c * w) -
          ((n + 1 : ℕ) : ℝ) / c * (w ^ n * Real.exp (-c * w))) w := fun w _ => by
      have hp := hasDerivAt_pow (n + 1) w
      have he : HasDerivAt (fun y : ℝ => Real.exp (-c * y)) (-c * Real.exp (-c * w)) w := by
        have h := (Real.hasDerivAt_exp (-c * w)).comp w ((hasDerivAt_id w).const_mul (-c))
        exact h.congr_deriv (by ring)
      have htot := ((hp.mul he).neg).div_const c
      refine htot.congr_deriv ?_
      simp only [Nat.add_sub_cancel, pow_succ w n]
      have hcne : c ≠ 0 := hc.ne'
      field_simp; ring
    have hF_tend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      simpa [F, neg_div] using (htend.div_const c).neg
    have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 :=
      (by simp only [F]; fun_prop : Continuous F).continuousWithinAt
    have hsub := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv
      (hint.sub (ih.1.const_mul _)) hF_tend
    simp only [F, zero_pow (Nat.succ_ne_zero n), zero_mul, neg_zero, zero_div, sub_zero] at hsub
    rw [MeasureTheory.integral_sub hint (ih.1.const_mul _),
      MeasureTheory.integral_const_mul, ih.2] at hsub
    have heq : (∫ w in Set.Ioi (0 : ℝ), w ^ (n + 1) * Real.exp (-c * w)) =
        ((n + 1 : ℕ) : ℝ) / c * ((n.factorial : ℝ) / c ^ (n + 1)) := by linarith
    rw [heq, Nat.factorial_succ, Nat.cast_mul, pow_succ c (n + 1)]
    have hcne : c ≠ 0 := hc.ne'
    field_simp

private lemma cos_even_taylor_bound (m : ℕ) (y : ℝ) :
    |Real.cos y - ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * y ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
      |y| ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) := by
  have hgen : ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u →
      |Real.cos u - ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
        u ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) := by
    intro n
    have hstep : ∀ (f g : ℝ → ℝ) (k : ℕ),
        f 0 = 0 → Continuous g →
        (∀ t : ℝ, HasDerivAt f (g t) t) →
        (∀ t : ℝ, 0 ≤ t → |g t| ≤ t ^ k / (k.factorial : ℝ)) →
        ∀ t : ℝ, 0 ≤ t → |f t| ≤ t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      intro f g k hf0 hcg hfg hgb t ht
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hfg x)
        (hcg.intervalIntegrable 0 t)
      rw [hf0, sub_zero] at hint
      rw [← hint]
      have hle : ‖∫ x in (0 : ℝ)..t, g x‖ ≤ ∫ x in (0 : ℝ)..t, x ^ k / (k.factorial : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le ht
          (by filter_upwards with x hx
              rw [Real.norm_eq_abs]; exact hgb x hx.1.le)
          (((continuous_pow k).div_const _).intervalIntegrable 0 t)
      have hiv : ∫ x in (0 : ℝ)..t, x ^ k / (k.factorial : ℝ) =
          t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k),
          sub_zero, div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ)]
        push_cast; ring
      rwa [Real.norm_eq_abs, hiv] at hle
    induction n with
    | zero =>
      intro u hu
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, one_mul,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
      have hsin : ∀ t : ℝ, 0 ≤ t → |Real.sin t| ≤ t ^ 1 / ((1 : ℕ).factorial : ℝ) := fun t ht => by
        have h : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
        rw [abs_of_nonneg ht] at h
        simpa using h
      have h1 : ∀ t : ℝ, HasDerivAt (fun x => Real.cos x - 1) (-Real.sin t) t := fun t => by
        simpa using (Real.hasDerivAt_cos t).sub_const 1
      exact hstep (fun x => Real.cos x - 1) (fun x => -Real.sin x) 1
        (by simp) (by continuity) h1 (fun t ht => by rw [abs_neg]; exact hsin t ht) u hu
    | succ n ih =>
      intro u hu
      let Rsin : ℝ → ℝ := fun x => Real.sin x - ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
      let Rcos0 : ℝ → ℝ := fun x => Real.cos x - ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)
      let Rcos1 : ℝ → ℝ := fun x => Real.cos x - ∑ j ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)
      have hd_sin : ∀ t : ℝ, HasDerivAt Rsin (Rcos0 t) t := fun t => by
        refine (Real.hasDerivAt_sin t).sub ?_
        have hs := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun j _ =>
          (((hasDerivAt_pow (2 * j + 1) t).const_mul ((-1 : ℝ) ^ j)).div_const
            (((2 * j + 1).factorial : ℝ)))
        refine hs.congr_deriv ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, show 2 * j + 1 - 1 = 2 * j by omega]
        have hf : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hsin_bd : ∀ t : ℝ, 0 ≤ t →
          |Rsin t| ≤ t ^ (2 * n + 3) / ((2 * n + 3).factorial : ℝ) :=
        hstep Rsin Rcos0 (2 * n + 2)
          (by simp [Rsin, zero_pow (Nat.succ_ne_zero _)])
          (by simp only [Rcos0]; fun_prop)
          hd_sin ih
      have hd_cos : ∀ t : ℝ, HasDerivAt Rcos1 (-Rsin t) t := fun t => by
        have h1 : HasDerivAt Rcos1
            (-Real.sin t - ∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (j + 1) * (((2 * (j + 1) : ℕ) : ℝ) * t ^ (2 * j + 1)) /
                ((2 * (j + 1)).factorial : ℝ)) t := by
          have hrew : ∀ x : ℝ, Rcos1 x = Real.cos x - 1 - ∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := fun x => by
            simp only [Rcos1]
            rw [Finset.sum_range_succ']
            simp only [pow_zero, mul_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
            ring
          have heq : Rcos1 = fun x => Real.cos x - 1 - ∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) :=
            funext hrew
          rw [heq]
          refine ((Real.hasDerivAt_cos t).sub_const 1).sub ?_
          exact HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun j _ => by
            have hp := ((hasDerivAt_pow (2 * (j + 1)) t).const_mul
              ((-1 : ℝ) ^ (j + 1))).div_const (((2 * (j + 1)).factorial : ℝ))
            simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hp
        refine h1.congr_deriv ?_
        simp only [Rsin, neg_sub]
        have hs : ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (j + 1) * (((2 * (j + 1) : ℕ) : ℝ) * t ^ (2 * j + 1)) /
              ((2 * (j + 1)).factorial : ℝ) =
            -(∑ j ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ j * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
            pow_succ (-1 : ℝ)]
          have hf : ((2 * j + 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hm : ((2 * j + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hs]; ring
      exact hstep Rcos1 (fun x => -Rsin x) (2 * n + 3)
        (by simp [Rcos1, Finset.sum_range_succ'])
        (by simp only [Rsin]; fun_prop)
        hd_cos (fun t ht => by rw [abs_neg]; exact hsin_bd t ht) u hu
  rcases le_or_gt 0 y with hy | hy
  · simpa [abs_of_nonneg hy] using hgen m y hy
  · have h := hgen m (-y) (by linarith)
    have hcos : Real.cos (-y) = Real.cos y := Real.cos_neg y
    have hpow : ∀ j : ℕ, (-y) ^ (2 * j) = y ^ (2 * j) := fun j => by
      rw [pow_mul, neg_sq, ← pow_mul]
    have hpow2 : (-y) ^ (2 * m + 2) = |y| ^ (2 * m + 2) := by rw [abs_of_neg hy]
    simp_rw [hcos, hpow, hpow2] at h
    exact h

private lemma sech_moment_integrable (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun w : ℝ => w ^ n / Real.cosh (Real.pi * w / 2)) (Set.Ioi 0) := by
  refine ((integral_pow_mul_exp_Ioi (half_pos Real.pi_pos) n).1.const_mul 2).mono'
    (Continuous.div (by continuity) (by continuity) fun w => by positivity).aestronglyMeasurable
    ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
  rw [Set.mem_Ioi] at hw
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos hw n) (Real.cosh_pos _))]
  have hcosh : Real.exp (Real.pi / 2 * w) / 2 ≤ Real.cosh (Real.pi * w / 2) := by
    rw [Real.cosh_eq, show Real.pi * w / 2 = Real.pi / 2 * w by ring]
    linarith [Real.exp_pos (-(Real.pi / 2 * w))]
  calc w ^ n / Real.cosh (Real.pi * w / 2)
      ≤ w ^ n / (Real.exp (Real.pi / 2 * w) / 2) :=
        div_le_div_of_nonneg_left (pow_pos hw n).le (by positivity) hcosh
    _ = 2 * (w ^ n * Real.exp (-(Real.pi / 2) * w)) := by
        rw [neg_mul, Real.exp_neg]; field_simp

private lemma sech_taylor_bound (m : ℕ) (v : ℝ) :
    |(Real.cosh v)⁻¹ - ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (∫ w in Set.Ioi (0 : ℝ),
          w ^ (2 * j) / Real.cosh (Real.pi * w / 2)) *
          v ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
      (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * m + 2) / Real.cosh (Real.pi * w / 2)) *
        |v| ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) := by
  rw [← (fourier_sech_integral v).2]
  have hsum_eq : (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (∫ w in Set.Ioi (0 : ℝ),
          w ^ (2 * j) / Real.cosh (Real.pi * w / 2)) *
          v ^ (2 * j) / ((2 * j).factorial : ℝ)) =
      ∫ w in Set.Ioi (0 : ℝ),
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (v * w) ^ (2 * j) / ((2 * j).factorial : ℝ)) /
          Real.cosh (Real.pi * w / 2) := by
    simp_rw [Finset.sum_div]
    rw [MeasureTheory.integral_finsetSum _ fun j _ => by
      have h := (sech_moment_integrable (2 * j)).const_mul
        ((-1 : ℝ) ^ j * v ^ (2 * j) / ((2 * j).factorial : ℝ))
      exact MeasureTheory.IntegrableOn.congr_fun h
        (fun w _ => by rw [mul_pow]; ring) measurableSet_Ioi]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrew : ∀ w : ℝ, (-1 : ℝ) ^ j * (v * w) ^ (2 * j) / ((2 * j).factorial : ℝ) /
        Real.cosh (Real.pi * w / 2) =
        ((-1 : ℝ) ^ j * v ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          (w ^ (2 * j) / Real.cosh (Real.pi * w / 2)) := fun w => by
      rw [mul_pow]; ring
    simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul]; ring
  rw [hsum_eq, ← MeasureTheory.integral_sub (fourier_sech_integral v).1 (by
    simp_rw [Finset.sum_div]
    exact MeasureTheory.integrable_finsetSum _ fun j _ =>
      MeasureTheory.IntegrableOn.congr_fun ((sech_moment_integrable (2 * j)).const_mul
        ((-1 : ℝ) ^ j * v ^ (2 * j) / ((2 * j).factorial : ℝ)))
        (fun w _ => by rw [mul_pow]; ring) measurableSet_Ioi)]
  have hdom := (sech_moment_integrable (2 * m + 2)).const_mul
    (|v| ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ))
  have hle : ‖∫ w in Set.Ioi (0 : ℝ),
      (Real.cos (v * w) / Real.cosh (Real.pi * w / 2) -
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (v * w) ^ (2 * j) / ((2 * j).factorial : ℝ)) /
          Real.cosh (Real.pi * w / 2))‖ ≤
      ∫ w in Set.Ioi (0 : ℝ),
        (|v| ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) *
          (w ^ (2 * m + 2) / Real.cosh (Real.pi * w / 2)) :=
    MeasureTheory.norm_integral_le_of_norm_le hdom ?_
  · rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at hle
    exact hle.trans (le_of_eq (by ring))
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Set.mem_Ioi] at hw
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos _)]
    have hc := cos_even_taylor_bound m (v * w)
    rw [abs_mul, mul_pow, abs_of_pos hw] at hc
    calc |Real.cos (v * w) - ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (v * w) ^ (2 * j) / ((2 * j).factorial : ℝ)| /
          Real.cosh (Real.pi * w / 2)
        ≤ (|v| ^ (2 * m + 2) * w ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) /
            Real.cosh (Real.pi * w / 2) :=
          div_le_div_of_nonneg_right hc (Real.cosh_pos _).le
      _ = |v| ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) *
            (w ^ (2 * m + 2) / Real.cosh (Real.pi * w / 2)) := by ring

private lemma sech_moment_eq_eulerSecant (m : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * m) / Real.cosh (Real.pi * w / 2) =
      (-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ) := by
  let μ : ℕ → ℝ := fun j => ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * j) / Real.cosh (Real.pi * w / 2)
  have hcosh_bd : ∀ (k : ℕ) (v : ℝ), |v| ≤ 1 →
      |Real.cosh v - ∑ j ∈ Finset.range (k + 1), v ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤
        4 * |v| ^ (2 * k + 2) := by
    intro k v hv
    have hexp : ∀ u : ℝ, |u| ≤ 1 →
        |Real.exp u - ∑ n ∈ Finset.range (2 * k + 2), u ^ n / (n.factorial : ℝ)| ≤
          4 * |u| ^ (2 * k + 2) := fun u hu => by
      have hb := Real.exp_bound hu (n := 2 * k + 2) (by omega)
      simp only [Nat.succ_eq_add_one] at hb
      have hfac : (1 : ℝ) ≤ ((2 * k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * k + 2)
      have hcoef : ((2 * k + 2 : ℕ) : ℝ) + 2 ≤ 4 * ((2 * k + 2).factorial : ℝ) := by
        have h1 : 2 * k + 2 ≤ (2 * k + 2).factorial := Nat.self_le_factorial _
        have h1r : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2).factorial : ℝ) := by exact_mod_cast h1
        linarith
      calc |Real.exp u - ∑ n ∈ Finset.range (2 * k + 2), u ^ n / (n.factorial : ℝ)|
          ≤ |u| ^ (2 * k + 2) * ((((2 * k + 2 : ℕ) : ℝ) + 1) /
              (((2 * k + 2).factorial : ℝ) * ((2 * k + 2 : ℕ) : ℝ))) := by
            convert hb using 2; push_cast; ring
        _ ≤ 4 * |u| ^ (2 * k + 2) := by
            have hfrac : (((2 * k + 2 : ℕ) : ℝ) + 1) /
                (((2 * k + 2).factorial : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) ≤ 4 := by
              rw [div_le_iff₀ (by positivity)]
              have hk1 : (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by
                exact_mod_cast (show 2 ≤ 2 * k + 2 by omega)
              nlinarith
            linarith [mul_le_mul_of_nonneg_left hfrac (pow_nonneg (abs_nonneg u) (2 * k + 2))]
    have h1 := hexp v hv
    have h2 := hexp (-v) (by rwa [abs_neg])
    rw [abs_neg] at h2
    have hpair : (∑ n ∈ Finset.range (2 * k + 2), v ^ n / (n.factorial : ℝ) +
        ∑ n ∈ Finset.range (2 * k + 2), (-v) ^ n / (n.factorial : ℝ)) / 2 =
        ∑ j ∈ Finset.range (k + 1), v ^ (2 * j) / ((2 * j).factorial : ℝ) := by
      clear h1 h2 hv hexp
      induction k with
      | zero => simp [Finset.sum_range_succ]; ring
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega,
          Finset.sum_range_succ _ (2 * k + 3), Finset.sum_range_succ _ (2 * k + 2),
          Finset.sum_range_succ _ (2 * k + 3), Finset.sum_range_succ _ (2 * k + 2),
          Finset.sum_range_succ _ (k + 1)]
        have hev : (-v) ^ (2 * k + 2) = v ^ (2 * k + 2) := by
          rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, neg_sq, ← pow_mul]
        have hodd : (-v) ^ (2 * k + 3) = -(v ^ (2 * k + 3)) :=
          Odd.neg_pow ⟨k + 1, by omega⟩ v
        have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
        have hdiv : ((∑ n ∈ Finset.range (2 * k + 2), v ^ n / (n.factorial : ℝ) +
              v ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) +
              v ^ (2 * k + 3) / ((2 * k + 3).factorial : ℝ)) +
            (∑ n ∈ Finset.range (2 * k + 2), (-v) ^ n / (n.factorial : ℝ) +
              (-v) ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) +
              (-v) ^ (2 * k + 3) / ((2 * k + 3).factorial : ℝ))) / 2 =
            (∑ n ∈ Finset.range (2 * k + 2), v ^ n / (n.factorial : ℝ) +
              ∑ n ∈ Finset.range (2 * k + 2), (-v) ^ n / (n.factorial : ℝ)) / 2 +
              v ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
          rw [hev, hodd]; ring
        rw [hdiv, ih, h2k]
    rw [Real.cosh_eq, ← hpair]
    have hsub : (Real.exp v + Real.exp (-v)) / 2 -
        (∑ n ∈ Finset.range (2 * k + 2), v ^ n / (n.factorial : ℝ) +
          ∑ n ∈ Finset.range (2 * k + 2), (-v) ^ n / (n.factorial : ℝ)) / 2 =
        ((Real.exp v - ∑ n ∈ Finset.range (2 * k + 2), v ^ n / (n.factorial : ℝ)) +
          (Real.exp (-v) - ∑ n ∈ Finset.range (2 * k + 2), (-v) ^ n / (n.factorial : ℝ))) / 2 := by
      ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le
      (Real.exp v - ∑ n ∈ Finset.range (2 * k + 2), v ^ n / (n.factorial : ℝ))
      (Real.exp (-v) - ∑ n ∈ Finset.range (2 * k + 2), (-v) ^ n / (n.factorial : ℝ))]
  -- Show by strong induction that (-1)^m * μ m = eulerSecant (2 * m)
  suffices h : ∀ n : ℕ, (-1 : ℝ) ^ n * μ n = (eulerSecant (2 * n) : ℝ) by
    have hn := h m
    calc μ m = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * μ m) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ) := by rw [hn]
  have hpoly_zero : ∀ (k : ℕ) (c : ℕ → ℝ),
      (∃ C : ℝ, ∀ v : ℝ, |v| ≤ 1 →
        |∑ n ∈ Finset.range (k + 1), c n * v ^ (2 * n)| ≤ C * |v| ^ (2 * k + 2)) →
      ∀ n ≤ k, c n = 0 := by
    intro k
    induction k with
    | zero =>
      intro c ⟨C, hC⟩ n hn
      obtain rfl : n = 0 := by omega
      simpa using hC 0 (by norm_num)
    | succ k ih =>
      intro c ⟨C, hC⟩ n hn
      have hlow : ∀ j ≤ k, c j = 0 := by
        refine ih c ⟨C + |c (k + 1)|, fun v hv => ?_⟩
        have h := hC v hv
        rw [Finset.sum_range_succ] at h
        have htri : |∑ j ∈ Finset.range (k + 1), c j * v ^ (2 * j)| ≤
            |∑ j ∈ Finset.range (k + 1), c j * v ^ (2 * j) + c (k + 1) * v ^ (2 * (k + 1))| +
              |c (k + 1) * v ^ (2 * (k + 1))| := by
          calc |∑ j ∈ Finset.range (k + 1), c j * v ^ (2 * j)|
              = |(∑ j ∈ Finset.range (k + 1), c j * v ^ (2 * j) +
                  c (k + 1) * v ^ (2 * (k + 1))) - c (k + 1) * v ^ (2 * (k + 1))| := by
                rw [add_sub_cancel_right]
            _ ≤ _ := abs_sub _ _
        have h1 : |c (k + 1) * v ^ (2 * (k + 1))| = |c (k + 1)| * |v| ^ (2 * k + 2) := by
          rw [abs_mul, abs_pow, show 2 * (k + 1) = 2 * k + 2 by omega]
        have h2 : |v| ^ (2 * (k + 1) + 2) ≤ |v| ^ (2 * k + 2) :=
          pow_le_pow_of_le_one (abs_nonneg v) hv (by omega)
        have hC0 : 0 ≤ C := by
          have h12 := hC 1 (by norm_num)
          simp only [abs_one, one_pow, mul_one] at h12
          exact (abs_nonneg _).trans h12
        nlinarith
      by_cases hnk : n ≤ k
      · exact hlow n hnk
      · obtain rfl : n = k + 1 := by omega
        by_contra hne
        have hpos : 0 < |c (k + 1)| := abs_pos.mpr hne
        have hC0 : 0 ≤ C := by
          have h12 := hC 1 (by norm_num)
          simp only [abs_one, one_pow, mul_one] at h12
          exact (abs_nonneg _).trans h12
        set v0 : ℝ := min (1 / 2) (|c (k + 1)| / (2 * (C + 1)))
        have hv0_pos : 0 < v0 := lt_min (by norm_num) (by positivity)
        have hv0_le1 : |v0| ≤ 1 := by
          rw [abs_of_pos hv0_pos]; exact (min_le_left _ _).trans (by norm_num)
        have hbd := hC v0 hv0_le1
        rw [Finset.sum_range_succ,
          Finset.sum_eq_zero (fun j hj => by rw [hlow j (by simp at hj; omega), zero_mul]),
          zero_add, abs_mul, abs_pow, abs_of_pos hv0_pos,
          show 2 * (k + 1) + 2 = 2 * (k + 1) + 2 from rfl, pow_add] at hbd
        have hvp : 0 < v0 ^ (2 * (k + 1)) := pow_pos hv0_pos _
        have hcancel : |c (k + 1)| ≤ C * v0 ^ 2 := by
          exact le_of_mul_le_mul_right (by linarith) hvp
        have hv0_sq : v0 ^ 2 ≤ v0 := by
          have : v0 ≤ 1 := (min_le_left _ _).trans (by norm_num)
          nlinarith
        have hlt : C * v0 < |c (k + 1)| := by
          have hle : v0 ≤ |c (k + 1)| / (2 * (C + 1)) := min_le_right _ _
          calc C * v0 ≤ (C + 1) * (|c (k + 1)| / (2 * (C + 1))) :=
                mul_le_mul (by linarith) hle hv0_pos.le (by linarith)
            _ = |c (k + 1)| / 2 := by field_simp
            _ < |c (k + 1)| := half_lt_self hpos
        nlinarith
  have hcauchy : ∀ n : ℕ,
      (if n = 0 then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * μ j / (((2 * j).factorial : ℝ) * ((2 * (n - j)).factorial : ℝ)) := by
    intro k
    let a : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * μ j / ((2 * j).factorial : ℝ)
    let b : ℕ → ℝ := fun j => 1 / ((2 * j).factorial : ℝ)
    let c : ℕ → ℝ := fun n =>
      (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) - if n = 0 then 1 else 0
    suffices hck : c k = 0 by
      simp only [c, a, b, sub_eq_zero] at hck
      rw [← hck]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine hpoly_zero k c ?_ k le_rfl
    let A1 : ℝ := μ (k + 1) / ((2 * k + 2).factorial : ℝ)
    let Bsum : ℝ := ∑ j ∈ Finset.range (k + 1), |b j|
    let High : ℝ := ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun p => k + 1 ≤ p.1 + p.2), |a p.1 * b p.2|
    refine ⟨4 + Bsum * A1 + High, fun v hv => ?_⟩
    set PA : ℝ := ∑ j ∈ Finset.range (k + 1), a j * v ^ (2 * j)
    set PB : ℝ := ∑ j ∈ Finset.range (k + 1), b j * v ^ (2 * j)
    have hA : |(Real.cosh v)⁻¹ - PA| ≤ A1 * |v| ^ (2 * k + 2) := by
      have h := sech_taylor_bound k v
      have hpa : PA = ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * μ j * v ^ (2 * j) / ((2 * j).factorial : ℝ) :=
        Finset.sum_congr rfl fun j _ => by simp only [a]; ring
      have ha1 : μ (k + 1) * |v| ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) =
          A1 * |v| ^ (2 * k + 2) := by simp only [A1]; ring
      rw [hpa, ← ha1]; exact h
    have hB : |Real.cosh v - PB| ≤ 4 * |v| ^ (2 * k + 2) := by
      have h := hcosh_bd k v hv
      have hpb : PB = ∑ j ∈ Finset.range (k + 1), v ^ (2 * j) / ((2 * j).factorial : ℝ) :=
        Finset.sum_congr rfl fun j _ => by simp only [b]; ring
      rwa [hpb]
    have hPB_bd : |PB| ≤ Bsum := by
      calc |PB| ≤ ∑ j ∈ Finset.range (k + 1), |b j * v ^ (2 * j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ Bsum := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_pow]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg v) hv)
    have hprod_id : PA * PB - 1 =
        (PA - (Real.cosh v)⁻¹) * PB + (Real.cosh v)⁻¹ * (PB - Real.cosh v) := by
      have hne : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
      field_simp; ring
    have hprod_bd : |PA * PB - 1| ≤ (4 + Bsum * A1) * |v| ^ (2 * k + 2) := by
      rw [hprod_id]
      have hsech1 : |(Real.cosh v)⁻¹| ≤ 1 := by
        rw [abs_inv, abs_of_pos (Real.cosh_pos v)]
        refine inv_le_one_of_one_le₀ ?_
        rw [Real.cosh_eq, Real.exp_neg]
        have hep : 0 < Real.exp v := Real.exp_pos v
        nlinarith [sq_nonneg (Real.exp v - 1), mul_inv_cancel₀ hep.ne']
      have h1 : |(PA - (Real.cosh v)⁻¹) * PB| ≤ Bsum * A1 * |v| ^ (2 * k + 2) := by
        rw [abs_mul, abs_sub_comm, mul_comm Bsum A1, mul_assoc]
        calc |(Real.cosh v)⁻¹ - PA| * |PB|
            ≤ (A1 * |v| ^ (2 * k + 2)) * Bsum :=
              mul_le_mul hA hPB_bd (abs_nonneg _) (mul_nonneg
                (div_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi
                  fun w hw => by rw [Set.mem_Ioi] at hw; positivity) (Nat.cast_nonneg _))
                (by positivity))
          _ = A1 * (|v| ^ (2 * k + 2) * Bsum) := by ring
          _ = A1 * (Bsum * |v| ^ (2 * k + 2)) := by ring
      have h2 : |(Real.cosh v)⁻¹ * (PB - Real.cosh v)| ≤ 4 * |v| ^ (2 * k + 2) := by
        rw [abs_mul, abs_sub_comm]
        exact (mul_le_mul hsech1 hB (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
      linarith [abs_add_le ((PA - (Real.cosh v)⁻¹) * PB) ((Real.cosh v)⁻¹ * (PB - Real.cosh v))]
    have hsplit : PA * PB - 1 =
        (∑ n ∈ Finset.range (k + 1), c n * v ^ (2 * n)) +
        ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
          (fun p => k + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (2 * (p.1 + p.2)) := by
      have hmul : PA * PB = ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
          a p.1 * b p.2 * v ^ (2 * (p.1 + p.2)) := by
        simp only [PA, PB, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => by
          rw [show 2 * (p.1 + p.2) = 2 * p.1 + 2 * p.2 by omega, pow_add]; ring
      rw [hmul, ← Finset.sum_filter_add_sum_filter_not
        (Finset.range (k + 1) ×ˢ Finset.range (k + 1)) (fun p => p.1 + p.2 < k + 1)]
      have hnot : (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
          (fun p => ¬(p.1 + p.2 < k + 1)) =
          (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p => k + 1 ≤ p.1 + p.2) := by
        ext p; simp
      have hlow : (∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p => p.1 + p.2 < k + 1), a p.1 * b p.2 * v ^ (2 * (p.1 + p.2))) =
          ∑ n ∈ Finset.range (k + 1),
            (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * v ^ (2 * n) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_sigma] at hp ⊢
          omega
        · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          exact Prod.ext h.2 (by omega)
        · rintro ⟨n, j⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          refine ⟨(j, n - j), ?_, Sigma.ext (show j + (n - j) = n by omega) (heq_of_eq rfl)⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · rintro ⟨i, j⟩ _; simp
      have hc_sum : ∑ n ∈ Finset.range (k + 1), c n * v ^ (2 * n) =
          (∑ n ∈ Finset.range (k + 1),
            (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * v ^ (2 * n)) - 1 := by
        simp only [c, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
        simp
      rw [hnot, hlow, hc_sum]; ring
    have hhigh_bd : |∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun p => k + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (2 * (p.1 + p.2))| ≤
        High * |v| ^ (2 * k + 2) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      simp only [Finset.mem_filter] at hp
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (abs_nonneg v) hv (by omega)) (abs_nonneg _)
    have htri : |∑ n ∈ Finset.range (k + 1), c n * v ^ (2 * n)| ≤
        |PA * PB - 1| + |∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
          (fun p => k + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (2 * (p.1 + p.2))| := by
      have heq : (∑ n ∈ Finset.range (k + 1), c n * v ^ (2 * n)) =
          (PA * PB - 1) - ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p => k + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (2 * (p.1 + p.2)) := by
        linarith [hsplit]
      rw [heq]; exact abs_sub _ _
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h0 := hcauchy 0
      simpa [eulerSecant_zero] using h0.symm
    | succ n =>
      have hn := hcauchy (n + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hn
      have hmul := congrArg (((2 * (n + 1)).factorial : ℝ) * ·) hn.symm
      rw [mul_zero, Finset.mul_sum] at hmul
      have hch : ∀ j ∈ Finset.range (n + 2),
          ((2 * (n + 1)).factorial : ℝ) *
            ((-1 : ℝ) ^ j * μ j /
              (((2 * j).factorial : ℝ) * ((2 * (n + 1 - j)).factorial : ℝ))) =
          (((2 * (n + 1)).choose (2 * j) : ℕ) : ℝ) * ((-1 : ℝ) ^ j * μ j) := by
        intro j hj
        have hjn : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * (n + 1) by omega)
        have hcr : (((2 * (n + 1)).choose (2 * j) : ℕ) : ℝ) *
            ((2 * j).factorial : ℝ) * ((2 * (n + 1 - j)).factorial : ℝ) =
            ((2 * (n + 1)).factorial : ℝ) := by
          rw [show 2 * (n + 1 - j) = 2 * (n + 1) - 2 * j by omega]
          exact_mod_cast hc
        rw [← hcr]
        have hf1 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((2 * (n + 1 - j)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
      rw [Finset.sum_congr rfl hch, Finset.sum_range_succ] at hmul
      have hev := congrArg (Int.cast : ℤ → ℝ) (eulerSecant_even_sum (Nat.succ_pos n))
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at hev
      have hev2 : (∑ k ∈ Finset.range (2 * (n + 1) + 1),
          (((2 * (n + 1)).choose k : ℕ) : ℝ) * (eulerSecant k : ℝ)) =
          ∑ j ∈ Finset.range (n + 2),
            (((2 * (n + 1)).choose (2 * j) : ℕ) : ℝ) * (eulerSecant (2 * j) : ℝ) := by
        have himg : (Finset.range (n + 2)).image (fun j => 2 * j) ⊆
            Finset.range (2 * (n + 1) + 1) := fun k hk => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        have hinj : Set.InjOn (fun j : ℕ => 2 * j) (Finset.range (n + 2) : Set ℕ) :=
          fun _ _ _ _ h => by dsimp only at h; omega
        rw [← Finset.sum_image (f := fun k => (((2 * (n + 1)).choose k : ℕ) : ℝ) *
          (eulerSecant k : ℝ)) hinj]
        exact (Finset.sum_subset himg fun k hk hni => by
          have hkr := Finset.mem_range.mp hk
          have ho : k % 2 = 1 := by
            by_contra he
            exact hni (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩)
          rw [eulerSecant_odd ho, Int.cast_zero, mul_zero]).symm
      rw [hev2, Finset.sum_range_succ] at hev
      have hprev : (∑ j ∈ Finset.range (n + 1),
            (((2 * (n + 1)).choose (2 * j) : ℕ) : ℝ) * ((-1 : ℝ) ^ j * μ j)) =
          ∑ j ∈ Finset.range (n + 1),
            (((2 * (n + 1)).choose (2 * j) : ℕ) : ℝ) * (eulerSecant (2 * j) : ℝ) :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at hmul hev
      linarith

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
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbeta : ∀ m : ℕ,
      Filter.Tendsto
        (fun R : ℕ => 2 * ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) *
          ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1) ^ (2 * m + 1))
        Filter.atTop (nhds ((-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ))) := by
    intro m
    rw [← sech_moment_eq_eulerSecant m, tendsto_iff_norm_sub_tendsto_zero]
    let c : ℕ → ℝ := fun r => (2 * (r : ℝ) + 1) * Real.pi / 2
    have hc : ∀ r : ℕ, 0 < c r := fun r => by simp only [c]; positivity
    have hint_t : ∀ r : ℕ, MeasureTheory.IntegrableOn
        (fun w : ℝ => w ^ (2 * m) * Real.exp (-c r * w)) (Set.Ioi 0) :=
      fun r => (integral_pow_mul_exp_Ioi (hc r) (2 * m)).1
    have hint_r : ∀ r : ℕ, MeasureTheory.IntegrableOn
        (fun w : ℝ => w ^ (2 * m) * Real.exp (-c r * w) / (1 + Real.exp (-Real.pi * w)))
        (Set.Ioi 0) := fun r => by
      refine (hint_t r).mono'
        (Continuous.div (by continuity) (by continuity) fun w => by positivity).aestronglyMeasurable
        ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Set.mem_Ioi] at hw
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_self (by positivity) (by linarith [Real.exp_pos (-Real.pi * w)])
    have hdiff : ∀ R : ℕ,
        (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * m) / Real.cosh (Real.pi * w / 2)) -
        (2 * ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) *
          ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1) ^ (2 * m + 1)) =
        2 * (-1 : ℝ) ^ R * ∫ w in Set.Ioi (0 : ℝ),
          w ^ (2 * m) * Real.exp (-c R * w) / (1 + Real.exp (-Real.pi * w)) := by
      intro R
      have hpt : ∀ w : ℝ, w ^ (2 * m) / Real.cosh (Real.pi * w / 2) =
          (∑ r ∈ Finset.range R, 2 * (-1 : ℝ) ^ r * (w ^ (2 * m) * Real.exp (-c r * w))) +
          2 * (-1 : ℝ) ^ R *
            (w ^ (2 * m) * Real.exp (-c R * w) / (1 + Real.exp (-Real.pi * w))) := fun w => by
        have hch : w ^ (2 * m) / Real.cosh (Real.pi * w / 2) =
            2 * w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w) / (1 + Real.exp (-Real.pi * w)) := by
          rw [Real.cosh_eq, show Real.pi * w / 2 = Real.pi / 2 * w by ring,
            show Real.exp (-(Real.pi / 2 * w)) =
              Real.exp (Real.pi / 2 * w) * Real.exp (-Real.pi * w) by
              rw [← Real.exp_add]; congr 1; ring]
          have h1 : Real.exp (Real.pi / 2 * w) ≠ 0 := (Real.exp_pos _).ne'
          have h2 : 1 + Real.exp (-Real.pi * w) ≠ 0 := by positivity
          rw [show -(Real.pi / 2) * w = -(Real.pi / 2 * w) by ring,
            Real.exp_neg (Real.pi / 2 * w)]
          field_simp
        rw [hch]
        have hg := congrArg (2 * w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w) * ·)
          (geom_alt_decomp (q := Real.exp (-Real.pi * w)) (by positivity) R)
        have hp : ∀ r : ℕ, Real.exp (-(Real.pi / 2) * w) * Real.exp (-Real.pi * w) ^ r =
            Real.exp (-c r * w) := fun r => by
          simp only [c]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        simp only [mul_one_div, mul_add, Finset.mul_sum] at hg
        rw [hg]
        congr 1
        · exact Finset.sum_congr rfl fun r _ => by
            calc 2 * w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w) *
                  ((-1 : ℝ) ^ r * Real.exp (-Real.pi * w) ^ r)
                = 2 * (-1 : ℝ) ^ r * (w ^ (2 * m) *
                    (Real.exp (-(Real.pi / 2) * w) * Real.exp (-Real.pi * w) ^ r)) := by ring
              _ = _ := by rw [hp r]
        · calc 2 * w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w) *
                ((-1 : ℝ) ^ R * Real.exp (-Real.pi * w) ^ R / (1 + Real.exp (-Real.pi * w)))
              = 2 * (-1 : ℝ) ^ R * ((w ^ (2 * m) *
                  (Real.exp (-(Real.pi / 2) * w) * Real.exp (-Real.pi * w) ^ R)) /
                  (1 + Real.exp (-Real.pi * w))) := by ring
            _ = _ := by rw [hp R]
      simp_rw [hpt]
      rw [MeasureTheory.integral_add
          (MeasureTheory.integrable_finsetSum _ fun r _ => (hint_t r).const_mul _)
          ((hint_r R).const_mul _),
        MeasureTheory.integral_finsetSum _ fun r _ => (hint_t r).const_mul _,
        MeasureTheory.integral_const_mul]
      have hs : (∑ r ∈ Finset.range R,
            ∫ w in Set.Ioi (0 : ℝ), 2 * (-1 : ℝ) ^ r * (w ^ (2 * m) * Real.exp (-c r * w))) =
          2 * ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) *
            ∑ r ∈ Finset.range R, (-1 : ℝ) ^ r / (2 * (r : ℝ) + 1) ^ (2 * m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [MeasureTheory.integral_const_mul, (integral_pow_mul_exp_Ioi (hc r) (2 * m)).2]
        simp only [c, div_pow, mul_pow]
        have hpne : Real.pi ^ (2 * m + 1) ≠ 0 := by positivity
        have h2ne : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
        have hrne : (2 * (r : ℝ) + 1) ^ (2 * m + 1) ≠ 0 := by positivity
        field_simp
      rw [hs]; ring
    refine squeeze_zero (g := fun R : ℕ => 2 * (((2 * m).factorial : ℝ) / c R ^ (2 * m + 1)))
      (fun _ => norm_nonneg _) (fun R => ?_) ?_
    · rw [norm_sub_rev, hdiff R, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw => by
          rw [Set.mem_Ioi] at hw; positivity)]
      have hle : (∫ w in Set.Ioi (0 : ℝ),
            w ^ (2 * m) * Real.exp (-c R * w) / (1 + Real.exp (-Real.pi * w))) ≤
          ((2 * m).factorial : ℝ) / c R ^ (2 * m + 1) := by
        rw [← (integral_pow_mul_exp_Ioi (hc R) (2 * m)).2]
        exact MeasureTheory.setIntegral_mono_on (hint_r R) (hint_t R) measurableSet_Ioi
          fun w hw => div_le_self (by rw [Set.mem_Ioi] at hw; positivity)
            (by linarith [Real.exp_pos (-Real.pi * w)])
      exact mul_le_mul_of_nonneg_left hle (by norm_num)
    · have hcr : Filter.Tendsto (fun R : ℕ => c R ^ (2 * m + 1)) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (Nat.succ_ne_zero _)).comp
          (((Filter.tendsto_atTop_add_const_right _ 1
            (tendsto_natCast_atTop_atTop.const_mul_atTop
              (by norm_num : (0 : ℝ) < 2))).atTop_mul_const hpi).atTop_div_const
            (by norm_num : (0 : ℝ) < 2))
      simpa using (tendsto_const_nhds.div_atTop hcr).const_mul 2
  have hlower : ∀ m : ℕ,
      ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) <
        (-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ) := by
    intro m
    rw [← sech_moment_eq_eulerSecant m]
    have hsub : ∀ w : ℝ, 0 < w →
        w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w) <
          w ^ (2 * m) / Real.cosh (Real.pi * w / 2) := by
      intro w hw
      have hch : Real.cosh (Real.pi * w / 2) < Real.exp (Real.pi / 2 * w) := by
        rw [Real.cosh_eq, show Real.pi * w / 2 = Real.pi / 2 * w by ring]
        have hlt : Real.exp (-(Real.pi / 2 * w)) < Real.exp (Real.pi / 2 * w) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        linarith
      calc w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w)
          = w ^ (2 * m) / Real.exp (Real.pi / 2 * w) := by
              rw [show -(Real.pi / 2) * w = -(Real.pi / 2 * w) by ring, Real.exp_neg]; ring
        _ < w ^ (2 * m) / Real.cosh (Real.pi * w / 2) :=
            div_lt_div_of_pos_left (pow_pos hw _) (Real.cosh_pos _) hch
    -- Bound from below on (0, ∞) using 2/(1 + e^(-π w)) > 1 for all w > 0!
    have heq : ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) =
        ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w) := by
      rw [(integral_pow_mul_exp_Ioi (half_pos hpi) (2 * m)).2, div_pow, div_pow]
      have hpne : Real.pi ^ (2 * m + 1) ≠ 0 := by positivity
      field_simp
    rw [heq]
    have hdiff_pos : 0 < ∫ w in Set.Ioi (0 : ℝ),
        (w ^ (2 * m) / Real.cosh (Real.pi * w / 2) -
          w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w)) := by
      have h1 : MeasureTheory.IntegrableOn
          (fun w : ℝ => w ^ (2 * m) / Real.cosh (Real.pi * w / 2) -
            w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w)) (Set.Ioi 0) :=
        (sech_moment_integrable (2 * m)).sub
          (integral_pow_mul_exp_Ioi (half_pos hpi) (2 * m)).1
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
            exact (sub_pos.mpr (hsub w hw)).le) h1]
      have hsup : Set.Ioi (0 : ℝ) ⊆ Function.support (fun w : ℝ =>
          w ^ (2 * m) / Real.cosh (Real.pi * w / 2) -
            w ^ (2 * m) * Real.exp (-(Real.pi / 2) * w)) ∩ Set.Ioi 0 :=
        fun w hw => ⟨(sub_pos.mpr (hsub w hw)).ne', hw⟩
      exact lt_of_lt_of_le (by simp) (MeasureTheory.measure_mono hsup)
    rw [MeasureTheory.integral_sub (sech_moment_integrable (2 * m))
      (integral_pow_mul_exp_Ioi (half_pos hpi) (2 * m)).1] at hdiff_pos
    linarith
  refine ⟨fun m => (sech_moment_eq_eulerSecant m).symm, hbeta, hlower, fun x t ht hsumm => ?_⟩
  have hzero := hsumm.norm.tendsto_atTop_zero
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    (hzero.eventually (Metric.ball_mem_nhds 0 one_pos))
  let B : ℝ := 1 + ∑ j ∈ Finset.range N0, |(swissKnifePoly j).eval x| * |t| ^ j
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity))
  have hW_bd : ∀ j : ℕ, |(swissKnifePoly j).eval x| ≤ B * |t|⁻¹ ^ j := by
    intro j
    have htj : 0 < |t| ^ j := pow_pos (abs_pos.mpr ht) j
    have hmul : |(swissKnifePoly j).eval x| * |t| ^ j ≤ B := by
      by_cases hj : j < N0
      · have hs : |(swissKnifePoly j).eval x| * |t| ^ j ≤
            ∑ i ∈ Finset.range N0, |(swissKnifePoly i).eval x| * |t| ^ i :=
          Finset.single_le_sum (f := fun i => |(swissKnifePoly i).eval x| * |t| ^ i)
            (fun _ _ => mul_nonneg (abs_nonneg _) (by positivity))
            (Finset.mem_range.mpr hj)
        linarith
      · have h := hN0 j (le_of_not_gt hj)
        simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs, abs_mul, abs_pow] at h
        have hs0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range N0, |(swissKnifePoly i).eval x| * |t| ^ i :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)
        simp only [B]; linarith
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ htj]
    exact hmul
  have hE_bd : ∀ m : ℕ, |(eulerSecant (2 * m) : ℝ)| ≤ B * (|t|⁻¹ + |x|) ^ (2 * m) := by
    intro m
    have htr := swissKnife_add_eval (2 * m) x (-x)
    simp only [add_neg_cancel] at htr
    have hL : (∑ k ∈ Finset.range (2 * m + 1),
        (((2 * m).choose k : ℕ) : ℝ) * (eulerSecant k : ℝ) * (0 : ℝ) ^ (2 * m - k)) =
        (eulerSecant (2 * m) : ℝ) := by
      rw [Finset.sum_eq_single (2 * m)]
      · simp
      · intro k hk hne
        have hlt : k < 2 * m := by simp only [Finset.mem_range] at hk; omega
        rw [zero_pow (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    rw [hL] at htr
    rw [htr]
    calc |∑ j ∈ Finset.range (2 * m + 1), (((2 * m).choose j : ℕ) : ℝ) *
            (∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (eulerSecant i : ℝ) * x ^ (j - i)) * (-x) ^ (2 * m - j)|
        ≤ ∑ j ∈ Finset.range (2 * m + 1),
            (((2 * m).choose j : ℕ) : ℝ) * |(swissKnifePoly j).eval x| * |x| ^ (2 * m - j) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← swissKnifePoly_eval, abs_mul, abs_mul, abs_pow, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ j ∈ Finset.range (2 * m + 1),
            B * ((((2 * m).choose j : ℕ) : ℝ) * |t|⁻¹ ^ j * |x| ^ (2 * m - j)) :=
          Finset.sum_le_sum fun j _ => by
            have hb := hW_bd j
            calc (((2 * m).choose j : ℕ) : ℝ) * |(swissKnifePoly j).eval x| * |x| ^ (2 * m - j)
                ≤ (((2 * m).choose j : ℕ) : ℝ) * (B * |t|⁻¹ ^ j) * |x| ^ (2 * m - j) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (by positivity)
              _ = _ := by ring
      _ = B * (|t|⁻¹ + |x|) ^ (2 * m) := by
          rw [← Finset.mul_sum, add_pow]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  set R : ℝ := Real.pi / 2 * (|t|⁻¹ + |x|)
  have hR : 0 < R := mul_pos (half_pos hpi) (add_pos_of_pos_of_nonneg (inv_pos.mpr (abs_pos.mpr ht))
    (abs_nonneg x))
  have hexp_zero := ((Real.summable_pow_div_factorial R).tendsto_atTop_zero).comp
    (Filter.tendsto_id.const_mul_atTop' (by omega : 0 < 2))
  have hc_pos : 0 < 2 / (B * Real.pi) := by positivity
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (hexp_zero.eventually (Metric.ball_mem_nhds 0 hc_pos))
  have hm0 : R ^ (2 * m) / ((2 * m).factorial : ℝ) < 2 / (B * Real.pi) := by
    have h1 : dist (R ^ (2 * m) / ((2 * m).factorial : ℝ)) 0 < 2 / (B * Real.pi) := hm m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have hlo := hlower m
  have habs_E : (-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ) ≤ |(eulerSecant (2 * m) : ℝ)| := by
    have : |(-1 : ℝ) ^ m * (eulerSecant (2 * m) : ℝ)| = |(eulerSecant (2 * m) : ℝ)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← this]; exact le_abs_self _
  have hcomb : ((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1) <
      B * (|t|⁻¹ + |x|) ^ (2 * m) := (hlo.trans_le habs_E).trans_le (hE_bd m)
  have hrev : 2 / (B * Real.pi) < R ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    have hf : 0 < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hp : 0 < (2 / Real.pi) ^ (2 * m) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hf]
    have hrw : R ^ (2 * m) * (B * Real.pi) =
        Real.pi * (Real.pi / 2) ^ (2 * m) * (B * (|t|⁻¹ + |x|) ^ (2 * m)) := by
      simp only [R, mul_pow]; ring
    have hlw : 2 * ((2 * m).factorial : ℝ) =
        Real.pi * (Real.pi / 2) ^ (2 * m) *
          (((2 * m).factorial : ℝ) * (2 / Real.pi) ^ (2 * m + 1)) := by
      rw [pow_succ (2 / Real.pi), ← mul_assoc]
      have h1 : (Real.pi / 2) ^ (2 * m) * (2 / Real.pi) ^ (2 * m) = 1 := by
        have hpne : Real.pi ≠ 0 := hpi.ne'
        rw [← mul_pow, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_pow]
      have hpne : Real.pi ≠ 0 := hpi.ne'
      calc 2 * ((2 * m).factorial : ℝ)
          = ((2 * m).factorial : ℝ) * ((Real.pi / 2) ^ (2 * m) * (2 / Real.pi) ^ (2 * m)) *
              (Real.pi * (2 / Real.pi)) := by rw [h1]; field_simp
        _ = _ := by ring
    rw [hrw, hlw]
    exact mul_lt_mul_of_pos_left hcomb (by positivity)
  linarith

private lemma balaResummation_zero_stieltjes {t : ℝ} (ht : t < 0) :
    MeasureTheory.IntegrableOn
      (fun w : ℝ => 1 / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))) (Set.Ioi 0) ∧
    balaResummation 0 t =
      ∫ w in Set.Ioi (0 : ℝ), 1 / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)) := by
  have hint_st : MeasureTheory.IntegrableOn
      (fun w : ℝ => 1 / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))) (Set.Ioi 0) := by
    refine (sech_moment_integrable 0).mono'
      (Continuous.div continuous_const (by continuity) fun w => by positivity).aestronglyMeasurable
      ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w _
    have hdp : 0 < 1 / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)) := by positivity
    simp only [pow_zero, Real.norm_eq_abs, abs_of_pos hdp]
    exact one_div_le_one_div_of_le (Real.cosh_pos _)
      (le_mul_of_one_le_left (Real.cosh_pos _).le (by nlinarith [sq_nonneg (t * w)]))
  refine ⟨hint_st, ?_⟩
  have hlb := (balaResummation_laplace_borel 0 t ht
    (by linarith [div_neg_of_pos_of_neg one_pos ht]) (by simp)).2.2
  simp only [zero_mul, Real.exp_zero, mul_one] at hlb
  rw [hlb]
  let μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi 0)
  let K : ℝ → ℝ → ℝ := fun u w =>
    Real.exp (-u) * Real.cos (t * u * w) / Real.cosh (Real.pi * w / 2)
  have hK_int : MeasureTheory.Integrable (Function.uncurry K) (μI.prod μI) := by
    have h1 : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u)) μI :=
      MeasureTheory.IntegrableOn.congr_fun
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0)
        (fun u _ => by simp) measurableSet_Ioi
    have h2 : MeasureTheory.Integrable (fun w : ℝ => 1 / Real.cosh (Real.pi * w / 2)) μI :=
      MeasureTheory.IntegrableOn.congr_fun (sech_moment_integrable 0)
        (fun w _ => by simp) measurableSet_Ioi
    refine (h1.mul_prod h2).mono'
      (Continuous.div (by continuity) (by continuity)
        fun p : ℝ × ℝ => by positivity).aestronglyMeasurable ?_
    filter_upwards with p
    simp only [Function.uncurry, K, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.cosh_pos _)]
    calc Real.exp (-p.1) * |Real.cos (t * p.1 * p.2)| / Real.cosh (Real.pi * p.2 / 2)
        ≤ Real.exp (-p.1) * 1 / Real.cosh (Real.pi * p.2 / 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le)
            (Real.cosh_pos _).le
      _ = Real.exp (-p.1) * (1 / Real.cosh (Real.pi * p.2 / 2)) := by ring
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hL : (∫ u, (∫ w, K u w ∂μI) ∂μI) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / Real.cosh (t * u) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with u
    have hrw : ∀ w : ℝ, K u w =
        Real.exp (-u) * (Real.cos (t * u * w) / Real.cosh (Real.pi * w / 2)) := fun _ =>
      mul_div_assoc _ _ _
    simp_rw [hrw]
    rw [MeasureTheory.integral_const_mul]
    change Real.exp (-u) *
        (∫ w in Set.Ioi (0 : ℝ), Real.cos (t * u * w) / Real.cosh (Real.pi * w / 2)) = _
    rw [(fourier_sech_integral (t * u)).2, div_eq_mul_inv]
  have hR : (∫ w, (∫ u, K u w ∂μI) ∂μI) =
      ∫ w in Set.Ioi (0 : ℝ), 1 / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with w
    have hrew : ∀ u : ℝ, K u w =
        (Real.exp (-1 * u) * Real.cos ((t * w) * u)) / Real.cosh (Real.pi * w / 2) :=
      fun u => by simp only [K]; congr 1; congr 1 <;> ring_nf
    simp_rw [hrew]
    rw [MeasureTheory.integral_div]
    change (∫ u in Set.Ioi (0 : ℝ), Real.exp (-1 * u) * Real.cos (t * w * u)) /
        Real.cosh (Real.pi * w / 2) = _
    rw [(integral_exp_mul_cos_Ioi one_pos (t * w)).2]
    simp only [one_pow, mul_pow, div_div]
  rw [← hL, hswap, hR]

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
  have hW0 : ∀ m : ℕ, (swissKnifePoly m).eval 0 = (eulerSecant m : ℝ) := fun m => by
    rw [swissKnifePoly_eval, Finset.sum_eq_single m]
    · simp
    · intro k hk hne
      have : k < m := by simp only [Finset.mem_range] at hk; omega
      rw [zero_pow (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  have hrem0 : ∀ (t : ℝ) (M : ℕ), t < 0 →
      balaResummation 0 t - ∑ m ∈ Finset.range (2 * M), (swissKnifePoly m).eval 0 * t ^ m =
        (-1 : ℝ) ^ M * t ^ (2 * M) *
          ∫ w in Set.Ioi (0 : ℝ),
            w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)) := by
    intro t M ht
    rw [(balaResummation_zero_stieltjes ht).2]
    have hsum_ev : (∑ m ∈ Finset.range (2 * M), (swissKnifePoly m).eval 0 * t ^ m) =
        ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j) *
          ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * j) / Real.cosh (Real.pi * w / 2) := by
      have hpair : (∑ m ∈ Finset.range (2 * M), (swissKnifePoly m).eval 0 * t ^ m) =
          ∑ j ∈ Finset.range M, (eulerSecant (2 * j) : ℝ) * t ^ (2 * j) := by
        induction M with
        | zero => simp
        | succ M ih =>
          have h1 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
          have ho : (2 * M + 1) % 2 = 1 := by omega
          rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
            hW0 (2 * M), hW0 (2 * M + 1), eulerSecant_odd ho, Int.cast_zero, zero_mul, add_zero]
      rw [hpair]
      refine Finset.sum_congr rfl fun j _ => by
        rw [sech_moment_eq_eulerSecant j]
        calc (eulerSecant (2 * j) : ℝ) * t ^ (2 * j)
            = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (eulerSecant (2 * j) : ℝ) * t ^ (2 * j) := by
              rw [← pow_add, ← two_mul, pow_mul (-1 : ℝ), neg_one_sq, one_pow, one_mul]
          _ = _ := by ring
    have hint_rem : MeasureTheory.IntegrableOn
        (fun w : ℝ => w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)))
        (Set.Ioi 0) := by
      refine (sech_moment_integrable (2 * M)).mono'
        (Continuous.div (by continuity) (by continuity) fun w => by positivity).aestronglyMeasurable
        ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Set.mem_Ioi] at hw
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (pow_pos hw _).le (Real.cosh_pos _)
        (le_mul_of_one_le_left (Real.cosh_pos _).le (by nlinarith [sq_nonneg (t * w)]))
    have hpt : ∀ w : ℝ, 1 / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)) =
        (∑ j ∈ Finset.range M,
          (-1 : ℝ) ^ j * t ^ (2 * j) * (w ^ (2 * j) / Real.cosh (Real.pi * w / 2))) +
        (-1 : ℝ) ^ M * t ^ (2 * M) *
          (w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))) := fun w => by
      have hg := congrArg (· / Real.cosh (Real.pi * w / 2))
        (geom_alt_decomp (q := t ^ 2 * w ^ 2) (by positivity) M)
      simp only [div_div, add_div, Finset.sum_div] at hg
      rw [hg]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by
          rw [mul_pow, ← pow_mul t, ← pow_mul w]; ring
      · rw [mul_pow, ← pow_mul t, ← pow_mul w]; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_add
        (MeasureTheory.integrable_finsetSum _ fun j _ =>
          (sech_moment_integrable (2 * j)).const_mul _)
        (hint_rem.const_mul _),
      MeasureTheory.integral_finsetSum _ fun j _ =>
        (sech_moment_integrable (2 * j)).const_mul _,
      MeasureTheory.integral_const_mul, hsum_ev]
    have hs : (∑ j ∈ Finset.range M, ∫ w in Set.Ioi (0 : ℝ),
          (-1 : ℝ) ^ j * t ^ (2 * j) * (w ^ (2 * j) / Real.cosh (Real.pi * w / 2))) =
        ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (2 * j) *
          ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * j) / Real.cosh (Real.pi * w / 2) :=
      Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _
    rw [hs]; ring
  refine ⟨fun t ht => (balaResummation_zero_stieltjes ht).2, fun t M ht => ?_, fun x N => ?_⟩
  · have hr := hrem0 t M ht
    set I : ℝ := ∫ w in Set.Ioi (0 : ℝ),
      w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))
    have hI_int : MeasureTheory.IntegrableOn
        (fun w : ℝ => w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)))
        (Set.Ioi 0) := by
      refine (sech_moment_integrable (2 * M)).mono'
        (Continuous.div (by continuity) (by continuity) fun w => by positivity).aestronglyMeasurable
        ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Set.mem_Ioi] at hw
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (pow_pos hw _).le (Real.cosh_pos _)
        (le_mul_of_one_le_left (Real.cosh_pos _).le (by nlinarith [sq_nonneg (t * w)]))
    have hI_pos : 0 < I := by
      change 0 < ∫ w in Set.Ioi (0 : ℝ),
        w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
            rw [Set.mem_Ioi] at hw; positivity) hI_int]
      have hsup : Set.Ioi (0 : ℝ) ⊆ Function.support
          (fun w : ℝ => w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))) ∩
            Set.Ioi 0 := fun w hw => by
        refine ⟨ne_of_gt ?_, hw⟩; rw [Set.mem_Ioi] at hw; positivity
      exact lt_of_lt_of_le (by simp) (MeasureTheory.measure_mono hsup)
    have hI_lt : I < |(eulerSecant (2 * M) : ℝ)| := by
      have hmom := sech_moment_eq_eulerSecant M
      have habs : |(eulerSecant (2 * M) : ℝ)| =
          ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * M) / Real.cosh (Real.pi * w / 2) := by
        have hpos : 0 < (-1 : ℝ) ^ M * (eulerSecant (2 * M) : ℝ) := by
          linarith [eulerSecant_dirichlet_beta_and_ogf_divergence.2.2.1 M,
            show (0 : ℝ) < ((2 * M).factorial : ℝ) * (2 / Real.pi) ^ (2 * M + 1) by
              have := Real.pi_pos; positivity]
        calc |(eulerSecant (2 * M) : ℝ)|
            = |(-1 : ℝ) ^ M * (eulerSecant (2 * M) : ℝ)| := by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ = (-1 : ℝ) ^ M * (eulerSecant (2 * M) : ℝ) := abs_of_pos hpos
          _ = _ := hmom.symm
      rw [habs]
      have hdiff_pos : 0 < ∫ w in Set.Ioi (0 : ℝ),
          (w ^ (2 * M) / Real.cosh (Real.pi * w / 2) -
            w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))) := by
        have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] fun w : ℝ =>
            w ^ (2 * M) / Real.cosh (Real.pi * w / 2) -
              w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2)) := by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w hw
          rw [Set.mem_Ioi] at hw
          exact sub_nonneg.mpr (div_le_div_of_nonneg_left (pow_pos hw _).le (Real.cosh_pos _)
            (le_mul_of_one_le_left (Real.cosh_pos _).le (by nlinarith [sq_nonneg (t * w)])))
        rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn
          ((sech_moment_integrable (2 * M)).sub hI_int)]
        have hsup : Set.Ioi (0 : ℝ) ⊆ Function.support (fun w : ℝ =>
            w ^ (2 * M) / Real.cosh (Real.pi * w / 2) -
              w ^ (2 * M) / ((1 + t ^ 2 * w ^ 2) * Real.cosh (Real.pi * w / 2))) ∩
              Set.Ioi 0 := fun w hw => by
          refine ⟨(sub_pos.mpr ?_).ne', hw⟩
          rw [Set.mem_Ioi] at hw
          have htw : 0 < t ^ 2 * w ^ 2 := mul_pos (sq_pos_of_ne_zero ht.ne) (sq_pos_of_pos hw)
          exact div_lt_div_of_pos_left (pow_pos hw _) (Real.cosh_pos _)
            (lt_mul_of_one_lt_left (Real.cosh_pos _) (by linarith))
        exact lt_of_lt_of_le (by simp) (MeasureTheory.measure_mono hsup)
      rw [MeasureTheory.integral_sub (sech_moment_integrable (2 * M)) hI_int] at hdiff_pos
      linarith
    have ht_pos : 0 < t ^ (2 * M) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero ht.ne) M
    refine ⟨?_, ?_⟩
    · rw [hr, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul]
      exact mul_pos ht_pos hI_pos
    · rw [hr, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_of_pos hI_pos, mul_comm]
      exact mul_lt_mul_of_pos_right hI_lt (pow_pos (abs_pos.mpr ht.ne) _)
  · -- General two-variable Poincare asymptotic expansion for all x ∈ ℝ and N ∈ ℕ as t → 0⁻
    -- Establish |exp(x v) / cosh v - ∑_{m ≤ N} W_m(x) v^m / m!| ≤ C * |v|^(N + 1) * exp(|x| |v|)
    let a : ℕ → ℝ := fun k => (eulerSecant k : ℝ) / (k.factorial : ℝ)
    let b : ℕ → ℝ := fun j => x ^ j / (j.factorial : ℝ)
    have hsech_N : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ v : ℝ,
        |(Real.cosh v)⁻¹ - ∑ k ∈ Finset.range (N + 1), a k * v ^ k| ≤ C1 * |v| ^ (N + 1) := by
      set M : ℕ := N / 2
      have hsum_eq : ∀ v : ℝ, ∑ k ∈ Finset.range (N + 1), a k * v ^ k =
          ∑ j ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ j * (∫ w in Set.Ioi (0 : ℝ),
              w ^ (2 * j) / Real.cosh (Real.pi * w / 2)) *
              v ^ (2 * j) / ((2 * j).factorial : ℝ) := fun v => by
        have hcongr : ∀ j ∈ Finset.range (M + 1),
            a (2 * j) * v ^ (2 * j) =
              (-1 : ℝ) ^ j * (∫ w in Set.Ioi (0 : ℝ),
                w ^ (2 * j) / Real.cosh (Real.pi * w / 2)) *
                v ^ (2 * j) / ((2 * j).factorial : ℝ) := fun j _ => by
          rw [sech_moment_eq_eulerSecant j]; simp only [a]
          have hs : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * (eulerSecant (2 * j) : ℝ)) =
              (eulerSecant (2 * j) : ℝ) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
          rw [hs]; ring
        have hinj : Set.InjOn (fun j : ℕ => 2 * j) (Finset.range (N / 2 + 1) : Set ℕ) :=
          fun _ _ _ _ h => by dsimp only at h; omega
        rw [← Finset.sum_congr rfl hcongr,
          ← Finset.sum_image (f := fun k => a k * v ^ k) hinj]
        refine (Finset.sum_subset (fun k hk => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          have hjM : j < M + 1 := Finset.mem_range.mp hj
          have hMN : M = N / 2 := rfl
          exact Finset.mem_range.mpr (by omega))
          fun k hk hni => ?_).symm
        have hkr := Finset.mem_range.mp hk
        have ho : k % 2 = 1 := by
          by_contra he
          exact hni (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩)
        simp [a, eulerSecant_odd ho]
      let K1 : ℝ := (∫ w in Set.Ioi (0 : ℝ), w ^ (2 * M + 2) / Real.cosh (Real.pi * w / 2)) /
        ((2 * M + 2).factorial : ℝ)
      have hK1 : 0 ≤ K1 := div_nonneg
        (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun w hw => by
          rw [Set.mem_Ioi] at hw; positivity) (Nat.cast_nonneg _)
      let K2 : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), |a k|
      have hK2 : 0 ≤ K2 := by
        have : (0 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), |a k| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      refine ⟨K1 + K2, add_nonneg hK1 hK2, fun v => ?_⟩
      by_cases hv : |v| ≤ 1
      · have h := sech_taylor_bound M v
        rw [← hsum_eq v] at h
        have hpow : |v| ^ (2 * M + 2) ≤ |v| ^ (N + 1) :=
          pow_le_pow_of_le_one (abs_nonneg v) hv (by omega)
        calc |(Real.cosh v)⁻¹ - ∑ k ∈ Finset.range (N + 1), a k * v ^ k|
            ≤ K1 * |v| ^ (2 * M + 2) := by simpa [K1, mul_div_assoc, div_mul_eq_mul_div] using h
          _ ≤ K1 * |v| ^ (N + 1) := mul_le_mul_of_nonneg_left hpow hK1
          _ ≤ (K1 + K2) * |v| ^ (N + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · have hv1 : 1 ≤ |v| := (lt_of_not_ge hv).le
        have hsech1 : |(Real.cosh v)⁻¹| ≤ 1 := by
          rw [abs_inv, abs_of_pos (Real.cosh_pos v)]
          refine inv_le_one_of_one_le₀ ?_
          rw [Real.cosh_eq, Real.exp_neg]
          have hep : 0 < Real.exp v := Real.exp_pos v
          have hsq : 0 ≤ (Real.exp v - 1) ^ 2 := sq_nonneg _
          have hinv : Real.exp v * (Real.exp v)⁻¹ = 1 := mul_inv_cancel₀ hep.ne'
          nlinarith
        calc |(Real.cosh v)⁻¹ - ∑ k ∈ Finset.range (N + 1), a k * v ^ k|
            ≤ |(Real.cosh v)⁻¹| + ∑ k ∈ Finset.range (N + 1), |a k * v ^ k| :=
              (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
          _ ≤ 1 * |v| ^ (N + 1) + ∑ k ∈ Finset.range (N + 1), |a k| * |v| ^ (N + 1) := by
              refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
              · rw [one_mul]; exact hsech1.trans (one_le_pow₀ hv1)
              · rw [abs_mul, abs_pow]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hv1 (by simp at hk; omega)) (abs_nonneg _)
          _ = K2 * |v| ^ (N + 1) := by simp only [K2, add_mul, one_mul, Finset.sum_mul]
          _ ≤ (K1 + K2) * |v| ^ (N + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hexp_N : ∀ v : ℝ,
        |Real.exp (x * v) - ∑ j ∈ Finset.range (N + 1), b j * v ^ j| ≤
          (|x| * |v|) ^ (N + 1) * Real.exp (|x| * |v|) := by
      intro v
      have hgen : ∀ (n : ℕ) (y : ℝ),
          |Real.exp y - ∑ j ∈ Finset.range n, y ^ j / (j.factorial : ℝ)| ≤
            |y| ^ n * Real.exp |y| := by
        intro n
        induction n with
        | zero =>
          intro y
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul,
            abs_of_pos (Real.exp_pos y)]
          exact Real.exp_le_exp.mpr (le_abs_self y)
        | succ n ih =>
          intro y
          let g : ℝ → ℝ := fun s =>
            Real.exp s - ∑ j ∈ Finset.range (n + 1), s ^ j / (j.factorial : ℝ)
          let g' : ℝ → ℝ := fun s =>
            Real.exp s - ∑ j ∈ Finset.range n, s ^ j / (j.factorial : ℝ)
          have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
            have hrew : g = fun u => Real.exp u - 1 - ∑ j ∈ Finset.range n,
                u ^ (j + 1) / ((j + 1).factorial : ℝ) := funext fun u => by
              simp only [g]; rw [Finset.sum_range_succ']
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
            rw [hrew]
            refine ((Real.hasDerivAt_exp s).sub_const 1).sub ?_
            have hs := HasDerivAt.fun_sum (u := Finset.range n) fun j _ =>
              (hasDerivAt_pow (j + 1) s).div_const (((j + 1).factorial : ℝ))
            refine hs.congr_deriv (Finset.sum_congr rfl fun j _ => ?_)
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
            have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have h2 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp
          have hg0 : g 0 = 0 := by simp [g, Finset.sum_range_succ']
          have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
            (by simp only [g']; exact (by fun_prop : Continuous g').intervalIntegrable 0 y)
          rw [hg0, sub_zero] at hint
          change |g y| ≤ _
          rw [← hint]
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := |y| ^ n * Real.exp |y|) fun s hs => by
              have hsy : |s| ≤ |y| := by
                have hs' : s ∈ Set.Ioc 0 y ∪ Set.Ioc y 0 := by
                  have h1 : s ∈ Set.uIoc 0 y := hs; rwa [Set.uIoc_eq_union] at h1
                exact hs'.elim
                  (fun ⟨h1, h2⟩ => by rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2)
                  (fun ⟨h1, h2⟩ => by rw [abs_of_nonpos h2, abs_of_neg (h1.trans_le h2)]; linarith)
              rw [Real.norm_eq_abs]
              exact (ih s).trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) hsy n)
                (Real.exp_le_exp.mpr hsy) (Real.exp_pos _).le (by positivity))
          rw [Real.norm_eq_abs, sub_zero] at hle
          calc |∫ s in (0 : ℝ)..y, g' s|
              ≤ |y| ^ n * Real.exp |y| * |y| := hle
            _ = |y| ^ (n + 1) * Real.exp |y| := by rw [pow_succ]; ring
      have h := hgen (N + 1) (x * v)
      rw [abs_mul] at h
      simpa only [b, mul_pow, div_mul_eq_mul_div] using h
    obtain ⟨C1, hC1, hC1_bd⟩ := hsech_N
    let High : ℝ := ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p => N + 1 ≤ p.1 + p.2),
        |a p.1 * b p.2| * (((p.1 + p.2 - (N + 1)).factorial : ℕ) : ℝ)
    let Ctot : ℝ := C1 + |x| ^ (N + 1) + High
    have hCtot : 0 ≤ Ctot := by
      have : 0 ≤ High := Finset.sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
      positivity
    have hrem_pt : ∀ v : ℝ,
        |Real.exp (x * v) / Real.cosh v -
          ∑ m ∈ Finset.range (N + 1), (swissKnifePoly m).eval x * v ^ m / (m.factorial : ℝ)| ≤
          Ctot * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) := by
      intro v
      set PA : ℝ := ∑ k ∈ Finset.range (N + 1), a k * v ^ k
      set PB : ℝ := ∑ j ∈ Finset.range (N + 1), b j * v ^ j
      have hPB_bd : |PB| ≤ Real.exp (|x| * |v|) := by
        calc |PB| ≤ ∑ j ∈ Finset.range (N + 1), (|x| * |v|) ^ j / (j.factorial : ℝ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                simp only [b, abs_mul, abs_div, abs_pow, mul_pow, div_mul_eq_mul_div]
                rw [abs_of_nonneg (show (0 : ℝ) ≤ (j.factorial : ℝ) from Nat.cast_nonneg _)])
          _ ≤ Real.exp (|x| * |v|) := Real.sum_le_exp_of_nonneg (by positivity) (N + 1)
      have hprod_split : PA * PB =
          (∑ m ∈ Finset.range (N + 1), (swissKnifePoly m).eval x * v ^ m / (m.factorial : ℝ)) +
          ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p => N + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (p.1 + p.2) := by
        have hmul : PA * PB = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            a p.1 * b p.2 * v ^ (p.1 + p.2) := by
          simp only [PA, PB, Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
        rw [hmul, ← Finset.sum_filter_add_sum_filter_not
          (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p => p.1 + p.2 < N + 1)]
        congr 1
        · have hlow : (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
                (fun p => p.1 + p.2 < N + 1), a p.1 * b p.2 * v ^ (p.1 + p.2)) =
              ∑ m ∈ Finset.range (N + 1),
                (∑ k ∈ Finset.range (m + 1), a k * b (m - k)) * v ^ m := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
            · rintro ⟨i, j⟩ hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
                Finset.mem_sigma] at hp ⊢; omega
            · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
              simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.2 (by omega)
            · rintro ⟨m, k⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_range] at hp
              exact ⟨(k, m - k), by
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega,
                Sigma.ext (show k + (m - k) = m by omega) (heq_of_eq rfl)⟩
            · rintro ⟨i, j⟩ _; simp
          rw [hlow]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [swissKnifePoly_eval, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
              (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
          simp only [a, b]
          rw [← hch]
          have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h2 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h3 : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
          field_simp
        · congr 1; ext p; simp
      have hdecomp : Real.exp (x * v) / Real.cosh v -
          (∑ m ∈ Finset.range (N + 1), (swissKnifePoly m).eval x * v ^ m / (m.factorial : ℝ)) =
          ((Real.cosh v)⁻¹ - PA) * PB +
          (Real.cosh v)⁻¹ * (Real.exp (x * v) - PB) +
          ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p => N + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (p.1 + p.2) := by
        rw [div_eq_mul_inv]; linarith [hprod_split]
      have hexp_mono : Real.exp (|x| * |v|) ≤ Real.exp ((|x| + 1) * |v|) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg v])
      have hb1 : |((Real.cosh v)⁻¹ - PA) * PB| ≤
          C1 * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) := by
        rw [abs_mul]
        calc |(Real.cosh v)⁻¹ - PA| * |PB|
            ≤ (C1 * |v| ^ (N + 1)) * Real.exp (|x| * |v|) :=
              mul_le_mul (hC1_bd v) hPB_bd (abs_nonneg _) (by positivity)
          _ ≤ C1 * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) :=
              mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      have hb2 : |(Real.cosh v)⁻¹ * (Real.exp (x * v) - PB)| ≤
          |x| ^ (N + 1) * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) := by
        rw [abs_mul]
        have hs1 : |(Real.cosh v)⁻¹| ≤ 1 := by
          rw [abs_inv, abs_of_pos (Real.cosh_pos v)]
          refine inv_le_one_of_one_le₀ ?_
          rw [Real.cosh_eq, Real.exp_neg]
          have hep : 0 < Real.exp v := Real.exp_pos v
          nlinarith [sq_nonneg (Real.exp v - 1), mul_inv_cancel₀ hep.ne']
        calc |(Real.cosh v)⁻¹| * |Real.exp (x * v) - PB|
            ≤ 1 * ((|x| * |v|) ^ (N + 1) * Real.exp (|x| * |v|)) :=
              mul_le_mul hs1 (hexp_N v) (abs_nonneg _) zero_le_one
          _ = |x| ^ (N + 1) * |v| ^ (N + 1) * Real.exp (|x| * |v|) := by rw [mul_pow, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      have hb3 : |∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p => N + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (p.1 + p.2)| ≤
          High * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) := by
        have hpow_exp : ∀ d : ℕ, |v| ^ d ≤ (d.factorial : ℝ) * Real.exp |v| := fun d => by
          have hs := Real.sum_le_exp_of_nonneg (abs_nonneg v) (d + 1)
          have hsingle : |v| ^ d / (d.factorial : ℝ) ≤
              ∑ i ∈ Finset.range (d + 1), |v| ^ i / (i.factorial : ℝ) :=
            Finset.single_le_sum (f := fun i => |v| ^ i / (i.factorial : ℝ))
              (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
          have hf : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
          have hm := (div_le_iff₀ hf).mp (hsingle.trans hs)
          linarith
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsum_le : (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p => N + 1 ≤ p.1 + p.2), |a p.1 * b p.2 * v ^ (p.1 + p.2)|) ≤
            High * (|v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          set d : ℕ := p.1 + p.2 - (N + 1)
          rw [abs_mul, abs_pow, show p.1 + p.2 = N + 1 + d by omega, pow_add]
          have hde : |v| ^ d ≤ (d.factorial : ℝ) * Real.exp ((|x| + 1) * |v|) :=
            (hpow_exp d).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x, abs_nonneg v]))
              (Nat.cast_nonneg _))
          calc |a p.1 * b p.2| * (|v| ^ (N + 1) * |v| ^ d)
              ≤ |a p.1 * b p.2| *
                  (|v| ^ (N + 1) * ((d.factorial : ℝ) * Real.exp ((|x| + 1) * |v|))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hde (by positivity)) (abs_nonneg _)
            _ = |a p.1 * b p.2| * ((p.1 + p.2 - (N + 1)).factorial : ℝ) *
                  (|v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|)) := by
                change _ = |a p.1 * b p.2| * (d.factorial : ℝ) * _; ring
        linarith
      rw [hdecomp]
      have htri : |((Real.cosh v)⁻¹ - PA) * PB + (Real.cosh v)⁻¹ * (Real.exp (x * v) - PB) +
            ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p => N + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (p.1 + p.2)| ≤
          |((Real.cosh v)⁻¹ - PA) * PB| + |(Real.cosh v)⁻¹ * (Real.exp (x * v) - PB)| +
            |∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p => N + 1 ≤ p.1 + p.2), a p.1 * b p.2 * v ^ (p.1 + p.2)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      have hsumC : (C1 + |x| ^ (N + 1) + High) * |v| ^ (N + 1) *
          Real.exp ((|x| + 1) * |v|) =
          C1 * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) +
          |x| ^ (N + 1) * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) +
          High * |v| ^ (N + 1) * Real.exp ((|x| + 1) * |v|) := by ring
      simp only [Ctot]; linarith
    set δ : ℝ := 1 / (2 * (|x| + ((N : ℝ) + 2)))
    have hδ : 0 < δ := by positivity
    have hbd_t : ∀ t ∈ Set.Ioo (-δ) 0,
        |(balaResummation x t - ∑ m ∈ Finset.range N, (swissKnifePoly m).eval x * t ^ m) / t ^ N -
          (swissKnifePoly N).eval x| ≤
          Ctot * ((N + 1).factorial : ℝ) * (2 : ℝ) ^ (N + 2) * |t| := by
      intro t ht
      have ht_neg : t < 0 := ht.2
      have htabs : |t| < δ := by rw [abs_of_neg ht_neg]; linarith [ht.1]
      have hrate : (|x| + 1) * |t| ≤ 1 / 2 := by
        have h1 : (|x| + 1) * δ ≤ 1 / 2 := by
          simp only [δ]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          linarith
        exact (mul_le_mul_of_nonneg_left htabs.le (by positivity)).trans h1
      have hx_gt : 1 / t < x := by
        have h1 : |x| * |t| < 1 := by linarith [abs_nonneg t]
        have h2 : (-x) * (-t) < 1 := by
          have : -x ≤ |x| := neg_le_abs x
          rw [abs_of_neg ht_neg] at h1
          nlinarith
        rw [div_lt_iff_of_neg ht_neg]; linarith
      obtain ⟨_, hint_b, hlb⟩ := balaResummation_laplace_borel x t ht_neg (by linarith)
        (by have := mul_lt_mul_of_neg_right hx_gt ht_neg;
            rw [one_div_mul_cancel ht_neg.ne] at this; linarith)
      have halg : (balaResummation x t -
          ∑ m ∈ Finset.range N, (swissKnifePoly m).eval x * t ^ m) / t ^ N -
          (swissKnifePoly N).eval x =
          (balaResummation x t -
            ∑ m ∈ Finset.range (N + 1), (swissKnifePoly m).eval x * t ^ m) / t ^ N := by
        rw [Finset.sum_range_succ]
        have htN : t ^ N ≠ 0 := pow_ne_zero N ht_neg.ne
        field_simp; ring
      rw [halg, abs_div, abs_pow]
      have hsum_int : (∑ m ∈ Finset.range (N + 1), (swissKnifePoly m).eval x * t ^ m) =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) *
            ∑ m ∈ Finset.range (N + 1),
              (swissKnifePoly m).eval x * (t * u) ^ m / (m.factorial : ℝ) := by
        simp_rw [Finset.mul_sum]
        have hint_m : ∀ m : ℕ, MeasureTheory.IntegrableOn
            (fun u : ℝ => Real.exp (-u) *
              ((swissKnifePoly m).eval x * (t * u) ^ m / (m.factorial : ℝ))) (Set.Ioi 0) :=
          fun m => by
            have h := ((integral_pow_mul_exp_Ioi one_pos m).1).const_mul
              ((swissKnifePoly m).eval x * t ^ m / (m.factorial : ℝ))
            exact MeasureTheory.IntegrableOn.congr_fun h
              (fun u _ => by rw [mul_pow]; ring_nf) measurableSet_Ioi
        rw [MeasureTheory.integral_finsetSum _ fun m _ => hint_m m]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hrw : ∀ u : ℝ, Real.exp (-u) *
            ((swissKnifePoly m).eval x * (t * u) ^ m / (m.factorial : ℝ)) =
            ((swissKnifePoly m).eval x * t ^ m / (m.factorial : ℝ)) *
              (u ^ m * Real.exp (-1 * u)) := fun u => by rw [mul_pow]; ring_nf
        simp_rw [hrw]
        rw [MeasureTheory.integral_const_mul, (integral_pow_mul_exp_Ioi one_pos m).2]
        have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        simp only [one_pow, div_one]; field_simp
      rw [hlb, hsum_int, ← MeasureTheory.integral_sub hint_b (by
        simp_rw [Finset.mul_sum]
        exact MeasureTheory.integrable_finsetSum _ fun m _ =>
          MeasureTheory.IntegrableOn.congr_fun
            (((integral_pow_mul_exp_Ioi one_pos m).1).const_mul
              ((swissKnifePoly m).eval x * t ^ m / (m.factorial : ℝ)))
            (fun u _ => by rw [mul_pow]; ring_nf) measurableSet_Ioi)]
      have hdom := ((integral_pow_mul_exp_Ioi (by norm_num : (0 : ℝ) < 1 / 2) (N + 1)).1).const_mul
        (Ctot * |t| ^ (N + 1))
      have hle := MeasureTheory.norm_integral_le_of_norm_le
        (f := fun u : ℝ => Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u) -
          Real.exp (-u) * ∑ m ∈ Finset.range (N + 1),
            (swissKnifePoly m).eval x * (t * u) ^ m / (m.factorial : ℝ)) hdom ?_
      · rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul,
          (integral_pow_mul_exp_Ioi (by norm_num : (0 : ℝ) < 1 / 2) (N + 1)).2] at hle
        have htp : 0 < |t| ^ N := pow_pos (abs_pos.mpr ht_neg.ne) N
        rw [div_le_iff₀ htp]
        calc |∫ u in Set.Ioi (0 : ℝ),
              (Real.exp (-u) * Real.exp (x * t * u) / Real.cosh (t * u) -
                Real.exp (-u) * ∑ m ∈ Finset.range (N + 1),
                  (swissKnifePoly m).eval x * (t * u) ^ m / (m.factorial : ℝ))|
            ≤ Ctot * |t| ^ (N + 1) * (((N + 1).factorial : ℝ) / (1 / 2 : ℝ) ^ (N + 2)) := hle
          _ = Ctot * ((N + 1).factorial : ℝ) * (2 : ℝ) ^ (N + 2) * |t| * |t| ^ N := by
              rw [one_div, inv_pow, div_inv_eq_mul, pow_succ |t| N]; ring
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Set.mem_Ioi] at hu
        rw [mul_div_assoc, ← mul_sub, show x * t * u = x * (t * u) by ring,
          Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hp := hrem_pt (t * u)
        rw [abs_mul, abs_of_pos hu, mul_pow] at hp
        calc Real.exp (-u) * |Real.exp (x * (t * u)) / Real.cosh (t * u) -
              ∑ m ∈ Finset.range (N + 1),
                (swissKnifePoly m).eval x * (t * u) ^ m / (m.factorial : ℝ)|
            ≤ Real.exp (-u) *
                (Ctot * (|t| ^ (N + 1) * u ^ (N + 1)) *
                  Real.exp ((|x| + 1) * (|t| * u))) :=
              mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
          _ = Ctot * |t| ^ (N + 1) *
                (u ^ (N + 1) * Real.exp ((-1 + (|x| + 1) * |t|) * u)) := by
              have he : Real.exp (-u) * Real.exp ((|x| + 1) * (|t| * u)) =
                  Real.exp ((-1 + (|x| + 1) * |t|) * u) := by
                rw [← Real.exp_add]; congr 1; ring
              calc Real.exp (-u) *
                    (Ctot * (|t| ^ (N + 1) * u ^ (N + 1)) * Real.exp ((|x| + 1) * (|t| * u)))
                  = Ctot * |t| ^ (N + 1) *
                      (u ^ (N + 1) * (Real.exp (-u) * Real.exp ((|x| + 1) * (|t| * u)))) := by ring
                _ = _ := by rw [he]
          _ ≤ Ctot * |t| ^ (N + 1) * (u ^ (N + 1) * Real.exp (-(1 / 2) * u)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
                (by positivity)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Filter.Tendsto
        (fun t : ℝ => Ctot * ((N + 1).factorial : ℝ) * (2 : ℝ) ^ (N + 2) * |t|)
        (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (continuous_abs.continuousAt (x := (0 : ℝ)))
      simpa using h0.const_mul (Ctot * ((N + 1).factorial : ℝ) * (2 : ℝ) ^ (N + 2))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    have hmem : Set.Ioo (-δ) 0 ∈ nhdsWithin 0 (Set.Iio 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioi (-δ), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith), fun t ht => ⟨ht.1, ht.2⟩⟩
    filter_upwards [hmem] with t ht
    rw [Real.norm_eq_abs]
    exact hbd_t t ht

/-! ### Section 4. Formal Orthogonal Polynomials, Continued J-Fraction, and Superfactorial Hankel
Determinants -/

private def rogersMat : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => -rogersMat n 1
  | n + 1, m + 1 => rogersMat n m - ((m + 2 : ℕ) : ℤ) ^ 2 * rogersMat n (m + 2)

private lemma rogersMat_eq_zero_of_lt : ∀ {n m : ℕ}, n < m → rogersMat n m = 0
  | 0, _ + 1, _ => rfl
  | n + 1, m + 1, h => by
    simp only [rogersMat, rogersMat_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
      rogersMat_eq_zero_of_lt (show n < m + 2 by omega), mul_zero, sub_zero]

private lemma rogersMat_diag : ∀ m : ℕ, rogersMat m m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [rogersMat, rogersMat_diag m,
      rogersMat_eq_zero_of_lt (show m < m + 2 by omega), mul_zero, sub_zero]

private lemma rogersMat_odd : ∀ {n m : ℕ}, (n + m) % 2 = 1 → rogersMat n m = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by
    simp only [rogersMat, rogersMat_odd (show (n + 1) % 2 = 1 by omega), neg_zero]
  | n + 1, m + 1, h => by
    simp only [rogersMat, rogersMat_odd (show (n + m) % 2 = 1 by omega),
      rogersMat_odd (show (n + (m + 2)) % 2 = 1 by omega), mul_zero, sub_zero]

private lemma real_hasDerivAt_cosh (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have hfn : Real.cosh = fun u => (Real.exp u + Real.exp (-u)) / 2 :=
    funext fun u => Real.cosh_eq u
  rw [hfn, Real.sinh_eq]
  have h := ((Real.hasDerivAt_exp t).add
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)).div_const 2
  exact h.congr_deriv (by ring)

private lemma real_hasDerivAt_sinh (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have hfn : Real.sinh = fun u => (Real.exp u - Real.exp (-u)) / 2 :=
    funext fun u => Real.sinh_eq u
  rw [hfn, Real.cosh_eq]
  have h := ((Real.hasDerivAt_exp t).sub
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)).div_const 2
  exact h.congr_deriv (by ring)

private lemma rogersMat_zero_eq_eulerSecant (n : ℕ) : rogersMat n 0 = eulerSecant n := by
  let g : ℕ → ℝ → ℝ := fun m t =>
    (-1 : ℝ) ^ m * (m.factorial : ℝ) * (Real.sinh t) ^ m / (Real.cosh t) ^ (m + 1)
  have hg0 : ∀ m : ℕ, g m 0 = if m = 0 then 1 else 0 := fun m => by
    cases m <;> simp [g]
  have hg_deriv : ∀ (m : ℕ) (t : ℝ), HasDerivAt (g m)
      (if m = 0 then g 1 t
       else -((m : ℝ) ^ 2) * g (m - 1) t + g (m + 1) t) t := by
    intro m t
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    cases m with
    | zero =>
      simp only [↓reduceIte]
      have hrew : g 0 = fun u => (Real.cosh u)⁻¹ := funext fun u => by simp [g]
      rw [hrew]
      have hd := (real_hasDerivAt_cosh t).inv hc
      refine hd.congr_deriv ?_
      simp [g]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hnum : HasDerivAt (fun u => (Real.sinh u) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (Real.sinh t) ^ m * Real.cosh t) t := by
        exact ((real_hasDerivAt_sinh t).pow (m + 1)).congr_deriv
          (by rw [show m + 1 - 1 = m by omega])
      have hden : HasDerivAt (fun u => (Real.cosh u) ^ (m + 2))
          (((m + 2 : ℕ) : ℝ) * (Real.cosh t) ^ (m + 1) * Real.sinh t) t := by
        exact ((real_hasDerivAt_cosh t).pow (m + 2)).congr_deriv
          (by rw [show m + 2 - 1 = m + 1 by omega])
      have hq := (hnum.div hden (pow_ne_zero _ hc)).const_mul
        ((-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))
      have hfn : g (m + 1) = fun u => (-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) *
          ((Real.sinh u) ^ (m + 1) / (Real.cosh u) ^ (m + 2)) :=
        funext fun u => by simp [g, mul_div_assoc]
      rw [hfn]
      refine hq.congr_deriv ?_
      simp only [g, Nat.factorial_succ (m + 1), Nat.factorial_succ m,
        pow_succ (-1 : ℝ) (m + 1), pow_succ (-1 : ℝ) m,
        pow_succ (Real.sinh t) (m + 1), pow_succ (Real.sinh t) m,
        pow_succ (Real.cosh t) (m + 2), pow_succ (Real.cosh t) (m + 1),
        pow_succ (Real.cosh t) m]
      push_cast
      have hcp : (Real.cosh t) ^ m ≠ 0 := pow_ne_zero m hc
      field_simp
      ring
  let D : ℕ → ℝ → ℝ := fun k t =>
    ∑ m ∈ Finset.range (k + 1), (rogersMat k m : ℝ) * g m t
  have hD_deriv : ∀ (k : ℕ) (t : ℝ), HasDerivAt (D k) (D (k + 1) t) t := by
    intro k t
    have hs := HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun m _ =>
      (hg_deriv m t).const_mul (rogersMat k m : ℝ)
    refine hs.congr_deriv ?_
    simp only [D]
    rw [Finset.sum_range_succ' _ (k + 1)]
    simp only [rogersMat, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hsplit : ∑ m ∈ Finset.range (k + 1),
        (rogersMat k m : ℝ) *
          (if m = 0 then g 1 t else -((m : ℝ) ^ 2) * g (m - 1) t + g (m + 1) t) =
        (∑ m ∈ Finset.range (k + 1), (rogersMat k m : ℝ) * g (m + 1) t) -
        (∑ m ∈ Finset.range k,
          (rogersMat k (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 * g m t)) := by
      rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ' _ k]
      simp only [↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hexp : ∑ x ∈ Finset.range k, (rogersMat k (x + 1) : ℝ) *
          (-(((x + 1 : ℕ) : ℝ) ^ 2) * g x t + g (x + 2) t) =
          (∑ x ∈ Finset.range k, (rogersMat k (x + 1) : ℝ) * g (x + 2) t) -
          (∑ x ∈ Finset.range k,
            (rogersMat k (x + 1) : ℝ) * (((x + 1 : ℕ) : ℝ) ^ 2 * g x t)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hexp]; ring
    rw [hsplit]
    have hshift : (∑ m ∈ Finset.range k,
          (rogersMat k (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 * g m t)) =
        (rogersMat k 1 : ℝ) * g 0 t +
        ∑ m ∈ Finset.range (k + 1),
          (((m + 2 : ℕ) : ℝ) ^ 2 * (rogersMat k (m + 2) : ℝ)) * g (m + 1) t := by
      cases k with
      | zero =>
        simp [rogersMat_eq_zero_of_lt (show 0 < 1 by omega),
          rogersMat_eq_zero_of_lt (show 0 < 2 by omega)]
      | succ k =>
        rw [Finset.sum_range_succ' _ k]
        simp only [Nat.cast_one, one_pow, one_mul, zero_add]
        rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k]
        simp only [rogersMat_eq_zero_of_lt (show k + 1 < k + 2 by omega),
          rogersMat_eq_zero_of_lt (show k + 1 < k + 3 by omega),
          Int.cast_zero, mul_zero, zero_mul, add_zero]
        rw [add_comm]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ => ?_)
        rw [show m + 1 + 1 = m + 2 by omega]; push_cast; ring
    rw [hshift]
    have hsub_sum : (∑ m ∈ Finset.range (k + 1), (rogersMat k m : ℝ) * g (m + 1) t) -
        (∑ m ∈ Finset.range (k + 1),
          (((m + 2 : ℕ) : ℝ) ^ 2 * (rogersMat k (m + 2) : ℝ)) * g (m + 1) t) =
        ∑ m ∈ Finset.range (k + 1),
          ((rogersMat k m : ℝ) - ((m + 2 : ℕ) : ℝ) ^ 2 * (rogersMat k (m + 2) : ℝ)) *
            g (m + 1) t := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
    push_cast at hsub_sum ⊢
    linarith
  let cs : ℕ → ℝ → ℝ := fun j t => if j % 2 = 0 then Real.cosh t else Real.sinh t
  have hcs_deriv : ∀ (j : ℕ) (t : ℝ), HasDerivAt (cs j) (cs (j + 1) t) t := fun j t => by
    by_cases hj : j % 2 = 0
    · have h1 : (j + 1) % 2 ≠ 0 := by omega
      have hfn : cs j = Real.cosh := funext fun u => if_pos hj
      rw [hfn]; simpa [cs, h1] using real_hasDerivAt_cosh t
    · have h1 : (j + 1) % 2 = 0 := by omega
      have hfn : cs j = Real.sinh := funext fun u => if_neg hj
      rw [hfn]; simpa [cs, h1] using real_hasDerivAt_sinh t
  let H : ℕ → ℝ → ℝ := fun k t =>
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * cs (k - j) t * D j t
  have hH_deriv : ∀ (k : ℕ) (t : ℝ), HasDerivAt (H k) (H (k + 1) t) t := fun k t => by
    have hs' : HasDerivAt (H k)
        (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * cs (k - j + 1) t * D j t +
            (k.choose j : ℝ) * cs (k - j) t * D (j + 1) t)) t := by
      refine HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ => ?_
      exact ((hcs_deriv (k - j) t).const_mul (k.choose j : ℝ)).mul (hD_deriv j t)
    refine hs'.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    simp only [H]
    rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ k,
      Finset.sum_range_succ _ k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self]
    have hcomb : (∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℝ) * cs (k - (j + 1) + 1) t * D (j + 1) t) +
        (∑ j ∈ Finset.range k, (k.choose j : ℝ) * cs (k - j) t * D (j + 1) t) =
        ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : ℝ) * cs (k + 1 - (j + 1)) t * D (j + 1) t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show k - (j + 1) + 1 = k - j by omega, show k + 1 - (j + 1) = k - j by omega,
        Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hlast : (∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose (j + 1) : ℝ) * cs (k + 1 - (j + 1)) t * D (j + 1) t) =
        (∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : ℝ) * cs (k + 1 - (j + 1)) t * D (j + 1) t) +
        cs 0 t * D (k + 1) t := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
    rw [hlast, ← hcomb]; ring
  have hH_val : ∀ (k : ℕ) (t : ℝ), H k t = if k = 0 then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro t
      have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
      simp [H, cs, D, g, rogersMat, hc]
    | succ k ih =>
      intro t
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hconst : H k = fun _ => if k = 0 then (1 : ℝ) else 0 := funext ih
      have hd1 := hH_deriv k t
      rw [hconst] at hd1
      exact hd1.unique (hasDerivAt_const t _)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [rogersMat, eulerSecant_zero]
    · by_cases hno : n % 2 = 1
      · rw [rogersMat_odd (by omega), eulerSecant_odd hno]
      · have hne : n % 2 = 0 := by omega
        have h0 := hH_val n 0
        rw [if_neg hn0] at h0
        have hD0 : ∀ j : ℕ, D j 0 = (rogersMat j 0 : ℝ) := fun j => by
          simp only [D, hg0, mul_ite, mul_one, mul_zero]
          simp
        have hterm : ∀ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * cs (n - j) 0 * D j 0 =
              (n.choose j : ℝ) * (rogersMat j 0 : ℝ) := by
          intro j hj
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hD0 j]
          by_cases hje : j % 2 = 0
          · have : (n - j) % 2 = 0 := by omega
            simp [cs, this]
          · rw [rogersMat_odd (show (j + 0) % 2 = 1 by omega)]; simp
        change ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * cs (n - j) 0 * D j 0 = 0 at h0
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
          one_mul] at h0
        have hprev : ∑ j ∈ Finset.range n, (n.choose j : ℝ) * (rogersMat j 0 : ℝ) =
            ∑ j ∈ Finset.range n, (n.choose j : ℝ) * (eulerSecant j : ℝ) :=
          Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
        rw [hprev] at h0
        have hr : (rogersMat n 0 : ℝ) = (eulerSecant n : ℝ) := by
          rw [eulerSecant_even_pos hn0 hne, Int.cast_neg, Int.cast_sum]
          simp only [Int.cast_mul, Int.cast_natCast]
          linarith
        exact_mod_cast hr

private noncomputable def rogersShift (x : ℚ) (n m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * x ^ (n - k) * (rogersMat k m : ℚ)

private lemma rogersShift_zero_right (x : ℚ) (n : ℕ) :
    rogersShift x n 0 = swissKnifeRatEval n x := by
  rw [rogersShift, swissKnifeRatEval_eq]
  refine Finset.sum_congr rfl fun k _ => by rw [rogersMat_zero_eq_eulerSecant]; ring

private lemma rogersShift_eq_zero_of_lt (x : ℚ) {n m : ℕ} (h : n < m) :
    rogersShift x n m = 0 :=
  Finset.sum_eq_zero fun k hk => by
    rw [rogersMat_eq_zero_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) h),
      Int.cast_zero, mul_zero]

private lemma rogersShift_diag (x : ℚ) (m : ℕ) : rogersShift x m m = 1 := by
  rw [rogersShift, Finset.sum_eq_single m]
  · simp [rogersMat_diag]
  · intro k hk hne
    have hlt : k < m := by simp only [Finset.mem_range] at hk; omega
    rw [rogersMat_eq_zero_of_lt hlt, Int.cast_zero, mul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim

private lemma rogersShift_succ_zero (x : ℚ) (n : ℕ) :
    rogersShift x (n + 1) 0 = x * rogersShift x n 0 - rogersShift x n 1 := by
  unfold rogersShift
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, rogersMat, Int.cast_one,
    mul_one, Int.cast_neg]
  have hpas : ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℚ) * x ^ (n + 1 - (k + 1)) * -(rogersMat k 1 : ℚ) =
      (∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℚ) * x ^ (n - k) * -(rogersMat k 1 : ℚ)) -
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * x ^ (n - k) * (rogersMat k 1 : ℚ)) := by
    simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hpas]
  have h1 : x ^ (n + 1) + (∑ k ∈ Finset.range (n + 1),
      (n.choose (k + 1) : ℚ) * x ^ (n - k) * -(rogersMat k 1 : ℚ)) =
      x * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * x ^ (n - k) * (rogersMat k 0 : ℚ) := by
    rw [Finset.sum_range_succ _ n]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' _ n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, rogersMat,
      Int.cast_one, mul_one]
    rw [mul_add, ← pow_succ' x n, add_comm _ (x ^ (n + 1)), Finset.mul_sum]
    refine congrArg (x ^ (n + 1) + ·) (Finset.sum_congr rfl fun k hk => ?_)
    have hkn : k < n := Finset.mem_range.mp hk
    rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ' x (n - (k + 1)), Int.cast_neg]
    ring
  linarith

private lemma rogersShift_succ_succ (x : ℚ) (n m : ℕ) :
    rogersShift x (n + 1) (m + 1) =
      rogersShift x n m + x * rogersShift x n (m + 1) -
        ((m + 2 : ℕ) : ℚ) ^ 2 * rogersShift x n (m + 2) := by
  unfold rogersShift
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, rogersMat, Int.cast_zero,
    mul_zero, add_zero, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
  have hpas : ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℚ) + (n.choose (k + 1) : ℚ)) * x ^ (n - k) *
        ((rogersMat k m : ℚ) - ((m + 2 : ℕ) : ℚ) ^ 2 * (rogersMat k (m + 2) : ℚ)) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * x ^ (n - k) * (rogersMat k m : ℚ)) -
      ((m + 2 : ℕ) : ℚ) ^ 2 *
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * x ^ (n - k) * (rogersMat k (m + 2) : ℚ)) +
      (∑ k ∈ Finset.range (n + 1),
        (n.choose (k + 1) : ℚ) * x ^ (n - k) * (rogersMat (k + 1) (m + 1) : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by
      simp only [rogersMat, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]; ring
  push_cast at hpas ⊢
  rw [hpas]
  have hmid : (∑ k ∈ Finset.range (n + 1),
        (n.choose (k + 1) : ℚ) * x ^ (n - k) * (rogersMat (k + 1) (m + 1) : ℚ)) =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * x ^ (n - k) * (rogersMat k (m + 1) : ℚ) := by
    rw [Finset.sum_range_succ _ n]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' _ n]
    simp only [rogersMat, Int.cast_zero, mul_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ' x (n - (k + 1))]
    ring
  linarith

private noncomputable def swissKnifeMoment (x : ℚ) (P : Polynomial ℚ) : ℚ :=
  P.sum fun i c => c * swissKnifeRatEval i x

private lemma swissKnifeMoment_add (x : ℚ) (P Q : Polynomial ℚ) :
    swissKnifeMoment x (P + Q) = swissKnifeMoment x P + swissKnifeMoment x Q :=
  Polynomial.sum_add_index P Q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma swissKnifeMoment_smul (x c : ℚ) (P : Polynomial ℚ) :
    swissKnifeMoment x (Polynomial.C c * P) = c * swissKnifeMoment x P := by
  unfold swissKnifeMoment
  set N := max (Polynomial.C c * P).natDegree P.natDegree + 1
  rw [Polynomial.sum_over_range' _ (fun _ => zero_mul _) N (by omega),
    Polynomial.sum_over_range' _ (fun _ => zero_mul _) N (by omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, mul_assoc]

private lemma swissKnifeMoment_sub (x : ℚ) (P Q : Polynomial ℚ) :
    swissKnifeMoment x (P - Q) = swissKnifeMoment x P - swissKnifeMoment x Q := by
  rw [sub_eq_add_neg, show -Q = Polynomial.C (-1) * Q by simp,
    swissKnifeMoment_add, swissKnifeMoment_smul]; ring

private lemma swissKnifeMoment_X_pow (x : ℚ) (n : ℕ) :
    swissKnifeMoment x (Polynomial.X ^ n) = swissKnifeRatEval n x := by
  unfold swissKnifeMoment
  simp [Polynomial.X_pow_eq_monomial]

private lemma swissKnifeMoment_monomial_orth (x : ℚ) :
    ∀ m n : ℕ, swissKnifeMoment x (Polynomial.X ^ n * swissKnifeOrthPoly x m) =
      (-1 : ℚ) ^ m * (m.factorial : ℚ) ^ 2 * rogersShift x n m
  | 0, n => by
    simp [swissKnifeOrthPoly, swissKnifeMoment_X_pow, rogersShift_zero_right]
  | 1, n => by
    simp only [swissKnifeOrthPoly, mul_sub, ← pow_succ,
      show Polynomial.X ^ n * Polynomial.C x = Polynomial.C x * Polynomial.X ^ n from mul_comm _ _,
      swissKnifeMoment_sub, swissKnifeMoment_smul, swissKnifeMoment_X_pow,
      ← rogersShift_zero_right, rogersShift_succ_zero, pow_one, Nat.factorial_one, Nat.cast_one,
      one_pow]
    ring
  | m + 2, n => by
    have hrew : Polynomial.X ^ n * swissKnifeOrthPoly x (m + 2) =
        Polynomial.X ^ (n + 1) * swissKnifeOrthPoly x (m + 1) -
        Polynomial.C x * (Polynomial.X ^ n * swissKnifeOrthPoly x (m + 1)) +
        Polynomial.C (((m + 1 : ℕ) : ℚ) ^ 2) * (Polynomial.X ^ n * swissKnifeOrthPoly x m) := by
      simp only [swissKnifeOrthPoly, pow_succ]; ring
    rw [hrew, swissKnifeMoment_add, swissKnifeMoment_sub, swissKnifeMoment_smul,
      swissKnifeMoment_smul, swissKnifeMoment_monomial_orth x (m + 1) (n + 1),
      swissKnifeMoment_monomial_orth x (m + 1) n, swissKnifeMoment_monomial_orth x m n,
      rogersShift_succ_succ, Nat.factorial_succ (m + 1), Nat.factorial_succ m,
      pow_succ (-1 : ℚ) (m + 1), pow_succ (-1 : ℚ) m]
    push_cast; ring

private lemma swissKnifeOrthPoly_deg_monic (x : ℚ) :
    ∀ m : ℕ, (swissKnifeOrthPoly x m).natDegree = m ∧ (swissKnifeOrthPoly x m).Monic
  | 0 => ⟨Polynomial.natDegree_one, Polynomial.monic_one⟩
  | 1 => ⟨Polynomial.natDegree_X_sub_C x, Polynomial.monic_X_sub_C x⟩
  | m + 2 => by
    obtain ⟨hd1, hm1⟩ := swissKnifeOrthPoly_deg_monic x (m + 1)
    obtain ⟨hd0, _⟩ := swissKnifeOrthPoly_deg_monic x m
    have hlead : ((Polynomial.X - Polynomial.C x) * swissKnifeOrthPoly x (m + 1)).Monic :=
      (Polynomial.monic_X_sub_C x).mul hm1
    have hd_lead :
        ((Polynomial.X - Polynomial.C x) * swissKnifeOrthPoly x (m + 1)).natDegree = m + 2 := by
      rw [(Polynomial.monic_X_sub_C x).natDegree_mul hm1, Polynomial.natDegree_X_sub_C, hd1]
      omega
    have hd_low :
        (Polynomial.C (((m + 1 : ℕ) : ℚ) ^ 2) * swissKnifeOrthPoly x m).natDegree < m + 2 :=
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
    simp only [swissKnifeOrthPoly]
    have hlt : (Polynomial.C (((m + 1 : ℕ) : ℚ) ^ 2) * swissKnifeOrthPoly x m).natDegree <
        ((Polynomial.X - Polynomial.C x) * swissKnifeOrthPoly x (m + 1)).natDegree := by omega
    exact ⟨(Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans hd_lead,
      hlead.add_of_left (Polynomial.degree_lt_degree hlt)⟩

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
  have hsum : ∀ (x : ℚ) {s : Finset ℕ} (f : ℕ → Polynomial ℚ),
      swissKnifeMoment x (∑ j ∈ s, f j) = ∑ j ∈ s, swissKnifeMoment x (f j) := by
    intro x s f
    induction s using Finset.cons_induction with
    | empty => simp [swissKnifeMoment]
    | cons a s ha ih => rw [Finset.sum_cons, swissKnifeMoment_add, ih, Finset.sum_cons]
  have horth : ∀ (x : ℚ) (m k : ℕ), k ≤ m →
      swissKnifeMoment x (swissKnifeOrthPoly x k * swissKnifeOrthPoly x m) =
        if k = m then (-1 : ℚ) ^ m * (m.factorial : ℚ) ^ 2 else 0 := by
    intro x m k hkm
    obtain ⟨hdk, hmk⟩ := swissKnifeOrthPoly_deg_monic x k
    have hexp : swissKnifeOrthPoly x k * swissKnifeOrthPoly x m =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((swissKnifeOrthPoly x k).coeff j) *
            (Polynomial.X ^ j * swissKnifeOrthPoly x m) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (swissKnifeOrthPoly x k), hdk,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hsum]
    simp_rw [swissKnifeMoment_smul, swissKnifeMoment_monomial_orth]
    by_cases heq : k = m
    · subst heq
      rw [if_pos rfl, Finset.sum_eq_single k]
      · have hlc : (swissKnifeOrthPoly x k).coeff k = 1 := by
          have h := hmk.leadingCoeff; rwa [Polynomial.leadingCoeff, hdk] at h
        rw [hlc, rogersShift_diag, one_mul, mul_one]
      · intro j hj hne
        have hlt : j < k := by simp only [Finset.mem_range] at hj; omega
        rw [rogersShift_eq_zero_of_lt x hlt, mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : j < m := by simp only [Finset.mem_range] at hj; omega
      rw [rogersShift_eq_zero_of_lt x hlt, mul_zero, mul_zero]
  refine ⟨swissKnifeOrthPoly_deg_monic, fun x m k => ?_⟩
  change swissKnifeMoment x (swissKnifeOrthPoly x m * swissKnifeOrthPoly x k) = _
  rcases le_total k m with h | h
  · rw [mul_comm, horth x m k h]
    by_cases hmk : m = k
    · subst hmk; simp
    · rw [if_neg (Ne.symm hmk), if_neg hmk]
  · rw [horth x k m h]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk]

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
  have hunit_diff : ∀ {A B : PowerSeries ℚ} {d : ℕ} {c : ℚ},
      PowerSeries.constantCoeff A = 1 → PowerSeries.constantCoeff B = 1 →
      (∀ i < d, PowerSeries.coeff i (A - B) = 0) →
      PowerSeries.coeff d (A - B) = c →
      (∀ i < d, PowerSeries.coeff i
        (PowerSeries.invOfUnit A 1 - PowerSeries.invOfUnit B 1) = 0) ∧
      PowerSeries.coeff d (PowerSeries.invOfUnit A 1 - PowerSeries.invOfUnit B 1) = -c := by
    intro A B d c hA hB hlow hlead
    set uA := PowerSeries.invOfUnit A 1
    set uB := PowerSeries.invOfUnit B 1
    have hmulA : A * uA = 1 := PowerSeries.mul_invOfUnit A 1 (by simpa using hA)
    have hmulB : uB * B = 1 := by
      rw [mul_comm]; exact PowerSeries.mul_invOfUnit B 1 (by simpa using hB)
    have huA0 : PowerSeries.constantCoeff uA = 1 := by
      have h := congrArg PowerSeries.constantCoeff hmulA; rwa [map_mul, hA, one_mul, map_one] at h
    have huB0 : PowerSeries.constantCoeff uB = 1 := by
      have h := congrArg PowerSeries.constantCoeff hmulB; rwa [map_mul, hB, mul_one, map_one] at h
    have hid : uA - uB = -(uA * uB * (A - B)) := by
      calc uA - uB = (uB * B) * uA - uB * (A * uA) := by rw [hmulA, hmulB, mul_one, one_mul]
        _ = -(uA * uB * (A - B)) := by ring
    set U := uA * uB
    have hU0 : PowerSeries.coeff 0 U = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, huA0, huB0, one_mul]
    rw [hid]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [map_neg, PowerSeries.coeff_mul, neg_eq_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h2 : p.2 < d := by
        have := Finset.mem_antidiagonal.mp hp; omega
      rw [hlow p.2 h2, mul_zero]
    · rw [map_neg, PowerSeries.coeff_mul, Finset.sum_eq_single (0, d)]
      · rw [hU0, hlead, one_mul]
      · intro p hp hne
        have had := Finset.mem_antidiagonal.mp hp
        have hlt : p.2 < d := by
          by_contra hge
          apply hne
          exact Prod.ext (by omega) (by omega)
        rw [hlow p.2 hlt, mul_zero]
      · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add d))).elim
  have htail_approx : ∀ (x : ℚ),
      let G : ℕ → PowerSeries ℚ := fun m => PowerSeries.mk fun r => rogersShift x (m + r) m
      let T : ℕ → PowerSeries ℚ := fun s =>
        PowerSeries.C ((s : ℚ) ^ 2) * PowerSeries.X ^ 2 * G s * PowerSeries.invOfUnit (G (s - 1)) 1
      (∀ m : ℕ, PowerSeries.constantCoeff (G m) = 1) ∧
      ((1 - PowerSeries.C x * PowerSeries.X + T 1) * G 0 = 1) ∧
      (∀ (j s : ℕ), 1 ≤ s →
        (∀ i < 2 * j + 2, PowerSeries.coeff i (T s - jfracTail x s j) = 0) ∧
        PowerSeries.coeff (2 * j + 2) (T s - jfracTail x s j) =
          (-1 : ℚ) ^ j * ∏ l ∈ Finset.range (j + 1), (((s + l : ℕ) : ℚ) ^ 2)) := by
    intro x G T
    have hG0 : ∀ m : ℕ, PowerSeries.constantCoeff (G m) = 1 := fun m => by
      simp [G, rogersShift_diag]
    have hG_inv : ∀ m : ℕ, G m * PowerSeries.invOfUnit (G m) 1 = 1 := fun m =>
      PowerSeries.mul_invOfUnit (G m) 1 (by simpa using hG0 m)
    have hT_const : ∀ s : ℕ, PowerSeries.constantCoeff (T s) = 0 := fun s => by simp [T]
    have hJ_const : ∀ s j : ℕ, PowerSeries.constantCoeff (jfracTail x s j) = 0 := fun s j => by
      cases j <;> simp [jfracTail]
    have hrec0 : (1 - PowerSeries.C x * PowerSeries.X + T 1) * G 0 = 1 := by
      have h1 : (1 - PowerSeries.C x * PowerSeries.X) * G 0 + PowerSeries.X ^ 2 * G 1 = 1 := by
        ext r
        rw [map_add, PowerSeries.coeff_one]
        cases r with
        | zero =>
          simp [G, rogersShift_diag]
        | succ r =>
          rw [if_neg (Nat.succ_ne_zero r), sub_mul, one_mul, map_sub, mul_assoc,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
          cases r with
          | zero =>
            have hX2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * G 1) = 0 := by
              rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
            rw [hX2, add_zero]
            simp only [G, PowerSeries.coeff_mk, zero_add]
            have hs := rogersShift_succ_zero x 0
            rw [rogersShift_eq_zero_of_lt x (show 0 < 1 by omega), sub_zero] at hs
            linarith
          | succ r =>
            have hX2 : PowerSeries.coeff (r + 2) (PowerSeries.X ^ 2 * G 1) =
                PowerSeries.coeff r (G 1) := by
              rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
            rw [hX2]
            simp only [G, PowerSeries.coeff_mk, zero_add, show 1 + r = r + 1 by omega]
            linarith [rogersShift_succ_zero x (r + 1)]
      have hT1 : T 1 * G 0 = PowerSeries.X ^ 2 * G 1 := by
        simp only [T, Nat.cast_one, one_pow, map_one, one_mul, Nat.sub_self]
        rw [mul_assoc _ (PowerSeries.invOfUnit (G 0) 1) (G 0), mul_comm _ (G 0), hG_inv 0, mul_one]
      rw [add_mul, hT1]; exact h1
    have hrecs : ∀ s : ℕ, 1 ≤ s →
        (1 - PowerSeries.C x * PowerSeries.X + T (s + 1)) * G s = G (s - 1) := by
      intro s hs
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h1 : (1 - PowerSeries.C x * PowerSeries.X) * G (m + 1) +
          PowerSeries.C (((m + 2 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (m + 2) = G m := by
        ext r
        rw [map_add]
        cases r with
        | zero =>
          have hX2 : PowerSeries.coeff 0
              (PowerSeries.C (((m + 2 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (m + 2)) = 0 := by
            rw [mul_assoc, PowerSeries.coeff_C_mul,
              sq PowerSeries.X, mul_assoc, PowerSeries.coeff_zero_X_mul,
              mul_zero]
          rw [hX2, add_zero]
          simp [G, rogersShift_diag]
        | succ r =>
          rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul]
          cases r with
          | zero =>
            have hX2 : PowerSeries.coeff 1
                (PowerSeries.C (((m + 2 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (m + 2)) = 0 := by
              rw [mul_assoc, PowerSeries.coeff_C_mul,
              sq PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
                PowerSeries.coeff_zero_X_mul, mul_zero]
            rw [hX2, add_zero]
            simp only [G, PowerSeries.coeff_mk, add_zero]
            have hss := rogersShift_succ_succ x (m + 1) m
            rw [rogersShift_eq_zero_of_lt x (show m + 1 < m + 2 by omega), mul_zero,
              sub_zero] at hss
            linarith
          | succ r =>
            have hX2 : PowerSeries.coeff (r + 2)
                (PowerSeries.C (((m + 2 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (m + 2)) =
                ((m + 2 : ℕ) : ℚ) ^ 2 * PowerSeries.coeff r (G (m + 2)) := by
              rw [mul_assoc, PowerSeries.coeff_C_mul,
              sq PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
                PowerSeries.coeff_succ_X_mul]
            rw [hX2]
            simp only [G, PowerSeries.coeff_mk]
            have hss := rogersShift_succ_succ x (m + r + 2) m
            rw [show m + 1 + (r + 2) = m + r + 2 + 1 by omega,
              show m + 1 + (r + 1) = m + r + 2 by omega,
              show m + 2 + r = m + r + 2 by omega,
              show m + (r + 2) = m + r + 2 by omega]
            linarith
      have hTs : T (m + 2) * G (m + 1) =
          PowerSeries.C (((m + 2 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (m + 2) := by
        change PowerSeries.C (((m + 2 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (m + 2) *
          PowerSeries.invOfUnit (G (m + 1)) 1 * G (m + 1) = _
        rw [mul_assoc, mul_comm (PowerSeries.invOfUnit (G (m + 1)) 1), hG_inv (m + 1), mul_one]
      rw [add_mul, hTs]; exact h1
    have hT_step : ∀ s : ℕ, 1 ≤ s →
        T s = PowerSeries.C ((s : ℚ) ^ 2) * PowerSeries.X ^ 2 *
          PowerSeries.invOfUnit (1 - PowerSeries.C x * PowerSeries.X + T (s + 1)) 1 := by
      intro s hs
      set A := 1 - PowerSeries.C x * PowerSeries.X + T (s + 1)
      have hA0 : PowerSeries.constantCoeff A = 1 := by simp [A, hT_const]
      have hA_inv : PowerSeries.invOfUnit A 1 * A = 1 := by
        rw [mul_comm]; exact PowerSeries.mul_invOfUnit A 1 (by simpa using hA0)
      have hrel : G s * PowerSeries.invOfUnit (G (s - 1)) 1 = PowerSeries.invOfUnit A 1 := by
        have hm := congrArg (fun P => PowerSeries.invOfUnit A 1 * P *
          PowerSeries.invOfUnit (G (s - 1)) 1) (hrecs s hs)
        rw [← mul_assoc (PowerSeries.invOfUnit A 1) A, hA_inv, one_mul,
          mul_assoc (PowerSeries.invOfUnit A 1), hG_inv (s - 1), mul_one] at hm
        exact hm
      change PowerSeries.C ((s : ℚ) ^ 2) * PowerSeries.X ^ 2 * G s *
        PowerSeries.invOfUnit (G (s - 1)) 1 = _
      rw [mul_assoc _ (G s), hrel]
    refine ⟨hG0, hrec0, ?_⟩
    intro j
    induction j with
    | zero =>
      intro s _
      simp only [jfracTail, sub_zero, mul_zero, zero_add, pow_zero, one_mul,
        Finset.range_one, Finset.prod_singleton, add_zero]
      have hX2_0 : ∀ P : PowerSeries ℚ, PowerSeries.coeff 0 (PowerSeries.X ^ 2 * P) = 0 :=
        fun P => by rw [sq, mul_assoc, PowerSeries.coeff_zero_X_mul]
      have hX2_1 : ∀ P : PowerSeries ℚ, PowerSeries.coeff 1 (PowerSeries.X ^ 2 * P) = 0 :=
        fun P => by rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      have hX2_2 : ∀ P : PowerSeries ℚ, PowerSeries.coeff 2 (PowerSeries.X ^ 2 * P) =
          PowerSeries.constantCoeff P := fun P => by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_zero_eq_constantCoeff]
      have hTrw : T s = PowerSeries.C ((s : ℚ) ^ 2) *
          (PowerSeries.X ^ 2 * (G s * PowerSeries.invOfUnit (G (s - 1)) 1)) := by
        simp only [T]; ring
      rw [hTrw]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [PowerSeries.coeff_C_mul]
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [hX2_0, mul_zero]
        · rw [hX2_1, mul_zero]
      · rw [PowerSeries.coeff_C_mul, hX2_2, map_mul, hG0 s]
        have hu0 : PowerSeries.constantCoeff (PowerSeries.invOfUnit (G (s - 1)) 1) = 1 := by
          have h := congrArg PowerSeries.constantCoeff (hG_inv (s - 1))
          rwa [map_mul, hG0, one_mul, map_one] at h
        rw [hu0, mul_one, mul_one]
    | succ j ih =>
      intro s hs
      obtain ⟨hlow, hlead⟩ := ih (s + 1) (by omega)
      set A := 1 - PowerSeries.C x * PowerSeries.X + T (s + 1)
      set B := 1 - PowerSeries.C x * PowerSeries.X + jfracTail x (s + 1) j
      have hAB : A - B = T (s + 1) - jfracTail x (s + 1) j := by simp only [A, B]; ring
      obtain ⟨hulow, hulead⟩ := hunit_diff (A := A) (B := B)
        (by simp [A, hT_const]) (by simp [B, hJ_const])
        (fun m hm => by rw [hAB]; exact hlow m hm) rfl
      rw [hAB] at hulead
      have hdiff : T s - jfracTail x s (j + 1) =
          PowerSeries.C ((s : ℚ) ^ 2) * (PowerSeries.X ^ 2 *
            (PowerSeries.invOfUnit A 1 - PowerSeries.invOfUnit B 1)) := by
        rw [hT_step s hs, jfracTail]; ring
      rw [hdiff]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [PowerSeries.coeff_C_mul]
        rcases i with _ | _ | i
        · rw [sq PowerSeries.X,
            mul_assoc, PowerSeries.coeff_zero_X_mul, mul_zero]
        · rw [sq PowerSeries.X,
            mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
        · rw [sq PowerSeries.X,
            mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
            hulow i (by omega), mul_zero]
      · rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, PowerSeries.coeff_C_mul,
          sq PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul, hulead,
          Finset.prod_range_succ' _ (j + 1), add_zero, pow_succ (-1 : ℚ) j, hlead]
        have hp : (∏ k ∈ Finset.range (j + 1), (((s + (k + 1) : ℕ) : ℚ) ^ 2)) =
            ∏ l ∈ Finset.range (j + 1), (((s + 1 + l : ℕ) : ℚ) ^ 2) :=
          Finset.prod_congr rfl fun k _ => by rw [show s + (k + 1) = s + 1 + k by omega]
        rw [hp]; ring
  have hmain : ∀ (x : ℚ) (K : ℕ),
      let W : PowerSeries ℚ := PowerSeries.X * PowerSeries.mk (fun r => swissKnifeRatEval r x)
      (∀ m ≤ 2 * K + 2, PowerSeries.coeff m (W - swissKnifeJFrac x K) = 0) ∧
      PowerSeries.coeff (2 * K + 3) (W - swissKnifeJFrac x K) =
        (-1 : ℚ) ^ (K + 1) * (((K + 1).factorial : ℕ) : ℚ) ^ 2 := by
    intro x K W
    obtain ⟨hG0, hrec0, htail⟩ := htail_approx x
    set G0 : PowerSeries ℚ := PowerSeries.mk fun r => rogersShift x (0 + r) 0
    set G1 : PowerSeries ℚ := PowerSeries.mk fun r => rogersShift x (1 + r) 1
    set T1 : PowerSeries ℚ :=
      PowerSeries.C ((1 : ℕ) ^ 2 : ℚ) * PowerSeries.X ^ 2 * G1 * PowerSeries.invOfUnit G0 1
    set A := 1 - PowerSeries.C x * PowerSeries.X + T1
    set B := 1 - PowerSeries.C x * PowerSeries.X + jfracTail x 1 K
    have hA0 : PowerSeries.constantCoeff A = 1 := by simp [A, T1]
    have hB0 : PowerSeries.constantCoeff B = 1 := by
      cases K <;> simp [B, jfracTail]
    have hG0_eq : G0 = PowerSeries.invOfUnit A 1 := by
      have hm := congrArg (PowerSeries.invOfUnit A 1 * ·) hrec0
      have hAi : PowerSeries.invOfUnit A 1 * A = 1 := by
        rw [mul_comm]; exact PowerSeries.mul_invOfUnit A 1 (by simpa using hA0)
      change PowerSeries.invOfUnit A 1 * (A * G0) = PowerSeries.invOfUnit A 1 * 1 at hm
      rwa [← mul_assoc, hAi, one_mul, mul_one] at hm
    have hW_eq : W = PowerSeries.X * PowerSeries.invOfUnit A 1 := by
      rw [← hG0_eq]
      simp only [W]; congr 1; ext r; simp [G0, rogersShift_zero_right]
    obtain ⟨hlow, hlead⟩ := htail K 1 le_rfl
    have hAB : A - B = T1 - jfracTail x 1 K := by ring
    obtain ⟨hulow, hulead⟩ := hunit_diff (A := A) (B := B) hA0 hB0
      (fun m hm => by rw [hAB]; exact hlow m hm) rfl
    rw [hAB] at hulead
    have hdiff : W - swissKnifeJFrac x K =
        PowerSeries.X * (PowerSeries.invOfUnit A 1 - PowerSeries.invOfUnit B 1) := by
      rw [hW_eq, swissKnifeJFrac, ← mul_sub]
    have hfac : (∏ l ∈ Finset.range (K + 1), (((1 + l : ℕ) : ℚ) ^ 2)) =
        (((K + 1).factorial : ℕ) : ℚ) ^ 2 := by
      rw [Finset.prod_pow]
      congr 1
      suffices h : ∀ M : ℕ, (∏ l ∈ Finset.range (M + 1), ((1 + l : ℕ) : ℚ)) =
          ((M + 1).factorial : ℚ) from h K
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ (M + 1), Nat.cast_mul,
          show 1 + (M + 1) = M + 1 + 1 by omega]
        push_cast; ring
    rw [hdiff]
    refine ⟨fun m hm => ?_, ?_⟩
    · cases m with
      | zero => rw [PowerSeries.coeff_zero_X_mul]
      | succ m => rw [PowerSeries.coeff_succ_X_mul, hulow m (by omega)]
    · rw [show 2 * K + 3 = (2 * K + 2) + 1 by omega, PowerSeries.coeff_succ_X_mul, hulead,
        hlead, pow_succ (-1 : ℚ) K, hfac]
      ring
  have hW_coeff : ∀ (x : ℚ) (m : ℕ),
      PowerSeries.coeff m (PowerSeries.X * PowerSeries.mk (fun r => swissKnifeRatEval r x)) =
        if m = 0 then 0 else (swissKnifeIntPoly (m - 1)).eval₂ (Int.castRingHom ℚ) x := by
    intro x m
    cases m with
    | zero => simp
    | succ m => simp [PowerSeries.coeff_succ_X_mul, swissKnifeRatEval]
  refine ⟨fun x K m hm => ?_, fun x K => ?_⟩
  · have h := (hmain x K).1 m hm
    rw [map_sub, hW_coeff, sub_eq_zero] at h
    exact h.symm
  · have h := (hmain x K).2
    rw [map_sub, hW_coeff, if_neg (by omega), show 2 * K + 3 - 1 = 2 * K + 2 by omega] at h
    exact h

/-- **Exact `x`-Independent Superfactorial Hankel Determinants of the Swiss-Knife Polynomials.**
For every `x ∈ ℚ` and every `m ≥ 0`,
`det(W_{i+j}(x))_{0 ≤ i, j ≤ m} = (-1)^(m (m + 1) / 2) * ∏_{k=0}^{m-1} ((k + 1)!)^2`. -/
theorem swissKnifeHankel_det :
    ∀ (x : ℚ) (m : ℕ),
      (swissKnifeHankel x m).det =
        (-1 : ℚ) ^ (m * (m + 1) / 2) *
          ∏ k ∈ Finset.range m, (((k + 1).factorial : ℕ) : ℚ) ^ 2 := by
  intro x m
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    fun i j => (swissKnifeOrthPoly x i.1).coeff j.1
  have hU_tri : U.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [(swissKnifeOrthPoly_deg_monic x i.1).1]
    exact hlt
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨hd, hm⟩ := swissKnifeOrthPoly_deg_monic x i.1
    have hlc := hm.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at hlc
    exact hlc
  have hcong : U * swissKnifeHankel x m * U.transpose =
      Matrix.diagonal (fun i : Fin (m + 1) => (-1 : ℚ) ^ i.1 * (i.1.factorial : ℚ) ^ 2) := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    simp only [U, swissKnifeHankel]
    have horth := swissKnifeOrthPoly_orthogonality.2 x i.1 k.1
    have hprod_sum :
        ((swissKnifeOrthPoly x i.1 * swissKnifeOrthPoly x k.1).sum fun n c =>
          c * (swissKnifeIntPoly n).eval₂ (Int.castRingHom ℚ) x) =
        ∑ a : Fin (m + 1),
          (∑ b : Fin (m + 1),
            (swissKnifeOrthPoly x i.1).coeff b.1 *
              (swissKnifeIntPoly (b.1 + a.1)).eval₂ (Int.castRingHom ℚ) x) *
          (swissKnifeOrthPoly x k.1).coeff a.1 := by
      have hPi : swissKnifeOrthPoly x i.1 = ∑ b ∈ Finset.range (m + 1),
          Polynomial.C ((swissKnifeOrthPoly x i.1).coeff b) * Polynomial.X ^ b :=
        Polynomial.as_sum_range_C_mul_X_pow' (swissKnifeOrthPoly x i.1)
          (by rw [(swissKnifeOrthPoly_deg_monic x i.1).1]; exact i.2)
      have hPk : swissKnifeOrthPoly x k.1 = ∑ a ∈ Finset.range (m + 1),
          Polynomial.C ((swissKnifeOrthPoly x k.1).coeff a) * Polynomial.X ^ a :=
        Polynomial.as_sum_range_C_mul_X_pow' (swissKnifeOrthPoly x k.1)
          (by rw [(swissKnifeOrthPoly_deg_monic x k.1).1]; exact k.2)
      change swissKnifeMoment x (swissKnifeOrthPoly x i.1 * swissKnifeOrthPoly x k.1) = _
      have hm_sum : ∀ {s : Finset ℕ} (f : ℕ → Polynomial ℚ),
          swissKnifeMoment x (∑ j ∈ s, f j) = ∑ j ∈ s, swissKnifeMoment x (f j) := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp [swissKnifeMoment]
        | cons r s hr ih => rw [Finset.sum_cons, swissKnifeMoment_add, ih, Finset.sum_cons]
      conv_lhs => rw [hPi, hPk, Finset.sum_mul]
      rw [hm_sum]
      have hinner : ∀ b ∈ Finset.range (m + 1),
          swissKnifeMoment x (Polynomial.C ((swissKnifeOrthPoly x i.1).coeff b) *
            Polynomial.X ^ b *
            ∑ a ∈ Finset.range (m + 1),
              Polynomial.C ((swissKnifeOrthPoly x k.1).coeff a) * Polynomial.X ^ a) =
          ∑ a ∈ Finset.range (m + 1),
            (swissKnifeOrthPoly x i.1).coeff b *
              (swissKnifeIntPoly (b + a)).eval₂ (Int.castRingHom ℚ) x *
              (swissKnifeOrthPoly x k.1).coeff a := by
        intro b _
        rw [Finset.mul_sum, hm_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmon : Polynomial.C ((swissKnifeOrthPoly x i.1).coeff b) * Polynomial.X ^ b *
            (Polynomial.C ((swissKnifeOrthPoly x k.1).coeff a) * Polynomial.X ^ a) =
            Polynomial.C ((swissKnifeOrthPoly x i.1).coeff b *
              (swissKnifeOrthPoly x k.1).coeff a) * Polynomial.X ^ (b + a) := by
          rw [map_mul, pow_add]; ring
        rw [hmon, swissKnifeMoment_smul, swissKnifeMoment_X_pow, swissKnifeRatEval]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range (m + 1),
        (swissKnifeOrthPoly x i.1).coeff b *
          (swissKnifeIntPoly (b + a)).eval₂ (Int.castRingHom ℚ) x *
          (swissKnifeOrthPoly x k.1).coeff a) (m + 1)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact (Fin.sum_univ_eq_sum_range (fun b =>
        (swissKnifeOrthPoly x i.1).coeff b *
          (swissKnifeIntPoly (b + a.1)).eval₂ (Int.castRingHom ℚ) x *
          (swissKnifeOrthPoly x k.1).coeff a.1) (m + 1)).symm
    rw [← hprod_sum, horth]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg (fun h => hik (Fin.ext h)), if_neg hik]
  have hdet := congrArg Matrix.det hcong
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, mul_one,
    Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun i : ℕ => (-1 : ℚ) ^ i * (i.factorial : ℚ) ^ 2)
      (m + 1)] at hdet
  rw [hdet, Finset.prod_mul_distrib]
  congr 1
  · have hsum_pow : (∏ i ∈ Finset.range (m + 1), (-1 : ℚ) ^ i) =
        (-1 : ℚ) ^ (∑ i ∈ Finset.range (m + 1), i) := by
      rw [Finset.prod_pow_eq_pow_sum]
    have htri : ∑ i ∈ Finset.range (m + 1), i = m * (m + 1) / 2 := by
      suffices h : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), k = M * (M + 1) / 2 from h m
      intro M; induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hev : 2 ∣ m * (m + 1) := by
          rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
          · exact ⟨k * (2 * k + 1), by ring⟩
          · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        obtain ⟨t, ht⟩ := hev
        have h2 : (m + 1) * (m + 2) = 2 * (t + m + 1) := by linarith
        rw [ht, h2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
        omega
    rw [hsum_pow, htri]
  · rw [Finset.prod_range_succ' _ m]
    simp

/-! ### Section 5. Unified Swiss-Knife Evaluations, Kummer and Sylvester-Stern Congruences, and
Luschny's Decapitated von Mangoldt GCD Law (OEIS A155457) -/

private lemma poly_eq_zero_of_add_shift {P : Polynomial ℚ}
    (hP : ∀ x : ℚ, P.eval (x + 1) + P.eval (x - 1) = 0) : P = 0 := by
  have hper : ∀ (x : ℚ) (k : ℕ), P.eval (x + 4 * (k : ℚ)) = P.eval x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hP (x + 4 * (k : ℚ) + 1)
      have h2 := hP (x + 4 * (k : ℚ) + 3)
      rw [show x + 4 * (k : ℚ) + 1 - 1 = x + 4 * (k : ℚ) by ring,
        show x + 4 * (k : ℚ) + 1 + 1 = x + 4 * (k : ℚ) + 2 by ring] at h1
      rw [show x + 4 * (k : ℚ) + 3 - 1 = x + 4 * (k : ℚ) + 2 by ring,
        show x + 4 * (k : ℚ) + 3 + 1 = x + 4 * ((k + 1 : ℕ) : ℚ) by push_cast; ring] at h2
      linarith
  have hconst : ∀ x : ℚ, P.eval x = P.eval 0 := by
    intro x
    set Q : Polynomial ℚ := P - Polynomial.C (P.eval x)
    have hQ0 : Q = 0 := by
      by_contra hne
      have hroots : ∀ k ∈ Finset.range (Q.natDegree + 1), Q.IsRoot (x + 4 * (k : ℚ)) :=
        fun k _ => by simp [Q, Polynomial.IsRoot, hper x k]
      have hinj : ∀ k₁ k₂ : ℕ, x + 4 * (k₁ : ℚ) = x + 4 * (k₂ : ℚ) → k₁ = k₂ :=
        fun k₁ k₂ h => by exact_mod_cast (show (k₁ : ℚ) = (k₂ : ℚ) by linarith)
      have hsub : (Finset.range (Q.natDegree + 1)).image (fun k : ℕ => x + 4 * (k : ℚ)) ⊆
          Q.roots.toFinset := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hroots k hk
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
      have hle := hcard.trans ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))
      omega
    have h0 := congrArg (Polynomial.eval 0) hQ0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero,
      sub_eq_zero] at h0
    exact h0.symm
  have h00 : P.eval 0 = 0 := by
    have h := hP 0; rw [hconst (0 + 1), hconst (0 - 1)] at h; linarith
  exact Polynomial.funext fun x => by rw [hconst x, h00, Polynomial.eval_zero]

private lemma bernoulli_eval_half (n : ℕ) :
    (Polynomial.bernoulli n).eval (1 / 2 : ℚ) =
      ((2 : ℚ) / (2 : ℚ) ^ n - 1) * bernoulli n := by
  let Q : Polynomial ℚ :=
    Polynomial.C ((2 : ℚ) ^ n) *
      ((Polynomial.bernoulli n).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) +
       (Polynomial.bernoulli n).comp (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1))) -
    Polynomial.C 2 * Polynomial.bernoulli n
  have hdiff : ∀ x : ℚ, Q.eval (x + 1) = Q.eval x := by
    intro x
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have h1 := Polynomial.bernoulli_eval_one_add n (1 / 2 * x)
    have h2 := Polynomial.bernoulli_eval_one_add n x
    rw [show (1 / 2 : ℚ) * (x + 1 + 1) = 1 + 1 / 2 * x by ring, h1,
      show x + 1 = 1 + x by ring, h2, mul_pow, one_div_pow]
    have h2ne : (2 : ℚ) ^ n ≠ 0 := by positivity
    have hmul : (2 : ℚ) ^ n * ((n : ℚ) * ((1 / (2 : ℚ) ^ (n - 1)) * x ^ (n - 1))) =
        2 * (n : ℚ) * x ^ (n - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ (2 : ℚ) m]
        have hm : (2 : ℚ) ^ m ≠ 0 := by positivity
        field_simp
    rw [show (1 / 2 : ℚ) * (1 + x) = 1 / 2 * (x + 1) by ring]
    linarith
  have hper : ∀ k : ℕ, Q.eval (k : ℚ) = Q.eval 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [hdiff, ih]
  have hQ_const : Q = Polynomial.C (Q.eval 0) := by
    set R := Q - Polynomial.C (Q.eval 0)
    suffices hR : R = 0 by exact sub_eq_zero.mp hR
    by_contra hne
    have hsub : (Finset.range (R.natDegree + 1)).image (Nat.cast : ℕ → ℚ) ⊆ R.roots.toFinset := by
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      simp [R, Polynomial.IsRoot, hper k]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
    have hle := hcard.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R))
    omega
  have hQ0 : Q.eval 0 = 0 := by
    cases n with
    | zero => simp [Q, Polynomial.bernoulli_zero]; norm_num
    | succ m =>
      have hint_B : ∀ k : ℕ, (Polynomial.bernoulli (k + 1)).eval 1 -
          (Polynomial.bernoulli (k + 1)).eval 0 = if k = 0 then 1 else 0 := fun k => by
        have h := Polynomial.bernoulli_eval_one_add (k + 1) 0
        rw [add_zero] at h
        cases k with
        | zero => simp at h ⊢
        | succ k =>
          rw [zero_pow (show k + 1 + 1 - 1 ≠ 0 by omega), mul_zero, add_zero] at h
          rw [h, sub_self, if_neg (Nat.succ_ne_zero k)]
      let F : Polynomial ℚ :=
        Polynomial.C ((2 : ℚ) ^ (m + 2) / ((m + 2 : ℕ) : ℚ)) *
          ((Polynomial.bernoulli (m + 2)).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) +
           (Polynomial.bernoulli (m + 2)).comp (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1))) -
        Polynomial.C (2 / ((m + 2 : ℕ) : ℚ)) * Polynomial.bernoulli (m + 2)
      have hFd : F.derivative = Q := by
        have hd1 : ((Polynomial.bernoulli (m + 2)).comp
            (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)).derivative =
            Polynomial.C (((m + 2 : ℕ) : ℚ) * (1 / 2 : ℚ)) *
              (Polynomial.bernoulli (m + 1)).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
          rw [Polynomial.derivative_comp, Polynomial.derivative_bernoulli,
            Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
            Polynomial.mul_comp, Polynomial.natCast_comp, ← Polynomial.C_eq_natCast,
            Polynomial.C_mul, show m + 2 - 1 = m + 1 by omega]
          ring
        have hd2 : ((Polynomial.bernoulli (m + 2)).comp
            (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1))).derivative =
            Polynomial.C (((m + 2 : ℕ) : ℚ) * (1 / 2 : ℚ)) *
              (Polynomial.bernoulli (m + 1)).comp
                (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1)) := by
          rw [Polynomial.derivative_comp, Polynomial.derivative_bernoulli,
            Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_X,
            Polynomial.derivative_one, add_zero, mul_one, Polynomial.mul_comp,
            Polynomial.natCast_comp, ← Polynomial.C_eq_natCast, Polynomial.C_mul,
            show m + 2 - 1 = m + 1 by omega]
          ring
        dsimp only [F, Q]
        rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_add,
          hd1, hd2, Polynomial.derivative_C_mul, Polynomial.derivative_bernoulli,
          ← Polynomial.C_eq_natCast, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← Polynomial.C_mul, ← Polynomial.C_mul]
        have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hc1 : (2 : ℚ) ^ (m + 2) / ((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) * (1 / 2)) =
            (2 : ℚ) ^ (m + 1) := by rw [pow_succ (2 : ℚ) (m + 1)]; field_simp
        have hc2 : (2 : ℚ) / ((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) = 2 := by field_simp
        rw [hc1, hc2, show m + 2 - 1 = m + 1 by omega]; ring
      have hFeq : (F - Polynomial.C (Q.eval 0) * Polynomial.X).derivative = 0 := by
        rw [Polynomial.derivative_sub, hFd, Polynomial.derivative_C_mul,
          Polynomial.derivative_X, mul_one, ← hQ_const, sub_self]
      have hFconst : F - Polynomial.C (Q.eval 0) * Polynomial.X =
          Polynomial.C ((F - Polynomial.C (Q.eval 0) * Polynomial.X).eval 0) := by
        ext j
        cases j with
        | zero => simpa using Polynomial.coeff_zero_eq_eval_zero F
        | succ j =>
          have hc := congrArg (fun p => Polynomial.coeff p j) hFeq
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
          have hne : ((j : ℚ) + 1) ≠ 0 := by positivity
          rw [Polynomial.coeff_C_succ]
          exact (mul_eq_zero.mp hc).resolve_right hne
      have hF10 := congrArg (Polynomial.eval 1) hFconst
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_one, mul_zero, sub_zero] at hF10
      have hFdiff : F.eval 1 - F.eval 0 = 0 := by
        have hB10 := hint_B (m + 1)
        rw [if_neg (Nat.succ_ne_zero m)] at hB10
        simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
          mul_zero, zero_add, mul_one,
          show (1 / 2 : ℚ) * (1 + 1) = 1 by norm_num]
        have h1 : (Polynomial.bernoulli (m + 2)).eval 1 =
            (Polynomial.bernoulli (m + 2)).eval 0 := by linarith
        rw [h1]; ring
      linarith
  have hev0 : Q.eval 0 = 0 := hQ0
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    mul_zero, zero_add, mul_one, Polynomial.bernoulli_eval_zero] at hev0
  have h2ne : (2 : ℚ) ^ n ≠ 0 := by positivity
  have h1 : (2 : ℚ) ^ n * (Polynomial.bernoulli n).eval (1 / 2) =
      (2 - (2 : ℚ) ^ n) * bernoulli n := by linarith
  have h2 : (Polynomial.bernoulli n).eval (1 / 2) =
      ((2 - (2 : ℚ) ^ n) * bernoulli n) / (2 : ℚ) ^ n := by
    rw [eq_div_iff h2ne]; linarith
  rw [h2]; field_simp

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
  have hbern : ∀ (n : ℕ) (x : ℚ),
      (swissKnifeIntPoly n).eval₂ (Int.castRingHom ℚ) x =
        (4 : ℚ) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℚ)) *
          ((Polynomial.bernoulli (n + 1)).eval ((x + 3) / 4) -
            (Polynomial.bernoulli (n + 1)).eval ((x + 1) / 4)) := by
    intro n
    let P : Polynomial ℚ := (swissKnifeIntPoly n).map (Int.castRingHom ℚ) -
      Polynomial.C ((4 : ℚ) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℚ))) *
        ((Polynomial.bernoulli (n + 1)).comp
            (Polynomial.C (1 / 4 : ℚ) * (Polynomial.X + Polynomial.C 3)) -
         (Polynomial.bernoulli (n + 1)).comp
            (Polynomial.C (1 / 4 : ℚ) * (Polynomial.X + Polynomial.C 1)))
    have hP0 : P = 0 := by
      refine poly_eq_zero_of_add_shift fun x => ?_
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map]
      have hw : (swissKnifeIntPoly n).eval₂ (Int.castRingHom ℚ) (x + 1) +
          (swissKnifeIntPoly n).eval₂ (Int.castRingHom ℚ) (x - 1) = 2 * x ^ n := by
        change swissKnifeRatEval n (x + 1) + swissKnifeRatEval n (x - 1) = 2 * x ^ n
        rw [swissKnifeRatEval_eq, swissKnifeRatEval_eq]
        exact swissKnife_diff_eq n x
      have hb := Polynomial.bernoulli_eval_one_add (n + 1) (x / 4)
      have hrw1 : (1 / 4 : ℚ) * (x + 1 + 3) = 1 + x / 4 := by ring
      have hrw2 : (1 / 4 : ℚ) * (x + 1 + 1) = (x + 2) / 4 := by ring
      have hrw3 : (1 / 4 : ℚ) * (x - 1 + 3) = (x + 2) / 4 := by ring
      have hrw4 : (1 / 4 : ℚ) * (x - 1 + 1) = x / 4 := by ring
      rw [hrw1, hrw2, hrw3, hrw4]
      have htel : ((Polynomial.bernoulli (n + 1)).eval (1 + x / 4) -
            (Polynomial.bernoulli (n + 1)).eval ((x + 2) / 4)) +
          ((Polynomial.bernoulli (n + 1)).eval ((x + 2) / 4) -
            (Polynomial.bernoulli (n + 1)).eval (x / 4)) =
          ((n + 1 : ℕ) : ℚ) * (x / 4) ^ n := by
        push_cast at hb ⊢; linarith
      have hval : (4 : ℚ) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℚ)) *
          (((n + 1 : ℕ) : ℚ) * (x / 4) ^ n) = 2 * x ^ n := by
        rw [div_pow, pow_succ (4 : ℚ) n]
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have h4n : (4 : ℚ) ^ n ≠ 0 := by positivity
        field_simp; ring
      have hsub : ((Polynomial.bernoulli (n + 1)).eval (1 + x / 4) -
            (Polynomial.bernoulli (n + 1)).eval ((x + 2) / 4)) +
          ((Polynomial.bernoulli (n + 1)).eval ((x + 2) / 4) -
            (Polynomial.bernoulli (n + 1)).eval (x / 4)) =
          (Polynomial.bernoulli (n + 1)).eval (1 + x / 4) -
            (Polynomial.bernoulli (n + 1)).eval (x / 4) := by ring
      rw [hsub] at htel
      have hmul := congrArg (fun z => (4 : ℚ) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℚ)) * z) htel
      rw [hval] at hmul
      linarith
    intro x
    have hx := congrArg (Polynomial.eval x) hP0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map,
      Polynomial.eval_zero, sub_eq_zero,
      show (1 / 4 : ℚ) * (x + 3) = (x + 3) / 4 by ring,
      show (1 / 4 : ℚ) * (x + 1) = (x + 1) / 4 by ring] at hx
    exact hx
  refine ⟨fun n => ?_, hbern, fun n hn => ?_, fun n => ?_, fun N k => ?_⟩
  · simp only [swissKnifeIntPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hne
      have : k < n := by simp only [Finset.mem_range] at hk; omega
      rw [zero_pow (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [show m + 2 - 1 = m + 1 by omega]
    rw [hbern (m + 1) 1, show ((1 : ℚ) + 3) / 4 = 1 by norm_num,
      show ((1 : ℚ) + 1) / 4 = 1 / 2 by norm_num]
    have hB1 : (Polynomial.bernoulli (m + 2)).eval 1 = bernoulli (m + 2) := by
      have h := Polynomial.bernoulli_eval_one_add (m + 2) 0
      simpa [zero_pow (Nat.succ_ne_zero m), Polynomial.bernoulli_eval_zero] using h
    rw [hB1, bernoulli_eval_half (m + 2)]
    have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2p : (2 : ℚ) ^ (m + 2) ≠ 0 := by positivity
    have h4p : (4 : ℚ) ^ (m + 2) = (2 : ℚ) ^ (m + 2) * (2 : ℚ) ^ (m + 2) := by
      rw [← mul_pow]; norm_num
    rw [h4p]; field_simp; ring
  · rw [hbern n (-1), show ((-1 : ℚ) + 3) / 4 = 1 / 2 by norm_num,
      show ((-1 : ℚ) + 1) / 4 = 0 by norm_num, Polynomial.bernoulli_eval_zero,
      bernoulli_eval_half (n + 1)]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2p : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
    have h4p : (4 : ℚ) ^ (n + 1) = (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (n + 1) := by
      rw [← mul_pow]; norm_num
    rw [h4p]; field_simp; ring
  · have hWev : ∀ z : ℤ, (swissKnifeIntPoly k).eval (z + 1) +
        (swissKnifeIntPoly k).eval (z - 1) = 2 * z ^ k := fun z => by
      simp only [swissKnifeIntPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact swissKnife_diff_eq k z
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 4 * (N + 1) = 4 * N + 4 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, mul_add, mul_add, mul_add, mul_add, ih]
      have hc0 : dirichletChi4 (4 * N) = 0 := by unfold dirichletChi4; omega
      have hc1 : dirichletChi4 (4 * N + 1) = 1 := by unfold dirichletChi4; omega
      have hc2 : dirichletChi4 (4 * N + 2) = 0 := by unfold dirichletChi4; omega
      have hc3 : dirichletChi4 (4 * N + 3) = -1 := by unfold dirichletChi4; omega
      rw [hc0, hc1, hc2, hc3]
      have hd1 := hWev (4 * (N : ℤ) + 1)
      have hd2 := hWev (4 * (N : ℤ) + 3)
      rw [show 4 * (N : ℤ) + 1 - 1 = 4 * (N : ℤ) by ring,
        show 4 * (N : ℤ) + 1 + 1 = 4 * (N : ℤ) + 2 by ring] at hd1
      rw [show 4 * (N : ℤ) + 3 - 1 = 4 * (N : ℤ) + 2 by ring,
        show 4 * (N : ℤ) + 3 + 1 = 4 * ((N + 1 : ℕ) : ℤ) by push_cast; ring] at hd2
      push_cast at hd1 hd2 ⊢
      linarith

private lemma eulerSecant_even_odd (m : ℕ) : eulerSecant (2 * m) % 2 ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [eulerSecant_zero]
    | succ m =>
      have hsum := eulerSecant_even_sum (Nat.succ_pos m)
      have hev : ∑ k ∈ Finset.range (2 * (m + 1) + 1),
          (((2 * (m + 1)).choose k : ℕ) : ℤ) * eulerSecant k =
          ∑ j ∈ Finset.range (m + 2),
            (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) * eulerSecant (2 * j) := by
        have himg : (Finset.range (m + 2)).image (fun j => 2 * j) ⊆
            Finset.range (2 * (m + 1) + 1) := fun k hk => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        have hinj : Set.InjOn (fun j : ℕ => 2 * j) (Finset.range (m + 2) : Set ℕ) :=
          fun _ _ _ _ h => by dsimp only at h; omega
        rw [← Finset.sum_image (f := fun k => (((2 * (m + 1)).choose k : ℕ) : ℤ) *
          eulerSecant k) hinj]
        exact (Finset.sum_subset himg fun k hk hni => by
          have hkr := Finset.mem_range.mp hk
          have ho : k % 2 = 1 := by
            by_contra he
            exact hni (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩)
          rw [eulerSecant_odd ho, mul_zero]).symm
      rw [hev] at hsum
      have hmod2 : (∑ j ∈ Finset.range (m + 2),
            (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) * eulerSecant (2 * j)) % 2 =
          (∑ j ∈ Finset.range (m + 1), (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) +
            eulerSecant (2 * (m + 1))) % 2 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
        have hdiff : 2 ∣ (∑ j ∈ Finset.range (m + 1),
              (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) * eulerSecant (2 * j)) -
            (∑ j ∈ Finset.range (m + 1), (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun j hj => ?_
          rw [show (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) * eulerSecant (2 * j) -
            (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) =
            (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) * (eulerSecant (2 * j) - 1) by ring]
          refine dvd_mul_of_dvd_right ?_ _
          have hodd := ih j (Finset.mem_range.mp hj)
          omega
        obtain ⟨t, ht⟩ := hdiff
        omega
      -- Evaluate ∑_{j=0}^{m+1} C(2(m+1), 2j) = 2^(2m + 1), which is even!
      have hbin_even : 2 ∣ ∑ j ∈ Finset.range (m + 2),
          (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) := by
        have h1 := add_pow (1 : ℤ) 1 (2 * (m + 1))
        have h2 := add_pow (-1 : ℤ) 1 (2 * (m + 1))
        simp only [one_pow, mul_one, show (1 : ℤ) + 1 = 2 by norm_num,
          show (-1 : ℤ) + 1 = 0 by norm_num,
          zero_pow (show 2 * (m + 1) ≠ 0 by omega)] at h1 h2
        have hadd : (2 : ℤ) ^ (2 * (m + 1)) =
            2 * ∑ j ∈ Finset.range (m + 2), (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) := by
          have hs : (∑ i ∈ Finset.range (2 * (m + 1) + 1),
                (((2 * (m + 1)).choose i : ℕ) : ℤ)) +
              (∑ i ∈ Finset.range (2 * (m + 1) + 1),
                (-1 : ℤ) ^ i * (((2 * (m + 1)).choose i : ℕ) : ℤ)) =
              ∑ i ∈ Finset.range (2 * (m + 1) + 1),
                (if i % 2 = 0 then 2 * (((2 * (m + 1)).choose i : ℕ) : ℤ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
            · rw [if_pos (by omega), Even.neg_one_pow ⟨r, by omega⟩]; ring
            · rw [if_neg (by omega), Odd.neg_one_pow ⟨r, by omega⟩]; ring
          have hbij : (∑ i ∈ Finset.range (2 * (m + 1) + 1),
                (if i % 2 = 0 then 2 * (((2 * (m + 1)).choose i : ℕ) : ℤ) else 0)) =
              2 * ∑ j ∈ Finset.range (m + 2), (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) := by
            rw [Finset.mul_sum]
            have himg : (Finset.range (m + 2)).image (fun j => 2 * j) ⊆
                Finset.range (2 * (m + 1) + 1) := fun k hk => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
            have h1 : (∑ i ∈ Finset.range (2 * (m + 1) + 1),
                  (if i % 2 = 0 then 2 * (((2 * (m + 1)).choose i : ℕ) : ℤ) else 0)) =
                ∑ j ∈ Finset.range (m + 2),
                  (if 2 * j % 2 = 0 then 2 * (((2 * (m + 1)).choose (2 * j) : ℕ) : ℤ) else 0) := by
              have hinj : Set.InjOn (fun j : ℕ => 2 * j) (Finset.range (m + 2) : Set ℕ) :=
                fun _ _ _ _ h => by dsimp only at h; omega
              rw [← Finset.sum_image (f := fun i => if i % 2 = 0 then
                2 * (((2 * (m + 1)).choose i : ℕ) : ℤ) else 0) hinj]
              exact (Finset.sum_subset himg fun k hk hni => by
                have hkr := Finset.mem_range.mp hk
                have ho : k % 2 = 1 := by
                  by_contra he
                  exact hni (Finset.mem_image.mpr
                    ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩)
                rw [if_neg (by omega)]).symm
            rw [h1]
            exact Finset.sum_congr rfl fun j _ => if_pos (by omega)
          have hc1 : ∑ i ∈ Finset.range (2 * (m + 1) + 1),
              (((2 * (m + 1)).choose i : ℕ) : ℤ) = (2 : ℤ) ^ (2 * (m + 1)) := by
            simpa [mul_comm] using h1.symm
          have hc2 : ∑ i ∈ Finset.range (2 * (m + 1) + 1),
              (-1 : ℤ) ^ i * (((2 * (m + 1)).choose i : ℕ) : ℤ) = 0 := by
            simpa [mul_comm] using h2.symm
          linarith
        refine ⟨(2 : ℤ) ^ (2 * m), ?_⟩
        have hp : (2 : ℤ) ^ (2 * (m + 1)) = 2 * (2 * (2 : ℤ) ^ (2 * m)) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
        linarith
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hbin_even
      obtain ⟨u, hu⟩ := hbin_even
      rw [hsum] at hmod2
      omega

private lemma eulerSecant_zmod_alt_power_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    (eulerSecant (2 * m) : ZMod p) =
      ∑ r ∈ Finset.range p, (-1 : ZMod p) ^ r * ((2 * (r : ZMod p) + 1) ^ (2 * m)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htel : ∀ n : ℕ,
      (swissKnifeIntPoly (2 * m)).eval (2 * (n : ℤ)) +
        (-1 : ℤ) ^ (n + 1) * (swissKnifeIntPoly (2 * m)).eval 0 =
      2 * ∑ r ∈ Finset.range n, (-1 : ℤ) ^ (n - 1 - r) * (2 * (r : ℤ) + 1) ^ (2 * m) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd : (swissKnifeIntPoly (2 * m)).eval (2 * (n : ℤ) + 1 + 1) +
          (swissKnifeIntPoly (2 * m)).eval (2 * (n : ℤ) + 1 - 1) =
          2 * (2 * (n : ℤ) + 1) ^ (2 * m) := by
        simp only [swissKnifeIntPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact swissKnife_diff_eq (2 * m) (2 * (n : ℤ) + 1)
      rw [show 2 * (n : ℤ) + 1 + 1 = 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by ring] at hd
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
      have hsign : ∑ r ∈ Finset.range n, (-1 : ℤ) ^ (n - r) * (2 * (r : ℤ) + 1) ^ (2 * m) =
          -(∑ r ∈ Finset.range n, (-1 : ℤ) ^ (n - 1 - r) * (2 * (r : ℤ) + 1) ^ (2 * m)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrn : r < n := Finset.mem_range.mp hr
        rw [show n - r = (n - 1 - r) + 1 by omega, pow_succ (-1 : ℤ)]; ring
      rw [hsign, pow_succ (-1 : ℤ) (n + 1)]
      linarith
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have htp := htel p
  have hev_p1 : Even (p + 1) := by obtain ⟨k, hk⟩ := hp_odd; exact ⟨k + 1, by omega⟩
  rw [hev_p1.neg_one_pow, one_mul, swissKnife_bernoulli_and_special_values.1] at htp
  have hsign_r : ∀ r ∈ Finset.range p, (-1 : ℤ) ^ (p - 1 - r) = (-1 : ℤ) ^ r := by
    intro r hr
    have hrp : r < p := Finset.mem_range.mp hr
    obtain ⟨k, hk⟩ := hp_odd
    have hsum : (p - 1 - r) + r = 2 * k := by omega
    have h1 : (-1 : ℤ) ^ ((p - 1 - r) + r) = 1 := by rw [hsum, pow_mul, neg_one_sq, one_pow]
    rw [pow_add] at h1
    have h2 : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (-1 : ℤ) ^ r * h1 - (-1 : ℤ) ^ (p - 1 - r) * h2
  have hrw_sum : ∑ r ∈ Finset.range p, (-1 : ℤ) ^ (p - 1 - r) * (2 * (r : ℤ) + 1) ^ (2 * m) =
      ∑ r ∈ Finset.range p, (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) ^ (2 * m) :=
    Finset.sum_congr rfl fun r hr => by rw [hsign_r r hr]
  rw [hrw_sum] at htp
  have hmod_W : (((swissKnifeIntPoly (2 * m)).eval (2 * (p : ℤ)) : ℤ) : ZMod p) =
      (eulerSecant (2 * m) : ZMod p) := by
    simp only [swissKnifeIntPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, CharP.cast_eq_zero, mul_zero]
    rw [Finset.sum_eq_single (2 * m)]
    · simp
    · intro k hk hne
      have : k < 2 * m := by simp only [Finset.mem_range] at hk; omega
      rw [zero_pow (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
  have hcast := congrArg (Int.cast : ℤ → ZMod p) htp
  push_cast at hcast
  rw [hmod_W, ← two_mul] at hcast
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hp_ge := hp.two_le
    omega
  exact mul_left_cancel₀ h2ne hcast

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
  refine ⟨eulerSecant_even_odd, fun p m₁ m₂ hp hp2 hm1 hm2 hmod => ?_, fun p hp hp2 => ?_⟩
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero,
      eulerSecant_zmod_alt_power_sum hp hp2 m₁, eulerSecant_zmod_alt_power_sum hp hp2 m₂]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    set a : ZMod p := 2 * (r : ZMod p) + 1
    by_cases ha : a = 0
    · rw [ha, zero_pow (by omega), zero_pow (by omega)]
    · have hflt : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
      have hd1 : 2 * m₁ = (p - 1) * ((2 * m₁) / (p - 1)) + (2 * m₁) % (p - 1) :=
        (Nat.div_add_mod _ _).symm
      have hd2 : 2 * m₂ = (p - 1) * ((2 * m₂) / (p - 1)) + (2 * m₂) % (p - 1) :=
        (Nat.div_add_mod _ _).symm
      have hrem : (2 * m₁) % (p - 1) = (2 * m₂) % (p - 1) := hmod
      rw [hd1, hd2, pow_add, pow_add, pow_mul, pow_mul, hflt, one_pow, one_pow, one_mul, one_mul,
        hrem]
  · let _ : Fact p.Prime := ⟨hp⟩
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hpm1 : p - 1 = 2 * k := by omega
    have hk_pos : 1 ≤ k := by omega
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, hpm1,
      eulerSecant_zmod_alt_power_sum hp hp2 k]
    have hterm : ∀ r ∈ Finset.range p,
        (-1 : ZMod p) ^ r * (2 * (r : ZMod p) + 1) ^ (2 * k) =
          if r = k then 0 else (-1 : ZMod p) ^ r := by
      intro r hr
      have hrp : r < p := Finset.mem_range.mp hr
      by_cases hrk : r = k
      · subst hrk
        rw [if_pos rfl]
        have hz : (2 * (r : ZMod p) + 1) = 0 := by
          have : ((2 * r + 1 : ℕ) : ZMod p) = 0 := by rw [← hk, CharP.cast_eq_zero]
          push_cast at this; exact this
        rw [hz, zero_pow (by omega), mul_zero]
      · rw [if_neg hrk]
        have hnz : (2 * (r : ZMod p) + 1) ≠ 0 := by
          intro hz
          have hdvd : p ∣ 2 * r + 1 :=
            (ZMod.natCast_eq_zero_iff (2 * r + 1) p).mp (by push_cast; exact hz)
          obtain ⟨t, ht⟩ := hdvd
          have ht1 : t = 1 := by nlinarith
          rw [ht1, mul_one] at ht; omega
        rw [← hpm1, ZMod.pow_card_sub_one_eq_one hnz, mul_one]
    rw [Finset.sum_congr rfl hterm]
    have hsum_split : (∑ r ∈ Finset.range p, if r = k then (0 : ZMod p) else (-1 : ZMod p) ^ r) =
        (∑ r ∈ Finset.range p, (-1 : ZMod p) ^ r) - (-1 : ZMod p) ^ k := by
      have hk_mem : k ∈ Finset.range p := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hk_mem, if_pos rfl, zero_add,
        ← Finset.add_sum_erase _ (fun r => (-1 : ZMod p) ^ r) hk_mem]
      have heq : (∑ r ∈ (Finset.range p).erase k,
            if r = k then (0 : ZMod p) else (-1 : ZMod p) ^ r) =
          ∑ r ∈ (Finset.range p).erase k, (-1 : ZMod p) ^ r :=
        Finset.sum_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
      rw [heq]; ring
    have halt_gen : ∀ j : ℕ, ∑ r ∈ Finset.range (2 * j + 1), (-1 : ZMod p) ^ r = 1 := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Odd.neg_one_pow ⟨j, rfl⟩, Even.neg_one_pow ⟨j + 1, by omega⟩]
        ring
    have halt : ∑ r ∈ Finset.range p, (-1 : ZMod p) ^ r = 1 := by
      simpa only [← hk] using halt_gen k
    rw [hsum_split, halt]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [if_pos (by omega), Even.neg_one_pow ⟨j, by omega⟩]; simp
    · rw [if_neg (by omega), Odd.neg_one_pow ⟨j, by omega⟩]; norm_num

private lemma nat_fold_gcd_dvd_iff {s : Finset ℕ} (f : ℕ → ℕ) (d : ℕ) :
    d ∣ s.fold Nat.gcd 0 f ↔ ∀ j ∈ s, d ∣ f j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons ha, Nat.dvd_gcd_iff, ih, Finset.forall_mem_cons]

private lemma choose_mul_prime_pow_mod {q : ℕ} (hq : q.Prime) :
    ∀ b u s : ℕ, (q ^ b * u).choose (q ^ b * s) ≡ u.choose s [MOD q]
  | 0, u, s => by simp; rfl
  | b + 1, u, s => by
    let _ : Fact q.Prime := ⟨hq⟩
    rw [pow_succ', mul_assoc, mul_assoc]
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := q * (q ^ b * u))
      (k := q * (q ^ b * s)) (p := q)
    simp only [Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hq.pos] at hl
    exact hl.trans (choose_mul_prime_pow_mod hq b u s)

private lemma exists_even_choose_not_dvd {q u : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hu : 2 ≤ u) (hnd : ¬q ∣ u) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * m ≤ u ∧ 2 * m ≡ 2 [MOD (q - 1)] ∧ ¬q ∣ u.choose (2 * m) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hmod1 : q ≡ 1 [MOD (q - 1)] := by
    rw [Nat.ModEq]
    exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show q - (q - 1) = 1 by omega])
  set r := u % q
  have hr0 : r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hrq : r < q := Nat.mod_lt u hq.pos
  by_cases hr2 : 2 ≤ r
  · refine ⟨1, le_rfl, hu, Nat.ModEq.rfl, fun hdvd => ?_⟩
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := u) (k := 2) (p := q)
    rw [Nat.mod_eq_of_lt (by omega : 2 < q), Nat.div_eq_of_lt (by omega : 2 < q),
      Nat.choose_zero_right, mul_one] at hl
    have hrd : q ∣ r.choose 2 :=
      Nat.dvd_of_mod_eq_zero (by rw [← hl, Nat.mod_eq_zero_of_dvd hdvd])
    have h2c : r.choose 2 * 2 = r * (r - 1) := Nat.choose_two_right r ▸
      (Nat.div_mul_cancel (by
        rcases Nat.even_or_odd' r with ⟨k, hrk | hrk⟩
        · rw [hrk]; exact ⟨k * (2 * k - 1), by rw [mul_assoc]⟩
        · rw [hrk]; exact ⟨(2 * k + 1) * k, by simp; ring⟩))
    have hprod : q ∣ r * (r - 1) := h2c ▸ dvd_mul_of_dvd_left hrd 2
    rcases hq.dvd_mul.mp hprod with h1 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  · have hr1 : r = 1 := by omega
    set w := u / q
    have hw_pos : 1 ≤ w := by
      have hdiv := (Nat.div_add_mod u q).symm
      change u = q * w + r at hdiv
      rcases Nat.eq_zero_or_pos w with hw0 | hwp
      · rw [hw0, mul_zero] at hdiv; omega
      · exact hwp
    -- Extract q-adic valuation of w: w = q^t * v with q ∤ v and v ≥ 1
    have hfactor : ∀ z : ℕ, 1 ≤ z → ∃ t v : ℕ, 1 ≤ v ∧ ¬q ∣ v ∧ z = q ^ t * v := by
      intro z
      induction z using Nat.strong_induction_on with
      | h z ih =>
        intro hz
        by_cases hdz : q ∣ z
        · obtain ⟨z', rfl⟩ := hdz
          have hz'1 : 1 ≤ z' := by
            by_contra h0; simp [show z' = 0 by omega] at hz
          have hz'lt : z' < q * z' := by nlinarith
          obtain ⟨t, v, hv1, hnv, rfl⟩ := ih z' hz'lt hz'1
          exact ⟨t + 1, v, hv1, hnv, by rw [pow_succ']; ring⟩
        · exact ⟨0, z, hz, hdz, by simp⟩
    obtain ⟨t, v, hv1, hnv, hw_eq⟩ := hfactor w hw_pos
    have hqt_odd : Odd (q ^ (t + 1)) := Odd.pow (hq.odd_of_ne_two hq2)
    obtain ⟨m0, hm0⟩ := hqt_odd
    refine ⟨m0 + 1, by omega, ?_, ?_, ?_⟩
    · have hu_eq : u = q ^ (t + 1) * v + 1 := by
        have hd := (Nat.div_add_mod u q).symm
        change u = q * w + r at hd
        rw [hd, hr1, hw_eq, pow_succ']; ring
      have h2m : 2 * (m0 + 1) = q ^ (t + 1) + 1 := by omega
      have hle : q ^ (t + 1) * 1 ≤ q ^ (t + 1) * v := Nat.mul_le_mul_left _ hv1
      linarith
    · rw [show 2 * (m0 + 1) = q ^ (t + 1) + 1 by omega]
      have hpow : q ^ (t + 1) ≡ 1 ^ (t + 1) [MOD (q - 1)] := hmod1.pow (t + 1)
      rw [one_pow] at hpow
      exact hpow.add_right 1
    · rw [show 2 * (m0 + 1) = q ^ (t + 1) + 1 by omega]
      have hl1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := u) (k := q ^ (t + 1) + 1) (p := q)
      have hk_mod : (q ^ (t + 1) + 1) % q = 1 := by
        rw [pow_succ', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hk_div : (q ^ (t + 1) + 1) / q = q ^ t := by
        rw [pow_succ', Nat.mul_add_div hq.pos,
          Nat.div_eq_of_lt (by omega : 1 < q), add_zero]
      change u.choose (q ^ (t + 1) + 1) ≡ r.choose _ * w.choose _ [MOD q] at hl1
      rw [hr1, hk_mod, hk_div, Nat.choose_self, one_mul, hw_eq] at hl1
      have hl2 : (q ^ t * v).choose (q ^ t * 1) ≡ v.choose 1 [MOD q] :=
        choose_mul_prime_pow_mod hq t v 1
      rw [mul_one, Nat.choose_one_right] at hl2
      have htot := hl1.trans hl2
      intro hdvd
      apply hnv
      exact Nat.dvd_of_mod_eq_zero (by rw [← htot, Nat.mod_eq_zero_of_dvd hdvd])

/-- **Peter Luschny's Decapitated Swiss-Knife von Mangoldt GCD Theorem (Dec 16, 2009;
OEIS A155457).** For every `n ≥ 2`, the greatest common divisor of all coefficients of the
decapitated Swiss-Knife polynomial `W_n(X) - X^n` equals the exponentiated odd von Mangoldt
function `oddVonMangoldtExp n` (equal to `p` when `n = p^a` is an odd prime power with `a ≥ 1`,
and `1` otherwise). -/
theorem decapitatedSwissKnifeGcd_eq_oddVonMangoldt :
    ∀ n : ℕ, 2 ≤ n → decapitatedSwissKnifeGcd n = oddVonMangoldtExp n := by
  intro n hn
  set g := decapitatedSwissKnifeGcd n
  have hcoeff_mem : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ n →
      g ∣ (n.choose (2 * k)) * (eulerSecant (2 * k)).natAbs := by
    intro k hk1 hkn
    have hj : n - 2 * k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hd : g ∣ ((swissKnifeIntPoly n).coeff (n - 2 * k)).natAbs :=
      (nat_fold_gcd_dvd_iff _ g).mp dvd_rfl _ hj
    rw [swissKnifeIntPoly_coeff, if_pos (by omega), show n - (n - 2 * k) = 2 * k by omega,
      Int.natAbs_mul, Int.natAbs_natCast] at hd
    exact hd
  have hg_pos : 0 < g := by
    by_contra h0
    have hz : g = 0 := by omega
    have hd := hcoeff_mem 1 le_rfl hn
    rw [hz, zero_dvd_iff, eulerSecant_small.2.2.1] at hd
    simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, mul_one] at hd
    exact absurd hd (Nat.choose_pos hn).ne'
  -- Step 1: 2 never divides g
  have hnot2 : ¬2 ∣ g := by
    have hfac2 : ∀ z : ℕ, 1 ≤ z → ∃ a u : ℕ, Odd u ∧ z = 2 ^ a * u := by
      intro z
      induction z using Nat.strong_induction_on with
      | h z ih =>
        intro hz
        rcases Nat.even_or_odd' z with ⟨w, rfl | rfl⟩
        · obtain ⟨a, u, hu, rfl⟩ := ih w (by omega) (by omega)
          exact ⟨a + 1, u, hu, by rw [pow_succ']; ring⟩
        · exact ⟨0, 2 * w + 1, ⟨w, rfl⟩, by simp⟩
    obtain ⟨a, u, ⟨v, rfl⟩, hn_eq⟩ := hfac2 n (by omega)
    intro h2g
    cases v with
    | zero =>
      simp only [mul_zero, zero_add, mul_one] at hn_eq
      have ha1 : 1 ≤ a := by
        by_contra h0; rw [show a = 0 by omega] at hn_eq; simp at hn_eq; omega
      have h2k : n = 2 * 2 ^ (a - 1) := by
        rw [hn_eq, ← pow_succ', show a - 1 + 1 = a by omega]
      have hd := h2g.trans (hcoeff_mem (2 ^ (a - 1)) (Nat.one_le_pow _ _ (by omega)) (by omega))
      rw [← h2k, Nat.choose_self, one_mul, h2k] at hd
      have hodd := eulerSecant_even_odd (2 ^ (a - 1))
      have hdZ : (2 : ℤ) ∣ eulerSecant (2 * 2 ^ (a - 1)) :=
        Int.natCast_dvd.mpr hd
      omega
    | succ v =>
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      set k := 2 ^ a * (v + 1)
      have hk1 : 1 ≤ k := Nat.mul_pos (by positivity) (by omega)
      have h2kn : 2 * k ≤ n := by
        rw [hn_eq]; simp only [k]; nlinarith [show 1 ≤ 2 ^ a from Nat.one_le_pow a 2 (by omega)]
      have hd := h2g.trans (hcoeff_mem k hk1 h2kn)
      rcases Nat.prime_two.dvd_mul.mp hd with hc | he
      · have h2k : 2 * k = 2 ^ a * (2 * (v + 1)) := by simp only [k]; ring
        rw [hn_eq, h2k] at hc
        have hl := choose_mul_prime_pow_mod Nat.prime_two a (2 * (v + 1) + 1) (2 * (v + 1))
        rw [Nat.choose_symm_add, Nat.choose_one_right] at hl
        have hmod : (2 * (v + 1) + 1) % 2 = 0 := by
          rw [← hl, Nat.mod_eq_zero_of_dvd hc]
        omega
      · have hdZ : (2 : ℤ) ∣ eulerSecant (2 * k) := Int.natCast_dvd.mpr he
        exact eulerSecant_even_odd k (Int.emod_eq_zero_of_dvd hdZ)
  -- Step 2: For any odd prime q not having n = q^a (a ≥ 1), q ∤ g
  have hnot_odd : ∀ q : ℕ, q.Prime → q ≠ 2 → (∀ a : ℕ, 1 ≤ a → n ≠ q ^ a) → ¬q ∣ g := by
    intro q hq hq2 hnpow hqg
    have hfac : ∀ z : ℕ, 1 ≤ z → ∃ b u : ℕ, 1 ≤ u ∧ ¬q ∣ u ∧ z = q ^ b * u := by
      intro z
      induction z using Nat.strong_induction_on with
      | h z ih =>
        intro hz
        by_cases hdz : q ∣ z
        · obtain ⟨z', rfl⟩ := hdz
          have hz'1 : 1 ≤ z' := by by_contra h0; simp [show z' = 0 by omega] at hz
          obtain ⟨b, u, hu1, hnu, rfl⟩ := ih z' (by nlinarith [hq.two_le]) hz'1
          exact ⟨b + 1, u, hu1, hnu, by rw [pow_succ']; ring⟩
        · exact ⟨0, z, hz, hdz, by simp⟩
    obtain ⟨b, u, hu1, hnu, hn_eq⟩ := hfac n (by omega)
    have hu2 : 2 ≤ u := by
      by_contra hlt
      have hu_eq : u = 1 := by omega
      subst hu_eq; rw [mul_one] at hn_eq
      rcases eq_or_ne b 0 with rfl | hb
      · simp at hn_eq; omega
      · exact hnpow b (by omega) hn_eq
    obtain ⟨m, hm1, hmu, hmmod, hnc⟩ := exists_even_choose_not_dvd hq hq2 hu2 hnu
    set k := q ^ b * m
    have hqb_pos : 1 ≤ q ^ b := Nat.one_le_pow b q hq.pos
    have hk1 : 1 ≤ k := Nat.mul_le_mul hqb_pos hm1
    have h2kn : 2 * k ≤ n := by
      rw [hn_eq, show 2 * k = q ^ b * (2 * m) by simp only [k]; ring]
      exact Nat.mul_le_mul_left _ hmu
    have hd := hqg.trans (hcoeff_mem k hk1 h2kn)
    rcases hq.dvd_mul.mp hd with hc | he
    · rw [hn_eq, show 2 * k = q ^ b * (2 * m) by simp only [k]; ring] at hc
      have hl := choose_mul_prime_pow_mod hq b u (2 * m)
      exact hnc (Nat.dvd_of_mod_eq_zero (by rw [← hl, Nat.mod_eq_zero_of_dvd hc]))
    · have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hq1 : q ≡ 1 [MOD (q - 1)] := by
        exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show q - (q - 1) = 1 by omega])
      have hkmod : 2 * k ≡ 2 * 1 [MOD (q - 1)] := by
        rw [show 2 * k = q ^ b * (2 * m) by simp only [k]; ring]
        simpa using (hq1.pow b).mul hmmod
      have hkum := eulerSecant_odd_and_kummer_congruence.2.1 q k 1 hq hq2 hk1 le_rfl hkmod
      rw [mul_one, eulerSecant_small.2.2.1, sub_neg_eq_add] at hkum
      have hdZ : (q : ℤ) ∣ eulerSecant (2 * k) := Int.natCast_dvd.mpr he
      have hd1 : (q : ℤ) ∣ 1 := by
        have h := dvd_sub hkum hdZ; rwa [add_sub_cancel_left] at h
      have hq_le1 : q ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp hd1)
      omega
  -- Step 3: Case split on whether n is an odd prime power
  by_cases hpp : ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ a ∧ n = p ^ a
  · obtain ⟨p, a, hp, hp2, ha, hn_eq⟩ := hpp
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    -- Show oddVonMangoldtExp n = p
    have hmin : n.minFac = p := by
      rw [hn_eq]
      refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_pow_self p (by omega))) ?_
      have hmp : (p ^ a).minFac.Prime := Nat.minFac_prime (by
        have : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha; simp at this; omega)
      have hd : (p ^ a).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd _)
      have heq := (hp.eq_one_or_self_of_dvd _ hd).resolve_left hmp.ne_one
      omega
    have hfilt : ((Finset.range (n + 1)).filter fun q => q.Prime ∧ q ∣ n) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨_, hq, hqn⟩ => ?_, fun hqp => ?_⟩
      · rw [hn_eq] at hqn
        exact (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqn)).resolve_left hq.ne_one
      · subst hqp
        have hle : q ≤ n := by
          rw [hn_eq]; simpa using Nat.pow_le_pow_right hp.pos ha
        exact ⟨by omega, hp, hn_eq ▸ dvd_pow_self q (by omega)⟩
    have hrhs : oddVonMangoldtExp n = p := by
      unfold oddVonMangoldtExp
      rw [if_pos ⟨hn, hmin ▸ hp2, by rw [hfilt, Finset.card_singleton]⟩, hmin]
    rw [hrhs]
    -- Show p ∣ g
    have hpg : p ∣ g := by
      dsimp only [g, decapitatedSwissKnifeGcd]
      rw [nat_fold_gcd_dvd_iff]
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      rw [swissKnifeIntPoly_coeff, if_pos hjn.le]
      rcases Nat.even_or_odd' (n - j) with ⟨k, hk | hk⟩
      · rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
        refine dvd_mul_of_dvd_left ?_ _
        have h0 : 2 * k ≠ 0 := by omega
        have hne : 2 * k ≠ p ^ a := by
          intro heq
          have hodd : Odd (p ^ a) := Odd.pow (hp.odd_of_ne_two hp2)
          obtain ⟨r, hr⟩ := hodd; omega
        rw [hn_eq]
        exact hp.dvd_choose_pow h0 hne
      · rw [hk, eulerSecant_odd (by omega), mul_zero]; simp
    -- Show ¬ p^2 ∣ g using 2k = 2 * p^(a - 1)
    have hnp2 : ¬p ^ 2 ∣ g := by
      intro hp2g
      set k := p ^ (a - 1)
      have hk1 : 1 ≤ k := Nat.one_le_pow _ _ hp.pos
      have hpa : p ^ a = p * k := by
        simp only [k]; rw [← pow_succ', show a - 1 + 1 = a by omega]
      have h2kn : 2 * k ≤ n := by rw [hn_eq, hpa]; nlinarith
      have hd := hp2g.trans (hcoeff_mem k hk1 h2kn)
      -- Show ¬ p ∣ (eulerSecant (2 * k)).natAbs via Kummer
      have hne_p : ¬p ∣ (eulerSecant (2 * k)).natAbs := by
        intro hpe
        have hp1 : p ≡ 1 [MOD (p - 1)] := by
          exact (Nat.mod_eq_sub_mod (by omega)).trans (by rw [show p - (p - 1) = 1 by omega])
        have hkmod : 2 * k ≡ 2 * 1 [MOD (p - 1)] := by
          simpa [k] using (hp1.pow (a - 1)).mul_left 2
        have hkum := eulerSecant_odd_and_kummer_congruence.2.1 p k 1 hp hp2 hk1 le_rfl hkmod
        rw [mul_one, eulerSecant_small.2.2.1, sub_neg_eq_add] at hkum
        have hdZ : (p : ℤ) ∣ eulerSecant (2 * k) := Int.natCast_dvd.mpr hpe
        have hd1 : (p : ℤ) ∣ 1 := by
          have h := dvd_sub hkum hdZ; rwa [add_sub_cancel_left] at h
        exact absurd (Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp hd1)) (by omega)
      have hcop : Nat.Coprime (p ^ 2) (eulerSecant (2 * k)).natAbs :=
        ((hp.coprime_iff_not_dvd).mpr hne_p).pow_left 2
      have hpc : p ^ 2 ∣ n.choose (2 * k) := hcop.dvd_of_dvd_mul_right hd
      -- Absorption: 2 * k * C(p * k, 2 * k) = p * k * C(p * k - 1, 2 * k - 1)
      have habs : (p * k).choose (2 * k) * (2 * k) = p * k * (p * k - 1).choose (2 * k - 1) := by
        have h := Nat.add_one_mul_choose_eq (p * k - 1) (2 * k - 1)
        have hpk_pos : 0 < p * k := Nat.mul_pos hp.pos (by omega)
        have h1 : p * k - 1 + 1 = p * k := by omega
        have h2 : 2 * k - 1 + 1 = 2 * k := by omega
        rw [h1, h2] at h; linarith
      have habs2 : 2 * (p * k).choose (2 * k) = p * (p * k - 1).choose (2 * k - 1) :=
        Nat.eq_of_mul_eq_mul_right (show 0 < k by omega) (by linarith)
      rw [hn_eq, hpa] at hpc
      obtain ⟨t, ht⟩ := hpc
      have hpd_prev : p ∣ (p * k - 1).choose (2 * k - 1) := ⟨2 * t, by
        have : p * (p * k - 1).choose (2 * k - 1) = p * (p * (2 * t)) := by
          rw [← habs2, ht]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos this⟩
      -- Lucas shows ¬ p ∣ (p^a - 1).choose (2 * p^(a - 1) - 1) for all a ≥ 1
      have hlucas : ∀ d : ℕ, ¬p ∣ (p ^ (d + 1) - 1).choose (2 * p ^ d - 1) := by
        let _ : Fact p.Prime := ⟨hp⟩
        intro d
        induction d with
        | zero =>
          simp only [pow_zero, mul_one, show 2 - 1 = 1 by omega, Nat.choose_one_right]
          intro hd1
          have hle := Nat.le_of_dvd (show 0 < p ^ 1 - 1 by simp; omega) hd1
          simp only [pow_one] at hle; omega
        | succ d ih =>
          intro hd1
          apply ih
          have hn_d : p ^ (d + 2) - 1 = p * (p ^ (d + 1) - 1) + (p - 1) := by
            have hp1 : 1 ≤ p ^ (d + 1) := Nat.one_le_pow _ _ hp.pos
            rw [pow_succ' p (d + 1)]; zify [hp1, (show 1 ≤ p * p ^ (d + 1) by nlinarith), hp.pos]
            ring
          have hk_d : 2 * p ^ (d + 1) - 1 = p * (2 * p ^ d - 1) + (p - 1) := by
            have hp1 : 1 ≤ 2 * p ^ d := by linarith [Nat.one_le_pow d p hp.pos]
            rw [pow_succ' p d]; zify [hp1, (show 1 ≤ 2 * (p * p ^ d) by nlinarith), hp.pos]
            ring
          have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
            (n := p ^ (d + 2) - 1) (k := 2 * p ^ (d + 1) - 1) (p := p)
          have hnm : (p ^ (d + 2) - 1) % p = p - 1 := by
            rw [hn_d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hkm : (2 * p ^ (d + 1) - 1) % p = p - 1 := by
            rw [hk_d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hnd : (p ^ (d + 2) - 1) / p = p ^ (d + 1) - 1 := by
            rw [hn_d, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
          have hkd : (2 * p ^ (d + 1) - 1) / p = 2 * p ^ d - 1 := by
            rw [hk_d, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
          rw [hnm, hkm, hnd, hkd, Nat.choose_self, one_mul] at hl
          exact Nat.dvd_of_mod_eq_zero (by rw [← hl, Nat.mod_eq_zero_of_dvd hd1])
      have ha_eq : a = (a - 1) + 1 := by omega
      have hspec := hlucas (a - 1)
      rw [← ha_eq, hpa] at hspec
      exact hspec hpd_prev
    -- Conclude g = p
    obtain ⟨m, hgm⟩ := hpg
    have hm1 : m = 1 := by
      by_contra hm_ne
      have hm_ge2 : 2 ≤ m := by
        have hm0 : m ≠ 0 := by rintro rfl; simp at hgm; omega
        omega
      set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm_ne
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hqg : q ∣ g := hgm ▸ dvd_mul_of_dvd_right hqm p
      by_cases hq2 : q = 2
      · exact hnot2 (hq2 ▸ hqg)
      · by_cases hqp : q = p
        · subst hqp
          exact hnp2 (by rw [hgm, sq]; exact Nat.mul_dvd_mul_left q hqm)
        · refine hnot_odd q hq hq2 (fun b hb hnb => hqp ?_) hqg
          have hpd : p ∣ q ^ b := by
            rw [← hnb, hn_eq]; exact dvd_pow_self p (by omega)
          exact ((hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hpd)).resolve_left hp.ne_one).symm
    rw [hgm, hm1, mul_one]
  · -- n is NOT an odd prime power: show oddVonMangoldtExp n = 1 and g = 1
    have hrhs : oddVonMangoldtExp n = 1 := by
      unfold oddVonMangoldtExp
      refine if_neg ?_
      rintro ⟨_, hmin2, hcard⟩
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hfac_p : ∀ z : ℕ, 1 ≤ z → ∃ a u : ℕ, 1 ≤ u ∧ ¬p ∣ u ∧ z = p ^ a * u := by
        intro z
        induction z using Nat.strong_induction_on with
        | h z ih =>
          intro hz
          by_cases hdz : p ∣ z
          · obtain ⟨z', rfl⟩ := hdz
            have hz'1 : 1 ≤ z' := by by_contra h0; simp [show z' = 0 by omega] at hz
            obtain ⟨a, u, hu1, hnu, rfl⟩ := ih z' (by nlinarith [hp.two_le]) hz'1
            exact ⟨a + 1, u, hu1, hnu, by rw [pow_succ']; ring⟩
          · exact ⟨0, z, hz, hdz, by simp⟩
      obtain ⟨a, u, hu1, hnu, hn_eq⟩ := hfac_p n (by omega)
      have ha1 : 1 ≤ a := by
        by_contra h0
        rw [show a = 0 by omega, pow_zero, one_mul] at hn_eq
        exact hnu (hn_eq ▸ hpn)
      by_cases hu_one : u = 1
      · exact hpp ⟨p, a, hp, hmin2, ha1, by rw [hn_eq, hu_one, mul_one]⟩
      · set q := u.minFac
        have hq : q.Prime := Nat.minFac_prime hu_one
        have hqu : q ∣ u := Nat.minFac_dvd u
        have hqn : q ∣ n := hn_eq ▸ dvd_mul_of_dvd_right hqu _
        have hpq : p ≠ q := fun heq => hnu (heq ▸ hqu)
        have hpmem : p ∈ (Finset.range (n + 1)).filter (fun r => r.Prime ∧ r ∣ n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith [Nat.le_of_dvd (by omega) hpn]),
            hp, hpn⟩
        have hqmem : q ∈ (Finset.range (n + 1)).filter (fun r => r.Prime ∧ r ∣ n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith [Nat.le_of_dvd (by omega) hqn]),
            hq, hqn⟩
        have h2le : 2 ≤ ((Finset.range (n + 1)).filter (fun r => r.Prime ∧ r ∣ n)).card :=
          Finset.one_lt_card.mpr ⟨p, hpmem, q, hqmem, hpq⟩
        omega
    rw [hrhs]
    by_contra hg1
    set q := g.minFac
    have hq : q.Prime := Nat.minFac_prime hg1
    have hqg : q ∣ g := Nat.minFac_dvd g
    by_cases hq2 : q = 2
    · exact hnot2 (hq2 ▸ hqg)
    · exact hnot_odd q hq hq2 (fun a ha hna => hpp ⟨q, a, hq, hq2, ha, hna⟩) hqg

end OeisA153641

end
