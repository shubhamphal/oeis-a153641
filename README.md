# oeis-a153641

Lean 4 / Mathlib formalization resolving Peter Bala's two-part conjecture
(October 3, 2016) on OEIS entry A153641 (*Nonzero coefficients of the
Swiss-Knife polynomials for the computation of Euler, tangent, and Bernoulli
numbers (triangle read by rows)*, authored by Peter Luschny, December 29, 2008,
[oeis.org/A153641](https://oeis.org/A153641)).

## Main results

Let `E_n` denote the Euler secant numbers (`sech(t) = sum_{n >= 0} E_n t^n / n!`),
`W_n(X) = sum_{k=0}^n C(n, k) E_k X^(n - k)` the Swiss-Knife polynomials, and
`d_n = 2^(-(n - 1) / 2) cos((n + 1) pi / 4)`. The module `OeisA153641.lean`
proves:

1. **Resolution of Peter Bala's two-part formal o.g.f. and double-sum
   conjecture** (`swissKnifeIntPoly_basic_and_egf`,
   `balaWeight_eq_rat_and_recurrence`, `balaWeight_sech_identity`,
   `swissKnife_bala_double_sum`, `swissKnife_stirling_and_chen_luschny`,
   `balaInnerOgf_pochhammer_and_valuation`, `swissKnife_bala_formal_ogf`):
   closed-form dyadic rationality, recurrence, and `sech` identity for `d_n`;
   coefficientwise `(t)`-adic stabilization of
   `sum_{n=0}^N d_n sum_{k=0}^n (-1)^k C(n, k) / (1 - (k + X) t)` to
   `sum_{m >= 0} W_m(X) t^m` modulo `t^(N + 1)` in `(R[X])[[t]]`; Bala's
   explicit double-sum identity for `W_n(x)`; and the companion Stirling
   second-kind and corrected Chen-Luschny expansions.
2. **Global meromorphic Borel resummation, half-pole cancellation, Poincare
   asymptotics, and Stokes jump** (`balaAnalytic_summable`,
   `balaResummation_partial_fractions`,
   `balaResummation_half_pole_cancellation`, `balaResummation_laplace_borel`,
   `balaResummation_stokes_jump`,
   `eulerSecant_dirichlet_beta_and_ogf_divergence`,
   `balaResummation_poincare_asymptotic`): zero radius of convergence of
   `sum W_m(x) t^m` vs global geometric convergence of Bala's series `F(x, t)`
   whenever `t != 0` and `(k + x) t != 1`; alternating partial-fraction limit
   and functional equation `F(x, t) + F(x + 2, t) = 2 / (1 - (x + 1) t)`;
   removable singularities at all even nodes `t = 1 / (x + 2 r)` with exact
   finite limits and simple poles at all odd nodes `t = 1 / (x + 2 r + 1)` with
   residue `-2 (-1)^r / (x + 2 r + 1)`; Laplace-Borel identity for `t < 0`,
   `x > 1 / t - 1`, `x t != 1`; Stieltjes representation, strict alternating
   optimal truncation at `x = 0`, and all-order two-variable Poincare
   asymptotics as `t -> 0^-`; and exact Stokes discontinuity
   `-pi / (t cos((pi / 2) (1 / t - x)))` for `t > 0`, `x < 1 / t + 1`.
3. **Formal orthogonal polynomials, continued J-fraction, and superfactorial
   Hankel determinants** (`swissKnifeOrthPoly_orthogonality`,
   `swissKnife_bala_jfraction`, `swissKnifeHankel_det`): indefinite
   orthogonality `L_x(P_m P_k) = (-1)^m (m!)^2 delta_{m, k}`, Bala's March 11,
   2012 continued J-fraction over `Q[[z]]` with `x`-independent order-`(2K + 3)`
   defect `(-1)^(K + 1) ((K + 1)!)^2`, and
   `det(W_{i+j}(x))_{0 <= i, j <= m} = (-1)^(m (m + 1) / 2) prod_{k=0}^{m-1} ((k + 1)!)^2`.
4. **Unified special values, Kummer and Sylvester-Stern congruences, and the
   decapitated von Mangoldt GCD law**
   (`swissKnife_bernoulli_and_special_values`,
   `eulerSecant_odd_and_kummer_congruence`,
   `decapitatedSwissKnifeGcd_eq_oddVonMangoldt`): Bernoulli-polynomial, secant,
   tangent/Bernoulli, Genocchi, and `chi_4` power-sum identities; oddness,
   Kummer congruence, and Sylvester-Stern congruence for `E_{2m}`; and
   Luschny's December 16, 2009 identity `gcd(coeffs(W_n(X) - X^n)) = exp(Lambda_odd(n))`
   (OEIS A155457) for all `n >= 2`.

## Repository layout

- `OeisA153641.lean` - self-contained definitions and proofs in namespace
  `OeisA153641` (no `sorry`, standard Lean axioms only).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/oeis_a153641.tex` and `paper/oeis_a153641.pdf` - mathematical
  exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
