# Formalization of `arXiv:2011.09562v1`

Lean 4 formalization of Mohammed Dahan Kassim and Nasser Eddine Tatar, *"Convergence of solutions of fractional differential equations to power-type functions"*, *Electronic Journal of Differential Equations*, Vol. 2020 (2020), No. 111, pp. 1–14 (`arXiv:2011.09562v1`).

## Formalization Notes

The notes below record the compiled-source statement discrepancies and boundary/non-explosion guards identified during the formalization of Mohammed Dahan Kassim and Nasser Eddine Tatar, *"Convergence of solutions of fractional differential equations to power-type functions"*, *Electronic Journal of Differential Equations*, Vol. 2020 (2020), No. 111, pp. 1–14 (`arXiv:2011.09562v1`, `kassim.tex`), together with the compiling counterexamples and sharp amended theorems in `Papers/arxiv-2011.09562/Errata.lean` and `Papers/arxiv-2011.09562/InequalityErrata.lean`.

None of the main convergence or boundedness theorems (Theorem 4.1, Theorem 5.2, Theorem 6.2) or examples (Example 4.2, Example 6.3) is affected: in each case, the subsequent proofs either apply the amended form or establish the additional limit/non-explosion hypothesis prior to invoking the preliminary lemma.

---

### 1. Fractional Power Rules (Lemma 2.5, `kassim.tex` lines 265–277)

#### Compiled source statements
Lemma 2.5 (citing Kilbas, Srivastava, and Trujillo, [16]) states that for $\beta > 0$ and $\alpha \ge 0$:
1. $\mathfrak{I}_{a}^{\alpha} (\tau - a)^{\beta - 1} = \frac{\Gamma(\beta)}{\Gamma(\beta + \alpha)} (\tau - a)^{\alpha + \beta + 1}$ ($\alpha > 0$, $\tau > a$), and
2. ${}^C \mathfrak{D}_{a}^{\alpha} (\tau - a)^{\beta - 1} = \frac{\Gamma(\beta)}{\Gamma(\beta - \alpha)} (\tau - a)^{\beta - \alpha - 1}$ ($\alpha \ge 0$, $\tau > a$), followed by: *"If $\beta = 1$, then $({}^C \mathfrak{D}_{a}^{\alpha} 1)(\tau) = 0$, $\tau > a$."*

#### Discrepancies
1. **Exponent sign in the Riemann–Liouville fractional integral**: The exponent on $(\tau - a)$ in the first identity is printed as $\alpha + \beta + 1$ rather than $\alpha + \beta - 1$ (in Kilbas, Srivastava, and Trujillo, *Theory and Applications of Fractional Differential Equations*, Property 2.1 / Eq. (2.1.16) gives $(\tau - a)^{\alpha + \beta - 1}$).
2. **Missing $\beta > 1$ condition in the Caputo power differentiation formula**: When $0 < \alpha < 1$, the second identity does not hold at $\beta = 1$, because $(\tau - a)^{1 - 1} = 1$ has Caputo derivative $0$ for all $\tau > a$ (as stated in the immediately following sentence of Lemma 2.5), whereas $\frac{\Gamma(1)}{\Gamma(1 - \alpha)}(\tau - a)^{-\alpha} \ne 0$. In Kilbas, Srivastava, and Trujillo, Property 2.16 / Eq. (2.4.27) requires $\beta > n = -\lfloor -\alpha \rfloor$ (i.e., $\beta > 1$ for $0 < \alpha < 1$).

#### Counterexamples and adjusted formulations (`Papers/arxiv-2011.09562/Errata.lean`)
- **Riemann–Liouville counterexample**: `riemannLiouvilleIntegral_power_counterexample` and `not_riemannLiouvilleIntegral_power_exponent_add_one` evaluate $(\alpha, \beta, a, \tau) = (1, 1, 0, 2)$, showing `riemannLiouvilleIntegral 1 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 2 = 2 ≠ 8 = Real.Gamma 1 / Real.Gamma (1 + 1) * (2 - 0) ^ ((1 : ℝ) + 1 + 1)`.
- **Caputo counterexample**: `caputoDeriv_power_counterexample` and `not_caputoDeriv_power_unrestricted` evaluate $(\alpha, \beta, a, \tau) = (1 / 2, 1, 0, 1)$, showing `caputoDeriv (1 / 2) 0 (fun τ : ℝ ↦ (τ - 0) ^ ((1 : ℝ) - 1)) 1 = 0 ≠ (Real.Gamma 1 / Real.Gamma (1 - 1 / 2)) * (1 - 0) ^ ((1 : ℝ) - 1 / 2 - 1)`.
- **Adjusted formulations**:
  - `riemannLiouvilleIntegral_sub_rpow_eq` (and `rlIntegral_sub_rpow_eq` in `Preliminaries.lean`): proves `riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ (β - 1)) τ = Real.Gamma β / Real.Gamma (β + α) * (τ - a) ^ (α + β - 1)` for `α > 0`, `β > 0`, and `a < τ`.
  - `caputoDeriv_sub_rpow_repaired` (and `caputoDeriv_sub_rpow_eq` in `Preliminaries.lean`): proves `caputoDeriv α a (fun t ↦ (t - a) ^ (β - 1)) τ = Real.Gamma β / Real.Gamma (β - α) * (τ - a) ^ (β - α - 1)` under `0 ≤ α`, `α < 1`, `1 < β`, and `a < τ`, alongside `caputoDeriv_sub_rpow_one_eq_zero` for `β = 1`.

---

### 2. Caputo Fractional L'Hôpital Rule (Lemma 2.11, `kassim.tex` lines 342–395)

#### Compiled source statement
Lemma 2.11 (Eq. (2.1)) assumes $0 < \alpha < 1$, $0 \le \eta < 1$, $x \in AC[0, \infty)$, and $\mathfrak{I}_0^{1 - \alpha} x' \in C_\eta^1[0, \infty)$, and concludes:
\[
  \lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} = \lim_{\tau \to \infty} \frac{{}^C \mathfrak{D}_0^\alpha x(\tau)}{\Gamma(1 + \alpha)}.
\]

#### Note
The stated hypotheses do not guarantee that either limit exists (nor that $\mathfrak{D}_0^\alpha x' \in L^1(0, \infty)$, which the proof invokes via Lemma 2.10 at Eq. (2.4)). Specifically, taking $\alpha = 1/2$, $\eta = 0$, and $x(\tau) = (\mathfrak{I}_{0^+}^{1/2} \sin)(\tau)$:
- For every $b > 0$, $x \in C^1([0, b]) \subseteq AC([0, b])$, and ${}^C \mathfrak{D}_{0^+}^{1/2} x = \sin \in C_0^1([0, b])$, so all stated assumptions hold.
- Moreover, $\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^{1/2}} = 0$ exists, whereas $({}^C \mathfrak{D}_{0^+}^{1/2} x)(\tau) = \sin \tau$ oscillates without a limit as $\tau \to \infty$ (and $\mathfrak{D}_{0^+}^{1/2} x' = \cos \notin L^1(0, \infty)$).

#### Counterexamples and adjusted formulation (`Papers/arxiv-2011.09562/Errata.lean`)
- **Counterexample**: `caputoLHopitalCounterexample` together with `contDiffOn_caputoLHopitalCounterexample`, `absolutelyContinuousOnInterval_caputoLHopitalCounterexample`, `caputoDeriv_caputoLHopitalCounterexample`, `memWeightedContDiffOn_caputoDeriv_counterexample`, `tendsto_caputoLHopitalCounterexample_div_rpow`, `not_exists_tendsto_caputoDeriv_counterexample`, and `not_integrableOn_riemannLiouvilleDeriv_deriv_counterexample`.
- **Formalization**: `caputo_lhopital_repaired` (and `tendsto_div_rpow_of_tendsto_caputoDeriv` in `Preliminaries.lean`) proves `Tendsto (fun τ ↦ x τ / τ ^ α) atTop (𝓝 (L / Real.Gamma (1 + α)))` under the explicit limit hypothesis `Tendsto (caputoDeriv α 0 x) atTop (𝓝 L)` (requiring only `∀ b > 0, MemWeightedContinuousOn η 0 b (caputoDeriv α 0 x)`, which is strictly weaker than $C_\eta^1[0, \infty)$ and avoids requiring $\mathfrak{D}_{0^+}^\alpha x' \in L^1(0, \infty)$). In Sections 4 and 5 (Theorem 4.1 and Theorem 5.2), this limit existence is proved prior to invoking Lemma 2.11.

---

### 3. Hölder–Beta Integral Inequality (Lemma 3.4, `kassim.tex` lines 481–495)

#### Compiled source statement
Lemma 3.4 (Eq. (3.9)) states that for $\upsilon, \lambda + 1 > 1/r$ with $r > 1$ and $g \in C([0, \infty); \mathbb{R}_+)$,
\[
  \int_0^\tau (\tau - s)^{\upsilon - 1} s^\lambda g(s)\,\mathrm{d}s \le C \tau^{\upsilon + \lambda - 1/r} \Bigl(\int_0^\tau g^r(s)\,\mathrm{d}s\Bigr)^{1/r}, \quad \tau > 0,
\]
with $C = K_{p(\upsilon - 1) + 1, p\lambda}$, where $K_{\alpha, \beta} = \frac{\Gamma(\beta + 1)\Gamma(\alpha)}{\Gamma(\alpha + \beta + 1)}$ and $\frac{1}{p} + \frac{1}{r} = 1$.

#### Note
Applying Hölder's inequality with exponents $(p, r)$ to the kernel $(\tau - s)^{\upsilon - 1} s^\lambda$ yields the $L^p$ norm of the kernel, which carries the outer exponent $1/p$, i.e., $C = K_{p(\upsilon - 1) + 1, p\lambda}^{1/p}$ rather than $K_{p(\upsilon - 1) + 1, p\lambda}$ (as the authors themselves write in Section 6, `kassim.tex` lines 917–918). At $(\upsilon, \lambda, r, p, g, \tau) = (2, 0, 2, 2, 1, 1)$, the left-hand side equals $\int_0^1 (1 - s)\,\mathrm{d}s = 1/2$, while $K_{3, 0} = \frac{\Gamma(1)\Gamma(3)}{\Gamma(4)} = 1/3 < 1/2$.

#### Counterexample and adjusted formulation (`Papers/arxiv-2011.09562/Errata.lean`)
- **Counterexample**: `holderBeta_counterexample` and `not_holderBeta_unpowered_constant`.
- **Formalization**: `holderBeta_repaired` (and `integral_sub_rpow_mul_rpow_mul_le` in `Inequalities.lean`) proves the inequality with the sharp constant `(Real.Gamma (p * lam + 1) * Real.Gamma (p * (υ - 1) + 1) / Real.Gamma (p * lam + p * (υ - 1) + 2)) ^ (1 / p)`.

---

### 4. Nonlinear Bihari-Type Power Inequality (Lemma 3.5, `kassim.tex` lines 497–518)

#### Compiled source statement
Lemma 3.5 (Eq. (3.10)) states that if $h, z \in C([0, \infty); \mathbb{R}_+)$, $\varphi_1, \varphi_2 \in C([0, \infty); \mathbb{R}_+)$ are nondecreasing and positive on $(0, \infty)$, and
\[
  z(\tau) \le K_1 + K_2 \Bigl(\int_0^\tau h^q(s) \varphi_1^q(z(s)) \varphi_2^q(z(s))\,\mathrm{d}s\Bigr)^{1/q}, \quad q > 1, \; \tau > 0, \; K_1, K_2 \ge 0,
\]
then
\[
  z(\tau) \le \Bigl[E^{-1}\Bigl(E(2^{q - 1} K_1) + 2^{q - 1} K_2 \int_0^\tau h^q(s)\,\mathrm{d}s\Bigr)\Bigr]^{1/q}, \quad \tau > 0,
\]
where $E(\xi) = \int_{\xi_0}^\xi \frac{\mathrm{d}s}{\varphi_1^q(s^{1/q})\varphi_2^q(s^{1/q})}$.

#### Discrepancies
1. **Missing $q$-th powers on $K_1$ and $K_2$**: Raising the hypothesis inequality to the $q$-th power via $(a + b)^q \le 2^{q - 1}(a^q + b^q)$ produces
   \[
     z(\tau)^q \le 2^{q - 1} K_1^q + 2^{q - 1} K_2^q \int_0^\tau h^q(s) \varphi_1^q(z(s)) \varphi_2^q(z(s))\,\mathrm{d}s.
   \]
   Consequently, both $K_1$ and $K_2$ must appear raised to the $q$-th power ($2^{q - 1} K_1^q$ and $2^{q - 1} K_2^q$) inside $E^{-1}(\cdots)$ rather than $2^{q - 1} K_1$ and $2^{q - 1} K_2$ (a typographical omission that does not affect Theorem 6.2, where $K_1$ and $K_2$ are constants). With $q = 2$, $\xi_0 = 1$, and $\varphi_1 = \varphi_2 = 1$ (so $E(x) = x - 1$):
   - Taking $K_1 = 3$, $K_2 = 0$, $h = 0$, and $z(\tau) = 3$ satisfies $z(\tau) \le 3 + 0$, whereas $\bigl[E^{-1}(E(2^{2 - 1} \cdot 3) + 0)\bigr]^{1/2} = \sqrt{6} < 3$.
   - Taking $K_1 = 1$, $K_2 = 4$, $h = 1$, and $z(\tau) = 1 + 4\sqrt{\tau}$ satisfies $z(\tau) \le 1 + 4 \bigl(\int_0^\tau 1^2\,\mathrm{d}s\bigr)^{1/2}$, whereas at $\tau = 1$, $z(1) = 5$ while $\bigl[E^{-1}(E(2^{2 - 1} \cdot 1) + 2^{2 - 1} \cdot 4 \int_0^1 1^2\,\mathrm{d}s)\bigr]^{1/2} = \sqrt{10} < 5$.
2. **Omitted positivity $K_1 > 0$ and range / non-explosion condition on $E$**: Unlike Theorem 6.2 (`kassim.tex` line 1015), Lemma 3.5 omits the divergence hypothesis $\int_{\xi_0}^\infty \frac{\mathrm{d}s}{\varphi_1^q(s^{1/q})\varphi_2^q(s^{1/q})} = \infty$ and allows $K_1 = 0$. At $K_1 = 0$ with $q = 2$ and $\varphi_1(r) = \varphi_2(r) = r^{1/2}$, $E(2^{q - 1} K_1^q) = E(0)$ integrates $s^{-1}$ over $[0, 1]$, which diverges; and for superlinear $\varphi_1(r) = \varphi_2(r) = \sqrt{1 + r^2}$ ($q = 2, \xi_0 = 1, K_1 = K_2 = 1, h \equiv 1$), $E(\xi) = \int_1^\xi (1 + s)^{-2}\,\mathrm{d}s < 1/2$ for all $\xi > 0$, whereas at $\tau = 1$ the shifted argument $E(2) + 2 = 13/6$ exits $E((0, \infty))$.

#### Counterexamples and adjusted formulations (`Papers/arxiv-2011.09562/Errata.lean`, `InequalityErrata.lean`)
- **Counterexamples**: `bihariRpow_K1_counterexample` and `bihariRpow_K2_counterexample` (`Errata.lean`), together with `bihariRpowProd_zero_K1_not_integrable` and `bihariRpowProd_superlinear_out_of_range` (`InequalityErrata.lean`).
- **Adjusted formulations**: `bihari_rpow_le_of_mem_image` and `bihari_rpow_le` (`Errata.lean`) and `bihari_rpow_prod_bound`, `bihari_rpow_prod_bound_of_tendsto` (`Inequalities.lean`) prove the bound with $2^{q - 1} K_1^q$ and $2^{q - 1} K_2^q$ under $0 < K_1$ and explicit range/divergence hypotheses on $E$.

---

### 5. Bihari Power-Weight Growth Inequality at $c_1 = c_2 = 0$ (Lemma 3.1, `kassim.tex` lines 420–448)

#### Compiled source statement
Lemma 3.1 (Eqs. (3.4)–(3.5)) states that for $g, z \in C([0, \infty); \mathbb{R}_+)$, $\varphi \in \Phi$, $c_1, c_2, c_3 \in \mathbb{R}$, and $\gamma \ge 0$, if
\[
  z(\tau) \le c_1 + c_2 \tau^\gamma + c_3 \tau^\gamma \int_0^\tau g(s)\varphi(z(s))\,\mathrm{d}s, \quad \tau \ge 0,
\]
then $z(\tau) \le E^{-1}\bigl(E(|c_1| + |c_2|) + |c_3| \int_0^\tau g(s)\,\mathrm{d}s\bigr)$ for $0 \le \tau < 1$ (and the scaled bound for $\tau \ge 1$), where $E(\xi) = \int_{\xi_0}^\xi \frac{\mathrm{d}s}{\varphi(s)}$ ($\xi_0 > 0$).

#### Note
When $c_1 = c_2 = 0$, $E(|c_1| + |c_2|) = E(0) = \int_{\xi_0}^0 \frac{\mathrm{d}s}{\varphi(s)}$:
- For $\varphi(s) = s \in \Phi$, $1 / \varphi(s) = s^{-1}$ is not integrable on $(0, 1)$, giving a counterexample to $C = E(|c_1| + |c_2|) + |c_3| \int_0^1 g(s)\,\mathrm{d}s < \infty$ (`kassim.tex` line 441).
- Even when $1 / \varphi$ is integrable near $0^+$, taking $\varphi(s) = 2\sqrt{s} \in \Phi$, $\xi_0 = 1$, $c_1 = c_2 = 0$, $c_3 = 1$, $\gamma = 0$, $g \equiv 1$, and $z(\tau) = \tau^2$ satisfies every literal hypothesis of Lemma 3.1, yet $E(0) = -1 \notin E((0, \infty)) = (-1, \infty)$ and $z(\tau) = \tau^2 > 0$ on $(0, 1)$.

#### Counterexamples and adjusted formulation (`Papers/arxiv-2011.09562/InequalityErrata.lean`, `Inequalities.lean`)
- **Counterexamples**: `bihariRpowGrowth_zero_init_not_integrable` and `bihariRpowGrowth_zero_init_peano_counterexample` (`InequalityErrata.lean`).
- **Formalization**: `bihari_rpow_growth_bound_le_one` and `bihari_rpow_growth_bound` (`Inequalities.lean`) include the positivity guard `0 < |c₁| + |c₂|` (discharged unconditionally in Theorem 4.1 via $|b_1| + 1 > 0$).

## Source & Attribution

- **Title**: *Convergence of solutions of fractional differential equations to power-type functions*
- **Author(s)**: Mohammed Dahan Kassim, Nasser Eddine Tatar
- **Copyright**: `© 2020 Texas State University.` (as stated in `kassim.tex`)
- **Source**: https://arxiv.org/abs/2011.09562 (`arXiv:2011.09562v1`); *Electronic Journal of Differential Equations*, Vol. 2020 (2020), No. 111, pp. 1–14
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage (`arXiv:2011.09562v1`, `kassim.tex`, compiled lines 1–1223)**:
  - **Main Theorems & Examples**: Theorem 4.1, Example 4.2, Theorem 5.2, Theorem 6.2, and Example 6.3 are formalized in full on canonical Riemann–Liouville/Caputo fractional calculus, weighted continuous spaces, absolutely continuous functions, and Bihari–Osgood comparison primitives.
  - **Explicit Guards, Conventions & Discrepancy Repairs**:
    - **Compiled-source discrepancies & boundary guards (Sections 2–3)**: Statement discrepancies (Lemma 2.5, Lemma 2.11, Lemma 3.4, and Lemma 3.5) and Section 3 boundary/non-explosion guards (Lemma 3.1 at $c_1 = c_2 = 0$ and Lemma 3.5 at $K_1 = 0$ / superlinear $\varphi_i$) have compiling counterexamples on canonical carriers satisfying all standing assumptions and sharp amended theorems in `Papers/arxiv-2011.09562/Errata.lean` and `Papers/arxiv-2011.09562/InequalityErrata.lean` (see `## Formalization Notes`).
    - **Totalized `0^+` boundary & empty-interval integral values**: Because Lean's Bochner integral over `(0, 0)` vanishes (`riemannLiouvilleIntegral 0 = 0`, `caputoDeriv α 0 x 0 = 0`, and `caputoDerivOrder n n = 0`), integer orders $\alpha = n$ are excluded in Lemma 2.7 (`rlIntegral_rlDerivOrder_of_memWeightedContDiffOn`) and Lemma 2.8 (`rlIntegral_caputoDerivOrder_of_acOrder`, `_of_contDiffOn`), and `β = α` is excluded in Lemma 2.9 (`caputoDeriv_lower_order_ae_of_ac` and pointwise variants). In Sections 4–5 (`MemWeightedCaputoSpace`, `IsNonFractionalCaputoIVP`, `IsFractionalCaputoIVP`), the right-hand limit $\lim_{\tau \to 0^+} ({}^C \mathfrak{D}_{0^+}^\alpha x)(\tau) = b_2$ is encoded via `Function.update (caputoDeriv α 0 x) 0 b₂`, while Section 6 (`MemCaputoContinuousHalfLine`) requires `∃ c₀ : ℝ, ContinuousOn (Function.update (caputoDeriv α 0 x) 0 c₀) (Ici 0)` (verified by `memCaputoContinuousHalfLine_rpow` with $c_0 = \Gamma(\alpha + 1) \ne 0$) and handles $0 \le \beta < \alpha < 1$ via `caputoDerivUnitOrder β 0 x` (so ${}^C \mathfrak{D}_{0^+}^0 x = x$ at $\beta = 0$).
    - **Section 3 function-class & inequality guards**: `InClassM` includes Carathéodory measurability `∀ r ≥ 0, AEStronglyMeasurable (fun τ ↦ F τ r) (volume.restrict (Ioi 0))` so Bochner compositions are measurable; `InClassPhi` is stated on `[0, ∞)` (`ContinuousOn`/`MonotoneOn` on `Ici 0`, strictly positive on `(0, ∞)`); `bihari_rpow_growth_bound` (Lemma 3.1) assumes `0 < |c₁| + |c₂|`; `gronwall_classM_bound` and `gronwall_classM_bound_nonneg` (Lemma 3.2) assume local interval integrability of `F₁ s c₃` and `F₂ s c₄` on `[0, T]`; and `bihari_rpow_prod_bound` / `bihari_rpow_prod_bound_of_tendsto` (Lemma 3.5) assume `0 < K₁` alongside `0 ≤ K₂` and range membership / divergence of $E$.
    - **Section 5 envelope & theorem guards**: `fractionalCaputoIVP_max_le` (Lemma 5.1) assumes local interval integrability of `F₁ s |b₁|` and `F₂ s |b₁|` on `[0, T]` and uses the sharp `s ^ β` integrand from the proof (Eqs. (5.6)–(5.8)), while `fractionalCaputoIVP_max_le_rpow_top` proves the literal Eq. (5.3) bound with `τ ^ β`. `tendsto_div_rpow_of_fractionalCaputoIVP` and `tendsto_div_rpow_of_fractionalCaputoIVP_lipWeight` (Theorem 5.2) expose Lipschitz weights explicitly via `InClassMWith` or canonically via `InClassM.lipWeight` (note `CondC3` is formalized, while `IsFractionalCaputoIVP` directly assumes $C_{1-\alpha}^1$ regularity of the extended $\alpha$-Caputo derivative).
    - **Section 6 Example 6.3**: `exscSource` satisfies `(C6)` (`condC6_exscSource`) for $q > 3$, $\lambda > 0$, but blows up like $\tau^{1/q - 2/3}$ at $0^+$ and therefore fails `(C5)` on positive constant inputs; `bounded_exsc3` applies `bounded_of_boundedCaputoIVP_without_C5`, which establishes measurability directly from `IsBoundedCaputoIVP`.
    - **Joint non-vacuity**: `exists_nonTrivial_nonFractionalCaputoIVP_solution`, `exists_nonTrivial_fractionalCaputoIVP_solution`, and `exists_nonTrivial_boundedCaputoIVP_solution` exhibit explicit non-constant solutions satisfying all respective theorem hypotheses.

## Module Overview & Source Correspondence

| Module | Contents & Main Declarations | Source Labels (`kassim.tex`) |
|:--- |:--- |:--- |
| `PaperLib/Analysis/SpecialFunctions/HilferFractional/CaputoAsymptotics.lean` | General Riemann–Liouville semigroup law for interval-integrable functions, Caputo right-inverse on `AC[a, b]`, $C_{1 - \alpha}^1$ regularity bootstrap, large-time scaling limit, Caputo L'Hôpital rule, and Bihari inverse API (`ODE.bihariInv`). | Textbook background (Lemmas 2.6, 2.8, 2.9, 2.10, 2.11) |
| `Papers/arxiv-2011.09562/Preliminaries.lean` | Weighted spaces (`MemWeightedSpace`, `MemWeightedContinuousHalfLine`, `MemWeightedContDiffHalfLine`, `LocallyAbsCont`), `caputoDerivUnitOrder`, repaired first-order and higher-order power rules (`rlIntegral_sub_rpow_eq`, `caputoDeriv_sub_rpow_eq`, `caputoDerivOrder_sub_rpow_eq`), arbitrary-$C_\eta^n$/$C^n$/$AC^n$ inverse identities (`rlIntegral_rlDerivOrder_of_memWeightedContDiffOn`, `rlIntegral_caputoDerivOrder_of_acOrder`, `_of_contDiffOn`), pointwise and a.e.-$AC$ lower-order Caputo representations (`caputoDeriv_lower_order_ae_of_ac`), and repaired Caputo L'Hôpital rule (`tendsto_div_rpow_of_tendsto_caputoDeriv`). | Section 2 (Definitions 2.1–2.4, Lemmas 2.5–2.11) |
| `Papers/arxiv-2011.09562/Inequalities.lean` | Classes `InClassHk`, `InClassM`, `InClassPhi`, Bihari power growth bounds (`bihari_rpow_growth_bound`), variable-rate Grönwall bound (`gronwall_classM_bound`), Hölder–Beta integral inequality (`integral_sub_rpow_mul_rpow_mul_le`), and Bihari product bounds (`bihari_rpow_prod_bound_of_tendsto`). | Section 3 (Eqs. (3.1)–(3.3), Lemmas 3.1–3.5) |
| `Papers/arxiv-2011.09562/Errata.lean` | Standing-assumption counterexamples and adjusted formulations for the four Section 2–3 discrepancies. | Lemmas 2.5, 2.11, 3.4, 3.5 |
| `Papers/arxiv-2011.09562/InequalityErrata.lean` | Standing-assumption counterexamples for Section 3 zero-initial-value and superlinear range/divergence boundary guards (`c₁ = c₂ = 0`, `K₁ = 0`, and non-divergent Bihari primitive $E$). | Lemmas 3.1, 3.5 |
| `Papers/arxiv-2011.09562/NonFractionalSource.lean` | Space `MemWeightedCaputoSpace`, IVP `IsNonFractionalCaputoIVP`, Volterra equivalence (`isNonFractionalCaputoIVP_volterra_eq`), `CondC1`, `CondC2`, convergence theorem (`tendsto_div_rpow_of_nonFractionalCaputoIVP`), `nonFractionalPowerSource` example, and witness. | Section 4 (Eqs. (4.1)–(4.5), Theorem 4.1, Example 4.2) |
| `Papers/arxiv-2011.09562/FractionalSource.lean` | IVP `IsFractionalCaputoIVP`, Volterra representations, `CondC3`, `CondC4`, `InClassMWith`, envelope bounds (`fractionalCaputoIVP_max_le`, `fractionalCaputoIVP_max_le_rpow_top`), convergence theorems (`tendsto_div_rpow_of_fractionalCaputoIVP`, `_lipWeight`), and non-vacuity witness. | Section 5 (Eqs. (1.1), (5.1)–(5.14), Lemma 5.1, Theorem 5.2) |
| `Papers/arxiv-2011.09562/Boundedness.lean` | Space `MemCaputoContinuousHalfLine` (plus `memCaputoContinuousHalfLine_rpow`), IVP `IsBoundedCaputoIVP` ($0 \le \beta < \alpha < 1$), `CondC5`, `CondC6`, `K_beta`, `boundedEnvelopeConst`, `boundedEnvelope`, envelope lemma (`boundedCaputoIVP_envelope`), and global boundedness (`bounded_of_boundedCaputoIVP`, `_without_C5`). | Section 6 (Eqs. (1.2), (6.1)–(6.11), Lemma 6.1, Theorem 6.2) |
| `Papers/arxiv-2011.09562/PowerCosineExample.lean` | Sublinear power-cosine nonlinearity `exscSource`, `(C6)` verification `condC6_exscSource`, boundedness theorem `bounded_exsc3`, and Section 6 non-vacuity witness `exists_nonTrivial_boundedCaputoIVP_solution`. | Section 6 (Example 6.3, Eq. (6.12)) |
| `Papers/arxiv-2011.09562.lean` | Root paper module exporting all formalized paper modules. | `arXiv:2011.09562v1` |
