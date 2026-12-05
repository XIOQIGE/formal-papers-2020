# Formalization of *Fibonacci along even powers is (almost) realizable* (`arXiv:2011.13068v1`)

## Formalization Notes

Source formalized: Patrick Moss and Tom Ward, *"Fibonacci along even powers is (almost) realizable"*, `arXiv:2011.13068v1` (https://arxiv.org/abs/2011.13068; published in *Fibonacci Quarterly* 60, No. 1, 40–47, 2022).

The main theorems and corollaries of `arXiv:2011.13068v1` hold as stated. During formalization we recorded two minor statement discrepancies in auxiliary/introductory claims, each paired with a compiling counterexample on the paper's genuine carriers and a sharp amended statement.

### 1. Section 2, Equation (4) (`main.tex` lines 293–304): Case $p = 5$ in $\ell(p) \mid p^2 - 1$

- **Compiled source (`arXiv:2011.13068v1`, Section 2, lines 287–304)**: Under the section standing assumption that $p$ is a prime, Equation (4) states
  $$\ell(p) \mid p^2 - 1$$
  for any prime $p$. The accompanying argument checks $p = 2$ ($\ell(2) = 3$) and partitions odd primes into $p \equiv \pm 1 \pmod{10}$ and $p \equiv \pm 3 \pmod{10}$, omitting the odd prime $p = 5$.
- **Note**: At $p = 5$, the Fibonacci sequence modulo $5$ has minimal period $\ell(5) = 20$, whereas $5^2 - 1 = 24$, and $20 \nmid 24$.
- **Counterexample in Lean**: `Nat.not_pisanoPeriod_five_dvd_sq_sub_one` (and `Nat.pisanoPeriod_five`) in `Papers/arxiv-2011.13068/PisanoPeriod.lean`.
- **Amended statement & downstream impact**: For every prime $p \ne 5$, $\ell(p) \mid p^2 - 1$ (`Nat.pisanoPeriod_prime_dvd_sq_sub_one`). Notably, the downstream prime-power divisibility in Equation (6) (`main.tex` line 341), $\ell(p^n) \mid p^n(p^2 - 1)$ for all $n \ge 1$, remains valid without restriction for every prime $p$ — including $p = 5$ — because $\ell(5^n) = 4 \cdot 5^n$ (`Nat.pisanoPeriod_five_pow`) divides $24 \cdot 5^n = 5^n(5^2 - 1)$ (`Nat.pisanoPeriod_prime_pow_dvd`). Consequently, Lemma 5, Lemma 7, Theorem 2, and Corollary 3 are unaffected.

### 2. Section 1, Introductory Summary of Puri–Ward (`main.tex` lines 120–126): Sign Condition $a \ge 0$

- **Compiled source (`arXiv:2011.13068v1`, Section 1, lines 120–126)**: Summarizing Puri and Ward (*Fibonacci Quart.* 39 (2001), no. 5, 398–402), the introduction writes that if $(U_n)$ is an integer sequence satisfying $U_{n + 2} = U_{n + 1} + U_n$ for all $n \ge 1$ with $U_1 = a$ and $U_2 = b$, then $(U_n)$ is realizable if and only if $b = 3 a$ ("meaning that $(U_n)$ is an integer multiple of the Lucas sequence $(L_n)$").
- **Note**: In Puri and Ward (2001), sequences of periodic-point counts are taken to be non-negative; when $a, b$ range over all integers $\mathbb{Z}$, a negative multiple such as $(a, b) = (-1, -3)$ gives $U_n = -L_n$, which satisfies $b = 3 a$ and the Dold congruences but has $U_1 = -1 < 0$, violating non-negativity of fixed-point counts ($\mathrm{Fix}_1(T) \ge 0$, equivalently $(\mu * U)_1 \ge 0$).
- **Counterexample in Lean**: `Dynamics.not_isRealizable_fibRecSeq_neg_one_neg_three` in `Papers/arxiv-2011.13068/Realizability.lean`.
- **Formalized statement**: Over all $a, b \in \mathbb{Z}$, the linear relation $b = 3 a$ characterizes the Dold congruence (`Dynamics.isDoldCongruent_fibRecSeq_iff`), while dynamical realizability holds if and only if $b = 3 a$ and $a \ge 0$ (`Dynamics.isRealizable_fibRecSeq_iff`, i.e., non-negative integer multiples of $(L_n)$).

## Source & Attribution

- **Title**: *Fibonacci along even powers is (almost) realizable*
- **Authors**: Patrick Moss and Tom Ward
- **Copyright**: Copyright © 2020 Patrick Moss and Tom Ward (retained under the source license)
- **Source**: [https://arxiv.org/abs/2011.13068](https://arxiv.org/abs/2011.13068), formalized from `arXiv:2011.13068v1` (submitted 2020-11-26; published in *Fibonacci Quarterly*, 60, No. 1, 40–47, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2011.13068.lean` and `Papers/arxiv-2011.13068/` together with `README.md` constitute an AI-generated formalization adapted from the `arXiv:2011.13068v1` preprint, translating its mathematical definitions, lemmas, theorems, corollaries, remarks, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with Patrick Moss, Tom Ward, or any publisher is implied.

## Mathematical Scope

This directory provides a formalization in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2011.13068v1`, with zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses:

1. **Dynamical realizability, time-changes, and Fibonacci–Lucas obstructions (Section 1 & cited prerequisites)**:
   - Formalizes dynamical realizability (`Dynamics.IsRealizable`) of an integer sequence $(U_n)_{n \ge 1}$ as the finite periodic-point counts $\#\{x \in X \mid T^n(x) = x\} = U_n$ of a self-map $T \colon X \to X$, proves universe independence (`Dynamics.isRealizable_iff_exists`), and proves the Dold–Puri–Ward characterization (`Dynamics.isRealizable_iff_isDoldCongruent_and_nonneg`) via Möbius inversion ($n \mid (\mu * U)_n$ and $(\mu * U)_n \ge 0$ for all $n \ge 1$).
   - Realizes the Lucas sequence $(L_n) = (1, 3, 4, \dots)$ via the two-sided golden-mean topological Markov shift (`Dynamics.ncard_fixedPoints_goldenMeanShift`, `Dynamics.isRealizable_lucas`), deduces $L_p \equiv 1 \pmod{p}$ (`Nat.lucas_prime_modEq_one`), and proves the Puri–Ward uniqueness theorem characterizing Fibonacci-recurrence sequences satisfying the Dold congruence (`Dynamics.isDoldCongruent_fibRecSeq_iff`) and dynamical realizability (`Dynamics.isRealizable_fibRecSeq_iff`).
   - Proves Lemma 1 (`Dynamics.infinite_primes_dvd_den_doldExponent_fib`), showing that infinitely many primes divide denominators of $\frac{1}{n} \sum_{d \mid n} \mu(n / d) F_d$.
   - Proves the Jaidee–Moss–Ward monomial time-change theorem (`Dynamics.IsRealizable.comp_pow`, showing $U_n \mapsto U_{n^k}$ preserves realizability for every $k \ge 1$) and Puri's growth-rate sign criterion (`Dynamics.moebius_sum_nonneg_of_growth`).
2. **Pisano periods and Wall's prime-power theory (Section 2)**:
   - Defines the Pisano period $\ell(m)$ (`Nat.pisanoPeriod`) and proves Wall's prime divisibility theorems for $p \equiv \pm 1 \pmod{10}$ (`Nat.pisanoPeriod_dvd_sub_one_of_mod_ten`) and $p \equiv \pm 3 \pmod{10}$ (`Nat.pisanoPeriod_dvd_two_mul_add_one_of_mod_ten`) together with Wall's prime-power lifting theorems (`Nat.pisanoPeriod_prime_pow_of_isGreatest`, `Nat.pisanoPeriod_prime_pow_of_ne`).
   - Establishes $\ell(p) \mid p^2 - 1$ for primes $p \ne 5$ (`Nat.pisanoPeriod_prime_dvd_sq_sub_one`; see `## Formalization Notes` for $p = 5$), Lemma 4 (`Nat.exists_pisanoPeriod_prime_pow_eq`), the unconditional prime-power divisibility $\ell(p^n) \mid p^n(p^2 - 1)$ for all primes $p$ (`Nat.pisanoPeriod_prime_pow_dvd`), and Lemma 5 (`Nat.fib_prime_pow_two_mul_add_modEq`).
3. **Fibonacci along squares and powers (Section 3, Theorem 2, and Corollary 3)**:
   - Proves Desmond's congruence $F_{n p} \equiv F_n F_p \pmod{p}$ (`Nat.fib_mul_prime_modEq`, Lemma 6) and Lemma 7 (`Nat.five_mul_fib_mul_prime_even_pow_modEq`: $5 F_{n p^{2 k}} \equiv 5 F_{n p^{2(k - 1)}} \pmod{p^k}$ for $k \ge 1$).
   - Proves Theorem 2 (`Dynamics.not_isRealizable_fib_sq_and_isRealizable_five_mul_fib_sq`): $(F_{n^2})$ is not realizable, whereas $(5 F_{n^2})$ is realizable.
   - Proves Corollary 3 (`Dynamics.infinite_primes_dvd_den_doldExponent_fib_pow_of_odd` and `Dynamics.not_isRealizable_fib_pow_and_isRealizable_five_mul_fib_pow_of_even`): for odd $j$, infinitely many primes divide denominators of $\frac{1}{n} \sum_{d \mid n} \mu(n / d) F_{d^j}$; for positive even $j$, $(F_{n^j})$ is not realizable while $(5 F_{n^j})$ is realizable.
4. **General Lucas sequences and unconditional proof of the Section 4 Conjecture (Section 4, Remark (2))**:
   - Formalizes the rational generating functions in $\mathbb{Z}[\![X]\!]$ for $U_n(P, Q)$ (`mul_mk_lucasSeqInt`) and the companion sequence $V_n(P, Q)$ (`lucasCompanionInt`, `mul_mk_lucasCompanionInt`), proves that $(V_n(P, Q))$ satisfies the Dold congruences for all $P, Q \in \mathbb{Z}$ (`Dynamics.isDoldCongruent_lucasCompanionInt`), and proves that $(U_n(P, Q))$ satisfies the Dold congruences if and only if $P^2 - 4 Q = 1$ (`Dynamics.isDoldCongruent_lucasSeqInt_iff`, `Dynamics.isDoldCongruent_lucasSeqInt_odd_param`).
   - Proves unconditionally under standard Lean axioms the paper's concluding Conjecture (`Dynamics.isDoldCongruent_disc_mul_lucasSeqInt_sq`): for all $P, Q \in \mathbb{Z}$, the discriminant-scaled square-sampled Lucas sequence $((P^2 - 4 Q) U_{n^2}(P, Q))_{n \ge 1}$ satisfies the Dold condition. (Remark (1)'s passing narrative mention of Windsor's smooth $2$-torus realization theorem is expository commentary rather than a numbered result of the paper and is outside scope.)

Following the paper's convention $\mathbb{N} = \{1, 2, 3, \dots\}$ (`main.tex` line 115) and Section 3's standing assumption $k \ge 1$ (`main.tex` line 409), positive-exponent bounds such as `1 ≤ k` in Lemma 7 and `1 ≤ j` in the even-power branch of Corollary 3 are written explicitly over Lean's `0`-indexed `ℕ`. Statement discrepancies in auxiliary claims are documented in `## Formalization Notes`.

## Module Layout

| File | Paper Coverage |
|:--- |:--- |
| [`Papers/arxiv-2011.13068.lean`](Papers/arxiv_2011_13068/) | Top-level umbrella re-exporting all modules |
| [`Papers/arxiv-2011.13068/Realizability.lean`](Papers/arxiv_2011_13068/Realizability.lean) | Section 1 (`IsRealizable`, Dold–Puri–Ward theorem, golden-mean shift & Lucas sequence, Puri–Ward uniqueness, Lemma 1), Jaidee–Moss–Ward monomial time-changes, Equation (9), and Lemma 8 |
| [`Papers/arxiv-2011.13068/PisanoPeriod.lean`](Papers/arxiv_2011_13068/PisanoPeriod.lean) | Section 2 (Pisano period $\ell(m)$, Wall's prime & prime-power theorems, $p = 5$ counterexample and $p \ne 5$ prime-square divisibility, Lemma 4, $\ell(p^n) \mid p^n(p^2 - 1)$, Lemma 5, dyadic shift congruence) |
| [`Papers/arxiv-2011.13068/EvenPowers.lean`](Papers/arxiv_2011_13068/EvenPowers.lean) | Section 3 (Desmond's Lemma 6, prime-square and Lemma 7 prime-power congruences, Theorem 2, and Corollary 3) |
| [`Papers/arxiv-2011.13068/LucasGeneralization.lean`](Papers/arxiv_2011_13068/LucasGeneralization.lean) | Section 4 Remark (2) ($U_n(P, Q)$ and $V_n(P, Q)$ generating series, universal Dold congruence for $V_n(P, Q)$, discriminant characterization for $U_n(P, Q)$) and unconditional proof of the concluding Conjecture |
| `## Formalization Notes` | Statement discrepancies in `arXiv:2011.13068v1` with Lean counterexamples and sharp amended theorems |
