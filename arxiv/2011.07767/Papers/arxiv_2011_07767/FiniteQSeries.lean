module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.HypergeomTransform

/-!
# Preliminary $q$-Series Identities: $q$-Binomial, Euler, van Hamme, Heine II, and Durfee Sum

This module establishes the finite and classical $q$-series identities from Section 3 of
`arXiv:2011.07767` (together with the shifted finite Durfee identity needed downstream) under
standard Lean axioms:

- **Classical $q$-binomial and Euler expansions**:
  Restates Cauchy's $q$-binomial theorem `qBinomial_tsum` (`(3.1)`) and Euler's alternating
  $q$-exponential identity `euler_qPochhammerInf_alt` (`(3.2)`).
- **van Hamme's finite Kluyver analogue**:
  Proves `vanHamme_finite_sum` (`(3.3)`) over any field by induction on $n$ via $q$-Pascal's
  recurrence and Cauchy's finite $q$-binomial evaluation at $z = 1$.
- **Heine's second ${}_2\phi_1$ transformation**:
  Exports `heine_second_identity` (`(3.4)`) from
  `PaperLib.Analysis.QCalculus.HypergeomTransform`.
- **Shifted finite Durfee identity**:
  Proves `shifted_finite_durfee_sum` by $q$-Pascal induction and specializes $c = 0$ to obtain
  Andrews's finite Durfee-square identity `andrews_finite_durfee_sum` (`(3.6)`), together with the
  shared nonvanishing lemma `qPochhammer_self_ne_zero`.

## Main declarations

- `Papers.«arxiv-2011.07767».qBinomial_tsum`
- `Papers.«arxiv-2011.07767».euler_qPochhammerInf_alt`
- `Papers.«arxiv-2011.07767».vanHamme_finite_sum`
- `Papers.«arxiv-2011.07767».heine_second_identity`
- `Papers.«arxiv-2011.07767».shifted_finite_durfee_sum`
- `Papers.«arxiv-2011.07767».andrews_finite_durfee_sum`

## Source correspondence

Source file: `main.tex`:
- Section 3 (`L563–596`): eqs. `(3.1)`, `(3.2)`, `(3.3)`, `(3.4)`, and `(3.6)`.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Arithmetic and $q$-binomial helpers -/

/-- Triangular-number identity `n.choose 2 + n = n * (n + 1) / 2`. -/
theorem choose_two_add_self (n : ℕ) : n.choose 2 + n = n * (n + 1) / 2 := by
  rw [Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ m =>
    have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    have hmul : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
      refine Nat.eq_div_of_mul_eq_left (by norm_num) ?_
      rw [add_mul, Nat.div_mul_cancel heven]
      ring
    simpa [Nat.mul_comm] using hmul

/-- Square decomposition `2 * n.choose 2 + n = n ^ 2`. -/
theorem two_mul_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  rw [Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ m =>
    have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    have h1 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
      rw [Nat.mul_comm (m + 1) m, Nat.mul_div_cancel' heven, Nat.mul_comm]
    simp only [Nat.add_sub_cancel]
    rw [h1]
    ring

private lemma qBinom_mul_one_sub_pow {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q (n + 1) (k + 1) * (1 - q ^ (k + 1)) =
      QAnalogue.qBinom q n k * (1 - q ^ (n + 1)) :=
  calc QAnalogue.qBinom q (n + 1) (k + 1) * (1 - q ^ (k + 1))
      = QAnalogue.qBinom q (n + 1) (k + 1) * ((1 - q) * QAnalogue.qInt q (k + 1)) := by
          rw [QAnalogue.one_sub_mul_qInt]
    _ = (1 - q) * (QAnalogue.qBinom q (n + 1) (k + 1) * QAnalogue.qInt q (k + 1)) := by ring
    _ = (1 - q) * (QAnalogue.qInt q (n + 1) * QAnalogue.qBinom q n k) := by
          rw [QAnalogue.qBinom_succ_mul_qInt]
    _ = QAnalogue.qBinom q n k * ((1 - q) * QAnalogue.qInt q (n + 1)) := by ring
    _ = QAnalogue.qBinom q n k * (1 - q ^ (n + 1)) := by rw [QAnalogue.one_sub_mul_qInt]

/-- Nonvanishing of `(q ^ (c + 1); q)_m` when `q ^ k ≠ 1` for `1 ≤ k ≤ c + m`. -/
theorem qPochhammer_pow_ne_zero {K : Type*} [Field K] {q : K} {c m : ℕ}
    (hq : ∀ k ∈ Finset.Icc 1 (c + m), q ^ k ≠ 1) :
    TauCeti.qPochhammer (q ^ (c + 1)) q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j hj
  rw [← pow_add]
  exact hq (c + 1 + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Nonvanishing of `(q; q)_m` when `q ^ k ≠ 1` for `1 ≤ k ≤ m`. -/
theorem qPochhammer_self_ne_zero {K : Type*} [Field K] {q : K} {m : ℕ}
    (hq : ∀ k ∈ Finset.Icc 1 m, q ^ k ≠ 1) :
    TauCeti.qPochhammer q q m ≠ 0 := by
  simpa using qPochhammer_pow_ne_zero (c := 0) (m := m) (by simpa using hq)

/-! ### Classical $q$-binomial and Euler identities -/

/-- Cauchy's $q$-binomial theorem over a complete normed field: for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$,
$\sum_{n = 0}^\infty \frac{(a; q)_n}{(q; q)_n} z^n = \frac{(a z; q)_\infty}{(z; q)_\infty}$. -/
theorem qBinomial_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n) =
      TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q :=
  QCalculus.tsum_qBinomial a hq hz

/-- Euler's alternating $q$-exponential identity in shifted form: for $\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty \frac{(-a)^n q^{n(n + 1)/2}}{(q; q)_n} = (a q; q)_\infty$. -/
theorem euler_qPochhammerInf_alt {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-a) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n) =
      TauCeti.qPochhammerInf (a * q) q := by
  rw [← QCalculus.tsum_euler_qPochhammerInf hq (a * q)]
  refine tsum_congr fun n ↦ ?_
  congr 1
  rw [← choose_two_add_self n, pow_add, neg_eq_neg_one_mul a, mul_pow, mul_pow]
  ring

/-! ### van Hamme's finite analogue of Kluyver's identity -/

/-- van Hamme's finite $q$-harmonic identity over any field: whenever $q^k \ne 1$ for
$1 \le k \le n$,
$\sum_{r = 1}^n \frac{q^r}{1 - q^r} =
\sum_{r = 1}^n \genfrac{[}{]}{0pt}{}{n}{r}_q \frac{(-1)^{r - 1} q^{r(r + 1)/2}}{1 - q^r}$. -/
theorem vanHamme_finite_sum {K : Type*} [Field K] {q : K} {n : ℕ}
    (hq : ∀ k ∈ Finset.Icc 1 n, q ^ k ≠ 1) :
    (∑ r ∈ Finset.Icc 1 n, q ^ r / (1 - q ^ r)) =
      ∑ r ∈ Finset.Icc 1 n,
        QAnalogue.qBinom q n r *
          ((-1 : K) ^ (r - 1) * q ^ (r * (r + 1) / 2) / (1 - q ^ r)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hqm : ∀ k ∈ Finset.Icc 1 m, q ^ k ≠ 1 := fun k hk ↦
      hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hqm1 : 1 - q ^ (m + 1) ≠ 0 :=
      sub_ne_zero.mpr (hq (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm
    have hIcc_range : ∀ N (f : ℕ → K),
        (∑ r ∈ Finset.Icc 1 N, f r) = ∑ k ∈ Finset.range N, f (k + 1) := by
      intro N f
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    rw [hIcc_range (m + 1), hIcc_range (m + 1), Finset.sum_range_succ,
      ← hIcc_range m (fun r ↦ q ^ r / (1 - q ^ r)), ih hqm, hIcc_range m]
    have hsplit :
        (∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q (m + 1) (k + 1) *
              ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1)))) =
          (∑ k ∈ Finset.range (m + 1),
              QAnalogue.qBinom q m (k + 1) *
                ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1)))) +
            ∑ k ∈ Finset.range (m + 1),
              q ^ (m - k) * QAnalogue.qBinom q m k *
                ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [QAnalogue.qBinom_succ_succ']
      ring
    have hfirst :
        (∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom q m (k + 1) *
              ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1)))) =
          ∑ k ∈ Finset.range m,
            QAnalogue.qBinom q m (k + 1) *
              ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1))) := by
      rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
        zero_mul, add_zero]
    have hsecond :
        (∑ k ∈ Finset.range (m + 1),
            q ^ (m - k) * QAnalogue.qBinom q m k *
              ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1)))) =
          q ^ (m + 1) / (1 - q ^ (m + 1)) := by
      have hterm : ∀ k ∈ Finset.range (m + 1),
          q ^ (m - k) * QAnalogue.qBinom q m k *
            ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1))) =
            (q ^ (m + 1) / (1 - q ^ (m + 1))) *
              ((-1 : K) ^ k * q ^ ((k + 1).choose 2) *
                QAnalogue.qBinom q (m + 1) (k + 1)) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hqk1 : 1 - q ^ (k + 1) ≠ 0 :=
          sub_ne_zero.mpr (hq (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm
        have hexp : m - k + (k + 1) * (k + 2) / 2 = (m + 1) + (k + 1).choose 2 := by
          have hch : (k + 1).choose 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
            simpa [Nat.add_assoc] using choose_two_add_self (k + 1)
          omega
        have hqrel := qBinom_mul_one_sub_pow q m k
        rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff hqk1 hqm1]
        calc q ^ (m - k) * QAnalogue.qBinom q m k *
                ((-1 : K) ^ k * q ^ ((k + 1) * (k + 2) / 2)) * (1 - q ^ (m + 1))
            = q ^ (m - k + (k + 1) * (k + 2) / 2) * (-1 : K) ^ k *
                (QAnalogue.qBinom q m k * (1 - q ^ (m + 1))) := by rw [pow_add]; ring
          _ = q ^ ((m + 1) + (k + 1).choose 2) * (-1 : K) ^ k *
                (QAnalogue.qBinom q (m + 1) (k + 1) * (1 - q ^ (k + 1))) := by rw [hexp, hqrel]
          _ = q ^ (m + 1) *
                ((-1 : K) ^ k * q ^ ((k + 1).choose 2) * QAnalogue.qBinom q (m + 1) (k + 1)) *
                (1 - q ^ (k + 1)) := by rw [pow_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbin := QCalculus.qPochhammer_eq_sum_qBinom (1 : K) q (m + 1)
      rw [TauCeti.qPochhammer_one_left_succ, Finset.sum_range_succ'] at hbin
      simp only [pow_zero, QAnalogue.qBinom_zero_right, one_pow, mul_one,
        show Nat.choose 0 2 = 0 by decide] at hbin
      have hsum_one :
          (∑ k ∈ Finset.range (m + 1),
              (-1 : K) ^ k * q ^ ((k + 1).choose 2) * QAnalogue.qBinom q (m + 1) (k + 1)) = 1 := by
        have hneg :
            (∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ (k + 1) * q ^ ((k + 1).choose 2) *
                  QAnalogue.qBinom q (m + 1) (k + 1)) =
              -(∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ k * q ^ ((k + 1).choose 2) *
                  QAnalogue.qBinom q (m + 1) (k + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ]; ring
        rw [hneg] at hbin
        exact eq_of_sub_eq_zero (by linear_combination hbin)
      rw [hsum_one, mul_one]
    simp only [Nat.add_sub_cancel] at hsplit hfirst ⊢
    rw [hsplit, hfirst, hsecond]

/-! ### Heine's second ${}_2\phi_1$ transformation -/

/-- Heine's second ${}_2\phi_1$ transformation over any complete normed field: for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, $\lVert c / b \rVert < 1$, $b \ne 0$, $c \ne 0$,
and nonvanishing denominators $c q^k \ne 1$, $b z q^k \ne 1$,
${}_2\phi_1(a, b; c \mid q; z) =
\frac{(c/b; q)_\infty (b z; q)_\infty}{(c; q)_\infty (z; q)_\infty}
{}_2\phi_1(a b z / c, b; b z \mid q; c / b)$. -/
theorem heine_second_identity {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hcb : ‖c / b‖ < 1)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (hbz : ∀ k : ℕ, b * z * q ^ k ≠ 1) :
    QCalculus.phi21 a b c q z =
      (TauCeti.qPochhammerInf (c / b) q * TauCeti.qPochhammerInf (b * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        QCalculus.phi21 (a * b * z / c) b (b * z) q (c / b) :=
  QCalculus.phi21_heine_second a hq hz hcb hb0 hc0 hc hbz

/-! ### Shifted finite Durfee identity and Andrews's finite Durfee sum -/

/-- Shifted finite Durfee identity over any field: whenever $q^k \ne 1$ for $1 \le k \le N + c$,
$\sum_{m = 0}^N \genfrac{[}{]}{0pt}{}{N}{m}_q \frac{q^{m(m + c)}}{(q^{c + 1}; q)_m} =
(q^{c + 1}; q)_N^{-1}$. -/
theorem shifted_finite_durfee_sum {K : Type*} [Field K] {q : K} (N c : ℕ)
    (hq : ∀ k ∈ Finset.Icc 1 (N + c), q ^ k ≠ 1) :
    (∑ m ∈ Finset.range (N + 1),
      QAnalogue.qBinom q N m *
        (q ^ (m * (m + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q m)) =
      (TauCeti.qPochhammer (q ^ (c + 1)) q N)⁻¹ := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    have hqN : ∀ k ∈ Finset.Icc 1 (N + c), q ^ k ≠ 1 := fun k hk ↦
      hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
    have hqNc : ∀ k ∈ Finset.Icc 1 (N + (c + 1)), q ^ k ≠ 1 := fun k hk ↦
      hq k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
    rw [Finset.sum_range_succ']
    simp only [QAnalogue.qBinom_zero_right, zero_mul, pow_zero, TauCeti.qPochhammer_zero,
      div_one, mul_one]
    have hsplit :
        (∑ k ∈ Finset.range (N + 1),
            QAnalogue.qBinom q (N + 1) (k + 1) *
              (q ^ ((k + 1) * (k + 1 + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q (k + 1))) =
          (∑ k ∈ Finset.range (N + 1),
              QAnalogue.qBinom q N (k + 1) *
                (q ^ ((k + 1) * (k + 1 + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q (k + 1))) +
            ∑ k ∈ Finset.range (N + 1),
              q ^ (N - k) * QAnalogue.qBinom q N k *
                (q ^ ((k + 1) * (k + 1 + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [QAnalogue.qBinom_succ_succ']
      ring
    rw [hsplit]
    have hfirst :
        (∑ k ∈ Finset.range (N + 1),
            QAnalogue.qBinom q N (k + 1) *
              (q ^ ((k + 1) * (k + 1 + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q (k + 1))) + 1 =
          (TauCeti.qPochhammer (q ^ (c + 1)) q N)⁻¹ := by
      rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self N),
        zero_mul, add_zero, ← ih c hqN, Finset.sum_range_succ']
      simp
    have hsecond :
        (∑ k ∈ Finset.range (N + 1),
            q ^ (N - k) * QAnalogue.qBinom q N k *
              (q ^ ((k + 1) * (k + 1 + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q (k + 1))) =
          q ^ (N + c + 1) / (1 - q ^ (c + 1)) *
            (TauCeti.qPochhammer (q ^ (c + 1 + 1)) q N)⁻¹ := by
      rw [← ih (c + 1) hqNc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : N - k + (k + 1) * (k + 1 + c) = (N + c + 1) + k * (k + (c + 1)) := by
        have : (k + 1) * (k + 1 + c) = k * (k + (c + 1)) + k + (c + 1) := by ring
        omega
      rw [TauCeti.qPochhammer_succ_left, ← pow_succ]
      calc q ^ (N - k) * QAnalogue.qBinom q N k *
              (q ^ ((k + 1) * (k + 1 + c)) /
                ((1 - q ^ (c + 1)) * TauCeti.qPochhammer (q ^ (c + 1 + 1)) q k))
          = q ^ (N - k + (k + 1) * (k + 1 + c)) * QAnalogue.qBinom q N k /
              ((1 - q ^ (c + 1)) * TauCeti.qPochhammer (q ^ (c + 1 + 1)) q k) := by
            rw [pow_add]; ring
        _ = q ^ ((N + c + 1) + k * (k + (c + 1))) * QAnalogue.qBinom q N k /
              ((1 - q ^ (c + 1)) * TauCeti.qPochhammer (q ^ (c + 1 + 1)) q k) := by rw [hexp]
        _ = q ^ (N + c + 1) / (1 - q ^ (c + 1)) *
              (QAnalogue.qBinom q N k *
                (q ^ (k * (k + (c + 1))) / TauCeti.qPochhammer (q ^ (c + 1 + 1)) q k)) := by
            rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hcomb :
        (∑ k ∈ Finset.range (N + 1),
            QAnalogue.qBinom q N (k + 1) *
              (q ^ ((k + 1) * (k + 1 + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q (k + 1))) +
          (∑ k ∈ Finset.range (N + 1),
            q ^ (N - k) * QAnalogue.qBinom q N k *
              (q ^ ((k + 1) * (k + 1 + c)) / TauCeti.qPochhammer (q ^ (c + 1)) q (k + 1))) + 1 =
          (TauCeti.qPochhammer (q ^ (c + 1)) q N)⁻¹ +
            q ^ (N + c + 1) / (1 - q ^ (c + 1)) *
              (TauCeti.qPochhammer (q ^ (c + 1 + 1)) q N)⁻¹ := by
      rw [← hfirst, ← hsecond]; ring
    rw [hcomb]
    have hpoch1 : TauCeti.qPochhammer (q ^ (c + 1)) q (N + 1) =
        (1 - q ^ (c + 1)) * TauCeti.qPochhammer (q ^ (c + 1 + 1)) q N := by
      rw [TauCeti.qPochhammer_succ_left, ← pow_succ]
    have hpoch2 : TauCeti.qPochhammer (q ^ (c + 1)) q (N + 1) =
        TauCeti.qPochhammer (q ^ (c + 1)) q N * (1 - q ^ (N + c + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_add, show c + 1 + N = N + c + 1 by omega]
    have hne1 : 1 - q ^ (c + 1) ≠ 0 :=
      sub_ne_zero.mpr (hq (c + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm
    have hne2 : TauCeti.qPochhammer (q ^ (c + 1)) q N ≠ 0 :=
      qPochhammer_pow_ne_zero (by simpa [add_comm] using hqN)
    have hne3 : TauCeti.qPochhammer (q ^ (c + 1 + 1)) q N ≠ 0 :=
      qPochhammer_pow_ne_zero (by
        intro k hk
        exact hqNc k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩))
    have hne4 : 1 - q ^ (N + c + 1) ≠ 0 :=
      sub_ne_zero.mpr (hq (N + c + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm
    have hrel : (1 - q ^ (c + 1)) * TauCeti.qPochhammer (q ^ (c + 1 + 1)) q N =
        TauCeti.qPochhammer (q ^ (c + 1)) q N * (1 - q ^ (N + c + 1)) :=
      hpoch1.symm.trans hpoch2
    rw [hpoch2]
    calc (TauCeti.qPochhammer (q ^ (c + 1)) q N)⁻¹ +
            q ^ (N + c + 1) / (1 - q ^ (c + 1)) *
              (TauCeti.qPochhammer (q ^ (c + 1 + 1)) q N)⁻¹
        = (1 - q ^ (N + c + 1) + q ^ (N + c + 1)) /
            (TauCeti.qPochhammer (q ^ (c + 1)) q N * (1 - q ^ (N + c + 1))) := by
          field_simp [hne1, hne2, hne3, hne4]
          linear_combination -q ^ (N + c + 1) * hrel
      _ = (TauCeti.qPochhammer (q ^ (c + 1)) q N * (1 - q ^ (N + c + 1)))⁻¹ := by
          ring_nf

/-- Andrews's finite Durfee-square identity over any field: whenever $q^k \ne 1$ for
$1 \le k \le N$,
$(q; q)_N^{-1} = \sum_{n = 0}^N \genfrac{[}{]}{0pt}{}{N}{n}_q \frac{q^{n^2}}{(q; q)_n}$. -/
theorem andrews_finite_durfee_sum {K : Type*} [Field K] {q : K} {N : ℕ}
    (hq : ∀ k ∈ Finset.Icc 1 N, q ^ k ≠ 1) :
    (TauCeti.qPochhammer q q N)⁻¹ =
      ∑ n ∈ Finset.range (N + 1),
        QAnalogue.qBinom q N n * (q ^ (n ^ 2) / TauCeti.qPochhammer q q n) := by
  have h := shifted_finite_durfee_sum (q := q) N 0 (by simpa using hq)
  simpa [sq] using h.symm

end Papers.arxiv_2011_07767
