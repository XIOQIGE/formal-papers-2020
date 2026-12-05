module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, "A new approach to the Dyson
   rank conjectures", arXiv:2012.06676, https://arxiv.org/abs/2012.06676, DOI:
   https://doi.org/10.1007/s11139-021-00530-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.NumberTheory.QSeries.ThetaIdentities

/-!
# Core Definitions for Garvan's Hecke–Rogers Approach to Dyson's Rank Conjectures

This module defines the combinatorial partition rank statistics, analytic $q$-series and
Appell–Lerch / Hecke–Rogers functions, formal power series counterparts, and cyclotomic
roots of unity used throughout our formalization of Frank Garvan's paper
*"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`).

## Main definitions

* `dysonRank`: Dyson's rank of a partition (largest part minus number of parts).
* `rankCount`, `rankCountMod`: $N(m, n)$ and $N(m, t, n)$.
* `jTheta`, `Jba`, `Jb`: Jacobi theta product $j(z; q)$, $J_{b,a}$, and $J_b$.
* `rankGen`, `rankGenSeries`: two-variable Dyson rank generating function $R(z; q)$
  (analytic and as a formal power series in $\mathbb{C}\llbracket X \rrbracket$).
* `theta4`, `theta4PS`: Jacobi theta function
  $\theta_4(q) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2}$.
* `heckeF`, `appellM`, `heckeG`, `hmG`: Hickerson–Mortenson functions
  $f_{a,b,c}$, $m(x, q, z)$, $g_{a,b,c}$, and $g(x, q)$.
* `qPochPS`, `qPochInfPS`, `JbaPS`, `JbPS`, `Ustar`: formal power series
  counterparts and the Atkin sifting operator $U_{p,r}^*$.
* `zeta5`, `zeta7`: primitive $5$-th and $7$-th roots of unity $e^{2\pi i/5}$ and $e^{2\pi i/7}$.
* `powerSeries_eq_of_tsum_eq_on_ball`: analytic-to-formal power series transfer principle.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Combinatorial partition rank definitions -/

/-- Dyson's rank of an integer partition `p` of `n`: the largest part minus the number of parts
(with the convention that the empty partition of `0` has rank `0`). -/
def dysonRank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  ((p.parts.fold max 0 : ℕ) : ℤ) - (p.parts.card : ℤ)

theorem dysonRank_def {n : ℕ} (p : Nat.Partition n) :
    dysonRank p = ((p.parts.fold max 0 : ℕ) : ℤ) - (p.parts.card : ℤ) := by rfl

@[simp]
theorem dysonRank_zero (p : Nat.Partition 0) : dysonRank p = 0 := by
  simp [dysonRank_def, Nat.Partition.partition_zero_parts]

@[simp]
theorem dysonRank_one (p : Nat.Partition 1) : dysonRank p = 0 := by
  rw [dysonRank_def, Nat.Partition.partition_one_parts]
  decide

theorem dysonRank_le {n : ℕ} (p : Nat.Partition n) : dysonRank p ≤ n := by
  have hmax : p.parts.fold max 0 ≤ n := by
    have hfold : ∀ s : Multiset ℕ, (∀ a ∈ s, a ≤ n) → s.fold max 0 ≤ n := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.fold_cons_left]
        exact max_le (hs a (Multiset.mem_cons_self a s))
          (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    exact hfold p.parts fun a ha => Nat.Partition.le_of_mem_parts ha
  rw [dysonRank_def]
  omega

theorem neg_le_dysonRank {n : ℕ} (p : Nat.Partition n) : -(n : ℤ) ≤ dysonRank p := by
  have hcard : p.parts.card ≤ n := by
    have hsum : p.parts.card ≤ p.parts.sum := by
      have h1 : ∀ s : Multiset ℕ, (∀ a ∈ s, 1 ≤ a) → s.card ≤ s.sum := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.card_cons, Multiset.sum_cons]
          have ha := hs a (Multiset.mem_cons_self a s)
          have ih' := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
          omega
      exact h1 p.parts fun a ha => p.parts_pos ha
    simpa [p.parts_sum] using hsum
  rw [dysonRank_def]
  omega

/-- `rankCount m n` is $N(m, n)$, the number of partitions of `n` with Dyson rank `m`. -/
noncomputable def rankCount (m : ℤ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n => dysonRank p = m).card

theorem rankCount_def (m : ℤ) (n : ℕ) :
    rankCount m n =
      (Finset.univ.filter fun p : Nat.Partition n => dysonRank p = m).card := by rfl

theorem rankCount_eq_zero_of_lt_neg {m : ℤ} {n : ℕ} (h : m < -(n : ℤ)) :
    rankCount m n = 0 := by
  rw [rankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have := neg_le_dysonRank p
  omega

theorem rankCount_eq_zero_of_gt {m : ℤ} {n : ℕ} (h : (n : ℤ) < m) :
    rankCount m n = 0 := by
  rw [rankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have := dysonRank_le p
  omega

@[simp]
theorem rankCount_zero_zero : rankCount 0 0 = 1 := by
  rw [rankCount_def]
  have h : (Finset.univ.filter fun p : Nat.Partition 0 => dysonRank p = 0) = Finset.univ := by
    ext p; simp
  rw [h, Finset.card_univ, Fintype.card_unique]

theorem sum_rankCount_eq_card_partition (n : ℕ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), rankCount m n = Fintype.card (Nat.Partition n) := by
  simp_rw [rankCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨dysonRank p, ⟨neg_le_dysonRank p, dysonRank_le p⟩, rfl⟩
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

/-- `rankCountMod m t n` is $N(m, t, n)$, the number of partitions of `n` whose Dyson rank is
congruent to `m` modulo `t`. -/
noncomputable def rankCountMod (m : ℤ) (t n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n => dysonRank p ≡ m [ZMOD (t : ℤ)]).card

theorem rankCountMod_def (m : ℤ) (t n : ℕ) :
    rankCountMod m t n =
      (Finset.univ.filter fun p : Nat.Partition n =>
        dysonRank p ≡ m [ZMOD (t : ℤ)]).card := by rfl

theorem rankCountMod_eq_sum_rankCount (m : ℤ) (t n : ℕ) :
    rankCountMod m t n =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun k => k ≡ m [ZMOD (t : ℤ)]),
        rankCount k n := by
  simp_rw [rankCountMod_def, rankCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro hp
      exact ⟨dysonRank p, ⟨⟨neg_le_dysonRank p, dysonRank_le p⟩, hp⟩, rfl⟩
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      exact hk
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

theorem sum_rankCountMod_eq_card_partition {t : ℕ} (ht : 0 < t) (n : ℕ) :
    ∑ r ∈ Finset.range t, rankCountMod (r : ℤ) t n = Fintype.card (Nat.Partition n) := by
  simp_rw [rankCountMod_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have ht' : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht
    refine ⟨(dysonRank p % (t : ℤ)).toNat, ?_, ?_⟩
    · have hlt := Int.emod_lt_of_pos (dysonRank p) ht'
      have hnn := Int.emod_nonneg (dysonRank p) (ne_of_gt ht')
      omega
    · have hnn := Int.emod_nonneg (dysonRank p) (ne_of_gt ht')
      rw [Int.toNat_of_nonneg hnn]
      exact (Int.mod_modEq (dysonRank p) (t : ℤ)).symm
  · intro r₁ hr₁ r₂ hr₂ hne
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hmod : (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (t : ℤ)] := hp₁.symm.trans hp₂
    rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact hne (Int.ofNat.inj hmod)

/-! ### Section 2: Analytic $q$-series, theta functions, and Appell–Lerch functions -/

/-- Jacobi theta product $j(z; q) := (z; q)_\infty (z^{-1} q; q)_\infty (q; q)_\infty$
(Eq. `(eq:jacp)` of the source paper), defined via `TauCeti.qPochhammerInf` and `TauCeti.qTheta`. -/
noncomputable def jTheta (z q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q * TauCeti.qTheta q z

theorem jTheta_def (z q : ℂ) :
    jTheta z q = TauCeti.qPochhammerInf q q * TauCeti.qTheta q z := by rfl

/-- Product expansion $j(z; q) = (z; q)_\infty (q z^{-1}; q)_\infty (q; q)_\infty$ for `‖q‖ < 1`. -/
theorem jTheta_eq_prod {z q : ℂ} (hq : ‖q‖ < 1) :
    jTheta z q =
      TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q * z⁻¹) q *
        TauCeti.qPochhammerInf q q := by
  rw [jTheta_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq]
  ring

/-- Jacobi triple product identity (Eq. `(eq:jacp)`):
$j(z; q) = \sum_{n=-\infty}^\infty (-1)^n q^{n(n-1)/2} z^n$ for `‖q‖ < 1` and `z ≠ 0`. -/
theorem jTheta_eq_tsum {z q : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    jTheta z q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * z ^ n :=
  TauCeti.qPochhammerInf_mul_qTheta_eq_tsum hq hz

theorem jTheta_inv {z q : ℂ} (hz : z ≠ 0) : jTheta z⁻¹ q = -z⁻¹ * jTheta z q := by
  rw [jTheta_def, TauCeti.qTheta_inv_right q hz, jTheta_def]
  ring

theorem jTheta_mul_inv {z q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    jTheta (q * z⁻¹) q = jTheta z q := by
  rw [jTheta_def, TauCeti.qTheta_mul_inv_self hq hq0 hz, jTheta_def]

theorem jTheta_zpow_mul {z q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    jTheta (q ^ k * z) q =
      (-1 : ℂ) ^ k * q ^ (-(k * (k - 1) / 2)) * z ^ (-k) * jTheta z q := by
  rw [jTheta_def, TauCeti.qTheta_zpow_mul hq hq0 hz k, jTheta_def]
  ring

theorem jTheta_zpow_eq_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ) :
    jTheta (q ^ k) q = 0 := by
  rw [jTheta_def, TauCeti.qTheta_zpow_eq_zero hq hq0 k, mul_zero]

theorem jTheta_ne_zero {z q : ℂ} (hq : ‖q‖ < 1) (hz : ∀ k : ℤ, z ≠ q ^ k) :
    jTheta z q ≠ 0 := by
  rw [jTheta_def]
  exact mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (TauCeti.qTheta_ne_zero hq hz)

/-- Shorthand $J_{b,a} := j(q^a; q^b)$ (Eq. `(eq:Jba)`). -/
noncomputable def Jba (b : ℕ) (a : ℤ) (q : ℂ) : ℂ :=
  jTheta (q ^ a) (q ^ b)

theorem Jba_def (b : ℕ) (a : ℤ) (q : ℂ) : Jba b a q = jTheta (q ^ a) (q ^ b) := by rfl

/-- Shorthand $J_b := (q^b; q^b)_\infty$ (Eq. `(eq:Jba)`). -/
noncomputable def Jb (b : ℕ) (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (q ^ b) (q ^ b)

theorem Jb_def (b : ℕ) (q : ℂ) : Jb b q = TauCeti.qPochhammerInf (q ^ b) (q ^ b) := by rfl

/-- Analytic two-variable Dyson rank generating function
$R(z; q) = \sum_{n=0}^\infty \frac{q^{n^2}}{(zq; q)_n (z^{-1} q; q)_n}$ (Eq. `(eq:NRid)`). -/
noncomputable def rankGen (z q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n)

theorem rankGen_def (z q : ℂ) :
    rankGen z q =
      ∑' n : ℕ,
        q ^ (n ^ 2) /
          (TauCeti.qPochhammer (z * q) q n * TauCeti.qPochhammer (z⁻¹ * q) q n) := by rfl

/-- Jacobi theta function $\theta_4(q) = \sum_{n=-\infty}^\infty (-1)^n q^{n^2}$
(Eq. `(eq:5diss3)`). -/
noncomputable def theta4 (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)

theorem theta4_def (q : ℂ) : theta4 q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2) := by rfl

/-- Sign function $\mathrm{sg}(r) = 1$ for $r \ge 0$ and $-1$ for $r < 0$ (main.tex:417). -/
def sgInt (r : ℤ) : ℤ :=
  if 0 ≤ r then 1 else -1

theorem sgInt_def (r : ℤ) : sgInt r = if 0 ≤ r then 1 else -1 := by rfl

@[simp]
theorem sgInt_of_nonneg {r : ℤ} (hr : 0 ≤ r) : sgInt r = 1 := by
  simp [sgInt_def, hr]

@[simp]
theorem sgInt_of_neg {r : ℤ} (hr : r < 0) : sgInt r = -1 := by
  simp [sgInt_def, not_le.mpr hr]

/-- Hickerson–Mortenson Hecke-type double sum $f_{a,b,c}(x, y, q)$ (Eq. `(eq:fabcdef)`):
$$f_{a,b,c}(x,y,q) := \sum_{\mathrm{sg}(r)=\mathrm{sg}(s)} \mathrm{sg}(r) (-1)^{r+s} x^r y^s
q^{a\binom{r}{2} + b r s + c\binom{s}{2}}.$$ -/
noncomputable def heckeF (a b c : ℕ) (x y q : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if sgInt p.1 = sgInt p.2 then
      (sgInt p.1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2 *
        q ^ ((a : ℤ) * (p.1 * (p.1 - 1) / 2) + (b : ℤ) * p.1 * p.2 +
          (c : ℤ) * (p.2 * (p.2 - 1) / 2))
    else 0

theorem heckeF_def (a b c : ℕ) (x y q : ℂ) :
    heckeF a b c x y q =
      ∑' p : ℤ × ℤ,
        if sgInt p.1 = sgInt p.2 then
          (sgInt p.1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2) * x ^ p.1 * y ^ p.2 *
            q ^ ((a : ℤ) * (p.1 * (p.1 - 1) / 2) + (b : ℤ) * p.1 * p.2 +
              (c : ℤ) * (p.2 * (p.2 - 1) / 2))
        else 0 := by rfl

/-- Hickerson–Mortenson Appell–Lerch sum $m(x, q, z)$ (Eq. `(eq:mxqzdef)`):
$$m(x, q, z) := \frac{1}{j(z; q)} \sum_{r=-\infty}^\infty
\frac{(-1)^r q^{\binom{r}{2}} z^r}{1 - q^{r-1} x z}.$$ -/
noncomputable def appellM (x q z : ℂ) : ℂ :=
  (jTheta z q)⁻¹ *
    ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r / (1 - q ^ (r - 1) * x * z)

theorem appellM_def (x q z : ℂ) :
    appellM x q z =
      (jTheta z q)⁻¹ *
        ∑' r : ℤ,
          (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r / (1 - q ^ (r - 1) * x * z) := by rfl

/-- Hickerson–Mortenson Appell–Lerch combination $g_{a,b,c}(x, y, q, z_1, z_0)$
(Eq. `(eq:mdef)`). -/
noncomputable def heckeG (a b c : ℕ) (x y q z₁ z₀ : ℂ) : ℂ :=
  (∑ t ∈ Finset.range a,
    (-y) ^ t * q ^ (c * (t * (t - 1) / 2)) * jTheta (q ^ (b * t) * x) (q ^ a) *
      appellM
        (-(q ^ (((a : ℤ) * ((b : ℤ) * ((b : ℤ) + 1) / 2) -
            (c : ℤ) * ((a : ℤ) * ((a : ℤ) + 1) / 2) -
            (t : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ))))) *
          ((-y) ^ a / (-x) ^ b))
        (q ^ ((a : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ)))) z₀) +
  (∑ t ∈ Finset.range c,
    (-x) ^ t * q ^ (a * (t * (t - 1) / 2)) * jTheta (q ^ (b * t) * y) (q ^ c) *
      appellM
        (-(q ^ (((c : ℤ) * ((b : ℤ) * ((b : ℤ) + 1) / 2) -
            (a : ℤ) * ((c : ℤ) * ((c : ℤ) + 1) / 2) -
            (t : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ))))) *
          ((-x) ^ c / (-y) ^ b))
        (q ^ ((c : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ)))) z₁)

theorem heckeG_def (a b c : ℕ) (x y q z₁ z₀ : ℂ) :
    heckeG a b c x y q z₁ z₀ =
      (∑ t ∈ Finset.range a,
        (-y) ^ t * q ^ (c * (t * (t - 1) / 2)) * jTheta (q ^ (b * t) * x) (q ^ a) *
          appellM
            (-(q ^ (((a : ℤ) * ((b : ℤ) * ((b : ℤ) + 1) / 2) -
                (c : ℤ) * ((a : ℤ) * ((a : ℤ) + 1) / 2) -
                (t : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ))))) *
              ((-y) ^ a / (-x) ^ b))
            (q ^ ((a : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ)))) z₀) +
      (∑ t ∈ Finset.range c,
        (-x) ^ t * q ^ (a * (t * (t - 1) / 2)) * jTheta (q ^ (b * t) * y) (q ^ c) *
          appellM
            (-(q ^ (((c : ℤ) * ((b : ℤ) * ((b : ℤ) + 1) / 2) -
                (a : ℤ) * ((c : ℤ) * ((c : ℤ) + 1) / 2) -
                (t : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ))))) *
              ((-x) ^ c / (-y) ^ b))
            (q ^ ((c : ℤ) * ((b : ℤ) ^ 2 - (a : ℤ) * (c : ℤ)))) z₁) := by rfl

/-- Universal mock theta function $g(x, q)$ of Hickerson–Mortenson (Eq. `(eq:gdef)`):
$$g(x, q) := x^{-1} \left( -1 + \sum_{n=0}^\infty \frac{q^{n^2}}{(x; q)_{n+1} (q/x; q)_n} \right).$$
-/
noncomputable def hmG (x q : ℂ) : ℂ :=
  x⁻¹ * (-1 + ∑' n : ℕ, q ^ (n ^ 2) / (TauCeti.qPochhammer x q (n + 1) *
    TauCeti.qPochhammer (q / x) q n))

theorem hmG_def (x q : ℂ) :
    hmG x q =
      x⁻¹ * (-1 + ∑' n : ℕ, q ^ (n ^ 2) / (TauCeti.qPochhammer x q (n + 1) *
        TauCeti.qPochhammer (q / x) q n)) := by rfl

/-- Relation $R(z; q) = (1 - z)(1 + z g(z, q))$ (Eq. `(eq:Rzqgzqid)`). -/
theorem rankGen_eq_hmG {z q : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    rankGen z q = (1 - z) * (1 + z * hmG z q) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [hmG_def, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, add_neg_cancel_left]
  rw [rankGen_def, ← tsum_mul_left]
  congr 1; ext n
  rw [TauCeti.qPochhammer_succ_left, div_eq_mul_inv]
  have hdiv : q / z = z⁻¹ * q := by rw [div_eq_mul_inv, mul_comm]
  rw [hdiv]
  field_simp [h1z]

/-! ### Formal power series counterparts in `ℂ⟦X⟧` -/

/-- Formal two-variable Dyson rank generating series
$R(z; X) = \sum_{n=0}^\infty (\sum_{m=-n}^n N(m, n) z^m) X^n$ in `ℂ⟦X⟧`. -/
noncomputable def rankGenSeries (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * z ^ m

theorem rankGenSeries_def (z : ℂ) :
    rankGenSeries z =
      PowerSeries.mk fun n =>
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * z ^ m := by rfl

@[simp]
theorem coeff_rankGenSeries (z : ℂ) (n : ℕ) :
    coeff n (rankGenSeries z) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * z ^ m := by
  rw [rankGenSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_rankGenSeries (z : ℂ) : constantCoeff (rankGenSeries z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rankGenSeries]
  simp

/-- Finite formal $q$-Pochhammer product $(a; q)_n = \prod_{k=0}^{n-1} (1 - a q^k)$ in `ℂ⟦X⟧`. -/
noncomputable def qPochPS (a q : ℂ⟦X⟧) (n : ℕ) : ℂ⟦X⟧ :=
  ∏ k ∈ Finset.range n, (1 - a * q ^ k)

theorem qPochPS_def (a q : ℂ⟦X⟧) (n : ℕ) :
    qPochPS a q n = ∏ k ∈ Finset.range n, (1 - a * q ^ k) := by rfl

@[simp]
theorem qPochPS_zero (a q : ℂ⟦X⟧) : qPochPS a q 0 = 1 := by
  simp [qPochPS_def]

@[simp]
theorem qPochPS_succ (a q : ℂ⟦X⟧) (n : ℕ) :
    qPochPS a q (n + 1) = qPochPS a q n * (1 - a * q ^ n) := by
  simp [qPochPS_def, Finset.prod_range_succ]

theorem constantCoeff_qPochPS {a q : ℂ⟦X⟧} (ha : constantCoeff a = 0) (n : ℕ) :
    constantCoeff (qPochPS a q n) = 1 := by
  rw [qPochPS_def, map_prod]
  exact Finset.prod_eq_one fun k _ => by simp [ha]

/-- Infinite formal $q$-Pochhammer product $(a; q)_\infty = \prod_{n=0}^\infty (1 - a q^n)$
in `ℂ⟦X⟧` (with the product topology on `ℂ⟦X⟧`). -/
noncomputable def qPochInfPS (a q : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  ∏' n : ℕ, (1 - a * q ^ n)

theorem qPochInfPS_def (a q : ℂ⟦X⟧) :
    qPochInfPS a q = ∏' n : ℕ, (1 - a * q ^ n) := by rfl

theorem constantCoeff_qPochInfPS {a q : ℂ⟦X⟧} (ha : constantCoeff a = 0)
    (hq : constantCoeff q = 0) : constantCoeff (qPochInfPS a q) = 1 := by
  have hp := PowerSeries.hasProd_one_sub_mul_pow a hq
  rw [qPochInfPS_def, hp.tprod_eq, ← coeff_zero_eq_constantCoeff, coeff_mk]
  simp [ha]

/-- Formal power series $J_b = (X^b; X^b)_\infty$ for `b ≥ 1`, defined via
`PowerSeries.pentagonalSeries`. -/
noncomputable def JbPS (b : ℕ) : ℂ⟦X⟧ :=
  if h : b = 0 then 1 else PowerSeries.expand b h (PowerSeries.pentagonalSeries ℂ)

theorem JbPS_def (b : ℕ) :
    JbPS b =
      if h : b = 0 then 1
      else PowerSeries.expand b h (PowerSeries.pentagonalSeries ℂ) := by rfl

theorem JbPS_eq_expand {b : ℕ} (hb : b ≠ 0) :
    JbPS b = PowerSeries.expand b hb (PowerSeries.pentagonalSeries ℂ) := by
  rw [JbPS_def]
  simp [hb]

@[simp]
theorem constantCoeff_JbPS (b : ℕ) : constantCoeff (JbPS b) = 1 := by
  by_cases hb : b = 0
  · simp [JbPS_def, hb]
  · rw [JbPS_eq_expand hb, constantCoeff_expand]
    rw [← coeff_zero_eq_constantCoeff]
    have h0 : pentagonal 0 = 0 := by simp [pentagonal_def]
    rw [← h0, coeff_pentagonalSeries_pentagonal]
    simp

/-- Formal power series $J_{b, a} = (X^a; X^b)_\infty (X^{b-a}; X^b)_\infty (X^b; X^b)_\infty$
for `0 < a < b`. -/
noncomputable def JbaPS (b a : ℕ) : ℂ⟦X⟧ :=
  qPochInfPS (X ^ a) (X ^ b) * qPochInfPS (X ^ (b - a)) (X ^ b) * JbPS b

theorem JbaPS_def (b a : ℕ) :
    JbaPS b a =
      qPochInfPS (X ^ a) (X ^ b) * qPochInfPS (X ^ (b - a)) (X ^ b) * JbPS b := by rfl

theorem constantCoeff_JbaPS {b a : ℕ} (ha : 0 < a) (hab : a < b) :
    constantCoeff (JbaPS b a) = 1 := by
  have hb : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := Nat.sub_pos_of_lt hab
  rw [JbaPS_def, map_mul, map_mul,
    constantCoeff_qPochInfPS (by simp [ha.ne']) (by simp [hb.ne']),
    constantCoeff_qPochInfPS (by simp [hba.ne']) (by simp [hb.ne']),
    constantCoeff_JbPS, one_mul, one_mul]

/-- Formal Jacobi theta series $\theta_4(X) = \sum_{n \in \mathbb{Z}} (-1)^n X^{n^2}$,
defined via `PowerSeries.ramanujanPhi`. -/
noncomputable def theta4PS : ℂ⟦X⟧ :=
  PowerSeries.rescale (-1 : ℂ) (PowerSeries.ramanujanPhi ℂ)

theorem theta4PS_def :
    theta4PS = PowerSeries.rescale (-1 : ℂ) (PowerSeries.ramanujanPhi ℂ) := by rfl

@[simp]
theorem constantCoeff_theta4PS : constantCoeff theta4PS = 1 := by
  rw [theta4PS_def, ← coeff_zero_eq_constantCoeff, coeff_rescale]
  simp [PowerSeries.coeff_ramanujanPhi_zero]

/-- Atkin's sifting operator $U_{p,r}^*(F)(X) = \sum_n a(pn+r) X^{pn+r}$ (main.tex:760). -/
noncomputable def Ustar (p r : ℕ) (f : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  if hp : p = 0 then 0 else X ^ r * PowerSeries.expand p hp (PowerSeries.dissect p r f)

theorem Ustar_def (p r : ℕ) (f : ℂ⟦X⟧) :
    Ustar p r f =
      if hp : p = 0 then 0
      else X ^ r * PowerSeries.expand p hp (PowerSeries.dissect p r f) := by rfl

theorem dissect_Ustar {p r : ℕ} (hp : p ≠ 0) (f : ℂ⟦X⟧) :
    PowerSeries.dissect p r (Ustar p r f) = PowerSeries.dissect p r f := by
  simp only [Ustar_def, hp, ↓reduceDIte]
  ext n
  rw [coeff_dissect, coeff_X_pow_mul']
  have hle : r ≤ p * n + r := by omega
  simp only [hle, ↓reduceIte]
  have hsub : p * n + r - r = p * n := by omega
  rw [hsub, coeff_expand_mul, coeff_dissect]

theorem sum_Ustar_eq {p : ℕ} (hp : p ≠ 0) (f : ℂ⟦X⟧) :
    ∑ r ∈ Finset.range p, Ustar p r f = f := by
  ext n
  rw [map_sum]
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  rw [Finset.sum_eq_single (n % p)]
  · simp only [Ustar_def, hp, ↓reduceDIte, coeff_X_pow_mul', Nat.mod_le, ↓reduceIte]
    have hdiv : n - n % p = p * (n / p) := by
      have := Nat.div_add_mod n p
      omega
    rw [hdiv, coeff_expand_mul, coeff_dissect, Nat.div_add_mod]
  · intro r hr hne
    rw [Finset.mem_range] at hr
    simp only [Ustar_def, hp, ↓reduceDIte, coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_expand]
      split_ifs with hdvd
      · exfalso
        have h1 : n % p = r := by
          obtain ⟨k, hk⟩ := hdvd
          have : n = p * k + r := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        exact hne h1.symm
      · rfl
    · rfl
  · intro hnot
    exact absurd (Nat.mod_lt n hpos) (by simpa [Finset.mem_range] using hnot)

/-! ### Primitive 5th and 7th roots of unity -/

/-- Primitive 5th root of unity $\zeta_5 = \exp(2\pi i / 5)$. -/
noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

theorem zeta5_def : zeta5 = Complex.exp (2 * Real.pi * Complex.I / 5) := by rfl

theorem zeta5_pow_five : zeta5 ^ 5 = 1 := by
  rw [zeta5_def, ← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem zeta5_ne_zero : zeta5 ≠ 0 := by
  rw [zeta5_def]
  exact Complex.exp_ne_zero _

theorem zeta5_ne_one : zeta5 ≠ 1 := by
  rw [zeta5_def, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h1 : (1 : ℂ) / 5 = (n : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℂ)) hpi) hI)
    calc (1 / 5 : ℂ) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I / 5 := by ring
      _ = n * (2 * Real.pi * Complex.I) := hn
  have h2 : (1 : ℂ) = 5 * (n : ℂ) := by
    have := congr_arg (5 * ·) h1
    simpa using this
  have h3 : (1 : ℤ) = 5 * n := by
    exact_mod_cast h2
  omega

theorem zeta5_cyclotomic : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have hfac : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = zeta5 ^ 5 - 1 := by
    ring
  rw [zeta5_pow_five, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

theorem isPrimitiveRoot_zeta5 : IsPrimitiveRoot zeta5 5 := by
  rw [zeta5_def]
  exact Complex.isPrimitiveRoot_exp 5 (by norm_num)

/-- Primitive 7th root of unity $\zeta_7 = \exp(2\pi i / 7)$. -/
noncomputable def zeta7 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 7)

theorem zeta7_def : zeta7 = Complex.exp (2 * Real.pi * Complex.I / 7) := by rfl

theorem zeta7_pow_seven : zeta7 ^ 7 = 1 := by
  rw [zeta7_def, ← Complex.exp_nat_mul]
  have h : ((7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 7) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem zeta7_ne_zero : zeta7 ≠ 0 := by
  rw [zeta7_def]
  exact Complex.exp_ne_zero _

theorem zeta7_ne_one : zeta7 ≠ 1 := by
  rw [zeta7_def, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h1 : (1 : ℂ) / 7 = (n : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero (α := ℂ)) hpi) hI)
    calc (1 / 7 : ℂ) * (2 * Real.pi * Complex.I)
        = 2 * Real.pi * Complex.I / 7 := by ring
      _ = n * (2 * Real.pi * Complex.I) := hn
  have h2 : (1 : ℂ) = 7 * (n : ℂ) := by
    have := congr_arg (7 * ·) h1
    simpa using this
  have h3 : (1 : ℤ) = 7 * n := by
    exact_mod_cast h2
  omega

theorem zeta7_cyclotomic :
    1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6 = 0 := by
  have hfac :
      (zeta7 - 1) * (1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6) =
        zeta7 ^ 7 - 1 := by
    ring
  rw [zeta7_pow_seven, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta7_ne_one)

theorem isPrimitiveRoot_zeta7 : IsPrimitiveRoot zeta7 7 := by
  rw [zeta7_def]
  exact Complex.isPrimitiveRoot_exp 7 (by norm_num)

/-! ### Analytic-to-formal power series bridge -/

/-- If two formal power series `F, G : ℂ⟦X⟧` both converge on an open ball of positive radius `r`
around `0` to the same function `ℂ → ℂ`, then `F = G` in `ℂ⟦X⟧`. -/
theorem powerSeries_eq_of_tsum_eq_on_ball {F G : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hF : ∀ q : ℂ, ‖q‖ < r → Summable fun n : ℕ => coeff n F * q ^ n)
    (hG : ∀ q : ℂ, ‖q‖ < r → Summable fun n : ℕ => coeff n G * q ^ n)
    (heq : ∀ q : ℂ, ‖q‖ < r → (∑' n : ℕ, coeff n F * q ^ n) = ∑' n : ℕ, coeff n G * q ^ n) :
    F = G := by
  ext n
  have hcoeff : ∀ k : ℕ, coeff k F = coeff k G := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_contra hne
      have hdiff : ∀ q : ℂ, ‖q‖ < r →
          (∑' m : ℕ, (coeff m F - coeff m G) * q ^ m) = 0 := by
        intro q hq
        have hsub := ((hF q hq).hasSum.sub (hG q hq).hasSum).tsum_eq
        simp_rw [← sub_mul] at hsub
        rw [hsub, heq q hq, sub_self]
      have hsum : ∀ q : ℂ, ‖q‖ < r →
          Summable fun m : ℕ => (coeff (m + k) F - coeff (m + k) G) * q ^ m := by
        intro q hq
        have h0 : Summable fun m : ℕ => (coeff m F - coeff m G) * q ^ m := by
          simpa [sub_mul] using (hF q hq).sub (hG q hq)
        have hshift : Summable fun m : ℕ => (coeff (m + k) F - coeff (m + k) G) * q ^ (m + k) :=
          h0.comp_injective (add_left_injective k)
        by_cases hq0 : q = 0
        · subst hq0
          apply summable_of_ne_finset_zero (s := {0})
          intro m hm
          simp only [Finset.mem_singleton] at hm
          simp [zero_pow hm]
        · have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
          have := hshift.mul_right (q ^ k)⁻¹
          refine this.congr fun m => ?_
          rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hqk, mul_one]
      have hval : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
          (∑' m : ℕ, (coeff (m + k) F - coeff (m + k) G) * q ^ m) = 0 := by
        intro q hq0 hqr
        have hqk : q ^ k ≠ 0 := pow_ne_zero k (norm_pos_iff.mp hq0)
        have hsplit : (∑' m : ℕ, (coeff m F - coeff m G) * q ^ m) =
            (∑ m ∈ Finset.range k, (coeff m F - coeff m G) * q ^ m) +
              (∑' m : ℕ, (coeff (m + k) F - coeff (m + k) G) * q ^ (m + k)) := by
          have h0 : Summable fun m : ℕ => (coeff m F - coeff m G) * q ^ m := by
            simpa [sub_mul] using (hF q hqr).sub (hG q hqr)
          exact (h0.sum_add_tsum_nat_add k).symm
        have hzero : ∑ m ∈ Finset.range k, (coeff m F - coeff m G) * q ^ m = 0 :=
          Finset.sum_eq_zero fun m hm => by
            rw [ih m (Finset.mem_range.mp hm), sub_self, zero_mul]
        rw [hdiff q hqr, hzero, zero_add] at hsplit
        have hfac :
            (∑' m : ℕ, (coeff (m + k) F - coeff (m + k) G) * q ^ (m + k)) =
              (∑' m : ℕ, (coeff (m + k) F - coeff (m + k) G) * q ^ m) * q ^ k := by
          rw [← tsum_mul_right]
          congr 1; ext m; rw [pow_add, mul_assoc]
        rw [hfac] at hsplit
        exact (mul_eq_zero.mp hsplit.symm).resolve_right hqk
      -- Bound tail on radius `ρ = r / 2` to contradict `c_0 ≠ 0`
      set ρ : ℝ := r / 2 with hρ_def
      have hρ0 : 0 < ρ := half_pos hr
      have hρr : ρ < r := half_lt_self hr
      have hsubρ : Summable fun m : ℕ => (coeff (m + k) F - coeff (m + k) G) * (ρ : ℂ) ^ m :=
        hsum (ρ : ℂ) (by simpa [Complex.norm_real, abs_of_pos hρ0] using hρr)
      have htend : Filter.Tendsto (fun m : ℕ => ‖(coeff (m + k) F - coeff (m + k) G) *
          (ρ : ℂ) ^ m‖) Filter.atTop (nhds 0) := by
        simpa using hsubρ.tendsto_atTop_zero.norm
      obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧
          ∀ m : ℕ, ‖(coeff (m + k) F - coeff (m + k) G) * (ρ : ℂ) ^ m‖ ≤ C := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
        refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun m => ‖(coeff (m + k) F - coeff (m + k) G) * (ρ : ℂ) ^ m‖)), ?_, ?_⟩
        · exact le_trans zero_le_one (le_max_left _ _)
        · intro m
          by_cases hm : m < N + 1
          · exact le_trans (Finset.le_sup' (f := fun j =>
              ‖(coeff (j + k) F - coeff (j + k) G) * (ρ : ℂ) ^ j‖)
              (Finset.mem_range.mpr hm)) (le_max_right _ _)
          · have hlt := hN m (by omega)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
            exact le_trans hlt.le (le_max_left _ _)
      set c0 : ℂ := coeff k F - coeff k G
      have hc0 : 0 < ‖c0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      set t : ℝ := min (ρ / 2) (ρ * ‖c0‖ / (2 * (C + 1)))
      have ht0 : 0 < t := lt_min (half_pos hρ0)
        (div_pos (mul_pos hρ0 hc0) (by linarith [hC.1]))
      have htρ : t ≤ ρ / 2 := min_le_left _ _
      have htr : t < r := lt_of_le_of_lt htρ (by linarith)
      have hval_t := hval (t : ℂ) (by simpa [Complex.norm_real, abs_of_pos ht0] using ht0)
        (by simpa [Complex.norm_real, abs_of_pos ht0] using htr)
      have hsum_t := hsum (t : ℂ) (by simpa [Complex.norm_real, abs_of_pos ht0] using htr)
      have hsplit1 : (∑' m : ℕ, (coeff (m + k) F - coeff (m + k) G) * (t : ℂ) ^ m) =
          c0 + ∑' m : ℕ, (coeff (m + 1 + k) F - coeff (m + 1 + k) G) * (t : ℂ) ^ (m + 1) := by
        simpa [c0, Nat.add_assoc, Nat.add_comm 1 k] using (hsum_t.sum_add_tsum_nat_add 1).symm
      rw [hval_t] at hsplit1
      have hceq : c0 = -(∑' m : ℕ,
          (coeff (m + 1 + k) F - coeff (m + 1 + k) G) * (t : ℂ) ^ (m + 1)) :=
        eq_neg_of_add_eq_zero_left hsplit1.symm
      have hratio : t / ρ ≤ 1 / 2 := by
        rw [div_le_iff₀ hρ0]; linarith
      have hgeom : Summable fun m : ℕ => C * (t / ρ) ^ (m + 1) := by
        have hlt1 : ‖t / ρ‖ < 1 := by
          rw [Real.norm_of_nonneg (div_nonneg ht0.le hρ0.le)]
          linarith
        exact ((summable_geometric_of_norm_lt_one hlt1).mul_left (t / ρ)).mul_left C |>.congr
          fun m => by ring
      have hnorm_le : ∀ m : ℕ,
          ‖(coeff (m + 1 + k) F - coeff (m + 1 + k) G) * (t : ℂ) ^ (m + 1)‖ ≤
            C * (t / ρ) ^ (m + 1) := by
        intro m
        have hterm := hC.2 (m + 1)
        have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
        have hrew : (coeff (m + 1 + k) F - coeff (m + 1 + k) G) * (t : ℂ) ^ (m + 1) =
            ((coeff (m + 1 + k) F - coeff (m + 1 + k) G) * (ρ : ℂ) ^ (m + 1)) *
              ((t / ρ : ℝ) : ℂ) ^ (m + 1) := by
          push_cast
          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hρ_ne)]
        rw [hrew, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg ht0.le hρ0.le)]
        exact mul_le_mul_of_nonneg_right hterm (pow_nonneg (div_nonneg ht0.le hρ0.le) _)
      have htail_le : ‖c0‖ ≤ ∑' m : ℕ, C * (t / ρ) ^ (m + 1) := by
        rw [hceq, norm_neg]
        exact le_trans (norm_tsum_le_tsum_norm (hgeom.of_norm_bounded fun m => by
          simpa using hnorm_le m))
          (Summable.tsum_le_tsum hnorm_le
            (hgeom.of_norm_bounded fun m => by simpa using hnorm_le m) hgeom)
      have hgeom_val : (∑' m : ℕ, C * (t / ρ) ^ (m + 1)) = C * (t / ρ) / (1 - t / ρ) := by
        have hrew : (fun m : ℕ => C * (t / ρ) ^ (m + 1)) =
            fun m : ℕ => (C * (t / ρ)) * (t / ρ) ^ m := by
          ext m; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg ht0.le hρ0.le) (by linarith),
          ← div_eq_mul_inv]
      rw [hgeom_val] at htail_le
      have hlt_c0 : C * (t / ρ) / (1 - t / ρ) < ‖c0‖ := by
        have h1 : 1 / 2 ≤ 1 - t / ρ := by linarith
        have h2 : C * (t / ρ) / (1 - t / ρ) ≤ 2 * C * (t / ρ) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg hC.1 (div_nonneg ht0.le hρ0.le)]
        have h3 : t / ρ ≤ ‖c0‖ / (2 * (C + 1)) := by
          rw [div_le_iff₀ hρ0]
          have := min_le_right (ρ / 2) (ρ * ‖c0‖ / (2 * (C + 1)))
          calc t ≤ ρ * ‖c0‖ / (2 * (C + 1)) := this
            _ = ‖c0‖ / (2 * (C + 1)) * ρ := by ring
        have h4 : 2 * C * (t / ρ) ≤ C / (C + 1) * ‖c0‖ := by
          calc 2 * C * (t / ρ) ≤ 2 * C * (‖c0‖ / (2 * (C + 1))) :=
                mul_le_mul_of_nonneg_left h3 (by linarith [hC.1])
            _ = C / (C + 1) * ‖c0‖ := by
                have hC1 : C + 1 ≠ 0 := by linarith [hC.1]
                field_simp [hC1]
        have h5 : C / (C + 1) < 1 := (div_lt_one (by linarith [hC.1])).mpr (by linarith)
        nlinarith [hc0]
      linarith
  exact hcoeff n

end

end Papers.arxiv_2012_06676
