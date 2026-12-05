module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Vuksanovic, A. J. Hildebrand, "On
   cyclic and nontransitive probabilities", arXiv:2012.05198v3, https://arxiv.org/abs/2012.05198v3,
   DOI: https://doi.org/10.2140/involve.2021.14.327. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Definitions for Cyclic and Nontransitive Probabilities

Core definitions for cyclic and nontransitive $n$-tuples, their volume probabilities $p_n$ and
$p_n^*$, the golden-ratio constant $\omega = (\sqrt{5} - 1) / 2$, the geometric subdivisions
$C_3^{(I)}$, $C_3^{(II)}$, $C_3^{\mathrm{o}}$, $D_n^{(I)}$, $D_n^{(II)}$, $D_n^{*}$, and the
order-statistic densities $f_1, f_2, f_3$ of a random cyclic triple (`arXiv:2012.05198v3`).

## Main declarations

* `cyclicSucc`: cyclic successor index $i \mapsto (i + 1) \bmod n$ on `Fin n`.
* `IsCyclicTuple`: realizability of $(x_1, \dots, x_n) \in [0, 1]^n$ ($n \ge 3$) by independent
  tie-free real random variables $U_1, \dots, U_n$ with $\mathbb{P}(U_{i+1} > U_i) = x_i$
  (indices modulo $n$).
* `IsNontransitiveTuple`: cyclic $n$-tuple with $x_i > 1/2$ for all $i$.
* `cyclicSet`, `nontransitiveSet`, `cyclicProb`, `nontransitiveProb`: measurable regions
  $C_n, C_n^* \subseteq [0, 1]^n$ and their Lebesgue volumes $p_n, p_n^*$.
* `goldenOmega`: the constant $\omega = (\sqrt{5} - 1) / 2$.
* `cyclicTriplePartI`, `cyclicTriplePartII`, `orderedCyclicTripleSet`: subsets $C_3^{(I)}$,
  $C_3^{(II)}$, and $C_3^{\mathrm{o}}$ of cyclic triples.
* `subcriticalSumSet`, `supercriticalSumSet`, `subcriticalMinSumSet`: regions $D_n^{(I)}$,
  $D_n^{(II)}$, and $D_n^{*}$ in $[0, 1]^n$.
* `minCyclicDensity`, `midCyclicDensity`, `maxCyclicDensity`: piecewise formulas for the
  order-statistic densities $f_1, f_2, f_3$ of a uniform cyclic triple.

## Source correspondence

* `IsCyclicTuple`, `IsNontransitiveTuple`: Definition 1.1 (`def:cyclic-tuples`,
  `eq:cyclic-tuples`) in `cyclic-triples-final3.tex`.
* `cyclicSet`, `nontransitiveSet`, `cyclicProb`, `nontransitiveProb`: equations
  `eq:pn-definition`, `eq:Cn-definition`, `eq:NTn-definition`.
* `goldenOmega`: equations `eq:omega-def`, `eq:omega-relation`, `eq:omega-relation2`.
* `cyclicTriplePartI`, `cyclicTriplePartII`: equations `eq:def-CthreeI`, `eq:def-CthreeII`.
* `subcriticalSumSet`, `supercriticalSumSet`, `subcriticalMinSumSet`: equations
  `eq:DnI-def`, `eq:DnII-def`, `eq:Dnstar-def`.
* `orderedCyclicTripleSet`: equation `eq:ordered-cyclic-set`.
* `minCyclicDensity`, `midCyclicDensity`, `maxCyclicDensity`: Theorem 3 (`thm:main3`,
  `eq:min-density`, `eq:middle-density`, `eq:max-density`).
-/

@[expose] public section

namespace Papers.arxiv_2012_05198

open MeasureTheory ProbabilityTheory Set

/-- Cyclic successor index $i \mapsto (i + 1) \bmod n$ on `Fin n`. -/
def cyclicSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero i.pos.ne')⟩

/-- Evaluation of `cyclicSucc` on `Fin n` when `[NeZero n]`. -/
@[simp]
theorem cyclicSucc_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicSucc i = i + 1 := by
  ext
  simp [cyclicSucc, Fin.val_add]

/-- An $n$-tuple $x = (x_1, \dots, x_n) \in [0, 1]^n$ with $n \ge 3$ is *cyclic* if there exist
independent real-valued random variables $U_1, \dots, U_n$ on some probability space with
$\mathbb{P}(U_i = U_j) = 0$ for all $i \ne j$ and $\mathbb{P}(U_{i+1} > U_i) = x_i$ for all
$i \in \mathrm{Fin}\, n$ (with $i + 1$ taken modulo $n$). -/
def IsCyclicTuple {n : ℕ} (x : Fin n → ℝ) : Prop :=
  3 ≤ n ∧ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : Fin n → Ω → ℝ),
      iIndepFun U P ∧ (∀ i, Measurable (U i)) ∧
        (∀ i j, i ≠ j → P {ω | U i ω = U j ω} = 0) ∧
        (∀ i : Fin n, P.real {ω | U i ω < U (cyclicSucc i) ω} = x i)

/-- Unfolding lemma for `IsCyclicTuple`. -/
theorem isCyclicTuple_def {n : ℕ} {x : Fin n → ℝ} :
    IsCyclicTuple x ↔
      3 ≤ n ∧ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (U : Fin n → Ω → ℝ),
          iIndepFun U P ∧ (∀ i, Measurable (U i)) ∧
            (∀ i j, i ≠ j → P {ω | U i ω = U j ω} = 0) ∧
            (∀ i : Fin n, P.real {ω | U i ω < U (cyclicSucc i) ω} = x i) :=
  Iff.rfl

/-- Every cyclic $n$-tuple has coordinates in $[0, 1]$. -/
theorem IsCyclicTuple.mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : IsCyclicTuple x) (i : Fin n) :
    x i ∈ Icc (0 : ℝ) 1 :=
  hx.2.1 i

/-- Every cyclic $n$-tuple has length $n \ge 3$. -/
theorem IsCyclicTuple.three_le {n : ℕ} {x : Fin n → ℝ} (hx : IsCyclicTuple x) : 3 ≤ n :=
  hx.1

/-- An $n$-tuple $x \in [0, 1]^n$ is *nontransitive* if it is cyclic and $x_i > 1/2$ for all
$i \in \mathrm{Fin}\, n$. -/
def IsNontransitiveTuple {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsCyclicTuple x ∧ ∀ i, (1 / 2 : ℝ) < x i

/-- Unfolding lemma for `IsNontransitiveTuple`. -/
@[simp]
theorem isNontransitiveTuple_iff {n : ℕ} {x : Fin n → ℝ} :
    IsNontransitiveTuple x ↔ IsCyclicTuple x ∧ ∀ i, (1 / 2 : ℝ) < x i :=
  Iff.rfl

/-- A triple $(x, y, z) \in \mathbb{R}^3$ is *cyclic* if the $3$-tuple `![x, y, z]` is cyclic. -/
def IsCyclicTriple (x y z : ℝ) : Prop :=
  IsCyclicTuple ![x, y, z]

/-- Unfolding lemma for `IsCyclicTriple`. -/
@[simp]
theorem isCyclicTriple_iff {x y z : ℝ} :
    IsCyclicTriple x y z ↔ IsCyclicTuple ![x, y, z] :=
  Iff.rfl

/-- A triple $(x, y, z) \in \mathbb{R}^3$ is *nontransitive* if `![x, y, z]` is nontransitive. -/
def IsNontransitiveTriple (x y z : ℝ) : Prop :=
  IsNontransitiveTuple ![x, y, z]

/-- Unfolding lemma for `IsNontransitiveTriple`. -/
@[simp]
theorem isNontransitiveTriple_iff {x y z : ℝ} :
    IsNontransitiveTriple x y z ↔ IsCyclicTriple x y z ∧ 1 / 2 < x ∧ 1 / 2 < y ∧ 1 / 2 < z := by
  simp [IsNontransitiveTriple, Fin.forall_fin_succ]

/-- The region $C_n \subseteq [0, 1]^n$ of all cyclic $n$-tuples. -/
def cyclicSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | IsCyclicTuple x}

/-- Membership in `cyclicSet n`. -/
@[simp]
theorem mem_cyclicSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ cyclicSet n ↔ IsCyclicTuple x :=
  Iff.rfl

/-- The region $C_n^* \subseteq [0, 1]^n$ of all nontransitive $n$-tuples. -/
def nontransitiveSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | IsNontransitiveTuple x}

/-- Membership in `nontransitiveSet n`. -/
@[simp]
theorem mem_nontransitiveSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nontransitiveSet n ↔ IsNontransitiveTuple x :=
  Iff.rfl

/-- The probability $p_n = \mathrm{vol}(C_n)$ that a uniform $n$-tuple in $[0, 1]^n$ is
cyclic. -/
noncomputable def cyclicProb (n : ℕ) : ℝ :=
  volume.real (cyclicSet n)

/-- Unfolding lemma for `cyclicProb`. -/
theorem cyclicProb_def (n : ℕ) : cyclicProb n = volume.real (cyclicSet n) :=
  rfl

/-- The probability $p_n^* = \mathrm{vol}(C_n^*)$ that a uniform $n$-tuple in $[0, 1]^n$ is
nontransitive. -/
noncomputable def nontransitiveProb (n : ℕ) : ℝ :=
  volume.real (nontransitiveSet n)

/-- Unfolding lemma for `nontransitiveProb`. -/
theorem nontransitiveProb_def (n : ℕ) : nontransitiveProb n = volume.real (nontransitiveSet n) :=
  rfl

/-- The region $C_3 \subseteq \mathbb{R}^3$ of cyclic triples in tuple coordinates. -/
def cyclicTripleSet : Set (ℝ × ℝ × ℝ) :=
  {p | IsCyclicTriple p.1 p.2.1 p.2.2}

/-- Membership in `cyclicTripleSet`. -/
@[simp]
theorem mem_cyclicTripleSet_iff {p : ℝ × ℝ × ℝ} :
    p ∈ cyclicTripleSet ↔ IsCyclicTriple p.1 p.2.1 p.2.2 :=
  Iff.rfl

/-- The region $C_3^* \subseteq \mathbb{R}^3$ of nontransitive triples in tuple coordinates. -/
def nontransitiveTripleSet : Set (ℝ × ℝ × ℝ) :=
  {p | IsNontransitiveTriple p.1 p.2.1 p.2.2}

/-- Membership in `nontransitiveTripleSet`. -/
@[simp]
theorem mem_nontransitiveTripleSet_iff {p : ℝ × ℝ × ℝ} :
    p ∈ nontransitiveTripleSet ↔ IsNontransitiveTriple p.1 p.2.1 p.2.2 :=
  Iff.rfl

/-- The golden-ratio threshold $\omega = (\sqrt{5} - 1) / 2$. -/
noncomputable def goldenOmega : ℝ :=
  (Real.sqrt 5 - 1) / 2

/-- Unfolding lemma for `goldenOmega`. -/
theorem goldenOmega_def : goldenOmega = (Real.sqrt 5 - 1) / 2 :=
  rfl

/-- Quadratic identity $\omega^2 = 1 - \omega$. -/
theorem goldenOmega_sq : goldenOmega ^ 2 = 1 - goldenOmega := by
  rw [goldenOmega_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Cubic identity $\omega^3 = 2\omega - 1$. -/
theorem goldenOmega_cube : goldenOmega ^ 3 = 2 * goldenOmega - 1 := by
  calc
    goldenOmega ^ 3 = goldenOmega * goldenOmega ^ 2 := by ring
    _ = goldenOmega * (1 - goldenOmega) := by rw [goldenOmega_sq]
    _ = goldenOmega - goldenOmega ^ 2 := by ring
    _ = goldenOmega - (1 - goldenOmega) := by rw [goldenOmega_sq]
    _ = 2 * goldenOmega - 1 := by ring

/-- Lower bound $1/2 < \omega$. -/
theorem one_half_lt_goldenOmega : (1 / 2 : ℝ) < goldenOmega := by
  rw [goldenOmega_def]
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Positivity $0 < \omega$. -/
theorem goldenOmega_pos : 0 < goldenOmega := by
  linarith [one_half_lt_goldenOmega]

/-- Upper bound $\omega < 1$. -/
theorem goldenOmega_lt_one : goldenOmega < 1 := by
  rw [goldenOmega_def]
  have h : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Reflection identity $1 - \omega = (3 - \sqrt{5}) / 2$. -/
theorem one_sub_goldenOmega : 1 - goldenOmega = (3 - Real.sqrt 5) / 2 := by
  rw [goldenOmega_def]
  ring

/-- Quadratic identity $(1 - \omega)^2 = 3(1 - \omega) - 1$. -/
theorem one_sub_goldenOmega_sq : (1 - goldenOmega) ^ 2 = 3 * (1 - goldenOmega) - 1 := by
  have h := goldenOmega_sq
  linarith

/-- Fundamental domain $C_3^{(I)} = \{(x, y, z) \in C_3 : 1/2 < x \le y, z \le 1\}$. -/
def cyclicTriplePartI : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ cyclicTripleSet ∧ 1 / 2 < p.1 ∧ p.1 ≤ 1 ∧
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ 1}

/-- Membership in `cyclicTriplePartI`. -/
@[simp]
theorem mem_cyclicTriplePartI_iff {p : ℝ × ℝ × ℝ} :
    p ∈ cyclicTriplePartI ↔ p ∈ cyclicTripleSet ∧ 1 / 2 < p.1 ∧ p.1 ≤ 1 ∧
      p.1 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ p.1 ≤ p.2.2 ∧ p.2.2 ≤ 1 :=
  Iff.rfl

/-- Fundamental domain $C_3^{(II)} = \{(x, y, z) \in C_3 : 0 \le x < 1/2 < y, z \le 1\}$. -/
def cyclicTriplePartII : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ cyclicTripleSet ∧ 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧
    1 / 2 < p.2.1 ∧ p.2.1 ≤ 1 ∧ 1 / 2 < p.2.2 ∧ p.2.2 ≤ 1}

/-- Membership in `cyclicTriplePartII`. -/
@[simp]
theorem mem_cyclicTriplePartII_iff {p : ℝ × ℝ × ℝ} :
    p ∈ cyclicTriplePartII ↔ p ∈ cyclicTripleSet ∧ 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧
      1 / 2 < p.2.1 ∧ p.2.1 ≤ 1 ∧ 1 / 2 < p.2.2 ∧ p.2.2 ≤ 1 :=
  Iff.rfl

/-- Ordered cyclic triples $C_3^{\mathrm{o}} = \{(x, y, z) \in C_3 : x \le y \le z\}$. -/
def orderedCyclicTripleSet : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ cyclicTripleSet ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}

/-- Membership in `orderedCyclicTripleSet`. -/
@[simp]
theorem mem_orderedCyclicTripleSet_iff {p : ℝ × ℝ × ℝ} :
    p ∈ orderedCyclicTripleSet ↔ p ∈ cyclicTripleSet ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 :=
  Iff.rfl

/-- Subcritical adjacent-sum region $D_n^{(I)} = \{x \in [0, 1]^n : x_i + x_{i+1} < 1\}$. -/
def subcriticalSumSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin n, x i + x (cyclicSucc i) < 1}

/-- Membership in `subcriticalSumSet n`. -/
@[simp]
theorem mem_subcriticalSumSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ subcriticalSumSet n ↔
      (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin n, x i + x (cyclicSucc i) < 1 :=
  Iff.rfl

/-- Supercritical adjacent-sum region $D_n^{(II)} = \{x \in [0, 1]^n : x_i + x_{i+1} > 1\}$. -/
def supercriticalSumSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin n, 1 < x i + x (cyclicSucc i)}

/-- Membership in `supercriticalSumSet n`. -/
@[simp]
theorem mem_supercriticalSumSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ supercriticalSumSet n ↔
      (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∀ i : Fin n, 1 < x i + x (cyclicSucc i) :=
  Iff.rfl

/-- Minimal-first-coordinate slice $D_n^{*} = \{x \in D_n^{(I)} : x_0 = \min_i x_i\}$. -/
def subcriticalMinSumSet (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  {x | x ∈ subcriticalSumSet n ∧ ∀ i : Fin n, x 0 ≤ x i}

/-- Membership in `subcriticalMinSumSet n`. -/
@[simp]
theorem mem_subcriticalMinSumSet_iff {n : ℕ} [NeZero n] {x : Fin n → ℝ} :
    x ∈ subcriticalMinSumSet n ↔ x ∈ subcriticalSumSet n ∧ ∀ i : Fin n, x 0 ≤ x i :=
  Iff.rfl

/-- Density function $f_1(x)$ of the smallest order statistic $X_1^*$ of a uniform cyclic
triple. -/
noncomputable def minCyclicDensity (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ (3 - Real.sqrt 5) / 2 then
    (3 / cyclicProb 3) * (x ^ 3 - 3 * x ^ 2 + (1 - x) / (2 - x) - (1 - x) * Real.log (1 - x))
  else if (3 - Real.sqrt 5) / 2 < x ∧ x ≤ 1 / 2 then
    (3 / cyclicProb 3) * (x ^ 2 - 3 * x + 1 - (1 - x) * Real.log (1 - x))
  else if 1 / 2 < x ∧ x ≤ (Real.sqrt 5 - 1) / 2 then
    (3 / cyclicProb 3) * (x ^ 2 + x - 1 + (1 - x) * Real.log (1 - x) - 2 * (1 - x) * Real.log x)
  else 0

/-- Density function $f_2(x)$ of the middle order statistic $X_2^*$ of a uniform cyclic
triple. -/
noncomputable def midCyclicDensity (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ (3 - Real.sqrt 5) / 2 then
    (3 / cyclicProb 3) * (3 * x ^ 2 - x ^ 3)
  else if (3 - Real.sqrt 5) / 2 < x ∧ x ≤ 1 / 2 then
    (6 / cyclicProb 3) * (3 * x - x ^ 2 - 1 / (2 * (1 - x)))
  else if 1 / 2 < x ∧ x ≤ 1 then
    if 0 ≤ 1 - x ∧ 1 - x ≤ (3 - Real.sqrt 5) / 2 then
      (3 / cyclicProb 3) * (3 * (1 - x) ^ 2 - (1 - x) ^ 3)
    else
      (6 / cyclicProb 3) * (3 * (1 - x) - (1 - x) ^ 2 - 1 / (2 * x))
  else 0

/-- Reflection symmetry $f_2(x) = f_2(1 - x)$ for $1/2 < x \le 1$. -/
theorem midCyclicDensity_one_sub {x : ℝ} (hx1 : 1 / 2 < x) (hx2 : x ≤ 1) :
    midCyclicDensity x = midCyclicDensity (1 - x) := by
  have hω := one_half_lt_goldenOmega
  rw [goldenOmega_def] at hω
  have h1 : ¬(0 ≤ x ∧ x ≤ (3 - Real.sqrt 5) / 2) := fun h ↦ by linarith [h.2]
  have h2 : ¬((3 - Real.sqrt 5) / 2 < x ∧ x ≤ 1 / 2) := fun h ↦ by linarith [h.2]
  have h3 : 1 / 2 < x ∧ x ≤ 1 := ⟨hx1, hx2⟩
  by_cases ha : 0 ≤ 1 - x ∧ 1 - x ≤ (3 - Real.sqrt 5) / 2
  · simp only [midCyclicDensity, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha))]
  · have hb1 : ¬(0 ≤ 1 - x ∧ 1 - x ≤ (3 - Real.sqrt 5) / 2) := ha
    have hb2 : (3 - Real.sqrt 5) / 2 < 1 - x ∧ 1 - x ≤ 1 / 2 := by
      refine ⟨?_, by linarith⟩
      by_contra hle
      exact ha ⟨by linarith, not_lt.mp hle⟩
    simp only [midCyclicDensity, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hb1 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hb2)), sub_sub_cancel]

/-- Density function $f_3(x) = f_1(1 - x)$ of the largest order statistic $X_3^*$ of a uniform
cyclic triple. -/
noncomputable def maxCyclicDensity (x : ℝ) : ℝ :=
  minCyclicDensity (1 - x)

/-- Unfolding lemma for `maxCyclicDensity`. -/
@[simp]
theorem maxCyclicDensity_apply (x : ℝ) : maxCyclicDensity x = minCyclicDensity (1 - x) :=
  rfl

end Papers.arxiv_2012_05198
