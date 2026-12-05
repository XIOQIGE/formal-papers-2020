module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14861.NewFamily
public import Papers.arxiv_2012_14861.DegreeThreeFour
public import PaperLib.InformationTheory.Coding.ConstantDimCode
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Quasi-Subfield Polynomials and Cyclic Subspace Codes

This module formalizes Sections 7.2 and 7.3 of Santonastaso and Zullo (*Linearized trinomials
with maximum kernel*, `arXiv:2012.14861`), all under standard Lean axioms:

* **Section 7.2 (Quasi-subfield polynomials)**:
  - `IsQuasiSubfieldPoly`: definition of a quasi-subfield polynomial
    $X^{q^d} - \lambda(X) \in E[X]$ dividing $X^{q^n} - X$ with $\log_q(\deg \lambda) < d^2 / n$.
  - **Proposition 7.4** (`isQuasiSubfieldPoly_newFamily`): the even-characteristic trinomial
    family of degree $d = 2^e$ over $\mathbb{F}_{q^{d^2-1}}$ consists of quasi-subfield
    polynomials.
* **Section 7.3 (Cyclic subspace codes)**:
  - `cyclicShift`, `IsCyclicSubspaceCode`, `cyclicOrbit`, `HasExactMinDist`: cyclic subspace code
    operations on canonical `Submodule F E` objects using `SubspaceCode.subspaceDist`,
    `SubspaceCode.IsConstantDimCode`, and `SubspaceCode.IsMinDistCode`.
  - **Conjecture 7.5** (`TrautmannCyclicCodeConjecture`): Trautmann's conjecture on cyclic
    constant-dimension codes of size $(q^n - 1)/(q - 1)$ and minimum distance $2k - 2$.
  - **Definition 7.6** (`subspaceGap`): the gap of a subspace polynomial $P_V$.
  - **Proposition 7.7** (`subspaceDist_ge_two_mul_min_gap`, `subspacePolynomial_cyclicShift`,
    `subspaceGap_cyclicShift`, `card_cyclicOrbit_ge_of_coeff_ne_zero`): distance bound, cyclic
    shift formula and gap invariance, and orbit-size lower bound via subspace polynomials.
  - **Proposition 7.8** (`prop_cyclicCode_mcGuireMuller`): cyclic subspace codes of dimension $k$,
    size $(q^N - 1)/(q - 1)$, and minimum distance $2k - 2$ for $n = k(k - 1) + 1$ and $k - 1$ a
    power of $\mathrm{char}(F)$.
  - **Proposition 7.9** (`prop_cyclicCode_newFamily`,
    `prop_cyclicCode_newFamily_literal_not_dvd`): repaired even-characteristic cyclic subspace code
    family for $n = k^2 - 1$ with $k = 2^e$, together with the non-divisibility proof showing the
    literal exponent $(q^{k^2} - q)/(q^k - 1)$ is never an integer for $q \ge 2$ and $k \ge 2$.
  - **Proposition 7.10** (`prop_cyclicCode_degreeThree`): cyclic subspace codes of dimension $3$,
    size $(q^N - 1)/(q - 1)$, and minimum distance $4$ for $n = 8$ and $q \equiv 0, 2 \pmod{3}$.
  - **Corollary 7.11** (`cor_newSolutions_trautmannConjecture`): prime-degree parameters
    $n = p^{2\ell} + p^\ell + 1$ yielding solutions to `TrautmannCyclicCodeConjecture` outside
    both regimes of Roth–Raviv–Tamo.
-/

public section

namespace Papers.arxiv_2012_14861

section QuasiSubfieldPolynomials

/-- A polynomial $P \in E[X]$ is a *quasi-subfield polynomial* of degree parameter $d$ over
$E / F$ (with $q = |F|$ and $n = [E : F]$) if $P = X^{q^d} - \lambda(X)$ divides $X^{q^n} - X$
and $\lambda$ has positive degree satisfying $\log_q(\deg \lambda) < d^2 / n$. -/
def IsQuasiSubfieldPoly (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] (d : ℕ) (P : Polynomial E) : Prop :=
  ∃ lam : Polynomial E,
    P = Polynomial.X ^ (Fintype.card F ^ d) - lam ∧
    P ∣ Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X ∧
    0 < lam.natDegree ∧
    Real.logb (Fintype.card F) lam.natDegree < (d : ℝ) ^ 2 / (Module.finrank F E : ℝ)

lemma isQuasiSubfieldPoly_def (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] (d : ℕ) (P : Polynomial E) :
    IsQuasiSubfieldPoly F E d P =
      (∃ lam : Polynomial E,
        P = Polynomial.X ^ (Fintype.card F ^ d) - lam ∧
        P ∣ Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X ∧
        0 < lam.natDegree ∧
        Real.logb (Fintype.card F) lam.natDegree < (d : ℝ) ^ 2 / (Module.finrank F E : ℝ)) := by
  rfl

@[simp]
lemma isQuasiSubfieldPoly_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {d : ℕ} {P : Polynomial E} :
    IsQuasiSubfieldPoly F E d P ↔
      ∃ lam : Polynomial E,
        P = Polynomial.X ^ (Fintype.card F ^ d) - lam ∧
        P ∣ Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X ∧
        0 < lam.natDegree ∧
        Real.logb (Fintype.card F) lam.natDegree < (d : ℝ) ^ 2 / (Module.finrank F E : ℝ) :=
  Iff.rfl

private lemma newFamily_b_eq_frobenius_subNorm {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (d : ℕ) (a : E) :
    (∏ i ∈ Finset.Icc 1 (d - 1), a ^ (Fintype.card F ^ (i * d)))⁻¹ =
      ((frobeniusAlgEquiv F E ^ d) (subNorm (frobeniusAlgEquiv F E) d (d - 1) a))⁻¹ := by
  congr 1
  rw [map_subNorm]
  symm
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [frobeniusAlgEquiv_pow_apply]
    congr 2
    ring

/-- Over a finite extension $E / F$ of even cardinality and degree $n = d(d - 1) + (d - 1) =
d^2 - 1$ with $d = 2^e$ ($e \ge 1$), every trinomial $X^{q^d} - b X^q - a X$ with
$N_{E/F}(a) = 1$ and $b = (\prod_{i=1}^{d-1} a^{q^{id}})^{-1}$ is a quasi-subfield polynomial. -/
theorem isQuasiSubfieldPoly_newFamily {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {d : ℕ} (hd : ∃ e : ℕ, 1 ≤ e ∧ d = 2 ^ e)
    (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    (heven : Even (Fintype.card F)) {a b : E}
    (hnorm : Algebra.norm F a = 1)
    (hb : b = (∏ i ∈ Finset.Icc 1 (d - 1), a ^ (Fintype.card F ^ (i * d)))⁻¹) :
    IsQuasiSubfieldPoly F E d (frobeniusTrinomialPoly F d a b) := by
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨e, he1, rfl⟩ := hd
  have hd2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hb_ne : b ≠ 0 := by
    rw [hb]
    exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ ha)
  have hb' : b = ((frobeniusAlgEquiv F E ^ 2 ^ e)
      (subNorm (frobeniusAlgEquiv F E) (2 ^ e) (2 ^ e - 1) a))⁻¹ := by
    rw [hb, newFamily_b_eq_frobenius_subNorm]
  have hker : Module.finrank F
      (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) (2 ^ e) a b)) = 2 ^ e := by
    have heven' : Even (Nat.card F) := by simpa only [Nat.card_eq_fintype_card] using heven
    exact finrank_ker_sigmaTrinomial_eq_of_newFamily_of_even_card
      isGalGenerator_frobeniusAlgEquiv ⟨e, he1, rfl⟩ hn heven' hnorm hb'
  have hdvd : frobeniusTrinomialPoly F (2 ^ e) a b ∣
      Polynomial.X ^ (Fintype.card F ^ Module.finrank F E) - Polynomial.X :=
    (finrank_ker_frobeniusTrinomial_eq_iff_dvd hd2 a b).mp hker
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let lam : Polynomial E := Polynomial.C b * Polynomial.X ^ q + Polynomial.C a * Polynomial.X
  have hlam_deg : lam.natDegree = q := by
    have h1 : (Polynomial.C b * Polynomial.X ^ q).natDegree = q := by
      rw [Polynomial.natDegree_C_mul hb_ne, Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C a * Polynomial.X).natDegree <
        (Polynomial.C b * Polynomial.X ^ q).natDegree := by
      rw [h1]
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le a _)
        (by rw [Polynomial.natDegree_X]; exact hq)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  refine ⟨lam, ?_, hdvd, by omega, ?_⟩
  · rw [frobeniusTrinomialPoly_def]
    dsimp only [lam]
    ring
  · rw [hlam_deg]
    have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [Real.logb_self_eq_one hq_real]
    have hn_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := F) (M := E)
    rw [one_lt_div hn_pos]
    have hn_lt : Module.finrank F E < (2 ^ e) ^ 2 := by
      rw [hn, sq]
      have h1 : 1 ≤ 2 ^ e := by omega
      zify [h1]
      nlinarith
    exact_mod_cast hn_lt

end QuasiSubfieldPolynomials

section CyclicCodeDefs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The cyclic shift $\alpha V = \{\alpha v : v \in V\}$ of an $F$-subspace $V \subseteq E$ by
$\alpha \in E$. -/
def cyclicShift (α : E) (V : Submodule F E) : Submodule F E :=
  V.map (LinearMap.mulLeft F α)

lemma cyclicShift_def (α : E) (V : Submodule F E) :
    cyclicShift α V = V.map (LinearMap.mulLeft F α) := by rfl

@[simp]
lemma mem_cyclicShift_iff {α : E} {V : Submodule F E} {x : E} :
    x ∈ cyclicShift α V ↔ ∃ v ∈ V, α * v = x := by
  simp [cyclicShift]

lemma cyclicShift_one (V : Submodule F E) : cyclicShift (1 : E) V = V := by
  ext x
  simp

lemma cyclicShift_mul (α β : E) (V : Submodule F E) :
    cyclicShift (α * β) V = cyclicShift α (cyclicShift β V) := by
  ext x
  simp only [mem_cyclicShift_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨β * v, ⟨v, hv, rfl⟩, (mul_assoc α β v).symm⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, mul_assoc α β v⟩

lemma cyclicShift_algebraMap {c : F} (hc : c ≠ 0) (V : Submodule F E) :
    cyclicShift (algebraMap F E c) V = V := by
  ext x
  simp only [mem_cyclicShift_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← Algebra.smul_def]
    exact V.smul_mem c hv
  · intro hx
    refine ⟨c⁻¹ • x, V.smul_mem c⁻¹ hx, ?_⟩
    rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc, one_smul]

lemma finrank_cyclicShift {α : E} (hα : α ≠ 0) (V : Submodule F E) :
    Module.finrank F (cyclicShift α V) = Module.finrank F V := by
  have hinj : Function.Injective (LinearMap.mulLeft F α) := by
    intro x y hxy
    exact mul_left_cancel₀ hα hxy
  rw [cyclicShift_def]
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft F α) hinj V).finrank_eq.symm

/-- A subspace code $C$ in $E$ over $F$ is *cyclic* if it is closed under nonzero cyclic
shifts. -/
def IsCyclicSubspaceCode (C : Set (Submodule F E)) : Prop :=
  ∀ α : E, α ≠ 0 → ∀ V ∈ C, cyclicShift α V ∈ C

lemma isCyclicSubspaceCode_def (C : Set (Submodule F E)) :
    IsCyclicSubspaceCode C = (∀ α : E, α ≠ 0 → ∀ V ∈ C, cyclicShift α V ∈ C) := by rfl

@[simp]
lemma isCyclicSubspaceCode_iff {C : Set (Submodule F E)} :
    IsCyclicSubspaceCode C ↔ ∀ α : E, α ≠ 0 → ∀ V ∈ C, cyclicShift α V ∈ C :=
  Iff.rfl

/-- The cyclic orbit $\{\alpha V : \alpha \in E^\times\}$ of an $F$-subspace $V \subseteq E$. -/
def cyclicOrbit (V : Submodule F E) : Set (Submodule F E) :=
  {W | ∃ α : E, α ≠ 0 ∧ W = cyclicShift α V}

lemma cyclicOrbit_def (V : Submodule F E) :
    cyclicOrbit V = {W | ∃ α : E, α ≠ 0 ∧ W = cyclicShift α V} := by rfl

@[simp]
lemma mem_cyclicOrbit_iff {V W : Submodule F E} :
    W ∈ cyclicOrbit V ↔ ∃ α : E, α ≠ 0 ∧ W = cyclicShift α V :=
  Iff.rfl

lemma self_mem_cyclicOrbit (V : Submodule F E) : V ∈ cyclicOrbit V :=
  ⟨1, one_ne_zero, (cyclicShift_one V).symm⟩

lemma isCyclicSubspaceCode_cyclicOrbit (V : Submodule F E) :
    IsCyclicSubspaceCode (cyclicOrbit V) := by
  intro α hα W hW
  obtain ⟨β, hβ, rfl⟩ := mem_cyclicOrbit_iff.mp hW
  exact ⟨α * β, mul_ne_zero hα hβ, (cyclicShift_mul α β V).symm⟩

lemma isConstantDimCode_cyclicOrbit (V : Submodule F E) :
    SubspaceCode.IsConstantDimCode (Module.finrank F V) (cyclicOrbit V) := by
  rw [SubspaceCode.isConstantDimCode_iff]
  intro W hW
  obtain ⟨α, hα, rfl⟩ := mem_cyclicOrbit_iff.mp hW
  exact finrank_cyclicShift hα V

/-- A subspace code $C$ has *exact minimum distance* $d$ if every pair of distinct codewords has
distance at least $d$ and some pair of distinct codewords achieves distance $d$. -/
def HasExactMinDist {V : Type*} [AddCommGroup V] [Module F V]
    (d : ℕ) (C : Set (Submodule F V)) : Prop :=
  SubspaceCode.IsMinDistCode d C ∧
    ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = d

lemma hasExactMinDist_def {V : Type*} [AddCommGroup V] [Module F V]
    (d : ℕ) (C : Set (Submodule F V)) :
    HasExactMinDist d C =
      (SubspaceCode.IsMinDistCode d C ∧
        ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = d) := by rfl

@[simp]
lemma hasExactMinDist_iff {V : Type*} [AddCommGroup V] [Module F V]
    {d : ℕ} {C : Set (Submodule F V)} :
    HasExactMinDist d C ↔
      SubspaceCode.IsMinDistCode d C ∧
        ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ SubspaceCode.subspaceDist U W = d :=
  Iff.rfl

end CyclicCodeDefs

section TrautmannConjecture

/-- Trautmann's conjecture on cyclic constant-dimension subspace codes: for every $k \ge 2$ with
$2k \le [E : F]$, there exists a cyclic constant-dimension-$k$ subspace code in $E$ over $F$ of
size $(|F|^{[E:F]} - 1) / (|F| - 1)$ and exact minimum distance $2k - 2$. -/
def TrautmannCyclicCodeConjecture (F E : Type*) [Field F] [Fintype F]
    [Field E] [Algebra F E] (k : ℕ) : Prop :=
  2 ≤ k → 2 * k ≤ Module.finrank F E →
    ∃ C : Set (Submodule F E),
      IsCyclicSubspaceCode C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      C.ncard = (Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F - 1) ∧
      HasExactMinDist (2 * k - 2) C

lemma trautmannCyclicCodeConjecture_def (F E : Type*) [Field F] [Fintype F]
    [Field E] [Algebra F E] (k : ℕ) :
    TrautmannCyclicCodeConjecture F E k =
      (2 ≤ k → 2 * k ≤ Module.finrank F E →
        ∃ C : Set (Submodule F E),
          IsCyclicSubspaceCode C ∧
          SubspaceCode.IsConstantDimCode k C ∧
          C.ncard = (Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F - 1) ∧
          HasExactMinDist (2 * k - 2) C) := by rfl

end TrautmannConjecture

section SubspaceGapTheory

/-- The linear coefficient of the subspace polynomial $P_V$ is always nonzero (since $P_V$ is
separable and vanishes at $0$). -/
lemma subspacePolynomial_coeff_one_ne_zero {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] (V : Submodule F E) :
    V.subspacePolynomial.coeff 1 ≠ 0 := by
  intro h1
  have hsep : IsCoprime V.subspacePolynomial (Polynomial.derivative V.subspacePolynomial) :=
    V.separable_subspacePolynomial
  obtain ⟨a, b, hab⟩ := hsep
  have hP0 : V.subspacePolynomial.eval 0 = 0 :=
    V.eval_subspacePolynomial_eq_zero_iff.mpr V.zero_mem
  have hD0 : (Polynomial.derivative V.subspacePolynomial).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, h1]
    simp
  have h01 := congrArg (Polynomial.eval (0 : E)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hP0, hD0, mul_zero,
    add_zero] at h01
  exact zero_ne_one h01

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- The gap of a subspace $V \subseteq E$ over $F$: if $P_V(X) = X^{q^k} + \sum_{j=0}^i \alpha_j
X^{q^j}$ with $\alpha_i \ne 0$ ($i < k = \dim_F V$), then $\mathrm{gap}(V) = k - i$ (and $0$
when $V = \{0\}$). -/
noncomputable def subspaceGap (V : Submodule F E) : ℕ :=
  Module.finrank F V -
    sSup {j : ℕ | j < Module.finrank F V ∧
      V.subspacePolynomial.coeff (Fintype.card F ^ j) ≠ 0}

lemma subspaceGap_def (V : Submodule F E) :
    subspaceGap V =
      Module.finrank F V -
        sSup {j : ℕ | j < Module.finrank F V ∧
          V.subspacePolynomial.coeff (Fintype.card F ^ j) ≠ 0} := by rfl

private lemma coeff_eq_zero_of_gt_subspaceGap {V : Submodule F E} {m : ℕ}
    (hk : 1 ≤ Module.finrank F V)
    (hm_gt : Fintype.card F ^ (Module.finrank F V - subspaceGap V) < m)
    (hm_lt : m < Fintype.card F ^ Module.finrank F V) :
    V.subspacePolynomial.coeff m = 0 := by
  by_contra hne
  have hlin := V.isQLinearized_subspacePolynomial
  rw [Polynomial.isQLinearized_iff] at hlin
  obtain ⟨j, rfl⟩ := hlin m hne
  rw [Nat.card_eq_fintype_card] at *
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hjk : j < Module.finrank F V := (Nat.pow_lt_pow_iff_right hq).mp hm_lt
  set S : Set ℕ := {i : ℕ | i < Module.finrank F V ∧
    V.subspacePolynomial.coeff (Fintype.card F ^ i) ≠ 0}
  have hS_ne : S.Nonempty := ⟨0, hk, by rw [pow_zero]; exact subspacePolynomial_coeff_one_ne_zero V⟩
  have hS_bdd : BddAbove S := ⟨Module.finrank F V, fun _ hi => hi.1.le⟩
  have hj_le : j ≤ sSup S := le_csSup hS_bdd ⟨hjk, hne⟩
  have hmax_lt : sSup S < Module.finrank F V := (Nat.sSup_mem hS_ne hS_bdd).1
  have hgap : subspaceGap V = Module.finrank F V - sSup S := rfl
  have hj_le' : j ≤ Module.finrank F V - subspaceGap V := by omega
  have hpow_le : Fintype.card F ^ j ≤ Fintype.card F ^ (Module.finrank F V - subspaceGap V) :=
    Nat.pow_le_pow_right hq.le hj_le'
  omega

/-- The gap of a subspace $V$ of dimension $k \ge 2$ whose subspace polynomial is a $q$-linearized
trinomial $X^{q^k} - b X^q - a X$ with $b \ne 0$ equals $k - 1$. -/
lemma subspaceGap_of_trinomial {V : Submodule F E} {k : ℕ} (hk : 2 ≤ k)
    (hdim : Module.finrank F V = k) {a b : E} (hb : b ≠ 0)
    (hP : V.subspacePolynomial = frobeniusTrinomialPoly F k a b) :
    subspaceGap V = k - 1 := by
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hcoeff : ∀ j : ℕ, j < k →
      V.subspacePolynomial.coeff (q ^ j) =
        if j = 1 then -b else if j = 0 then -a else 0 := by
    intro j hj
    rw [hP, frobeniusTrinomialPoly_def]
    change (Polynomial.X ^ (q ^ k) - Polynomial.C b * Polynomial.X ^ q -
        Polynomial.C a * Polynomial.X).coeff (q ^ j) = _
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X]
    have hjk : q ^ j ≠ q ^ k := ne_of_lt (Nat.pow_lt_pow_right hq hj)
    simp only [hjk, ↓reduceIte]
    by_cases hj1 : j = 1
    · subst hj1
      have hq1 : (1 : ℕ) ≠ q := by omega
      simp [hq1]
    · by_cases hj0 : j = 0
      · subst hj0
        have hq1 : (1 : ℕ) ≠ q := by omega
        simp [hq1]
      · have hne_q : q ^ j ≠ q := by
          intro h
          have : q ^ j = q ^ 1 := by simpa using h
          exact hj1 (Nat.pow_right_injective hq this)
        have hne_1 : (1 : ℕ) ≠ q ^ j := by
          intro h
          have : q ^ 0 = q ^ j := by simpa using h
          exact hj0 (Nat.pow_right_injective hq this).symm
        simp [hj1, hj0, hne_q, hne_1]
  set S : Set ℕ := {j : ℕ | j < Module.finrank F V ∧
    V.subspacePolynomial.coeff (Fintype.card F ^ j) ≠ 0}
  have h1mem : 1 ∈ S := by
    refine ⟨by omega, ?_⟩
    change V.subspacePolynomial.coeff (q ^ 1) ≠ 0
    rw [hcoeff 1 (by omega)]
    simp [hb]
  have hS_bdd : BddAbove S := ⟨Module.finrank F V, fun _ hj => hj.1.le⟩
  have hmax : sSup S = 1 := by
    apply le_antisymm
    · refine csSup_le ⟨1, h1mem⟩ fun j hj => ?_
      have hjr : j < k := hdim ▸ hj.1
      have hnz : V.subspacePolynomial.coeff (q ^ j) ≠ 0 := hj.2
      rw [hcoeff j hjr] at hnz
      by_contra hgt
      have hne1 : j ≠ 1 := by omega
      have hne0 : j ≠ 0 := by omega
      simp [hne1, hne0] at hnz
    · exact le_csSup hS_bdd h1mem
  rw [subspaceGap_def]
  change Module.finrank F V - sSup S = k - 1
  rw [hmax, hdim]

/-- Distance lower bound via subspace gaps: any two distinct $k$-dimensional subspaces $U, V$
($k \ge 1$) satisfy $d(U, V) \ge 2 \min(\mathrm{gap}(U), \mathrm{gap}(V))$. -/
theorem subspaceDist_ge_two_mul_min_gap {k : ℕ} (hk : 1 ≤ k) {U V : Submodule F E}
    (hU : Module.finrank F U = k) (hV : Module.finrank F V = k) (hne : U ≠ V) :
    2 * min (subspaceGap U) (subspaceGap V) ≤ SubspaceCode.subspaceDist U V := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  set g := min (subspaceGap U) (subspaceGap V)
  set P : Polynomial E := U.subspacePolynomial - V.subspacePolynomial
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hne
    have heq : U.subspacePolynomial = V.subspacePolynomial := sub_eq_zero.mp h0
    ext x
    rw [← U.eval_subspacePolynomial_eq_zero_iff, heq, V.eval_subspacePolynomial_eq_zero_iff]
  have hU_deg : U.subspacePolynomial.natDegree = q ^ k := by
    rw [U.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hU]
  have hV_deg : V.subspacePolynomial.natDegree = q ^ k := by
    rw [V.natDegree_subspacePolynomial, Nat.card_eq_fintype_card, hV]
  have hP_deg : P.natDegree ≤ q ^ (k - g) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp only [P]
    rw [Polynomial.coeff_sub, sub_eq_zero]
    rcases lt_trichotomy m (q ^ k) with hlt | rfl | hgt
    · have hU0 : U.subspacePolynomial.coeff m = 0 := by
        apply coeff_eq_zero_of_gt_subspaceGap (by omega) _ (by rwa [hU])
        rw [hU]
        exact lt_of_le_of_lt
          (Nat.pow_le_pow_right hq.le (Nat.sub_le_sub_left (min_le_left _ _) k)) hm
      have hV0 : V.subspacePolynomial.coeff m = 0 := by
        apply coeff_eq_zero_of_gt_subspaceGap (by omega) _ (by rwa [hV])
        rw [hV]
        exact lt_of_le_of_lt
          (Nat.pow_le_pow_right hq.le (Nat.sub_le_sub_left (min_le_right _ _) k)) hm
      rw [hU0, hV0]
    · rw [← hU_deg, U.monic_subspacePolynomial.coeff_natDegree,
        hU_deg, ← hV_deg, V.monic_subspacePolynomial.coeff_natDegree]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hU_deg]; exact hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hV_deg]; exact hgt)]
  have hcard_inf : Fintype.card ↥(U ⊓ V) ≤ P.natDegree := by
    let f : ↥(U ⊓ V) → P.roots.toFinset := fun x =>
      ⟨x.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
        dsimp only [P]
        rw [Polynomial.IsRoot, Polynomial.eval_sub,
          U.eval_subspacePolynomial_eq_zero_iff.mpr x.2.1,
          V.eval_subspacePolynomial_eq_zero_iff.mpr x.2.2, sub_self]))⟩
    have hf_inj : Function.Injective f := fun x y hxy =>
      Subtype.ext (congrArg (Subtype.val : P.roots.toFinset → E) hxy)
    calc Fintype.card ↥(U ⊓ V)
        ≤ Fintype.card P.roots.toFinset := Fintype.card_le_of_injective f hf_inj
      _ = P.roots.toFinset.card := Fintype.card_coe _
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hpow_le : q ^ Module.finrank F ↥(U ⊓ V) ≤ q ^ (k - g) := by
    have hcard_pow : Fintype.card ↥(U ⊓ V) = q ^ Module.finrank F ↥(U ⊓ V) := by
      simpa only [Nat.card_eq_fintype_card] using
        Module.card_eq_pow_finrank (K := F) (V := ↥(U ⊓ V))
    exact hcard_pow ▸ hcard_inf.trans hP_deg
  have hfin_le : Module.finrank F ↥(U ⊓ V) ≤ k - g :=
    (Nat.pow_le_pow_iff_right hq).mp hpow_le
  have hgap_le : g ≤ k := by
    have hU_le : subspaceGap U ≤ k := by
      rw [subspaceGap_def, hU]
      exact Nat.sub_le _ _
    exact le_trans (min_le_left _ _) hU_le
  rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hU hV]
  omega

/-- Subspace polynomial of a nonzero cyclic shift:
$P_{\alpha V}(X) = \alpha^{q^k} P_V(\alpha^{-1} X)$ where $k = \dim_F V$. -/
theorem subspacePolynomial_cyclicShift {α : E} (hα : α ≠ 0) (V : Submodule F E) :
    (cyclicShift α V).subspacePolynomial =
      Polynomial.C (α ^ (Fintype.card F ^ Module.finrank F V)) *
        V.subspacePolynomial.comp (Polynomial.C α⁻¹ * Polynomial.X) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  rw [(cyclicShift α V).subspacePolynomial_eq_prod, V.subspacePolynomial_eq_prod]
  let e : V ≃ cyclicShift α V :=
    { toFun := fun v => ⟨α * v.1, mem_cyclicShift_iff.mpr ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w => ⟨α⁻¹ * w.1, by
        obtain ⟨v, hv, hvw⟩ := mem_cyclicShift_iff.mp w.2
        rw [← hvw, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        exact hv⟩
      left_inv := fun v => by ext; simp [hα]
      right_inv := fun w => by ext; simp [hα] }
  rw [← Fintype.prod_equiv e (fun v => Polynomial.X - Polynomial.C (α * v.1))
    (fun w => Polynomial.X - Polynomial.C (w : E)) (fun _ => rfl)]
  have hfac : ∀ v : V,
      Polynomial.X - Polynomial.C (α * v.1) =
        Polynomial.C α *
          (Polynomial.X - Polynomial.C v.1).comp (Polynomial.C α⁻¹ * Polynomial.X) := by
    intro v
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul, ← map_mul]
  rw [Finset.prod_congr rfl (fun v _ => hfac v), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← map_pow, ← Polynomial.prod_comp]
  have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V := by
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := V)
  rw [hcardV]

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (P : Polynomial R) (d : R) (m : ℕ) :
    (P.comp (Polynomial.C d * Polynomial.X)).coeff m = P.coeff m * d ^ m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = m
    · subst h; simp
    · simp [Ne.symm h]

private lemma coeff_subspacePolynomial_cyclicShift {α : E} (hα : α ≠ 0) (V : Submodule F E)
    {m : ℕ} (hm : m ≤ Fintype.card F ^ Module.finrank F V) :
    (cyclicShift α V).subspacePolynomial.coeff m =
      α ^ (Fintype.card F ^ Module.finrank F V - m) * V.subspacePolynomial.coeff m := by
  rw [subspacePolynomial_cyclicShift hα V, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
  have hpow : α ^ (Fintype.card F ^ Module.finrank F V) * (α⁻¹) ^ m =
      α ^ (Fintype.card F ^ Module.finrank F V - m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, mul_one]
  calc α ^ (Fintype.card F ^ Module.finrank F V) * (V.subspacePolynomial.coeff m * (α⁻¹) ^ m)
      = (α ^ (Fintype.card F ^ Module.finrank F V) * (α⁻¹) ^ m) *
          V.subspacePolynomial.coeff m := by ring
    _ = α ^ (Fintype.card F ^ Module.finrank F V - m) * V.subspacePolynomial.coeff m := by
        rw [hpow]

/-- A nonzero cyclic shift preserves the gap of a subspace. -/
theorem subspaceGap_cyclicShift {α : E} (hα : α ≠ 0) (V : Submodule F E) :
    subspaceGap (cyclicShift α V) = subspaceGap V := by
  rw [subspaceGap_def, subspaceGap_def, finrank_cyclicShift hα V]
  congr 2
  ext j
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hjlt, hnz⟩
    refine ⟨hjlt, ?_⟩
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hle : Fintype.card F ^ j ≤ Fintype.card F ^ Module.finrank F V :=
      Nat.pow_le_pow_right hq.le hjlt.le
    rw [coeff_subspacePolynomial_cyclicShift hα V hle] at hnz
    exact (mul_ne_zero_iff_left (pow_ne_zero _ hα)).mp hnz
  · rintro ⟨hjlt, hnz⟩
    refine ⟨hjlt, ?_⟩
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hle : Fintype.card F ^ j ≤ Fintype.card F ^ Module.finrank F V :=
      Nat.pow_le_pow_right hq.le hjlt.le
    rw [coeff_subspacePolynomial_cyclicShift hα V hle]
    exact mul_ne_zero (pow_ne_zero _ hα) hnz

private lemma gcd_pow_sub_one {q : ℕ} (hq : 1 ≤ q) :
    ∀ a b : ℕ, Nat.gcd (q ^ a - 1) (q ^ b - 1) = q ^ Nat.gcd a b - 1 := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      simp
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      have hrem_lt : a % b < b := Nat.mod_lt a hb_pos
      have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
      have hdvd : q ^ b - 1 ∣ q ^ a - q ^ (a % b) := by
        have h1 : q ^ a - q ^ (a % b) = q ^ (a % b) * ((q ^ b) ^ (a / b) - 1) := by
          rw [← pow_mul, Nat.mul_sub_left_distrib, mul_one, ← pow_add, add_comm, ← hdiv]
        rw [h1]
        have h2 : q ^ b - 1 ∣ (q ^ b) ^ (a / b) - 1 := by
          simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ b) 1 (a / b)
        exact dvd_mul_of_dvd_right h2 _
      obtain ⟨c, hc⟩ := hdvd
      have hle_pow : q ^ (a % b) ≤ q ^ a := Nat.pow_le_pow_right hq (Nat.mod_le a b)
      have h1_le_rem : 1 ≤ q ^ (a % b) := Nat.one_le_pow _ _ hq
      have hdecomp : q ^ a - 1 = (q ^ (a % b) - 1) + (q ^ b - 1) * c := by omega
      have hgcd_step :
          Nat.gcd (q ^ a - 1) (q ^ b - 1) = Nat.gcd (q ^ b - 1) (q ^ (a % b) - 1) := by
        rw [hdecomp, mul_comm (q ^ b - 1) c, Nat.gcd_add_mul_right_left, Nat.gcd_comm]
      rw [hgcd_step, ih (a % b) hrem_lt b, Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a,
        Nat.gcd_comm]

private def cyclicStab (V : Submodule F E) : Subgroup Eˣ where
  carrier := {u : Eˣ | cyclicShift (u : E) V = V}
  one_mem' := cyclicShift_one V
  mul_mem' := by
    intro u v hu hv
    change cyclicShift ((u : E) * (v : E)) V = V
    rw [cyclicShift_mul, hv, hu]
  inv_mem' := by
    intro u hu
    change cyclicShift ((u⁻¹ : Eˣ) : E) V = V
    calc cyclicShift ((u⁻¹ : Eˣ) : E) V
        = cyclicShift ((u⁻¹ : Eˣ) : E) (cyclicShift (u : E) V) := by rw [hu]
      _ = cyclicShift (((u⁻¹ : Eˣ) : E) * (u : E)) V := (cyclicShift_mul _ _ V).symm
      _ = cyclicShift (1 : E) V := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = V := cyclicShift_one V

private lemma cyclicOrbit_ncard_mul_stab (V : Submodule F E) :
    (cyclicOrbit V).ncard * Nat.card (cyclicStab (F := F) V) =
      Fintype.card F ^ Module.finrank F E - 1 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let H := cyclicStab (F := F) V
  let f : Eˣ ⧸ H → cyclicOrbit V :=
    Quotient.lift (fun u : Eˣ => ⟨cyclicShift (u : E) V, ⟨(u : E), u.ne_zero, rfl⟩⟩) (by
      intro u v hrel
      have hmem : u⁻¹ * v ∈ H := (QuotientGroup.leftRel_apply).mp hrel
      ext1
      change cyclicShift (u : E) V = cyclicShift (v : E) V
      calc cyclicShift (u : E) V
          = cyclicShift (u : E) (cyclicShift ((u⁻¹ * v : Eˣ) : E) V) := by rw [hmem]
        _ = cyclicShift ((u : E) * ((u⁻¹ * v : Eˣ) : E)) V := (cyclicShift_mul _ _ V).symm
        _ = cyclicShift (v : E) V := by rw [← Units.val_mul, mul_inv_cancel_left])
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun u v huv => ?_) hxy
      apply QuotientGroup.eq.mpr
      change cyclicShift ((u⁻¹ * v : Eˣ) : E) V = V
      have hshift : cyclicShift (u : E) V = cyclicShift (v : E) V := congrArg Subtype.val huv
      rw [Units.val_mul, cyclicShift_mul, ← hshift, ← cyclicShift_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, cyclicShift_one]
    · rintro ⟨W, α, hα, rfl⟩
      exact ⟨QuotientGroup.mk (Units.mk0 α hα), rfl⟩
  have hncard : (cyclicOrbit V).ncard = Nat.card (Eˣ ⧸ H) := by
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    have heq : Fintype.card (cyclicOrbit V) = Fintype.card (cyclicOrbit V).toFinset :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => (Set.mem_toFinset).symm)
    rw [← heq, Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.ofBijective f hf_bij)).symm
  rw [hncard]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hlag
  have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
  rw [← hcardE, hlag]

private lemma card_cyclicOrbit_le (V : Submodule F E) :
    (cyclicOrbit V).ncard ≤
      (Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F - 1) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let H := cyclicStab (F := F) V
  let emb : Fˣ → H := fun c =>
    ⟨Units.map (algebraMap F E : F →* E) c, by
      change cyclicShift (algebraMap F E c.1) V = V
      exact cyclicShift_algebraMap c.ne_zero V⟩
  have hemb_inj : Function.Injective emb := by
    intro c₁ c₂ h
    ext
    exact (algebraMap F E).injective (congrArg (fun x : H => (x.1 : E)) h)
  have hle_stab : Fintype.card F - 1 ≤ Nat.card H := by
    rw [← Fintype.card_units, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective emb hemb_inj
  have hpos_q : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  have hmul := cyclicOrbit_ncard_mul_stab V
  calc (cyclicOrbit V).ncard
      = (Fintype.card F ^ Module.finrank F E - 1) / Nat.card H :=
        Nat.eq_div_of_mul_eq_left (lt_of_lt_of_le hpos_q hle_stab).ne' hmul
    _ ≤ (Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F - 1) :=
        Nat.div_le_div_left hle_stab hpos_q

private lemma cyclicStab_pow_eq_one_of_coeff_ne_zero {V : Submodule F E} {h : ℕ}
    (hhk : h < Module.finrank F V)
    (hcoeff : V.subspacePolynomial.coeff (Fintype.card F ^ h) ≠ 0)
    {u : Eˣ} (hu : u ∈ cyclicStab (F := F) V) :
    u ^ (Fintype.card F ^ Nat.gcd h (Module.finrank F E) - 1) = 1 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set q := Fintype.card F
  set k := Module.finrank F V
  set n := Module.finrank F E
  have hq : 1 < q := Fintype.one_lt_card
  have hPeq : (cyclicShift (u : E) V).subspacePolynomial = V.subspacePolynomial := by
    rw [hu]
  have h1_le_qk : 1 ≤ q ^ k := Nat.one_le_pow k q hq.le
  have hqh_le_qk : q ^ h ≤ q ^ k := Nat.pow_le_pow_right hq.le hhk.le
  have h1_le_qh : 1 ≤ q ^ h := Nat.one_le_pow h q hq.le
  have hpow1 : u ^ (q ^ k - 1) = 1 := by
    have hc := congrArg (fun P : Polynomial E => P.coeff 1) hPeq
    rw [coeff_subspacePolynomial_cyclicShift u.ne_zero V h1_le_qk] at hc
    have h1 : (u : E) ^ (q ^ k - 1) = 1 :=
      mul_right_cancel₀ (subspacePolynomial_coeff_one_ne_zero V) (by rw [hc, one_mul])
    exact Units.ext (by simpa using h1)
  have hpowh : u ^ (q ^ k - q ^ h) = 1 := by
    have hc := congrArg (fun P : Polynomial E => P.coeff (q ^ h)) hPeq
    rw [coeff_subspacePolynomial_cyclicShift u.ne_zero V hqh_le_qk] at hc
    have h1 : (u : E) ^ (q ^ k - q ^ h) = 1 :=
      mul_right_cancel₀ hcoeff (by rw [hc, one_mul])
    exact Units.ext (by simpa using h1)
  have hu_h : u ^ (q ^ h - 1) = 1 := by
    have hadd : (q ^ k - q ^ h) + (q ^ h - 1) = q ^ k - 1 := by omega
    calc u ^ (q ^ h - 1)
        = u ^ (q ^ k - q ^ h) * u ^ (q ^ h - 1) := by rw [hpowh, one_mul]
      _ = u ^ ((q ^ k - q ^ h) + (q ^ h - 1)) := (pow_add u _ _).symm
      _ = u ^ (q ^ k - 1) := by rw [hadd]
      _ = 1 := hpow1
  have hu_n : u ^ (q ^ n - 1) = 1 := by
    have hcard : Fintype.card Eˣ = q ^ n - 1 := by
      rw [Fintype.card_units]
      have hcardE : Fintype.card E = q ^ n := by
        simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
      rw [hcardE]
    rw [← hcard]
    exact pow_card_eq_one
  have hdvd : orderOf u ∣ q ^ Nat.gcd h n - 1 := by
    rw [← gcd_pow_sub_one hq.le h n]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu_h) (orderOf_dvd_of_pow_eq_one hu_n)
  exact orderOf_dvd_iff_pow_eq_one.mp hdvd

/-- Orbit-size lower bound via subspace polynomials: if $P_V$ has a nonzero $X^{q^h}$ coefficient
for some $1 \le h < \dim_F V$, then $V$ has at least $(q^n - 1)/(q^{\gcd(h, n)} - 1)$ distinct
cyclic shifts. -/
theorem card_cyclicOrbit_ge_of_coeff_ne_zero {V : Submodule F E} {h : ℕ}
    (hh1 : 1 ≤ h) (hhk : h < Module.finrank F V)
    (hcoeff : V.subspacePolynomial.coeff (Fintype.card F ^ h) ≠ 0) :
    (Fintype.card F ^ Module.finrank F E - 1) /
        (Fintype.card F ^ Nat.gcd h (Module.finrank F E) - 1) ≤
      (cyclicOrbit V).ncard := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set q := Fintype.card F
  set n := Module.finrank F E
  set t := Nat.gcd h n
  have hq : 1 < q := Fintype.one_lt_card
  have hn_pos : 0 < n := Module.finrank_pos
  have ht_pos : 0 < t := Nat.gcd_pos_of_pos_left n (by omega)
  have hqt_pos : 0 < q ^ t - 1 := by
    have : 1 < q ^ t := one_lt_pow₀ hq ht_pos.ne'
    omega
  let H := cyclicStab (F := F) V
  let Q : Polynomial E := Polynomial.X ^ (q ^ t - 1) - 1
  have hQ_deg : Q.natDegree = q ^ t - 1 := by
    have hlt : (1 : Polynomial E).natDegree <
        (Polynomial.X ^ (q ^ t - 1) : Polynomial E).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hqt_pos
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg
    omega
  let emb : H → Q.roots.toFinset := fun u =>
    ⟨(u.1 : E), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (by
      dsimp only [Q]
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero]
      have h1 := cyclicStab_pow_eq_one_of_coeff_ne_zero hhk hcoeff u.2
      exact congrArg Units.val h1))⟩
  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ hu
    ext1
    exact Units.ext (congrArg Subtype.val hu)
  have hH_le : Nat.card H ≤ q ^ t - 1 := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card H
        ≤ Fintype.card Q.roots.toFinset := Fintype.card_le_of_injective emb hemb_inj
      _ = Q.roots.toFinset.card := Fintype.card_coe _
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = q ^ t - 1 := hQ_deg
  have hH_pos : 0 < Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
  have hmul := cyclicOrbit_ncard_mul_stab V
  calc (q ^ n - 1) / (q ^ t - 1)
      ≤ (q ^ n - 1) / Nat.card H := Nat.div_le_div_left hH_le hH_pos
    _ = (cyclicOrbit V).ncard := (Nat.eq_div_of_mul_eq_left hH_pos.ne' hmul).symm

end SubspaceGapTheory

section TrinomialCyclicCodes

private lemma mem_range_algebraMap_of_pow_card_sub_one_eq_one {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {α : L} (hα : α ^ (Fintype.card F - 1) = 1) :
    α ∈ Set.range (algebraMap F L) := by
  classical
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq1 : 0 < q - 1 := by omega
  let Q : Polynomial L := Polynomial.X ^ (q - 1) - 1
  have hQ_deg : Q.natDegree = q - 1 := by
    have hlt : (1 : Polynomial L).natDegree <
        (Polynomial.X ^ (q - 1) : Polynomial L).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hq1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  let S : Finset L := (Finset.univ : Finset Fˣ).image (fun c : Fˣ => algebraMap F L c.1)
  have hS_sub : S ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr ?_)
    dsimp only [Q]
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← map_pow, sub_eq_zero]
    have hc : (c : F) ^ (q - 1) = 1 := by
      have h1 : c ^ Fintype.card Fˣ = 1 := pow_card_eq_one
      rw [Fintype.card_units] at h1
      exact congrArg Units.val h1
    rw [hc, map_one]
  have hS_card : S.card = q - 1 := by
    have hinj : Function.Injective (fun c : Fˣ => algebraMap F L c.1) :=
      fun c₁ c₂ h => Units.ext ((algebraMap F L).injective h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units]
  have hroots_le : Q.roots.toFinset.card ≤ q - 1 :=
    (Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hQ_deg.le)
  have hSeq : S = Q.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hα_mem : α ∈ Q.roots.toFinset := by
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr ?_)
    dsimp only [Q]
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hα, sub_self]
  rw [← hSeq] at hα_mem
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hα_mem
  exact ⟨c.1, rfl⟩

private lemma subspacePolynomial_map_ker_frobeniusTrinomial {F E L : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Field L] [Finite L] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] {k : ℕ} (hk : 2 ≤ k) {a b : E}
    (hker : Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) k a b)) = k) :
    let V := LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) k a b)
    let VL := V.map (IsScalarTower.toAlgHom F E L).toLinearMap
    Module.finrank F VL = k ∧
      VL.subspacePolynomial =
        frobeniusTrinomialPoly F k (algebraMap E L a) (algebraMap E L b) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  intro V VL
  have hinj : Function.Injective (IsScalarTower.toAlgHom F E L).toLinearMap :=
    (IsScalarTower.toAlgHom F E L).toRingHom.injective
  have hdim : Module.finrank F VL = k := by
    rw [← hker]
    exact (Submodule.equivMapOfInjective
      (IsScalarTower.toAlgHom F E L).toLinearMap hinj V).finrank_eq.symm
  refine ⟨hdim, ?_⟩
  set P := frobeniusTrinomialPoly F k (algebraMap E L a) (algebraMap E L b)
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq_lt : q < q ^ k := by
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ k := Nat.pow_lt_pow_right hq (by omega)
  have hlow : (Polynomial.C (algebraMap E L b) * Polynomial.X ^ q +
      Polynomial.C (algebraMap E L a) * Polynomial.X).natDegree < q ^ k := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by rw [Polynomial.natDegree_X_pow]; exact hq_lt)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by rw [Polynomial.natDegree_X]; exact lt_trans hq hq_lt)
  have hP_sub : P = Polynomial.X ^ (q ^ k) -
      (Polynomial.C (algebraMap E L b) * Polynomial.X ^ q +
        Polynomial.C (algebraMap E L a) * Polynomial.X) := by
    dsimp only [P]; rw [frobeniusTrinomialPoly_def]; ring
  have hP_deg_lt : (Polynomial.C (algebraMap E L b) * Polynomial.X ^ q +
      Polynomial.C (algebraMap E L a) * Polynomial.X).degree <
      (Polynomial.X ^ (q ^ k) : Polynomial L).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlow)
  have hP_monic : P.Monic := by
    rw [hP_sub]
    exact (Polynomial.monic_X_pow (q ^ k)).sub_of_left hP_deg_lt
  have hP_deg : P.natDegree = Fintype.card F ^ k := by
    have hlt_deg : (Polynomial.C (algebraMap E L b) * Polynomial.X ^ q +
        Polynomial.C (algebraMap E L a) * Polynomial.X).natDegree <
        (Polynomial.X ^ (q ^ k) : Polynomial L).natDegree := by
      rwa [Polynomial.natDegree_X_pow]
    rw [hP_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg,
      Polynomial.natDegree_X_pow]
  have hprod_VL : (∏ w : VL, (Polynomial.X - Polynomial.C (w : L))) =
      ∏ x ∈ Finset.univ.filter (fun x : L => x ∈ VL), (Polynomial.X - Polynomial.C x) :=
    Finset.prod_bij (fun w _ => (w : L))
      (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hdvd : VL.subspacePolynomial ∣ P := by
    rw [VL.subspacePolynomial_eq_prod, hprod_VL]
    refine Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy => Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy)
      fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp (Finset.mem_filter.mp hx).2
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    dsimp only [P]
    rw [frobeniusTrinomialPoly_eval]
    change (algebraMap E L v) ^ (q ^ k) - algebraMap E L b * (algebraMap E L v) ^ q -
        algebraMap E L a * algebraMap E L v = 0
    have hv0 := LinearMap.mem_ker.mp hv
    rw [sigmaTrinomial_apply, frobeniusAlgEquiv_apply, frobeniusAlgEquiv_pow_apply] at hv0
    have hmap := congrArg (algebraMap E L) hv0
    simp only [map_sub, map_add, map_mul, map_pow, map_zero] at hmap
    linear_combination -hmap
  obtain ⟨Q, hQ⟩ := hdvd
  have hS_monic := VL.monic_subspacePolynomial
  have hQ_ne : Q ≠ 0 := fun h0 => hP_monic.ne_zero (by rw [hQ, h0, mul_zero])
  have hQ_deg : Q.natDegree = 0 := by
    have hmul := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hS_monic.ne_zero hQ_ne, hP_deg,
      VL.natDegree_subspacePolynomial, hdim, Nat.card_eq_fintype_card] at hmul
    omega
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hS_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, Polynomial.leadingCoeff_C] at hQ_lc
  rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, hQ_lc, map_one, mul_one]

private lemma exists_cyclicShift_dist_eq_of_coeff_one {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {W : Submodule F L} {k : ℕ} (hk : 2 ≤ k)
    (hdim : Module.finrank F W = k)
    (hcoeff1 : W.subspacePolynomial.coeff (Fintype.card F ^ 1) ≠ 0)
    (hmin : SubspaceCode.IsMinDistCode (2 * k - 2) (cyclicOrbit W)) :
    ∃ U ∈ cyclicOrbit W, ∃ V ∈ cyclicOrbit W, U ≠ V ∧
      SubspaceCode.subspaceDist U V = 2 * k - 2 := by
  classical
  let B := Module.finBasisOfFinrankEq F W hdim
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let v₁ : L := (B i0).1
  let v₂ : L := (B i1).1
  have hv₁_mem : v₁ ∈ W := (B i0).2
  have hv₂_mem : v₂ ∈ W := (B i1).2
  have hlin : LinearIndependent F (fun i : Fin k => (B i).1) :=
    B.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv₁_ne : v₁ ≠ 0 := hlin.ne_zero i0
  have hv₂_ne : v₂ ≠ 0 := hlin.ne_zero i1
  let α : L := v₁ * v₂⁻¹
  have hα : α ≠ 0 := mul_ne_zero hv₁_ne (inv_ne_zero hv₂_ne)
  have hshift_ne : cyclicShift α W ≠ W := by
    intro heq
    let u : Lˣ := Units.mk0 α hα
    have hu_mem : u ∈ cyclicStab (F := F) W := heq
    have hu_pow := cyclicStab_pow_eq_one_of_coeff_ne_zero (V := W) (h := 1)
      (by rw [hdim]; omega) hcoeff1 hu_mem
    rw [Nat.gcd_one_left, pow_one] at hu_pow
    have hα_pow : α ^ (Fintype.card F - 1) = 1 := congrArg Units.val hu_pow
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_card_sub_one_eq_one hα_pow
    have hdep : c • v₂ = v₁ := by
      rw [Algebra.smul_def, hc]
      dsimp only [α]
      rw [mul_assoc, inv_mul_cancel₀ hv₂_ne, mul_one]
    have hzero : (-1 : F) • (B i0).1 + c • (B i1).1 = 0 := by
      change (-1 : F) • v₁ + c • v₂ = 0
      rw [hdep, neg_one_smul, neg_add_cancel]
    have hlin' := linearIndependent_iff'.mp hlin ({i0, i1} : Finset (Fin k))
      (fun i => if i = i0 then (-1 : F) else if i = i1 then c else 0)
    have hsum : ∑ i ∈ ({i0, i1} : Finset (Fin k)),
        (if i = i0 then (-1 : F) else if i = i1 then c else 0) • (B i).1 = 0 := by
      rw [Finset.sum_pair h01]
      simp only [↓reduceIte, h01.symm]
      exact hzero
    have hneg1 := hlin' hsum i0 (Finset.mem_insert_self i0 {i1})
    simp only [↓reduceIte] at hneg1
    exact neg_ne_zero.mpr one_ne_zero hneg1
  have hv₁_inf : v₁ ∈ W ⊓ cyclicShift α W := by
    refine ⟨hv₁_mem, mem_cyclicShift_iff.mpr ⟨v₂, hv₂_mem, ?_⟩⟩
    dsimp only [α]
    rw [mul_assoc, inv_mul_cancel₀ hv₂_ne, mul_one]
  have hinf_pos : 1 ≤ Module.finrank F ↥(W ⊓ cyclicShift α W) := by
    have hbot : W ⊓ cyclicShift α W ≠ ⊥ := fun h0 => hv₁_ne (by
      rw [h0] at hv₁_inf
      exact (Submodule.mem_bot F).mp hv₁_inf)
    exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hbot)
  have hdist_le : SubspaceCode.subspaceDist W (cyclicShift α W) ≤ 2 * k - 2 := by
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq hdim
      (by rw [finrank_cyclicShift hα, hdim])]
    omega
  have hdist_ge : 2 * k - 2 ≤ SubspaceCode.subspaceDist W (cyclicShift α W) :=
    (SubspaceCode.isMinDistCode_iff.mp hmin) W (self_mem_cyclicOrbit W) (cyclicShift α W)
      ⟨α, hα, rfl⟩ hshift_ne.symm
  exact ⟨W, self_mem_cyclicOrbit W, cyclicShift α W, ⟨α, hα, rfl⟩, hshift_ne.symm,
    le_antisymm hdist_le hdist_ge⟩

private lemma cyclicOrbit_of_subspacePolynomial_trinomial {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {W : Submodule F L} {k : ℕ} (hk : 2 ≤ k)
    (hdim : Module.finrank F W = k) {a b : L} (hb : b ≠ 0)
    (hPW : W.subspacePolynomial = frobeniusTrinomialPoly F k a b) :
    IsCyclicSubspaceCode (cyclicOrbit W) ∧
      SubspaceCode.IsConstantDimCode k (cyclicOrbit W) ∧
      (cyclicOrbit W).ncard =
        (Fintype.card F ^ Module.finrank F L - 1) / (Fintype.card F - 1) ∧
      HasExactMinDist (2 * k - 2) (cyclicOrbit W) := by
  have hgap : subspaceGap W = k - 1 := subspaceGap_of_trinomial hk hdim hb hPW
  have hcoeff1 : W.subspacePolynomial.coeff (Fintype.card F ^ 1) ≠ 0 := by
    rw [hPW, frobeniusTrinomialPoly_def]
    set q := Fintype.card F
    have hq : 1 < q := Fintype.one_lt_card
    have hq_lt : q < q ^ k := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ k := Nat.pow_lt_pow_right hq (by omega)
    have h1ne : (1 : ℕ) ≠ q := by omega
    simp only [pow_one, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, ne_of_lt hq_lt, h1ne, ↓reduceIte, mul_one, mul_zero,
      zero_sub, sub_zero, neg_ne_zero]
    exact hb
  have hcard_ge := card_cyclicOrbit_ge_of_coeff_ne_zero (V := W) (h := 1) (le_refl 1)
    (by rw [hdim]; omega) hcoeff1
  rw [Nat.gcd_one_left, pow_one] at hcard_ge
  have hcard_eq : (cyclicOrbit W).ncard =
      (Fintype.card F ^ Module.finrank F L - 1) / (Fintype.card F - 1) :=
    le_antisymm (card_cyclicOrbit_le W) hcard_ge
  have hdimC : SubspaceCode.IsConstantDimCode k (cyclicOrbit W) := by
    rw [← hdim]
    exact isConstantDimCode_cyclicOrbit W
  have hmin : SubspaceCode.IsMinDistCode (2 * k - 2) (cyclicOrbit W) := by
    rw [SubspaceCode.isMinDistCode_iff]
    intro U₁ hU₁ U₂ hU₂ hne
    obtain ⟨α₁, hα₁, rfl⟩ := mem_cyclicOrbit_iff.mp hU₁
    obtain ⟨α₂, hα₂, rfl⟩ := mem_cyclicOrbit_iff.mp hU₂
    have hdist := subspaceDist_ge_two_mul_min_gap (k := k) (by omega)
      (by rw [finrank_cyclicShift hα₁, hdim]) (by rw [finrank_cyclicShift hα₂, hdim]) hne
    rw [subspaceGap_cyclicShift hα₁, subspaceGap_cyclicShift hα₂, hgap, min_self] at hdist
    omega
  exact ⟨isCyclicSubspaceCode_cyclicOrbit W, hdimC, hcard_eq, hmin,
    exists_cyclicShift_dist_eq_of_coeff_one hk hdim hcoeff1 hmin⟩

/-- The cyclic orbit in $L$ of the embedded $F$-kernel of the $q$-linearized trinomial
$a x + b x^q - x^{q^k}$ over $E / F$. -/
noncomputable def trinomialCyclicOrbit (F E L : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] (k : ℕ) (a b : E) : Set (Submodule F L) :=
  cyclicOrbit
    ((LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) k a b)).map
      (IsScalarTower.toAlgHom F E L).toLinearMap)

lemma trinomialCyclicOrbit_def (F E L : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] (k : ℕ) (a b : E) :
    trinomialCyclicOrbit F E L k a b =
      cyclicOrbit
        ((LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) k a b)).map
          (IsScalarTower.toAlgHom F E L).toLinearMap) := by rfl

/-- General orbit construction from a maximum-kernel $q$-linearized trinomial: if $L(x) =
a x + b x^q - x^{q^k}$ over $E / F$ has $F$-kernel $V$ of dimension $k \ge 2$ with $b \ne 0$, then
in any finite extension $L / E$ the cyclic orbit of the embedded subspace $V_L \subseteq L$ is a
cyclic constant-dimension-$k$ subspace code of size $(|F|^{[L:F]} - 1)/(|F| - 1)$ and exact
minimum distance $2k - 2$. -/
theorem cyclicOrbit_ker_frobeniusTrinomial {F E L : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Field L] [Finite L] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] {k : ℕ} (hk : 2 ≤ k) {a b : E} (hb : b ≠ 0)
    (hker : Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) k a b)) = k) :
    IsCyclicSubspaceCode (trinomialCyclicOrbit F E L k a b) ∧
      SubspaceCode.IsConstantDimCode k (trinomialCyclicOrbit F E L k a b) ∧
      (trinomialCyclicOrbit F E L k a b).ncard =
        (Fintype.card F ^ Module.finrank F L - 1) / (Fintype.card F - 1) ∧
      HasExactMinDist (2 * k - 2) (trinomialCyclicOrbit F E L k a b) := by
  rw [trinomialCyclicOrbit_def]
  have ⟨hdim, hPVL⟩ := subspacePolynomial_map_ker_frobeniusTrinomial (L := L) hk hker
  have hbL : algebraMap E L b ≠ 0 := (map_ne_zero (algebraMap E L)).mpr hb
  exact cyclicOrbit_of_subspacePolynomial_trinomial hk hdim hbL hPVL

private lemma finrank_ker_mcGuireMuller_eq_two {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (hn : Module.finrank F E = 3)
    {a b : E} (hnorm : Algebra.norm F a = -1)
    (hb : b = -(∏ i ∈ Finset.range 2, a ^ (Fintype.card F ^ (i * 2))) ^ Fintype.card F) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) 2 a b)) = 2 := by
  set σ := frobeniusAlgEquiv F E
  have hσ : IsGalGenerator F E σ := isGalGenerator_frobeniusAlgEquiv
  have hσ3 : ∀ x : E, (σ ^ 3) x = x := fun x => by
    rw [← hn, hσ.pow_finrank_eq_one, AlgEquiv.one_apply]
  have ha_norm : a * σ a * (σ ^ 2) a = -1 := by
    have h := hσ.norm_eq_prod_range a
    rw [hnorm, map_neg, map_one, hn, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, AlgEquiv.one_apply,
      pow_one] at h
    exact h.symm
  have hb_eq : b = -(a * σ a) := by
    rw [hb, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      zero_mul, pow_zero, pow_one, one_mul]
    rw [← frobeniusAlgEquiv_apply (F := F) (E := E), map_mul,
      ← frobeniusAlgEquiv_pow_apply (F := F) (E := E) 2 a,
      show σ ((σ ^ 2) a) = (σ ^ 3) a by rw [← AlgEquiv.mul_apply, ← pow_succ'],
      hσ3, mul_comm]
  have hσb : σ b = -(σ a * (σ ^ 2) a) := by
    rw [hb_eq, map_neg, map_mul, show σ (σ a) = (σ ^ 2) a by rw [sq, AlgEquiv.mul_apply]]
  have hσ2b : (σ ^ 2) b = -((σ ^ 2) a * a) := by
    rw [hb_eq, map_neg, map_mul,
      show (σ ^ 2) (σ a) = (σ ^ 3) a by rw [← AlgEquiv.mul_apply, ← pow_succ], hσ3]
  let c : Fin 2 → E := fun i => if i.1 = 0 then a else b
  have htri : sigmaTrinomial σ 2 a b = sigmaPolyEval σ 2 (Fin.snoc c (-1)) := by
    rw [sigmaTrinomial_eq_sigmaPolyEval σ (le_refl 2) a b]
    congr 1; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; simp
    · rw [Fin.snoc_castSucc]; fin_cases j <;> simp [c]
  rw [htri, finrank_ker_eq_iff_companionProd_eq_one hσ c, hn]
  have hA3 : companionProd σ (sigmaCompanion 2 c) 3 =
      sigmaCompanion 2 c * (sigmaCompanion 2 c).map σ *
        (sigmaCompanion 2 c).map (σ ^ 2 : E ≃ₐ[F] E) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, companionProd_succ, companionProd_succ, companionProd_one,
      pow_one]
  rw [hA3]
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, sigmaCompanion_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [c, Fin.isValue, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, map_zero, map_one, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · rw [hσb]; linear_combination -ha_norm
  · rw [hσb, hσ2b]; linear_combination (a * (σ ^ 2) a) * ha_norm
  · rw [hσb, hb_eq]; linear_combination (σ a) * ha_norm
  · rw [hσb, hσ2b, hb_eq]
    linear_combination (-1 - a * σ a * (σ ^ 2) a) * ha_norm

/-- Cyclic subspace code construction from McGuire–Müller trinomials: for $k \ge 2$ with $k - 1$
a power of $\mathrm{char}(F)$, $[E : F] = k(k - 1) + 1$, $N_{E/F}(a) = (-1)^{k-1}$, and
$b = -(\prod_{i=0}^{k-1} a^{q^{ik}})^q$, the cyclic orbit of the embedded kernel $V_L$ in any
finite extension $L / E$ is a cyclic constant-dimension-$k$ code of size
$(|F|^{[L:F]} - 1)/(|F| - 1)$ and exact minimum distance $2k - 2$. -/
theorem prop_cyclicCode_mcGuireMuller {F E L : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Field L] [Finite L] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] {k : ℕ} (hk : 2 ≤ k) (hpow : ∃ ℓ : ℕ, k - 1 = (ringChar F) ^ ℓ)
    (hn : Module.finrank F E = k * (k - 1) + 1) {a b : E}
    (hnorm : Algebra.norm F a = (-1 : F) ^ (k - 1))
    (hb : b = -(∏ i ∈ Finset.range k, a ^ (Fintype.card F ^ (i * k))) ^ Fintype.card F) :
    IsCyclicSubspaceCode (trinomialCyclicOrbit F E L k a b) ∧
      SubspaceCode.IsConstantDimCode k (trinomialCyclicOrbit F E L k a b) ∧
      (trinomialCyclicOrbit F E L k a b).ncard =
        (Fintype.card F ^ Module.finrank F L - 1) / (Fintype.card F - 1) ∧
      HasExactMinDist (2 * k - 2) (trinomialCyclicOrbit F E L k a b) := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hnorm.symm
  have hb_ne : b ≠ 0 := by
    rw [hb]
    have hprod : ∏ i ∈ Finset.range k, a ^ (Fintype.card F ^ (i * k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ ha
    exact neg_ne_zero.mpr (pow_ne_zero _ hprod)
  have hker : Module.finrank F
      (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) k a b)) = k := by
    by_cases hk2 : k = 2
    · subst hk2
      simp only [Nat.reduceSub, pow_one, Nat.mul_one, Nat.reduceAdd] at hn hnorm ⊢
      exact finrank_ker_mcGuireMuller_eq_two hn hnorm hb
    · exact (mcGuireMuller_part_c (by omega) hn a b).mpr ⟨hnorm, hb, hpow⟩
  exact cyclicOrbit_ker_frobeniusTrinomial hk hb_ne hker

/-- Repaired even-characteristic cyclic subspace code construction: for $|F|$ even, $k = 2^e$
($e \ge 1$), $[E : F] = k^2 - 1$, $N_{E/F}(a) = 1$, and
$b = (\prod_{i=1}^{k-1} a^{q^{ik}})^{-1} = a^{-(q^{k^2} - q^k)/(q^k - 1)}$, the cyclic orbit of
the embedded kernel $V_L$ in any finite extension $L / E$ is a cyclic constant-dimension-$k$ code
of size $(|F|^{[L:F]} - 1)/(|F| - 1)$ and exact minimum distance $2k - 2$. -/
theorem prop_cyclicCode_newFamily {F E L : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Field L] [Finite L] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] (heven : Even (Fintype.card F)) {k : ℕ}
    (hk : ∃ e : ℕ, 1 ≤ e ∧ k = 2 ^ e) (hn : Module.finrank F E = k * k - 1) {a b : E}
    (hnorm : Algebra.norm F a = 1)
    (hb : b = (∏ i ∈ Finset.Icc 1 (k - 1), a ^ (Fintype.card F ^ (i * k)))⁻¹) :
    IsCyclicSubspaceCode (trinomialCyclicOrbit F E L k a b) ∧
      SubspaceCode.IsConstantDimCode k (trinomialCyclicOrbit F E L k a b) ∧
      (trinomialCyclicOrbit F E L k a b).ncard =
        (Fintype.card F ^ Module.finrank F L - 1) / (Fintype.card F - 1) ∧
      HasExactMinDist (2 * k - 2) (trinomialCyclicOrbit F E L k a b) := by
  obtain ⟨e, he1, rfl⟩ := hk
  have hk2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hb_ne : b ≠ 0 := by
    rw [hb]
    exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ ha)
  have hn' : Module.finrank F E = 2 ^ e * (2 ^ e - 1) + (2 ^ e - 1) := by
    rw [hn]
    have h1 : 1 ≤ 2 ^ e := by omega
    have h2 : 1 ≤ 2 ^ e * 2 ^ e := by nlinarith
    zify [h1, h2]
    ring
  have hb' : b = ((frobeniusAlgEquiv F E ^ 2 ^ e)
      (subNorm (frobeniusAlgEquiv F E) (2 ^ e) (2 ^ e - 1) a))⁻¹ := by
    rw [hb, newFamily_b_eq_frobenius_subNorm]
  have heven' : Even (Nat.card F) := by simpa only [Nat.card_eq_fintype_card] using heven
  have hker := finrank_ker_sigmaTrinomial_eq_of_newFamily_of_even_card
    (isGalGenerator_frobeniusAlgEquiv (F := F) (E := E)) ⟨e, he1, rfl⟩ hn' heven' hnorm hb'
  exact cyclicOrbit_ker_frobeniusTrinomial hk2 hb_ne hker

/-- For every $q \ge 2$ and $k \ge 2$, the literal exponent denominator $q^k - 1$ never divides
$q^{k^2} - q$, whereas $q^k - 1$ divides $q^{k^2} - q^k$ with quotient
$\sum_{i=1}^{k-1} q^{ik}$. -/
theorem prop_cyclicCode_newFamily_literal_not_dvd {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ¬ (q ^ k - 1 ∣ q ^ (k * k) - q) ∧
      (q ^ k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), q ^ (i * k)) = q ^ (k * k) - q ^ k := by
  have h1_le_qk : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
  have hq_lt_qk : q < q ^ k := by
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
  have hqk_le_qk2 : q ^ k ≤ q ^ (k * k) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hquot : (q ^ k - 1) * (∑ i ∈ Finset.Icc 1 (k - 1), q ^ (i * k)) = q ^ (k * k) - q ^ k := by
    have htele : ∀ m : ℕ, 1 ≤ m →
        (q ^ k - 1) * (∑ i ∈ Finset.Icc 1 m, q ^ (i * k)) = q ^ ((m + 1) * k) - q ^ k := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Finset.Icc_self, Finset.sum_singleton, one_mul, zero_add]
          rw [show 2 * k = k + k by ring, pow_add, Nat.sub_mul, one_mul]
        · have hm1 : 1 ≤ m := by omega
          have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
          rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih hm1]
          have hstep : (q ^ k - 1) * q ^ ((m + 1) * k) =
              q ^ ((m + 1 + 1) * k) - q ^ ((m + 1) * k) := by
            rw [Nat.sub_mul, one_mul, ← pow_add, show k + (m + 1) * k = (m + 1 + 1) * k by ring]
          rw [hstep]
          have hle1 : q ^ k ≤ q ^ ((m + 1) * k) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
          have hle2 : q ^ ((m + 1) * k) ≤ q ^ ((m + 1 + 1) * k) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
          omega
    have h := htele (k - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  refine ⟨?_, hquot⟩
  intro hdvd
  have hdecomp : q ^ (k * k) - q = (q ^ (k * k) - q ^ k) + (q ^ k - q) := by omega
  have hdvd1 : q ^ k - 1 ∣ q ^ (k * k) - q ^ k :=
    ⟨∑ i ∈ Finset.Icc 1 (k - 1), q ^ (i * k), hquot.symm⟩
  rw [hdecomp] at hdvd
  have hdvd2 : q ^ k - 1 ∣ q ^ k - q := (Nat.dvd_add_right hdvd1).mp hdvd
  have hle : q ^ k - 1 ≤ q ^ k - q := Nat.le_of_dvd (by omega) hdvd2
  omega

/-- Cyclic subspace code construction from degree-$3$ trinomials in degree $8$: for
$[E : F] = 8$, $|F| \equiv 0, 2 \pmod{3}$, $N_{E/F}(a) = 1$, $\alpha \in E$ with
$\alpha^2 + \alpha + 1 = 0$, and $b = -\alpha / (a^{q^6} a^{q^3})$, the cyclic orbit of the
embedded kernel $V_L$ in any finite extension $L / E$ is a cyclic constant-dimension-$3$ code of
size $(|F|^{[L:F]} - 1)/(|F| - 1)$ and exact minimum distance $4$. -/
theorem prop_cyclicCode_degreeThree {F E L : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Field L] [Finite L] [Algebra F E] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] (hn : Module.finrank F E = 8)
    (hq : Fintype.card F % 3 = 0 ∨ Fintype.card F % 3 = 2) {a b α : E}
    (hnorm : Algebra.norm F a = 1) (hα : α ^ 2 + α + 1 = 0)
    (hb : b = -α / (a ^ (Fintype.card F ^ 6) * a ^ (Fintype.card F ^ 3))) :
    IsCyclicSubspaceCode (trinomialCyclicOrbit F E L 3 a b) ∧
      SubspaceCode.IsConstantDimCode 3 (trinomialCyclicOrbit F E L 3 a b) ∧
      (trinomialCyclicOrbit F E L 3 a b).ncard =
        (Fintype.card F ^ Module.finrank F L - 1) / (Fintype.card F - 1) ∧
      HasExactMinDist 4 (trinomialCyclicOrbit F E L 3 a b) := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    norm_num at hα
  have hb_ne : b ≠ 0 := by
    rw [hb]
    exact div_ne_zero (neg_ne_zero.mpr hα_ne) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha))
  have hb' : b = -α / ((frobeniusAlgEquiv F E ^ 6) a * (frobeniusAlgEquiv F E ^ 3) a) := by
    rw [hb, frobeniusAlgEquiv_pow_apply, frobeniusAlgEquiv_pow_apply]
  have hker : Module.finrank F
      (LinearMap.ker (sigmaTrinomial (frobeniusAlgEquiv F E) 3 a b)) = 3 :=
    (prop_d3_eight (isGalGenerator_frobeniusAlgEquiv (F := F) (E := E)) hn a b).mpr
      ⟨hnorm, hq, α, hα, hb'⟩
  exact cyclicOrbit_ker_frobeniusTrinomial (k := 3) (by decide) hb_ne hker

/-- For a finite extension $E / F$ of prime degree $n = (k - 1) k + 1$ with $k = p^\ell + 1$
($p = \mathrm{char}(F)$, $\ell \ge 1$), Trautmann's cyclic subspace code conjecture holds for
$(F, E, k)$, and the parameters $(q, n, k)$ lie outside both regimes of Roth–Raviv–Tamo ($n$ is
odd, and every divisor $d \mid n$ with $d < n / 2$ satisfies $d < k$). -/
theorem cor_newSolutions_trautmannConjecture {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hk : k = (ringChar F) ^ ℓ + 1)
    (hn : Module.finrank F E = (k - 1) * k + 1)
    (hprime : Nat.Prime (Module.finrank F E)) :
    TrautmannCyclicCodeConjecture F E k ∧
      2 ≤ k ∧ 2 * k ≤ Module.finrank F E ∧
      ¬ Even (Module.finrank F E) ∧
      ∀ d : ℕ, d ∣ Module.finrank F E → d < Module.finrank F E / 2 → d < k := by
  let _ : Fintype E := Fintype.ofFinite E
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hp2 : 2 ≤ (ringChar F) ^ ℓ := by
    calc 2 ≤ ringChar F := hp.two_le
      _ = (ringChar F) ^ 1 := (pow_one _).symm
      _ ≤ (ringChar F) ^ ℓ := Nat.pow_le_pow_right hp.pos hℓ
  have hk3 : 3 ≤ k := by omega
  have h2k_le : 2 * k ≤ Module.finrank F E := by
    rw [hn]
    have h2 : 2 ≤ k - 1 := by omega
    nlinarith
  have hn_odd : ¬ Even (Module.finrank F E) := by
    intro hev
    have h2dvd : 2 ∣ Module.finrank F E := even_iff_two_dvd.mp hev
    have hn2 : Module.finrank F E = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2dvd).symm
    omega
  have hdiv : ∀ d : ℕ, d ∣ Module.finrank F E → d < Module.finrank F E / 2 → d < k := by
    intro d hd hlt
    rcases hprime.eq_one_or_self_of_dvd d hd with rfl | rfl
    · omega
    · omega
  refine ⟨?_, by omega, h2k_le, hn_odd, hdiv⟩
  intro _ _
  have hc_ne : (-1 : F) ^ (k - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨u, hu⟩ :=
    FiniteField.unitsMap_norm_surjective F E (Units.mk0 ((-1 : F) ^ (k - 1)) hc_ne)
  let a : E := u.1
  have hnorm : Algebra.norm F a = (-1 : F) ^ (k - 1) := congrArg Units.val hu
  let b : E := -(∏ i ∈ Finset.range k, a ^ (Fintype.card F ^ (i * k))) ^ Fintype.card F
  have hn' : Module.finrank F E = k * (k - 1) + 1 := by rw [hn, mul_comm]
  have hpow : ∃ e : ℕ, k - 1 = (ringChar F) ^ e := ⟨ℓ, by omega⟩
  have hres := prop_cyclicCode_mcGuireMuller (F := F) (E := E) (L := E) (by omega) hpow hn' hnorm
    (b := b) rfl
  exact ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

end TrinomialCyclicCodes

end Papers.arxiv_2012_14861
