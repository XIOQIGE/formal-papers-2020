module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Amy Kanne, Ray Li, Mary
   Wootters, "Wedge-Lifted Codes", arXiv:2011.12435 (v1), https://arxiv.org/abs/2011.12435v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.InformationSet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Preliminaries for Wedge-Lifted Codes

This module formalizes the foundational definitions and preliminary theorems for
*Wedge-Lifted Codes* (Hastings, Kanne, Li, and Wootters, `arXiv:2011.12435v1`):

1. **Codes, dimension, redundancy, and the $t$-disjoint repair group property ($t$-DRGP)**:
   block length $N$, dimension $K = \dim_F \mathcal{C} = \log_{|F|} |\mathcal{C}|$, redundancy
   $K^\perp = N - K$, and the $t$-disjoint repair group property for general and linear codes,
   including monotonicity, subcode redundancy attainment, and repair from pairwise disjoint
   additive parity-check groups.
2. **Bitwise operations, the $2$-shadow order $\le_2$, and Lucas's theorem**:
   characterizations of bitwise-OR `x ||| y` and bitwise-AND `x &&& y` via binary digits,
   the $2$-shadow partial order `InTwoShadow x y` ($x \le_2 y$), bit-complementation in
   $\{0, \dots, 2^\ell - 1\}$, and Lucas's theorem modulo primes $p$ and in characteristic $2$.
3. **Bivariate polynomial evaluation and line restriction**:
   the evaluation map $\mathrm{eval}_q : \mathbb{F}_q[X, Y] \to \mathbb{F}_q^{\mathbb{F}_q^2}$,
   the linear isomorphism from reduced bivariate polynomials onto $\mathbb{F}_q^{\mathbb{F}_q^2}$,
   and the canonical degree-$(\le q - 1)$ restriction $P|_L \in \mathbb{F}_q[T]$ of a bivariate
   polynomial $P$ to a parameterized line $L : \mathbb{F}_q \to \mathbb{F}_q^2$.
4. **Field trace, coordinatewise trace codes, and Delsarte's dimension bounds**:
   the finite-field trace $\mathrm{tr}_p : \mathbb{F}_{p^\ell} \to \mathbb{F}_p$, its explicit
   Frobenius sum representation $\mathrm{tr}_p(\alpha) = \sum_{i=0}^{\ell-1} \alpha^{p^i}$,
   coordinatewise trace codes $\mathrm{tr}_p(\mathcal{C}) \subseteq \mathbb{F}_p^N$, and
   Delsarte's dimension bounds
   $\dim_{\mathbb{F}_{p^\ell}} \mathcal{C} \le \dim_{\mathbb{F}_p} \mathrm{tr}_p(\mathcal{C})
   \le \ell \cdot \dim_{\mathbb{F}_{p^\ell}} \mathcal{C}$.

## Main declarations

* `Papers.arxiv_2011_12435.codeLength`, `Papers.arxiv_2011_12435.codeDimension`,
  `Papers.arxiv_2011_12435.codeRedundancy`,
  `Papers.arxiv_2011_12435.card_eq_pow_codeDimension`,
  `Papers.arxiv_2011_12435.codeDimension_add_codeRedundancy`,
  `Papers.arxiv_2011_12435.codeRedundancy_le_of_le_finrank`,
  `Papers.arxiv_2011_12435.codeRedundancy_anti`.
* `Papers.arxiv_2011_12435.HasDisjointRepairGroupProperty`,
  `Papers.arxiv_2011_12435.HasDisjointRepairGroupProperty.mono`,
  `Papers.arxiv_2011_12435.HasDisjointRepairGroupProperty.anti`,
  `Papers.arxiv_2011_12435.HasDisjointRepairGroupProperty.reindex`,
  `Papers.arxiv_2011_12435.hasDisjointRepairGroupProperty_of_finset_sum_repair`,
  `Papers.arxiv_2011_12435.exists_subcode_codeRedundancy_eq_of_le`.
* `Papers.arxiv_2011_12435.testBit_lor_toNat`,
  `Papers.arxiv_2011_12435.testBit_land_toNat`,
  `Papers.arxiv_2011_12435.lor_add_land`,
  `Papers.arxiv_2011_12435.InTwoShadow`,
  `Papers.arxiv_2011_12435.inTwoShadow_iff_testBit`,
  `Papers.arxiv_2011_12435.inTwoShadow_iff_land_eq_left`,
  `Papers.arxiv_2011_12435.inTwoShadow_two_pow_sub_one_sub_iff_lor_eq`,
  `Papers.arxiv_2011_12435.lucas_theorem_modEq`,
  `Papers.arxiv_2011_12435.choose_mod_two_eq_one_iff_inTwoShadow`,
  `Papers.arxiv_2011_12435.cast_choose_eq_one_iff_inTwoShadow`,
  `Papers.arxiv_2011_12435.cast_choose_eq_zero_iff_not_inTwoShadow`.
* `Papers.arxiv_2011_12435.evalBivar`,
  `Papers.arxiv_2011_12435.reducedBivarEvalEquiv`,
  `Papers.arxiv_2011_12435.surjective_evalBivar`,
  `Papers.arxiv_2011_12435.polyLineRestriction`,
  `Papers.arxiv_2011_12435.eval_polyLineRestriction`,
  `Papers.arxiv_2011_12435.natDegree_polyLineRestriction_le`,
  `Papers.arxiv_2011_12435.polyLineRestriction_unique`.
* `Papers.arxiv_2011_12435.fieldTrace`,
  `Papers.arxiv_2011_12435.algebraMap_fieldTrace_eq_sum_pow`,
  `Papers.arxiv_2011_12435.fieldTrace_surjective`,
  `Papers.arxiv_2011_12435.wordTrace`,
  `Papers.arxiv_2011_12435.traceCode`,
  `Papers.arxiv_2011_12435.finrank_le_finrank_traceCode`,
  `Papers.arxiv_2011_12435.finrank_traceCode_le_mul`,
  `Papers.arxiv_2011_12435.delsarte_traceCode_dimension_bounds`,
  `Papers.arxiv_2011_12435.codeRedundancy_traceCode_le`.

## Source correspondence

* `intro.tex`, lines 3–13 (Code length $N$, dimension $K$,
  redundancy $K^\perp = N - K$, and Definition 1.1: $t$-disjoint repair group property).
* `prelim.tex`, lines 7–23 (Definition 2.1: bitwise-OR and
  bitwise-AND; Definition 2.2: $2$-shadow $x \le_2 y$; Theorem 2.3 / :
  Lucas's theorem).
* `prelim.tex`, lines 25–33 and
  `resultintro.tex`, lines 2–4 (Definition 3.1: bivariate
  evaluation map $\mathrm{eval}_q$; Definition 2.4: line restriction $P|_L$).
* `prelim.tex`, lines 37–53 (Definition 2.5: field trace
  $\mathrm{tr}_p$ and trace code $\mathrm{tr}_p(\mathcal{C})$; Theorem 2.6 /
  : Delsarte's trace code dimension bounds).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MvPolynomial Polynomial Submodule
open scoped BigOperators

namespace Papers.arxiv_2011_12435

/-! ### 1. Codes, Dimension, Redundancy, and the $t$-Disjoint Repair Group Property -/

section CodesAndDRGP

/-- The block length $N = |\iota|$ of a linear code $\mathcal{C} \subseteq F^\iota$ over a finite
coordinate set $\iota$. -/
def codeLength {F ι : Type*} [Semiring F] [Fintype ι] (_C : TauCeti.LinearCode F ι) : ℕ :=
  Fintype.card ι

/-- Definitional formula for `codeLength`. -/
@[simp, grind =]
theorem codeLength_def {F ι : Type*} [Semiring F] [Fintype ι] (C : TauCeti.LinearCode F ι) :
    codeLength C = Fintype.card ι :=
  (rfl)

/-- The dimension $K = \dim_F \mathcal{C}$ of a linear code $\mathcal{C} \subseteq F^\iota$. -/
def codeDimension {F ι : Type*} [Semiring F] (C : TauCeti.LinearCode F ι) : ℕ :=
  Module.finrank F C

/-- Definitional formula for `codeDimension`. -/
@[simp, grind =]
theorem codeDimension_def {F ι : Type*} [Semiring F] (C : TauCeti.LinearCode F ι) :
    codeDimension C = Module.finrank F C :=
  (rfl)

/-- For a linear code $\mathcal{C}$ over a finite field $F$, $|\mathcal{C}| = |F|^K$ where
$K = \mathrm{codeDimension}\,\mathcal{C}$, matching $K = \log_{|F|} |\mathcal{C}|$. -/
theorem card_eq_pow_codeDimension {F ι : Type*} [Field F] [Fintype F]
    (C : TauCeti.LinearCode F ι) [Fintype C] :
    Fintype.card C = Fintype.card F ^ codeDimension C :=
  Module.card_eq_pow_finrank

/-- The redundancy $K^\perp = N - K = |\iota| - \dim_F \mathcal{C}$ of a linear code
$\mathcal{C} \subseteq F^\iota$. -/
def codeRedundancy {F ι : Type*} [Semiring F] [Fintype ι] (C : TauCeti.LinearCode F ι) : ℕ :=
  Fintype.card ι - Module.finrank F C

/-- Definitional formula for `codeRedundancy`. -/
@[simp, grind =]
theorem codeRedundancy_def {F ι : Type*} [Semiring F] [Fintype ι] (C : TauCeti.LinearCode F ι) :
    codeRedundancy C = Fintype.card ι - Module.finrank F C :=
  (rfl)

/-- The dimension and redundancy of a linear code sum to the block length $|\iota|$. -/
theorem codeDimension_add_codeRedundancy {F ι : Type*} [Field F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) :
    codeDimension C + codeRedundancy C = Fintype.card ι := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [codeDimension_def, codeRedundancy_def]
  omega

/-- Upper-bounding the redundancy of a linear code by lower-bounding its dimension. -/
theorem codeRedundancy_le_of_le_finrank {F ι : Type*} [Semiring F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r : ℕ} (h : Fintype.card ι - r ≤ Module.finrank F C) :
    codeRedundancy C ≤ r := by
  rw [codeRedundancy_def]
  omega

/-- Redundancy is antitone with respect to code inclusion: larger codes have smaller or equal
redundancy. -/
theorem codeRedundancy_anti {F ι : Type*} [Field F] [Fintype ι]
    {C₁ C₂ : TauCeti.LinearCode F ι} (h : C₁ ≤ C₂) :
    codeRedundancy C₂ ≤ codeRedundancy C₁ := by
  have hfin : Module.finrank F C₁ ≤ Module.finrank F C₂ := Submodule.finrank_mono h
  rw [codeRedundancy_def, codeRedundancy_def]
  omega

/-- A code $\mathcal{C} \subseteq A^\iota$ has the **$t$-disjoint repair group property**
($t$-DRGP) if for every coordinate $i \in \iota$, there exist $t$ pairwise disjoint subsets
$S_1, \dots, S_t \subseteq \iota \setminus \{i\}$ and reconstruction functions
$f_j : A^{S_j} \to A$ such that $f_j(c|_{S_j}) = c_i$ for every codeword
$c \in \mathcal{C}$ and every $j \in \{1, \dots, t\}$. -/
def HasDisjointRepairGroupProperty {ι A : Type*} (C : Set (ι → A)) (t : ℕ) : Prop :=
  ∀ i : ι, ∃ (S : Fin t → Finset ι) (f : ∀ j : Fin t, (S j → A) → A),
    (∀ j : Fin t, i ∉ S j) ∧
    Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
    ∀ c ∈ C, ∀ j : Fin t, f j (fun x : S j ↦ c x.1) = c i

/-- Definitional formula for `HasDisjointRepairGroupProperty`. -/
theorem hasDisjointRepairGroupProperty_def {ι A : Type*} (C : Set (ι → A)) (t : ℕ) :
    HasDisjointRepairGroupProperty C t =
      (∀ i : ι, ∃ (S : Fin t → Finset ι) (f : ∀ j : Fin t, (S j → A) → A),
        (∀ j : Fin t, i ∉ S j) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
        ∀ c ∈ C, ∀ j : Fin t, f j (fun x : S j ↦ c x.1) = c i) :=
  (rfl)

/-- Logical unfolding of `HasDisjointRepairGroupProperty`. -/
@[simp, grind =]
theorem hasDisjointRepairGroupProperty_iff {ι A : Type*} {C : Set (ι → A)} {t : ℕ} :
    HasDisjointRepairGroupProperty C t ↔
      ∀ i : ι, ∃ (S : Fin t → Finset ι) (f : ∀ j : Fin t, (S j → A) → A),
        (∀ j : Fin t, i ∉ S j) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) ∧
        ∀ c ∈ C, ∀ j : Fin t, f j (fun x : S j ↦ c x.1) = c i :=
  Iff.rfl

/-- Every code trivially satisfies the $0$-disjoint repair group property. -/
theorem hasDisjointRepairGroupProperty_zero {ι A : Type*} (C : Set (ι → A)) :
    HasDisjointRepairGroupProperty C 0 := fun _ ↦
  ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ _ j ↦ j.elim0⟩

/-- If a code has the $t_2$-DRGP and $t_1 \le t_2$, then it also has the $t_1$-DRGP. -/
theorem HasDisjointRepairGroupProperty.mono {ι A : Type*} {C : Set (ι → A)} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h : HasDisjointRepairGroupProperty C t₂) :
    HasDisjointRepairGroupProperty C t₁ := by
  intro i
  obtain ⟨S, f, hnotMem, hdisj, hrep⟩ := h i
  refine ⟨fun j ↦ S (Fin.castLE ht j), fun j ↦ f (Fin.castLE ht j),
    fun j ↦ hnotMem (Fin.castLE ht j), ?_, fun c hc j ↦ hrep c hc (Fin.castLE ht j)⟩
  intro j₁ j₂ hj
  exact hdisj ((Fin.castLE_injective ht).ne hj)

/-- Any subcode $\mathcal{C}_1 \subseteq \mathcal{C}_2$ of a code with the $t$-DRGP inherits the
$t$-DRGP using the same repair groups and reconstruction functions. -/
theorem HasDisjointRepairGroupProperty.anti {ι A : Type*} {C₁ C₂ : Set (ι → A)} {t : ℕ}
    (hC : C₁ ⊆ C₂) (h : HasDisjointRepairGroupProperty C₂ t) :
    HasDisjointRepairGroupProperty C₁ t := by
  intro i
  obtain ⟨S, f, hnotMem, hdisj, hrep⟩ := h i
  exact ⟨S, f, hnotMem, hdisj, fun c hc ↦ hrep c (hC hc)⟩

/-- The $t$-disjoint repair group property is preserved under coordinate reindexing along an
equivalence $e : \iota \simeq \iota'$. -/
theorem HasDisjointRepairGroupProperty.reindex {ι ι' A : Type*} {C : Set (ι → A)} {t : ℕ}
    (e : ι ≃ ι') (h : HasDisjointRepairGroupProperty C t) :
    HasDisjointRepairGroupProperty ((fun c i' ↦ c (e.symm i')) '' C) t := by
  intro i'
  obtain ⟨S, f, hnotMem, hdisj, hrep⟩ := h (e.symm i')
  let S' : Fin t → Finset ι' := fun j ↦ (S j).map e.toEmbedding
  let f' : ∀ j : Fin t, (S' j → A) → A := fun j g ↦
    f j (fun x : S j ↦ g ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩)
  refine ⟨S', f', ?_, ?_, ?_⟩
  · intro j hmem
    obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp hmem
    have ha' : a = e.symm i' := e.injective (by simpa using haeq)
    exact hnotMem j (ha' ▸ ha)
  · intro j₁ j₂ hj
    exact Finset.disjoint_map e.toEmbedding |>.mpr (hdisj hj)
  · rintro _ ⟨c, hc, rfl⟩ j
    simpa [f', S'] using hrep c hc j

/-- If every coordinate $i \in \iota$ can be recovered as the sum $\sum_{x \in S_H} c_x = c_i$ over
a family of $t = |\mathcal{H}|$ pairwise disjoint subsets $S_H \subseteq \iota \setminus \{i\}$
indexed by $H \in \mathcal{H}$, then the code $\mathcal{C}$ has the $t$-DRGP. -/
theorem hasDisjointRepairGroupProperty_of_finset_sum_repair {ι A α : Type*} [AddCommMonoid A]
    {C : Set (ι → A)} {𝓗 : Finset α} {t : ℕ} (ht : #𝓗 = t)
    (hrepair : ∀ i : ι, ∃ S : α → Finset ι,
      (∀ H ∈ 𝓗, i ∉ S H) ∧
      (𝓗 : Set α).PairwiseDisjoint S ∧
      ∀ c ∈ C, ∀ H ∈ 𝓗, ∑ x ∈ S H, c x = c i) :
    HasDisjointRepairGroupProperty C t := by
  intro i
  obtain ⟨S, hnotMem, hdisj, hsum⟩ := hrepair i
  let e : Fin t ≃ 𝓗 := (𝓗.equivFinOfCardEq ht).symm
  refine ⟨fun j ↦ S (e j).1, fun j g ↦ ∑ x : S (e j).1, g x,
    fun j ↦ hnotMem (e j).1 (e j).2, ?_, ?_⟩
  · intro j₁ j₂ hj
    exact hdisj (e j₁).2 (e j₂).2 (Subtype.ext_iff.ne.mp (e.injective.ne hj))
  · intro c hc j
    dsimp only
    rw [Finset.sum_coe_sort (S (e j).1) c]
    exact hsum c hc (e j).1 (e j).2

/-- If a linear code $\mathcal{C} \subseteq F^\iota$ has redundancy at most $R \le |\iota|$ and
satisfies the $t$-DRGP, then there exists a linear subcode $\mathcal{C}' \le \mathcal{C}$ with
exact redundancy $R$ that also satisfies the $t$-DRGP. -/
theorem exists_subcode_codeRedundancy_eq_of_le {F ι : Type*} [Field F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {R t : ℕ} (hCR : codeRedundancy C ≤ R)
    (hR : R ≤ Fintype.card ι) (hDRGP : HasDisjointRepairGroupProperty (C : Set (ι → F)) t) :
    ∃ C' : TauCeti.LinearCode F ι,
      C' ≤ C ∧ codeRedundancy C' = R ∧ HasDisjointRepairGroupProperty (C' : Set (ι → F)) t := by
  have hC_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hk_le : Fintype.card ι - R ≤ Module.finrank F C := by
    rw [codeRedundancy_def] at hCR
    omega
  let b := Module.finBasis F C
  let v : Fin (Fintype.card ι - R) → (ι → F) := fun j ↦ (b (Fin.castLE hk_le j) : ι → F)
  let C' : TauCeti.LinearCode F ι := Submodule.span F (Set.range v)
  have hC'_le : C' ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b (Fin.castLE hk_le j)).2
  have hv_li : LinearIndependent F v := by
    have hb_li : LinearIndependent F (fun i ↦ (b i : ι → F)) :=
      b.linearIndependent.map' C.subtype C.ker_subtype
    exact hb_li.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)
  have hfinrank_C' : Module.finrank F C' = Fintype.card ι - R := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  refine ⟨C', hC'_le, ?_, hDRGP.anti hC'_le⟩
  rw [codeRedundancy_def, hfinrank_C']
  omega

end CodesAndDRGP

/-! ### 2. Bitwise-OR, Bitwise-AND, $2$-Shadow, and Lucas's Theorem -/

section BitwiseAndLucas

/-- The $j$-th binary digit of the bitwise-OR `x ||| y` is the maximum of the $j$-th binary digits
of `x` and `y`. -/
theorem testBit_lor_toNat (x y j : ℕ) :
    ((x ||| y).testBit j).toNat = max (x.testBit j).toNat (y.testBit j).toNat := by
  rw [Nat.testBit_lor]
  cases x.testBit j <;> cases y.testBit j <;> rfl

/-- The $j$-th binary digit of the bitwise-AND `x &&& y` is the minimum of the $j$-th binary digits
of `x` and `y`. -/
theorem testBit_land_toNat (x y j : ℕ) :
    ((x &&& y).testBit j).toNat = min (x.testBit j).toNat (y.testBit j).toNat := by
  rw [Nat.testBit_land]
  cases x.testBit j <;> cases y.testBit j <;> rfl

/-- For any non-negative integers `x` and `y`, `(x ||| y) + (x &&& y) = x + y`. -/
theorem lor_add_land (x y : ℕ) : (x ||| y) + (x &&& y) = x + y := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp
  | bit b x ih =>
    induction y using Nat.binaryRec with
    | zero => simp
    | bit b' y _ =>
      rw [Nat.lor_bit, Nat.land_bit]
      simp only [Nat.bit_val]
      have hbb' : (b || b').toNat + (b && b').toNat = b.toNat + b'.toNat := by
        cases b <;> cases b' <;> decide
      have hxy := ih y
      omega

/-- A non-negative integer $x$ lies in the **$2$-shadow** of $y$, denoted $x \le_2 y$, if every
binary digit of $x$ is at most the corresponding binary digit of $y$. -/
def InTwoShadow (x y : ℕ) : Prop :=
  ∀ i : ℕ, (x.testBit i).toNat ≤ (y.testBit i).toNat

/-- Definitional formula for `InTwoShadow`. -/
theorem inTwoShadow_def (x y : ℕ) :
    InTwoShadow x y = ∀ i : ℕ, (x.testBit i).toNat ≤ (y.testBit i).toNat :=
  (rfl)

/-- Unfolding equivalence for `InTwoShadow`. -/
@[simp, grind =]
theorem inTwoShadow_iff {x y : ℕ} :
    InTwoShadow x y ↔ ∀ i : ℕ, (x.testBit i).toNat ≤ (y.testBit i).toNat :=
  Iff.rfl

/-- Boolean characterization of the $2$-shadow order: $x \le_2 y$ if and only if every `1`-bit of
$x$ is also a `1`-bit of $y$. -/
theorem inTwoShadow_iff_testBit {x y : ℕ} :
    InTwoShadow x y ↔ ∀ i : ℕ, x.testBit i = true → y.testBit i = true := by
  rw [inTwoShadow_iff]
  refine forall_congr' fun i ↦ ?_
  cases x.testBit i <;> cases y.testBit i <;> decide

/-- Bitwise-AND characterization of the $2$-shadow order: $x \le_2 y$ if and only if
`x &&& y = x`. -/
theorem inTwoShadow_iff_land_eq_left {x y : ℕ} :
    InTwoShadow x y ↔ x &&& y = x := by
  rw [inTwoShadow_iff_testBit]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    have hi := h i
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  · intro h i hx
    have hi := congrArg (fun n : ℕ ↦ n.testBit i) h
    rw [Nat.testBit_land, hx, Bool.true_and] at hi
    exact hi

/-- Bitwise-OR characterization of the $2$-shadow order: $x \le_2 y$ if and only if
`x ||| y = y`. -/
theorem inTwoShadow_iff_lor_eq_right {x y : ℕ} :
    InTwoShadow x y ↔ x ||| y = y := by
  rw [inTwoShadow_iff_testBit]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor]
    have hi := h i
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  · intro h i hx
    have hi := congrArg (fun n : ℕ ↦ n.testBit i) h
    rw [Nat.testBit_lor, hx, Bool.true_or] at hi
    exact hi.symm

/-- Reflexivity of the $2$-shadow relation. -/
theorem inTwoShadow_refl (x : ℕ) : InTwoShadow x x := fun _ ↦ le_rfl

/-- Transitivity of the $2$-shadow relation. -/
theorem InTwoShadow.trans {x y z : ℕ} (hxy : InTwoShadow x y) (hyz : InTwoShadow y z) :
    InTwoShadow x z := fun i ↦ (hxy i).trans (hyz i)

/-- Antisymmetry of the $2$-shadow relation. -/
theorem InTwoShadow.antisymm {x y : ℕ} (hxy : InTwoShadow x y) (hyx : InTwoShadow y x) :
    x = y := by
  rw [← inTwoShadow_iff_land_eq_left.mp hxy, Nat.land_comm, inTwoShadow_iff_land_eq_left.mp hyx]

/-- Zero lies in the $2$-shadow of every natural number. -/
theorem zero_inTwoShadow (x : ℕ) : InTwoShadow 0 x := by
  simp [inTwoShadow_iff]

private lemma land_le_right (x y : ℕ) : x &&& y ≤ y := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp
  | bit b x ih =>
    induction y using Nat.binaryRec with
    | zero => simp
    | bit b' y _ =>
      rw [Nat.land_bit]
      simp only [Nat.bit_val]
      have hbb' : (b && b').toNat ≤ b'.toNat := by
        cases b <;> cases b' <;> decide
      have hxy := ih y
      omega

/-- If $x$ lies in the $2$-shadow of $y$, then $x \le y$. -/
theorem InTwoShadow.le {x y : ℕ} (h : InTwoShadow x y) : x ≤ y := by
  rw [← inTwoShadow_iff_land_eq_left.mp h]
  exact land_le_right x y

/-- An integer $i$ lies in the $2$-shadow of `a &&& b` if and only if it lies in the $2$-shadow
of both $a$ and $b$. -/
theorem inTwoShadow_land_iff {i a b : ℕ} :
    InTwoShadow i (a &&& b) ↔ InTwoShadow i a ∧ InTwoShadow i b := by
  simp only [inTwoShadow_iff_testBit, Nat.testBit_land, Bool.and_eq_true]
  exact ⟨fun h ↦ ⟨fun k hk ↦ (h k hk).1, fun k hk ↦ (h k hk).2⟩,
    fun ⟨ha, hb⟩ k hk ↦ ⟨ha k hk, hb k hk⟩⟩

/-- Any integer $x < 2^\ell$ lies in the $2$-shadow of $2^\ell - 1$. -/
theorem inTwoShadow_two_pow_sub_one {x ℓ : ℕ} (hx : x < 2 ^ ℓ) :
    InTwoShadow x (2 ^ ℓ - 1) := by
  rw [inTwoShadow_iff_testBit]
  intro i hxi
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  by_contra hge
  have hfalse : x.testBit i = false :=
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) (le_of_not_gt hge)))
  rw [hxi] at hfalse
  contradiction

private lemma add_xor_two_pow_sub_one {a ℓ : ℕ} (ha : a < 2 ^ ℓ) :
    a + ((2 ^ ℓ - 1) ^^^ a) = 2 ^ ℓ - 1 := by
  have hshadow := inTwoShadow_iff_testBit.mp (inTwoShadow_two_pow_sub_one ha)
  have hor : ((2 ^ ℓ - 1) ^^^ a) ||| a = 2 ^ ℓ - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor, Nat.testBit_xor]
    cases ha_bit : a.testBit i
    · simp
    · simp [hshadow i ha_bit]
  have hand : ((2 ^ ℓ - 1) ^^^ a) &&& a = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit]
    cases ha_bit : a.testBit i
    · simp
    · simp [hshadow i ha_bit]
  have hsum := lor_add_land ((2 ^ ℓ - 1) ^^^ a) a
  rw [hor, hand] at hsum
  omega

/-- Subtracting $a < 2^\ell$ from $2^\ell - 1$ complements each of the lower $\ell$ bits of $a$. -/
theorem testBit_two_pow_sub_one_sub {a ℓ i : ℕ} (ha : a < 2 ^ ℓ) (hi : i < ℓ) :
    (2 ^ ℓ - 1 - a).testBit i = !a.testBit i := by
  have hsub : 2 ^ ℓ - 1 - a = (2 ^ ℓ - 1) ^^^ a := by
    have hadd := add_xor_two_pow_sub_one ha
    omega
  rw [hsub, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor]

/-- For $a, b < 2^\ell$, the bit-complement $2^\ell - 1 - a$ lies in the $2$-shadow of $b$ if and
only if $a \vee b = 2^\ell - 1$. -/
theorem inTwoShadow_two_pow_sub_one_sub_iff_lor_eq {a b ℓ : ℕ} (ha : a < 2 ^ ℓ) (hb : b < 2 ^ ℓ) :
    InTwoShadow (2 ^ ℓ - 1 - a) b ↔ a ||| b = 2 ^ ℓ - 1 := by
  rw [inTwoShadow_iff_testBit]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < ℓ
    · simp only [hi, decide_true]
      have hbit := h i
      rw [testBit_two_pow_sub_one_sub ha hi] at hbit
      cases ha_bit : a.testBit i
      · rw [ha_bit] at hbit
        simp [hbit rfl]
      · simp
    · have ha_false : a.testBit i = false :=
        Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by omega) (le_of_not_gt hi)))
      have hb_false : b.testBit i = false :=
        Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by omega) (le_of_not_gt hi)))
      simp [hi, ha_false, hb_false]
  · intro h i hsub
    have hi : i < ℓ := by
      by_contra hge
      have hlt : 2 ^ ℓ - 1 - a < 2 ^ i :=
        (Nat.sub_le _ _).trans_lt
          ((Nat.sub_lt (Nat.two_pow_pos ℓ) zero_lt_one).trans_le
            (Nat.pow_le_pow_right (by omega) (le_of_not_gt hge)))
      have hfalse := Nat.testBit_lt_two_pow hlt
      rw [hsub] at hfalse
      contradiction
    rw [testBit_two_pow_sub_one_sub ha hi, Bool.not_eq_true'] at hsub
    have hor := congrArg (fun n : ℕ ↦ n.testBit i) h
    rw [Nat.testBit_lor, hsub, Bool.false_or, Nat.testBit_two_pow_sub_one,
      decide_eq_true hi] at hor
    exact hor

/-- **Lucas's Theorem**: for a prime $p$ and non-negative integers $x, y < p^\ell$, the binomial
coefficient $\binom{x}{y}$ is congruent modulo $p$ to $\prod_{i=0}^{\ell-1} \binom{x_i}{y_i}$,
where $x_i = \lfloor x / p^i \rfloor \bmod p$ and $y_i = \lfloor y / p^i \rfloor \bmod p$ are the
base-$p$ digits of $x$ and $y$. -/
theorem lucas_theorem_modEq {p ℓ x y : ℕ} [Fact p.Prime] (hx : x < p ^ ℓ) (hy : y < p ^ ℓ) :
    x.choose y ≡ ∏ i ∈ Finset.range ℓ, (x / p ^ i % p).choose (y / p ^ i % p) [MOD p] :=
  Choose.choose_modEq_prod_range_choose_nat hx hy

private lemma div_two_pow_mod_two_eq_testBit_toNat (x i : ℕ) :
    x / 2 ^ i % 2 = (x.testBit i).toNat := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

/-- **Lucas's Theorem for $p = 2$**: $\binom{x}{y} \bmod 2 = 1$ if and only if $y \le_2 x$. -/
theorem choose_mod_two_eq_one_iff_inTwoShadow {x y : ℕ} :
    x.choose y % 2 = 1 ↔ InTwoShadow y x := by
  let ℓ := max x y + 1
  have hx : x < 2 ^ ℓ :=
    (Nat.le_max_left x y).trans_lt
      ((Nat.lt_succ_self _).trans_le (Nat.lt_pow_self (by omega)).le)
  have hy : y < 2 ^ ℓ :=
    (Nat.le_max_right x y).trans_lt
      ((Nat.lt_succ_self _).trans_le (Nat.lt_pow_self (by omega)).le)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := lucas_theorem_modEq (p := 2) hx hy
  simp only [Nat.ModEq, div_two_pow_mod_two_eq_testBit_toNat] at hmod
  rw [hmod, inTwoShadow_iff]
  have hfactor_one : ∀ i : ℕ,
      ((x.testBit i).toNat).choose ((y.testBit i).toNat) = 1 ↔
        (y.testBit i).toNat ≤ (x.testBit i).toNat := fun i ↦ by
    cases x.testBit i <;> cases y.testBit i <;> decide
  have hfactor_zero : ∀ i : ℕ,
      ((x.testBit i).toNat).choose ((y.testBit i).toNat) = 0 ↔
        ¬(y.testBit i).toNat ≤ (x.testBit i).toNat := fun i ↦ by
    cases x.testBit i <;> cases y.testBit i <;> decide
  constructor
  · intro hprod i
    by_cases hi : i < ℓ
    · by_contra hnot
      have hzero :
          (∏ j ∈ Finset.range ℓ, ((x.testBit j).toNat).choose ((y.testBit j).toNat)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hi) ((hfactor_zero i).mpr hnot)
      rw [hzero] at hprod
      contradiction
    · have hy_false : y.testBit i = false :=
        Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by omega) (le_of_not_gt hi)))
      simp [hy_false]
  · intro h
    have hone :
        (∏ j ∈ Finset.range ℓ, ((x.testBit j).toNat).choose ((y.testBit j).toNat)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ (hfactor_one j).mpr (h j)
    rw [hone]

/-- Over any characteristic-$2$ semiring $F$, the cast binomial coefficient $(\binom{x}{y} : F)$
equals $1$ if and only if $y \le_2 x$. -/
theorem cast_choose_eq_one_iff_inTwoShadow {F : Type*} [Semiring F] [Nontrivial F] [CharP F 2]
    {x y : ℕ} :
    (x.choose y : F) = 1 ↔ InTwoShadow y x := by
  have hcast : (x.choose y : F) = ((x.choose y % 2 : ℕ) : F) := by
    conv_lhs => rw [← Nat.div_add_mod (x.choose y) 2]
    rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul, zero_add]
  rw [hcast, ← choose_mod_two_eq_one_iff_inTwoShadow]
  rcases Nat.mod_two_eq_zero_or_one (x.choose y) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Over any characteristic-$2$ semiring $F$, the cast binomial coefficient $(\binom{x}{y} : F)$
equals $0$ if and only if $y \not\le_2 x$. -/
theorem cast_choose_eq_zero_iff_not_inTwoShadow {F : Type*} [Semiring F] [CharP F 2]
    {x y : ℕ} :
    (x.choose y : F) = 0 ↔ ¬InTwoShadow y x := by
  rw [CharP.cast_eq_zero_iff F 2, Nat.dvd_iff_mod_eq_zero,
    ← choose_mod_two_eq_one_iff_inTwoShadow]
  omega

end BitwiseAndLucas

/-! ### 3. Bivariate Polynomial Evaluation and Line Restriction -/

section BivarEvalAndLineRestriction

/-- Coordinate equivalence between `(Fin 2 → F) → F` and `(F × F) → F`. -/
def finTwoArrowLinearEquiv (F : Type*) [Semiring F] :
    ((Fin 2 → F) → F) ≃ₗ[F] ((F × F) → F) where
  toFun g p := g ![p.1, p.2]
  invFun h v := h (v 0, v 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := by
    ext v
    have hv : ![v 0, v 1] = v := by
      ext i
      fin_cases i <;> rfl
    simp [hv]
  right_inv _ := rfl

/-- Pointwise evaluation formula for `finTwoArrowLinearEquiv`. -/
@[simp, grind =]
theorem finTwoArrowLinearEquiv_apply (F : Type*) [Semiring F]
    (g : (Fin 2 → F) → F) (p : F × F) :
    finTwoArrowLinearEquiv F g p = g ![p.1, p.2] :=
  (rfl)

/-- The bivariate polynomial evaluation map
$\mathrm{eval}_F : F[X_0, X_1] \to_F (F \times F \to F)$ sending $P$ to $(x, y) \mapsto P(x, y)$. -/
def evalBivar (F : Type*) [CommSemiring F] :
    MvPolynomial (Fin 2) F →ₗ[F] ((F × F) → F) :=
  (finTwoArrowLinearEquiv F).toLinearMap.comp (TauCeti.evalFuncLinearMap F 2)

/-- Definitional formula for `evalBivar`. -/
theorem evalBivar_def (F : Type*) [CommSemiring F] :
    evalBivar F = (finTwoArrowLinearEquiv F).toLinearMap.comp (TauCeti.evalFuncLinearMap F 2) :=
  (rfl)

/-- Evaluating `evalBivar F P` at a point `p : F × F` evaluates `P` at `![p.1, p.2]`. -/
@[simp, grind =]
theorem evalBivar_apply (F : Type*) [CommSemiring F] (P : MvPolynomial (Fin 2) F) (p : F × F) :
    evalBivar F P p = MvPolynomial.eval ![p.1, p.2] P := by
  simp [evalBivar]

/-- Over a finite field $F$, restricting `evalBivar F` to bivariate polynomials of individual
degree at most $|F| - 1$ in each variable yields an $F$-linear equivalence onto
$(F \times F) \to F$. -/
def reducedBivarEvalEquiv (F : Type*) [Field F] [Fintype F] :
    TauCeti.reducedMvPolySubmodule F 2 ≃ₗ[F] ((F × F) → F) :=
  (TauCeti.reducedMvPolyEvalEquiv F 2).trans (finTwoArrowLinearEquiv F)

/-- Pointwise evaluation formula for `reducedBivarEvalEquiv`. -/
@[simp, grind =]
theorem reducedBivarEvalEquiv_apply (F : Type*) [Field F] [Fintype F]
    (P : TauCeti.reducedMvPolySubmodule F 2) (p : F × F) :
    reducedBivarEvalEquiv F P p = MvPolynomial.eval ![p.1, p.2] P.1 := by
  rw [reducedBivarEvalEquiv, LinearEquiv.trans_apply, finTwoArrowLinearEquiv_apply,
    TauCeti.reducedMvPolyEvalEquiv_apply]

/-- Pointwise evaluation formula for `(reducedBivarEvalEquiv F).symm`. -/
@[simp]
theorem eval_reducedBivarEvalEquiv_symm (F : Type*) [Field F] [Fintype F]
    (g : (F × F) → F) (p : F × F) :
    MvPolynomial.eval ![p.1, p.2] ((reducedBivarEvalEquiv F).symm g).1 = g p := by
  rw [← reducedBivarEvalEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Over a finite field $F$, `evalBivar F` is surjective onto all functions $F \times F \to F$. -/
theorem surjective_evalBivar (F : Type*) [Field F] [Finite F] :
    Function.Surjective (evalBivar F) := by
  let _ : Fintype F := Fintype.ofFinite F
  intro g
  refine ⟨((reducedBivarEvalEquiv F).symm g).1, ?_⟩
  ext p
  rw [evalBivar_apply, eval_reducedBivarEvalEquiv_symm]

/-- The univariate polynomial in $F[T]$ associated to a $1$-variable `MvPolynomial (Fin 1) F`
via `MvPolynomial.aeval (fun _ ↦ Polynomial.X)`. -/
private def mvPolyFinOneToPoly {F : Type*} [CommSemiring F] (f : MvPolynomial (Fin 1) F) :
    Polynomial F :=
  MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial F)) f

private lemma eval_mvPolyFinOneToPoly {F : Type*} [CommSemiring F]
    (f : MvPolynomial (Fin 1) F) (T : F) :
    (mvPolyFinOneToPoly f).eval T = MvPolynomial.eval (fun _ : Fin 1 ↦ T) f := by
  unfold mvPolyFinOneToPoly
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma support_mvPolyFinOneToPoly_lt {F : Type*} [Field F] [Fintype F]
    (f : TauCeti.reducedMvPolySubmodule F 1) {d : ℕ}
    (hd : d ∈ (mvPolyFinOneToPoly f.1).support) :
    d < Fintype.card F := by
  classical
  have hcoeff : (mvPolyFinOneToPoly f.1).coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd
  unfold mvPolyFinOneToPoly at hcoeff
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hcoeff
  simp only [Fin.prod_univ_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  obtain ⟨m, hm_supp, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have hmd : d = m 0 := by
    by_contra hne
    exact hm_ne (by simp [hne])
  rw [hmd]
  exact (TauCeti.mem_reducedMvPolySubmodule_iff.mp f.2) m hm_supp 0

/-- The **line restriction** $P|_L \in F[T]$ of a bivariate polynomial $P \in F[X_0, X_1]$ along
a parameterized curve/line $L : F \to F \times F$ over a finite field $F$, defined as the unique
univariate polynomial of degree at most $|F| - 1$ satisfying $(P|_L)(T) = P(L_1(T), L_2(T))$ for
all $T \in F$. -/
def polyLineRestriction {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (L : F → F × F) : Polynomial F :=
  mvPolyFinOneToPoly
    ((TauCeti.reducedMvPolyEvalEquiv F 1).symm (fun v : Fin 1 → F ↦ evalBivar F P (L (v 0)))).1

/-- Evaluating the line restriction `polyLineRestriction P L` at `T : F` agrees with evaluating
`P` at `L T`. -/
@[simp, grind =]
theorem eval_polyLineRestriction {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (L : F → F × F) (T : F) :
    (polyLineRestriction P L).eval T = evalBivar F P (L T) := by
  unfold polyLineRestriction
  rw [eval_mvPolyFinOneToPoly, TauCeti.eval_reducedMvPolyEvalEquiv_symm]

/-- Every nonzero monomial in `polyLineRestriction P L` has degree strictly less than $|F|$. -/
theorem support_polyLineRestriction_lt {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (L : F → F × F) {d : ℕ}
    (hd : d ∈ (polyLineRestriction P L).support) :
    d < Fintype.card F :=
  support_mvPolyFinOneToPoly_lt _ hd

/-- The degree `natDegree` of the line restriction $P|_L$ is at most $|F| - 1$. -/
theorem natDegree_polyLineRestriction_le {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (L : F → F × F) :
    (polyLineRestriction P L).natDegree ≤ Fintype.card F - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  by_contra hne
  have hlt := support_polyLineRestriction_lt P L (Polynomial.mem_support_iff.mpr hne)
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- Uniqueness of the line restriction $P|_L$: any polynomial $Q \in F[T]$ of degree strictly less
than $|F|$ whose evaluation at every $T \in F$ agrees with $P(L(T))$ is equal to
`polyLineRestriction P L`. -/
theorem polyLineRestriction_unique {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (L : F → F × F) {Q : Polynomial F}
    (hdeg : ∀ d ∈ Q.support, d < Fintype.card F)
    (heval : ∀ T : F, Q.eval T = evalBivar F P (L T)) :
    Q = polyLineRestriction P L := by
  classical
  by_contra hne
  have hdiff_ne : Q - polyLineRestriction P L ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : (Q - polyLineRestriction P L).natDegree < Fintype.card F := by
    have hle : (Q - polyLineRestriction P L).natDegree ≤ Fintype.card F - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
      have hd_ge : Fintype.card F ≤ d := by omega
      have hQ0 : Q.coeff d = 0 := by
        by_contra hQ
        exact (hdeg d (Polynomial.mem_support_iff.mpr hQ)).not_ge hd_ge
      have hP0 : (polyLineRestriction P L).coeff d = 0 := by
        by_contra hP
        exact (support_polyLineRestriction_lt P L
          (Polynomial.mem_support_iff.mpr hP)).not_ge hd_ge
      simp [hQ0, hP0]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  have hroots : (Finset.univ : Finset F).val ≤ (Q - polyLineRestriction P L).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_univ, Polynomial.count_roots]
    have hroot : (Q - polyLineRestriction P L).IsRoot a := by
      simp [Polynomial.IsRoot, heval a]
    exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hdiff_ne).mpr hroot)
  have hcard_le := (Multiset.card_le_card hroots).trans
    (Polynomial.card_roots' (Q - polyLineRestriction P L))
  rw [Finset.card_val, Finset.card_univ] at hcard_le
  exact hdiff_deg.not_ge hcard_le

end BivarEvalAndLineRestriction

/-! ### 4. Trace Function, Trace Codes, and Delsarte's Theorem -/

section TraceCodes

private lemma finiteDimensional_zmod (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] : FiniteDimensional (ZMod p) F := by
  let _ : Fintype F := Fintype.ofFinite F
  exact Module.finite_def.mpr
    ⟨Finset.univ, eq_top_iff.mpr fun x _ ↦ Submodule.subset_span (Finset.mem_univ x)⟩

/-- The finite-field trace map $\mathrm{tr}_p : F \to_{\mathbb{F}_p} \mathbb{F}_p$ from a field $F$
over its prime subfield $\mathbb{F}_p = \mathrm{ZMod}\, p$. -/
def fieldTrace (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] :
    F →ₗ[ZMod p] ZMod p :=
  Algebra.trace (ZMod p) F

/-- Definitional formula for `fieldTrace`. -/
theorem fieldTrace_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] :
    fieldTrace p F = Algebra.trace (ZMod p) F :=
  (rfl)

/-- In a finite field $F$ of degree $\ell = \dim_{\mathbb{F}_p} F$ over $\mathbb{F}_p$, the image
of the field trace $\mathrm{tr}_p(\alpha)$ in $F$ equals the Frobenius sum
$\sum_{i=0}^{\ell-1} \alpha^{p^i}$. -/
theorem algebraMap_fieldTrace_eq_sum_pow (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (α : F) :
    algebraMap (ZMod p) F (fieldTrace p F α) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod p) F), α ^ p ^ i := by
  have : FiniteDimensional (ZMod p) F := finiteDimensional_zmod p F
  simp_rw [fieldTrace_def, trace_eq_sum_automorphisms,
    ← (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).sum_comp,
    AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, pow_iterate, ZMod.card]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ α ^ p ^ i) (Module.finrank (ZMod p) F)

/-- The finite-field trace map $\mathrm{tr}_p : F \to \mathbb{F}_p$ is surjective. -/
theorem fieldTrace_surjective (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] :
    Function.Surjective (fieldTrace p F) := by
  have : FiniteDimensional (ZMod p) F := finiteDimensional_zmod p F
  exact Algebra.trace_surjective (ZMod p) F

/-- The coordinatewise trace map $\mathrm{tr}_p : F^\iota \to_{\mathbb{F}_p} \mathbb{F}_p^\iota$
applying `fieldTrace p F` to each coordinate. -/
def wordTrace (p : ℕ) [Fact p.Prime] (F ι : Type*) [Field F] [Algebra (ZMod p) F] :
    (ι → F) →ₗ[ZMod p] (ι → ZMod p) where
  toFun v i := fieldTrace p F (v i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

/-- Definitional formula for `wordTrace`. -/
theorem wordTrace_def (p : ℕ) [Fact p.Prime] (F ι : Type*) [Field F]
    [Algebra (ZMod p) F] :
    wordTrace p F ι =
      { toFun := fun v i ↦ fieldTrace p F (v i)
        map_add' := fun v w ↦ by ext i; simp
        map_smul' := fun c v ↦ by ext i; simp } :=
  (rfl)

/-- Applying `wordTrace` to a word `v` at coordinate `i` takes the field trace of `v i`. -/
@[simp, grind =]
theorem wordTrace_apply (p : ℕ) [Fact p.Prime] (F ι : Type*) [Field F]
    [Algebra (ZMod p) F] (v : ι → F) (i : ι) :
    wordTrace p F ι v i = fieldTrace p F (v i) :=
  (rfl)

/-- The **trace code** $\mathrm{tr}_p(\mathcal{C}) \subseteq \mathbb{F}_p^\iota$ of an $F$-linear
code $\mathcal{C} \subseteq F^\iota$, defined as the image of $\mathcal{C}$ (viewed as a
$\mathbb{F}_p$-submodule) under the coordinatewise trace map `wordTrace p F ι`. -/
def traceCode (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F] [Algebra (ZMod p) F]
    (C : TauCeti.LinearCode F ι) : TauCeti.LinearCode (ZMod p) ι :=
  (C.restrictScalars (ZMod p)).map (wordTrace p F ι)

/-- Definitional formula for `traceCode`. -/
theorem traceCode_def (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F]
    [Algebra (ZMod p) F] (C : TauCeti.LinearCode F ι) :
    traceCode p C = (C.restrictScalars (ZMod p)).map (wordTrace p F ι) :=
  (rfl)

/-- Membership characterization for `traceCode p C`. -/
@[simp, grind =]
theorem mem_traceCode_iff (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F]
    [Algebra (ZMod p) F] {C : TauCeti.LinearCode F ι} {w : ι → ZMod p} :
    w ∈ traceCode p C ↔ ∃ v ∈ C, wordTrace p F ι v = w :=
  Submodule.mem_map

/-- The carrier set of `traceCode p C` is the image of `C` under `wordTrace p F ι`. -/
theorem coe_traceCode (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F]
    [Algebra (ZMod p) F] (C : TauCeti.LinearCode F ι) :
    (traceCode p C : Set (ι → ZMod p)) = wordTrace p F ι '' (C : Set (ι → F)) :=
  (rfl)

/-- If an $F$-linear code $\mathcal{C} \subseteq F^\iota$ satisfies the $t$-DRGP through additive
group sums over pairwise disjoint repair groups $S_H \subseteq \iota \setminus \{i\}$ indexed by
$H \in \mathcal{H}$ with $|\mathcal{H}| = t$, then its trace code $\mathrm{tr}_p(\mathcal{C})$
also satisfies the $t$-DRGP by linearity of the field trace. -/
theorem hasDisjointRepairGroupProperty_traceCode_of_finset_sum_repair (p : ℕ) [Fact p.Prime]
    {F ι α : Type*} [Field F] [Algebra (ZMod p) F]
    {C : TauCeti.LinearCode F ι} {𝓗 : Finset α} {t : ℕ} (ht : #𝓗 = t)
    (hrepair : ∀ i : ι, ∃ S : α → Finset ι,
      (∀ H ∈ 𝓗, i ∉ S H) ∧
      (𝓗 : Set α).PairwiseDisjoint S ∧
      ∀ c ∈ C, ∀ H ∈ 𝓗, ∑ x ∈ S H, c x = c i) :
    HasDisjointRepairGroupProperty (traceCode p C : Set (ι → ZMod p)) t := by
  refine hasDisjointRepairGroupProperty_of_finset_sum_repair ht fun i ↦ ?_
  obtain ⟨S, hnotMem, hdisj, hsum⟩ := hrepair i
  refine ⟨S, hnotMem, hdisj, ?_⟩
  rintro w hw H hH
  obtain ⟨c, hc, rfl⟩ := mem_traceCode_iff p |>.mp hw
  simp only [wordTrace_apply, ← map_sum, hsum c hc H hH]

/-- **Delsarte's Trace Code Dimension Lower Bound**: for any $F$-linear code
$\mathcal{C} \subseteq F^\iota$ over a finite coordinate type $\iota$,
$\dim_F \mathcal{C} \le \dim_{\mathbb{F}_p} \mathrm{tr}_p(\mathcal{C})$. -/
theorem finrank_le_finrank_traceCode (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Finite ι] (C : TauCeti.LinearCode F ι) :
    Module.finrank F C ≤ Module.finrank (ZMod p) (traceCode p C) := by
  obtain ⟨s, hs_fin, hinfo⟩ := TauCeti.exists_isInformationSet C
  let _ : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = Module.finrank F C := by
    rw [Set.fintypeCard_eq_ncard, hinfo.ncard_eq_finrank]
  let res : traceCode p C →ₗ[ZMod p] (s → ZMod p) :=
    (LinearMap.funLeft (ZMod p) (ZMod p) (Subtype.val : s → ι)).domRestrict (traceCode p C)
  have hres_surj : Function.Surjective res := by
    intro y
    choose g hg using fieldTrace_surjective p F
    obtain ⟨c, hc⟩ := hinfo.surjective (fun i : s ↦ g (y i))
    refine ⟨⟨wordTrace p F ι c.1, mem_traceCode_iff p |>.mpr ⟨c.1, c.2, rfl⟩⟩, ?_⟩
    ext i
    change fieldTrace p F (c.1 i.1) = y i
    have hci := congrFun hc i
    dsimp at hci
    rw [hci, hg]
  have hfin_le := LinearMap.finrank_le_finrank_of_surjective hres_surj
  simpa [Module.finrank_fintype_fun_eq_card, hcard_s] using hfin_le

/-- **Delsarte's Trace Code Dimension Upper Bound**: for any $F$-linear code
$\mathcal{C} \subseteq F^\iota$ over a finite coordinate type $\iota$,
$\dim_{\mathbb{F}_p} \mathrm{tr}_p(\mathcal{C}) \le
\dim_{\mathbb{F}_p} F \cdot \dim_F \mathcal{C}$. -/
theorem finrank_traceCode_le_mul (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Finite ι] (C : TauCeti.LinearCode F ι) :
    Module.finrank (ZMod p) (traceCode p C) ≤
      Module.finrank (ZMod p) F * Module.finrank F C := by
  have : FiniteDimensional (ZMod p) F := finiteDimensional_zmod p F
  have : FiniteDimensional (ZMod p) (C.restrictScalars (ZMod p)) :=
    Module.Finite.trans F (C.restrictScalars (ZMod p))
  have hmap :
      Module.finrank (ZMod p) (traceCode p C) ≤
        Module.finrank (ZMod p) (C.restrictScalars (ZMod p)) :=
    Submodule.finrank_map_le (wordTrace p F ι) (C.restrictScalars (ZMod p))
  have hmul :
      Module.finrank (ZMod p) (C.restrictScalars (ZMod p)) =
        Module.finrank (ZMod p) F * Module.finrank F C :=
    (Module.finrank_mul_finrank (ZMod p) F C).symm
  exact hmap.trans hmul.le

/-- **Theorem (Delsarte's Trace Code Dimension Bounds)**: for any $\mathbb{F}_{p^\ell}$-linear code
$\mathcal{C} \subseteq \mathbb{F}_{p^\ell}^\iota$ over a finite field $F$ of degree
$\ell = \dim_{\mathbb{F}_p} F$ and finite coordinate type $\iota$,
$\dim_F \mathcal{C} \le \dim_{\mathbb{F}_p} \mathrm{tr}_p(\mathcal{C}) \le
\ell \cdot \dim_F \mathcal{C}$. -/
theorem delsarte_traceCode_dimension_bounds (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Finite ι] (C : TauCeti.LinearCode F ι) {ℓ : ℕ}
    (hℓ : Module.finrank (ZMod p) F = ℓ) :
    codeDimension C ≤ codeDimension (traceCode p C) ∧
      codeDimension (traceCode p C) ≤ ℓ * codeDimension C := by
  simp only [codeDimension_def]
  exact ⟨finrank_le_finrank_traceCode p C, hℓ ▸ finrank_traceCode_le_mul p C⟩

/-- Taking the trace code does not increase the code redundancy:
$\mathrm{codeRedundancy}(\mathrm{tr}_p(\mathcal{C})) \le \mathrm{codeRedundancy}(\mathcal{C})$. -/
theorem codeRedundancy_traceCode_le (p : ℕ) [Fact p.Prime] {F ι : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype ι] (C : TauCeti.LinearCode F ι) :
    codeRedundancy (traceCode p C) ≤ codeRedundancy C := by
  have hle := finrank_le_finrank_traceCode p C
  rw [codeRedundancy_def, codeRedundancy_def]
  omega

end TraceCodes

end Papers.arxiv_2011_12435
