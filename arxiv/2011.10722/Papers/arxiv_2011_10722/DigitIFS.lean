module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coons and James Evans, "A sequential
   view of self--similar measures, or, What the ghosts of Mahler and Cantor can teach us about
   dimension", arXiv:2011.10722 (v1), https://arxiv.org/abs/2011.10722v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords

/-!
# Missing $q$-ary Digit Iterated Function Systems and Hausdorff Dimension (`arXiv:2011.10722v1`)

This module formalizes under standard Lean axioms the geometric and fractal-analytic side of
Michael Coons and James Evans, *"A sequential view of self--similar measures, or, What the ghosts
of Mahler and Cantor can teach us about dimension"* (`arXiv:2011.10722v1`,
`CoonsEvansIFSghostarXiv.tex`).

All declarations in this module live in `namespace Papers.arxiv_2011_10722`, covering:

1. **Base-$q$ digit contractions, level sets, and missing-digit sets**: the affine contractions
   `digitContraction` $S_a(x) = (x + a)/q$, the set-level union step operator `digitStepSet`, the
   $k$-th level sets `digitLevelSet` $E_k = S^k([0, 1])$, and the missing-$q$-ary-digit set
   `missingDigitSet` $F \subseteq [0, 1]$ of real numbers representable via `Real.ofDigits` with
   digits in $A$.
2. **Word cylinder decomposition and Lebesgue measure**: finite base-$q$ word evaluation
   `digitWordNat` and level-$k$ closed cylinders `digitCylinder`, injectivity on base-$q$ words,
   exact decomposition $E_k = \bigcup_{w \in A^k} I_w$ into $|A|^k$ closed intervals of length
   $q^{-k}$ with pairwise null-overlapping intersections, decreasing nesting
   $E_{k+1} \subseteq E_k$, Lebesgue measure $\lambda(E_k) = (|A|/q)^k$, null Lebesgue measure
   $\lambda(F) = 0$ when $|A| < q$, and almost everywhere disjointness of branch images
   $S_{a_1}(E_k) \cap S_{a_2}(E_k)$ for $a_1 \ne a_2$.
3. **Decreasing intersection and Hutchinson--Barnsley attractor**: coincidence
   $F = \bigcap_{k \ge 0} E_k$, connection to `Dynamics.IsContractingSimilarity`,
   `Dynamics.IsHyperbolicIFSWith`, `Dynamics.IsHyperbolicIFS`, and `Dynamics.SatisfiesOSC`
   (witnessed by $(0, 1)$) via `digitIFS`, self-similarity $S(F) = F$, equality with the unique
   nonempty compact attractor, and Hausdorff metric convergence $E_k \to F$.
4. **Hausdorff dimension of missing-digit sets**: unconditional proof of
   $\dim_{\mathrm{H}}(F) = \log_q(|A|)$ (`dimH_missingDigitSet`) for all integers $q \ge 2$ and
   $A \subseteq \{0, \ldots, q - 1\}$ with $0 \in A$, handling both the singleton case $|A| = 1$
   ($F = \{0\}$) and $|A| \ge 2$ via natural cylinder coverings and upper Ahlfors regularity
   under the Open Set Condition.
5. **Middle-thirds Cantor specialization ($q = 3$, $A = \{0, 2\}$)**: exact identification of
   `digitLevelSet 3 {0, 2} k` with `preCantorSet k` and `missingDigitSet 3 {0, 2}` with
   `cantorSet`, together with $\lambda(E_k) = (2/3)^k$, $\lambda(C) = 0$, and
   $\dim_{\mathrm{H}}(C) = \log_3(2)$.

## Main declarations

- `digitContraction`, `digitStepSet`, `digitLevelSet`, `missingDigitSet`: base-$q$ affine
  contractions, set-level union operator, level sets $E_k$, and missing-digit set $F$.
- `digitWordNat`, `digitCylinder`, `injOn_digitWordNat`,
  `digitWordNat_injective_of_subset_range`, `digitLevelSet_eq_iUnion_digitCylinder`,
  `volume_inter_digitCylinder`, `digitLevelSet_antitone`, `volume_digitLevelSet`,
  `volume_missingDigitSet_eq_zero`, `volume_inter_image_digitLevelSet`,
  `pairwise_aeDisjoint_image_digitLevelSet`: word-cylinder structure and Lebesgue measure formulas.
- `missingDigitSet_eq_iInter_digitLevelSet`, `digitIFS`,
  `isContractingSimilarity_digitIFS`, `isHyperbolicIFSWith_digitIFS`,
  `isHyperbolicIFS_digitIFS`, `satisfiesOSC_digitIFS`, `digitStepSet_missingDigitSet`,
  `missingDigitSet_eq_attractor`, `eq_missingDigitSet_of_digitStepSet_eq`,
  `existsUnique_isCompact_nonempty_digitStepSet_eq`, `tendsto_hausdorffEDist_digitLevelSet`,
  `tendsto_hausdorffDist_digitLevelSet`: intersection and Hutchinson attractor characterizations.
- `hausdorffMeasure_missingDigitSet_le_one`, `hausdorffMeasure_missingDigitSet_ne_zero`,
  `dimH_missingDigitSet`: Hausdorff measure bounds and exact Hausdorff dimension
  $\dim_{\mathrm{H}}(F) = \log_q(|A|)$.
- `digitLevelSet_cantor`, `missingDigitSet_cantor`, `volume_digitLevelSet_cantor`,
  `volume_missingDigitSet_cantor`, `dimH_missingDigitSet_cantor`, `dimH_cantorSet_eq_logb`:
  middle-thirds Cantor set specialization.

## Source correspondence

- `CoonsEvansIFSghostarXiv.tex`:
  - Introduction &  (lines 99--124): `digitLevelSet_cantor`,
    `missingDigitSet_cantor`, `volume_digitLevelSet_cantor`, `volume_missingDigitSet_cantor`,
    `dimH_cantorSet_eq_logb`.
  -  (first equality) & Section 2 ,  (lines 157--158,
    176--177): `digitContraction`, `missingDigitSet`, `digitIFS`,
    `missingDigitSet_eq_attractor`, `dimH_missingDigitSet`.
  - Section 3 level-set construction (lines 198--199): `digitStepSet`, `digitLevelSet`,
    `digitCylinder`, `digitLevelSet_eq_iUnion_digitCylinder`, `volume_digitLevelSet`,
    `volume_missingDigitSet_eq_zero`, `missingDigitSet_eq_iInter_digitLevelSet`,
    `volume_inter_image_digitLevelSet`, `pairwise_aeDisjoint_image_digitLevelSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2011_10722

/-! ### 1. Base-$q$ Contractions, Level Sets, and Missing-Digit Set -/

section Definitions

/-- The base-$q$ affine digit contraction $S_a(x) = (x + a)/q$ on $\mathbb{R}$. -/
noncomputable def digitContraction (q a : ℕ) (x : ℝ) : ℝ :=
  (x + (a : ℝ)) / (q : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2011_10722.digitContraction`. -/
theorem digitContraction_def (q a : ℕ) :
    digitContraction q a = fun x : ℝ ↦ (x + (a : ℝ)) / (q : ℝ) :=
  rfl

@[simp, grind =]
theorem digitContraction_apply (q a : ℕ) (x : ℝ) :
    digitContraction q a x = (x + (a : ℝ)) / (q : ℝ) :=
  rfl

/-- `Papers.arxiv_2011_10722.digitContraction` is continuous for all $q, a \in \mathbb{N}$. -/
theorem continuous_digitContraction (q a : ℕ) : Continuous (digitContraction q a) := by
  rw [digitContraction_def]
  fun_prop

/-- `digitContraction` is Borel measurable for all $q, a \in \mathbb{N}$. -/
theorem measurable_digitContraction (q a : ℕ) : Measurable (digitContraction q a) :=
  (continuous_digitContraction q a).measurable

/-- For $q > 0$, `digitContraction q a` is strictly increasing. -/
theorem strictMono_digitContraction {q : ℕ} (hq : 0 < q) (a : ℕ) :
    StrictMono (digitContraction q a) := by
  intro x y hxy
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  exact div_lt_div_of_pos_right (by linarith) hqR

/-- For $q > 0$, `digitContraction q a` is injective. -/
theorem injective_digitContraction {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Injective (digitContraction q a) :=
  (strictMono_digitContraction hq a).injective

/-- Image of a closed interval $[u, v]$ under `digitContraction q a` when $q > 0$. -/
theorem digitContraction_image_Icc {q : ℕ} (hq : 0 < q) (a : ℕ) (u v : ℝ) :
    digitContraction q a '' Icc u v = Icc ((u + (a : ℝ)) / (q : ℝ)) ((v + (a : ℝ)) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  ext y
  simp only [mem_image, mem_Icc, digitContraction_apply]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ⟨y * (q : ℝ) - (a : ℝ), ?_, ?_⟩⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨div_le_div_of_nonneg_right (by linarith) hqR.le,
      div_le_div_of_nonneg_right (by linarith) hqR.le⟩
  · exact ⟨by linarith [(div_le_iff₀ hqR).mp hy1], by linarith [(le_div_iff₀ hqR).mp hy2]⟩
  · field_simp [hqR.ne']
    ring

/-- When $a < q$, `digitContraction q a` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_digitContraction_Icc {q a : ℕ} (ha : a < q) :
    MapsTo (digitContraction q a) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  rintro x ⟨hx0, hx1⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ha)
  have ha1 : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  rw [mem_Icc, digitContraction_apply]
  exact ⟨div_nonneg (by positivity) hqR.le, (div_le_one hqR).mpr (by linarith)⟩

/-- Lebesgue measure of the image of a set under `digitContraction q a` for $q > 0$. -/
theorem volume_image_digitContraction {q : ℕ} (hq : 0 < q) (a : ℕ) (E : Set ℝ) :
    volume (digitContraction q a '' E) = volume E / (q : ℝ≥0∞) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have himg : digitContraction q a '' E =
      (fun y : ℝ ↦ y + -(a : ℝ) / (q : ℝ)) ⁻¹' ((fun z : ℝ ↦ (q : ℝ) * z) ⁻¹' E) := by
    ext y
    simp only [mem_image, mem_preimage, digitContraction_apply]
    refine ⟨?_, fun hy ↦ ⟨(q : ℝ) * (y + -(a : ℝ) / (q : ℝ)), hy, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      field_simp [hqR.ne']
      ring
    · field_simp [hqR.ne']
      ring
  rw [himg, measure_preimage_add_right, Real.volume_preimage_mul_left hqR.ne',
    abs_inv, abs_of_pos hqR, ENNReal.ofReal_inv_of_pos hqR, ENNReal.ofReal_natCast,
    ENNReal.div_eq_inv_mul]

/-- The set-level union step operator $S(E) = \bigcup_{a \in A} S_a(E)$ associated with base $q$
and digit set $A$. -/
noncomputable def digitStepSet (q : ℕ) (A : Finset ℕ) (E : Set ℝ) : Set ℝ :=
  ⋃ a ∈ A, digitContraction q a '' E

/-- Definitional unfolding of `digitStepSet`. -/
theorem digitStepSet_def (q : ℕ) (A : Finset ℕ) :
    digitStepSet q A = fun E : Set ℝ ↦ ⋃ a ∈ A, digitContraction q a '' E :=
  rfl

@[simp, grind =]
theorem digitStepSet_apply (q : ℕ) (A : Finset ℕ) (E : Set ℝ) :
    digitStepSet q A E = ⋃ a ∈ A, digitContraction q a '' E :=
  rfl

@[grind =]
theorem mem_digitStepSet_iff {q : ℕ} {A : Finset ℕ} {E : Set ℝ} {x : ℝ} :
    x ∈ digitStepSet q A E ↔ ∃ a ∈ A, ∃ y ∈ E, digitContraction q a y = x := by
  simp

/-- Monotonicity of `digitStepSet q A` as a self-map on `Set ℝ`. -/
theorem mono_digitStepSet (q : ℕ) (A : Finset ℕ) : Monotone (digitStepSet q A) :=
  fun _ _ h ↦ iUnion₂_mono fun _ _ ↦ image_mono h

/-- Inclusion monotonicity of `digitStepSet`. -/
theorem digitStepSet_mono {q : ℕ} {A : Finset ℕ} {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) :
    digitStepSet q A E₁ ⊆ digitStepSet q A E₂ :=
  mono_digitStepSet q A h

/-- Each branch image $S_a(E)$ ($a \in A$) is contained in `digitStepSet q A E`. -/
theorem image_subset_digitStepSet {q a : ℕ} {A : Finset ℕ} (ha : a ∈ A) (E : Set ℝ) :
    digitContraction q a '' E ⊆ digitStepSet q A E :=
  fun _ hx ↦ mem_digitStepSet_iff.mpr ⟨a, ha, hx⟩

/-- If $A \subseteq \{0, \ldots, q - 1\}$ and $E \subseteq [0, 1]$, then
`digitStepSet q A E ⊆ [0, 1]`. -/
theorem digitStepSet_subset_Icc {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) {E : Set ℝ}
    (hE : E ⊆ Icc (0 : ℝ) 1) : digitStepSet q A E ⊆ Icc (0 : ℝ) 1 :=
  iUnion₂_subset fun _ ha ↦
    (image_mono hE).trans (mapsTo_digitContraction_Icc (Finset.mem_range.mp (hA ha))).image_subset

/-- The $k$-th level set $E_k = S^k([0, 1])$ in the iterated construction of the missing-digit set.
-/
noncomputable def digitLevelSet (q : ℕ) (A : Finset ℕ) (k : ℕ) : Set ℝ :=
  (digitStepSet q A)^[k] (Icc 0 1)

/-- Definitional unfolding of `digitLevelSet`. -/
theorem digitLevelSet_def (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    digitLevelSet q A k = (digitStepSet q A)^[k] (Icc 0 1) :=
  rfl

@[simp, grind =]
theorem digitLevelSet_zero (q : ℕ) (A : Finset ℕ) :
    digitLevelSet q A 0 = Icc 0 1 :=
  rfl

/-- Outer-step recursion $E_{k+1} = S(E_k)$ for `digitLevelSet`. -/
theorem digitLevelSet_succ (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    digitLevelSet q A (k + 1) = digitStepSet q A (digitLevelSet q A k) :=
  Function.iterate_succ_apply' (digitStepSet q A) k (Icc 0 1)

/-- Inner-step recursion $E_{k+1} = S^k(S([0, 1]))$ for `digitLevelSet`. -/
theorem digitLevelSet_succ' (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    digitLevelSet q A (k + 1) = (digitStepSet q A)^[k] (digitStepSet q A (Icc 0 1)) :=
  Function.iterate_succ_apply (digitStepSet q A) k (Icc 0 1)

/-- Explicit union recursion $E_{k+1} = \bigcup_{a \in A} S_a(E_k)$ for `digitLevelSet`. -/
theorem digitLevelSet_succ_eq_iUnion (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    digitLevelSet q A (k + 1) = ⋃ a ∈ A, digitContraction q a '' digitLevelSet q A k :=
  digitLevelSet_succ q A k

/-- The missing-$q$-ary-digit set $F \subseteq [0, 1]$ consisting of all real numbers representable
in base $q$ via `Real.ofDigits` using only digits in $A$. -/
noncomputable def missingDigitSet (q : ℕ) (A : Finset ℕ) : Set ℝ :=
  {x : ℝ | ∃ d : ℕ → Fin q, (∀ k : ℕ, (d k : ℕ) ∈ A) ∧ Real.ofDigits d = x}

/-- Definitional unfolding of `Papers.arxiv_2011_10722.missingDigitSet`. -/
theorem missingDigitSet_def (q : ℕ) (A : Finset ℕ) :
    missingDigitSet q A =
      {x : ℝ | ∃ d : ℕ → Fin q, (∀ k : ℕ, (d k : ℕ) ∈ A) ∧ Real.ofDigits d = x} :=
  rfl

@[simp, grind =]
theorem mem_missingDigitSet_iff {q : ℕ} {A : Finset ℕ} {x : ℝ} :
    x ∈ missingDigitSet q A ↔
      ∃ d : ℕ → Fin q, (∀ k : ℕ, (d k : ℕ) ∈ A) ∧ Real.ofDigits d = x :=
  Iff.rfl

end Definitions

/-! ### 2. Word Cylinder Decomposition, Nesting, and Lebesgue Measure of $E_k$ -/

section WordCylindersAndVolume

/-- Natural number value $\sum_{i=0}^{k-1} w_i q^{k - 1 - i}$ of a length-$k$ base-$q$ word
$w : \mathrm{Fin}\,k \to \mathbb{N}$. -/
def digitWordNat (q : ℕ) {k : ℕ} (w : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, w i * q ^ (k - 1 - (i : ℕ))

/-- Definitional unfolding of `Papers.arxiv_2011_10722.digitWordNat`. -/
theorem digitWordNat_def (q : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    digitWordNat q w = ∑ i : Fin k, w i * q ^ (k - 1 - (i : ℕ)) :=
  rfl

@[simp, grind =]
theorem digitWordNat_zero (q : ℕ) (w : Fin 0 → ℕ) : digitWordNat q w = 0 := by
  simp [digitWordNat]

/-- Prepending a leading digit $a$ to a length-$k$ word adds $a q^k$ to `digitWordNat`. -/
@[simp, grind =]
theorem digitWordNat_cons (q a : ℕ) {k : ℕ} (u : Fin k → ℕ) :
    digitWordNat q (Fin.cons a u) = a * q ^ k + digitWordNat q u := by
  rw [digitWordNat_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.cons_zero, Fin.val_succ,
    Fin.cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : k - (i.1 + 1) = k - 1 - i.1 := by omega
  rw [hexp]

/-- Appending a trailing digit $a$ to a length-$k$ word multiplies `digitWordNat` by $q$ and adds
$a$. -/
@[simp, grind =]
theorem digitWordNat_snoc (q : ℕ) {k : ℕ} (u : Fin k → ℕ) (a : ℕ) :
    digitWordNat q (Fin.snoc u a) = digitWordNat q u * q + a := by
  rw [digitWordNat_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Nat.add_sub_cancel, Fin.snoc_castSucc, Fin.val_last, tsub_self,
    pow_zero, mul_one, Fin.snoc_last]
  congr 1
  rw [digitWordNat_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : k - i.1 = k - 1 - i.1 + 1 := by omega
  rw [hexp, pow_succ, mul_assoc]

/-- Any length-$k$ word with digits strictly less than $q$ has `digitWordNat` strictly less than
$q^k$. -/
theorem digitWordNat_lt_pow {q k : ℕ} {w : Fin k → ℕ} (hw : ∀ i : Fin k, w i < q) :
    digitWordNat q w < q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Fin.cons_self_tail w, digitWordNat_cons]
    have htail : digitWordNat q (Fin.tail w) < q ^ k := ih fun i ↦ hw i.succ
    have hw0 : w 0 + 1 ≤ q := Nat.succ_le_of_lt (hw 0)
    calc w 0 * q ^ k + digitWordNat q (Fin.tail w)
        < w 0 * q ^ k + q ^ k := Nat.add_lt_add_left htail _
      _ = (w 0 + 1) * q ^ k := by ring
      _ ≤ q * q ^ k := Nat.mul_le_mul_right _ hw0
      _ = q ^ (k + 1) := by rw [pow_succ']

/-- Specialization of `digitWordNat_lt_pow` to words $w : \mathrm{Fin}\,k \to A$ with
$A \subseteq \{0, \ldots, q - 1\}$. -/
theorem digitWordNat_lt_pow_of_subset_range {q k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (w : Fin k → A) : digitWordNat q (fun i ↦ (w i : ℕ)) < q ^ k :=
  digitWordNat_lt_pow fun i ↦ Finset.mem_range.mp (hA (w i).2)

/-- `Papers.arxiv_2011_10722.digitWordNat` is injective on the set of length-$k$ words with digits
strictly less than $q$. -/
theorem injOn_digitWordNat (q k : ℕ) :
    InjOn (digitWordNat q (k := k)) {w : Fin k → ℕ | ∀ i : Fin k, w i < q} := by
  induction k with
  | zero =>
    intro w₁ _ w₂ _ _
    exact Subsingleton.elim w₁ w₂
  | succ k ih =>
    intro w₁ hw₁ w₂ hw₂ heq
    rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, digitWordNat_cons,
      digitWordNat_cons] at heq
    have ht₁ : digitWordNat q (Fin.tail w₁) < q ^ k := digitWordNat_lt_pow fun i ↦ hw₁ i.succ
    have ht₂ : digitWordNat q (Fin.tail w₂) < q ^ k := digitWordNat_lt_pow fun i ↦ hw₂ i.succ
    have h0 : w₁ 0 = w₂ 0 := by
      rcases lt_trichotomy (w₁ 0) (w₂ 0) with hlt | h0 | hgt
      · exfalso
        have hle : (w₁ 0 + 1) * q ^ k ≤ w₂ 0 * q ^ k :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
        have : w₁ 0 * q ^ k + digitWordNat q (Fin.tail w₁) < (w₁ 0 + 1) * q ^ k := by
          calc w₁ 0 * q ^ k + digitWordNat q (Fin.tail w₁)
              < w₁ 0 * q ^ k + q ^ k := Nat.add_lt_add_left ht₁ _
            _ = (w₁ 0 + 1) * q ^ k := by ring
        omega
      · exact h0
      · exfalso
        have hle : (w₂ 0 + 1) * q ^ k ≤ w₁ 0 * q ^ k :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
        have : w₂ 0 * q ^ k + digitWordNat q (Fin.tail w₂) < (w₂ 0 + 1) * q ^ k := by
          calc w₂ 0 * q ^ k + digitWordNat q (Fin.tail w₂)
              < w₂ 0 * q ^ k + q ^ k := Nat.add_lt_add_left ht₂ _
            _ = (w₂ 0 + 1) * q ^ k := by ring
        omega
    rw [h0] at heq
    have htail_eq : Fin.tail w₁ = Fin.tail w₂ :=
      ih (fun i ↦ hw₁ i.succ) (fun i ↦ hw₂ i.succ) (Nat.add_left_cancel heq)
    rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h0, htail_eq]

/-- When $A \subseteq \{0, \ldots, q - 1\}$, `digitWordNat` is injective on
$\mathrm{Fin}\,k \to A$. -/
theorem digitWordNat_injective_of_subset_range {q k : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) :
    Injective (fun w : Fin k → A ↦ digitWordNat q (fun i ↦ (w i : ℕ))) := by
  intro w₁ w₂ heq
  have hw := injOn_digitWordNat q k
    (fun i ↦ Finset.mem_range.mp (hA (w₁ i).2))
    (fun i ↦ Finset.mem_range.mp (hA (w₂ i).2)) heq
  funext i
  exact Subtype.ext (congr_fun hw i)

/-- Closed base-$q$ cylinder interval $[m / q^k, (m + 1) / q^k]$ associated with a length-$k$ word
$w$, where $m = \mathrm{digitWordNat}(q, w)$. -/
noncomputable def digitCylinder (q : ℕ) {k : ℕ} (w : Fin k → ℕ) : Set ℝ :=
  Icc ((digitWordNat q w : ℝ) / (q : ℝ) ^ k) (((digitWordNat q w : ℝ) + 1) / (q : ℝ) ^ k)

/-- Definitional unfolding of `Papers.arxiv_2011_10722.digitCylinder`. -/
theorem digitCylinder_def (q : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    digitCylinder q w =
      Icc ((digitWordNat q w : ℝ) / (q : ℝ) ^ k) (((digitWordNat q w : ℝ) + 1) / (q : ℝ) ^ k) :=
  rfl

@[simp, grind =]
theorem digitCylinder_zero (q : ℕ) (w : Fin 0 → ℕ) :
    digitCylinder q w = Icc 0 1 := by
  simp [digitCylinder]

/-- Every base-$q$ cylinder is compact. -/
theorem isCompact_digitCylinder (q : ℕ) {k : ℕ} (w : Fin k → ℕ) : IsCompact (digitCylinder q w) :=
  isCompact_Icc

/-- Every base-$q$ cylinder is closed. -/
theorem isClosed_digitCylinder (q : ℕ) {k : ℕ} (w : Fin k → ℕ) : IsClosed (digitCylinder q w) :=
  isClosed_Icc

/-- Every base-$q$ cylinder is Borel measurable. -/
theorem measurableSet_digitCylinder (q : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    MeasurableSet (digitCylinder q w) :=
  measurableSet_Icc

/-- If all digits of $w$ are strictly less than $q$, then `digitCylinder q w ⊆ [0, 1]`. -/
theorem digitCylinder_subset_Icc {q k : ℕ} {w : Fin k → ℕ} (hw : ∀ i : Fin k, w i < q) :
    digitCylinder q w ⊆ Icc (0 : ℝ) 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hq : 0 < q := Nat.zero_lt_of_lt (hw ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hqR : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
    have hlt : digitWordNat q w + 1 ≤ q ^ k := Nat.succ_le_of_lt (digitWordNat_lt_pow hw)
    refine Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hqR.le) ?_
    exact (div_le_one hqR).mpr (by exact_mod_cast hlt)

/-- Applying `digitContraction q a` to `digitCylinder q u` yields `digitCylinder q (Fin.cons a u)`
for $q > 0$. -/
theorem digitContraction_image_digitCylinder {q : ℕ} (hq : 0 < q) (a : ℕ) {k : ℕ}
    (u : Fin k → ℕ) :
    digitContraction q a '' digitCylinder q u = digitCylinder q (Fin.cons a u) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [digitCylinder_def, digitContraction_image_Icc hq, digitCylinder_def, digitWordNat_cons]
  push_cast
  congr 1 <;>
    · rw [pow_succ]
      field_simp [hqR.ne']
      ring

/-- Appending a digit $a < q$ refines the cylinder:
`digitCylinder q (Fin.snoc u a) ⊆ digitCylinder q u`. -/
theorem digitCylinder_snoc_subset {q k : ℕ} (u : Fin k → ℕ) {a : ℕ} (ha : a < q) :
    digitCylinder q (Fin.snoc u a) ⊆ digitCylinder q u := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ha)
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hqR k
  have hqk1 : (0 : ℝ) < (q : ℝ) ^ (k + 1) := pow_pos hqR (k + 1)
  have ha1 : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  rw [digitCylinder_def, digitCylinder_def, digitWordNat_snoc]
  push_cast
  refine Icc_subset_Icc ?_ ?_
  · rw [div_le_div_iff₀ hqk hqk1, pow_succ]
    nlinarith [ (Nat.cast_nonneg a : (0 : ℝ) ≤ a) ]
  · rw [div_le_div_iff₀ hqk1 hqk, pow_succ]
    nlinarith

/-- Extended diameter of a level-$k$ base-$q$ cylinder for $q > 0$. -/
@[simp, grind =]
theorem ediam_digitCylinder {q : ℕ} (hq : 0 < q) {k : ℕ} (w : Fin k → ℕ) :
    ediam (digitCylinder q w) = ((q : ℝ≥0∞) ^ k)⁻¹ := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hqR k
  let l : ℝ := (digitWordNat q w : ℝ) / (q : ℝ) ^ k
  let r : ℝ := ((digitWordNat q w : ℝ) + 1) / (q : ℝ) ^ k
  have hsub : r - l = ((q : ℝ) ^ k)⁻¹ := by
    dsimp [l, r]
    field_simp [hqk.ne']
    ring
  have hlr : l ≤ r := by linarith [inv_pos.mpr hqk]
  rw [digitCylinder_def, Real.ediam_Icc, hsub, ENNReal.ofReal_inv_of_pos hqk,
    ENNReal.ofReal_pow hqR.le, ENNReal.ofReal_natCast]

/-- Lebesgue measure of a level-$k$ base-$q$ cylinder for $q > 0$. -/
@[simp, grind =]
theorem volume_digitCylinder {q : ℕ} (hq : 0 < q) {k : ℕ} (w : Fin k → ℕ) :
    volume (digitCylinder q w) = ((q : ℝ≥0∞) ^ k)⁻¹ := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hqR k
  rw [digitCylinder_def, Real.volume_Icc]
  have hsub : ((digitWordNat q w : ℝ) + 1) / (q : ℝ) ^ k -
      (digitWordNat q w : ℝ) / (q : ℝ) ^ k = ((q : ℝ) ^ k)⁻¹ := by
    field_simp [hqk.ne']
    ring
  rw [hsub, ENNReal.ofReal_inv_of_pos hqk, ENNReal.ofReal_pow hqR.le, ENNReal.ofReal_natCast]

/-- Word-cylinder decomposition of the $k$-th level set: for $q > 0$,
$E_k = \bigcup_{w : \mathrm{Fin}\,k \to A} I_w$. -/
theorem digitLevelSet_eq_iUnion_digitCylinder {q : ℕ} (hq : 0 < q) (A : Finset ℕ) (k : ℕ) :
    digitLevelSet q A k = ⋃ w : Fin k → A, digitCylinder q (fun i ↦ (w i : ℕ)) := by
  induction k with
  | zero =>
    ext x
    simp
  | succ k ih =>
    rw [digitLevelSet_succ_eq_iUnion, ih]
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨a, ha, y, ⟨u, hy⟩, rfl⟩
      let w : Fin (k + 1) → A := Fin.cons ⟨a, ha⟩ u
      refine ⟨w, ?_⟩
      have hfun : (fun i : Fin (k + 1) ↦ (w i : ℕ)) =
          Fin.cons a (fun i : Fin k ↦ (u i : ℕ)) := by
        ext i
        cases i using Fin.cases <;> rfl
      rw [hfun, ← digitContraction_image_digitCylinder hq]
      exact ⟨y, hy, rfl⟩
    · rintro ⟨w, hx⟩
      have hfun : (fun i : Fin (k + 1) ↦ (w i : ℕ)) =
          Fin.cons (w 0 : ℕ) (fun i : Fin k ↦ (Fin.tail w i : ℕ)) := by
        ext i
        cases i using Fin.cases <;> rfl
      rw [hfun, ← digitContraction_image_digitCylinder hq] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨(w 0 : ℕ), (w 0).2, y, ⟨Fin.tail w, hy⟩, rfl⟩

private lemma subsingleton_inter_Icc_div_of_ne {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) {d : ℝ}
    (hd : 0 < d) :
    (Icc ((m₁ : ℝ) / d) (((m₁ : ℝ) + 1) / d) ∩
      Icc ((m₂ : ℝ) / d) (((m₂ : ℝ) + 1) / d)).Subsingleton := by
  intro x hx y hy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmid : ((m₁ : ℝ) + 1) / d ≤ (m₂ : ℝ) / d := div_le_div_of_nonneg_right hm hd.le
    linarith [hx.1.2, hx.2.1, hy.1.2, hy.2.1]
  · have hm : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmid : ((m₂ : ℝ) + 1) / d ≤ (m₁ : ℝ) / d := div_le_div_of_nonneg_right hm hd.le
    linarith [hx.1.1, hx.2.2, hy.1.1, hy.2.2]

/-- Distinct base-$q$ words with digits strictly less than $q$ determine cylinders with disjoint
interiors. -/
theorem disjoint_interior_digitCylinder {q k : ℕ} {w₁ w₂ : Fin k → ℕ}
    (hw₁ : ∀ i : Fin k, w₁ i < q) (hw₂ : ∀ i : Fin k, w₂ i < q) (hne : w₁ ≠ w₂) :
    Disjoint (interior (digitCylinder q w₁)) (interior (digitCylinder q w₂)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact (hne (Subsingleton.elim w₁ w₂)).elim
  · have hq : 0 < q := Nat.zero_lt_of_lt (hw₁ ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
    have hm_ne : digitWordNat q w₁ ≠ digitWordNat q w₂ := fun hm ↦
      hne (injOn_digitWordNat q k hw₁ hw₂ hm)
    rw [digitCylinder_def, digitCylinder_def, interior_Icc, interior_Icc, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · have hm : (digitWordNat q w₁ : ℝ) + 1 ≤ (digitWordNat q w₂ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hx₁.2, hx₂.1, div_le_div_of_nonneg_right hm hqk.le]
    · have hm : (digitWordNat q w₂ : ℝ) + 1 ≤ (digitWordNat q w₁ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hx₁.1, hx₂.2, div_le_div_of_nonneg_right hm hqk.le]

/-- Distinct base-$q$ words with digits strictly less than $q$ have intersection of Lebesgue
measure zero. -/
theorem volume_inter_digitCylinder {q k : ℕ} {w₁ w₂ : Fin k → ℕ}
    (hw₁ : ∀ i : Fin k, w₁ i < q) (hw₂ : ∀ i : Fin k, w₂ i < q) (hne : w₁ ≠ w₂) :
    volume (digitCylinder q w₁ ∩ digitCylinder q w₂) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact (hne (Subsingleton.elim w₁ w₂)).elim
  · have hq : 0 < q := Nat.zero_lt_of_lt (hw₁ ⟨0, Nat.pos_of_ne_zero hk⟩)
    have hqk : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hq) k
    have hm_ne : digitWordNat q w₁ ≠ digitWordNat q w₂ := fun hm ↦
      hne (injOn_digitWordNat q k hw₁ hw₂ hm)
    exact (subsingleton_inter_Icc_div_of_ne hm_ne hqk).measure_zero volume

/-- Specialization of `volume_inter_digitCylinder` to distinct words $w_1 \ne w_2$ in
$\mathrm{Fin}\,k \to A$ when $A \subseteq \{0, \ldots, q - 1\}$. -/
theorem volume_inter_digitCylinder_of_subset_range {q k : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) {w₁ w₂ : Fin k → A} (hne : w₁ ≠ w₂) :
    volume (digitCylinder q (fun i ↦ (w₁ i : ℕ)) ∩ digitCylinder q (fun i ↦ (w₂ i : ℕ))) = 0 := by
  refine volume_inter_digitCylinder (fun i ↦ Finset.mem_range.mp (hA (w₁ i).2))
    (fun i ↦ Finset.mem_range.mp (hA (w₂ i).2)) fun heq ↦ hne ?_
  funext i
  exact Subtype.ext (congr_fun heq i)

/-- Every level set $E_k$ is contained in $[0, 1]$ when $A \subseteq \{0, \ldots, q - 1\}$. -/
theorem digitLevelSet_subset_Icc {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) (k : ℕ) :
    digitLevelSet q A k ⊆ Icc (0 : ℝ) 1 := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [digitLevelSet_succ]
    exact digitStepSet_subset_Icc hA ih

/-- Decreasing inclusion $E_{k+1} \subseteq E_k$ for `Papers.arxiv_2011_10722.digitLevelSet` when
$A \subseteq \{0, \ldots, q - 1\}$. -/
theorem digitLevelSet_succ_subset {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) (k : ℕ) :
    digitLevelSet q A (k + 1) ⊆ digitLevelSet q A k := by
  rw [digitLevelSet_succ', digitLevelSet_def]
  exact (mono_digitStepSet q A).iterate k (digitStepSet_subset_Icc hA Subset.rfl)

/-- Antitonicity $k \le \ell \implies E_\ell \subseteq E_k$ of `digitLevelSet` when
$A \subseteq \{0, \ldots, q - 1\}$. -/
theorem digitLevelSet_antitone {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) :
    Antitone (digitLevelSet q A) :=
  antitone_nat_of_succ_le (digitLevelSet_succ_subset hA)

/-- Every level set `digitLevelSet q A k` is compact. -/
theorem isCompact_digitLevelSet (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    IsCompact (digitLevelSet q A k) := by
  induction k with
  | zero => exact isCompact_Icc
  | succ k ih =>
    rw [digitLevelSet_succ_eq_iUnion]
    exact A.isCompact_biUnion fun a _ ↦ ih.image (continuous_digitContraction q a)

/-- Every level set `digitLevelSet q A k` is closed. -/
theorem isClosed_digitLevelSet (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    IsClosed (digitLevelSet q A k) :=
  (isCompact_digitLevelSet q A k).isClosed

/-- Every level set `digitLevelSet q A k` is Borel measurable. -/
theorem measurableSet_digitLevelSet (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    MeasurableSet (digitLevelSet q A k) :=
  (isClosed_digitLevelSet q A k).measurableSet

/-- When $A$ is nonempty, every level set `digitLevelSet q A k` is nonempty. -/
theorem digitLevelSet_nonempty (q : ℕ) {A : Finset ℕ} (hA : A.Nonempty) (k : ℕ) :
    (digitLevelSet q A k).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  induction k with
  | zero => exact nonempty_Icc.mpr zero_le_one
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    rw [digitLevelSet_succ_eq_iUnion]
    exact ⟨digitContraction q a x, mem_biUnion ha ⟨x, hx, rfl⟩⟩

/-- Exact Lebesgue measure formula $\lambda(E_k) = (|A|/q)^k$ for $q \ge 2$ and
$A \subseteq \{0, \ldots, q - 1\}$. -/
theorem volume_digitLevelSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (k : ℕ) :
    volume (digitLevelSet q A k) = ((A.card : ℝ≥0∞) / (q : ℝ≥0∞)) ^ k := by
  have hq_pos : 0 < q := by omega
  rw [digitLevelSet_eq_iUnion_digitCylinder hq_pos]
  have hae : Pairwise (AEDisjoint volume on fun w : Fin k → A ↦
      digitCylinder q (fun i ↦ (w i : ℕ))) :=
    fun _ _ hne ↦ volume_inter_digitCylinder_of_subset_range hA hne
  rw [measure_iUnion₀ hae fun w ↦ (measurableSet_digitCylinder q _).nullMeasurableSet,
    tsum_fintype]
  simp_rw [volume_digitCylinder hq_pos]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ENNReal.inv_pow, ← mul_pow, ← div_eq_mul_inv]

/-- For $q > 0$ and distinct digits $a_1 \ne a_2$, the images of any subsets $E_1, E_2 \subseteq
[0, 1]$ under `digitContraction q a₁` and `digitContraction q a₂` intersect in a Lebesgue-null
set. -/
theorem volume_inter_image_digitContraction_of_subset_Icc {q a₁ a₂ : ℕ} (hq : 0 < q)
    (hne : a₁ ≠ a₂) {E₁ E₂ : Set ℝ} (hE₁ : E₁ ⊆ Icc (0 : ℝ) 1) (hE₂ : E₂ ⊆ Icc (0 : ℝ) 1) :
    volume ((digitContraction q a₁ '' E₁) ∩ (digitContraction q a₂ '' E₂)) = 0 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsub₁ :
      digitContraction q a₁ '' E₁ ⊆ Icc ((a₁ : ℝ) / (q : ℝ)) (((a₁ : ℝ) + 1) / (q : ℝ)) := by
    refine (image_mono hE₁).trans ?_
    rw [digitContraction_image_Icc hq, zero_add, add_comm (1 : ℝ)]
  have hsub₂ :
      digitContraction q a₂ '' E₂ ⊆ Icc ((a₂ : ℝ) / (q : ℝ)) (((a₂ : ℝ) + 1) / (q : ℝ)) := by
    refine (image_mono hE₂).trans ?_
    rw [digitContraction_image_Icc hq, zero_add, add_comm (1 : ℝ)]
  exact measure_mono_null (inter_subset_inter hsub₁ hsub₂)
    ((subsingleton_inter_Icc_div_of_ne hne hqR).measure_zero volume)

/-- For $q > 0$, $A \subseteq \{0, \ldots, q - 1\}$, and $a_1 \ne a_2$, the branch images
$S_{a_1}(E_k)$ and $S_{a_2}(E_k)$ intersect in a set of Lebesgue measure zero. -/
theorem volume_inter_image_digitLevelSet {q : ℕ} (hq : 0 < q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) {a₁ a₂ : ℕ} (hne : a₁ ≠ a₂) (k : ℕ) :
    volume ((digitContraction q a₁ '' digitLevelSet q A k) ∩
      (digitContraction q a₂ '' digitLevelSet q A k)) = 0 :=
  volume_inter_image_digitContraction_of_subset_Icc hq hne
    (digitLevelSet_subset_Icc hA k) (digitLevelSet_subset_Icc hA k)

/-- For $A \subseteq \{0, \ldots, q - 1\}$, the branch images $a \mapsto S_a(E_k)$ ($a \in A$) are
pairwise `AEDisjoint` with respect to Lebesgue measure. -/
theorem pairwise_aeDisjoint_image_digitLevelSet {q : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (k : ℕ) :
    (A : Set ℕ).Pairwise
      (AEDisjoint volume on fun a ↦ digitContraction q a '' digitLevelSet q A k) :=
  fun _ ha₁ _ _ hne ↦
    volume_inter_image_digitLevelSet (Nat.zero_lt_of_lt (Finset.mem_range.mp (hA ha₁))) hA hne k

end WordCylindersAndVolume

/-! ### 3. Decreasing Intersection and Hutchinson--Barnsley Attractor Equivalences -/

section AttractorAndIntersection

private lemma ofDigits_eq_digitContraction_shift {q : ℕ} (d : ℕ → Fin q) :
    Real.ofDigits d = digitContraction q (d 0 : ℕ) (Real.ofDigits fun j ↦ d (j + 1)) := by
  have hq : 0 < q := Fin.pos (d 0)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Real.ofDigits_eq_sum_add_ofDigits d 1, Finset.range_one, Finset.sum_singleton,
    Real.ofDigitsTerm, zero_add, pow_one, digitContraction_apply]
  field_simp [hqR.ne']
  ring

private lemma sum_ofDigitsTerm_eq_digitWordNat_div {q : ℕ} (d : ℕ → Fin q) (k : ℕ) :
    ∑ i ∈ Finset.range k, Real.ofDigitsTerm d i =
      (digitWordNat q (fun i : Fin k ↦ (d i : ℕ)) : ℝ) / (q : ℝ) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hq : 0 < q := Fin.pos (d 0)
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [digitWordNat_def, Nat.cast_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.ofDigitsTerm]
    push_cast
    have hexp : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1 - (i : ℕ)) * (q : ℝ) ^ ((i : ℕ) + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hne1 : (q : ℝ) ^ (k - 1 - (i : ℕ)) ≠ 0 := (pow_pos hqR _).ne'
    have hne2 : (q : ℝ) ^ ((i : ℕ) + 1) ≠ 0 := (pow_pos hqR _).ne'
    rw [hexp]
    field_simp [hne1, hne2]

private lemma ofDigits_mem_digitCylinder {q : ℕ} (d : ℕ → Fin q) (k : ℕ) :
    Real.ofDigits d ∈ digitCylinder q (fun i : Fin k ↦ (d i : ℕ)) := by
  rw [digitCylinder_def, mem_Icc, Real.ofDigits_eq_sum_add_ofDigits d k,
    sum_ofDigitsTerm_eq_digitWordNat_div]
  have htail0 : 0 ≤ ((q : ℝ) ^ k)⁻¹ * Real.ofDigits (fun i ↦ d (i + k)) :=
    mul_nonneg (by positivity) (Real.ofDigits_nonneg _)
  have htail1 : ((q : ℝ) ^ k)⁻¹ * Real.ofDigits (fun i ↦ d (i + k)) ≤ ((q : ℝ) ^ k)⁻¹ :=
    mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)
  refine ⟨by linarith, ?_⟩
  rw [add_div, one_div]
  linarith

/-- The missing-digit set $F$ is contained in every level set $E_k$. -/
theorem missingDigitSet_subset_digitLevelSet (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    missingDigitSet q A ⊆ digitLevelSet q A k := by
  induction k with
  | zero =>
    rintro x ⟨d, -, rfl⟩
    exact ⟨Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩
  | succ k ih =>
    rintro x ⟨d, hd, rfl⟩
    rw [digitLevelSet_succ_eq_iUnion, ofDigits_eq_digitContraction_shift]
    exact mem_biUnion (hd 0) ⟨Real.ofDigits fun j ↦ d (j + 1),
      ih ⟨fun j ↦ d (j + 1), fun j ↦ hd (j + 1), rfl⟩, rfl⟩

/-- The missing-digit set $F$ is contained in $[0, 1]$. -/
theorem missingDigitSet_subset_Icc (q : ℕ) (A : Finset ℕ) :
    missingDigitSet q A ⊆ Icc (0 : ℝ) 1 :=
  missingDigitSet_subset_digitLevelSet q A 0

/-- When $q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, and $|A| < q$, the missing-digit set has
Lebesgue measure zero. -/
theorem volume_missingDigitSet_eq_zero {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (hcard : A.card < q) :
    volume (missingDigitSet q A) = 0 := by
  have hlt : (A.card : ℝ≥0∞) / (q : ℝ≥0∞) < 1 :=
    ENNReal.div_lt_of_lt_mul' (by rw [mul_one]; exact Nat.cast_lt.mpr hcard)
  refine nonpos_iff_eq_zero.mp
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) fun k ↦ ?_)
  rw [← volume_digitLevelSet hq hA k]
  exact measure_mono (missingDigitSet_subset_digitLevelSet q A k)

/-- If $q > 0$ and $0 \in A$, then $0 \in \mathrm{missingDigitSet}(q, A)$. -/
theorem zero_mem_missingDigitSet {q : ℕ} (hq : 0 < q) {A : Finset ℕ} (h0 : 0 ∈ A) :
    (0 : ℝ) ∈ missingDigitSet q A := by
  refine ⟨fun _ ↦ ⟨0, hq⟩, fun _ ↦ h0, ?_⟩
  simp [Real.ofDigits, Real.ofDigitsTerm]

/-- If $A \subseteq \{0, \ldots, q - 1\}$ is nonempty, then `missingDigitSet q A` is nonempty. -/
theorem missingDigitSet_nonempty {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (hAne : A.Nonempty) : (missingDigitSet q A).Nonempty := by
  obtain ⟨a, ha⟩ := hAne
  have ha_lt : a < q := Finset.mem_range.mp (hA ha)
  exact ⟨Real.ofDigits fun _ ↦ ⟨a, ha_lt⟩, fun _ ↦ ⟨a, ha_lt⟩, fun _ ↦ ha, rfl⟩

/-- Every missing-digit set `missingDigitSet q A` is compact. -/
theorem isCompact_missingDigitSet (q : ℕ) (A : Finset ℕ) :
    IsCompact (missingDigitSet q A) := by
  let D : Set (ℕ → Fin q) := ⋂ k : ℕ, (fun d : ℕ → Fin q ↦ d k) ⁻¹' {i : Fin q | (i : ℕ) ∈ A}
  have hD_closed : IsClosed D :=
    isClosed_iInter fun k ↦ (isClosed_discrete _).preimage (continuous_apply k)
  have himg : missingDigitSet q A = Real.ofDigits '' D := by
    ext x
    simp [D]
  rw [himg]
  exact hD_closed.isCompact.image Real.continuous_ofDigits

/-- Every missing-digit set `missingDigitSet q A` is closed. -/
theorem isClosed_missingDigitSet (q : ℕ) (A : Finset ℕ) :
    IsClosed (missingDigitSet q A) :=
  (isCompact_missingDigitSet q A).isClosed

/-- Every missing-digit set `missingDigitSet q A` is Borel measurable. -/
theorem measurableSet_missingDigitSet (q : ℕ) (A : Finset ℕ) :
    MeasurableSet (missingDigitSet q A) :=
  (isClosed_missingDigitSet q A).measurableSet

/-- Decreasing-intersection characterization: for $q \ge 2$ and $A \subseteq \{0, \ldots, q - 1\}$,
`missingDigitSet q A = ⋂ k : ℕ, digitLevelSet q A k`. -/
theorem missingDigitSet_eq_iInter_digitLevelSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) :
    missingDigitSet q A = ⋂ k : ℕ, digitLevelSet q A k := by
  refine Subset.antisymm (subset_iInter (missingDigitSet_subset_digitLevelSet q A)) ?_
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · intro x hx
    have hx1 := mem_iInter.mp hx 1
    simp [digitLevelSet_succ] at hx1
  · intro x hx
    let C : ℕ → Set (ℕ → A) :=
      fun k ↦ {d : ℕ → A | x ∈ digitCylinder q (fun i : Fin k ↦ (d i : ℕ))}
    have hC_anti : ∀ k : ℕ, C (k + 1) ⊆ C k := by
      intro k d hd
      change x ∈ digitCylinder q (fun i : Fin (k + 1) ↦ (d i : ℕ)) at hd
      have hsnoc : (fun i : Fin (k + 1) ↦ (d i : ℕ)) =
          Fin.snoc (fun i : Fin k ↦ (d i : ℕ)) (d k : ℕ) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rw [hsnoc] at hd
      exact digitCylinder_snoc_subset _ (Finset.mem_range.mp (hA (d k).2)) hd
    have hC_ne : ∀ k : ℕ, (C k).Nonempty := by
      intro k
      have hxk := mem_iInter.mp hx k
      rw [digitLevelSet_eq_iUnion_digitCylinder (by omega), mem_iUnion] at hxk
      obtain ⟨w, hw⟩ := hxk
      obtain ⟨a₀, ha₀⟩ := hAne
      refine ⟨fun n ↦ if h : n < k then w ⟨n, h⟩ else ⟨a₀, ha₀⟩, ?_⟩
      change x ∈ digitCylinder q _
      convert hw using 2
      ext i
      simp [i.2]
    have hC_closed : ∀ k : ℕ, IsClosed (C k) := by
      intro k
      have hs : IsClosed {w : Fin k → A | x ∈ digitCylinder q (fun i : Fin k ↦ (w i : ℕ))} :=
        isClosed_discrete _
      have hf : Continuous (fun (d : ℕ → A) (i : Fin k) ↦ d i) :=
        continuous_pi fun i ↦ continuous_apply (i : ℕ)
      exact hs.preimage hf
    obtain ⟨d, hd_mem⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      hC_anti hC_ne (hC_closed 0).isCompact hC_closed
    let d' : ℕ → Fin q := fun n ↦ ⟨(d n : ℕ), Finset.mem_range.mp (hA (d n).2)⟩
    refine ⟨d', fun n ↦ (d n).2, ?_⟩
    have hdist_le : ∀ k : ℕ, |Real.ofDigits d' - x| ≤ ((q : ℝ)⁻¹) ^ k := by
      intro k
      have hx_cyl : x ∈ digitCylinder q (fun i : Fin k ↦ (d' i : ℕ)) := mem_iInter.mp hd_mem k
      have hd_cyl : Real.ofDigits d' ∈ digitCylinder q (fun i : Fin k ↦ (d' i : ℕ)) :=
        ofDigits_mem_digitCylinder d' k
      rw [digitCylinder_def, mem_Icc] at hx_cyl hd_cyl
      have hqR : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by positivity) k
      have hlen : (((digitWordNat q (fun i : Fin k ↦ (d' i : ℕ)) : ℝ) + 1) / (q : ℝ) ^ k) -
          ((digitWordNat q (fun i : Fin k ↦ (d' i : ℕ)) : ℝ) / (q : ℝ) ^ k) = ((q : ℝ)⁻¹) ^ k := by
        rw [inv_pow]
        field_simp [hqR.ne']
        ring
      exact abs_sub_le_iff.mpr ⟨by linarith [hd_cyl.2, hx_cyl.1], by linarith [hx_cyl.2, hd_cyl.1]⟩
    have htend : Tendsto (fun k : ℕ ↦ ((q : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq))
    have habs0 : |Real.ofDigits d' - x| ≤ 0 := ge_of_tendsto' htend hdist_le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

/-- The indexed iterated function system $w_A : A \to \mathbb{R} \to \mathbb{R}$ sending
$a \in A$ to `digitContraction q a`. -/
noncomputable def digitIFS (q : ℕ) (A : Finset ℕ) (a : A) (x : ℝ) : ℝ :=
  digitContraction q (a : ℕ) x

/-- Definitional unfolding of `Papers.arxiv_2011_10722.digitIFS`. -/
theorem digitIFS_def (q : ℕ) (A : Finset ℕ) :
    digitIFS q A = fun (a : A) (x : ℝ) ↦ digitContraction q (a : ℕ) x :=
  rfl

@[simp, grind =]
theorem digitIFS_apply (q : ℕ) (A : Finset ℕ) (a : A) (x : ℝ) :
    digitIFS q A a x = digitContraction q (a : ℕ) x :=
  rfl

/-- Agreement between `Dynamics.setHutchinsonOp (digitIFS q A)` and `digitStepSet q A`. -/
@[grind =]
theorem setHutchinsonOp_digitIFS (q : ℕ) (A : Finset ℕ) (E : Set ℝ) :
    Dynamics.setHutchinsonOp (digitIFS q A) E = digitStepSet q A E := by
  ext x
  simp

/-- For $q \ge 2$, every `digitContraction q a` is a contracting similarity on $\mathbb{R}$ with
ratio $q^{-1}$. -/
theorem isContractingSimilarity_digitContraction {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    Dynamics.IsContractingSimilarity ((q : ℝ)⁻¹) (digitContraction q a) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  refine ⟨inv_pos.mpr hq0, inv_lt_one_of_one_lt₀ hq1, fun x y ↦ ?_⟩
  simp only [digitContraction_apply, Real.dist_eq]
  have hsub : (x + (a : ℝ)) / (q : ℝ) - (y + (a : ℝ)) / (q : ℝ) = (q : ℝ)⁻¹ * (x - y) := by
    field_simp [hq0.ne']
    ring
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hq0)]

/-- For $q \ge 2$, every branch of `digitIFS q A` is a contracting similarity on $\mathbb{R}$ with
ratio $q^{-1}$. -/
theorem isContractingSimilarity_digitIFS {q : ℕ} (hq : 2 ≤ q) (A : Finset ℕ) (a : A) :
    Dynamics.IsContractingSimilarity ((q : ℝ)⁻¹) (digitIFS q A a) :=
  isContractingSimilarity_digitContraction hq (a : ℕ)

/-- For $q \ge 2$, `digitIFS q A` satisfies `Dynamics.IsHyperbolicIFSWith` with contraction factor
$q^{-1}$. -/
theorem isHyperbolicIFSWith_digitIFS {q : ℕ} (hq : 2 ≤ q) (A : Finset ℕ) :
    Dynamics.IsHyperbolicIFSWith ((q : ℝ≥0)⁻¹) (digitIFS q A) := by
  have hq1 : (1 : ℝ≥0) < q := by exact_mod_cast hq
  refine ⟨inv_lt_one_of_one_lt₀ hq1, fun a ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(isContractingSimilarity_digitIFS hq A a).dist_eq x y]
  push_cast
  exact le_rfl

/-- For $q \ge 2$, `digitIFS q A` is a hyperbolic iterated function system on $\mathbb{R}$. -/
theorem isHyperbolicIFS_digitIFS {q : ℕ} (hq : 2 ≤ q) (A : Finset ℕ) :
    Dynamics.IsHyperbolicIFS (digitIFS q A) :=
  (isHyperbolicIFSWith_digitIFS hq A).isHyperbolicIFS

/-- When $A \subseteq \{0, \ldots, q - 1\}$, `digitIFS q A` satisfies the Open Set Condition on
$\mathbb{R}$, witnessed by the open unit interval $(0, 1)$. -/
theorem satisfiesOSC_digitIFS {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) :
    Dynamics.SatisfiesOSC (digitIFS q A) := by
  refine ⟨Ioo (0 : ℝ) 1, isOpen_Ioo, Metric.isBounded_Ioo 0 1, nonempty_Ioo.mpr zero_lt_one,
    ?_, ?_⟩
  · rintro a _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have ha_lt : (a : ℕ) < q := Finset.mem_range.mp (hA a.2)
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ha_lt)
    have ha1 : ((a : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha_lt
    rw [digitIFS_apply, digitContraction_apply, mem_Ioo]
    have ha0 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg (a : ℕ)
    exact ⟨div_pos (by linarith) hqR, (div_lt_one hqR).mpr (by linarith)⟩
  · intro a₁ a₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, ⟨hx₁0, hx₁1⟩, rfl⟩ ⟨x₂, ⟨hx₂0, hx₂1⟩, heq⟩
    have ha₁_lt : (a₁ : ℕ) < q := Finset.mem_range.mp (hA a₁.2)
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ha₁_lt)
    simp only [digitIFS_apply, digitContraction_apply] at heq
    have hmul : x₁ + ((a₁ : ℕ) : ℝ) = x₂ + ((a₂ : ℕ) : ℝ) := by
      field_simp [hqR.ne'] at heq
      linarith
    have hval_ne : (a₁ : ℕ) ≠ (a₂ : ℕ) := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : ((a₁ : ℕ) : ℝ) + 1 ≤ ((a₂ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hle : ((a₂ : ℕ) : ℝ) + 1 ≤ ((a₁ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith

/-- Self-similarity equation $S(F) = F$ for `Papers.arxiv_2011_10722.missingDigitSet` when
$A \subseteq \{0, \ldots, q - 1\}$. -/
theorem digitStepSet_missingDigitSet {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) :
    digitStepSet q A (missingDigitSet q A) = missingDigitSet q A := by
  ext x
  simp only [mem_digitStepSet_iff, mem_missingDigitSet_iff]
  constructor
  · rintro ⟨a, ha, y, ⟨d', hd', rfl⟩, rfl⟩
    have ha_lt : a < q := Finset.mem_range.mp (hA ha)
    let d : ℕ → Fin q := fun n ↦ match n with
      | 0 => ⟨a, ha_lt⟩
      | k + 1 => d' k
    refine ⟨d, fun n ↦ by cases n <;> simp [d, ha, hd'], ?_⟩
    rw [ofDigits_eq_digitContraction_shift]
  · rintro ⟨d, hd, rfl⟩
    exact ⟨(d 0 : ℕ), hd 0, Real.ofDigits fun j ↦ d (j + 1),
      ⟨fun j ↦ d (j + 1), fun j ↦ hd (j + 1), rfl⟩,
      (ofDigits_eq_digitContraction_shift d).symm⟩

/-- Nonempty compact bundle for `digitLevelSet q A k` when $A$ is nonempty. -/
noncomputable def digitLevelCompacts (q : ℕ) {A : Finset ℕ} (hAne : A.Nonempty) (k : ℕ) :
    NonemptyCompacts ℝ where
  carrier := digitLevelSet q A k
  isCompact' := isCompact_digitLevelSet q A k
  nonempty' := digitLevelSet_nonempty q hAne k

/-- Definitional unfolding of `Papers.arxiv_2011_10722.digitLevelCompacts`. -/
theorem digitLevelCompacts_def (q : ℕ) {A : Finset ℕ} (hAne : A.Nonempty) (k : ℕ) :
    digitLevelCompacts q hAne k =
      ⟨⟨digitLevelSet q A k, isCompact_digitLevelSet q A k⟩,
        digitLevelSet_nonempty q hAne k⟩ :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_digitLevelCompacts (q : ℕ) {A : Finset ℕ} (hAne : A.Nonempty) (k : ℕ) :
    (digitLevelCompacts q hAne k : Set ℝ) = digitLevelSet q A k :=
  rfl

/-- Nonempty compact bundle for `missingDigitSet q A` when $A \subseteq \{0, \ldots, q - 1\}$ is
nonempty. -/
noncomputable def missingDigitCompacts (q : ℕ) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (hAne : A.Nonempty) : NonemptyCompacts ℝ where
  carrier := missingDigitSet q A
  isCompact' := isCompact_missingDigitSet q A
  nonempty' := missingDigitSet_nonempty hA hAne

/-- Definitional unfolding of `Papers.arxiv_2011_10722.missingDigitCompacts`. -/
theorem missingDigitCompacts_def (q : ℕ) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (hAne : A.Nonempty) :
    missingDigitCompacts q hA hAne =
      ⟨⟨missingDigitSet q A, isCompact_missingDigitSet q A⟩,
        missingDigitSet_nonempty hA hAne⟩ :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_missingDigitCompacts (q : ℕ) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (hAne : A.Nonempty) :
    (missingDigitCompacts q hA hAne : Set ℝ) = missingDigitSet q A :=
  rfl

/-- For $q \ge 2$ and nonempty $A \subseteq \{0, \ldots, q - 1\}$, `missingDigitSet q A` coincides
with the Hutchinson--Barnsley attractor of `digitIFS q A`. -/
theorem missingDigitSet_eq_attractor {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) [Nonempty A] :
    missingDigitSet q A = ((isHyperbolicIFS_digitIFS hq A).attractor : Set ℝ) := by
  have hAne : A.Nonempty := Finset.nonempty_coe_sort.mp ‹Nonempty A›
  have hfix : (⋃ a : A, digitIFS q A a '' (missingDigitCompacts q hA hAne : Set ℝ)) =
      (missingDigitCompacts q hA hAne : Set ℝ) := by
    rw [← Dynamics.setHutchinsonOp_apply, setHutchinsonOp_digitIFS, coe_missingDigitCompacts]
    exact digitStepSet_missingDigitSet hA
  exact congr_arg SetLike.coe (Dynamics.eq_attractor_of_iUnion_image_eq
    (isHyperbolicIFS_digitIFS hq A) hfix)

/-- Any nonempty compact set $K \subseteq \mathbb{R}$ satisfying `digitStepSet q A K = K` coincides
with `missingDigitSet q A` when $q \ge 2$ and $A \subseteq \{0, \ldots, q - 1\}$ is nonempty. -/
theorem eq_missingDigitSet_of_digitStepSet_eq {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (hAne : A.Nonempty) {K : Set ℝ} (hKc : IsCompact K)
    (hKne : K.Nonempty) (hK : digitStepSet q A K = K) :
    K = missingDigitSet q A := by
  have : Nonempty A := hAne.coe_sort
  let B : NonemptyCompacts ℝ := ⟨⟨K, hKc⟩, hKne⟩
  have hB : (⋃ a : A, digitIFS q A a '' (B : Set ℝ)) = (B : Set ℝ) := by
    rw [← Dynamics.setHutchinsonOp_apply, setHutchinsonOp_digitIFS]
    exact hK
  have heq := congr_arg SetLike.coe
    (Dynamics.eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_digitIFS hq A) hB)
  exact heq.trans (missingDigitSet_eq_attractor hq hA).symm

/-- `missingDigitSet q A` is the unique nonempty compact subset $K \subseteq \mathbb{R}$ satisfying
`digitStepSet q A K = K` when $q \ge 2$ and $A \subseteq \{0, \ldots, q - 1\}$ is nonempty. -/
theorem existsUnique_isCompact_nonempty_digitStepSet_eq {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (hAne : A.Nonempty) :
    ∃! K : Set ℝ, IsCompact K ∧ K.Nonempty ∧ digitStepSet q A K = K :=
  ⟨missingDigitSet q A,
    ⟨isCompact_missingDigitSet q A, missingDigitSet_nonempty hA hAne,
      digitStepSet_missingDigitSet hA⟩,
    fun _ ⟨hKc, hKne, hK⟩ ↦ eq_missingDigitSet_of_digitStepSet_eq hq hA hAne hKc hKne hK⟩

/-- Agreement between `digitLevelCompacts` and the $k$-th iterate of `Dynamics.hutchinsonOp`
starting at $[0, 1]$. -/
theorem digitLevelCompacts_eq_iterate_hutchinsonOp {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    [Nonempty A] (k : ℕ) :
    digitLevelCompacts q (Finset.nonempty_coe_sort.mp ‹Nonempty A›) k =
      (Dynamics.hutchinsonOp (digitIFS q A) (isHyperbolicIFS_digitIFS hq A).continuous)^[k]
        (digitLevelCompacts q (Finset.nonempty_coe_sort.mp ‹Nonempty A›) 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    rw [coe_digitLevelCompacts, digitLevelSet_succ, Function.iterate_succ_apply',
      Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp, setHutchinsonOp_digitIFS, ← ih,
      coe_digitLevelCompacts]

/-- Convergence of `digitLevelCompacts` to `missingDigitCompacts` in the Hausdorff metric on
`NonemptyCompacts ℝ`. -/
theorem tendsto_digitLevelCompacts {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (hAne : A.Nonempty) :
    Tendsto (digitLevelCompacts q hAne) atTop (𝓝 (missingDigitCompacts q hA hAne)) := by
  have : Nonempty A := hAne.coe_sort
  have hattr : missingDigitCompacts q hA hAne = (isHyperbolicIFS_digitIFS hq A).attractor :=
    NonemptyCompacts.ext (missingDigitSet_eq_attractor hq hA)
  have hfun : digitLevelCompacts q hAne = fun k ↦
      (Dynamics.hutchinsonOp (digitIFS q A) (isHyperbolicIFS_digitIFS hq A).continuous)^[k]
        (digitLevelCompacts q hAne 0) :=
    funext (digitLevelCompacts_eq_iterate_hutchinsonOp hq)
  rw [hattr, hfun]
  exact Dynamics.tendsto_iterate_hutchinsonOp (isHyperbolicIFS_digitIFS hq A)
    (digitLevelCompacts q hAne 0)

/-- Extended Hausdorff distance convergence `hausdorffEDist (E_k) F → 0` as $k \to \infty$. -/
theorem tendsto_hausdorffEDist_digitLevelSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (hAne : A.Nonempty) :
    Tendsto (fun k ↦ hausdorffEDist (digitLevelSet q A k) (missingDigitSet q A))
      atTop (𝓝 0) := by
  have ht := tendsto_digitLevelCompacts hq hA hAne
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  filter_upwards [EMetric.tendsto_nhds.mp ht ε hε] with k hk
  exact hk.le

/-- Real-valued Hausdorff distance convergence `hausdorffDist (E_k) F → 0` as $k \to \infty$. -/
theorem tendsto_hausdorffDist_digitLevelSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (hAne : A.Nonempty) :
    Tendsto (fun k ↦ hausdorffDist (digitLevelSet q A k) (missingDigitSet q A))
      atTop (𝓝 0) := by
  have ht := tendsto_iff_dist_tendsto_zero.mp (tendsto_digitLevelCompacts hq hA hAne)
  exact ht

end AttractorAndIntersection

/-! ### 4. Hausdorff Dimension of Missing-Digit Sets -/

section HausdorffDimension

/-- When $q > 0$ and $A = \{0\}$, the missing-digit set is the singleton $\{0\}$. -/
@[simp, grind =]
theorem missingDigitSet_singleton_zero {q : ℕ} (hq : 0 < q) :
    missingDigitSet q {0} = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (zero_mem_missingDigitSet hq (by simp)))
  rintro x ⟨d, hd, rfl⟩
  have hd0 : d = fun _ ↦ ⟨0, hq⟩ := by
    ext k
    exact Finset.mem_singleton.mp (hd k)
  rw [hd0]
  simp [Real.ofDigits, Real.ofDigitsTerm]

/-- Upper Hausdorff measure bound $\mathcal{H}^s(F) \le 1$ at the similarity dimension
$s = \log_q(|A|)$ for $q \ge 2$ and nonempty $A$. -/
theorem hausdorffMeasure_missingDigitSet_le_one {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hAne : A.Nonempty) :
    μH[Real.logb q A.card] (missingDigitSet q A) ≤ 1 := by
  let s : ℝ := Real.logb q A.card
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hqR_ne1 : (q : ℝ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
  have hm_pos : 0 < A.card := Finset.card_pos.mpr hAne
  have hmR_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hm_pos
  let r : ℕ → ℝ≥0∞ := fun k ↦ ((q : ℝ≥0∞) ^ k)⁻¹
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hlt1 : (q : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by exact_mod_cast hq)
    simpa [r, ENNReal.inv_pow] using ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
  let t : ∀ k : ℕ, (Fin k → A) → Set ℝ :=
    fun k w ↦ digitCylinder q (fun i ↦ (w i : ℕ))
  have ht_diam : ∀ᶠ k in atTop, ∀ w : Fin k → A, ediam (t k w) ≤ r k :=
    Eventually.of_forall fun k w ↦ (ediam_digitCylinder hq_pos _).le
  have hcov : ∀ᶠ k in atTop, missingDigitSet q A ⊆ ⋃ w : Fin k → A, t k w :=
    Eventually.of_forall fun k ↦ by
      rw [← digitLevelSet_eq_iUnion_digitCylinder hq_pos]
      exact missingDigitSet_subset_digitLevelSet q A k
  refine (Measure.hausdorffMeasure_le_liminf_sum s (missingDigitSet q A) r hr_tend t ht_diam
    hcov).trans ?_
  have hsum_one : ∀ k : ℕ, (∑ w : Fin k → A, ediam (t k w) ^ s) = 1 := by
    intro k
    have hq_rpow : ((q : ℝ) ^ k) ^ s = (A.card : ℝ) ^ k := by
      rw [← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_mul hqR_pos.le, mul_comm,
        Real.rpow_mul hqR_pos.le, Real.rpow_logb hqR_pos hqR_ne1 hmR_pos, Real.rpow_natCast]
    have hterm : ∀ w : Fin k → A, ediam (t k w) ^ s = ((A.card : ℝ≥0∞) ^ k)⁻¹ := by
      intro w
      rw [ediam_digitCylinder hq_pos]
      have hqk_pos : 0 < (q : ℝ) ^ k := pow_pos hqR_pos k
      have hmk_pos : 0 < (A.card : ℝ) ^ k := pow_pos hmR_pos k
      have heqR : ENNReal.ofReal (((q : ℝ) ^ k)⁻¹) = ((q : ℝ≥0∞) ^ k)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hqk_pos, ENNReal.ofReal_pow hqR_pos.le,
          ENNReal.ofReal_natCast]
      rw [← heqR, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hqk_pos),
        Real.inv_rpow hqk_pos.le, hq_rpow, ENNReal.ofReal_inv_of_pos hmk_pos,
        ENNReal.ofReal_pow hmR_pos.le, ENNReal.ofReal_natCast]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    exact ENNReal.mul_inv_cancel (pow_ne_zero k (Nat.cast_ne_zero.mpr hm_pos.ne'))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top A.card))
  simp_rw [hsum_one, liminf_const]
  exact le_rfl

/-- Positivity $\mathcal{H}^s(F) \ne 0$ at the similarity dimension $s = \log_q(|A|)$ for
$q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$. -/
theorem hausdorffMeasure_missingDigitSet_ne_zero {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    μH[Real.logb q A.card] (missingDigitSet q A) ≠ 0 := by
  have hq_pos : 0 < q := by omega
  have hm_pos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
  · have hA_eq : A = {0} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hm1.symm
      rw [hx] at h0 ⊢
      rw [Finset.mem_singleton.mp h0]
    subst hA_eq
    simp [missingDigitSet_singleton_zero hq_pos]
  · have : Nonempty A := ⟨⟨0, h0⟩⟩
    let s : ℝ := Real.logb q A.card
    have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    have hqR_ne1 : (q : ℝ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
    have hmR_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hm_pos
    have hs0 : 0 < s := Real.logb_pos (by exact_mod_cast hq) (by exact_mod_cast hm2)
    have hsim : ∀ a : A, Dynamics.IsContractingSimilarity ((q : ℝ)⁻¹) (digitIFS q A a) :=
      isContractingSimilarity_digitIFS hq A
    have hmap : ∀ a : A, MapsTo (digitIFS q A a) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
      fun a ↦ mapsTo_digitContraction_Icc (Finset.mem_range.mp (hA a.2))
    have hdim : (∑ _a : A, ((q : ℝ)⁻¹) ^ s) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        Real.inv_rpow hqR_pos.le, Real.rpow_logb hqR_pos hqR_ne1 hmR_pos,
        mul_inv_cancel₀ hmR_pos.ne']
    obtain ⟨C₂, _, hreg⟩ := Dynamics.isUpperAhlforsRegularWith_naturalSelfSimilarMeasure
      hsim hmap hs0 hdim (satisfiesOSC_digitIFS hA)
    let μ := Dynamics.naturalSelfSimilarMeasure (digitIFS q A) (fun _ ↦ (q : ℝ)⁻¹) s
    have hprob := Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
    have hattr_eq : ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set ℝ) = missingDigitSet q A := by
      rw [Dynamics.IsHyperbolicIFSWith.attractor_eq, missingDigitSet_eq_attractor hq hA]
    have hcompl0 : μ (missingDigitSet q A)ᶜ = 0 := by
      rw [← hattr_eq]
      exact Dynamics.naturalSelfSimilarMeasure_attractor_compl hsim s
    have hμF : μ (missingDigitSet q A) = 1 := by
      have htot := measure_add_measure_compl (μ := μ) (measurableSet_missingDigitSet q A)
      rw [hcompl0, add_zero, measure_univ] at htot
      exact htot
    have hbound := hreg.measure_le_mul_hausdorffMeasure (missingDigitSet q A)
    rw [hμF] at hbound
    intro hH0
    rw [hH0, mul_zero] at hbound
    exact one_ne_zero (le_antisymm hbound zero_le)

/-- For every integer $q \ge 2$ and subset $A \subseteq \{0, \ldots, q - 1\}$ containing $0$, the
Hausdorff dimension of the missing-$q$-ary-digit set $F$ equals $\log_q(|A|)$. -/
theorem dimH_missingDigitSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    dimH (missingDigitSet q A) = ENNReal.ofReal (Real.logb q A.card) := by
  have hs_nonneg : 0 ≤ Real.logb q A.card :=
    div_nonneg (Real.log_natCast_nonneg A.card) (Real.log_pos (by exact_mod_cast hq)).le
  let d : ℝ≥0 := ⟨Real.logb q A.card, hs_nonneg⟩
  have hd_coe : (d : ℝ) = Real.logb q A.card := rfl
  have hne0 : μH[d] (missingDigitSet q A) ≠ 0 := by
    rw [hd_coe]
    exact hausdorffMeasure_missingDigitSet_ne_zero hq hA h0
  have hnetop : μH[d] (missingDigitSet q A) ≠ ⊤ := by
    rw [hd_coe]
    exact ((hausdorffMeasure_missingDigitSet_le_one hq ⟨0, h0⟩).trans_lt ENNReal.one_lt_top).ne
  rw [dimH_of_hausdorffMeasure_ne_zero_ne_top hne0 hnetop]
  exact (ENNReal.ofReal_coe_nnreal).symm

end HausdorffDimension

/-! ### 5. Middle-Thirds Cantor Set Specialization ($q = 3$, $A = \{0, 2\}$) -/

section CantorSpecialization

/-- For $q = 3$ and $A = \{0, 2\}$, the $k$-th level set `digitLevelSet 3 {0, 2} k` coincides with
`preCantorSet k`. -/
@[simp, grind =]
theorem digitLevelSet_cantor (k : ℕ) :
    digitLevelSet 3 {0, 2} k = preCantorSet k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [digitLevelSet_succ_eq_iUnion, ih, preCantorSet_succ]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion, mem_union, mem_image,
      digitContraction_apply]
    norm_num [add_comm]

/-- For $q = 3$ and $A = \{0, 2\}$, the missing-digit set `missingDigitSet 3 {0, 2}` coincides
with the middle-thirds Cantor set `cantorSet`. -/
@[simp, grind =]
theorem missingDigitSet_cantor :
    missingDigitSet 3 {0, 2} = cantorSet := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  rw [missingDigitSet_eq_iInter_digitLevelSet (by decide) hA]
  simp_rw [digitLevelSet_cantor]
  rfl

/-- Lebesgue measure of the $k$-th Cantor level set: $\lambda(E_k) = (2/3)^k$. -/
theorem volume_digitLevelSet_cantor (k : ℕ) :
    volume (digitLevelSet 3 {0, 2} k) = ((2 : ℝ≥0∞) / 3) ^ k := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  simpa [hcard] using volume_digitLevelSet (by decide) hA k

/-- The Cantor missing-digit set `missingDigitSet 3 {0, 2}` has Lebesgue measure zero. -/
theorem volume_missingDigitSet_cantor :
    volume (missingDigitSet 3 {0, 2}) = 0 := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have hcard : ({0, 2} : Finset ℕ).card < 3 := by decide
  exact volume_missingDigitSet_eq_zero (by decide) hA hcard

/-- The Hausdorff dimension of `missingDigitSet 3 {0, 2}` equals $\log_3(2)$. -/
theorem dimH_missingDigitSet_cantor :
    dimH (missingDigitSet 3 {0, 2}) = ENNReal.ofReal (Real.logb 3 2) := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  simpa [hcard] using dimH_missingDigitSet (by decide) hA (by decide)

/-- The Hausdorff dimension of the middle-thirds Cantor set `cantorSet` equals $\log_3(2)$. -/
theorem dimH_cantorSet_eq_logb :
    dimH cantorSet = ENNReal.ofReal (Real.logb 3 2) := by
  rw [← missingDigitSet_cantor, dimH_missingDigitSet_cantor]

end CantorSpecialization

end Papers.arxiv_2011_10722
