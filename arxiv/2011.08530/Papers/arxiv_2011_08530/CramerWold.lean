module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Berger, Alexander Lindner, "A
   Cramér–Wold device for infinite divisibility of Zd-valued distributions", arXiv:2011.08530,
   https://arxiv.org/abs/2011.08530, DOI: https://doi.org/10.3150/21-bej1386. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08530.DirectionalProjection
public import Papers.arxiv_2011_08530.QuasiLevy

/-!
# A Cramér–Wold Device for Infinite Divisibility of $\mathbb{Z}^d$-Valued Distributions

Complete formalization (`namespace Papers.arxiv_2011_08530`) of Section 4 (,
Theorem 4.1 , and Remark 4.2) and the abstract (`main.tex` line 143) of Berger and
Lindner, *A Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued distributions*
(`main.tex`, `arXiv:2011.08530`):

1. **Signed Lévy positivity and `(iv) → (i)`**: for arbitrary dimension `d : ℕ` (including
   `d = 0`), any $\mathbb{Z}^d$-supported probability law with zero-free characteristic function and
   at least one $\mathbb{Q}$-linearly independent direction with infinitely divisible projection has
   a nonnegative signed Lévy measure and is infinitely divisible.
2. **Full 5-way Cramér–Wold theorem (`[NeZero d]`) and dimension-free 4-way theorem (`d : ℕ`)**:
   equivalence between infinite divisibility of $\mathcal{L}(X)$, of $\mathcal{L}(a^T X)$ for all
   $a \in \mathbb{R}^d$, of $\mathcal{L}(a^T X)$ for all $a \in \mathbb{N}_0^d$, zero-freeness of
   $\widehat{\mu}$ plus a single $\mathbb{Q}$-linearly independent infinitely divisible projection,
   and a sphere-cone-generating sequence of nonzero infinitely divisible projection directions.
3. **$\mathbb{N}_0^d$-valued distributions (Remark 4.2(a))**: nonnegative integer projections
   $a^T X$ ($a \in \mathbb{N}_0^d$) of $\mathbb{N}_0^d$-supported random vectors remain
   $\mathbb{N}_0$-supported and characterize infinite divisibility.
4. **Affine lattice distributions $v + A \mathbb{Z}^d$ (Remark 4.2(b))**: word-for-word 4-way
   equivalence of conditions (i), (ii), (iii), and (v) for any invertible real matrix $A$, sharp
   repaired 5-way equivalence testing $\mathbb{Q}$-linear independence on $A^T a$, and word-for-word
   5-way equivalence on $a$ when $A \in \mathrm{GL}_d(\mathbb{Q})$.
5. **Separating witnesses on `EuclideanSpace ℝ (Fin 2)`**: non-degenerate compound Poisson
   $\mathbb{N}_0^2$ law `poissonJumpFinTwo` satisfying all five conditions, paired with failure of
   conditions (iii) and (iv) for `twoPointQuasiIDFinTwo` despite its zero-free characteristic
   function.

## Main declarations

* `negPart_eq_zero_of_variation_compl_nonzeroIntLattice`,
  `isInfinitelyDivisible_of_charFun_ne_zero_of_ratLinearIndependent`,
  `isInfinitelyDivisible_map_of_charFun_ne_zero_of_ratLinearIndependent`.
* `forall_mem_natLattice_isInfinitelyDivisible_projLaw_iff`,
  `tfae_isInfinitelyDivisible_intLattice`, `tfae_isInfinitelyDivisible_intVec_comp`,
  `tfae_isInfinitelyDivisible_measure_intLattice`, `tfae_isInfinitelyDivisible_intLattice_four`,
  `isInfinitelyDivisible_iff_forall_projLaw_of_intLattice`,
  `isInfinitelyDivisible_iff_forall_natVec_projLaw_of_intLattice`,
  `isInfinitelyDivisible_iff_forall_map_inner_of_intLattice`,
  `isInfinitelyDivisible_iff_forall_natVec_map_inner_of_intLattice`.
* `inner_natVec_natVec`, `inner_mem_range_natCast_of_mem_natLattice`,
  `isClosed_range_natCast_real`, `support_projLaw_subset_range_natCast_of_natLattice`,
  `isInfinitelyDivisible_iff_forall_natLattice_of_natLattice`,
  `projLaw_natVec_comp_eq_map_natCast`, `isInfinitelyDivisible_natVec_comp_iff`.
* `isInfinitelyDivisible_affineLattice_iff`, `support_map_affineLattice_subset`,
  `tfae_isInfinitelyDivisible_affineLattice_valid`,
  `tfae_isInfinitelyDivisible_affineLattice_repaired`,
  `linearIndependent_rat_toEuclideanCLM_transpose_map_ratCast_iff`,
  `tfae_isInfinitelyDivisible_affineLattice_rat`.
* `poissonJumpFinTwo`, `isInfinitelyDivisible_poissonJumpFinTwo`, `poissonJumpFinTwo_ne_dirac`,
  `exists_natVec_not_isInfinitelyDivisible_twoPointQuasiIDFinTwo`,
  `not_exists_ratLinearIndependent_isInfinitelyDivisible_twoPointQuasiIDFinTwo`.

## Source correspondence

* `main.tex`:
  * Abstract (line 143) & Section 4, Theorem 4.1 (, , ,
    , lines 280–297):
    `negPart_eq_zero_of_variation_compl_nonzeroIntLattice`,
    `isInfinitelyDivisible_of_charFun_ne_zero_of_ratLinearIndependent`,
    `isInfinitelyDivisible_map_of_charFun_ne_zero_of_ratLinearIndependent`,
    `forall_mem_natLattice_isInfinitelyDivisible_projLaw_iff`,
    `tfae_isInfinitelyDivisible_intLattice`,
    `tfae_isInfinitelyDivisible_intVec_comp`,
    `tfae_isInfinitelyDivisible_measure_intLattice`,
    `tfae_isInfinitelyDivisible_intLattice_four`,
    `isInfinitelyDivisible_iff_forall_projLaw_of_intLattice`,
    `isInfinitelyDivisible_iff_forall_natVec_projLaw_of_intLattice`,
    `isInfinitelyDivisible_iff_forall_map_inner_of_intLattice`,
    `isInfinitelyDivisible_iff_forall_natVec_map_inner_of_intLattice`.
  * Section 4, Remark 4.2(a) (lines 300–301):
    `inner_natVec_natVec`, `inner_mem_range_natCast_of_mem_natLattice`,
    `isClosed_range_natCast_real`, `support_projLaw_subset_range_natCast_of_natLattice`,
    `isInfinitelyDivisible_iff_forall_natLattice_of_natLattice`,
    `projLaw_natVec_comp_eq_map_natCast`, `isInfinitelyDivisible_natVec_comp_iff`.
  * Section 4, Remark 4.2(b) (lines 302–303):
    `isInfinitelyDivisible_affineLattice_iff`, `support_map_affineLattice_subset`,
    `tfae_isInfinitelyDivisible_affineLattice_valid`,
    `tfae_isInfinitelyDivisible_affineLattice_repaired`,
    `linearIndependent_rat_toEuclideanCLM_transpose_map_ratCast_iff`,
    `tfae_isInfinitelyDivisible_affineLattice_rat`.

## Formalization Notes

In Remark 4.2(b) (`main.tex` lines 302–303), the inline equation $a^T Y = (a^T A) X + a^T v$'' is
a slip for $\langle a, X \rangle = \langle A^T a, Y \rangle + \langle a, v \rangle$, and condition
(iv) of Theorem 4.1 fails if $\mathbb{Q}$-linear independence is tested on the coordinates of $a$
rather than $A^T a$ when $A \in \mathrm{GL}_d(\mathbb{R})$ has irrational entries (refuted by
`exists_affineLattice_counterexample_cond_iv` in `DirectionalProjection.lean`). Conditions (i),
(ii), (iii), and (v) hold verbatim for every invertible real matrix $A$
(`tfae_isInfinitelyDivisible_affineLattice_valid`), all five conditions hold when condition (iv)
tests $\mathbb{Q}$-linear independence of the coordinates of $A^T a$
(`tfae_isInfinitelyDivisible_affineLattice_repaired`), and all five conditions hold verbatim on $a$
whenever $A$ has rational entries (`tfae_isInfinitelyDivisible_affineLattice_rat`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MeasureTheory NNReal

namespace Papers.arxiv_2011_08530

/-! ### 1. Core `(iv) → (i)` Deduction and Dimension-Free Cramér–Wold Equivalences -/

section CoreDeduction

variable {d : ℕ}

/-- If a finite signed measure `ν` on `EuclideanSpace ℝ (Fin d)` has variation vanishing outside
`nonzeroIntLattice d` and assigns nonnegative mass to `{intVec n}` for every nonzero
`n : Fin d → ℤ`, then `ν.toJordanDecomposition.negPart = 0` and
`ν = ν.toJordanDecomposition.posPart.toSignedMeasure`. -/
theorem negPart_eq_zero_of_variation_compl_nonzeroIntLattice
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0)
    (hnn : ∀ n : Fin d → ℤ, n ≠ 0 → 0 ≤ ν {DiscreteConvolution.intVec n}) :
    ν.toJordanDecomposition.negPart = 0 ∧
      ν = ν.toJordanDecomposition.posPart.toSignedMeasure := by
  obtain ⟨S, _, hposS, hnegSc⟩ := ν.toJordanDecomposition.mutuallySingular
  have hneg_atom : ∀ n : Fin d → ℤ, n ≠ 0 →
      ν.toJordanDecomposition.negPart {DiscreteConvolution.intVec n} = 0 := fun n hn ↦ by
    let x : EuclideanSpace ℝ (Fin d) := DiscreteConvolution.intVec n
    by_cases hxS : x ∈ S
    · have hp0 : ν.toJordanDecomposition.posPart {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hxS) hposS
      have hpr0 : ν.toJordanDecomposition.posPart.real {x} = 0 := by
        simp [measureReal_def, hp0]
      have hdiff := ν.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton x)
      have hge : 0 ≤ ν {x} := hnn n hn
      have hnr_le : ν.toJordanDecomposition.negPart.real {x} ≤ 0 := by linarith
      have hnr0 : ν.toJordanDecomposition.negPart.real {x} = 0 :=
        le_antisymm hnr_le measureReal_nonneg
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ {x}), ← measureReal_def, hnr0,
        ENNReal.ofReal_zero]
    · exact measure_mono_null (Set.singleton_subset_iff.mpr hxS) hnegSc
  have hunion : nonzeroIntLattice d =
      ⋃ n : {n : Fin d → ℤ // n ≠ 0}, {DiscreteConvolution.intVec n.1} := by
    ext x
    simp only [mem_nonzeroIntLattice_iff_exists, Set.mem_iUnion, Set.mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, hnx.symm⟩, fun ⟨n, hn, hnx⟩ ↦ ⟨n, hn, hnx.symm⟩⟩
  have hneg_lat : ν.toJordanDecomposition.negPart (nonzeroIntLattice d) = 0 := by
    rw [hunion]
    exact measure_iUnion_null fun n ↦ hneg_atom n.1 n.2
  have hneg_compl : ν.toJordanDecomposition.negPart (nonzeroIntLattice d)ᶜ = 0 :=
    negPart_compl_nonzeroIntLattice_of_variation hν
  have hneg_zero : ν.toJordanDecomposition.negPart = 0 := by
    refine Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp ?_)
    calc
      ν.toJordanDecomposition.negPart Set.univ =
          ν.toJordanDecomposition.negPart (nonzeroIntLattice d ∪ (nonzeroIntLattice d)ᶜ) := by
        rw [Set.union_compl_self]
      _ ≤ ν.toJordanDecomposition.negPart (nonzeroIntLattice d) +
            ν.toJordanDecomposition.negPart (nonzeroIntLattice d)ᶜ :=
        measure_union_le _ _
      _ = 0 := by rw [hneg_lat, hneg_compl, add_zero]
  refine ⟨hneg_zero, ?_⟩
  ext B hB
  rw [ν.apply_eq_posPart_real_sub_negPart_real hB, Measure.toSignedMeasure_apply_measurable hB,
    hneg_zero]
  simp

/-- For any dimension `d : ℕ` (including `d = 0`) and any probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` supported in `intLattice d`, if `charFun μ` vanishes nowhere and there
exists a vector `a` with $\mathbb{Q}$-linearly independent coordinates whose one-dimensional
projection `μ.map (fun x ↦ ⟪a, x⟫_ℝ)` is infinitely divisible, then `μ` is infinitely divisible. -/
theorem isInfinitelyDivisible_of_charFun_ne_zero_of_ratLinearIndependent
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ intLattice d)
    (hne : ∀ z : EuclideanSpace ℝ (Fin d), charFun μ z ≠ 0)
    (ha : ∃ a : EuclideanSpace ℝ (Fin d),
      LinearIndependent ℚ (fun i : Fin d ↦ a i) ∧
        IsInfinitelyDivisible (μ.map (fun x ↦ ⟪a, x⟫_ℝ))) :
    IsInfinitelyDivisible μ := by
  obtain ⟨⟨k, ν⟩, ⟨hν_supp, hchar⟩, _⟩ :=
    (charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice hμ).mp hne
  dsimp only at hν_supp hchar
  obtain ⟨a, ha_li, ha_id⟩ := ha
  have hchar_proj : ∀ u : ℝ,
      charFun (μ.map (fun x ↦ ⟪a, x⟫_ℝ)) u =
        Complex.exp
          (signedFiniteLevyExponent ⟪DiscreteConvolution.intVec k, a⟫_ℝ
            (signedLevyProj a ν) u) := fun u ↦ by
    have hproj_eq : μ.map (fun x ↦ ⟪a, x⟫_ℝ) = projLaw μ id a := (projLaw_def μ id a).symm
    rw [hproj_eq, charFun_projLaw aemeasurable_id a u, Measure.map_id, hchar (u • a),
      signedFiniteLevyExponent_smul]
  have hν_compl : ν.variation (nonzeroIntLattice d)ᶜ = 0 :=
    (variation_support_subset_nonzeroIntLattice_iff ν).mp hν_supp
  have hnn : ∀ n : Fin d → ℤ, n ≠ 0 → 0 ≤ ν {DiscreteConvolution.intVec n} := fun n hn ↦ by
    have h0not : (0 : ℝ) ∉ ({⟪a, DiscreteConvolution.intVec n⟫_ℝ} : Set ℝ) :=
      Set.mem_singleton_iff.not.mpr (inner_intVec_ne_zero_of_linearIndependent_rat ha_li hn).symm
    have hproj_nn : 0 ≤ signedLevyProj a ν {⟪a, DiscreteConvolution.intVec n⟫_ℝ} :=
      nonneg_of_isInfinitelyDivisible_signedFiniteLevyExponent ha_id
        (signedLevyProj_singleton_zero a ν) hchar_proj (measurableSet_singleton _)
    rwa [signedLevyProj_apply_of_zero_notMem a ν (measurableSet_singleton _) h0not,
      signedMeasure_preimage_inner_singleton_intVec hν_compl ha_li hn] at hproj_nn
  obtain ⟨_, hν_pos⟩ := negPart_eq_zero_of_variation_compl_nonzeroIntLattice hν_compl hnn
  have hchar_pos : ∀ z : EuclideanSpace ℝ (Fin d),
      charFun μ z =
        Complex.exp
          (signedFiniteLevyExponent (DiscreteConvolution.intVec k)
            ν.toJordanDecomposition.posPart.toSignedMeasure z) := fun z ↦ by
    rw [← hν_pos]
    exact hchar z
  exact (isInfinitelyDivisible_of_charFun_eq_exp_signedFiniteLevyExponent_toSignedMeasure
    hchar_pos).2

/-- Random-vector formulation of
`isInfinitelyDivisible_of_charFun_ne_zero_of_ratLinearIndependent`: for any `d : ℕ` and any
`P`-a.e. measurable random vector `X : Ω → EuclideanSpace ℝ (Fin d)` supported in `intLattice d`,
if `charFun (P.map X)` vanishes nowhere and `projLaw P X a` is infinitely divisible along some
direction `a` with $\mathbb{Q}$-linearly independent coordinates, then `P.map X` is infinitely
divisible. -/
theorem isInfinitelyDivisible_map_of_charFun_ne_zero_of_ratLinearIndependent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X).support ⊆ intLattice d)
    (hne : ∀ z : EuclideanSpace ℝ (Fin d), charFun (P.map X) z ≠ 0)
    (ha : ∃ a : EuclideanSpace ℝ (Fin d),
      LinearIndependent ℚ (fun i : Fin d ↦ a i) ∧
        IsInfinitelyDivisible (projLaw P X a)) :
    IsInfinitelyDivisible (P.map X) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  obtain ⟨a, ha_li, ha_id⟩ := ha
  rw [projLaw_eq_map_inner hX a] at ha_id
  exact isInfinitelyDivisible_of_charFun_ne_zero_of_ratLinearIndependent hlat hne ⟨a, ha_li, ha_id⟩

/-- Testing infinite divisibility of `projLaw P X a` over all `a ∈ natLattice d` is equivalent to
testing over all coordinate tuples `k : Fin d → ℕ` via `natVec k`. -/
theorem forall_mem_natLattice_isInfinitelyDivisible_projLaw_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    (∀ a ∈ natLattice d, IsInfinitelyDivisible (projLaw P X a)) ↔
      ∀ k : Fin d → ℕ, IsInfinitelyDivisible (projLaw P X (natVec k)) := by
  constructor
  · exact fun h k ↦ h (natVec k) (natVec_mem_natLattice k)
  · intro h a ha
    obtain ⟨k, rfl⟩ := mem_natLattice_iff.mp ha
    exact h k

end CoreDeduction

/-! ### 2. Five-Way Cramér–Wold Theorem (`[NeZero d]`) and Dimension-Free 4-Way Theorem -/

section CramerWoldMain

/-- **Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-supported random vectors**
(`d ≥ 1`): for any probability space `(Ω, P)` and `P`-a.e. measurable
`X : Ω → EuclideanSpace ℝ (Fin d)` with `(P.map X).support ⊆ intLattice d`, the following five
conditions are equivalent:
1. `P.map X` is infinitely divisible;
2. `projLaw P X a` is infinitely divisible for all `a : EuclideanSpace ℝ (Fin d)`;
3. `projLaw P X a` is infinitely divisible for all `a ∈ natLattice d`;
4. `charFun (P.map X)` vanishes nowhere on `EuclideanSpace ℝ (Fin d)`, and there exists
   `a : EuclideanSpace ℝ (Fin d)` with $\mathbb{Q}$-linearly independent coordinates such that
   `projLaw P X a` is infinitely divisible;
5. there exists a sequence of nonzero vectors `a : ℕ → EuclideanSpace ℝ (Fin d)` whose radial
   projections onto the unit sphere have closure with nonempty interior in the relative sphere
   topology and such that `projLaw P X (a n)` is infinitely divisible for every `n : ℕ`. -/
theorem tfae_isInfinitelyDivisible_intLattice {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X).support ⊆ intLattice d) :
    List.TFAE
      [IsInfinitelyDivisible (P.map X),
       ∀ a : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (projLaw P X a),
       ∀ a ∈ natLattice d, IsInfinitelyDivisible (projLaw P X a),
       (∀ z : EuclideanSpace ℝ (Fin d), charFun (P.map X) z ≠ 0) ∧
         ∃ a : EuclideanSpace ℝ (Fin d),
           LinearIndependent ℚ (fun i : Fin d ↦ a i) ∧ IsInfinitelyDivisible (projLaw P X a),
       ∃ (a : ℕ → EuclideanSpace ℝ (Fin d)) (ha : ∀ n, a n ≠ 0),
         (interior (closure (Set.range fun n : ℕ ↦
           toUnitSphere (a n) (ha n)))).Nonempty ∧
           ∀ n : ℕ, IsInfinitelyDivisible (projLaw P X (a n))] := by
  tfae_have 1 → 2 := fun h1 a ↦ by
    rw [projLaw_eq_map_inner hX a]
    exact h1.map_inner a
  tfae_have 2 → 3 := fun h2 a _ ↦ h2 a
  tfae_have 3 → 5 := fun h3 ↦ by
    obtain ⟨b, hb_ne, hb_int⟩ := exists_seq_natLattice_nonempty_interior_closure_sphere d
    exact ⟨fun n ↦ natVec (b n), fun n ↦ natVec_eq_zero_iff.not.mpr (hb_ne n), hb_int,
      fun n ↦ h3 (natVec (b n)) (natVec_mem_natLattice (b n))⟩
  tfae_have 5 → 4 := by
    rintro ⟨a, ha_ne, hint, hid⟩
    have hnull : (P.map X) (intLattice d)ᶜ = 0 := (support_subset_intLattice_iff _).mp hlat
    exact charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq_intLattice
      hX hnull ha_ne hint hid
  tfae_have 4 → 1 := fun ⟨hne, ha⟩ ↦
    isInfinitelyDivisible_map_of_charFun_ne_zero_of_ratLinearIndependent hX hlat hne ha
  tfae_finish

/-- Native `(Fin d → ℤ)`-valued random vector specialization of
`tfae_isInfinitelyDivisible_intLattice` (`d ≥ 1`) for `X = fun ω ↦ intVec (X₀ ω)`, requiring no
external support hypothesis. -/
theorem tfae_isInfinitelyDivisible_intVec_comp {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → Fin d → ℤ} (hX₀ : AEMeasurable X₀ P) :
    List.TFAE
      [IsInfinitelyDivisible (P.map (fun ω ↦ DiscreteConvolution.intVec (X₀ ω))),
       ∀ a : EuclideanSpace ℝ (Fin d),
         IsInfinitelyDivisible (projLaw P (fun ω ↦ DiscreteConvolution.intVec (X₀ ω)) a),
       ∀ a ∈ natLattice d,
         IsInfinitelyDivisible (projLaw P (fun ω ↦ DiscreteConvolution.intVec (X₀ ω)) a),
       (∀ z : EuclideanSpace ℝ (Fin d),
           charFun (P.map (fun ω ↦ DiscreteConvolution.intVec (X₀ ω))) z ≠ 0) ∧
         ∃ a : EuclideanSpace ℝ (Fin d),
           LinearIndependent ℚ (fun i : Fin d ↦ a i) ∧
             IsInfinitelyDivisible (projLaw P (fun ω ↦ DiscreteConvolution.intVec (X₀ ω)) a),
       ∃ (a : ℕ → EuclideanSpace ℝ (Fin d)) (ha : ∀ n, a n ≠ 0),
         (interior (closure (Set.range fun n : ℕ ↦
           toUnitSphere (a n) (ha n)))).Nonempty ∧
           ∀ n : ℕ, IsInfinitelyDivisible
             (projLaw P (fun ω ↦ DiscreteConvolution.intVec (X₀ ω)) (a n))] := by
  have hm : Measurable (DiscreteConvolution.intVec (d := d)) := measurable_of_countable _
  have hX : AEMeasurable (fun ω ↦ DiscreteConvolution.intVec (X₀ ω)) P := hm.comp_aemeasurable hX₀
  have hlat : (P.map (fun ω ↦ DiscreteConvolution.intVec (X₀ ω))).support ⊆ intLattice d := by
    rw [support_subset_intLattice_iff,
      show (fun ω ↦ DiscreteConvolution.intVec (X₀ ω)) = DiscreteConvolution.intVec ∘ X₀ from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX₀,
      Measure.map_apply hm measurableSet_intLattice.compl]
    have hpre : DiscreteConvolution.intVec ⁻¹' (intLattice d)ᶜ = ∅ := by
      ext k
      simp
    rw [hpre, measure_empty]
  exact tfae_isInfinitelyDivisible_intLattice hX hlat

/-- Measure-level 5-way Cramér–Wold characterization (`d ≥ 1`) for any probability measure `μ` on
`EuclideanSpace ℝ (Fin d)` with `μ.support ⊆ intLattice d`. -/
theorem tfae_isInfinitelyDivisible_measure_intLattice {d : ℕ} [NeZero d]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ intLattice d) :
    List.TFAE
      [IsInfinitelyDivisible μ,
       ∀ a : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (μ.map (fun x ↦ ⟪a, x⟫_ℝ)),
       ∀ a ∈ natLattice d, IsInfinitelyDivisible (μ.map (fun x ↦ ⟪a, x⟫_ℝ)),
       (∀ z : EuclideanSpace ℝ (Fin d), charFun μ z ≠ 0) ∧
         ∃ a : EuclideanSpace ℝ (Fin d),
           LinearIndependent ℚ (fun i : Fin d ↦ a i) ∧
             IsInfinitelyDivisible (μ.map (fun x ↦ ⟪a, x⟫_ℝ)),
       ∃ (a : ℕ → EuclideanSpace ℝ (Fin d)) (ha : ∀ n, a n ≠ 0),
         (interior (closure (Set.range fun n : ℕ ↦
           toUnitSphere (a n) (ha n)))).Nonempty ∧
           ∀ n : ℕ, IsInfinitelyDivisible (μ.map (fun x ↦ ⟪a n, x⟫_ℝ))] := by
  have htfae := tfae_isInfinitelyDivisible_intLattice (P := μ) (X := id) aemeasurable_id
    (by simpa only [Measure.map_id] using hμ)
  simpa only [Measure.map_id, projLaw_def, id_eq] using htfae

/-- **Dimension-free 4-way Cramér–Wold equivalence** (`d : ℕ` arbitrary, including `d = 0`): for
any probability space `(Ω, P)` and `P`-a.e. measurable `X : Ω → EuclideanSpace ℝ (Fin d)` with
`(P.map X).support ⊆ intLattice d`, infinite divisibility of `P.map X` is equivalent to infinite
divisibility of all real directional projections, to infinite divisibility of all nonnegative
integer lattice projections, and to everywhere nonvanishing `charFun (P.map X)` together with a
single infinitely divisible $\mathbb{Q}$-linearly independent projection. -/
theorem tfae_isInfinitelyDivisible_intLattice_four {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X).support ⊆ intLattice d) :
    List.TFAE
      [IsInfinitelyDivisible (P.map X),
       ∀ a : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (projLaw P X a),
       ∀ a ∈ natLattice d, IsInfinitelyDivisible (projLaw P X a),
       (∀ z : EuclideanSpace ℝ (Fin d), charFun (P.map X) z ≠ 0) ∧
         ∃ a : EuclideanSpace ℝ (Fin d),
           LinearIndependent ℚ (fun i : Fin d ↦ a i) ∧ IsInfinitelyDivisible (projLaw P X a)] := by
  tfae_have 1 → 2 := fun h1 a ↦ by
    rw [projLaw_eq_map_inner hX a]
    exact h1.map_inner a
  tfae_have 2 → 3 := fun h2 a _ ↦ h2 a
  tfae_have 3 → 4 := fun h3 ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · let _ : IsProbabilityMeasure (P.map X) :=
        (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
      refine ⟨fun z ↦ ?_, 0, linearIndependent_empty_type, h3 0 zero_mem_natLattice⟩
      rw [Subsingleton.elim z 0]
      simp
    · have : NeZero d := ⟨hd.ne'⟩
      exact ((tfae_isInfinitelyDivisible_intLattice hX hlat).out 3 4).mp h3
  tfae_have 4 → 1 := fun ⟨hne, ha⟩ ↦
    isInfinitelyDivisible_map_of_charFun_ne_zero_of_ratLinearIndependent hX hlat hne ha
  tfae_finish

/-- Dimension-free Cramér–Wold characterization of `IsInfinitelyDivisible (P.map X)` via all real
directional projections `projLaw P X a` (`d : ℕ` arbitrary). -/
theorem isInfinitelyDivisible_iff_forall_projLaw_of_intLattice {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X).support ⊆ intLattice d) :
    IsInfinitelyDivisible (P.map X) ↔
      ∀ a : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (projLaw P X a) :=
  (tfae_isInfinitelyDivisible_intLattice_four hX hlat).out 1 2

/-- Dimension-free Cramér–Wold characterization of `IsInfinitelyDivisible (P.map X)` via
nonnegative integer projections `projLaw P X (natVec k)` (`d : ℕ` arbitrary). -/
theorem isInfinitelyDivisible_iff_forall_natVec_projLaw_of_intLattice {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X).support ⊆ intLattice d) :
    IsInfinitelyDivisible (P.map X) ↔
      ∀ k : Fin d → ℕ, IsInfinitelyDivisible (projLaw P X (natVec k)) :=
  ((tfae_isInfinitelyDivisible_intLattice_four hX hlat).out 1 3).trans
    (forall_mem_natLattice_isInfinitelyDivisible_projLaw_iff P X)

/-- Dimension-free measure-level Cramér–Wold characterization of `IsInfinitelyDivisible μ` via all
real inner-product projections (`d : ℕ` arbitrary). -/
theorem isInfinitelyDivisible_iff_forall_map_inner_of_intLattice {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ intLattice d) :
    IsInfinitelyDivisible μ ↔
      ∀ a : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (μ.map (fun x ↦ ⟪a, x⟫_ℝ)) := by
  simpa only [Measure.map_id, projLaw_def, id_eq] using
    isInfinitelyDivisible_iff_forall_projLaw_of_intLattice (P := μ) (X := id) aemeasurable_id
      (by simpa only [Measure.map_id] using hμ)

/-- Dimension-free measure-level Cramér–Wold characterization of `IsInfinitelyDivisible μ` via
nonnegative integer lattice projections `natVec k` (`d : ℕ` arbitrary). -/
theorem isInfinitelyDivisible_iff_forall_natVec_map_inner_of_intLattice {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ.support ⊆ intLattice d) :
    IsInfinitelyDivisible μ ↔
      ∀ k : Fin d → ℕ, IsInfinitelyDivisible (μ.map (fun x ↦ ⟪natVec k, x⟫_ℝ)) := by
  simpa only [Measure.map_id, projLaw_def, id_eq] using
    isInfinitelyDivisible_iff_forall_natVec_projLaw_of_intLattice (P := μ) (X := id)
      aemeasurable_id (by simpa only [Measure.map_id] using hμ)

end CramerWoldMain

/-! ### 3. Nonnegative Integer Orthant $\mathbb{N}_0^d$-Valued Distributions -/

section NatLattice

variable {d : ℕ}

/-- The Euclidean inner product of two embedded nonnegative integer vectors `natVec k` and
`natVec m` equals the cast of their natural-number dot product `∑ i, k i * m i`. -/
@[simp]
theorem inner_natVec_natVec (k m : Fin d → ℕ) :
    ⟪natVec k, natVec m⟫_ℝ = ((∑ i : Fin d, k i * m i : ℕ) : ℝ) := by
  rw [inner_natVec]
  simp only [natVec_apply, Nat.cast_sum, Nat.cast_mul]

/-- If both `a` and `x` belong to `natLattice d`, then their inner product `⟪a, x⟫_ℝ` belongs to
`Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem inner_mem_range_natCast_of_mem_natLattice
    {a x : EuclideanSpace ℝ (Fin d)} (ha : a ∈ natLattice d) (hx : x ∈ natLattice d) :
    ⟪a, x⟫_ℝ ∈ Set.range (Nat.cast : ℕ → ℝ) := by
  obtain ⟨k, rfl⟩ := mem_natLattice_iff.mp ha
  obtain ⟨m, rfl⟩ := mem_natLattice_iff.mp hx
  exact ⟨∑ i : Fin d, k i * m i, (inner_natVec_natVec k m).symm⟩

/-- The image `Set.range (Nat.cast : ℕ → ℝ)` of the nonnegative integers is closed in `ℝ`. -/
theorem isClosed_range_natCast_real : IsClosed (Set.range (Nat.cast : ℕ → ℝ)) := by
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq 1 zero_lt_one
  have hconst : ∀ n ≥ N, u n = u N := fun n hn ↦ by
    obtain ⟨kn, hkn⟩ := hu n
    obtain ⟨kN, hkN⟩ := hu N
    have hdist := hN n hn N le_rfl
    rw [← hkn, ← hkN, Real.dist_eq] at hdist
    have hkeq : kn = kN := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |(kn : ℤ) - (kN : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hne))
      have h1r : (1 : ℝ) ≤ |(kn : ℝ) - (kN : ℝ)| := by exact_mod_cast h1
      exact h1r.not_gt hdist
    rw [← hkn, ← hkN, hkeq]
  have hlim : Tendsto u atTop (𝓝 (u N)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hconst n hn).symm⟩)
  exact tendsto_nhds_unique hx hlim ▸ hu N

/-- If `(P.map X).support ⊆ natLattice d` and `a ∈ natLattice d`, then the directional projection
law `projLaw P X a` is supported in `Set.range (Nat.cast : ℕ → ℝ)` (so `⟪a, X⟫_ℝ` is
$\mathbb{N}_0$-valued). -/
theorem support_projLaw_subset_range_natCast_of_natLattice
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X).support ⊆ natLattice d)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ natLattice d) :
    (projLaw P X a).support ⊆ Set.range (Nat.cast : ℕ → ℝ) := by
  have hnull : (P.map X) (natLattice d)ᶜ = 0 := (support_subset_natLattice_iff _).mp hlat
  have hmeas_in : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  refine Measure.support_subset_of_isClosed isClosed_range_natCast_real (mem_ae_iff.mpr ?_)
  rw [projLaw_eq_map_inner hX a,
    Measure.map_apply hmeas_in isClosed_range_natCast_real.measurableSet.compl]
  refine measure_mono_null (t := (natLattice d)ᶜ) (fun x hx hx_nat ↦ ?_) hnull
  exact hx (inner_mem_range_natCast_of_mem_natLattice ha hx_nat)

/-- Cramér–Wold characterization for $\mathbb{N}_0^d$-supported random vectors (`d : ℕ` arbitrary):
if `(P.map X).support ⊆ natLattice d`, then `P.map X` is infinitely divisible if and only if every
nonnegative integer projection `projLaw P X a` (`a ∈ natLattice d`, itself $\mathbb{N}_0$-supported)
is infinitely divisible. -/
theorem isInfinitelyDivisible_iff_forall_natLattice_of_natLattice
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (hlat : (P.map X).support ⊆ natLattice d) :
    IsInfinitelyDivisible (P.map X) ↔
      ∀ a ∈ natLattice d, IsInfinitelyDivisible (projLaw P X a) :=
  (tfae_isInfinitelyDivisible_intLattice_four hX (hlat.trans natLattice_subset_intLattice)).out 1 3

/-- For a native `(Fin d → ℕ)`-valued random vector `X₀`, projecting `ω ↦ natVec (X₀ ω)` along
`natVec k` coincides with the `(Nat.cast : ℕ → ℝ)`-pushforward of the `ℕ`-valued linear combination
`ω ↦ ∑ i, k i * X₀ ω i`. -/
theorem projLaw_natVec_comp_eq_map_natCast
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → Fin d → ℕ} (hX₀ : AEMeasurable X₀ P) (k : Fin d → ℕ) :
    projLaw P (fun ω ↦ natVec (X₀ ω)) (natVec k) =
      (P.map (fun ω ↦ ∑ i : Fin d, k i * X₀ ω i)).map (Nat.cast : ℕ → ℝ) := by
  have hlin_meas : Measurable (fun m : Fin d → ℕ ↦ ∑ i : Fin d, k i * m i) :=
    measurable_of_countable _
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hS : AEMeasurable (fun ω ↦ ∑ i : Fin d, k i * X₀ ω i) P := hlin_meas.comp_aemeasurable hX₀
  have hcomp : (fun ω ↦ ⟪natVec k, natVec (X₀ ω)⟫_ℝ) =
      (Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ∑ i : Fin d, k i * X₀ ω i := by
    ext ω
    exact inner_natVec_natVec k (X₀ ω)
  rw [projLaw_def, hcomp]
  exact (AEMeasurable.map_map_of_aemeasurable hcast_meas.aemeasurable hS).symm

/-- Native `(Fin d → ℕ)`-valued Cramér–Wold equivalence (`d : ℕ` arbitrary): `P.map (natVec ∘ X₀)`
is infinitely divisible if and only if `projLaw P (natVec ∘ X₀) (natVec k)` is infinitely divisible
for every `k : Fin d → ℕ`. -/
theorem isInfinitelyDivisible_natVec_comp_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → Fin d → ℕ} (hX₀ : AEMeasurable X₀ P) :
    IsInfinitelyDivisible (P.map (fun ω ↦ natVec (X₀ ω))) ↔
      ∀ k : Fin d → ℕ, IsInfinitelyDivisible (projLaw P (fun ω ↦ natVec (X₀ ω)) (natVec k)) := by
  have hm : Measurable (natVec (d := d)) := measurable_of_countable _
  have hX : AEMeasurable (fun ω ↦ natVec (X₀ ω)) P := hm.comp_aemeasurable hX₀
  have hlat : (P.map (fun ω ↦ natVec (X₀ ω))).support ⊆ natLattice d := by
    rw [support_subset_natLattice_iff,
      show (fun ω ↦ natVec (X₀ ω)) = natVec ∘ X₀ from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX₀,
      Measure.map_apply hm measurableSet_natLattice.compl]
    have hpre : natVec ⁻¹' (natLattice d)ᶜ = ∅ := by
      ext m
      simp
    rw [hpre, measure_empty]
  exact (isInfinitelyDivisible_iff_forall_natLattice_of_natLattice hX hlat).trans
    (forall_mem_natLattice_isInfinitelyDivisible_projLaw_iff P _)

end NatLattice

/-! ### 4. Affine Lattice Distributions $v + A \mathbb{Z}^d$ -/

section AffineLattice

/-- For any `P`-a.e. measurable random vector `Y : Ω → EuclideanSpace ℝ (Fin d)`, invertible matrix
`A : Matrix (Fin d) (Fin d) ℝ`, and shift `v : EuclideanSpace ℝ (Fin d)`, the affine image
`ω ↦ A (Y ω) + v` has infinitely divisible law if and only if `Y` has infinitely divisible law. -/
theorem isInfinitelyDivisible_affineLattice_iff {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : AEMeasurable Y P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin d)) :
    IsInfinitelyDivisible
        (P.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v)) ↔
      IsInfinitelyDivisible (P.map Y) := by
  have haff : Measurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + v) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.add continuous_const).measurable
  rw [show (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) =
        (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + v) ∘ Y from rfl,
    ← AEMeasurable.map_map_of_aemeasurable haff.aemeasurable hY,
    isInfinitelyDivisible_map_toEuclideanCLM_add_iff hA v]

/-- If `(P.map Y).support ⊆ intLattice d` and `A : Matrix (Fin d) (Fin d) ℝ` is invertible, then
`P.map (fun ω ↦ A (Y ω) + v)` has topological support contained in the affine lattice
`(fun y ↦ A y + v) '' intLattice d`. -/
theorem support_map_affineLattice_subset {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : AEMeasurable Y P)
    (hlat : (P.map Y).support ⊆ intLattice d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin d)) :
    (P.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v)).support ⊆
      (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + v) '' intLattice d := by
  let Φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanCLE A ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero).toHomeomorph.trans
      (Homeomorph.addRight v)
  have hΦ_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + v) = Φ := by
    ext y i
    simp [Φ]
  have hΦ_comp : (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) = Φ ∘ Y := by
    ext ω i
    simp [Φ]
  have hclosed : IsClosed (Φ '' intLattice d) := Φ.isClosed_image.mpr isClosed_intLattice
  have hnull : (P.map Y) (intLattice d)ᶜ = 0 := (support_subset_intLattice_iff _).mp hlat
  rw [hΦ_eq, hΦ_comp,
    ← AEMeasurable.map_map_of_aemeasurable Φ.continuous.measurable.aemeasurable hY]
  refine Measure.support_subset_of_isClosed hclosed (mem_ae_iff.mpr ?_)
  rw [Measure.map_apply Φ.continuous.measurable hclosed.measurableSet.compl]
  refine measure_mono_null (t := (intLattice d)ᶜ) (fun y hy hy_lat ↦ ?_) hnull
  exact hy ⟨y, hy_lat, rfl⟩

private theorem isUnit_transpose_of_isUnit {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] {M : Matrix n n R} (hM : IsUnit M) : IsUnit Mᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det M).mp hM

private theorem charFun_map_toEuclideanCLM_add_ne_zero_iff {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : AEMeasurable Y P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin d)) :
    (∀ z : EuclideanSpace ℝ (Fin d),
        charFun (P.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v)) z ≠ 0) ↔
      ∀ w : EuclideanSpace ℝ (Fin d), charFun (P.map Y) w ≠ 0 := by
  have hAt_det : Aᵀ.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Aᵀ).mp (isUnit_transpose_of_isUnit hA)).ne_zero
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLE Aᵀ hAt_det
  have hX : AEMeasurable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) P :=
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.add
      continuous_const).measurable).comp_aemeasurable hY
  have hcf_rel : ∀ z : EuclideanSpace ℝ (Fin d),
      charFun (P.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v)) z =
        charFun (P.map Y) (L z) * Complex.exp (⟪⟪z, v⟫_ℝ, (1 : ℝ)⟫_ℝ * Complex.I) := fun z ↦ by
    rw [← charFun_projLaw_one hX z, projLaw_toEuclideanCLM_add hY A v z, charFun_map_add_const,
      charFun_projLaw_one hY]
    simp only [L, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]
  constructor
  · intro hne w
    have hz := hne (L.symm w)
    rw [hcf_rel (L.symm w), L.apply_symm_apply] at hz
    exact left_ne_zero_of_mul hz
  · intro hne z
    rw [hcf_rel z]
    exact mul_ne_zero (hne (L z)) (Complex.exp_ne_zero _)

/-- **Sharp repaired 5-way Cramér–Wold characterization for affine lattices $v + A \mathbb{Z}^d$**
(`d ≥ 1`): for any `P`-a.e. measurable `Y : Ω → EuclideanSpace ℝ (Fin d)` with
`(P.map Y).support ⊆ intLattice d`, invertible `A : Matrix (Fin d) (Fin d) ℝ`, shift `v`, and
`X := fun ω ↦ A (Y ω) + v`, the following five conditions are equivalent:
1. `P.map X` is infinitely divisible;
2. `projLaw P X a` is infinitely divisible for all `a : EuclideanSpace ℝ (Fin d)`;
3. `projLaw P X a` is infinitely divisible for all `a ∈ natLattice d`;
4. `charFun (P.map X)` vanishes nowhere, and there exists `a : EuclideanSpace ℝ (Fin d)` such that
   `Aᵀ a` has $\mathbb{Q}$-linearly independent coordinates and `projLaw P X a` is infinitely
   divisible;
5. there exists a sequence of nonzero directions `a n` whose unit normalizations have closure with
   nonempty interior in $S^{d-1}$ such that `projLaw P X (a n)` is infinitely divisible for all
   `n : ℕ`. -/
theorem tfae_isInfinitelyDivisible_affineLattice_repaired {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : AEMeasurable Y P)
    (hlat : (P.map Y).support ⊆ intLattice d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin d)) :
    List.TFAE
      [IsInfinitelyDivisible (P.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v)),
       ∀ a : EuclideanSpace ℝ (Fin d),
         IsInfinitelyDivisible (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) a),
       ∀ a ∈ natLattice d,
         IsInfinitelyDivisible (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) a),
       (∀ z : EuclideanSpace ℝ (Fin d),
           charFun (P.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v)) z ≠ 0) ∧
         ∃ a : EuclideanSpace ℝ (Fin d),
           LinearIndependent ℚ (fun i : Fin d ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ a) i) ∧
             IsInfinitelyDivisible
               (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) a),
       ∃ (a : ℕ → EuclideanSpace ℝ (Fin d)) (ha : ∀ n, a n ≠ 0),
         (interior (closure (Set.range fun n : ℕ ↦
           toUnitSphere (a n) (ha n)))).Nonempty ∧
           ∀ n : ℕ, IsInfinitelyDivisible
             (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) (a n))] := by
  have hAt_det : Aᵀ.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Aᵀ).mp (isUnit_transpose_of_isUnit hA)).ne_zero
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLE Aᵀ hAt_det
  have hX : AEMeasurable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) P :=
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.add
      continuous_const).measurable).comp_aemeasurable hY
  tfae_have 1 → 2 := fun h1 a ↦ by
    rw [projLaw_eq_map_inner hX a]
    exact h1.map_inner a
  tfae_have 2 → 3 := fun h2 a _ ↦ h2 a
  tfae_have 3 → 5 := fun h3 ↦ by
    obtain ⟨b, hb_ne, hb_int⟩ := exists_seq_natLattice_nonempty_interior_closure_sphere d
    exact ⟨fun n ↦ natVec (b n), fun n ↦ natVec_eq_zero_iff.not.mpr (hb_ne n), hb_int,
      fun n ↦ h3 (natVec (b n)) (natVec_mem_natLattice (b n))⟩
  tfae_have 5 → 4 := by
    rintro ⟨a, ha_ne, hint, hid⟩
    let b : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ L (a n)
    have hb_ne : ∀ n, b n ≠ 0 := fun n h0 ↦ ha_ne n (L.injective (h0.trans L.map_zero.symm))
    have hrange_eq : (Set.range fun n : ℕ ↦ toUnitSphere (b n) (hb_ne n)) =
        sphereHomeomorphOfCLE L ''
          Set.range fun n : ℕ ↦ toUnitSphere (a n) (ha_ne n) := by
      ext u
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      refine exists_congr fun n ↦ ?_
      have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr (ha_ne n)
      have hmap : ‖a n‖ • L (NormedSpace.normalize (a n)) = b n := by
        rw [← map_smul, NormedSpace.norm_smul_normalize]
      have hsph : sphereHomeomorphOfCLE L (toUnitSphere (a n) (ha_ne n)) =
          toUnitSphere (b n) (hb_ne n) := by
        refine Subtype.ext ?_
        rw [coe_sphereHomeomorphOfCLE_apply, coe_toUnitSphere,
          coe_toUnitSphere, ← hmap, NormedSpace.normalize_smul_of_pos hpos]
      rw [hsph]
    have hb_int :
        (interior (closure (Set.range fun n : ℕ ↦
          toUnitSphere (b n) (hb_ne n)))).Nonempty := by
      rw [hrange_eq]
      exact nonempty_interior_closure_image_sphereHomeomorphOfCLE L hint
    have hb_id : ∀ n, IsInfinitelyDivisible (projLaw P Y (b n)) := fun n ↦ by
      simpa only [b, L, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply] using
        (isInfinitelyDivisible_projLaw_toEuclideanCLM_add_iff hY A v (a n)).mp (hid n)
    have hnullY : (P.map Y) (intLattice d)ᶜ = 0 := (support_subset_intLattice_iff _).mp hlat
    obtain ⟨hneY, u, hu_li, hu_id⟩ :=
      charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq_intLattice
        hY hnullY hb_ne hb_int hb_id
    have hLu : Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ (L.symm u) = u := by
      simpa only [L, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply] using
        L.apply_symm_apply u
    refine ⟨(charFun_map_toEuclideanCLM_add_ne_zero_iff hY hA v).mpr hneY, L.symm u, ?_, ?_⟩
    · rwa [hLu]
    · rw [isInfinitelyDivisible_projLaw_toEuclideanCLM_add_iff hY A v (L.symm u), hLu]
      exact hu_id
  tfae_have 4 → 1 := by
    rintro ⟨hneX, a, ha_li, ha_id⟩
    have hneY : ∀ w : EuclideanSpace ℝ (Fin d), charFun (P.map Y) w ≠ 0 :=
      (charFun_map_toEuclideanCLM_add_ne_zero_iff hY hA v).mp hneX
    have haY_id : IsInfinitelyDivisible (projLaw P Y (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ a)) :=
      (isInfinitelyDivisible_projLaw_toEuclideanCLM_add_iff hY A v a).mp ha_id
    have hidY : IsInfinitelyDivisible (P.map Y) :=
      isInfinitelyDivisible_map_of_charFun_ne_zero_of_ratLinearIndependent
        hY hlat hneY ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ a, ha_li, haY_id⟩
    exact (isInfinitelyDivisible_affineLattice_iff hY hA v).mpr hidY
  tfae_finish

/-- **Valid word-for-word 4-way Cramér–Wold characterization for affine lattices
$v + A \mathbb{Z}^d$** (`d ≥ 1`): for any invertible real matrix `A : Matrix (Fin d) (Fin d) ℝ` and
shift `v`, infinite divisibility of `X = fun ω ↦ A (Y ω) + v`, infinite divisibility of all real
projections `projLaw P X a`, infinite divisibility of all nonnegative integer lattice projections
`projLaw P X a` (`a ∈ natLattice d`), and existence of a sphere-cone-generating sequence of
infinitely divisible projections all carry over verbatim from `intLattice d` to `v + A (ℤ^d)`. -/
theorem tfae_isInfinitelyDivisible_affineLattice_valid {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : AEMeasurable Y P)
    (hlat : (P.map Y).support ⊆ intLattice d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin d)) :
    List.TFAE
      [IsInfinitelyDivisible (P.map (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v)),
       ∀ a : EuclideanSpace ℝ (Fin d),
         IsInfinitelyDivisible (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) a),
       ∀ a ∈ natLattice d,
         IsInfinitelyDivisible (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) a),
       ∃ (a : ℕ → EuclideanSpace ℝ (Fin d)) (ha : ∀ n, a n ≠ 0),
         (interior (closure (Set.range fun n : ℕ ↦
           toUnitSphere (a n) (ha n)))).Nonempty ∧
           ∀ n : ℕ, IsInfinitelyDivisible
             (projLaw P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (Y ω) + v) (a n))] := by
  have hrep := tfae_isInfinitelyDivisible_affineLattice_repaired hY hlat hA v
  tfae_have 1 → 2 := (hrep.out 1 2).mp
  tfae_have 2 → 3 := (hrep.out 2 3).mp
  tfae_have 3 → 4 := (hrep.out 3 5).mp
  tfae_have 4 → 1 := (hrep.out 5 1).mp
  tfae_finish

private theorem linearIndependent_rat_toEuclideanCLM_map_ratCast
    {d : ℕ} {M : Matrix (Fin d) (Fin d) ℚ} (hM : IsUnit M)
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i)) :
    LinearIndependent ℚ
      (fun i : Fin d ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.map (Rat.cast : ℚ → ℝ)) a) i) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hsum : ∑ j : Fin d, (M.vecMul g j) • a j = 0 := by
    have h1 : (∑ j : Fin d, (M.vecMul g j) • a j) =
        ∑ i : Fin d, g i •
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.map (Rat.cast : ℚ → ℝ)) a) i := by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.vecMul, Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [h1]
  have hvec0 : M.vecMul g = 0 := funext (Fintype.linearIndependent_iff.mp ha (M.vecMul g) hsum)
  let u := hM.unit
  have hinv : M * (↑u⁻¹ : Matrix (Fin d) (Fin d) ℚ) = 1 := Units.mul_inv u
  have hg_eq : g = (↑u⁻¹ : Matrix (Fin d) (Fin d) ℚ).vecMul (M.vecMul g) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  rw [hg_eq, hvec0, Matrix.zero_vecMul, Pi.zero_apply]

/-- For an invertible rational matrix `Q : Matrix (Fin d) (Fin d) ℚ`, the real transpose action
`Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ))ᵀ` preserves and reflects
$\mathbb{Q}$-linear independence of the coordinates of `a : EuclideanSpace ℝ (Fin d)`. -/
theorem linearIndependent_rat_toEuclideanCLM_transpose_map_ratCast_iff {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : IsUnit Q) (a : EuclideanSpace ℝ (Fin d)) :
    LinearIndependent ℚ
        (fun i : Fin d ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ))ᵀ a) i) ↔
      LinearIndependent ℚ (fun i : Fin d ↦ a i) := by
  have hQt : IsUnit Qᵀ := isUnit_transpose_of_isUnit hQ
  have htr : (Q.map (Rat.cast : ℚ → ℝ))ᵀ = Qᵀ.map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rfl
  rw [htr]
  constructor
  · intro hli
    let u := hQt.unit
    have hu_inv : IsUnit (↑u⁻¹ : Matrix (Fin d) (Fin d) ℚ) := Units.isUnit u⁻¹
    have hback := linearIndependent_rat_toEuclideanCLM_map_ratCast hu_inv hli
    have hmul : ((↑u⁻¹ : Matrix (Fin d) (Fin d) ℚ).map (Rat.cast : ℚ → ℝ)) *
        (Qᵀ.map (Rat.cast : ℚ → ℝ)) = 1 := by
      have hq : (↑u⁻¹ : Matrix (Fin d) (Fin d) ℚ) * Qᵀ = 1 := Units.inv_mul u
      have hhom := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) hq
      rw [map_mul, map_one] at hhom
      exact hhom
    have hid_a : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((↑u⁻¹ : Matrix (Fin d) (Fin d) ℚ).map (Rat.cast : ℚ → ℝ))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Qᵀ.map (Rat.cast : ℚ → ℝ)) a) = a := by
      have hclm := congrArg (fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M a) hmul
      rw [map_mul, map_one] at hclm
      exact hclm
    rwa [hid_a] at hback
  · exact linearIndependent_rat_toEuclideanCLM_map_ratCast hQt

/-- **Rational-matrix 5-way Cramér–Wold characterization** (`d ≥ 1`): when
`A = Q.map (Rat.cast : ℚ → ℝ)` for an invertible rational matrix `Q : Matrix (Fin d) (Fin d) ℚ`,
all five Cramér–Wold conditions hold directly in terms of `a` (testing $\mathbb{Q}$-linear
independence directly on the coordinates of `a`). -/
theorem tfae_isInfinitelyDivisible_affineLattice_rat {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : AEMeasurable Y P)
    (hlat : (P.map Y).support ⊆ intLattice d)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : IsUnit Q) (v : EuclideanSpace ℝ (Fin d)) :
    List.TFAE
      [IsInfinitelyDivisible (P.map (fun ω ↦
         Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ)) (Y ω) + v)),
       ∀ a : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (projLaw P
         (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ)) (Y ω) + v) a),
       ∀ a ∈ natLattice d, IsInfinitelyDivisible (projLaw P
         (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ)) (Y ω) + v) a),
       (∀ z : EuclideanSpace ℝ (Fin d), charFun (P.map (fun ω ↦
           Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ)) (Y ω) + v)) z ≠ 0) ∧
         ∃ a : EuclideanSpace ℝ (Fin d), LinearIndependent ℚ (fun i : Fin d ↦ a i) ∧
           IsInfinitelyDivisible (projLaw P
             (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ)) (Y ω) + v) a),
       ∃ (a : ℕ → EuclideanSpace ℝ (Fin d)) (ha : ∀ n, a n ≠ 0),
         (interior (closure (Set.range fun n : ℕ ↦
           toUnitSphere (a n) (ha n)))).Nonempty ∧
           ∀ n : ℕ, IsInfinitelyDivisible (projLaw P
             (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q.map (Rat.cast : ℚ → ℝ)) (Y ω) + v)
             (a n))] := by
  have hA : IsUnit (Q.map (Rat.cast : ℚ → ℝ)) := hQ.map (RingHom.mapMatrix (Rat.castHom ℝ))
  have hrep := tfae_isInfinitelyDivisible_affineLattice_repaired hY hlat hA v
  simpa only [linearIndependent_rat_toEuclideanCLM_transpose_map_ratCast_iff hQ] using hrep

end AffineLattice

/-! ### 5. Domain-Authentic Separating Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section SeparatingWitnesses

/-- Non-degenerate compound Poisson distribution on `EuclideanSpace ℝ (Fin 2)` with unit jump
intensity at `natVec ![1, 2]`. -/
def poissonJumpFinTwo : Measure (EuclideanSpace ℝ (Fin 2)) :=
  compoundPoissonSemigroup (Measure.dirac (natVec ![1, 2])) 1

/-- Definitional equation for `poissonJumpFinTwo`. -/
theorem poissonJumpFinTwo_def :
    poissonJumpFinTwo = compoundPoissonSemigroup (Measure.dirac (natVec ![1, 2])) 1 := by
  rfl

/-- `poissonJumpFinTwo` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_poissonJumpFinTwo :
    IsProbabilityMeasure poissonJumpFinTwo := by
  rw [poissonJumpFinTwo_def]
  infer_instance

private theorem convolutionPower_dirac_natVec {d : ℕ} (k : Fin d → ℕ) (n : ℕ) :
    (Measure.dirac (natVec k)).convolutionPower n = Measure.dirac (natVec (n • k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, Measure.conv, Measure.dirac_prod_dirac,
      Measure.map_dirac, succ_nsmul, natVec_add]

private theorem poissonJumpFinTwo_apply_eq_tsum (s : Set (EuclideanSpace ℝ (Fin 2))) :
    poissonJumpFinTwo s =
      ∑' n : ℕ,
        ENNReal.ofReal (Real.exp (-1) / (Nat.factorial n : ℝ)) *
          (Measure.dirac (natVec (n • ![1, 2]))) s := by
  rw [poissonJumpFinTwo_def, compoundPoissonSemigroup_apply_eq_tsum]
  have hcond : ProbabilityTheory.cond (Measure.dirac (natVec ![1, 2])) Set.univ =
      Measure.dirac (natVec ![1, 2]) := by
    simp [ProbabilityTheory.cond]
  rw [hcond]
  refine tsum_congr fun n ↦ ?_
  rw [convolutionPower_dirac_natVec]
  simp

/-- `poissonJumpFinTwo` has topological support contained in `natLattice 2`. -/
theorem support_poissonJumpFinTwo_subset_natLattice :
    poissonJumpFinTwo.support ⊆ natLattice 2 := by
  rw [support_subset_natLattice_iff, poissonJumpFinTwo_apply_eq_tsum]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  rw [Measure.dirac_apply' _ measurableSet_natLattice.compl,
    Set.indicator_of_notMem (not_not.mpr (natVec_mem_natLattice _)), mul_zero]

/-- `poissonJumpFinTwo` has topological support contained in `intLattice 2`. -/
theorem support_poissonJumpFinTwo_subset_intLattice :
    poissonJumpFinTwo.support ⊆ intLattice 2 :=
  support_poissonJumpFinTwo_subset_natLattice.trans natLattice_subset_intLattice

/-- `poissonJumpFinTwo` assigns strictly positive mass (`e⁻¹`) to `{0}`. -/
theorem poissonJumpFinTwo_singleton_zero_ne_zero :
    poissonJumpFinTwo {0} ≠ 0 := by
  rw [poissonJumpFinTwo_apply_eq_tsum]
  set F : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.exp (-1) / (Nat.factorial n : ℝ)) *
      (Measure.dirac (natVec (n • ![1, 2]))) {0}
  have hpos : 0 < F 0 := by
    simp only [F, zero_nsmul, natVec_zero]
    simp [Real.exp_pos]
  exact (hpos.trans_le (le_tsum F 0)).ne'

/-- `poissonJumpFinTwo` assigns strictly positive mass (`e⁻¹`) to `{natVec ![1, 2]}`. -/
theorem poissonJumpFinTwo_singleton_jump_ne_zero :
    poissonJumpFinTwo {natVec ![1, 2]} ≠ 0 := by
  rw [poissonJumpFinTwo_apply_eq_tsum]
  set F : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.exp (-1) / (Nat.factorial n : ℝ)) *
      (Measure.dirac (natVec (n • ![1, 2]))) {natVec ![1, 2]}
  have hpos : 0 < F 1 := by simp [F, Real.exp_pos]
  exact (hpos.trans_le (le_tsum F 1)).ne'

/-- `poissonJumpFinTwo` is genuinely non-degenerate: it is not equal to any Dirac point mass. -/
theorem poissonJumpFinTwo_ne_dirac (x : EuclideanSpace ℝ (Fin 2)) :
    poissonJumpFinTwo ≠ Measure.dirac x := by
  intro heq
  have hx0 : 0 = x := by
    by_contra hne
    apply poissonJumpFinTwo_singleton_zero_ne_zero
    rw [heq, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))]
  have hxj : natVec ![1, 2] = x := by
    by_contra hne
    apply poissonJumpFinTwo_singleton_jump_ne_zero
    rw [heq, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))]
  have hne_jump : natVec ![(1 : ℕ), 2] ≠ 0 :=
    natVec_eq_zero_iff.not.mpr fun h ↦ by
      have h0 := congrArg (fun f : Fin 2 → ℕ ↦ f 0) h
      simp at h0
  exact hne_jump (hxj.trans hx0.symm)

/-- **Positive witness on `Fin 2`**: `poissonJumpFinTwo` is infinitely divisible (hence satisfies
all five equivalent conditions of `tfae_isInfinitelyDivisible_measure_intLattice`). -/
theorem isInfinitelyDivisible_poissonJumpFinTwo :
    IsInfinitelyDivisible poissonJumpFinTwo := by
  rw [poissonJumpFinTwo_def]
  exact isInfinitelyDivisible_compoundPoissonSemigroup _ 1

/-- **Negative witness on `Fin 2` for nonnegative integer projections**: although
`twoPointQuasiIDFinTwo` is supported in `intLattice 2` and has an everywhere nonzero characteristic
function, there exists a nonnegative integer lattice vector `k : Fin 2 → ℕ` whose projection
`twoPointQuasiIDFinTwo.map (fun x ↦ ⟪natVec k, x⟫_ℝ)` is not infinitely divisible. -/
theorem exists_natVec_not_isInfinitelyDivisible_twoPointQuasiIDFinTwo :
    ∃ k : Fin 2 → ℕ,
      ¬ IsInfinitelyDivisible (twoPointQuasiIDFinTwo.map (fun x ↦ ⟪natVec k, x⟫_ℝ)) := by
  by_contra hall
  push Not at hall
  exact not_isInfinitelyDivisible_twoPointQuasiIDFinTwo
    ((isInfinitelyDivisible_iff_forall_natVec_map_inner_of_intLattice
      support_twoPointQuasiIDFinTwo_subset_intLattice).mpr hall)

/-- **Negative witness on `Fin 2` for $\mathbb{Q}$-linearly independent projections**:
`twoPointQuasiIDFinTwo` has an everywhere nonzero characteristic function on
`EuclideanSpace ℝ (Fin 2)`, yet no direction `a` with $\mathbb{Q}$-linearly independent coordinates
has an infinitely divisible projection. -/
theorem not_exists_ratLinearIndependent_isInfinitelyDivisible_twoPointQuasiIDFinTwo :
    (∀ z : EuclideanSpace ℝ (Fin 2), charFun twoPointQuasiIDFinTwo z ≠ 0) ∧
      ¬ ∃ a : EuclideanSpace ℝ (Fin 2),
          LinearIndependent ℚ (fun i : Fin 2 ↦ a i) ∧
            IsInfinitelyDivisible (twoPointQuasiIDFinTwo.map (fun x ↦ ⟪a, x⟫_ℝ)) :=
  ⟨charFun_twoPointQuasiIDFinTwo_ne_zero, fun ha ↦
    not_isInfinitelyDivisible_twoPointQuasiIDFinTwo
      (isInfinitelyDivisible_of_charFun_ne_zero_of_ratLinearIndependent
        support_twoPointQuasiIDFinTwo_subset_intLattice
        charFun_twoPointQuasiIDFinTwo_ne_zero ha)⟩

end SeparatingWitnesses

end Papers.arxiv_2011_08530

end
