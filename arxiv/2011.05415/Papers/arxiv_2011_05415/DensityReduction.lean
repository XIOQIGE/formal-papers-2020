module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, "A note on $p$-adic denseness
   of quotients of values of quadratic forms", arXiv:2011.05415,
   https://arxiv.org/abs/2011.05415. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2011_05415.Defs
public import TauCeti.FieldTheory.SquareClassGroup.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.NhdsWithin
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.NumberTheory.Padics.Basic

/-!
# Topological Density Reductions and Square-Class Decompositions (`arXiv:2011.05415`)

Formalization of the topological density reductions, scaling invariance of $p$-adic ratio sets,
the isotropic case, and the square-class decomposition of value and ratio sets from Section 2 of
Piotr Miska, *A note on $p$-adic denseness of quotients of values of quadratic forms*
(`arXiv:2011.05415`), under standard Lean axioms.

## Main declarations

* `continuous_quadraticForm_padic`: every quadratic form on `Fin n → ℚ_[p]` is continuous in the
  product $p$-adic topology.
* `range_intCast_eq_range_mapFinRingHom`, `image_natCast_eq_range_mapFinRingHom`: identification
  of the cast integer and natural-number value sets of an integral quadratic form with the
  corresponding subsets of values of its base change to `ℚ_[p]`.
* `dense_ratioSet_nat_iff_padicInt`, `dense_ratioSet_int_iff_padicInt`,
  `dense_ratioSet_nat_iff_int`, `dense_ratioSet_tfae`: equivalence of $p$-adic denseness for
  $R(Q(\mathbb{N}^n))$, $R(Q(\mathbb{Z}^n))$, and $R(Q(\mathbb{Z}_p^n))$.
* `ratioSet_padic_eq_ratioSet_padicInt`: equality $R(Q(\mathbb{Q}_p^n)) = R(Q(\mathbb{Z}_p^n))$
  obtained by clearing denominators with powers of $p$.
* `ratioSet_padicInt_eq_univ_of_isotropic`, `dense_ratioSet_int_of_isotropic`: for any
  nondegenerate isotropic quadratic form over `ℚ_[p]`, $R(Q(\mathbb{Z}_p^n)) = \mathbb{Q}_p$ and
  $R(Q(\mathbb{Z}^n))$ is dense in `ℚ_[p]`.
* `squareClassCoset`, `squareClassCoset_def`, `mem_squareClassCoset`,
  `squareClassCoset_squareClass_eq`, `squareClassCoset_nonempty`, `isOpen_squareClassCoset`:
  cosets of $(\mathbb{Q}_p^\times)^2$ in $\mathbb{Q}_p^\times \subset \mathbb{Q}_p$ as nonempty
  open subsets of `ℚ_[p]`.
* `mul_sq_mem_range`, `mul_sq_mem_ratioSet_range`, `range_diff_zero_eq_biUnion_squareClassCoset`,
  `ratioSet_range_diff_zero_eq_biUnion_squareClassCoset`,
  `dense_ratioSet_int_iff_ratioSet_padic_eq_univ`,
  `ratioSet_padic_eq_univ_iff_forall_squareClass`: closure under multiplication by nonzero
  squares, decomposition of $Q(\mathbb{Q}_p^n) \setminus \{0\}$ and
  $R(Q(\mathbb{Q}_p^n)) \setminus \{0\}$ into quadratic classes, and equivalence between denseness
  of $R(Q(\mathbb{Z}^n))$ and $R(Q(\mathbb{Q}_p^n)) = \mathbb{Q}_p$.

## Source correspondence

* Section 2 (`main.tex`, lines 81–131):
  * Lemma 1 (, lines 85–96): `dense_ratioSet_nat_iff_padicInt`,
    `dense_ratioSet_int_iff_padicInt`, `dense_ratioSet_nat_iff_int`, `dense_ratioSet_tfae`.
  * Lemma 2 (, lines 98–105): `ratioSet_padic_eq_ratioSet_padicInt`.
  * Corollary 1 (, lines 109–115): `ratioSet_padicInt_eq_univ_of_isotropic`,
    `dense_ratioSet_int_of_isotropic`.
  * Lemma 3 (, lines 119–131): `mul_sq_mem_range`, `mul_sq_mem_ratioSet_range`,
    `range_diff_zero_eq_biUnion_squareClassCoset`,
    `ratioSet_range_diff_zero_eq_biUnion_squareClassCoset`,
    `dense_ratioSet_int_iff_ratioSet_padic_eq_univ`,
    `ratioSet_padic_eq_univ_iff_forall_squareClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_05415

/-! ### Continuity and integer-form bridges -/

section ContinuityAndBridges

/-- Every quadratic form on `Fin n → ℚ_[p]` is continuous in the product `p`-adic topology. -/
theorem continuous_quadraticForm_padic {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) : Continuous Q := by
  have hQ : (Q : (Fin n → ℚ_[p]) → ℚ_[p]) = fun x ↦
      ∑ i : Fin n, Q (Pi.single i 1) * x i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) * (x i * x j) :=
    funext (fin_apply_eq_sum Q)
  rw [hQ]
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact continuous_const.mul ((continuous_apply i).pow 2)
  · refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    refine continuous_finsetSum (Finset.Ioi i) fun j _ ↦ ?_
    exact continuous_const.mul ((continuous_apply i).mul (continuous_apply j))

/-- The image of the integer values of an integral quadratic form `Q` under `ℤ → ℚ_[p]` coincides
with the values of its `ℚ_[p]` base change on integer vectors. -/
theorem range_intCast_eq_range_mapFinRingHom {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    (Int.cast : ℤ → ℚ_[p]) '' Set.range Q =
      Set.range (fun x : Fin n → ℤ ↦
        mapFinRingHom (Int.castRingHom ℚ_[p]) Q (fun i ↦ (x i : ℚ_[p]))) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simpa [Function.comp_def] using mapFinRingHom_comp_map (Int.castRingHom ℚ_[p]) Q x
  · rintro ⟨x, rfl⟩
    refine ⟨Q x, ⟨x, rfl⟩, ?_⟩
    simpa [Function.comp_def] using (mapFinRingHom_comp_map (Int.castRingHom ℚ_[p]) Q x).symm

/-- The image of the values of an integral quadratic form `Q` on `ℕ^n` under `ℤ → ℚ_[p]` coincides
with the values of its `ℚ_[p]` base change on natural-number vectors. -/
theorem image_natCast_eq_range_mapFinRingHom {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    (Int.cast : ℤ → ℚ_[p]) '' (Q '' Set.range (fun x : Fin n → ℕ ↦ fun i ↦ (x i : ℤ))) =
      Set.range (fun x : Fin n → ℕ ↦
        mapFinRingHom (Int.castRingHom ℚ_[p]) Q (fun i ↦ (x i : ℚ_[p]))) := by
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simpa [Function.comp_def] using
      mapFinRingHom_comp_map (Int.castRingHom ℚ_[p]) Q (fun i ↦ (x i : ℤ))
  · rintro ⟨x, rfl⟩
    refine ⟨Q (fun i ↦ (x i : ℤ)), ⟨fun i ↦ (x i : ℤ), ⟨x, rfl⟩, rfl⟩, ?_⟩
    simpa [Function.comp_def] using
      (mapFinRingHom_comp_map (Int.castRingHom ℚ_[p]) Q (fun i ↦ (x i : ℤ))).symm

end ContinuityAndBridges

/-! ### Denseness equivalence across `ℕ^n`, `ℤ^n`, and `ℤ_p^n` -/

section DensityEquivalence

private lemma continuous_pi_padicInt_coe {p : ℕ} [Fact p.Prime] {n : ℕ} :
    Continuous (fun x : Fin n → ℤ_[p] ↦ fun i ↦ (x i : ℚ_[p])) :=
  continuous_pi fun i ↦
    (PadicInt.isEmbedding_coe_ringHom (p := p)).continuous.comp (continuous_apply i)

private lemma denseRange_pi_natCast_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ} :
    DenseRange (fun x : Fin n → ℕ ↦ fun i ↦ (x i : ℤ_[p])) :=
  DenseRange.piMap (ι := Fin n) (f := fun _ ↦ (Nat.cast : ℕ → ℤ_[p]))
    (fun _ ↦ PadicInt.denseRange_natCast)

private lemma range_nat_subset_range_int {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ_[p]))) ⊆
      Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨fun i ↦ (x i : ℤ), by simp⟩

private lemma range_int_subset_range_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))) ⊆
      Set.range (fun x : Fin n → ℤ_[p] ↦ Q (fun i ↦ (x i : ℚ_[p]))) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨fun i ↦ (x i : ℤ_[p]), by simp⟩

private lemma ratioSet_padicInt_subset_closure_nat {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    ratioSet (Set.range (fun x : Fin n → ℤ_[p] ↦ Q (fun i ↦ (x i : ℚ_[p])))) ⊆
      closure (ratioSet (Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) := by
  rintro z hz
  rcases mem_ratioSet.mp hz with ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hy0, rfl⟩
  rw [mem_closure_iff]
  intro U hU hzU
  let evalQ : (Fin n → ℤ_[p]) → ℚ_[p] := fun u ↦ Q (fun i ↦ (u i : ℚ_[p]))
  have hevalQ : Continuous evalQ :=
    (continuous_quadraticForm_padic Q).comp continuous_pi_padicInt_coe
  let quotQ : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p]) → ℚ_[p] :=
    fun uv ↦ evalQ uv.1 / evalQ uv.2
  have hquot_cont : ContinuousAt quotQ (x, y) :=
    (hevalQ.comp continuous_fst).continuousAt.div
      (hevalQ.comp continuous_snd).continuousAt hy0
  have hU_nhds : quotQ ⁻¹' U ∈ nhds (x, y) :=
    hquot_cont.preimage_mem_nhds (hU.mem_nhds hzU)
  let V : Set ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) := {uv | evalQ uv.2 ≠ 0}
  have hV_nhds : V ∈ nhds (x, y) :=
    (isOpen_ne.preimage (hevalQ.comp continuous_snd)).mem_nhds hy0
  have hdense_prod : DenseRange (Prod.map
      (fun u : Fin n → ℕ ↦ fun i ↦ (u i : ℤ_[p]))
      (fun v : Fin n → ℕ ↦ fun i ↦ (v i : ℤ_[p]))) :=
    denseRange_pi_natCast_padicInt.prodMap denseRange_pi_natCast_padicInt
  obtain ⟨_, huv, ⟨u, v⟩, rfl⟩ :=
    mem_closure_iff_nhds.mp (hdense_prod (x, y)) _ (Filter.inter_mem hU_nhds hV_nhds)
  have hu_eq : evalQ (fun i ↦ (u i : ℤ_[p])) = Q (fun i ↦ (u i : ℚ_[p])) := by simp [evalQ]
  have hv_eq : evalQ (fun i ↦ (v i : ℤ_[p])) = Q (fun i ↦ (v i : ℚ_[p])) := by simp [evalQ]
  have huv_U : Q (fun i ↦ (u i : ℚ_[p])) / Q (fun i ↦ (v i : ℚ_[p])) ∈ U := by
    simpa [quotQ, hu_eq, hv_eq] using huv.1
  have huv_ne : Q (fun i ↦ (v i : ℚ_[p])) ≠ 0 := by
    simpa [V, hv_eq] using huv.2
  exact ⟨Q (fun i ↦ (u i : ℚ_[p])) / Q (fun i ↦ (v i : ℚ_[p])), huv_U,
    div_mem_ratioSet ⟨u, rfl⟩ ⟨v, rfl⟩ huv_ne⟩

/-- Denseness of the ratio set of values of `Q` on `ℕ^n` is equivalent to denseness of the ratio
set of its values on `ℤ_[p]^n`. -/
theorem dense_ratioSet_nat_iff_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    Dense (ratioSet (Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔
      Dense (ratioSet (Set.range (fun x : Fin n → ℤ_[p] ↦ Q (fun i ↦ (x i : ℚ_[p]))))) := by
  constructor
  · intro h
    exact h.mono (ratioSet_mono
      ((range_nat_subset_range_int Q).trans (range_int_subset_range_padicInt Q)))
  · intro h
    rw [dense_iff_closure_eq] at h ⊢
    apply Set.eq_univ_of_univ_subset
    rw [← h]
    exact closure_minimal (ratioSet_padicInt_subset_closure_nat Q) isClosed_closure

/-- Denseness of the ratio set of values of `Q` on `ℤ^n` is equivalent to denseness of the ratio
set of its values on `ℤ_[p]^n`. -/
theorem dense_ratioSet_int_iff_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    Dense (ratioSet (Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔
      Dense (ratioSet (Set.range (fun x : Fin n → ℤ_[p] ↦ Q (fun i ↦ (x i : ℚ_[p]))))) := by
  constructor
  · intro h
    exact h.mono (ratioSet_mono (range_int_subset_range_padicInt Q))
  · intro h
    exact ((dense_ratioSet_nat_iff_padicInt Q).mpr h).mono
      (ratioSet_mono (range_nat_subset_range_int Q))

/-- Denseness of the ratio set of values of `Q` on `ℕ^n` is equivalent to denseness of the ratio
set of its values on `ℤ^n`. -/
theorem dense_ratioSet_nat_iff_int {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    Dense (ratioSet (Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔
      Dense (ratioSet (Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) :=
  (dense_ratioSet_nat_iff_padicInt Q).trans (dense_ratioSet_int_iff_padicInt Q).symm

/-- Denseness in `ℚ_[p]` of the ratio sets of values of `Q` on `ℕ^n`, `ℤ^n`, and `ℤ_[p]^n` are
pairwise equivalent. -/
theorem dense_ratioSet_tfae {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    List.TFAE
      [Dense (ratioSet (Set.range (fun x : Fin n → ℕ ↦ Q (fun i ↦ (x i : ℚ_[p]))))),
       Dense (ratioSet (Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))),
       Dense (ratioSet (Set.range (fun x : Fin n → ℤ_[p] ↦ Q (fun i ↦ (x i : ℚ_[p])))))] := by
  tfae_have 1 ↔ 2 := dense_ratioSet_nat_iff_int Q
  tfae_have 2 ↔ 3 := dense_ratioSet_int_iff_padicInt Q
  tfae_finish

end DensityEquivalence

/-! ### Scaling invariance of `p`-adic ratio sets -/

section ScalingInvariance

private lemma exists_pow_prime_mul_norm_le_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    (x y : Fin n → ℚ_[p]) :
    ∃ k : ℕ, ∀ i : Fin n,
      ‖(p : ℚ_[p]) ^ k * x i‖ ≤ 1 ∧ ‖(p : ℚ_[p]) ^ k * y i‖ ≤ 1 := by
  let B : ℝ := ∑ i : Fin n, (‖x i‖ + ‖y i‖)
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hk_lt_pow : (k : ℝ) < ((p ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hB_le : B ≤ (p : ℝ) ^ k := (hk.trans (by simpa using hk_lt_pow)).le
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) k
  have hscale : ∀ z : ℚ_[p], ‖z‖ ≤ B → ‖(p : ℚ_[p]) ^ k * z‖ ≤ 1 := by
    intro z hz
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    calc
      ((p : ℝ) ^ k)⁻¹ * ‖z‖ ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ k := by
        gcongr
        exact hz.trans hB_le
      _ = 1 := inv_mul_cancel₀ hp_pos.ne'
  refine ⟨k, fun i ↦ ?_⟩
  have hsum : ‖x i‖ + ‖y i‖ ≤ B :=
    Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.mem_univ i)
  exact ⟨hscale (x i) ((le_add_of_nonneg_right (norm_nonneg _)).trans hsum),
    hscale (y i) ((le_add_of_nonneg_left (norm_nonneg _)).trans hsum)⟩

/-- The ratio set of values of `Q` on `ℚ_[p]^n` equals the ratio set of its values on
`ℤ_[p]^n`. -/
theorem ratioSet_padic_eq_ratioSet_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    ratioSet (Set.range Q) =
      ratioSet (Set.range (fun x : Fin n → ℤ_[p] ↦ Q (fun i ↦ (x i : ℚ_[p])))) := by
  apply Set.Subset.antisymm
  · rintro z hz
    rcases mem_ratioSet.mp hz with ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hy0, rfl⟩
    obtain ⟨k, hk⟩ := exists_pow_prime_mul_norm_le_one x y
    have hball_mem : ∀ w : ℚ_[p], ‖w‖ ≤ 1 → ∃ u : ℤ_[p], (u : ℚ_[p]) = w := fun w hw ↦
      PadicInt.closedBall_subset_range_coe_ringHom (by simpa [dist_zero_right] using hw)
    choose x' hx' using fun i ↦ hball_mem _ (hk i).1
    choose y' hy' using fun i ↦ hball_mem _ (hk i).2
    have hx_vec : (fun i ↦ (x' i : ℚ_[p])) = ((p : ℚ_[p]) ^ k) • x := funext hx'
    have hy_vec : (fun i ↦ (y' i : ℚ_[p])) = ((p : ℚ_[p]) ^ k) • y := funext hy'
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hc_ne : ((p : ℚ_[p]) ^ k) * ((p : ℚ_[p]) ^ k) ≠ 0 :=
      mul_ne_zero (pow_ne_zero k hp_ne) (pow_ne_zero k hp_ne)
    have hQx' : Q (fun i ↦ (x' i : ℚ_[p])) = (((p : ℚ_[p]) ^ k) * ((p : ℚ_[p]) ^ k)) * Q x := by
      rw [hx_vec, Q.map_smul, smul_eq_mul]
    have hQy' : Q (fun i ↦ (y' i : ℚ_[p])) = (((p : ℚ_[p]) ^ k) * ((p : ℚ_[p]) ^ k)) * Q y := by
      rw [hy_vec, Q.map_smul, smul_eq_mul]
    have hQy'_ne : Q (fun i ↦ (y' i : ℚ_[p])) ≠ 0 := hQy' ▸ mul_ne_zero hc_ne hy0
    have hdiv : Q x / Q y = Q (fun i ↦ (x' i : ℚ_[p])) / Q (fun i ↦ (y' i : ℚ_[p])) := by
      rw [hQx', hQy', mul_div_mul_left _ _ hc_ne]
    rw [hdiv]
    exact div_mem_ratioSet ⟨x', rfl⟩ ⟨y', rfl⟩ hQy'_ne
  · refine ratioSet_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨fun i ↦ (x i : ℚ_[p]), rfl⟩

end ScalingInvariance

/-! ### The isotropic case -/

section IsotropicCase

/-- If `Q` is a nondegenerate isotropic quadratic form over `ℚ_[p]`, then the ratio set of its
values on `ℤ_[p]^n` is all of `ℚ_[p]`. -/
theorem ratioSet_padicInt_eq_univ_of_isotropic {p : ℕ} [Fact p.Prime] {n : ℕ}
    {Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])} (hQ : Q.Nondegenerate) (hiso : ¬ Q.Anisotropic) :
    ratioSet (Set.range (fun x : Fin n → ℤ_[p] ↦ Q (fun i ↦ (x i : ℚ_[p])))) = Set.univ := by
  have hrange : Set.range Q = Set.univ := by
    ext a
    simp only [Set.mem_univ, iff_true]
    exact (QuadraticMap.represents_iff Q a).mp
      (QuadraticMap.represents_of_nondegenerate_of_not_anisotropic Q hQ hiso a)
  rw [← ratioSet_padic_eq_ratioSet_padicInt Q, hrange]
  exact Set.eq_univ_of_univ_subset (subset_ratioSet_of_one_mem (Set.mem_univ (1 : ℚ_[p])))

/-- If `Q` is a nondegenerate isotropic quadratic form over `ℚ_[p]`, then the ratio set of its
values on `ℤ^n` is dense in `ℚ_[p]`. -/
theorem dense_ratioSet_int_of_isotropic {p : ℕ} [Fact p.Prime] {n : ℕ}
    {Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])} (hQ : Q.Nondegenerate) (hiso : ¬ Q.Anisotropic) :
    Dense (ratioSet (Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) := by
  rw [dense_ratioSet_int_iff_padicInt Q, ratioSet_padicInt_eq_univ_of_isotropic hQ hiso]
  exact dense_univ

end IsotropicCase

/-! ### Quadratic classes as open subsets of `ℚ_[p]` -/

section SquareClassCosets

/-- The coset in `ℚ_[p]` corresponding to a square class `c : TauCeti.SquareClassGroup ℚ_[p]`,
consisting of all nonzero `x : ℚ_[p]` whose class in `ℚ_[p]ˣ / (ℚ_[p]ˣ)²` equals `c`. -/
def squareClassCoset (p : ℕ) [Fact p.Prime] (c : TauCeti.SquareClassGroup ℚ_[p]) : Set ℚ_[p] :=
  {x : ℚ_[p] | ∃ (hx : x ≠ 0), TauCeti.squareClass (Units.mk0 x hx) = c}

/-- Definitional expansion of `squareClassCoset`. -/
theorem squareClassCoset_def (p : ℕ) [Fact p.Prime] (c : TauCeti.SquareClassGroup ℚ_[p]) :
    squareClassCoset p c =
      {x : ℚ_[p] | ∃ (hx : x ≠ 0), TauCeti.squareClass (Units.mk0 x hx) = c} := by
  rfl

/-- Membership characterization for `squareClassCoset`. -/
@[simp, grind =]
theorem mem_squareClassCoset {p : ℕ} [Fact p.Prime] {c : TauCeti.SquareClassGroup ℚ_[p]}
    {x : ℚ_[p]} :
    x ∈ squareClassCoset p c ↔ ∃ (hx : x ≠ 0), TauCeti.squareClass (Units.mk0 x hx) = c := by
  rfl

/-- The coset of the square class of a unit `a : ℚ_[p]ˣ` consists of all products `a * b ^ 2`
with `b : ℚ_[p]ˣ`. -/
theorem squareClassCoset_squareClass_eq {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) :
    squareClassCoset p (TauCeti.squareClass a) =
      {x : ℚ_[p] | ∃ b : ℚ_[p]ˣ, x = (a : ℚ_[p]) * (b : ℚ_[p]) ^ 2} := by
  ext x
  rw [mem_squareClassCoset]
  constructor
  · rintro ⟨hx, hsq⟩
    rw [TauCeti.squareClass_eq_iff_isSquare_mul] at hsq
    rcases hsq with ⟨r, hr⟩
    refine ⟨r * a⁻¹, ?_⟩
    have hu : Units.mk0 x hx = a * (r * a⁻¹) ^ 2 := by
      calc
        Units.mk0 x hx = (Units.mk0 x hx * a) * a⁻¹ := by rw [mul_inv_cancel_right]
        _ = (r * r) * a⁻¹ := by rw [hr]
        _ = (a * a⁻¹) * (r * r * a⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = a * (r * a⁻¹) ^ 2 := by
          rw [mul_pow, inv_pow, sq, sq]
          ac_rfl
    simpa using congrArg Units.val hu
  · rintro ⟨b, rfl⟩
    have hx : (a : ℚ_[p]) * (b : ℚ_[p]) ^ 2 ≠ 0 :=
      mul_ne_zero a.ne_zero (pow_ne_zero 2 b.ne_zero)
    refine ⟨hx, ?_⟩
    have hmk : Units.mk0 ((a : ℚ_[p]) * (b : ℚ_[p]) ^ 2) hx = a * b ^ 2 := by
      ext
      simp
    rw [hmk, TauCeti.squareClass_eq_iff_isSquare_mul]
    exact ⟨a * b, by rw [sq]; ac_rfl⟩

/-- Every square-class coset in `ℚ_[p]` is nonempty. -/
theorem squareClassCoset_nonempty (p : ℕ) [Fact p.Prime] (c : TauCeti.SquareClassGroup ℚ_[p]) :
    (squareClassCoset p c).Nonempty := by
  let a : ℚ_[p]ˣ := Additive.toMul (Quotient.out c)
  refine ⟨(a : ℚ_[p]), a.ne_zero, ?_⟩
  rw [Units.mk0_val]
  exact TauCeti.squareClass_toMul_out c

/-- Every square-class coset in `ℚ_[p]` is an open subset of `ℚ_[p]`. -/
theorem isOpen_squareClassCoset (p : ℕ) [Fact p.Prime] (c : TauCeti.SquareClassGroup ℚ_[p]) :
    IsOpen (squareClassCoset p c) := by
  let a : ℚ_[p]ˣ := Additive.toMul (Quotient.out c)
  have hc : TauCeti.squareClass a = c := TauCeti.squareClass_toMul_out c
  rw [← hc, squareClassCoset_squareClass_eq a]
  let H : Set ℚ_[p]ˣ := ((powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range : Subgroup ℚ_[p]ˣ)
  have h2 : ((2 : ℕ) : ℚ_[p]) ≠ 0 := by norm_num
  have hsq_open : IsOpen H := TauCeti.isOpen_range_powMonoidHom h2
  have hval_open : IsOpen ((Units.val : ℚ_[p]ˣ → ℚ_[p]) '' H) :=
    (Units.isOpenEmbedding_val (R := ℚ_[p])).isOpenMap _ hsq_open
  have hmul_open :
      IsOpen ((Homeomorph.mulLeft₀ (a : ℚ_[p]) a.ne_zero) ''
        ((Units.val : ℚ_[p]ˣ → ℚ_[p]) '' H)) :=
    (Homeomorph.mulLeft₀ (a : ℚ_[p]) a.ne_zero).isOpenMap _ hval_open
  convert hmul_open using 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨(b ^ 2 : ℚ_[p]ˣ), ⟨b ^ 2, ⟨b, rfl⟩, rfl⟩, by simp [Homeomorph.coe_mulLeft₀]⟩
  · rintro ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩
    exact ⟨b, by simp [Homeomorph.coe_mulLeft₀, powMonoidHom_apply]⟩

end SquareClassCosets

/-! ### Square-class decomposition and density-to-surjectivity equivalence -/

section SquareClassDecomposition

/-- The value set of a quadratic form over `ℚ_[p]` is closed under multiplication by nonzero
squares. -/
theorem mul_sq_mem_range {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) {a : ℚ_[p]} (ha : a ∈ Set.range Q) (b : ℚ_[p]ˣ) :
    a * (b : ℚ_[p]) ^ 2 ∈ Set.range Q := by
  rcases ha with ⟨x, rfl⟩
  refine ⟨(b : ℚ_[p]) • x, ?_⟩
  rw [Q.map_smul, smul_eq_mul, sq]
  ring

/-- The ratio set of values of a quadratic form over `ℚ_[p]` is closed under multiplication by
nonzero squares. -/
theorem mul_sq_mem_ratioSet_range {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) {a : ℚ_[p]} (ha : a ∈ ratioSet (Set.range Q))
    (b : ℚ_[p]ˣ) :
    a * (b : ℚ_[p]) ^ 2 ∈ ratioSet (Set.range Q) :=
  mul_right_mem_ratioSet_of_forall_mul (fun _ hx ↦ mul_sq_mem_range Q hx b) ha

private lemma diff_zero_eq_biUnion_squareClassCoset_of_mul_sq {p : ℕ} [Fact p.Prime]
    {S : Set ℚ_[p]} (hS : ∀ a ∈ S, ∀ b : ℚ_[p]ˣ, a * (b : ℚ_[p]) ^ 2 ∈ S) :
    S \ {0} =
      ⋃ c ∈ {c : TauCeti.SquareClassGroup ℚ_[p] |
          ∃ a : ℚ_[p]ˣ, TauCeti.squareClass a = c ∧ (a : ℚ_[p]) ∈ S},
        squareClassCoset p c := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨hxS, hx0⟩
    refine ⟨TauCeti.squareClass (Units.mk0 x hx0),
      ⟨Units.mk0 x hx0, rfl, by simpa using hxS⟩, ?_⟩
    rw [mem_squareClassCoset]
    exact ⟨hx0, rfl⟩
  · rintro ⟨c, ⟨a, rfl, haS⟩, hxc⟩
    rw [squareClassCoset_squareClass_eq a] at hxc
    rcases hxc with ⟨b, rfl⟩
    exact ⟨hS (a : ℚ_[p]) haS b, mul_ne_zero a.ne_zero (pow_ne_zero 2 b.ne_zero)⟩

/-- The nonzero value set `Q(ℚ_[p]^n) \ {0}` is the union of the square-class cosets represented
by nonzero values of `Q`. -/
theorem range_diff_zero_eq_biUnion_squareClassCoset {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    Set.range Q \ {0} =
      ⋃ c ∈ {c : TauCeti.SquareClassGroup ℚ_[p] |
          ∃ a : ℚ_[p]ˣ, TauCeti.squareClass a = c ∧ (a : ℚ_[p]) ∈ Set.range Q},
        squareClassCoset p c :=
  diff_zero_eq_biUnion_squareClassCoset_of_mul_sq (fun _ ha b ↦ mul_sq_mem_range Q ha b)

/-- The nonzero ratio set `R(Q(ℚ_[p]^n)) \ {0}` is the union of the square-class cosets
represented by nonzero elements of `R(Q(ℚ_[p]^n))`. -/
theorem ratioSet_range_diff_zero_eq_biUnion_squareClassCoset {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    ratioSet (Set.range Q) \ {0} =
      ⋃ c ∈ {c : TauCeti.SquareClassGroup ℚ_[p] |
          ∃ a : ℚ_[p]ˣ, TauCeti.squareClass a = c ∧ (a : ℚ_[p]) ∈ ratioSet (Set.range Q)},
        squareClassCoset p c :=
  diff_zero_eq_biUnion_squareClassCoset_of_mul_sq (fun _ ha b ↦ mul_sq_mem_ratioSet_range Q ha b)

/-- The `p`-adic ratio set `R(Q(ℚ_[p]^n))` equals all of `ℚ_[p]` if and only if it contains every
square-class coset of `ℚ_[p]`. -/
theorem ratioSet_padic_eq_univ_iff_forall_squareClass {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    ratioSet (Set.range Q) = Set.univ ↔
      ∀ c : TauCeti.SquareClassGroup ℚ_[p], squareClassCoset p c ⊆ ratioSet (Set.range Q) := by
  constructor
  · intro h c
    rw [h]
    exact Set.subset_univ _
  · intro h
    ext x
    simp only [Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx
      rw [zero_mem_ratioSet_iff]
      refine ⟨⟨0, map_zero Q⟩, ?_⟩
      obtain ⟨y, hy⟩ := squareClassCoset_nonempty p 0
      have hy_ratio : y ∈ ratioSet (Set.range Q) := h 0 hy
      rcases mem_ratioSet.mp hy_ratio with ⟨_, _, b, hb, hb0, _⟩
      exact ⟨b, hb, hb0⟩
    · refine h (TauCeti.squareClass (Units.mk0 x hx)) ?_
      rw [mem_squareClassCoset]
      exact ⟨hx, rfl⟩

/-- The ratio set of values of `Q` on `ℤ^n` is dense in `ℚ_[p]` if and only if the ratio set of
its values on `ℚ_[p]^n` is all of `ℚ_[p]`. -/
theorem dense_ratioSet_int_iff_ratioSet_padic_eq_univ {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    Dense (ratioSet (Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))))) ↔
      ratioSet (Set.range Q) = Set.univ := by
  constructor
  · intro hdense
    rw [ratioSet_padic_eq_univ_iff_forall_squareClass Q]
    intro c
    obtain ⟨y, hy_c, hy_int⟩ :=
      hdense.inter_open_nonempty (squareClassCoset p c) (isOpen_squareClassCoset p c)
        (squareClassCoset_nonempty p c)
    have hy_padic : y ∈ ratioSet (Set.range Q) := by
      have hsub : Set.range (fun x : Fin n → ℤ ↦ Q (fun i ↦ (x i : ℚ_[p]))) ⊆ Set.range Q := by
        rintro _ ⟨x, rfl⟩
        exact ⟨fun i ↦ (x i : ℚ_[p]), rfl⟩
      exact ratioSet_mono hsub hy_int
    rcases mem_squareClassCoset.mp hy_c with ⟨hy0, hc⟩
    rw [← hc, squareClassCoset_squareClass_eq (Units.mk0 y hy0)]
    rintro x ⟨b, rfl⟩
    simpa using mul_sq_mem_ratioSet_range Q hy_padic b
  · intro huniv
    rw [dense_ratioSet_int_iff_padicInt Q, ← ratioSet_padic_eq_ratioSet_padicInt Q, huniv]
    exact dense_univ

end SquareClassDecomposition

end Papers.arxiv_2011_05415
