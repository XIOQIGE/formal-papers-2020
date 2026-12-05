module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.EdgeOrbits
public import Papers.arxiv_2008_10097.OrbitBackbone

import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.ConditionalProbability

/-!
# Sparse Erdős–Rényi Pseudoforest Conditioning and Conditioned Second Moment

This module formalizes Section 5 (`lmm:cond_high_prob_sparse_ER`, `eq:Hk`, and
`eq:beforedecompose`) of *Testing Correlation of Unlabeled Random Graphs*
(Wu, Xu, Yu, `arXiv:2008.10097v4`):

1. **Sparse pseudoforest conditioning (`sparsePseudoforestEvent`, `lmm:cond_high_prob_sparse_ER`)**:
   Under `erPlantedJointMeasure V p s`, the intersection graph `A ∧ B^π` has exact distribution
   `SimpleGraph.binomialRandom V (p * s ^ 2)`. When `n * p * s ^ 2 ≤ 1 - ω(n ^ (-1/3))`,
   `P((A, B, π) ∈ ℰ) ≥ 1 - 2 / ((1 - n * p * s ^ 2) ^ 3 * n) → 1`. We also exhibit the concrete
   counterexample (`p n = 50 / n`, `s n = 1 / 10` for `n ≥ 100`) refuting the stronger
   `1 - o(1 / n ^ 3)` error rate claimed in `arXiv:2008.10097v4`.
2. **Conditioned second moment and short-orbit subgraph reduction (`eq:beforedecompose`, `eq:Hk`)**:
   Explicit Radon–Nikodym derivative of `(erPlantedJointMeasure[|ℰ]).map Prod.fst` w.r.t.
   `erNullMeasure`, and reduction of its second moment to
   `∫ σ, ∫ q, (∏ O, X_O) * 1_{H_k.HasPseudoforestDensity} ∂Q ∂uniformMeasure V`.

## Main declarations

- `intersectionSimpleGraph`, `sparsePseudoforestEvent`, `map_intersection_erPlantedJointMeasure`,
  `erPlantedJointMeasure_real_sparsePseudoforestEvent_eq`,
  `erPlantedJointMeasure_real_compl_sparsePseudoforestEvent_le`,
  `one_sub_le_erPlantedJointMeasure_real_sparsePseudoforestEvent`,
  `tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one`,
  `exists_sparse_er_params_not_littleO_inv_cube`.
- `erCompleteOrbitEvent`, `erShortCompleteOrbits`, `erShortCompleteOrbitsId`,
  `erShortOrbitGraph`, `erShortOrbitGraphId`, `orbitUnionGraph_injOn_short`,
  `erCondSecondMoment_le_pseudoforest`.

## Source correspondence

Source file: `main.tex`:
-  (lines 4674–4683): `sparsePseudoforestEvent`,
  `one_sub_le_erPlantedJointMeasure_real_sparsePseudoforestEvent`,
  `tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one`,
  `exists_sparse_er_params_not_littleO_inv_cube`.
- ,  (lines 4771–4823): `erShortCompleteOrbits`,
  `erShortOrbitGraph`, `erCondSecondMoment_le_pseudoforest`.

## Formalization notes

- In `main.tex` line 4682 (`arXiv:2008.10097v4`), Lemma
  `lmm:cond_high_prob_sparse_ER` states that if `n * p * s ^ 2 ≤ 1 - ω(n ^ (-1/3))` then
  `P((A, B, π) ∈ ℰ) = 1 - o(1 / n ^ 3)` (citing Frieze–Karoński Lemma 2.10). In fact, Frieze–
  Karoński Lemma 2.10 yields `1 - O(1 / ((1 - n * p * s ^ 2) ^ 3 * n)) = 1 - o(1)` (formalized in
  `one_sub_le_erPlantedJointMeasure_real_sparsePseudoforestEvent` and
  `tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one`), and `1 - o(1 / n ^ 3)` is
  false in general under `n * p * s ^ 2 ≤ 1 - ω(n ^ (-1/3))`: as witnessed by
  `exists_sparse_er_params_not_littleO_inv_cube` (`p n = 50 / n`, `s n = 1 / 10` for `n ≥ 100`),
  containing a `K_4 \ e` diamond already occurs with probability `Ω(1 / n)` so `n ^ 3 * P(ℰᶜ)`
  diverges as `Ω(n ^ 2)`. Note that only `P(ℰ) = 1 - o(1)` is used in `eq:beforedecompose` and
  `thm:er`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Sparse Pseudoforest Conditioning (`lmm:cond_high_prob_sparse_ER`) -/

section SparseConditioning

/-- The edge-intersection `SimpleGraph V` of two edge-indicator functions
`A, B : OffDiagSym2 V → Bool`. -/
noncomputable def intersectionSimpleGraph (V : Type*) [DecidableEq V]
    (A B : OffDiagSym2 V → Bool) : SimpleGraph V :=
  edgeIndicatorEquivSimpleGraph V (fun e ↦ A e && B e)

theorem intersectionSimpleGraph_def (V : Type*) [DecidableEq V]
    (A B : OffDiagSym2 V → Bool) :
    intersectionSimpleGraph V A B = edgeIndicatorEquivSimpleGraph V (fun e ↦ A e && B e) := by
  unfold intersectionSimpleGraph; rfl

@[simp, grind =]
theorem mem_edgeSet_intersectionSimpleGraph {V : Type*} [DecidableEq V]
    (A B : OffDiagSym2 V → Bool) (e : OffDiagSym2 V) :
    e.1 ∈ (intersectionSimpleGraph V A B).edgeSet ↔ A e = true ∧ B e = true := by
  rw [intersectionSimpleGraph_def, ← edgeIndicatorEquivSimpleGraph_symm_apply_eq_true,
    MeasurableEquiv.symm_apply_apply]
  simp

/-- The sparse pseudoforest conditioning event `ℰ = {(A, B, π) : A ∧ B^π is a pseudoforest}`
(`main.tex` line 4674). -/
def sparsePseudoforestEvent (V : Type*) [DecidableEq V] :
    Set (((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) :=
  {x | (intersectionSimpleGraph V x.1.1 (relabelGraph x.2 x.1.2)).HasPseudoforestDensity}

theorem sparsePseudoforestEvent_def (V : Type*) [DecidableEq V] :
    sparsePseudoforestEvent V =
      {x | (intersectionSimpleGraph V x.1.1 (relabelGraph x.2 x.1.2)).HasPseudoforestDensity} := by
  unfold sparsePseudoforestEvent; rfl

theorem mem_sparsePseudoforestEvent_iff {V : Type*} [DecidableEq V]
    (x : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) :
    x ∈ sparsePseudoforestEvent V ↔
      (intersectionSimpleGraph V x.1.1 (relabelGraph x.2 x.1.2)).HasPseudoforestDensity := Iff.rfl

@[fun_prop]
theorem measurable_intersectionSimpleGraph (V : Type*) [DecidableEq V] [Finite V] :
    Measurable (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
      intersectionSimpleGraph V q.1 q.2) := by
  refine (edgeIndicatorEquivSimpleGraph V).measurable.comp ?_
  rw [measurable_pi_iff]
  intro e
  exact measurable_of_finite _

private lemma measurableSet_isPseudoforest (V : Type*) [Finite V] :
    MeasurableSet {G : SimpleGraph V | G.HasPseudoforestDensity} := by
  classical
  let _ := Fintype.ofFinite V
  have hadj : ∀ u v : V, MeasurableSet {G : SimpleGraph V | G.Adj u v} := fun u v ↦ by
    have hpre : {G : SimpleGraph V | G.Adj u v} =
        (fun G : SimpleGraph V ↦ G.Adj u v) ⁻¹' {True} := by ext G; simp
    rw [hpre]
    exact (SimpleGraph.measurable_iff_adj.mp measurable_id u v) (MeasurableSet.singleton True)
  have hmem : ∀ e : Sym2 V, MeasurableSet {G : SimpleGraph V | e ∈ G.edgeSet} := fun e ↦
    Sym2.ind (fun u v ↦ by simpa [SimpleGraph.mem_edgeSet] using hadj u v) e
  have hfin : ∀ G : SimpleGraph V, MeasurableSet ({G} : Set (SimpleGraph V)) := fun G ↦ by
    have heq : ({G} : Set (SimpleGraph V)) =
        ⋂ e : Sym2 V, if e ∈ G.edgeSet then {H : SimpleGraph V | e ∈ H.edgeSet}
          else {H : SimpleGraph V | e ∈ H.edgeSet}ᶜ := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · rintro rfl e; split_ifs with he <;> exact he
      · intro he
        ext u v
        have h := he s(u, v)
        by_cases huv : s(u, v) ∈ G.edgeSet <;> simp [huv] at h ⊢ <;> tauto
    rw [heq]
    refine MeasurableSet.iInter fun e ↦ ?_
    split_ifs <;> [exact hmem e; exact (hmem e).compl]
  have hsub : {G : SimpleGraph V | G.HasPseudoforestDensity} =
      ⋃ G ∈ {G : SimpleGraph V | G.HasPseudoforestDensity}.toFinite.toFinset,
        ({G} : Set (SimpleGraph V)) := by
    ext G; simp
  rw [hsub]
  exact Finset.measurableSet_biUnion _ fun G _ ↦ hfin G

theorem measurableSet_sparsePseudoforestEvent (V : Type*) [Finite V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    MeasurableSet (sparsePseudoforestEvent V) := by
  let _ := Fintype.ofFinite V
  let f : (((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) → SimpleGraph V :=
    fun x ↦ intersectionSimpleGraph V x.1.1 (relabelGraph x.2 x.1.2)
  have hf_meas : Measurable f := measurable_of_finite _
  exact hf_meas (measurableSet_isPseudoforest V)

/-- Under `erPlantedJointMeasure V p s`, the intersection graph `A ∧ B^π` has exact law
`SimpleGraph.binomialRandom V (p * s ^ 2)`. -/
theorem map_intersection_erPlantedJointMeasure (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p s : unitInterval) :
    (erPlantedJointMeasure V p s).map
        (fun x : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V ↦
          intersectionSimpleGraph V x.1.1 (relabelGraph x.2 x.1.2)) =
      SimpleGraph.binomialRandom V (unitIntervalMul (unitIntervalMul p s) s) := by
  let f : (((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) → SimpleGraph V :=
    fun x ↦ intersectionSimpleGraph V x.1.1 (relabelGraph x.2 x.1.2)
  have hf_meas : Measurable f := measurable_of_finite _
  rw [erPlantedJointMeasure_def,
    Measure.map_bind (measurable_of_finite _).aemeasurable hf_meas.aemeasurable]
  have hπ : ∀ π : Equiv.Perm V,
      ((erPlantedCondMeasure V p s π).map (fun q ↦ (q, π))).map f =
        SimpleGraph.binomialRandom V (unitIntervalMul (unitIntervalMul p s) s) := by
    intro π
    rw [Measure.map_map hf_meas (by fun_prop)]
    exact map_intersection_erPlantedCondMeasure V p s π
  simp_rw [hπ]
  rw [Measure.bind_const, measure_univ, one_smul]

/-- Exact probability of `sparsePseudoforestEvent V` under `erPlantedJointMeasure V p s` in terms
of `SimpleGraph.binomialRandom V (p * s ^ 2)`. -/
theorem erPlantedJointMeasure_real_sparsePseudoforestEvent_eq (V : Type*) [Fintype V]
    [DecidableEq V] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p s : unitInterval) :
    (erPlantedJointMeasure V p s).real (sparsePseudoforestEvent V) =
      (SimpleGraph.binomialRandom V (unitIntervalMul (unitIntervalMul p s) s)).real
        {G : SimpleGraph V | G.HasPseudoforestDensity} := by
  let f : (((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) → SimpleGraph V :=
    fun x ↦ intersectionSimpleGraph V x.1.1 (relabelGraph x.2 x.1.2)
  have hpre : sparsePseudoforestEvent V =
      f ⁻¹' {G : SimpleGraph V | G.HasPseudoforestDensity} := rfl
  rw [hpre, ← map_measureReal_apply (measurable_of_finite _) (measurableSet_isPseudoforest V),
    map_intersection_erPlantedJointMeasure]

/-- Non-asymptotic failure probability upper bound in Lemma `lmm:cond_high_prob_sparse_ER`:
for `n * p * s ^ 2 < 1`, `P(ℰᶜ) ≤ 2 / ((1 - n * p * s ^ 2) ^ 3 * n)`. -/
theorem erPlantedJointMeasure_real_compl_sparsePseudoforestEvent_le (V : Type*) [Fintype V]
    [DecidableEq V] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    [Nonempty V] {p s : unitInterval}
    (hq : (Fintype.card V : ℝ) * (p : ℝ) * (s : ℝ) ^ 2 < 1) :
    (erPlantedJointMeasure V p s).real (sparsePseudoforestEvent V)ᶜ ≤
      2 / ((1 - (Fintype.card V : ℝ) * (p : ℝ) * (s : ℝ) ^ 2) ^ 3 * (Fintype.card V : ℝ)) := by
  have hm : MeasurableSet (sparsePseudoforestEvent V) := measurableSet_sparsePseudoforestEvent V
  rw [probReal_compl_eq_one_sub hm, erPlantedJointMeasure_real_sparsePseudoforestEvent_eq,
    ← probReal_compl_eq_one_sub (measurableSet_isPseudoforest V)]
  have hq' : (Fintype.card V : ℝ) *
      ((unitIntervalMul (unitIntervalMul p s) s : unitInterval) : ℝ) < 1 := by
    simpa [coe_unitIntervalMul, sq, mul_assoc] using hq
  have hbd := SimpleGraph.binomialRandom_real_not_hasPseudoforestDensity_le
    (unitIntervalMul (unitIntervalMul p s) s) hq'
  change (SimpleGraph.binomialRandom V (unitIntervalMul (unitIntervalMul p s) s)).real
    {G : SimpleGraph V | ¬ G.HasPseudoforestDensity} ≤ _
  simpa [coe_unitIntervalMul, sq, mul_assoc] using hbd

/-- **Repaired finite-volume Lemma `lmm:cond_high_prob_sparse_ER`**: for `[Nonempty V]` and
`n * p * s ^ 2 < 1`,
`P((A, B, π) ∈ ℰ) ≥ 1 - 2 / ((1 - n * p * s ^ 2) ^ 3 * n)`. -/
theorem one_sub_le_erPlantedJointMeasure_real_sparsePseudoforestEvent (V : Type*) [Fintype V]
    [DecidableEq V] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    [Nonempty V] {p s : unitInterval}
    (hq : (Fintype.card V : ℝ) * (p : ℝ) * (s : ℝ) ^ 2 < 1) :
    1 - 2 / ((1 - (Fintype.card V : ℝ) * (p : ℝ) * (s : ℝ) ^ 2) ^ 3 * (Fintype.card V : ℝ)) ≤
      (erPlantedJointMeasure V p s).real (sparsePseudoforestEvent V) := by
  rw [erPlantedJointMeasure_real_sparsePseudoforestEvent_eq]
  have hq' : (Fintype.card V : ℝ) *
      ((unitIntervalMul (unitIntervalMul p s) s : unitInterval) : ℝ) < 1 := by
    simpa [coe_unitIntervalMul, sq, mul_assoc] using hq
  have hbd := SimpleGraph.one_sub_le_binomialRandom_real_hasPseudoforestDensity
    (unitIntervalMul (unitIntervalMul p s) s) hq'
  simpa [coe_unitIntervalMul, sq, mul_assoc] using hbd

/-- **Repaired asymptotic Lemma `lmm:cond_high_prob_sparse_ER`**: if
`(1 - n * p n * (s n) ^ 2) ^ 3 * n → ∞` (i.e. `n * p * s ^ 2 ≤ 1 - ω(n ^ (-1/3))`), then
`(erPlantedJointMeasure (Fin n) (p n) (s n)).real (sparsePseudoforestEvent (Fin n)) → 1`. -/
theorem tendsto_erPlantedJointMeasure_real_sparsePseudoforestEvent_one
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, MeasurableSpace (Equiv.Perm (V n))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (V n))]
    (hcard : ∀ n, Fintype.card (V n) = n) {p s : ℕ → unitInterval}
    (hq : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (erPlantedJointMeasure (V n) (p n) (s n)).real (sparsePseudoforestEvent (V n)))
      atTop (𝓝 1) := by
  have hbound_zero :
      Tendsto (fun n : ℕ ↦
        2 / ((1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hq).const_mul (2 : ℝ)
  have hcompl_zero :
      Tendsto (fun n : ℕ ↦
        (erPlantedJointMeasure (V n) (p n) (s n)).real (sparsePseudoforestEvent (V n))ᶜ)
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_zero
    filter_upwards [hq.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hn_pos : 0 < n := by
      by_contra h0; have : n = 0 := by omega
      subst this; simp at hn
    have h1q_pos : 0 < (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 :=
      pos_of_mul_pos_left hn (Nat.cast_nonneg n)
    have hlt1 : (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2 < 1 := by
      by_contra hge
      have : (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 ≤ 0 :=
        Odd.pow_nonpos (by decide) (by linarith)
      linarith
    have : Nonempty (V n) := Fintype.card_pos_iff.mp (by rw [hcard n]; exact hn_pos)
    simpa [hcard n] using erPlantedJointMeasure_real_compl_sparsePseudoforestEvent_le (V n)
      (p := p n) (s := s n) (by simpa [hcard n] using hlt1)
  have heq :
      (fun n : ℕ ↦
        (erPlantedJointMeasure (V n) (p n) (s n)).real (sparsePseudoforestEvent (V n))) =
      fun n : ℕ ↦
        1 - (erPlantedJointMeasure (V n) (p n) (s n)).real (sparsePseudoforestEvent (V n))ᶜ := by
    funext n
    rw [probReal_compl_eq_one_sub (measurableSet_sparsePseudoforestEvent (V n))]
    ring
  rw [heq]
  simpa using tendsto_const_nhds.sub hcompl_zero

/-- **Counterexample for `lmm:cond_high_prob_sparse_ER` (`main.tex` line 4682)**:
choosing `p n = 50 / n` and `s n = 1 / 10` for `n ≥ 100` satisfies every standing sparse
hypothesis (`p n ≤ n ^ (-1/2)`, `(s n) ^ 2 ≤ 1 / 100`, `n * p n * (s n) ^ 2 = 1 / 2 ≤
1 - ω(n ^ (-1/3))`), yet `P(ℰᶜ) ≥ (3 / 32) * n ^ 4 * (1 / (2 n)) ^ 5 / 54 = 1 / (18432 n)` for
`n ≥ 100`, so `n ^ 3 * P((A, B, π) ∉ ℰ)` diverges and is **not** `o(1)`. -/
theorem exists_sparse_er_params_not_littleO_inv_cube :
    ∃ (m : ∀ n, MeasurableSpace (Equiv.Perm (Fin n))) (p s : ℕ → unitInterval),
      (∀ n, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (m n)) ∧
      (∀ᶠ n in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ᶠ n in atTop, (s n : ℝ) ^ 2 ≤ (1 / 100 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ)) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 3 *
          (@erPlantedJointMeasure (Fin n) _ _ (m n) (p n) (s n)).real
            (sparsePseudoforestEvent (Fin n))ᶜ)
        atTop (𝓝 0) := by
  let m : ∀ n, MeasurableSpace (Equiv.Perm (Fin n)) := fun _ ↦ ⊤
  have hmsc : ∀ n, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (m n) :=
    fun _ ↦ ⟨fun _ ↦ trivial⟩
  let p : ℕ → unitInterval := fun n ↦
    if h : 100 ≤ n then
      ⟨50 / (n : ℝ), by positivity, by
        have hn : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        rw [div_le_one (by positivity)]; linarith⟩
    else 0
  let s : ℕ → unitInterval := fun _ ↦ ⟨1 / 10, by norm_num, by norm_num⟩
  refine ⟨m, p, s, hmsc, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2500] with n hn
    have h100 : 100 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_eq : (p n : ℝ) = 50 / (n : ℝ) := by simp [p, h100]
    rw [hp_eq, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow,
      div_le_iff₀ hn_pos, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    have hsqrt : (50 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    nlinarith [Real.sq_sqrt hn_pos.le]
  · filter_upwards with _
    norm_num [s]
  · have hev : ∀ᶠ n : ℕ in atTop,
        (1 - (n : ℝ) * (p n : ℝ) * (s n : ℝ) ^ 2) ^ 3 * (n : ℝ) = (n : ℝ) / 8 := by
      filter_upwards [eventually_ge_atTop 100] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [p, s, hn, ↓reduceDIte]
      field_simp [hn0]; ring
    exact (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 8)).congr'
      (hev.mono fun _ h ↦ h.symm)
  · intro htend
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    let n : ℕ := max N₀ 200
    have hn100 : 100 ≤ n := by omega
    have hn4 : 4 ≤ Fintype.card (Fin n) := by simp [n]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set qn : unitInterval := unitIntervalMul (unitIntervalMul (p n) (s n)) (s n)
    have hqn_eq : (qn : ℝ) = 1 / (2 * (n : ℝ)) := by
      simp only [qn, coe_unitIntervalMul, p, s, hn100, ↓reduceDIte]
      field_simp [hn_ne]; ring
    have hnq : (Fintype.card (Fin n) : ℝ) * (qn : ℝ) ≤ 1 := by
      rw [Fintype.card_fin, hqn_eq]; field_simp [hn_ne]; norm_num
    have hdiam :=
      SimpleGraph.binomialRandom_real_not_hasPseudoforestDensity_ge_diamond
        (V := Fin n) hn4 qn hnq
    have hcompl :
        (@erPlantedJointMeasure (Fin n) _ _ (m n) (p n) (s n)).real
            (sparsePseudoforestEvent (Fin n))ᶜ =
          (SimpleGraph.binomialRandom (Fin n) qn).real
            {G : SimpleGraph (Fin n) | ¬ G.HasPseudoforestDensity} := by
      let _ := m n
      have _ := hmsc n
      have hm := measurableSet_sparsePseudoforestEvent (Fin n)
      rw [probReal_compl_eq_one_sub hm, erPlantedJointMeasure_real_sparsePseudoforestEvent_eq,
        ← probReal_compl_eq_one_sub (measurableSet_isPseudoforest (Fin n))]
      rfl
    have hdesc : (3 : ℝ) / 32 * (n : ℝ) ^ 4 ≤ ((n.descFactorial 4 : ℕ) : ℝ) := by
      have hnat : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
        simp [Nat.descFactorial_succ]; ring
      rw [hnat]; push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n)]
      have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      have hprod : ((3 / 4 : ℝ) * n) * ((2 / 4 : ℝ) * n) * ((1 / 4 : ℝ) * n) ≤
          ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
          (by linarith) (by positivity) (by nlinarith)
      nlinarith
    have hge_inv : (n : ℝ) ^ 2 / 18432 ≤
        (n : ℝ) ^ 3 *
          (@erPlantedJointMeasure (Fin n) _ _ (m n) (p n) (s n)).real
            (sparsePseudoforestEvent (Fin n))ᶜ := by
      rw [hcompl]
      have hq5 : (qn : ℝ) ^ 5 = 1 / (32 * (n : ℝ) ^ 5) := by
        rw [hqn_eq]; field_simp [hn_ne]; ring
      have hmul := mul_le_mul_of_nonneg_left hdiam (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
      have hstep : (n : ℝ) ^ 2 / 18432 ≤
          (n : ℝ) ^ 3 * (((n.descFactorial 4 : ℕ) : ℝ) * (qn : ℝ) ^ 5 / 54) := by
        rw [hq5]; field_simp [hn_ne]; nlinarith
      change _ ≤ (n : ℝ) ^ 3 * (SimpleGraph.binomialRandom (Fin n) qn).real
        {G : SimpleGraph (Fin n) | ¬ G.HasPseudoforestDensity}
      rw [Fintype.card_fin] at hmul
      exact hstep.trans hmul
    have h200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 200)
    have hlt := hN₀ n (le_max_left N₀ 200)
    nlinarith

end SparseConditioning

/-! ### 2. Conditioned Second Moment and Short-Orbit Subgraph Reduction (`eq:beforedecompose`) -/

section ConditionedSecondMoment

/-- Complete-orbit predicate `erCompleteOrbitEvent π O`: all edges `e ∈ O` are present in both
`A` and `B ^ π`. -/
def erCompleteOrbitEvent {V : Type*} (π : Equiv.Perm V) (O : Finset (OffDiagSym2 V)) :
    Set ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
  {q | ∀ e ∈ O, q.1 e = true ∧ q.2 (graphEdgePerm π e) = true}

theorem erCompleteOrbitEvent_def {V : Type*} (π : Equiv.Perm V) (O : Finset (OffDiagSym2 V)) :
    erCompleteOrbitEvent π O =
      {q | ∀ e ∈ O, q.1 e = true ∧ q.2 (graphEdgePerm π e) = true} := by
  unfold erCompleteOrbitEvent; rfl

@[simp, grind =]
theorem mem_erCompleteOrbitEvent_iff {V : Type*} (π : Equiv.Perm V)
    (O : Finset (OffDiagSym2 V)) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    q ∈ erCompleteOrbitEvent π O ↔
      ∀ e ∈ O, q.1 e = true ∧ q.2 (graphEdgePerm π e) = true := by
  unfold erCompleteOrbitEvent; rfl

theorem erCompleteOrbitEvent_one_eq {V : Type*} (O : Finset (OffDiagSym2 V)) :
    erCompleteOrbitEvent (1 : Equiv.Perm V) O =
      {q | ∀ e ∈ O, q.1 e = true ∧ q.2 e = true} := by
  ext q; simp [erCompleteOrbitEvent_def]

/-- Random set `𝒥_k` of short edge orbits of `σ` contained in `A ∧ B ^ π`. -/
noncomputable def erShortCompleteOrbits {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ)
    (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    Finset (Finset (OffDiagSym2 V)) :=
  {O ∈ shortEdgeOrbitFinset σ k | ∀ e ∈ O, q.1 e = true ∧ q.2 (graphEdgePerm π e) = true}

theorem erShortCompleteOrbits_def {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortCompleteOrbits σ π k q =
      {O ∈ shortEdgeOrbitFinset σ k |
        ∀ e ∈ O, q.1 e = true ∧ q.2 (graphEdgePerm π e) = true} := by
  unfold erShortCompleteOrbits; rfl

@[simp, grind =]
theorem mem_erShortCompleteOrbits_iff {V : Type*} [Fintype V] [DecidableEq V]
    {σ π : Equiv.Perm V} {k : ℕ} {q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)}
    {O : Finset (OffDiagSym2 V)} :
    O ∈ erShortCompleteOrbits σ π k q ↔
      O ∈ shortEdgeOrbitFinset σ k ∧ q ∈ erCompleteOrbitEvent π O := by
  simp [erShortCompleteOrbits, erCompleteOrbitEvent_def]

/-- `𝒥_k` depends on `q` only through `σ = π⁻¹ * π'`, so `erShortCompleteOrbits` agrees at `π` and
`π * σ` (`main.tex` line 4771–4773). -/
theorem erShortCompleteOrbits_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortCompleteOrbits σ (π * σ) k q = erShortCompleteOrbits σ π k q := by
  ext O
  simp only [mem_erShortCompleteOrbits_iff, mem_erCompleteOrbitEvent_iff]
  constructor <;> rintro ⟨hO, hall⟩ <;> refine ⟨hO, fun e he ↦ ?_⟩
  · have hOall : O ∈ allEdgeOrbits σ := (mem_shortEdgeOrbitFinset_iff.mp hO).1
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hOall)
    have he' : (graphEdgePerm σ)⁻¹ e ∈ edgeOrbit σ e₀ := by
      rw [mem_edgeOrbit_iff] at he ⊢
      exact Equiv.Perm.sameCycle_symm_apply_right.mpr he
    have hmem := hall ((graphEdgePerm σ)⁻¹ e) he'
    refine ⟨(hall e he).1, ?_⟩
    have hid : graphEdgePerm (π * σ) ((graphEdgePerm σ)⁻¹ e) = graphEdgePerm π e := by
      rw [graphEdgePerm_mul, Equiv.Perm.mul_apply]
      change graphEdgePerm π ((graphEdgePerm σ * (graphEdgePerm σ)⁻¹) e) = graphEdgePerm π e
      simp
    simpa [hid] using hmem.2
  · have hOall : O ∈ allEdgeOrbits σ := (mem_shortEdgeOrbitFinset_iff.mp hO).1
    have hmem := hall (graphEdgePerm σ e) (graphEdgePerm_mem_of_mem_edgeOrbit hOall he)
    refine ⟨(hall e he).1, ?_⟩
    simpa [graphEdgePerm_mul, Equiv.Perm.mul_apply] using hmem.2

/-- Canonical short-orbit intersection graph `H_k = ⋃_{O ∈ 𝒥_k} O` (`eq:Hk`, `main.tex` line 4778).
-/
noncomputable def erShortOrbitGraph {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    SimpleGraph V :=
  orbitUnionGraph (erShortCompleteOrbits σ π k q)

theorem erShortOrbitGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortOrbitGraph σ π k q = orbitUnionGraph (erShortCompleteOrbits σ π k q) := by
  unfold erShortOrbitGraph; rfl

theorem erShortOrbitGraph_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortOrbitGraph σ (π * σ) k q = erShortOrbitGraph σ π k q := by
  rw [erShortOrbitGraph_def, erShortOrbitGraph_def, erShortCompleteOrbits_eq_mul]

theorem isOrbitGraph_erShortOrbitGraph {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    IsOrbitGraph σ k (erShortOrbitGraph σ π k q) :=
  isOrbitGraph_orbitUnionGraph fun _ hO ↦ (mem_erShortCompleteOrbits_iff.mp hO).1

/-- `H_k` is always a subgraph of `A ∧ B ^ π`. -/
theorem erShortOrbitGraph_le_intersectionSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (σ π : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortOrbitGraph σ π k q ≤ intersectionSimpleGraph V q.1 (relabelGraph π q.2) := by
  rw [erShortOrbitGraph_def, orbitUnionGraph_le_iff]
  intro O hO e he
  rw [mem_erShortCompleteOrbits_iff, mem_erCompleteOrbitEvent_iff] at hO
  rw [mem_edgeSet_intersectionSimpleGraph]
  simpa [relabelGraph_apply] using hO.2 e he

/-- Fixed-`σ` short complete orbits `𝒥_k` at `π = 1` (used after changing variable
`B ↦ relabelGraph π B`). -/
noncomputable def erShortCompleteOrbitsId {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    Finset (Finset (OffDiagSym2 V)) :=
  erShortCompleteOrbits σ 1 k q

theorem erShortCompleteOrbitsId_def {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortCompleteOrbitsId σ k q = erShortCompleteOrbits σ 1 k q := by
  unfold erShortCompleteOrbitsId; rfl

/-- Fixed-`σ` short-orbit intersection graph `H_k` at `π = 1`. -/
noncomputable def erShortOrbitGraphId {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    SimpleGraph V :=
  erShortOrbitGraph σ 1 k q

theorem erShortOrbitGraphId_def {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortOrbitGraphId σ k q = orbitUnionGraph (erShortCompleteOrbitsId σ k q) := by
  unfold erShortOrbitGraphId erShortOrbitGraph erShortCompleteOrbitsId; rfl

theorem erShortCompleteOrbitsId_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortCompleteOrbitsId σ k q =
      {O ∈ shortEdgeOrbitFinset σ k | ∀ e ∈ O, q.1 e = true ∧ q.2 e = true} := by
  ext O
  simp [erShortCompleteOrbitsId_def]

theorem isOrbitGraph_erShortOrbitGraphId {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    IsOrbitGraph σ k (erShortOrbitGraphId σ k q) :=
  isOrbitGraph_erShortOrbitGraph σ 1 k q

theorem erShortOrbitGraphId_le_intersectionSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (k : ℕ) (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    erShortOrbitGraphId σ k q ≤ intersectionSimpleGraph V q.1 q.2 := by
  simpa [erShortOrbitGraphId, relabelGraph_one] using
    erShortOrbitGraph_le_intersectionSimpleGraph σ 1 k q

theorem orbitUnionGraph_injOn_short {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {k : ℕ} {𝒥₁ 𝒥₂ : Finset (Finset (OffDiagSym2 V))}
    (h₁ : 𝒥₁ ⊆ shortEdgeOrbitFinset σ k) (h₂ : 𝒥₂ ⊆ shortEdgeOrbitFinset σ k)
    (heq : orbitUnionGraph 𝒥₁ = orbitUnionGraph 𝒥₂) : 𝒥₁ = 𝒥₂ := by
  have hmem : ∀ {O₁ O₂ : Finset (OffDiagSym2 V)}, O₁ ∈ allEdgeOrbits σ → O₂ ∈ allEdgeOrbits σ →
      ∀ e : OffDiagSym2 V, e ∈ O₁ → e ∈ O₂ → O₁ = O₂ := by
    intro O₁ O₂ hO₁ hO₂ e he₁ he₂
    obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO₁)
    obtain ⟨e₂, -, rfl⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO₂)
    rw [edgeOrbit_eq_iff_sameCycle]
    exact (mem_edgeOrbit_iff.mp he₁).trans (mem_edgeOrbit_iff.mp he₂).symm
  have hsub : ∀ {A B : Finset (Finset (OffDiagSym2 V))},
      A ⊆ shortEdgeOrbitFinset σ k → B ⊆ shortEdgeOrbitFinset σ k →
      orbitUnionGraph A = orbitUnionGraph B → A ⊆ B := by
    intro A B hA hB hAB O hOA
    have hO_all : O ∈ allEdgeOrbits σ := (mem_shortEdgeOrbitFinset_iff.mp (hA hOA)).1
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp (allEdgeOrbits_def σ ▸ hO_all)
    have hin : e₀.1 ∈ (orbitUnionGraph B).edgeSet := by
      rw [← hAB, edgeSet_orbitUnionGraph]
      exact ⟨edgeOrbit σ e₀, hOA, e₀, self_mem_edgeOrbit σ e₀, rfl⟩
    rw [edgeSet_orbitUnionGraph] at hin
    obtain ⟨O', hO'B, e', he'O', he'val⟩ := hin
    have he_eq : e' = e₀ := Subtype.ext he'val
    subst he_eq
    have hO'_all : O' ∈ allEdgeOrbits σ := (mem_shortEdgeOrbitFinset_iff.mp (hB hO'B)).1
    rwa [hmem hO_all hO'_all e' (self_mem_edgeOrbit σ e') he'O']
  exact Finset.Subset.antisymm (hsub h₁ h₂ heq) (hsub h₂ h₁ heq.symm)

private lemma erPlantedCondMeasure_cond_eq_withDensity {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1)
    (hE0 : erPlantedJointMeasure V p s (sparsePseudoforestEvent V) ≠ 0) :
    let P_joint := erPlantedJointMeasure V p s
    let P' := (P_joint[|sparsePseudoforestEvent V]).map Prod.fst
    let L : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → Equiv.Perm V → ℝ :=
      fun q π ↦ ∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e) (q.2 (graphEdgePerm π e))
    let dens : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun q ↦
      (P_joint.real (sparsePseudoforestEvent V))⁻¹ *
        ∫ π : Equiv.Perm V,
          (sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π)
          ∂Equiv.Perm.uniformMeasure V
    P' = (erNullMeasure V p s).withDensity (fun q ↦ ENNReal.ofReal (dens q)) := by
  intro P_joint P' L dens
  classical
  have hmE : MeasurableSet (sparsePseudoforestEvent V) := measurableSet_sparsePseudoforestEvent V
  have hPpos : 0 < P_joint.real (sparsePseudoforestEvent V) :=
    ENNReal.toReal_pos hE0 (measure_ne_top P_joint _)
  have hQ_sfin : ∀ π : Equiv.Perm V, Measurable (fun q ↦
      ENNReal.ofReal ((sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π))) :=
    fun _ ↦ measurable_of_finite _
  have hL_nn : ∀ q π, 0 ≤ L q π := fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ erEdgeLR_nonneg p s _ _
  have hcond_eq : ∀ T : Set ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)),
      MeasurableSet T →
      P' T = ((erNullMeasure V p s).withDensity (fun q ↦ ENNReal.ofReal (dens q))) T := by
    intro T hT
    have hpreT : MeasurableSet (Prod.fst ⁻¹' T) :=
      measurable_fst (α := (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) (β := Equiv.Perm V) hT
    rw [Measure.map_apply measurable_fst hT, cond_apply hmE, withDensity_apply _ hT]
    have h_inter : P_joint (sparsePseudoforestEvent V ∩ Prod.fst ⁻¹' T) =
        ∫⁻ π : Equiv.Perm V,
          ∫⁻ q in T,
            ENNReal.ofReal ((sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π))
            ∂erNullMeasure V p s ∂Equiv.Perm.uniformMeasure V := by
      dsimp only [P_joint]
      rw [erPlantedJointMeasure_def,
        Measure.bind_apply (hmE.inter hpreT) (measurable_of_finite _).aemeasurable]
      refine lintegral_congr fun π ↦ ?_
      have hmeas_q :
          Measurable (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦ (q, π)) := by
        fun_prop
      rw [Measure.map_apply hmeas_q (hmE.inter hpreT),
        erPlantedCondMeasure_eq_withDensity V hp hps π,
        withDensity_apply _ MeasurableSet.of_discrete]
      have hpre_q : (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦ (q, π)) ⁻¹'
          (sparsePseudoforestEvent V ∩ Prod.fst ⁻¹' T) =
          T ∩ {q | (q, π) ∈ sparsePseudoforestEvent V} := by
        ext q; simp [and_comm]
      rw [hpre_q, ← lintegral_indicator (hT.inter MeasurableSet.of_discrete),
        ← lintegral_indicator hT]
      refine lintegral_congr fun q ↦ ?_
      by_cases hqT : q ∈ T <;> by_cases hqE : (q, π) ∈ sparsePseudoforestEvent V
      · simp [Set.indicator_of_mem, hqT, hqE, L]
      · have hnot : q ∉ T ∩ {q | (q, π) ∈ sparsePseudoforestEvent V} := fun h ↦ hqE h.2
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem hqT, Set.indicator_of_notMem hqE]
      · have hnot : q ∉ T ∩ {q | (q, π) ∈ sparsePseudoforestEvent V} := fun h ↦ hqT h.1
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hqT]
      · have hnot : q ∉ T ∩ {q | (q, π) ∈ sparsePseudoforestEvent V} := fun h ↦ hqT h.1
        simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hqT]
    rw [h_inter]
    let c : ℝ≥0∞ := (P_joint (sparsePseudoforestEvent V))⁻¹
    rw [← lintegral_const_mul _ (measurable_of_finite _)]
    have hc_eq : c = ENNReal.ofReal ((P_joint.real (sparsePseudoforestEvent V))⁻¹) := by
      dsimp [c]
      rw [ENNReal.ofReal_inv_of_pos hPpos, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P_joint _)]
    rw [lintegral_fintype]
    simp_rw [Equiv.Perm.uniformMeasure_singleton]
    have hrearr :
        (∑ π : Equiv.Perm V, (c * ∫⁻ q in T,
          ENNReal.ofReal ((sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π))
            ∂erNullMeasure V p s) * (((Fintype.card V).factorial : ℝ≥0∞)⁻¹)) =
        ∑ π : Equiv.Perm V, (((Fintype.card V).factorial : ℝ≥0∞)⁻¹ * c) *
          ∫⁻ q in T,
            ENNReal.ofReal ((sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π))
            ∂erNullMeasure V p s :=
      Finset.sum_congr rfl fun π _ ↦ by ac_rfl
    rw [hrearr]
    have hsum_comm :
        ∑ π : Equiv.Perm V,
          (((Fintype.card V).factorial : ℝ≥0∞)⁻¹ * c) *
            ∫⁻ q in T,
              ENNReal.ofReal ((sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π))
              ∂erNullMeasure V p s =
        ∫⁻ q in T,
          ∑ π : Equiv.Perm V,
            (((Fintype.card V).factorial : ℝ≥0∞)⁻¹ * c) *
              ENNReal.ofReal ((sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π))
            ∂erNullMeasure V p s := by
      symm
      exact (lintegral_finsetSum _ fun _ _ ↦ measurable_const.mul (hQ_sfin _)).trans
        (Finset.sum_congr rfl fun π _ ↦ lintegral_const_mul _ (hQ_sfin π))
    rw [hsum_comm]
    refine setLIntegral_congr_fun hT fun q _ ↦ ?_
    dsimp only [dens]
    rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hPpos.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
      ENNReal.ofReal_natCast, ← hc_eq,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
        Set.indicator_nonneg (fun x _ ↦ hL_nn x.1 x.2) _),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ by ring
  exact Measure.ext hcond_eq

private lemma measurePreserving_relabelGraph_pi {V : Type*} [Fintype V] [DecidableEq V]
    (ν : Measure Bool) [IsProbabilityMeasure ν] (π : Equiv.Perm V) :
    MeasurePreserving (relabelGraph π : (OffDiagSym2 V → Bool) → (OffDiagSym2 V → Bool))
      (Measure.pi fun _ : OffDiagSym2 V ↦ ν) (Measure.pi fun _ : OffDiagSym2 V ↦ ν) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun B ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton B)]
  have hpre : (relabelGraph π : (OffDiagSym2 V → Bool) → _) ⁻¹' {B} =
      {relabelGraph π⁻¹ B} := by
    ext C
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; rw [← relabelGraph_mul, mul_inv_cancel, relabelGraph_one]
    · rintro rfl; rw [← relabelGraph_mul, inv_mul_cancel, relabelGraph_one]
  have hsing1 : ({relabelGraph π⁻¹ B} : Set (OffDiagSym2 V → Bool)) =
      Set.univ.pi (fun e ↦ {relabelGraph π⁻¹ B e}) := by ext f; simp [funext_iff]
  have hsing2 : ({B} : Set (OffDiagSym2 V → Bool)) =
      Set.univ.pi (fun e ↦ {B e}) := by ext f; simp [funext_iff]
  rw [hpre, hsing1, hsing2, Measure.pi_pi, Measure.pi_pi,
    ← Equiv.prod_comp (graphEdgePerm π) (fun e ↦ ν {relabelGraph π⁻¹ B e})]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [relabelGraph_apply]
  change ν {B ((graphEdgePerm π⁻¹ * graphEdgePerm π) e)} = _
  rw [← graphEdgePerm_mul, inv_mul_cancel, graphEdgePerm_one, Equiv.Perm.one_apply]

private def erProdRelabelEquiv {V : Type*} [Fintype V] (π : Equiv.Perm V) :
    ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ≃ᵐ
      ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) where
  toFun := Prod.map (id : (OffDiagSym2 V → Bool) → _) (relabelGraph π)
  invFun := Prod.map (id : (OffDiagSym2 V → Bool) → _) (relabelGraph π⁻¹)
  left_inv q := Prod.ext rfl (by simp [← relabelGraph_mul, relabelGraph_one])
  right_inv q := Prod.ext rfl (by simp [← relabelGraph_mul, relabelGraph_one])
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private lemma measurePreserving_prod_relabelGraph_erNull {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) :
    MeasurePreserving (erProdRelabelEquiv π) (erNullMeasure V p s) (erNullMeasure V p s) :=
  (MeasurePreserving.id _).prod
    (measurePreserving_relabelGraph_pi (bernoulliMeasure true false (unitIntervalMul p s)) π)

/-- **Conditioned second-moment reduction to pseudoforest-truncated orbit products**
(`main.tex` eq. `eq:beforedecompose`):
letting `P' = (erPlantedJointMeasure V p s)[|sparsePseudoforestEvent V]).map Prod.fst`, we have
1. `P' ≪ erNullMeasure V p s`,
2. `((P'.rnDeriv (erNullMeasure V p s) q).toReal) ^ 2` is integrable w.r.t. `erNullMeasure V p s`,
3. `∫ q, (P'.rnDeriv (erNullMeasure V p s) q).toReal ^ 2 ∂(erNullMeasure V p s) ≤
      (P_joint.real (sparsePseudoforestEvent V))⁻¹ ^ 2 *
        ∫ σ, ∫ q, (∏ O, X_O) *
          {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator 1 q
          ∂(erNullMeasure V p s) ∂(Equiv.Perm.uniformMeasure V)`. -/
theorem erCondSecondMoment_le_pseudoforest (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1)
    (hE0 : erPlantedJointMeasure V p s (sparsePseudoforestEvent V) ≠ 0) (k : ℕ) :
    let P_joint := erPlantedJointMeasure V p s
    let P' := (P_joint[|sparsePseudoforestEvent V]).map Prod.fst
    let Q := erNullMeasure V p s
    P' ≪ Q ∧
    Integrable (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) Q ∧
    ∫ q, (P'.rnDeriv Q q).toReal ^ 2 ∂Q ≤
      ((P_joint.real (sparsePseudoforestEvent V))⁻¹) ^ 2 *
        ∫ σ : Equiv.Perm V,
          ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
            {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
              (fun _ ↦ (1 : ℝ)) q ∂Q
          ∂(Equiv.Perm.uniformMeasure V) := by
  intro P_joint P' Q
  classical
  let L : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → Equiv.Perm V → ℝ :=
    fun q π ↦ ∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e) (q.2 (graphEdgePerm π e))
  let c : ℝ := (P_joint.real (sparsePseudoforestEvent V))⁻¹
  let dens : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun q ↦
    c * ∫ π : Equiv.Perm V,
      (sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π)
      ∂Equiv.Perm.uniformMeasure V
  have hP'eq : P' = Q.withDensity (fun q ↦ ENNReal.ofReal (dens q)) :=
    erPlantedCondMeasure_cond_eq_withDensity hp hps hE0
  have hac : P' ≪ Q := by rw [hP'eq]; exact withDensity_absolutelyContinuous Q _
  have hL_nn : ∀ q π, 0 ≤ L q π := fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ erEdgeLR_nonneg p s _ _
  have hdens_nn : ∀ q, 0 ≤ dens q := fun q ↦
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun π ↦ Set.indicator_nonneg (fun _ _ ↦ hL_nn q π) _)
  have hrn : P'.rnDeriv Q =ᵐ[Q] fun q ↦ ENNReal.ofReal (dens q) := by
    rw [hP'eq]; exact Measure.rnDeriv_withDensity Q (measurable_of_finite _)
  have hrn_real : (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) =ᵐ[Q] fun q ↦ dens q ^ 2 := by
    filter_upwards [hrn] with q hq
    rw [hq, ENNReal.toReal_ofReal (hdens_nn q)]
  have hint_sq : Integrable (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) Q := Integrable.of_finite
  refine ⟨hac, hint_sq, ?_⟩
  rw [integral_congr_ae hrn_real]
  let g : Equiv.Perm V → ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun π q ↦
    (sparsePseudoforestEvent V).indicator (fun x ↦ L x.1 x.2) (q, π)
  have hg_nn : ∀ π q, 0 ≤ g π q := fun π q ↦ Set.indicator_nonneg (fun _ _ ↦ hL_nn q π) _
  have hsq_eq : ∀ q, dens q ^ 2 =
      c ^ 2 * ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, g π q * g π' q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := by
    intro q
    dsimp only [dens]
    rw [mul_pow]
    congr 1
    rw [Equiv.Perm.integral_uniformMeasure, sq, Equiv.Perm.integral_uniformMeasure,
      smul_eq_mul, smul_eq_mul]
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun π' _ ↦ ?_
    dsimp only [g]
    ring
  simp_rw [hsq_eq]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  have hQ_fubini :
      (∫ q, ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, g π q * g π' q
          ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V ∂Q) =
      ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, ∫ q, g π q * g π' q ∂Q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := by
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    congr 1
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  rw [hQ_fubini]
  have hshift_π : ∀ π : Equiv.Perm V,
      (∫ π' : Equiv.Perm V, ∫ q, g π q * g π' q ∂Q ∂Equiv.Perm.uniformMeasure V) =
      ∫ σ : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q ∂Equiv.Perm.uniformMeasure V := by
    intro π
    have hmp : MeasurePreserving (fun σ : Equiv.Perm V ↦ π * σ)
        (Equiv.Perm.uniformMeasure V) (Equiv.Perm.uniformMeasure V) :=
      ⟨measurable_of_finite _, Equiv.Perm.map_mulLeft_uniformMeasure π⟩
    conv_lhs =>
      rw [← hmp.map_eq, integral_map (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
  simp_rw [hshift_π]
  have hswap :
      (∫ π : Equiv.Perm V, ∫ σ : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q
          ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V) =
      ∫ σ : Equiv.Perm V, ∫ π : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := by
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (hg_nn _ _) (hg_nn _ _))
    Integrable.of_finite ?_
  refine ae_of_all _ fun σ ↦ ?_
  have hinner_le : ∀ π : Equiv.Perm V,
      (∫ q, g π q * g (π * σ) q ∂Q) ≤
        ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
          {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
            (fun _ ↦ (1 : ℝ)) q ∂Q := by
    intro π
    have hmp_B := measurePreserving_prod_relabelGraph_erNull p s π
    let T := erProdRelabelEquiv π
    have hpt : ∀ q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool),
        g π q * g (π * σ) q ≤
          (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q)) *
            {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
              (fun _ ↦ (1 : ℝ)) (T q) := by
      intro q
      have hT1 : (T q).1 = q.1 := rfl
      have hT2 : (T q).2 = relabelGraph π q.2 := rfl
      have hprod_eq : L q π * L q (π * σ) =
          ∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q) := by
        rw [← prod_orbitFactor_eq (erEdgeLR p s) σ (T q)]
        dsimp only [L]
        simp_rw [edgePairFactor_def]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [hT1, hT2, relabelGraph_apply, relabelGraph_apply, graphEdgePerm_mul,
          Equiv.Perm.mul_apply]
        ring
      have hpf_imp : (intersectionSimpleGraph V (T q).1 (T q).2).HasPseudoforestDensity →
          (erShortOrbitGraphId σ k (T q)).HasPseudoforestDensity := fun hpf ↦
        hpf.mono (erShortOrbitGraphId_le_intersectionSimpleGraph σ k (T q))
      have hint_eq : intersectionSimpleGraph V (T q).1 (T q).2 =
          intersectionSimpleGraph V q.1 (relabelGraph π q.2) := rfl
      dsimp only [g]
      by_cases hE1 : (q, π) ∈ sparsePseudoforestEvent V
      · rw [Set.indicator_of_mem hE1]
        have hpf1 : (intersectionSimpleGraph V (T q).1 (T q).2).HasPseudoforestDensity := by
          simpa [sparsePseudoforestEvent_def, hint_eq] using hE1
        have hpf_id : T q ∈ {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity} := hpf_imp hpf1
        rw [Set.indicator_of_mem hpf_id, mul_one, ← hprod_eq]
        by_cases hE2 : (q, π * σ) ∈ sparsePseudoforestEvent V
        · rw [Set.indicator_of_mem hE2]
        · rw [Set.indicator_of_notMem hE2, mul_zero]
          exact mul_nonneg (hL_nn q π) (hL_nn q (π * σ))
      · rw [Set.indicator_of_notMem hE1, zero_mul]
        refine mul_nonneg ?_ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        rw [← hprod_eq]
        exact mul_nonneg (hL_nn q π) (hL_nn q (π * σ))
    calc ∫ q, g π q * g (π * σ) q ∂Q
        ≤ ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q)) *
            {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
              (fun _ ↦ (1 : ℝ)) (T q) ∂Q :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
            {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
              (fun _ ↦ (1 : ℝ)) q ∂Q := by
          dsimp only [T, Q]
          exact hmp_B.integral_comp' fun r ↦
            (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O r) *
              {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
                (fun _ ↦ (1 : ℝ)) r
  calc ∫ π : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q ∂Equiv.Perm.uniformMeasure V
      ≤ ∫ _π : Equiv.Perm V,
          ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
            {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
              (fun _ ↦ (1 : ℝ)) q ∂Q
          ∂Equiv.Perm.uniformMeasure V :=
        integral_mono Integrable.of_finite Integrable.of_finite hinner_le
    _ = ∫ q, (∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
          {q | (erShortOrbitGraphId σ k q).HasPseudoforestDensity}.indicator
            (fun _ ↦ (1 : ℝ)) q ∂Q := by
        simp [integral_const]

end ConditionedSecondMoment

end Papers.arxiv_2008_10097
