module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Empirical Dirac Weak-$*$ Approximation and Invariant Measures (`arXiv:2004.09260v3`)

Formalizes the measure-theoretic approximation and invariance arguments from Section 3.2 of
Antoine Gournay, *Balancing non-rectangular tables* (`arXiv:2004.09260v3`, `wobbly28.tex`):

1. **Finite rational-weight Dirac approximation**: Any Borel probability measure `μ` on a nonempty
   compact metric space `X` is approximated arbitrarily closely in the weak-$*$ topology (on any
   finite family of continuous real-valued functions) by an equally weighted average of finitely
   many Dirac masses.
2. **Cesàro empirical Dirac sequence**: Concatenating increasingly fine rational-weight Dirac
   blocks yields a single sequence `θ : ℕ → X` whose empirical averages
   `(N + 1)⁻¹ ∑_{i ≤ N} δ_{θ i}` (and `(N : ℝ)⁻¹ ∑_{i = 1}^N δ_{θ i}`) converge weak-$*$ to `μ`,
   i.e. against every `g : C(X, ℝ)`.
3. **Invariant probability measures for finite groups commuting with a continuous map**:
   Starting from a Krylov–Bogolyubov invariant probability measure for a continuous self-map `φ` on
   a nonempty compact metric space `X` and averaging over a finite group `F` of continuous
   self-maps commuting with `φ` produces a Borel probability measure simultaneously invariant under
   `φ` and every element of `F`.

## Main declarations

* `Papers.arxiv_2004_09260.exists_finite_dirac_average_approx`
* `Papers.arxiv_2004_09260.exists_seq_tendsto_cesaro_integral`
* `Papers.arxiv_2004_09260.exists_seq_tendsto_cesaro_integral_Icc`
* `Papers.arxiv_2004_09260.exists_invariantProbMeasure_of_finite_commuting`

## Source correspondence

* Section 3.2 (`wobbly28.tex`, lines 427–434): weak-$*$ density of convex combinations of Dirac
  masses in the space of probability measures on a compact metric space, selection of a sequence
  `θ_i` with `(1/N) ∑_{i=1}^N δ_{θ_i} → μ` weak-$*$, and existence of a joint invariant probability
  measure for a finite group of rational rotations commuting with a continuous self-map.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2004_09260

/-! ### 1. Finite Ball Partitions and Rational-Weight Dirac Approximations -/

section FiniteDiracApproximation

private lemma exists_disjoint_ball_partition {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → X) (B : Fin m → Set X),
      0 < m ∧
      (∀ k : Fin m, MeasurableSet (B k)) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ k : Fin m, B k ⊆ Metric.ball (c k) δ) ∧
      (⋃ k : Fin m, B k) = Set.univ := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x δ) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  let e : Fin s.card ≃ s := s.equivFin.symm
  let c : Fin s.card → X := fun k ↦ (e k).1
  have hm : 0 < s.card := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨_, hy, _⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀))
    exact Finset.card_pos.mpr ⟨_, hy⟩
  have hcov : ∀ x : X, ∃ k : Fin s.card, x ∈ Metric.ball (c k) δ := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    refine ⟨e.symm ⟨y, hy⟩, ?_⟩
    simpa [c] using hxy
  let B : Fin s.card → Set X := fun k ↦
    Metric.ball (c k) δ \ ⋃ (j : Fin s.card) (_ : j < k), Metric.ball (c j) δ
  refine ⟨s.card, c, B, hm, ?_, ?_, fun _ ↦ Set.sdiff_subset, ?_⟩
  · intro k
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  · intro k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      dsimp only [B] at hx₁ hx₂
      exact hx₂.2 (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨hlt, hx₁.1⟩⟩)
    · refine (Set.disjoint_left.mpr fun x hx₂ hx₁ ↦ ?_).symm
      dsimp only [B] at hx₁ hx₂
      exact hx₁.2 (Set.mem_iUnion.mpr ⟨k₂, Set.mem_iUnion.mpr ⟨hgt, hx₂.1⟩⟩)
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    let Kx : Finset (Fin s.card) := Finset.univ.filter fun k ↦ x ∈ Metric.ball (c k) δ
    have hKx : Kx.Nonempty := by
      obtain ⟨k, hk⟩ := hcov x
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ := Kx.min' hKx
    have hk₀_mem : x ∈ Metric.ball (c k₀) δ := (Finset.mem_filter.mp (Finset.min'_mem Kx hKx)).2
    refine Set.mem_iUnion.mpr ⟨k₀, hk₀_mem, ?_⟩
    intro hx_prev
    obtain ⟨j, hj_lt, hj_ball⟩ := Set.mem_iUnion₂.mp hx_prev
    have hj_mem : j ∈ Kx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ball⟩
    exact not_lt_of_ge (Finset.min'_le Kx j hj_mem) hj_lt

private lemma integral_sub_partition_sum_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) {m : ℕ}
    {c : Fin m → X} {B : Fin m → Set X} (hB_meas : ∀ k, MeasurableSet (B k))
    (hB_disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    {δ η : ℝ} (hB_sub : ∀ k, B k ⊆ Metric.ball (c k) δ)
    (hB_univ : (⋃ k, B k) = Set.univ) (_hη : 0 ≤ η)
    (f : C(X, ℝ)) (hf_osc : ∀ x y, dist x y < δ → |f x - f y| ≤ η) :
    |(∫ x, f x ∂(μ : Measure X)) - ∑ k : Fin m, (μ : Measure X).real (B k) * f (c k)| ≤ η := by
  let ν : Measure X := (μ : Measure X)
  have hf_int : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have huniv_bi : (⋃ k ∈ (Finset.univ : Finset (Fin m)), B k) = Set.univ := by
    simpa using hB_univ
  have hw_sum : ∑ k : Fin m, ν.real (B k) = 1 := by
    have h1 := measureReal_biUnion_finset (μ := ν) (s := Finset.univ) (f := B)
      (fun i _ j _ hij ↦ hB_disj hij) (fun i _ ↦ hB_meas i)
    rw [huniv_bi] at h1
    simpa [ν] using h1.symm
  have hint_sum : ∫ x, f x ∂ν = ∑ k : Fin m, ∫ x in B k, f x ∂ν := by
    have h2 := MeasureTheory.integral_biUnion_finset (μ := ν) (f := f) Finset.univ
      (fun i _ ↦ hB_meas i) (fun i _ j _ hij ↦ hB_disj hij) (fun i _ ↦ hf_int.integrableOn)
    rw [huniv_bi, setIntegral_univ] at h2
    exact h2
  rw [hint_sum, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  calc
    ‖∑ k : Fin m, ((∫ x in B k, f x ∂ν) - ν.real (B k) * f (c k))‖
      ≤ ∑ k : Fin m, ‖(∫ x in B k, f x ∂ν) - ν.real (B k) * f (c k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin m, η * ν.real (B k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hconst : ∫ x in B k, f (c k) ∂ν = ν.real (B k) * f (c k) := by
        simp [Measure.real_def]
      rw [← hconst, ← integral_sub hf_int.integrableOn
        (integrableOn_const (hs := measure_ne_top ν (B k)))]
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top ν (B k)) fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      exact hf_osc x (c k) (hB_sub k hx)
    _ = η * ∑ k : Fin m, ν.real (B k) := by rw [← Finset.mul_sum]
    _ = η := by rw [hw_sum, mul_one]

private lemma exists_nat_weights_approx {m : ℕ} (hm : 0 < m) (w : Fin m → ℝ)
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1) {M : ℕ} (hM : 0 < M) :
    ∃ p : Fin m → ℕ, ∑ k, p k = M ∧ ∀ k, |w k - (p k : ℝ) / M| ≤ 1 / (M : ℝ) := by
  let p₀ : Fin m → ℕ := fun k ↦ ⌊(M : ℝ) * w k⌋₊
  have hp₀_le : ∀ k, (p₀ k : ℝ) ≤ (M : ℝ) * w k := fun k ↦
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hw_nonneg k))
  have hp₀_lt : ∀ k, (M : ℝ) * w k < (p₀ k : ℝ) + 1 := fun k ↦ Nat.lt_floor_add_one _
  have hsum_le : ∑ k, p₀ k ≤ M := by
    have h1 : (∑ k, (p₀ k : ℝ)) ≤ (M : ℝ) := by
      calc
        ∑ k, (p₀ k : ℝ) ≤ ∑ k, (M : ℝ) * w k := Finset.sum_le_sum fun k _ ↦ hp₀_le k
        _ = (M : ℝ) * ∑ k, w k := by rw [← Finset.mul_sum]
        _ = (M : ℝ) := by rw [hw_sum, mul_one]
    exact_mod_cast h1
  have hsum_lt : M < (∑ k, p₀ k) + m := by
    have h1 : (M : ℝ) < ((∑ k, p₀ k : ℕ) : ℝ) + (m : ℝ) := by
      calc
        (M : ℝ) = (M : ℝ) * ∑ k, w k := by rw [hw_sum, mul_one]
        _ = ∑ k, (M : ℝ) * w k := by rw [Finset.mul_sum]
        _ < ∑ k : Fin m, ((p₀ k : ℝ) + 1) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
            fun k _ ↦ hp₀_lt k
        _ = ((∑ k, p₀ k : ℕ) : ℝ) + (m : ℝ) := by simp [Finset.sum_add_distrib]
    exact_mod_cast h1
  let r : ℕ := M - ∑ k, p₀ k
  have hr_le : r ≤ m := by omega
  let p : Fin m → ℕ := fun k ↦ p₀ k + if k.1 < r then 1 else 0
  refine ⟨p, ?_, ?_⟩
  · have hcard : (Finset.univ.filter fun k : Fin m ↦ k.1 < r).card = r := by
      have hbi : (Finset.univ.filter fun k : Fin m ↦ k.1 < r) =
          (Finset.range r).attach.map
            ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hr_le⟩,
              fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        refine ⟨fun hk ↦ ⟨⟨k.1, Finset.mem_range.mpr hk⟩, Fin.ext rfl⟩, ?_⟩
        rintro ⟨⟨i, hi⟩, rfl⟩
        exact Finset.mem_range.mp hi
      rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
    simp only [p, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, hcard, r]
    omega
  · intro k
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [abs_le]
    dsimp only [p]
    split_ifs with hk
    · have hlo : (p₀ k : ℝ) + 1 - 1 ≤ (M : ℝ) * w k := by linarith [hp₀_le k]
      have hhi : (M : ℝ) * w k ≤ (p₀ k : ℝ) + 1 := (hp₀_lt k).le
      simp only [Nat.cast_add, Nat.cast_one]
      constructor
      · rw [le_sub_iff_add_le]; field_simp [hM_pos.ne']; linarith
      · rw [sub_le_iff_le_add]; field_simp [hM_pos.ne']; linarith
    · have hlo : (p₀ k : ℝ) ≤ (M : ℝ) * w k := hp₀_le k
      have hhi : (M : ℝ) * w k ≤ (p₀ k : ℝ) + 1 := (hp₀_lt k).le
      simp only [add_zero]
      constructor
      · rw [le_sub_iff_add_le]; field_simp [hM_pos.ne']; linarith
      · rw [sub_le_iff_le_add]; field_simp [hM_pos.ne']; linarith

private lemma exists_block_of_weights {X : Type*} :
    ∀ {m : ℕ} (p : Fin m → ℕ) (c : Fin m → X),
      ∃ block : Fin (∑ k, p k) → X, ∀ f : X → ℝ, ∑ j, f (block j) = ∑ k, (p k : ℝ) * f (c k)
  | 0, _, _ => ⟨Fin.elim0, fun _ ↦ by simp⟩
  | m + 1, p, c => by
    obtain ⟨ih_block, hih⟩ := exists_block_of_weights (fun k : Fin m ↦ p k.succ)
      (fun k : Fin m ↦ c k.succ)
    let block : Fin (p 0 + ∑ k : Fin m, p k.succ) → X :=
      Fin.addCases (fun _ ↦ c 0) ih_block
    refine ⟨block ∘ finCongr (Fin.sum_univ_succ p), fun f ↦ ?_⟩
    rw [Function.comp_def,
      Equiv.sum_comp (finCongr (Fin.sum_univ_succ p)) (fun j ↦ f (block j)), Fin.sum_univ_add]
    simp [block, hih, Fin.sum_univ_succ]

/-- Any Borel probability measure `μ` on a nonempty compact metric space `X` is approximated
simultaneously on any finite family of continuous real-valued functions `g : Fin K → C(X, ℝ)` to
arbitrary accuracy `ε > 0` by an equally weighted average of finitely many Dirac masses. -/
theorem exists_finite_dirac_average_approx
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) {K : ℕ} (g : Fin K → C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (block : Fin M → X), 0 < M ∧
      ∀ k : Fin K,
        |(M : ℝ)⁻¹ * ∑ j : Fin M, g k (block j) - ∫ x, g k x ∂(μ : Measure X)| < ε := by
  let Sδ : Finset ℝ :=
    insert 1 (Finset.univ.image fun k : Fin K ↦ (g k).modulus (ε / 4) (by positivity))
  have hSδ_ne : Sδ.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := Sδ.min' hSδ_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact zero_lt_one
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr_img
      exact (g k).modulus_pos
  have hδ_mod : ∀ k : Fin K, δ ≤ (g k).modulus (ε / 4) (by positivity) := fun k ↦
    Finset.min'_le Sδ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  obtain ⟨m, c, B, hm, hB_meas, hB_disj, hB_sub, hB_univ⟩ :=
    exists_disjoint_ball_partition (X := X) hδ_pos
  let w : Fin m → ℝ := fun k ↦ (μ : Measure X).real (B k)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∑ k, w k = 1 := by
    have huniv : (⋃ k ∈ (Finset.univ : Finset (Fin m)), B k) = Set.univ := by
      simpa using hB_univ
    have h1 := measureReal_biUnion_finset (μ := (μ : Measure X)) (s := Finset.univ) (f := B)
      (fun i _ j _ hij ↦ hB_disj hij) (fun i _ ↦ hB_meas i)
    rw [huniv] at h1
    simpa [w] using h1.symm
  let Bmax : ℝ := 1 + ∑ k : Fin K, ‖g k‖
  have hBmax_pos : 0 < Bmax := by
    have : 0 ≤ ∑ k : Fin K, ‖g k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    linarith
  let M : ℕ := ⌊4 * (m : ℝ) * Bmax / ε⌋₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_bound : (m : ℝ) * Bmax / (M : ℝ) < ε / 4 := by
    have h1 : 4 * (m : ℝ) * Bmax / ε < (M : ℝ) := by
      dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one (4 * (m : ℝ) * Bmax / ε)]
    rw [div_lt_div_iff₀ hM_pos (by positivity)]
    have h2 : 4 * (m : ℝ) * Bmax < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  obtain ⟨p, hp_sum, hp_approx⟩ := exists_nat_weights_approx hm w hw_nonneg hw_sum hM
  obtain ⟨block₀, hblock₀⟩ := exists_block_of_weights p c
  refine ⟨M, block₀ ∘ finCongr hp_sum.symm, hM, fun k ↦ ?_⟩
  have hblock_sum :
      (M : ℝ)⁻¹ * ∑ j : Fin M, g k (block₀ (finCongr hp_sum.symm j)) =
        ∑ i : Fin m, ((p i : ℝ) / (M : ℝ)) * g k (c i) := by
    rw [Equiv.sum_comp (finCongr hp_sum.symm) (fun j ↦ g k (block₀ j)), hblock₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdisc :
      |∑ i : Fin m, ((p i : ℝ) / (M : ℝ)) * g k (c i) - ∑ i : Fin m, w i * g k (c i)| ≤
        (m : ℝ) * Bmax / (M : ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    calc
      ‖∑ i : Fin m, (((p i : ℝ) / (M : ℝ)) * g k (c i) - w i * g k (c i))‖
        ≤ ∑ i : Fin m, ‖((p i : ℝ) / (M : ℝ)) * g k (c i) - w i * g k (c i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, (1 / (M : ℝ)) * Bmax := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsub : ((p i : ℝ) / (M : ℝ)) * g k (c i) - w i * g k (c i) =
            -(w i - (p i : ℝ) / (M : ℝ)) * g k (c i) := by ring
        rw [hsub, Real.norm_eq_abs, abs_mul, abs_neg]
        refine mul_le_mul (hp_approx i) ?_ (abs_nonneg _) (by positivity)
        have hle1 : |g k (c i)| ≤ ‖g k‖ := by
          simpa [Real.norm_eq_abs] using (g k).norm_coe_le_norm (c i)
        have hle2 : ‖g k‖ ≤ ∑ r : Fin K, ‖g r‖ :=
          Finset.single_le_sum (fun r _ ↦ norm_nonneg _) (Finset.mem_univ k)
        linarith
      _ = (m : ℝ) * Bmax / (M : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hint :
      |(∫ x, g k x ∂(μ : Measure X)) - ∑ i : Fin m, w i * g k (c i)| ≤ ε / 4 := by
    refine integral_sub_partition_sum_le μ hB_meas hB_disj hB_sub hB_univ (by positivity) (g k) ?_
    intro x y hxy
    have hdist := (g k).dist_lt_of_dist_lt_modulus (ε / 4) (by positivity)
      (lt_of_lt_of_le hxy (hδ_mod k))
    rw [Real.dist_eq] at hdist
    exact hdist.le
  simp only [Function.comp_apply, hblock_sum]
  have htri := abs_sub_le (∑ i : Fin m, ((p i : ℝ) / (M : ℝ)) * g k (c i))
    (∑ i : Fin m, w i * g k (c i)) (∫ x, g k x ∂(μ : Measure X))
  rw [abs_sub_comm (∑ i : Fin m, w i * g k (c i)) (∫ x, g k x ∂(μ : Measure X))] at htri
  linarith

end FiniteDiracApproximation

/-! ### 2. Concatenation into a Weak-$*$ Cesàro Empirical Dirac Sequence -/

section CesaroEmpiricalSequence

private def stageStart (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageStart L s + L s

private lemma stageStart_strictMono {L : ℕ → ℕ} (hL : ∀ s, 0 < L s) :
    StrictMono (stageStart L) := by
  refine strictMono_nat_of_lt_succ fun s ↦ ?_
  simp only [stageStart]
  exact Nat.lt_add_of_pos_right (hL s)

private lemma exists_stageStart_gt {L : ℕ → ℕ} (hL : ∀ s, 0 < L s) (n : ℕ) :
    ∃ s, n < stageStart L (s + 1) := by
  refine ⟨n, ?_⟩
  have hge : ∀ k, k ≤ stageStart L k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [stageStart]
      have hk := hL k
      omega
  have := hge (n + 1)
  omega

private noncomputable def stageOf {L : ℕ → ℕ} (hL : ∀ s, 0 < L s) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_stageStart_gt hL n)

private lemma stageStart_le_stageOf {L : ℕ → ℕ} (hL : ∀ s, 0 < L s) (n : ℕ) :
    stageStart L (stageOf hL n) ≤ n := by
  classical
  cases hs : stageOf hL n with
  | zero => simp [stageStart]
  | succ s =>
    have hlt : s < stageOf hL n := by omega
    have hnot : ¬ n < stageStart L (s + 1) := Nat.find_min (exists_stageStart_gt hL n) hlt
    exact not_lt.mp hnot

private lemma lt_stageStart_stageOf_succ {L : ℕ → ℕ} (hL : ∀ s, 0 < L s) (n : ℕ) :
    n < stageStart L (stageOf hL n + 1) := by
  classical
  exact Nat.find_spec (exists_stageStart_gt hL n)

private lemma stageOf_eq_of_mem {L : ℕ → ℕ} (hL : ∀ s, 0 < L s) {s n : ℕ}
    (hlo : stageStart L s ≤ n) (hhi : n < stageStart L (s + 1)) :
    stageOf hL n = s := by
  have hmono := stageStart_strictMono hL
  have h1 : stageOf hL n ≤ s := by
    by_contra hgt
    have hs1 : s + 1 ≤ stageOf hL n := Nat.succ_le_of_lt (not_le.mp hgt)
    exact not_lt_of_ge (stageStart_le_stageOf hL n) (lt_of_lt_of_le hhi (hmono.monotone hs1))
  have h2 : s ≤ stageOf hL n := by
    by_contra hlt
    have hs2 : stageOf hL n + 1 ≤ s := Nat.succ_le_of_lt (not_le.mp hlt)
    exact not_lt_of_ge hlo (lt_of_lt_of_le (lt_stageStart_stageOf_succ hL n) (hmono.monotone hs2))
  exact le_antisymm h1 h2

private lemma cesaro_tendsto_of_blocks {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {M R : ℕ → ℕ}
    (hM : ∀ s, 0 < M s) (hR : ∀ s, R s = (s + 1) * M (s + 1))
    (block : ∀ s, Fin (M s) → X) (f : C(X, ℝ)) (I : ℝ) (r₀ : ℕ)
    (happrox : ∀ s, r₀ ≤ s → |(M s : ℝ)⁻¹ * ∑ j, f (block s j) - I| ≤ 1 / ((s : ℝ) + 1)) :
    Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), f
      (let L := fun s ↦ R s * M s
       have hL : ∀ s, 0 < L s := fun s ↦ by
         dsimp only [L]; rw [hR s]
         exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s) (hM (s + 1))) (hM s)
       let s := stageOf hL i
       block s ⟨(i - stageStart L s) % M s, Nat.mod_lt _ (hM s)⟩)) atTop (nhds I) := by
  classical
  let L : ℕ → ℕ := fun s ↦ R s * M s
  have hL : ∀ s, 0 < L s := fun s ↦ by
    dsimp only [L]; rw [hR s]
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s) (hM (s + 1))) (hM s)
  let θ : ℕ → X := fun i ↦
    let s := stageOf hL i
    block s ⟨(i - stageStart L s) % M s, Nat.mod_lt _ (hM s)⟩
  have hθ_block : ∀ (t m j : ℕ) (hj : j < M t), m * M t + j < L t →
      θ (stageStart L t + m * M t + j) = block t ⟨j, hj⟩ := by
    intro t m j hj hlt
    have hlo : stageStart L t ≤ stageStart L t + m * M t + j := by omega
    have hhi : stageStart L t + m * M t + j < stageStart L (t + 1) := by
      simp only [stageStart]; omega
    have hs : stageOf hL (stageStart L t + m * M t + j) = t := stageOf_eq_of_mem hL hlo hhi
    dsimp only [θ]
    generalize hidx : stageOf hL (stageStart L t + m * M t + j) = u at hs ⊢
    subst hs
    refine congrArg (block u) (Fin.ext ?_)
    have hsub : stageStart L u + m * M u + j - stageStart L u = j + m * M u := by omega
    simp only [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  let B : ℝ := ‖f‖ + |I| + 1
  have hB_pos : 0 < B := by linarith [norm_nonneg f, abs_nonneg I]
  have hf_bound : ∀ x, |f x - I| ≤ B := fun x ↦ by
    have hx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    calc |f x - I| ≤ |f x| + |I| := abs_sub _ _
      _ ≤ B := by linarith
  have hblock_err : ∀ t, r₀ ≤ t → |∑ j : Fin (M t), (f (block t j) - I)| ≤
      (M t : ℝ) * (1 / ((t : ℝ) + 1)) := by
    intro t ht
    have hMt : (0 : ℝ) < (M t : ℝ) := Nat.cast_pos.mpr (hM t)
    have h1 : ∑ j : Fin (M t), (f (block t j) - I) =
        (M t : ℝ) * ((M t : ℝ)⁻¹ * ∑ j, f (block t j) - I) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hMt.ne']
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (happrox t ht) (Nat.cast_nonneg _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let s₀ : ℕ := max r₀ (⌊(3 * B + 3) / ε⌋₊ + 1)
  have hs₀_r₀ : r₀ ≤ s₀ := le_max_left _ _
  have hs₀_gt : (3 * B + 3) / ε < (s₀ : ℝ) := by
    have : (⌊(3 * B + 3) / ε⌋₊ : ℝ) + 1 ≤ (s₀ : ℝ) := by exact_mod_cast le_max_right r₀ _
    linarith [Nat.lt_floor_add_one ((3 * B + 3) / ε)]
  have hs₀_eps1 : 1 / ((s₀ : ℝ) + 1) < ε / 3 := by
    have hgt' : 3 * B + 3 < (s₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hs₀_gt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hs₀_eps2 : B / ((s₀ : ℝ) + 1) < ε / 3 := by
    have hgt' : 3 * B + 3 < (s₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hs₀_gt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let P : ℕ := stageStart L (s₀ + 1)
  let N₀ : ℕ := P + ⌊3 * (P : ℝ) * B / ε⌋₊ + 1
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let s : ℕ := stageOf hL N
  have hs_ge : s₀ + 1 ≤ s := by
    by_contra hlt
    have hN_lt : N < P := lt_of_lt_of_le (lt_stageStart_stageOf_succ hL N)
      ((stageStart_strictMono hL).monotone (by omega : s + 1 ≤ s₀ + 1))
    omega
  have hS_le : stageStart L s ≤ N := stageStart_le_stageOf hL N
  have hS_lt : N < stageStart L (s + 1) := lt_stageStart_stageOf_succ hL N
  have hP_le_S : P ≤ stageStart L s := (stageStart_strictMono hL).monotone hs_ge
  let q : ℕ := (N + 1 - stageStart L s) / M s
  let rem : ℕ := (N + 1 - stageStart L s) % M s
  have hrem_lt : rem < M s := Nat.mod_lt _ (hM s)
  have hN1_decomp : N + 1 = stageStart L s + q * M s + rem := by
    have hdm := Nat.div_add_mod (N + 1 - stageStart L s) (M s)
    dsimp only [q, rem]
    rw [Nat.mul_comm] at hdm
    omega
  have hq_le_R : q ≤ R s := by
    have : N + 1 - stageStart L s ≤ L s := by simp only [stageStart] at hS_lt; omega
    have hqM : q * M s ≤ R s * M s := by
      calc q * M s ≤ q * M s + rem := Nat.le_add_right _ _
        _ = M s * q + rem := by rw [Nat.mul_comm]
        _ = N + 1 - stageStart L s := Nat.div_add_mod _ _
        _ ≤ L s := this
    exact Nat.le_of_mul_le_mul_right hqM (hM s)
  let err : ℕ → ℝ := fun i ↦ f (θ i) - I
  have hrewrite : (N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), f (θ i) - I =
      (N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), err i := by
    simp only [err, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN1_pos.ne']
    push_cast
    ring
  have hsplit : ∑ i ∈ Finset.range (N + 1), err i =
      (∑ i ∈ Finset.range P, err i) +
      (∑ t ∈ Finset.Ico (s₀ + 1) s,
        ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i) +
      (∑ i ∈ Finset.Ico (stageStart L s) (stageStart L s + q * M s), err i) +
      (∑ i ∈ Finset.Ico (stageStart L s + q * M s) (N + 1), err i) := by
    have h1 := (Finset.sum_range_add_sum_Ico err (by omega : stageStart L s ≤ N + 1)).symm
    have h2 := (Finset.sum_range_add_sum_Ico err hP_le_S).symm
    have h3 : ∑ i ∈ Finset.Ico P (stageStart L s), err i =
        ∑ t ∈ Finset.Ico (s₀ + 1) s,
          ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i := by
      clear h1 h2
      obtain ⟨d, hd⟩ : ∃ d, s = s₀ + 1 + d := ⟨s - (s₀ + 1), by omega⟩
      have hgen : ∀ k, ∑ i ∈ Finset.Ico P (stageStart L (s₀ + 1 + k)), err i =
          ∑ t ∈ Finset.Ico (s₀ + 1) (s₀ + 1 + k),
            ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i := by
        intro k
        induction k with
        | zero => simp [P]
        | succ k ih =>
          rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ← ih,
            Finset.sum_Ico_consecutive err ((stageStart_strictMono hL).monotone (by omega))
              ((stageStart_strictMono hL).monotone (by omega))]
      rw [hd]
      exact hgen d
    have h4 : ∑ i ∈ Finset.Ico (stageStart L s) (N + 1), err i =
        (∑ i ∈ Finset.Ico (stageStart L s) (stageStart L s + q * M s), err i) +
        (∑ i ∈ Finset.Ico (stageStart L s + q * M s) (N + 1), err i) :=
      (Finset.sum_Ico_consecutive err (by omega) (by omega)).symm
    linarith
  have hblocks_eval : ∀ (t k : ℕ), s₀ ≤ t → k ≤ R t →
      |∑ i ∈ Finset.Ico (stageStart L t) (stageStart L t + k * M t), err i| ≤
        ((k * M t : ℕ) : ℝ) * (ε / 3) := by
    intro t k ht hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc, ← Finset.sum_Ico_consecutive err
        (by omega : stageStart L t ≤ stageStart L t + k * M t)
        (by omega : stageStart L t + k * M t ≤ stageStart L t + k * M t + M t)]
      have hstep :
          ∑ i ∈ Finset.Ico (stageStart L t + k * M t) (stageStart L t + k * M t + M t), err i =
            ∑ j : Fin (M t), (f (block t j) - I) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hdiff : stageStart L t + k * M t + M t - (stageStart L t + k * M t) = M t := by omega
        rw [hdiff, ← Fin.sum_univ_eq_sum_range (fun j ↦ err (stageStart L t + k * M t + j)) (M t)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hltL : k * M t + j.1 < L t := by
          have h1 : (k + 1) * M t ≤ R t * M t := Nat.mul_le_mul_right (M t) hk
          have hj : j.1 < M t := j.2
          dsimp only [L]
          nlinarith
        simp only [err, hθ_block t k j.1 j.2 hltL]
      calc
        |(∑ i ∈ Finset.Ico (stageStart L t) (stageStart L t + k * M t), err i) +
            ∑ i ∈ Finset.Ico (stageStart L t + k * M t) (stageStart L t + k * M t + M t), err i|
          ≤ |∑ i ∈ Finset.Ico (stageStart L t) (stageStart L t + k * M t), err i| +
            |∑ i ∈ Finset.Ico (stageStart L t + k * M t)
              (stageStart L t + k * M t + M t), err i| :=
            abs_add_le _ _
        _ ≤ ((k * M t : ℕ) : ℝ) * (ε / 3) + (M t : ℝ) * (ε / 3) := by
          refine add_le_add (ih (Nat.le_of_succ_le hk)) ?_
          rw [hstep]
          calc
            |∑ j : Fin (M t), (f (block t j) - I)|
              ≤ (M t : ℝ) * (1 / ((t : ℝ) + 1)) := hblock_err t (le_trans hs₀_r₀ ht)
            _ ≤ (M t : ℝ) * (1 / ((s₀ : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right ht 1)
            _ ≤ (M t : ℝ) * (ε / 3) :=
              mul_le_mul_of_nonneg_left hs₀_eps1.le (Nat.cast_nonneg _)
        _ = ((k * M t + M t : ℕ) : ℝ) * (ε / 3) := by push_cast; ring
  have hb_pref : |∑ i ∈ Finset.range P, err i| ≤ (P : ℝ) * B := by
    calc |∑ i ∈ Finset.range P, err i| ≤ ∑ i ∈ Finset.range P, |err i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range P, B := Finset.sum_le_sum fun i _ ↦ hf_bound (θ i)
      _ = (P : ℝ) * B := by simp
  have hb_mid :
      |∑ t ∈ Finset.Ico (s₀ + 1) s,
        ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i| ≤
        ((stageStart L s - P : ℕ) : ℝ) * (ε / 3) := by
    calc
      |∑ t ∈ Finset.Ico (s₀ + 1) s,
          ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i|
        ≤ ∑ t ∈ Finset.Ico (s₀ + 1) s,
            |∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Ico (s₀ + 1) s, ((L t : ℕ) : ℝ) * (ε / 3) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_ge : s₀ ≤ t := by have := (Finset.mem_Ico.mp ht).1; omega
        exact hblocks_eval t (R t) ht_ge le_rfl
      _ = ((∑ t ∈ Finset.Ico (s₀ + 1) s, L t : ℕ) : ℝ) * (ε / 3) := by
        rw [← Finset.sum_mul, Nat.cast_sum]
      _ = ((stageStart L s - P : ℕ) : ℝ) * (ε / 3) := by
        congr 2
        obtain ⟨d, hd⟩ : ∃ d, s = s₀ + 1 + d := ⟨s - (s₀ + 1), by omega⟩
        have hgen : ∀ k, ∑ t ∈ Finset.Ico (s₀ + 1) (s₀ + 1 + k), L t =
            stageStart L (s₀ + 1 + k) - P := by
          intro k
          induction k with
          | zero => simp [P]
          | succ k ih =>
            rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
            have : P ≤ stageStart L (s₀ + 1 + k) := (stageStart_strictMono hL).monotone (by omega)
            simp only [stageStart]; omega
        rw [hd]
        exact hgen d
  have hb_cur := hblocks_eval s q (by omega) hq_le_R
  have hb_rem :
      |∑ i ∈ Finset.Ico (stageStart L s + q * M s) (N + 1), err i| ≤ (M s : ℝ) * B := by
    calc
      |∑ i ∈ Finset.Ico (stageStart L s + q * M s) (N + 1), err i|
        ≤ ∑ i ∈ Finset.Ico (stageStart L s + q * M s) (N + 1), |err i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico (stageStart L s + q * M s) (N + 1), B :=
        Finset.sum_le_sum fun i _ ↦ hf_bound (θ i)
      _ = ((N + 1 - (stageStart L s + q * M s) : ℕ) : ℝ) * B := by simp
      _ ≤ (M s : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (by omega : N + 1 - (stageStart L s + q * M s) ≤ M s)
  have ht1 : (P : ℝ) * B / ((N : ℝ) + 1) < ε / 3 := by
    have hgt : 3 * (P : ℝ) * B / ε < (N : ℝ) + 1 := by
      have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      dsimp [N₀] at hN'; push_cast at hN'
      linarith [Nat.lt_floor_add_one (3 * (P : ℝ) * B / ε)]
    have hgt' : 3 * (P : ℝ) * B < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hgt
    rw [div_lt_iff₀ hN1_pos]; linarith
  have ht2 : (((stageStart L s - P) + q * M s : ℕ) : ℝ) * (ε / 3) / ((N : ℝ) + 1) ≤ ε / 3 := by
    rw [div_le_iff₀ hN1_pos]
    have hleR : (((stageStart L s - P) + q * M s : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (by omega : (stageStart L s - P) + q * M s ≤ N + 1)
    nlinarith
  have ht3 : (M s : ℝ) * B / ((N : ℝ) + 1) < ε / 3 := by
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hS_le' : stageStart L (s' + 1) ≤ N := hs' ▸ hS_le
    have hs_ge' : s₀ + 1 ≤ s' + 1 := hs' ▸ hs_ge
    rw [hs']
    have hN_ge_L : (s' + 1) * M (s' + 1) ≤ N + 1 := by
      have h1 : L s' ≤ stageStart L (s' + 1) := by simp [stageStart]
      have h2 : (s' + 1) * M (s' + 1) ≤ R s' * M s' := by
        rw [hR s']; simpa using Nat.mul_le_mul_left ((s' + 1) * M (s' + 1)) (hM s')
      exact le_trans h2 (le_trans h1 (by omega))
    have hN_ge_s0 : ((s₀ : ℝ) + 1) * (M (s' + 1) : ℝ) ≤ (N : ℝ) + 1 := by
      have hle2 : (((s₀ + 1) * M (s' + 1) : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast le_trans (Nat.mul_le_mul_right _ hs_ge') hN_ge_L
      push_cast at hle2; exact hle2
    rw [div_lt_iff₀ hN1_pos]
    have hMs_pos : (0 : ℝ) < (M (s' + 1) : ℝ) := Nat.cast_pos.mpr (hM _)
    have h2' : B < (ε / 3) * ((s₀ : ℝ) + 1) := (div_lt_iff₀ (by positivity)).mp hs₀_eps2
    nlinarith
  rw [hrewrite, abs_mul, abs_inv, abs_of_pos hN1_pos, ← div_eq_inv_mul, hsplit]
  have ha1 := abs_add_le
    ((∑ i ∈ Finset.range P, err i) +
      (∑ t ∈ Finset.Ico (s₀ + 1) s,
        ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i) +
      (∑ i ∈ Finset.Ico (stageStart L s) (stageStart L s + q * M s), err i))
    (∑ i ∈ Finset.Ico (stageStart L s + q * M s) (N + 1), err i)
  have ha2 := abs_add_le
    ((∑ i ∈ Finset.range P, err i) +
      (∑ t ∈ Finset.Ico (s₀ + 1) s,
        ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i))
    (∑ i ∈ Finset.Ico (stageStart L s) (stageStart L s + q * M s), err i)
  have ha3 := abs_add_le
    (∑ i ∈ Finset.range P, err i)
    (∑ t ∈ Finset.Ico (s₀ + 1) s,
      ∑ i ∈ Finset.Ico (stageStart L t) (stageStart L (t + 1)), err i)
  rw [div_lt_iff₀ hN1_pos] at ht1 ht3 ⊢
  rw [div_le_iff₀ hN1_pos] at ht2
  push_cast at ht2 hb_cur
  linarith

/-- For any Borel probability measure `μ` on a nonempty compact metric space `X`, there exists a
sequence `θ : ℕ → X` whose empirical averages `(N + 1)⁻¹ ∑_{i ≤ N} g (θ i)` converge to
`∫ x, g x ∂μ` for every continuous function `g : C(X, ℝ)`. -/
theorem exists_seq_tendsto_cesaro_integral
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    ∃ θ : ℕ → X, ∀ g : C(X, ℝ),
      Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), g (θ i))
        atTop (nhds (∫ x, g x ∂(μ : Measure X))) := by
  classical
  have : Nonempty C(X, ℝ) := ⟨ContinuousMap.const X 0⟩
  let u : ℕ → C(X, ℝ) := TopologicalSpace.denseSeq C(X, ℝ)
  have hu_dense : DenseRange u := TopologicalSpace.denseRange_denseSeq C(X, ℝ)
  have hstep : ∀ s : ℕ, ∃ (M : ℕ) (block : Fin M → X), 0 < M ∧
      ∀ r : Fin (s + 1),
        |(M : ℝ)⁻¹ * ∑ j : Fin M, u r.1 (block j) - ∫ x, u r.1 x ∂(μ : Measure X)| <
          1 / ((s : ℝ) + 1) := fun s ↦
    exists_finite_dirac_average_approx μ (fun r : Fin (s + 1) ↦ u r.1) (by positivity)
  let M : ℕ → ℕ := fun s ↦ (hstep s).choose
  have hM : ∀ s, 0 < M s := fun s ↦ (hstep s).choose_spec.choose_spec.1
  let block : ∀ s, Fin (M s) → X := fun s ↦ (hstep s).choose_spec.choose
  have hblock : ∀ s (r : Fin (s + 1)),
      |(M s : ℝ)⁻¹ * ∑ j : Fin (M s), u r.1 (block s j) - ∫ x, u r.1 x ∂(μ : Measure X)| ≤
        1 / ((s : ℝ) + 1) := fun s r ↦ ((hstep s).choose_spec.choose_spec.2 r).le
  let R : ℕ → ℕ := fun s ↦ (s + 1) * M (s + 1)
  let L : ℕ → ℕ := fun s ↦ R s * M s
  have hL : ∀ s, 0 < L s := fun s ↦
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s) (hM (s + 1))) (hM s)
  let θ : ℕ → X := fun i ↦
    let s := stageOf hL i
    block s ⟨(i - stageStart L s) % M s, Nat.mod_lt _ (hM s)⟩
  refine ⟨θ, fun g ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := Metric.denseRange_iff.mp hu_dense g (ε / 3) (by positivity)
  have hpt : ∀ x, |g x - u r x| ≤ ε / 3 := fun x ↦ by
    have h1 : ‖(g - u r) x‖ ≤ ‖g - u r‖ := (g - u r).norm_coe_le_norm x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
    exact h1.trans hr.le
  have hu_tendsto := cesaro_tendsto_of_blocks hM (fun _ ↦ rfl) block (u r)
    (∫ x, u r x ∂(μ : Measure X)) r fun s hs ↦ hblock s ⟨r, Nat.lt_succ_of_le hs⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu_tendsto (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have havg_diff :
      |(N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), g (θ i) -
        (N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), u r (θ i)| ≤ ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hN1_pos]
    calc
      ((N : ℝ) + 1)⁻¹ * |∑ i ∈ Finset.range (N + 1), (g (θ i) - u r (θ i))|
        ≤ ((N : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (N + 1), |g (θ i) - u r (θ i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((N : ℝ) + 1)⁻¹ * ∑ _ ∈ Finset.range (N + 1), (ε / 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt (θ i)) (by positivity)
      _ = ε / 3 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hN1_pos.ne']
  have hint_diff :
      |(∫ x, u r x ∂(μ : Measure X)) - ∫ x, g x ∂(μ : Measure X)| ≤ ε / 3 := by
    have hg_int : Integrable g (μ : Measure X) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    have hur_int : Integrable (u r) (μ : Measure X) :=
      (u r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (u r))
    rw [← integral_sub hur_int hg_int, ← Real.norm_eq_abs]
    calc
      ‖∫ x, (u r x - g x) ∂(μ : Measure X)‖
        ≤ ∫ x, ‖u r x - g x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 3) ∂(μ : Measure X) := by
        refine integral_mono (hur_int.sub hg_int).norm (integrable_const _) fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hpt x
      _ = ε / 3 := by simp
  have hmid := hN₀ N hN
  rw [Real.dist_eq] at hmid ⊢
  have htri1 := abs_sub_le
    ((N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), g (θ i))
    ((N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), u r (θ i))
    (∫ x, g x ∂(μ : Measure X))
  have htri2 := abs_sub_le
    ((N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), u r (θ i))
    (∫ x, u r x ∂(μ : Measure X))
    (∫ x, g x ∂(μ : Measure X))
  linarith

/-- The `1..N` Cesàro indexing variant of `exists_seq_tendsto_cesaro_integral`: there exists a
sequence `θ : ℕ → X` such that `(N : ℝ)⁻¹ ∑_{i = 1}^N g (θ i) → ∫ x, g x ∂μ` for every
`g : C(X, ℝ)`. -/
theorem exists_seq_tendsto_cesaro_integral_Icc
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    ∃ θ : ℕ → X, ∀ g : C(X, ℝ),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, g (θ i))
        atTop (nhds (∫ x, g x ∂(μ : Measure X))) := by
  obtain ⟨θ, hθ⟩ := exists_seq_tendsto_cesaro_integral μ
  refine ⟨θ, fun g ↦ ?_⟩
  let I : ℝ := ∫ x, g x ∂(μ : Measure X)
  let a : ℕ → ℝ := fun N ↦ (N + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), g (θ i)
  have ha : Tendsto a atTop (nhds I) := hθ g
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * g (θ 0)) atTop (nhds 0) := by
    simpa using hinv.mul_const (g (θ 0))
  have hlim : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) / (N : ℝ)) * a N - (N : ℝ)⁻¹ * g (θ 0))
      atTop (nhds (1 * I - 0)) := (hratio.mul ha).sub hzero
  rw [one_mul, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hrange : ∑ i ∈ Finset.range (N + 1), g (θ i) =
      g (θ 0) + ∑ i ∈ Finset.Icc 1 N, g (θ i) := by
    rw [hset, Finset.sum_insert (by simp)]
  dsimp [a]
  rw [hrange]
  field_simp [hN0, hN1]
  ring

end CesaroEmpiricalSequence

/-! ### 3. Joint Invariant Probability Measure for a Commuting Finite Group -/

section CommutingGroupInvariance

/-- On a nonempty compact metric Borel space `X`, if a finite set `F` of continuous self-maps forms
a group under composition and commutes with a continuous self-map `φ`, then there exists a Borel
probability measure on `X` invariant under both `φ` and every element of `F`. -/
theorem exists_invariantProbMeasure_of_finite_commuting
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (F : Set (X → X)) (hF_fin : F.Finite) (hF_id : id ∈ F)
    (hF_cont : ∀ f ∈ F, Continuous f) (hF_comp : ∀ f ∈ F, ∀ g ∈ F, f ∘ g ∈ F)
    (hF_inv : ∀ f ∈ F, ∃ f' ∈ F, f' ∘ f = id ∧ f ∘ f' = id)
    (φ : X → X) (hφ : Continuous φ) (hcomm : ∀ f ∈ F, φ ∘ f = f ∘ φ) :
    ∃ μ : ProbabilityMeasure X,
      (∀ f ∈ F, MeasurePreserving f (μ : Measure X) (μ : Measure X)) ∧
      MeasurePreserving φ (μ : Measure X) (μ : Measure X) := by
  classical
  obtain ⟨ν, hν⟩ := Dynamics.nonempty_invariantProbMeasures hφ
  rw [Dynamics.mem_invariantProbMeasures_iff] at hν
  let S : Finset (X → X) := hF_fin.toFinset
  have hid_mem : id ∈ S := hF_fin.mem_toFinset.mpr hF_id
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨id, hid_mem⟩
  have hS_card_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  let w : ENNReal := ENNReal.ofReal (S.card : ℝ)⁻¹
  let μ₀ : Measure X := w • ∑ g ∈ S, (ν : Measure X).map g
  have hsum_eval : ∀ (T : Finset (X → X)) (A : Set X),
      (∑ g ∈ T, (ν : Measure X).map g) A = ∑ g ∈ T, ((ν : Measure X).map g) A := by
    intro T A
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, smul_eq_mul, hsum_eval]
    have hsum_one : ∑ g ∈ S, ((ν : Measure X).map g) Set.univ = (S.card : ENNReal) := by
      calc
        ∑ g ∈ S, ((ν : Measure X).map g) Set.univ = ∑ _ ∈ S, (1 : ENNReal) := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hg_meas : Measurable g := (hF_cont g (hF_fin.mem_toFinset.mp hg)).measurable
          rw [Measure.map_apply hg_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
        _ = (S.card : ENNReal) := by simp
    rw [hsum_one]
    dsimp [w]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hS_card_ne,
      ENNReal.ofReal_one]
  let μ : ProbabilityMeasure X := ⟨μ₀, hμ₀_prob⟩
  refine ⟨μ, fun f hf ↦ ?_, ?_⟩
  · have hf_meas : Measurable f := (hF_cont f hf).measurable
    refine ⟨hf_meas, ?_⟩
    change μ₀.map f = μ₀
    dsimp only [μ₀]
    have hmap_sum :
        (∑ g ∈ S, (ν : Measure X).map g).map f = ∑ g ∈ S, ((ν : Measure X).map g).map f := by
      refine Measure.map_finset_sum ?_
      exact hf_meas.aemeasurable
    rw [Measure.map_smul, hmap_sum]
    · congr 1
      refine Finset.sum_bij (fun g _ ↦ f ∘ g) ?_ ?_ ?_ ?_
      · intro g hg
        exact hF_fin.mem_toFinset.mpr (hF_comp f hf g (hF_fin.mem_toFinset.mp hg))
      · intro g₁ _ g₂ _ heq
        obtain ⟨f', _, hf'f, _⟩ := hF_inv f hf
        calc
          g₁ = id ∘ g₁ := rfl
          _ = (f' ∘ f) ∘ g₁ := by rw [hf'f]
          _ = f' ∘ (f ∘ g₁) := rfl
          _ = f' ∘ (f ∘ g₂) := by rw [heq]
          _ = (f' ∘ f) ∘ g₂ := rfl
          _ = id ∘ g₂ := by rw [hf'f]
          _ = g₂ := rfl
      · intro h hh
        obtain ⟨f', hf', _, hff'⟩ := hF_inv f hf
        refine ⟨f' ∘ h, hF_fin.mem_toFinset.mpr (hF_comp f' hf' h (hF_fin.mem_toFinset.mp hh)), ?_⟩
        calc
          f ∘ (f' ∘ h) = (f ∘ f') ∘ h := rfl
          _ = id ∘ h := by rw [hff']
          _ = h := rfl
      · intro g hg
        have hg_meas : Measurable g := (hF_cont g (hF_fin.mem_toFinset.mp hg)).measurable
        exact Measure.map_map hf_meas hg_meas
    · exact hf_meas.aemeasurable
  · have hφ_meas : Measurable φ := hφ.measurable
    refine ⟨hφ_meas, ?_⟩
    change μ₀.map φ = μ₀
    dsimp only [μ₀]
    have hmap_sum :
        (∑ g ∈ S, (ν : Measure X).map g).map φ = ∑ g ∈ S, ((ν : Measure X).map g).map φ := by
      refine Measure.map_finset_sum ?_
      exact hφ_meas.aemeasurable
    rw [Measure.map_smul, hmap_sum]
    · congr 1
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hgF : g ∈ F := hF_fin.mem_toFinset.mp hg
      have hg_meas : Measurable g := (hF_cont g hgF).measurable
      rw [Measure.map_map hφ_meas hg_meas, hcomm g hgF, ← Measure.map_map hg_meas hφ_meas,
        hν.map_eq]
    · exact hφ_meas.aemeasurable

end CommutingGroupInvariance

end Papers.arxiv_2004_09260
