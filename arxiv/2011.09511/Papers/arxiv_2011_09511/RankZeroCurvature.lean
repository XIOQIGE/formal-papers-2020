module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09511.ParallelAndInvariance

/-!
# Singularities of Rank 0: Curvatures and Parallel Smoothability

Formalizes the first part of Section 5 of T. A. Medina-Tejeda, *Extendibility and boundedness of
invariants on singularities of wavefronts* (`arXiv:2011.09511v2`):

- **Proposition 5.1 (`\label{propc2}`)**: vanishing of `(k_{1Ω}(p), k_{2Ω}(p))`, divergence of
  `|K|`, `|k₁|`, `|k₂|`, continuous extension of `1/k₁` and `1/k₂` (`C^∞` away from rank-0
  singularities and umbilical points), and smooth extension of `1/k₁ + 1/k₂ = 2 H_Ω / K_Ω`
  near a rank-0 singular point `p` of a proper wavefront.
- **Theorem 5.1 (`\label{p2}`)**: four-way equivalence at a rank-0 singularity between
  parallel smoothability, `λ_Ω K_Ω ≥ 0` with `H_Ω` sign-constant on a neighborhood `V`,
  divergence `K → +∞` with `H → ±∞`, and simultaneous divergence `k₁, k₂ → +∞` or `→ -∞`.
- **Corollary 5.1 (`\label{app2}`)**: when `p` is an isolated rank-0 singularity on a wavefront,
  parallel smoothability at `p` is equivalent to `λ_Ω K_Ω ≥ 0` on a neighborhood of `p`.
- **Corollary 5.2 (repaired index assignment)**: on a proper wavefront parallelly smoothable at a
  rank-0 singularity `p`, when `H_Ω ≤ 0` (resp. `H_Ω ≥ 0`) on a neighborhood `V` of `p`, `k₂`
  (resp. `k₁`) admits a `C^∞` extension off rank-0 singularities and umbilical points (and off
  `Σ(x)_0` when `V \ Σ(x)` is umbilic-free), while `|k₁|` (resp. `|k₂|`) diverges with uniform
  sign at every singular point in `V`.

Boundedness and smooth extendibility of the mean curvature `H` near rank-0 singularities
(Propositions 5.2, 5.3, and 5.4) are formalized in
`Papers.arxiv_2011_09511.RankZeroMeanCurvature`.

## Main declarations

- `Papers.arxiv_2011_09511.prop_5_1`
- `Papers.arxiv_2011_09511.parallellySmoothableAt_rankZero_tfae`
- `Papers.arxiv_2011_09511.parallellySmoothableAt_isolatedRankZero_iff`
- `Papers.arxiv_2011_09511.rankZeroSingularSet`
- `Papers.arxiv_2011_09511.relUmbilicalSet`
- `Papers.arxiv_2011_09511.parallellySmoothableAt_rankZero_principalCurvs`

## Formalization notes

In `Extendibility.tex` Corollary 5.2(1), the parenthetical swaps `k₁` and `k₂` (`H_Ω ≤ 0` forces
`k_{1Ω} < 0` and `k_{2Ω} = 0` at rank-1 points, so `k₂` extends smoothly and `|k₁|` diverges).
Corollary 5.2 here formalizes the corrected index assignment (see `README.md`).
-/

@[expose] public section

open Filter Function InnerProductGeometry Matrix Metric Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Algebraic, Analytic, and Topological Helpers -/

private lemma tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U)
    {q : ℝ²} (hq : q ∈ U) :
    tmbRelPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q =
      tmbDensity x w q * tmbRelCurv w q := by
  rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]
  have hsq : √(tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q) ^ 2 =
      tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q :=
    Real.sq_sqrt (hw.sq_tmbRelMeanCurv_sub_nonneg hq)
  linear_combination -hsq

private lemma tmbRelPrincipalCurv1_add_tmbRelPrincipalCurv2 (x : ℝ² → ℝ³)
    (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) :
    tmbRelPrincipalCurv1 x w q + tmbRelPrincipalCurv2 x w q = 2 * tmbRelMeanCurv x w q := by
  rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]; ring

private lemma tmbPrincipalCurv1_mul_tmbPrincipalCurv2 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U \ singularSet x) :
    tmbPrincipalCurv1 x w q * tmbPrincipalCurv2 x w q = tmbGaussCurv x w q := by
  have hlam : tmbDensity x w q ≠ 0 :=
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hq.1
  obtain ⟨hk1, hk2⟩ := relPrincipalCurv_eq_mul_on_regular hw hq
  have hK := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).1
  rw [hk1, hk2, hK] at hprod
  have h1 : tmbDensity x w q * (tmbDensity x w q * (tmbPrincipalCurv1 x w q *
      tmbPrincipalCurv2 x w q)) = tmbDensity x w q * (tmbDensity x w q * tmbGaussCurv x w q) := by
    linear_combination hprod
  exact mul_left_cancel₀ hlam (mul_left_cancel₀ hlam h1)

/-- On regular points `U \ Σ(x)`, `k₁ + k₂ = 2 H`. -/
lemma tmbPrincipalCurv1_add_tmbPrincipalCurv2 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U \ singularSet x) :
    tmbPrincipalCurv1 x w q + tmbPrincipalCurv2 x w q = 2 * tmbMeanCurv x w q := by
  have hlam : tmbDensity x w q ≠ 0 :=
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hsum := tmbRelPrincipalCurv1_add_tmbRelPrincipalCurv2 x w q
  obtain ⟨hk1, hk2⟩ := relPrincipalCurv_eq_mul_on_regular hw hq
  have hH := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).2
  rw [hk1, hk2, hH] at hsum
  have h1 : tmbDensity x w q * (tmbPrincipalCurv1 x w q + tmbPrincipalCurv2 x w q) =
      tmbDensity x w q * (2 * tmbMeanCurv x w q) := by
    linear_combination hsum
  exact mul_left_cancel₀ hlam h1

/-- Reciprocal principal curvature identities at regular points where `K_Ω ≠ 0`. -/
lemma tmbPrincipalCurv_inv_identities {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U \ singularSet x)
    (hK : tmbRelCurv w q ≠ 0) :
    tmbPrincipalCurv1 x w q ≠ 0 ∧ tmbPrincipalCurv2 x w q ≠ 0 ∧
      (tmbPrincipalCurv1 x w q)⁻¹ = tmbRelPrincipalCurv2 x w q / tmbRelCurv w q ∧
      (tmbPrincipalCurv2 x w q)⁻¹ = tmbRelPrincipalCurv1 x w q / tmbRelCurv w q ∧
      (tmbPrincipalCurv1 x w q)⁻¹ + (tmbPrincipalCurv2 x w q)⁻¹ =
        2 * tmbRelMeanCurv x w q / tmbRelCurv w q := by
  have hlam : tmbDensity x w q ≠ 0 :=
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hq.1
  obtain ⟨hk1_rel, hk2_rel⟩ := relPrincipalCurv_eq_mul_on_regular hw hq
  have hmul1 : tmbPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q = tmbRelCurv w q :=
    mul_left_cancel₀ hlam (by linear_combination hprod - hk1_rel * tmbRelPrincipalCurv2 x w q)
  have hmul2 : tmbPrincipalCurv2 x w q * tmbRelPrincipalCurv1 x w q = tmbRelCurv w q :=
    mul_left_cancel₀ hlam (by linear_combination hprod - hk2_rel * tmbRelPrincipalCurv1 x w q)
  have hk1_ne : tmbPrincipalCurv1 x w q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmul1; exact hK hmul1.symm
  have hk2_ne : tmbPrincipalCurv2 x w q ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmul2; exact hK hmul2.symm
  have hinv1 : (tmbPrincipalCurv1 x w q)⁻¹ = tmbRelPrincipalCurv2 x w q / tmbRelCurv w q := by
    rw [eq_div_iff hK, ← hmul1, ← mul_assoc, inv_mul_cancel₀ hk1_ne, one_mul]
  have hinv2 : (tmbPrincipalCurv2 x w q)⁻¹ = tmbRelPrincipalCurv1 x w q / tmbRelCurv w q := by
    rw [eq_div_iff hK, ← hmul2, ← mul_assoc, inv_mul_cancel₀ hk2_ne, one_mul]
  refine ⟨hk1_ne, hk2_ne, hinv1, hinv2, ?_⟩
  rw [hinv1, hinv2, ← add_div, add_comm, tmbRelPrincipalCurv1_add_tmbRelPrincipalCurv2]

private lemma parallel_charPoly_factored {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U)
    (hK : tmbRelCurv w q ≠ 0) (l : ℝ) :
    tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q =
      tmbRelCurv w q *
        (l - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) *
        (l - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) := by
  have hsum := tmbRelPrincipalCurv1_add_tmbRelPrincipalCurv2 x w q
  have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hq
  have h1 : tmbRelCurv w q *
      (l - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) *
      (l - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) =
      l ^ 2 * tmbRelCurv w q -
        (tmbRelPrincipalCurv1 x w q + tmbRelPrincipalCurv2 x w q) * l +
        tmbRelPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q / tmbRelCurv w q := by
    field_simp [hK]
    ring
  rw [h1, hsum, hprod, mul_div_cancel_right₀ _ hK]
  ring

/-- Two continuous functions on `V` agreeing on a dense subset `S ⊆ V` agree on all of `V`. -/
lemma eqOn_of_dense_subset {f g : ℝ² → ℝ} {V S : Set ℝ²}
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hdense : V ⊆ closure S) (hsub : S ⊆ V) (heq : EqOn f g S) : EqOn f g V := by
  intro q hqV
  have : NeBot (𝓝[S] q) := mem_closure_iff_nhdsWithin_neBot.mp (hdense hqV)
  exact tendsto_nhds_unique ((hf.continuousWithinAt hqV).mono_left (nhdsWithin_mono q hsub))
    (((hg.continuousWithinAt hqV).mono_left (nhdsWithin_mono q hsub)).congr'
      (eventually_nhdsWithin_of_forall fun _ hr ↦ (heq hr).symm))

/-- A pointwise inequality between continuous functions on `V` extends from a dense subset `S`. -/
lemma leOn_of_dense_subset {f g : ℝ² → ℝ} {V S : Set ℝ²}
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hdense : V ⊆ closure S) (hsub : S ⊆ V) (hle : ∀ q ∈ S, f q ≤ g q) :
    ∀ q ∈ V, f q ≤ g q := by
  intro q hqV
  have : NeBot (𝓝[S] q) := mem_closure_iff_nhdsWithin_neBot.mp (hdense hqV)
  exact le_of_tendsto_of_tendsto ((hf.continuousWithinAt hqV).mono_left (nhdsWithin_mono q hsub))
    ((hg.continuousWithinAt hqV).mono_left (nhdsWithin_mono q hsub))
    (eventually_nhdsWithin_of_forall hle)

/-- Smoothness of `det I_Ω` on `U` for a tangent moving base `w`. -/
lemma contDiffOn_tmbFirstForm_det {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) :
    ContDiffOn ℝ ∞ (fun q ↦ (tmbFirstForm w q).det) U := by
  have heq : (fun q ↦ (tmbFirstForm w q).det) = fun q ↦
      tmbFirstForm w q 0 0 * tmbFirstForm w q 1 1 -
      tmbFirstForm w q 0 1 * tmbFirstForm w q 1 0 := by
    funext q; simp [Matrix.det_fin_two]
  rw [heq]
  exact ((hw.contDiffOn_tmbFirstForm_entry 0 0).mul
    (hw.contDiffOn_tmbFirstForm_entry 1 1)).sub
    ((hw.contDiffOn_tmbFirstForm_entry 0 1).mul
      (hw.contDiffOn_tmbFirstForm_entry 1 0))

/-- The open locus `{q ∈ V | 0 < K_Ω(q) * K_Ω(p)}` inside an open set `V ⊆ U`. -/
lemma isOpen_inter_relCurv_mul_pos {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U V : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hV : IsOpen V) (hVU : V ⊆ U) (p : ℝ²) :
    IsOpen {q ∈ V | 0 < tmbRelCurv w q * tmbRelCurv w p} := by
  have heq : {q ∈ V | 0 < tmbRelCurv w q * tmbRelCurv w p} =
      V ∩ (fun q ↦ tmbRelCurv w q * tmbRelCurv w p) ⁻¹' Ioi 0 := by
    ext q; simp
  rw [heq]
  exact ((hw.contDiffOn_tmbRelCurv.mul contDiffOn_const).continuousOn.mono
    hVU).isOpen_inter_preimage hV isOpen_Ioi

/-! ### 2. Proposition 5.1 (`\label{propc2}`): Curvatures at Rank-0 Singularities -/

/-- **Proposition 5.1 (`\label{propc2}`)**: at a rank-0 singular point `p ∈ U ∩ Σ(x)` of a
proper wavefront `(x, w)` on `U`:
1. `(k_{1Ω}(p), k_{2Ω}(p)) = (0, 0)`;
2. `lim_{(u,v) → p} |K| = +∞` along `U \ Σ(x)`;
3. on the open neighborhood `V = {q ∈ U | K_Ω(q) ≠ 0}` of `p`, `k_{2Ω} / K_Ω` (resp. `k_{1Ω} / K_Ω`)
   is continuous on `V`, agrees with `1/k₁` (resp. `1/k₂`) on `V \ Σ(x)`, and is `C^∞` at every
   `q ∈ V` with `H_Ω(q)² - λ_Ω(q) K_Ω(q) > 0` (in particular at every rank-1 singular point and
   every non-umbilical regular point in `V`);
4. `lim_{(u,v) → p} |k₁| = +∞` and `lim_{(u,v) → p} |k₂| = +∞` along `U \ Σ(x)`;
5. `1/k₁ + 1/k₂` admits the `C^∞` extension `2 H_Ω / K_Ω` on `V`. -/
theorem prop_5_1 {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk0 : IsRankZeroSingularPoint x p) :
    (tmbRelPrincipalCurv1 x w p = 0 ∧ tmbRelPrincipalCurv2 x w p = 0) ∧
    Tendsto (fun q ↦ |tmbGaussCurv x w q|) (𝓝[U \ singularSet x] p) atTop ∧
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ (∀ q ∈ V, tmbRelCurv w q ≠ 0) ∧
      ContinuousOn (fun q ↦ tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) V ∧
      ContinuousOn (fun q ↦ tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) V ∧
      (∀ q ∈ V \ singularSet x,
        tmbRelPrincipalCurv2 x w q / tmbRelCurv w q = (tmbPrincipalCurv1 x w q)⁻¹ ∧
        tmbRelPrincipalCurv1 x w q / tmbRelCurv w q = (tmbPrincipalCurv2 x w q)⁻¹) ∧
      (∀ q ∈ V, 0 < tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q →
        ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv2 x w r / tmbRelCurv w r) q ∧
        ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv1 x w r / tmbRelCurv w r) q) ∧
      (∀ q ∈ V ∩ singularSet x, IsRankOneSingularPoint x q →
        ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv2 x w r / tmbRelCurv w r) q ∧
        ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv1 x w r / tmbRelCurv w r) q) ∧
      (∀ q ∈ V \ singularSet x, tmbMeanCurv x w q ^ 2 ≠ tmbGaussCurv x w q →
        ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv2 x w r / tmbRelCurv w r) q ∧
        ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv1 x w r / tmbRelCurv w r) q)) ∧
    (Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[U \ singularSet x] p) atTop ∧
      Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[U \ singularSet x] p) atTop) ∧
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
      HasSmoothExtensionOn (fun q ↦ (tmbPrincipalCurv1 x w q)⁻¹ + (tmbPrincipalCurv2 x w q)⁻¹)
        (singularSet x) V) := by
  have hw := hf.1.1
  have : NeBot (𝓝[U \ singularSet x] p) := hf.1.nhdsWithin_reg_neBot hp.1
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hp.1).not.mp fun h ↦ h.2 hp.2)
  obtain ⟨hH0, hKne⟩ := (isFrontNear_rankZero_iff hw hp.1 hp.2).mp
    ⟨U, hw.isOpen, hp.1, Subset.rfl, hf.2, hrk0⟩
  have hk1_0 : tmbRelPrincipalCurv1 x w p = 0 := by
    rw [tmbRelPrincipalCurv1_def, hH0, hlam0]; simp
  have hk2_0 : tmbRelPrincipalCurv2 x w p = 0 := by
    rw [tmbRelPrincipalCurv2_def, hH0, hlam0]; simp
  have hlam_cont : ContinuousAt (tmbDensity x w) p :=
    hw.contDiffOn_tmbDensity.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  have hK_cont : ContinuousAt (tmbRelCurv w) p :=
    hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hK_div : Tendsto (fun q ↦ |tmbGaussCurv x w q|) (𝓝[U \ singularSet x] p) atTop := by
    refine (tendsto_abs_div_atTop_of_ne_zero hK_cont hKne hlam_cont hlam0 hlam_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).1, mul_div_cancel_left₀ _ (hlam_ne q hq)]
  let V : Set ℝ² := {q ∈ U | tmbRelCurv w q ≠ 0}
  have hV_open : IsOpen V :=
    hw.contDiffOn_tmbRelCurv.continuousOn.isOpen_inter_preimage hw.isOpen isOpen_compl_singleton
  have hpV : p ∈ V := ⟨hp.1, hKne⟩
  have hVU : V ⊆ U := fun _ hq ↦ hq.1
  let Δ : ℝ² → ℝ := fun q ↦ tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q
  have hΔ_cd : ContDiffOn ℝ ∞ Δ U :=
    (hw.contDiffOn_tmbRelMeanCurv.pow 2).sub
      (hw.contDiffOn_tmbDensity.mul hw.contDiffOn_tmbRelCurv)
  have hquot2_cont : ContinuousOn (fun q ↦ tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) V :=
    ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.add hΔ_cd.continuousOn.sqrt).mono hVU).div
      (hw.contDiffOn_tmbRelCurv.continuousOn.mono hVU) fun q hq ↦ hq.2
  have hquot1_cont : ContinuousOn (fun q ↦ tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) V :=
    ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.sub hΔ_cd.continuousOn.sqrt).mono hVU).div
      (hw.contDiffOn_tmbRelCurv.continuousOn.mono hVU) fun q hq ↦ hq.2
  have hsmooth_of_disc : ∀ q ∈ V, 0 < Δ q →
      ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv2 x w r / tmbRelCurv w r) q ∧
      ContDiffAt ℝ ∞ (fun r ↦ tmbRelPrincipalCurv1 x w r / tmbRelCurv w r) q := by
    intro q hq hΔq
    have hopen := hw.isOpen.mem_nhds hq.1
    have hH_at := hw.contDiffOn_tmbRelMeanCurv.contDiffAt hopen
    have hK_at := hw.contDiffOn_tmbRelCurv.contDiffAt hopen
    have hsqrt_at := (hΔ_cd.contDiffAt hopen).sqrt hΔq.ne'
    exact ⟨(hH_at.add hsqrt_at).div hK_at hq.2, (hH_at.sub hsqrt_at).div hK_at hq.2⟩
  have hk1_div : Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[U \ singularSet x] p) atTop := by
    have hlim0 : Tendsto (fun q ↦ |tmbRelPrincipalCurv2 x w q / tmbRelCurv w q|)
        (𝓝[U \ singularSet x] p) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun q ↦ |tmbRelPrincipalCurv2 x w q / tmbRelCurv w q|)
            (𝓝[U \ singularSet x] p) (𝓝 |tmbRelPrincipalCurv2 x w p / tmbRelCurv w p|) :=
          (hquot2_cont.continuousAt (hV_open.mem_nhds hpV)).norm.tendsto.mono_left
            nhdsWithin_le_nhds
        rwa [hk2_0, zero_div, abs_zero] at h0
      · filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds hpV), self_mem_nhdsWithin] with
          q hqV hqreg
        have hid := tmbPrincipalCurv_inv_identities hw hqreg hqV.2
        rw [← hid.2.2.1, abs_inv]; exact inv_pos.mpr (abs_pos.mpr hid.1)
    refine (tendsto_inv_nhdsGT_zero.comp hlim0).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds hpV), self_mem_nhdsWithin] with q hqV hqreg
    have hid := tmbPrincipalCurv_inv_identities hw hqreg hqV.2
    simp only [Function.comp_apply, ← hid.2.2.1, abs_inv, inv_inv]
  have hk2_div : Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[U \ singularSet x] p) atTop := by
    have hlim0 : Tendsto (fun q ↦ |tmbRelPrincipalCurv1 x w q / tmbRelCurv w q|)
        (𝓝[U \ singularSet x] p) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun q ↦ |tmbRelPrincipalCurv1 x w q / tmbRelCurv w q|)
            (𝓝[U \ singularSet x] p) (𝓝 |tmbRelPrincipalCurv1 x w p / tmbRelCurv w p|) :=
          (hquot1_cont.continuousAt (hV_open.mem_nhds hpV)).norm.tendsto.mono_left
            nhdsWithin_le_nhds
        rwa [hk1_0, zero_div, abs_zero] at h0
      · filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds hpV), self_mem_nhdsWithin] with
          q hqV hqreg
        have hid := tmbPrincipalCurv_inv_identities hw hqreg hqV.2
        rw [← hid.2.2.2.1, abs_inv]; exact inv_pos.mpr (abs_pos.mpr hid.2.1)
    refine (tendsto_inv_nhdsGT_zero.comp hlim0).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds hpV), self_mem_nhdsWithin] with q hqV hqreg
    have hid := tmbPrincipalCurv_inv_identities hw hqreg hqV.2
    simp only [Function.comp_apply, ← hid.2.2.2.1, abs_inv, inv_inv]
  refine ⟨⟨hk1_0, hk2_0⟩, hK_div,
    ⟨V, hVU, hV_open, hpV, fun _ hq ↦ hq.2, hquot2_cont, hquot1_cont, ?_, hsmooth_of_disc, ?_, ?_⟩,
    ⟨hk1_div, hk2_div⟩,
    ⟨V, hVU, hV_open, hpV, fun q ↦ 2 * tmbRelMeanCurv x w q / tmbRelCurv w q, ?_, ?_⟩⟩
  · intro q hq
    have hid := tmbPrincipalCurv_inv_identities hw ⟨hq.1.1, hq.2⟩ hq.1.2
    exact ⟨hid.2.2.1.symm, hid.2.2.2.1.symm⟩
  · intro q hq hrk1
    have hlamq : tmbDensity x w q = 0 :=
      not_ne_iff.mp
        ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1.1).not.mp fun h ↦ h.2 hq.2)
    have hHq_ne : tmbRelMeanCurv x w q ≠ 0 :=
      (isFrontNear_rankOne_iff hw hq.1.1 hq.2).mp ⟨U, hw.isOpen, hq.1.1, Subset.rfl, hf.2, hrk1⟩
    refine hsmooth_of_disc q hq.1 ?_
    dsimp [Δ]; rw [hlamq, zero_mul, sub_zero]; exact sq_pos_of_ne_zero hHq_ne
  · intro q hq humb
    have hqreg : q ∈ U \ singularSet x := ⟨hq.1.1, hq.2⟩
    have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q hqreg
    have hxq2 : ContDiffAt ℝ 2 x q :=
      (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hq.1.1)).of_le (by simp)
    have hdisc0 := ParametricSurface.sq_meanCurvature_sub_gaussCurvature_nonneg hxq2
    obtain ⟨hKeq, hHeq⟩ := hw.tmbMeanCurv_eq_unitNormal hq.1.1 hlamq
    have hHsq : tmbMeanCurv x w q ^ 2 = ParametricSurface.meanCurvature x q ^ 2 := by
      rw [hHeq]; split_ifs <;> ring
    have hpos_reg : 0 < tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q := by
      rw [hHsq, hKeq] at humb ⊢
      exact lt_of_le_of_ne hdisc0 (sub_ne_zero.mpr humb).symm
    obtain ⟨hKrel, hHrel⟩ := relCurv_and_relMeanCurv_eq_mul_on_regular hw hqreg
    refine hsmooth_of_disc q hq.1 ?_
    dsimp [Δ]
    rw [hHrel, hKrel, show (tmbDensity x w q * tmbMeanCurv x w q) ^ 2 -
      tmbDensity x w q * (tmbDensity x w q * tmbGaussCurv x w q) =
      tmbDensity x w q ^ 2 * (tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) by ring]
    exact mul_pos (sq_pos_of_ne_zero hlamq) hpos_reg
  · exact (contDiffOn_const.mul (hw.contDiffOn_tmbRelMeanCurv.mono hVU)).div
      (hw.contDiffOn_tmbRelCurv.mono hVU) fun q hq ↦ hq.2
  · intro q hq
    exact (tmbPrincipalCurv_inv_identities hw ⟨hq.1.1, hq.2⟩ hq.1.2).2.2.2.2.symm

/-! ### 3. Theorem 5.1 (`\label{p2}`) and Corollary 5.1 (`\label{app2}`) -/

private lemma isParallellySmoothableAt_rankZero_iff_sign {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hp : p ∈ U ∩ singularSet x) (hrk0 : IsRankZeroSingularPoint x p) :
    IsParallellySmoothableAt x w U p ↔
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
        (∀ q ∈ V, 0 ≤ tmbDensity x w q * tmbRelCurv w q) ∧
        DoesNotChangeSignOn (tmbRelMeanCurv x w) V := by
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hp.1).not.mp fun h ↦ h.2 hp.2)
  obtain ⟨hH0, hKne⟩ := (isFrontNear_rankZero_iff hw hp.1 hp.2).mp
    ⟨U, hw.isOpen, hp.1, Subset.rfl, hf, hrk0⟩
  have hk1_0 : tmbRelPrincipalCurv1 x w p = 0 := by
    rw [tmbRelPrincipalCurv1_def, hH0, hlam0]; simp
  have hk2_0 : tmbRelPrincipalCurv2 x w p = 0 := by
    rw [tmbRelPrincipalCurv2_def, hH0, hlam0]; simp
  let V₀ : Set ℝ² := {q ∈ U | tmbRelCurv w q ≠ 0}
  have hV₀ : IsOpen V₀ :=
    hw.contDiffOn_tmbRelCurv.continuousOn.isOpen_inter_preimage hw.isOpen isOpen_compl_singleton
  have hpV₀ : p ∈ V₀ := ⟨hp.1, hKne⟩
  have hV₀U : V₀ ⊆ U := fun _ hq ↦ hq.1
  have hK_V₀ : ∀ q ∈ V₀, tmbRelCurv w q ≠ 0 := fun _ hq ↦ hq.2
  let Δ : ℝ² → ℝ := fun q ↦ tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q
  have hΔ_cont : ContinuousOn Δ U :=
    ((hw.contDiffOn_tmbRelMeanCurv.pow 2).sub
      (hw.contDiffOn_tmbDensity.mul hw.contDiffOn_tmbRelCurv)).continuousOn
  have hq1_cont : ContinuousOn (fun q ↦ tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) V₀ :=
    ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.sub hΔ_cont.sqrt).mono hV₀U).div
      (hw.contDiffOn_tmbRelCurv.continuousOn.mono hV₀U) hK_V₀
  have hq2_cont : ContinuousOn (fun q ↦ tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) V₀ :=
    ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.add hΔ_cont.sqrt).mono hV₀U).div
      (hw.contDiffOn_tmbRelCurv.continuousOn.mono hV₀U) hK_V₀
  constructor
  · rintro ⟨ε, hε_pos, V₁, hV₁, hpV₁, hV₁U, hside⟩
    let V₂ : Set ℝ² := {q ∈ V₀ ∩ V₁ | 0 < tmbRelCurv w q * tmbRelCurv w p}
    have hV₂V₀ : V₂ ⊆ V₀ := fun _ hq ↦ hq.1.1
    have hV₂ : IsOpen V₂ :=
      isOpen_inter_relCurv_mul_pos hw (hV₀.inter hV₁) (inter_subset_left.trans hV₀U) p
    have hpV₂ : p ∈ V₂ := ⟨⟨hpV₀, hpV₁⟩, mul_self_pos.mpr hKne⟩
    let r₁ : ℝ² → ℝ := fun q ↦ tmbRelPrincipalCurv1 x w q / tmbRelCurv w q
    let r₂ : ℝ² → ℝ := fun q ↦ tmbRelPrincipalCurv2 x w q / tmbRelCurv w q
    let W : Set ℝ² := {q ∈ V₂ | |r₁ q| < ε ∧ |r₂ q| < ε}
    have hW_open : IsOpen W := by
      have h1 : IsOpen {q ∈ V₂ | |r₁ q| < ε} :=
        (hq1_cont.mono hV₂V₀).norm.isOpen_inter_preimage hV₂ isOpen_Iio
      have h2 : IsOpen {q ∈ V₂ | |r₂ q| < ε} :=
        (hq2_cont.mono hV₂V₀).norm.isOpen_inter_preimage hV₂ isOpen_Iio
      convert h1.inter h2 using 1
      ext q; simp only [W, mem_ofPred_eq, mem_inter_iff]; tauto
    have hpW : p ∈ W := ⟨hpV₂, by simp [r₁, hk1_0, hε_pos], by simp [r₂, hk2_0, hε_pos]⟩
    have hWU : W ⊆ U := fun _ hq ↦ hV₀U hq.1.1.1
    have hroots_sign : (∀ q ∈ W, r₁ q ≤ 0 ∧ r₂ q ≤ 0) ∨ (∀ q ∈ W, 0 ≤ r₁ q ∧ 0 ≤ r₂ q) := by
      rcases hside with hpos_side | hneg_side
      · refine Or.inl fun q hq ↦ ⟨?_, ?_⟩
        · by_contra hgt; push Not at hgt
          have hinj := hpos_side q hq.1.1.2 (r₁ q) ⟨hgt, (abs_lt.mp hq.2.1).2⟩
          have hpoly := (injective_fderiv_parallelSurface_iff hw (r₁ q) (hWU hq)).mp hinj
          rw [parallel_charPoly_factored hw (hWU hq) (hK_V₀ _ hq.1.1.1) (r₁ q),
            sub_self, mul_zero, zero_mul] at hpoly
          exact hpoly rfl
        · by_contra hgt; push Not at hgt
          have hinj := hpos_side q hq.1.1.2 (r₂ q) ⟨hgt, (abs_lt.mp hq.2.2).2⟩
          have hpoly := (injective_fderiv_parallelSurface_iff hw (r₂ q) (hWU hq)).mp hinj
          rw [parallel_charPoly_factored hw (hWU hq) (hK_V₀ _ hq.1.1.1) (r₂ q),
            sub_self, mul_zero] at hpoly
          exact hpoly rfl
      · refine Or.inr fun q hq ↦ ⟨?_, ?_⟩
        · by_contra hlt; push Not at hlt
          have hinj := hneg_side q hq.1.1.2 (r₁ q) ⟨(abs_lt.mp hq.2.1).1, hlt⟩
          have hpoly := (injective_fderiv_parallelSurface_iff hw (r₁ q) (hWU hq)).mp hinj
          rw [parallel_charPoly_factored hw (hWU hq) (hK_V₀ _ hq.1.1.1) (r₁ q),
            sub_self, mul_zero, zero_mul] at hpoly
          exact hpoly rfl
        · by_contra hlt; push Not at hlt
          have hinj := hneg_side q hq.1.1.2 (r₂ q) ⟨(abs_lt.mp hq.2.2).1, hlt⟩
          have hpoly := (injective_fderiv_parallelSurface_iff hw (r₂ q) (hWU hq)).mp hinj
          rw [parallel_charPoly_factored hw (hWU hq) (hK_V₀ _ hq.1.1.1) (r₂ q),
            sub_self, mul_zero] at hpoly
          exact hpoly rfl
    have hprod_nn : ∀ q ∈ W, 0 ≤ tmbDensity x w q * tmbRelCurv w q := by
      intro q hq
      have hKq : tmbRelCurv w q ≠ 0 := hK_V₀ q hq.1.1.1
      have hr_prod : 0 ≤ r₁ q * r₂ q := by
        rcases hroots_sign with hle | hge
        · exact mul_nonneg_of_nonpos_of_nonpos (hle q hq).1 (hle q hq).2
        · exact mul_nonneg (hge q hq).1 (hge q hq).2
      have hid : r₁ q * r₂ q * tmbRelCurv w q ^ 2 = tmbDensity x w q * tmbRelCurv w q := by
        dsimp [r₁, r₂]
        have hm := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw (hWU hq)
        field_simp [hKq]; linarith
      rw [← hid]; exact mul_nonneg hr_prod (sq_nonneg _)
    have hH_sign : DoesNotChangeSignOn (tmbRelMeanCurv x w) W := by
      have hsum_id (q : ℝ²) (hq : q ∈ W) :
          (r₁ q + r₂ q) * tmbRelCurv w q = 2 * tmbRelMeanCurv x w q := by
        dsimp [r₁, r₂]
        rw [← add_div, div_mul_cancel₀ _ (hK_V₀ q hq.1.1.1),
          tmbRelPrincipalCurv1_add_tmbRelPrincipalCurv2]
      rcases lt_or_gt_of_ne hKne with hKp_neg | hKp_pos
      · have hKq_neg : ∀ q ∈ W, tmbRelCurv w q < 0 := fun q hq ↦
          neg_of_mul_pos_left hq.1.2 hKp_neg.le
        rcases hroots_sign with hle | hge
        · refine Or.inl fun q hq ↦ ?_
          have h1 : 0 ≤ (r₁ q + r₂ q) * tmbRelCurv w q :=
            mul_nonneg_of_nonpos_of_nonpos (add_nonpos (hle q hq).1 (hle q hq).2)
              (hKq_neg q hq).le
          rw [hsum_id q hq] at h1; linarith
        · refine Or.inr fun q hq ↦ ?_
          have h1 : (r₁ q + r₂ q) * tmbRelCurv w q ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (add_nonneg (hge q hq).1 (hge q hq).2)
              (hKq_neg q hq).le
          rw [hsum_id q hq] at h1; linarith
      · have hKq_pos : ∀ q ∈ W, 0 < tmbRelCurv w q := fun q hq ↦
          pos_of_mul_pos_left hq.1.2 hKp_pos.le
        rcases hroots_sign with hle | hge
        · refine Or.inr fun q hq ↦ ?_
          have h1 : (r₁ q + r₂ q) * tmbRelCurv w q ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (add_nonpos (hle q hq).1 (hle q hq).2)
              (hKq_pos q hq).le
          rw [hsum_id q hq] at h1; linarith
        · refine Or.inl fun q hq ↦ ?_
          have h1 : 0 ≤ (r₁ q + r₂ q) * tmbRelCurv w q :=
            mul_nonneg (add_nonneg (hge q hq).1 (hge q hq).2) (hKq_pos q hq).le
          rw [hsum_id q hq] at h1; linarith
    exact ⟨W, hWU, hW_open, hpW, hprod_nn, hH_sign⟩
  · rintro ⟨V, hVU, hV, hpV, hprod_nn, hH_sign⟩
    let V₁ : Set ℝ² := {q ∈ V | 0 < tmbRelCurv w q * tmbRelCurv w p}
    have hV₁ : IsOpen V₁ := isOpen_inter_relCurv_mul_pos hw hV hVU p
    have hpV₁ : p ∈ V₁ := ⟨hpV, mul_self_pos.mpr hKne⟩
    have hV₁U : V₁ ⊆ U := fun _ hq ↦ hVU hq.1
    have hHK_sign : (∀ q ∈ V₁, 0 ≤ tmbRelMeanCurv x w q * tmbRelCurv w q) ∨
        (∀ q ∈ V₁, tmbRelMeanCurv x w q * tmbRelCurv w q ≤ 0) := by
      rcases lt_or_gt_of_ne hKne with hKp_neg | hKp_pos
      · have hKq_neg : ∀ q ∈ V₁, tmbRelCurv w q < 0 := fun q hq ↦
          neg_of_mul_pos_left hq.2 hKp_neg.le
        rcases hH_sign with hH_ge | hH_le
        · exact Or.inr fun q hq ↦ mul_nonpos_of_nonneg_of_nonpos (hH_ge q hq.1) (hKq_neg q hq).le
        · exact Or.inl fun q hq ↦
            mul_nonneg_of_nonpos_of_nonpos (hH_le q hq.1) (hKq_neg q hq).le
      · have hKq_pos : ∀ q ∈ V₁, 0 < tmbRelCurv w q := fun q hq ↦
          pos_of_mul_pos_left hq.2 hKp_pos.le
        rcases hH_sign with hH_ge | hH_le
        · exact Or.inl fun q hq ↦ mul_nonneg (hH_ge q hq.1) (hKq_pos q hq).le
        · exact Or.inr fun q hq ↦ mul_nonpos_of_nonpos_of_nonneg (hH_le q hq.1) (hKq_pos q hq).le
    refine ⟨1, zero_lt_one, V₁, hV₁, hpV₁, hV₁U, ?_⟩
    rcases hHK_sign with hHK_ge | hHK_le
    · refine Or.inr fun q hq l hl ↦ ?_
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hV₁U hq)]
      intro h0
      have hKq_ne : tmbRelCurv w q ≠ 0 := left_ne_zero_of_mul hq.2.ne'
      have hprod_pos : 0 <
          (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q) *
            tmbRelCurv w q := by
        have hid : (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q) *
            tmbRelCurv w q =
            tmbDensity x w q * tmbRelCurv w q +
              (-2 * l) * (tmbRelMeanCurv x w q * tmbRelCurv w q) +
              l ^ 2 * tmbRelCurv w q ^ 2 := by ring
        rw [hid]
        have h1 : 0 ≤ tmbDensity x w q * tmbRelCurv w q := hprod_nn q hq.1
        have h2 : 0 ≤ (-2 * l) * (tmbRelMeanCurv x w q * tmbRelCurv w q) :=
          mul_nonneg (by linarith [hl.2]) (hHK_ge q hq)
        have h3 : 0 < l ^ 2 * tmbRelCurv w q ^ 2 :=
          mul_pos (sq_pos_of_ne_zero hl.2.ne) (sq_pos_of_ne_zero hKq_ne)
        linarith
      rw [h0, zero_mul] at hprod_pos
      exact lt_irrefl _ hprod_pos
    · refine Or.inl fun q hq l hl ↦ ?_
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hV₁U hq)]
      intro h0
      have hKq_ne : tmbRelCurv w q ≠ 0 := left_ne_zero_of_mul hq.2.ne'
      have hprod_pos : 0 <
          (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q) *
            tmbRelCurv w q := by
        have hid : (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q) *
            tmbRelCurv w q =
            tmbDensity x w q * tmbRelCurv w q +
              (-2 * l) * (tmbRelMeanCurv x w q * tmbRelCurv w q) +
              l ^ 2 * tmbRelCurv w q ^ 2 := by ring
        rw [hid]
        have h1 : 0 ≤ tmbDensity x w q * tmbRelCurv w q := hprod_nn q hq.1
        have h2 : 0 ≤ (-2 * l) * (tmbRelMeanCurv x w q * tmbRelCurv w q) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [hl.1]) (hHK_le q hq)
        have h3 : 0 < l ^ 2 * tmbRelCurv w q ^ 2 :=
          mul_pos (sq_pos_of_ne_zero hl.1.ne') (sq_pos_of_ne_zero hKq_ne)
        linarith
      rw [h0, zero_mul] at hprod_pos
      exact lt_irrefl _ hprod_pos

/-- **Theorem 5.1 (`\label{p2}`)**: at a rank-0 singular point `p ∈ U ∩ Σ(x)` of a proper
wavefront `(x, w)` on `U`, the following four conditions are equivalent:
1. `(x, w)` is parallelly smoothable at `p`;
2. there exists an open neighborhood `V ⊆ U` of `p` on which `λ_Ω K_Ω ≥ 0` and `H_Ω` does not
   change sign;
3. `K → +∞` and `H → ±∞` along `U \ Σ(x)` at `p`;
4. `k₁ → +∞` and `k₂ → +∞`, or `k₁ → -∞` and `k₂ → -∞`, along `U \ Σ(x)` at `p`. -/
theorem parallellySmoothableAt_rankZero_tfae {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk0 : IsRankZeroSingularPoint x p) :
    List.TFAE [
      IsParallellySmoothableAt x w U p,
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
        (∀ q ∈ V, 0 ≤ tmbDensity x w q * tmbRelCurv w q) ∧
        DoesNotChangeSignOn (tmbRelMeanCurv x w) V,
      Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atTop ∧
        (Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop ∨
         Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot),
      (Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atTop ∧
         Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atTop) ∨
        (Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atBot ∧
         Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atBot)
    ] := by
  have hw := hf.1.1
  have hnb : NeBot (𝓝[U \ singularSet x] p) := hf.1.nhdsWithin_reg_neBot hp.1
  obtain ⟨_, hKne⟩ := (isFrontNear_rankZero_iff hw hp.1 hp.2).mp
    ⟨U, hw.isOpen, hp.1, Subset.rfl, hf.2, hrk0⟩
  obtain ⟨_, hK_abs_div, ⟨V₀, hV₀U, hV₀, hpV₀, hK_V₀, hq2_cont, hq1_cont, _⟩,
    ⟨hk1_abs_div, hk2_abs_div⟩, _⟩ := prop_5_1 hf hp hrk0
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  tfae_have 1 → 2 := (isParallellySmoothableAt_rankZero_iff_sign hw hf.2 hp hrk0).mp
  tfae_have 2 → 3 := by
    rintro ⟨V, hVU, hV, hpV, hprod_nn, hH_sign⟩
    let V₁ : Set ℝ² := {q ∈ V | 0 < tmbRelCurv w q * tmbRelCurv w p}
    have hV₁ : IsOpen V₁ := isOpen_inter_relCurv_mul_pos hw hV hVU p
    have hpV₁ : p ∈ V₁ := ⟨hpV, mul_self_pos.mpr hKne⟩
    have hK_pos_reg : ∀ q ∈ V₁ \ singularSet x, 0 < tmbGaussCurv x w q := by
      intro q hq
      have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1.1, hq.2⟩
      have hprod_pos : 0 < tmbDensity x w q * tmbRelCurv w q :=
        lt_of_le_of_ne (hprod_nn q hq.1.1)
          (mul_ne_zero hlamq (left_ne_zero_of_mul hq.1.2.ne')).symm
      rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hVU hq.1.1, hq.2⟩).1] at hprod_pos
      have hmul : 0 < tmbDensity x w q ^ 2 * tmbGaussCurv x w q := by linear_combination hprod_pos
      exact pos_of_mul_pos_right hmul (sq_nonneg _)
    have hK_top : Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atTop := by
      refine hK_abs_div.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hV₁.mem_nhds hpV₁), self_mem_nhdsWithin] with q hqV hqreg
      exact abs_of_pos (hK_pos_reg q ⟨hqV, hqreg.2⟩)
    have hH_sq_top : Tendsto (fun q ↦ tmbMeanCurv x w q ^ 2) (𝓝[U \ singularSet x] p) atTop := by
      refine tendsto_atTop_mono' _ ?_ hK_top
      filter_upwards [self_mem_nhdsWithin] with q hqreg
      have hxq2 : ContDiffAt ℝ 2 x q :=
        (hw.contDiffOn_surface.contDiffAt (hw.isOpen.mem_nhds hqreg.1)).of_le (by simp)
      have hdisc := ParametricSurface.sq_meanCurvature_sub_gaussCurvature_nonneg hxq2
      obtain ⟨hKeq, hHeq⟩ := hw.tmbMeanCurv_eq_unitNormal hqreg.1 (hlam_ne q hqreg)
      have hHsq : tmbMeanCurv x w q ^ 2 = ParametricSurface.meanCurvature x q ^ 2 := by
        rw [hHeq]; split_ifs <;> ring
      rw [hHsq, hKeq]; linarith
    have hH_abs_top : Tendsto (fun q ↦ |tmbMeanCurv x w q|) (𝓝[U \ singularSet x] p) atTop := by
      rw [Filter.tendsto_atTop] at hH_sq_top ⊢
      intro b
      filter_upwards [hH_sq_top (max b 0 ^ 2)] with q hq
      have h1 : max b 0 ^ 2 ≤ |tmbMeanCurv x w q| ^ 2 := by rwa [sq_abs]
      have h2 : max b 0 ≤ |tmbMeanCurv x w q| := by
        nlinarith [le_max_right b 0, abs_nonneg (tmbMeanCurv x w q)]
      exact (le_max_left b 0).trans h2
    have hlam_sign : (∀ q ∈ V₁ \ singularSet x, 0 < tmbDensity x w q) ∨
        (∀ q ∈ V₁ \ singularSet x, tmbDensity x w q < 0) := by
      rcases lt_or_gt_of_ne hKne with hKp_neg | hKp_pos
      · refine Or.inr fun q hq ↦ ?_
        have hKq_neg : tmbRelCurv w q < 0 := neg_of_mul_pos_left hq.1.2 hKp_neg.le
        have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1.1, hq.2⟩
        have hprod_pos : 0 < tmbDensity x w q * tmbRelCurv w q :=
          lt_of_le_of_ne (hprod_nn q hq.1.1) (mul_ne_zero hlamq hKq_neg.ne).symm
        exact neg_of_mul_pos_left hprod_pos hKq_neg.le
      · refine Or.inl fun q hq ↦ ?_
        have hKq_pos : 0 < tmbRelCurv w q := pos_of_mul_pos_left hq.1.2 hKp_pos.le
        have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1.1, hq.2⟩
        have hprod_pos : 0 < tmbDensity x w q * tmbRelCurv w q :=
          lt_of_le_of_ne (hprod_nn q hq.1.1) (mul_ne_zero hlamq hKq_pos.ne').symm
        exact pos_of_mul_pos_left hprod_pos hKq_pos.le
    refine ⟨hK_top, ?_⟩
    rcases hlam_sign with hlam_pos | hlam_neg
    · rcases hH_sign with hH_ge | hH_le
      · refine Or.inl (hH_abs_top.congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (hV₁.mem_nhds hpV₁), self_mem_nhdsWithin] with
          q hqV hqreg
        have hrel := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hqreg).2
        have hnn : 0 ≤ tmbDensity x w q * tmbMeanCurv x w q := hrel ▸ hH_ge q hqV.1
        exact abs_of_nonneg (nonneg_of_mul_nonneg_right hnn (hlam_pos q ⟨hqV, hqreg.2⟩))
      · refine Or.inr (tendsto_neg_atTop_iff.mp (hH_abs_top.congr' ?_))
        filter_upwards [nhdsWithin_le_nhds (hV₁.mem_nhds hpV₁), self_mem_nhdsWithin] with
          q hqV hqreg
        have hrel := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hqreg).2
        have hnp : tmbDensity x w q * tmbMeanCurv x w q ≤ 0 := hrel ▸ hH_le q hqV.1
        exact abs_of_nonpos (nonpos_of_mul_nonpos_right hnp (hlam_pos q ⟨hqV, hqreg.2⟩))
    · rcases hH_sign with hH_ge | hH_le
      · refine Or.inr (tendsto_neg_atTop_iff.mp (hH_abs_top.congr' ?_))
        filter_upwards [nhdsWithin_le_nhds (hV₁.mem_nhds hpV₁), self_mem_nhdsWithin] with
          q hqV hqreg
        have hrel := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hqreg).2
        have hnn : 0 ≤ tmbDensity x w q * tmbMeanCurv x w q := hrel ▸ hH_ge q hqV.1
        exact abs_of_nonpos (nonpos_of_mul_nonneg_right hnn (hlam_neg q ⟨hqV, hqreg.2⟩))
      · refine Or.inl (hH_abs_top.congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (hV₁.mem_nhds hpV₁), self_mem_nhdsWithin] with
          q hqV hqreg
        have hrel := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hqreg).2
        have hnp : tmbDensity x w q * tmbMeanCurv x w q ≤ 0 := hrel ▸ hH_le q hqV.1
        exact abs_of_nonneg (nonneg_of_mul_nonpos_right hnp (hlam_neg q ⟨hqV, hqreg.2⟩))
  tfae_have 3 → 4 := by
    rintro ⟨hK_top, hH_side⟩
    have hK_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, 0 < tmbGaussCurv x w q :=
      hK_top.eventually (Filter.eventually_gt_atTop 0)
    rcases hH_side with hH_top | hH_bot
    · have hH_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, 0 < tmbMeanCurv x w q :=
        hH_top.eventually (Filter.eventually_gt_atTop 0)
      refine Or.inl ⟨hk1_abs_div.congr' ?_, hk2_abs_div.congr' ?_⟩
      · filter_upwards [hK_ev, hH_ev, self_mem_nhdsWithin] with q hKq hHq hqreg
        have hsum := tmbPrincipalCurv1_add_tmbPrincipalCurv2 hw hqreg
        have hprod := tmbPrincipalCurv1_mul_tmbPrincipalCurv2 hw hqreg
        refine abs_of_pos ?_
        by_contra hle; push Not at hle
        have hk2_pos : 0 < tmbPrincipalCurv2 x w q := by linarith
        nlinarith
      · filter_upwards [hK_ev, hH_ev, self_mem_nhdsWithin] with q hKq hHq hqreg
        have hsum := tmbPrincipalCurv1_add_tmbPrincipalCurv2 hw hqreg
        have hprod := tmbPrincipalCurv1_mul_tmbPrincipalCurv2 hw hqreg
        refine abs_of_pos ?_
        by_contra hle; push Not at hle
        have hk1_pos : 0 < tmbPrincipalCurv1 x w q := by linarith
        nlinarith
    · have hH_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, tmbMeanCurv x w q < 0 :=
        hH_bot.eventually (Filter.eventually_lt_atBot 0)
      refine Or.inr ⟨tendsto_neg_atTop_iff.mp (hk1_abs_div.congr' ?_),
        tendsto_neg_atTop_iff.mp (hk2_abs_div.congr' ?_)⟩
      · filter_upwards [hK_ev, hH_ev, self_mem_nhdsWithin] with q hKq hHq hqreg
        have hsum := tmbPrincipalCurv1_add_tmbPrincipalCurv2 hw hqreg
        have hprod := tmbPrincipalCurv1_mul_tmbPrincipalCurv2 hw hqreg
        refine abs_of_neg ?_
        by_contra hge; push Not at hge
        have hk2_neg : tmbPrincipalCurv2 x w q < 0 := by linarith
        nlinarith
      · filter_upwards [hK_ev, hH_ev, self_mem_nhdsWithin] with q hKq hHq hqreg
        have hsum := tmbPrincipalCurv1_add_tmbPrincipalCurv2 hw hqreg
        have hprod := tmbPrincipalCurv1_mul_tmbPrincipalCurv2 hw hqreg
        refine abs_of_neg ?_
        by_contra hge; push Not at hge
        have hk1_neg : tmbPrincipalCurv1 x w q < 0 := by linarith
        nlinarith
  tfae_have 4 → 1 := by
    let r₁ : ℝ² → ℝ := fun q ↦ tmbRelPrincipalCurv1 x w q / tmbRelCurv w q
    let r₂ : ℝ² → ℝ := fun q ↦ tmbRelPrincipalCurv2 x w q / tmbRelCurv w q
    rintro (⟨hk1_top, hk2_top⟩ | ⟨hk1_bot, hk2_bot⟩)
    · have hk1_pos_ev := hk1_top.eventually (Filter.eventually_gt_atTop 0)
      have hk2_pos_ev := hk2_top.eventually (Filter.eventually_gt_atTop 0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hk1_pos_ev hk2_pos_ev
      obtain ⟨δ₁, hδ₁, h1⟩ := hk1_pos_ev
      obtain ⟨δ₂, hδ₂, h2⟩ := hk2_pos_ev
      let V : Set ℝ² := V₀ ∩ Metric.ball p (min δ₁ δ₂)
      have hV : IsOpen V := hV₀.inter Metric.isOpen_ball
      have hpV : p ∈ V := ⟨hpV₀, Metric.mem_ball_self (lt_min hδ₁ hδ₂)⟩
      have hVU : V ⊆ U := fun _ hq ↦ hV₀U hq.1
      have hV_dense : V ⊆ closure (V \ singularSet x) := hf.1.subset_closure_diff hV hVU
      have hr₁_nn : ∀ q ∈ V, 0 ≤ r₁ q := by
        refine leOn_of_dense_subset continuousOn_const (hq1_cont.mono inter_subset_left)
          hV_dense sdiff_subset fun q hq ↦ ?_
        have hqreg : q ∈ U \ singularSet x := ⟨hVU hq.1, hq.2⟩
        have hid := tmbPrincipalCurv_inv_identities hw hqreg (hK_V₀ q hq.1.1)
        dsimp [r₁]; rw [← hid.2.2.2.1]
        exact inv_nonneg.mpr (h2 (lt_of_lt_of_le hq.1.2 (min_le_right _ _)) hqreg).le
      have hr₂_nn : ∀ q ∈ V, 0 ≤ r₂ q := by
        refine leOn_of_dense_subset continuousOn_const (hq2_cont.mono inter_subset_left)
          hV_dense sdiff_subset fun q hq ↦ ?_
        have hqreg : q ∈ U \ singularSet x := ⟨hVU hq.1, hq.2⟩
        have hid := tmbPrincipalCurv_inv_identities hw hqreg (hK_V₀ q hq.1.1)
        dsimp [r₂]; rw [← hid.2.2.1]
        exact inv_nonneg.mpr (h1 (lt_of_lt_of_le hq.1.2 (min_le_left _ _)) hqreg).le
      refine ⟨1, zero_lt_one, V, hV, hpV, hVU, Or.inr fun q hq l hl ↦ ?_⟩
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hVU hq),
        parallel_charPoly_factored hw (hVU hq) (hK_V₀ q hq.1) l]
      exact mul_ne_zero (mul_ne_zero (hK_V₀ q hq.1) (by linarith [hl.2, hr₁_nn q hq]))
        (by linarith [hl.2, hr₂_nn q hq])
    · have hk1_neg_ev := hk1_bot.eventually (Filter.eventually_lt_atBot 0)
      have hk2_neg_ev := hk2_bot.eventually (Filter.eventually_lt_atBot 0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hk1_neg_ev hk2_neg_ev
      obtain ⟨δ₁, hδ₁, h1⟩ := hk1_neg_ev
      obtain ⟨δ₂, hδ₂, h2⟩ := hk2_neg_ev
      let V : Set ℝ² := V₀ ∩ Metric.ball p (min δ₁ δ₂)
      have hV : IsOpen V := hV₀.inter Metric.isOpen_ball
      have hpV : p ∈ V := ⟨hpV₀, Metric.mem_ball_self (lt_min hδ₁ hδ₂)⟩
      have hVU : V ⊆ U := fun _ hq ↦ hV₀U hq.1
      have hV_dense : V ⊆ closure (V \ singularSet x) := hf.1.subset_closure_diff hV hVU
      have hr₁_np : ∀ q ∈ V, r₁ q ≤ 0 := by
        refine leOn_of_dense_subset (hq1_cont.mono inter_subset_left) continuousOn_const
          hV_dense sdiff_subset fun q hq ↦ ?_
        have hqreg : q ∈ U \ singularSet x := ⟨hVU hq.1, hq.2⟩
        have hid := tmbPrincipalCurv_inv_identities hw hqreg (hK_V₀ q hq.1.1)
        dsimp [r₁]; rw [← hid.2.2.2.1]
        exact inv_nonpos.mpr (h2 (lt_of_lt_of_le hq.1.2 (min_le_right _ _)) hqreg).le
      have hr₂_np : ∀ q ∈ V, r₂ q ≤ 0 := by
        refine leOn_of_dense_subset (hq2_cont.mono inter_subset_left) continuousOn_const
          hV_dense sdiff_subset fun q hq ↦ ?_
        have hqreg : q ∈ U \ singularSet x := ⟨hVU hq.1, hq.2⟩
        have hid := tmbPrincipalCurv_inv_identities hw hqreg (hK_V₀ q hq.1.1)
        dsimp [r₂]; rw [← hid.2.2.1]
        exact inv_nonpos.mpr (h1 (lt_of_lt_of_le hq.1.2 (min_le_left _ _)) hqreg).le
      refine ⟨1, zero_lt_one, V, hV, hpV, hVU, Or.inl fun q hq l hl ↦ ?_⟩
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hVU hq),
        parallel_charPoly_factored hw (hVU hq) (hK_V₀ q hq.1) l]
      exact mul_ne_zero (mul_ne_zero (hK_V₀ q hq.1) (by linarith [hl.1, hr₁_np q hq]))
        (by linarith [hl.1, hr₂_np q hq])
  tfae_finish

private lemma doesNotChangeSignOn_ball_of_ne_zero_punctured {g : ℝ² → ℝ} {p : ℝ²} {r : ℝ}
    (hr : 0 < r) (hg_cont : ContinuousOn g (Metric.ball p r)) (hgp : g p = 0)
    (hg_ne : ∀ q ∈ Metric.ball p r \ {p}, g q ≠ 0) :
    DoesNotChangeSignOn g (Metric.ball p r) := by
  by_contra hnot
  rw [DoesNotChangeSignOn_def] at hnot
  push Not at hnot
  obtain ⟨⟨a, haB, hga_neg⟩, ⟨b, hbB, hgb_pos⟩⟩ := hnot
  have ha_ne : a ≠ p := fun hap ↦ by rw [hap, hgp] at hga_neg; exact lt_irrefl _ hga_neg
  have hb_ne : b ≠ p := fun hbp ↦ by rw [hbp, hgp] at hgb_pos; exact lt_irrefl _ hgb_pos
  have seg_ivt : ∀ u v : ℝ², u ∈ Metric.ball p r → v ∈ Metric.ball p r →
      g u < 0 → 0 < g v → (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • v ≠ p) → False := by
    intro u v huB hvB hgu hgv havoid
    let γ : ℝ → ℝ² := fun t ↦ (1 - t) • u + t • v
    have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball p r) := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm] at huB hvB ⊢
      have hdiff : γ t - p = (1 - t) • (u - p) + t • (v - p) := by dsimp [γ]; module
      rw [hdiff]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [huB]
      · have h1 : ‖(1 - t) • (u - p) + t • (v - p)‖ ≤
            ‖(1 - t) • (u - p)‖ + ‖t • (v - p)‖ := norm_add_le _ _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1] at h1
        have h2 : (1 - t) * ‖u - p‖ ≤ (1 - t) * r :=
          mul_le_mul_of_nonneg_left huB.le (sub_nonneg.mpr ht.2)
        have h3 : t * ‖v - p‖ < t * r := mul_lt_mul_of_pos_left hvB ht0
        linarith
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
    have hγ0 : γ 0 = u := by simp [γ]
    have hγ1 : γ 1 = v := by simp [γ]
    obtain ⟨t₀, ht₀, ht₀_zero⟩ := intermediate_value_Icc zero_le_one
      (hg_cont.comp hγ_cont hγ_maps)
      (⟨by rw [Function.comp_apply, hγ0]; exact hgu.le,
        by rw [Function.comp_apply, hγ1]; exact hgv.le⟩ :
        (0 : ℝ) ∈ Icc ((g ∘ γ) 0) ((g ∘ γ) 1))
    exact hg_ne (γ t₀) ⟨hγ_maps ht₀, havoid t₀ ht₀⟩ ht₀_zero
  let v : ℝ² := a - p
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr ha_ne
  let vOrth : ℝ² := toLp 2 ![-ofLp v 1, ofLp v 0]
  have hvOrth_norm : ‖vOrth‖ = ‖v‖ := by
    have hsq : ‖vOrth‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vOrth,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
        sq_abs]; ring
    nlinarith [norm_nonneg vOrth, norm_nonneg v]
  have hv_orth : inner ℝ v vOrth = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, vOrth, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  let c : ℝ² := p + (1 / 2 : ℝ) • vOrth
  have hcB : c ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm] at haB ⊢
    have hcp : c - p = (1 / 2 : ℝ) • vOrth := by dsimp [c]; module
    rw [hcp, norm_smul, Real.norm_of_nonneg (by norm_num), hvOrth_norm]; linarith
  have hc_ne : c ≠ p := by
    intro hcp
    have h0 : ‖c - p‖ = 0 := by rw [hcp, sub_self, norm_zero]
    have hcp' : c - p = (1 / 2 : ℝ) • vOrth := by dsimp [c]; module
    rw [hcp', norm_smul, Real.norm_of_nonneg (by norm_num), hvOrth_norm] at h0
    exact hv_ne (norm_eq_zero.mp (by linarith))
  have havoid_orth : ∀ w : ℝ², w ≠ 0 → inner ℝ v w = 0 →
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • (p + w) ≠ p := by
    intro w hw_ne hvw t _ hEq
    have hlin : (1 - t) • v + t • w = 0 := by
      have h1 : ((1 - t) • a + t • (p + w)) - p = 0 := sub_eq_zero.mpr hEq
      have h2 : ((1 - t) • a + t • (p + w)) - p = (1 - t) • v + t • w := by dsimp [v]; module
      rwa [h2] at h1
    have hdot_v : inner ℝ v ((1 - t) • v + t • w) = 0 := by rw [hlin, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hvw,
      real_inner_self_eq_norm_sq, mul_zero, add_zero] at hdot_v
    have ht1 : t = 1 := by
      have h1t := (mul_eq_zero.mp hdot_v).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))
      linarith
    rw [ht1] at hlin
    simp only [sub_self, zero_smul, zero_add, one_smul] at hlin
    exact hw_ne hlin
  by_cases havoid_cb : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • c + t • b ≠ p
  · rcases lt_or_gt_of_ne (hg_ne c ⟨hcB, hc_ne⟩) with hgc_neg | hgc_pos
    · exact seg_ivt c b hcB hbB hgc_neg hgb_pos havoid_cb
    · refine seg_ivt a c haB hcB hga_neg hgc_pos fun t ht hEq ↦ ?_
      exact havoid_orth ((1 / 2 : ℝ) • vOrth)
        (smul_ne_zero (by norm_num)
          (norm_ne_zero_iff.mp (hvOrth_norm ▸ norm_ne_zero_iff.mpr hv_ne)))
        (by rw [real_inner_smul_right, hv_orth, mul_zero]) t ht hEq
  · push Not at havoid_cb
    obtain ⟨t₁, ht₁, hcb_eq⟩ := havoid_cb
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h0 ↦ hc_ne (by simpa [← h0] using hcb_eq)
    have hbp_orth : inner ℝ v (b - p) = 0 := by
      have h1 : t₁ • (b - p) = -(1 - t₁) • (c - p) := by
        have h0 : ((1 - t₁) • c + t₁ • b) - p = 0 := sub_eq_zero.mpr hcb_eq
        have h2 : ((1 - t₁) • c + t₁ • b) - p = (1 - t₁) • (c - p) + t₁ • (b - p) := by module
        rw [h2] at h0; rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
      have hcp : c - p = (1 / 2 : ℝ) • vOrth := by dsimp [c]; module
      have hdot := congrArg (inner ℝ v) h1
      rw [real_inner_smul_right, hcp, real_inner_smul_right, real_inner_smul_right, hv_orth] at hdot
      simp only [mul_zero] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left ht₁_pos.ne'
    refine seg_ivt a b haB hbB hga_neg hgb_pos fun t ht hEq ↦ ?_
    have hEq' : (1 - t) • a + t • (p + (b - p)) = p := by simpa [add_sub_cancel] using hEq
    exact havoid_orth (b - p) (sub_ne_zero.mpr hb_ne) hbp_orth t ht hEq'

/-- **Corollary 5.1 (`\label{app2}`)**: if `p ∈ U ∩ Σ(x)` is an isolated rank-0 singular point of a
wavefront `(x, w)` on `U`, then `(x, w)` is parallelly smoothable at `p` if and only if
`λ_Ω K_Ω ≥ 0` on an open neighborhood of `p`. -/
theorem parallellySmoothableAt_isolatedRankZero_iff {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hp : p ∈ U ∩ singularSet x) (hrk0 : IsRankZeroSingularPoint x p)
    (hiso : ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V, IsRankZeroSingularPoint x q → q = p) :
    IsParallellySmoothableAt x w U p ↔
      ∃ W ⊆ U, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, 0 ≤ tmbDensity x w q * tmbRelCurv w q := by
  have h01 := isParallellySmoothableAt_rankZero_iff_sign hw hf hp hrk0
  refine ⟨fun hpar ↦ ?_, fun ⟨W, hWU, hW, hpW, hprod_nn⟩ ↦ ?_⟩
  · obtain ⟨V, hVU, hV, hpV, hprod_nn, _⟩ := h01.mp hpar
    exact ⟨V, hVU, hV, hpV, hprod_nn⟩
  · obtain ⟨V, hVU, hV, hpV, honly⟩ := hiso
    obtain ⟨hH0, hKne⟩ := (isFrontNear_rankZero_iff hw hp.1 hp.2).mp
      ⟨U, hw.isOpen, hp.1, Subset.rfl, hf, hrk0⟩
    let Z : Set ℝ² := {q ∈ W ∩ V | tmbRelCurv w q ≠ 0}
    have hWV_U : W ∩ V ⊆ U := fun _ hq ↦ hWU hq.1
    have hZ : IsOpen Z :=
      (hw.contDiffOn_tmbRelCurv.continuousOn.mono hWV_U).isOpen_inter_preimage
        (hW.inter hV) isOpen_compl_singleton
    have hpZ : p ∈ Z := ⟨⟨hpW, hpV⟩, hKne⟩
    have hZU : Z ⊆ U := fun _ hq ↦ hWU hq.1.1
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hZ p hpZ
    have hH_ne_punct : ∀ q ∈ Metric.ball p r \ {p}, tmbRelMeanCurv x w q ≠ 0 := by
      intro q hq
      have hqZ : q ∈ Z := hr_sub hq.1
      by_cases hsing : q ∈ singularSet x
      · have hrk1 : IsRankOneSingularPoint x q :=
          ((isSingularPoint_iff_rankZero_or_rankOne x q).mp hsing).resolve_left
            (fun hr0 ↦ hq.2 (honly q hqZ.1.2 hr0))
        exact (isFrontNear_rankOne_iff hw (hZU hqZ) hsing).mp
          ⟨U, hw.isOpen, hZU hqZ, Subset.rfl, hf, hrk1⟩
      · have hlamq : tmbDensity x w q ≠ 0 :=
          (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hZU hqZ)).mp ⟨hZU hqZ, hsing⟩
        have hpos_prod : 0 < tmbDensity x w q * tmbRelCurv w q :=
          lt_of_le_of_ne (hprod_nn q hqZ.1.1) (mul_ne_zero hlamq hqZ.2).symm
        have hdisc := hw.sq_tmbRelMeanCurv_sub_nonneg (hZU hqZ)
        intro hH0_q; rw [hH0_q] at hdisc; linarith
    have hH_sign : DoesNotChangeSignOn (tmbRelMeanCurv x w) (Metric.ball p r) :=
      doesNotChangeSignOn_ball_of_ne_zero_punctured hr_pos
        (hw.contDiffOn_tmbRelMeanCurv.continuousOn.mono fun _ hq ↦ hZU (hr_sub hq))
        hH0 hH_ne_punct
    exact h01.mpr ⟨Metric.ball p r, fun _ hq ↦ hZU (hr_sub hq), Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos, fun q hq ↦ hprod_nn q (hr_sub hq).1.1, hH_sign⟩

/-! ### 4. Corollary 5.2: Principal Curvatures on Parallelly Smoothable Rank-0 Neighborhoods -/

/-- The rank-0 singular locus `Σ(x)_0 = {q | Dx(q) = 0}`. -/
def rankZeroSingularSet (x : ℝ² → ℝ³) : Set ℝ² :=
  {q | IsRankZeroSingularPoint x q}

/-- The locus `{q | H_Ω(q)^2 = λ_Ω(q) K_Ω(q)}` where the relative discriminant vanishes
(comprising all rank-0 singular points together with all umbilical regular points). -/
def relUmbilicalSet (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) : Set ℝ² :=
  {q | tmbRelMeanCurv x w q ^ 2 = tmbDensity x w q * tmbRelCurv w q}

/-- **Corollary 5.2 (repaired index statement)**: on a proper wavefront `(x, w)` on `U` that is
parallelly smoothable at a rank-0 singular point `p ∈ U ∩ Σ(x)`, there exists an open neighborhood
`V ⊆ U` of `p` (with `K_Ω ≠ 0`, `λ_Ω K_Ω ≥ 0`, and `H_Ω` sign-constant on `V`) such that:
1. If `H_Ω ≤ 0` (resp. `0 ≤ H_Ω`) on `V`, then `k₂` (resp. `k₁`) admits a `C^∞` extension across
   `Σ(x)` on `V \ relUmbilicalSet x w` (in particular across every rank-1 singular point in `V`,
   and on all of `V \ rankZeroSingularSet x` whenever `V \ Σ(x)` is umbilic-free); if `V` contains
   at least one rank-1 singular point, the converse implications also hold.
2. For every `q₀ ∈ V ∩ Σ(x)`, if `H_Ω ≤ 0` (resp. `0 ≤ H_Ω`) on `V`, then `|k₁|` (resp. `|k₂|`)
   diverges to `+∞` along `V \ Σ(x)` at `q₀` and `k₁` (resp. `k₂`) has uniform strict sign on
   `V \ Σ(x)`; if `V` contains at least one rank-1 singular point, the converse implications also
   hold. -/
theorem parallellySmoothableAt_rankZero_principalCurvs {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk0 : IsRankZeroSingularPoint x p) (hpar : IsParallellySmoothableAt x w U p) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
      (∀ q ∈ V, tmbRelCurv w q ≠ 0) ∧
      (∀ q ∈ V, 0 ≤ tmbDensity x w q * tmbRelCurv w q) ∧
      DoesNotChangeSignOn (tmbRelMeanCurv x w) V ∧
      ((∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) →
        HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) (V \ relUmbilicalSet x w) ∧
        ((∀ q ∈ V \ singularSet x, tmbMeanCurv x w q ^ 2 ≠ tmbGaussCurv x w q) →
          HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x)
            (V \ rankZeroSingularSet x))) ∧
      ((∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) →
        HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) (V \ relUmbilicalSet x w) ∧
        ((∀ q ∈ V \ singularSet x, tmbMeanCurv x w q ^ 2 ≠ tmbGaussCurv x w q) →
          HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x)
            (V \ rankZeroSingularSet x))) ∧
      ((∃ q ∈ V ∩ singularSet x, IsRankOneSingularPoint x q) →
        (HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) (V \ relUmbilicalSet x w) ↔
          ∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) ∧
        (HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) (V \ relUmbilicalSet x w) ↔
          ∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q)) ∧
      ((∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) →
        (∀ q₀ ∈ V ∩ singularSet x,
          Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[V \ singularSet x] q₀) atTop) ∧
        ((∀ q ∈ V \ singularSet x, tmbPrincipalCurv1 x w q < 0) ∨
         (∀ q ∈ V \ singularSet x, 0 < tmbPrincipalCurv1 x w q))) ∧
      ((∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) →
        (∀ q₀ ∈ V ∩ singularSet x,
          Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[V \ singularSet x] q₀) atTop) ∧
        ((∀ q ∈ V \ singularSet x, tmbPrincipalCurv2 x w q < 0) ∨
         (∀ q ∈ V \ singularSet x, 0 < tmbPrincipalCurv2 x w q))) ∧
      ((∃ q ∈ V ∩ singularSet x, IsRankOneSingularPoint x q) →
        ((∀ q₀ ∈ V ∩ singularSet x,
            Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[V \ singularSet x] q₀) atTop) ↔
          ∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) ∧
        ((∀ q₀ ∈ V ∩ singularSet x,
            Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[V \ singularSet x] q₀) atTop) ↔
          ∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q)) := by
  have hw := hf.1.1
  obtain ⟨_, hKne⟩ := (isFrontNear_rankZero_iff hw hp.1 hp.2).mp
    ⟨U, hw.isOpen, hp.1, Subset.rfl, hf.2, hrk0⟩
  obtain ⟨V₀, hV₀U, hV₀, hpV₀, hprod₀, hH_sign₀⟩ :=
    ((parallellySmoothableAt_rankZero_tfae hf hp hrk0).out 1 2).mp hpar
  let V : Set ℝ² := {q ∈ V₀ | 0 < tmbRelCurv w q * tmbRelCurv w p}
  have hV : IsOpen V := isOpen_inter_relCurv_mul_pos hw hV₀ hV₀U p
  have hpV : p ∈ V := ⟨hpV₀, mul_self_pos.mpr hKne⟩
  have hVU : V ⊆ U := fun _ hq ↦ hV₀U hq.1
  have hK_ne : ∀ q ∈ V, tmbRelCurv w q ≠ 0 := fun _ hq ↦ left_ne_zero_of_mul hq.2.ne'
  have hprod_nn : ∀ q ∈ V, 0 ≤ tmbDensity x w q * tmbRelCurv w q := fun _ hq ↦ hprod₀ _ hq.1
  have hH_sign : DoesNotChangeSignOn (tmbRelMeanCurv x w) V :=
    hH_sign₀.imp (fun h q hq ↦ h q hq.1) (fun h q hq ↦ h q hq.1)
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hlam_sign_reg : (∀ q ∈ V \ singularSet x, 0 < tmbDensity x w q) ∨
      (∀ q ∈ V \ singularSet x, tmbDensity x w q < 0) := by
    rcases lt_or_gt_of_ne hKne with hKp_neg | hKp_pos
    · refine Or.inr fun q hq ↦ ?_
      have hKq_neg : tmbRelCurv w q < 0 := neg_of_mul_pos_left hq.1.2 hKp_neg.le
      have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hq.2⟩
      exact neg_of_mul_pos_left (lt_of_le_of_ne (hprod_nn q hq.1)
        (mul_ne_zero hlamq hKq_neg.ne).symm) hKq_neg.le
    · refine Or.inl fun q hq ↦ ?_
      have hKq_pos : 0 < tmbRelCurv w q := pos_of_mul_pos_left hq.1.2 hKp_pos.le
      have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hq.2⟩
      exact pos_of_mul_pos_left (lt_of_le_of_ne (hprod_nn q hq.1)
        (mul_ne_zero hlamq hKq_pos.ne').symm) hKq_pos.le
  have humb_eq_rk0 :
      (∀ q ∈ V \ singularSet x, tmbMeanCurv x w q ^ 2 ≠ tmbGaussCurv x w q) →
        V \ relUmbilicalSet x w = V \ rankZeroSingularSet x := by
    intro hno_umb
    ext q
    simp only [Set.mem_sdiff, relUmbilicalSet, rankZeroSingularSet, mem_ofPred_eq,
      and_congr_right_iff]
    intro hqV
    refine ⟨fun hne hrk0_q ↦ hne ?_, fun hnot_rk0 heq ↦ ?_⟩
    · have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (hVU hqV)).mp hrk0_q
      simp [tmbDensity_def, tmbRelMeanCurv_def, tmbWeingarten_def, hL0]
    · by_cases hsing : q ∈ singularSet x
      · have hrk1 : IsRankOneSingularPoint x q :=
          ((isSingularPoint_iff_rankZero_or_rankOne x q).mp hsing).resolve_left hnot_rk0
        have hlamq : tmbDensity x w q = 0 :=
          not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hqV)).not.mp
            fun h ↦ h.2 hsing)
        have hHq_ne : tmbRelMeanCurv x w q ≠ 0 :=
          (isFrontNear_rankOne_iff hw (hVU hqV) hsing).mp
            ⟨U, hw.isOpen, hVU hqV, Subset.rfl, hf.2, hrk1⟩
        rw [hlamq, zero_mul, sq_eq_zero_iff] at heq; exact hHq_ne heq
      · have hqreg : q ∈ U \ singularSet x := ⟨hVU hqV, hsing⟩
        have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q hqreg
        obtain ⟨hKrel, hHrel⟩ := relCurv_and_relMeanCurv_eq_mul_on_regular hw hqreg
        rw [hHrel, hKrel] at heq
        have h1 : tmbDensity x w q ^ 2 * (tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q) = 0 := by
          linear_combination heq
        exact hno_umb q ⟨hqV, hsing⟩
          (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hlamq)))
  let Δ : ℝ² → ℝ := fun q ↦ tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q
  have hΔ_cd : ContDiffOn ℝ ∞ Δ U :=
    (hw.contDiffOn_tmbRelMeanCurv.pow 2).sub
      (hw.contDiffOn_tmbDensity.mul hw.contDiffOn_tmbRelCurv)
  have hV_umb_open : IsOpen (V \ relUmbilicalSet x w) := by
    have heq : V \ relUmbilicalSet x w = {q ∈ V | Δ q ≠ 0} := by
      ext q; simp [relUmbilicalSet, Δ, sub_eq_zero]
    rw [heq]; exact (hΔ_cd.continuousOn.mono hVU).isOpen_inter_preimage hV isOpen_compl_singleton
  have hk1Ω_lt_zero : (∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) →
      ∀ q ∈ V \ rankZeroSingularSet x, tmbRelPrincipalCurv1 x w q < 0 := by
    intro hH_le q hq
    by_cases hsing : q ∈ singularSet x
    · have hrk1 : IsRankOneSingularPoint x q :=
        ((isSingularPoint_iff_rankZero_or_rankOne x q).mp hsing).resolve_left hq.2
      have hlamq : tmbDensity x w q = 0 :=
        not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hq.1)).not.mp
          fun h ↦ h.2 hsing)
      have hHq_ne : tmbRelMeanCurv x w q ≠ 0 :=
        (isFrontNear_rankOne_iff hw (hVU hq.1) hsing).mp
          ⟨U, hw.isOpen, hVU hq.1, Subset.rfl, hf.2, hrk1⟩
      have hHq_lt : tmbRelMeanCurv x w q < 0 := lt_of_le_of_ne (hH_le q hq.1) hHq_ne
      rw [tmbRelPrincipalCurv1_def, hlamq, zero_mul, sub_zero, Real.sqrt_sq_eq_abs,
        abs_of_neg hHq_lt]; linarith
    · have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hsing⟩
      have hprod_pos : 0 < tmbDensity x w q * tmbRelCurv w q :=
        lt_of_le_of_ne (hprod_nn q hq.1) (mul_ne_zero hlamq (hK_ne q hq.1)).symm
      have hdisc := hw.sq_tmbRelMeanCurv_sub_nonneg (hVU hq.1)
      have hHq_lt : tmbRelMeanCurv x w q < 0 :=
        lt_of_le_of_ne (hH_le q hq.1) (sq_pos_iff.mp (by linarith))
      rw [tmbRelPrincipalCurv1_def]
      linarith [Real.sqrt_nonneg (tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q)]
  have hk2Ω_gt_zero : (∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) →
      ∀ q ∈ V \ rankZeroSingularSet x, 0 < tmbRelPrincipalCurv2 x w q := by
    intro hH_ge q hq
    by_cases hsing : q ∈ singularSet x
    · have hrk1 : IsRankOneSingularPoint x q :=
        ((isSingularPoint_iff_rankZero_or_rankOne x q).mp hsing).resolve_left hq.2
      have hlamq : tmbDensity x w q = 0 :=
        not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hq.1)).not.mp
          fun h ↦ h.2 hsing)
      have hHq_ne : tmbRelMeanCurv x w q ≠ 0 :=
        (isFrontNear_rankOne_iff hw (hVU hq.1) hsing).mp
          ⟨U, hw.isOpen, hVU hq.1, Subset.rfl, hf.2, hrk1⟩
      have hHq_gt : 0 < tmbRelMeanCurv x w q := lt_of_le_of_ne (hH_ge q hq.1) hHq_ne.symm
      rw [tmbRelPrincipalCurv2_def, hlamq, zero_mul, sub_zero, Real.sqrt_sq_eq_abs,
        abs_of_pos hHq_gt]; linarith
    · have hlamq : tmbDensity x w q ≠ 0 := hlam_ne q ⟨hVU hq.1, hsing⟩
      have hprod_pos : 0 < tmbDensity x w q * tmbRelCurv w q :=
        lt_of_le_of_ne (hprod_nn q hq.1) (mul_ne_zero hlamq (hK_ne q hq.1)).symm
      have hdisc := hw.sq_tmbRelMeanCurv_sub_nonneg (hVU hq.1)
      have hHq_gt : 0 < tmbRelMeanCurv x w q :=
        lt_of_le_of_ne (hH_ge q hq.1) (sq_pos_iff.mp (by linarith)).symm
      rw [tmbRelPrincipalCurv2_def]
      linarith [Real.sqrt_nonneg (tmbRelMeanCurv x w q ^ 2 - tmbDensity x w q * tmbRelCurv w q)]
  have hrk0_in_umb : ∀ q ∈ V, IsRankZeroSingularPoint x q → q ∈ relUmbilicalSet x w := by
    intro q hq hrk0_q
    have hL0 := (isRankZeroSingularPoint_iff_tmbLambda_eq_zero hw (hVU hq)).mp hrk0_q
    simp [relUmbilicalSet, tmbDensity_def, tmbRelMeanCurv_def, tmbWeingarten_def, hL0]
  have hext2_of_le : (∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) →
      HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) (V \ relUmbilicalSet x w) := by
    intro hH_le
    refine ⟨fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv1 x w q, ?_, fun q hq ↦ ?_⟩
    · intro q hq
      have hopen := hw.isOpen.mem_nhds (hVU hq.1)
      have hΔ_ne : Δ q ≠ 0 := fun h0 ↦ hq.2 (sub_eq_zero.mp h0)
      have hk1_at : ContDiffAt ℝ ∞ (tmbRelPrincipalCurv1 x w) q :=
        (hw.contDiffOn_tmbRelMeanCurv.contDiffAt hopen).sub ((hΔ_cd.contDiffAt hopen).sqrt hΔ_ne)
      have hk1_ne : tmbRelPrincipalCurv1 x w q ≠ 0 :=
        (hk1Ω_lt_zero hH_le q ⟨hq.1, fun hr0 ↦ hq.2 (hrk0_in_umb q hq.1 hr0)⟩).ne
      exact ((hw.contDiffOn_tmbRelCurv.contDiffAt hopen).div hk1_at hk1_ne).contDiffWithinAt
    · dsimp only
      have hid := tmbPrincipalCurv_inv_identities hw ⟨hVU hq.1.1, hq.2⟩ (hK_ne q hq.1.1)
      rw [← inv_div, ← hid.2.2.2.1, inv_inv]
  have hext1_of_ge : (∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) →
      HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) (V \ relUmbilicalSet x w) := by
    intro hH_ge
    refine ⟨fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv2 x w q, ?_, fun q hq ↦ ?_⟩
    · intro q hq
      have hopen := hw.isOpen.mem_nhds (hVU hq.1)
      have hΔ_ne : Δ q ≠ 0 := fun h0 ↦ hq.2 (sub_eq_zero.mp h0)
      have hk2_at : ContDiffAt ℝ ∞ (tmbRelPrincipalCurv2 x w) q :=
        (hw.contDiffOn_tmbRelMeanCurv.contDiffAt hopen).add ((hΔ_cd.contDiffAt hopen).sqrt hΔ_ne)
      have hk2_ne : tmbRelPrincipalCurv2 x w q ≠ 0 :=
        (hk2Ω_gt_zero hH_ge q ⟨hq.1, fun hr0 ↦ hq.2 (hrk0_in_umb q hq.1 hr0)⟩).ne'
      exact ((hw.contDiffOn_tmbRelCurv.contDiffAt hopen).div hk2_at hk2_ne).contDiffWithinAt
    · dsimp only
      have hid := tmbPrincipalCurv_inv_identities hw ⟨hVU hq.1.1, hq.2⟩ (hK_ne q hq.1.1)
      rw [← inv_div, ← hid.2.2.1, inv_inv]
  have hdiv1_of_le : (∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) →
      (∀ q₀ ∈ V ∩ singularSet x,
        Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[V \ singularSet x] q₀) atTop) ∧
      ((∀ q ∈ V \ singularSet x, tmbPrincipalCurv1 x w q < 0) ∨
       (∀ q ∈ V \ singularSet x, 0 < tmbPrincipalCurv1 x w q)) := by
    intro hH_le
    refine ⟨fun q₀ hq₀ ↦ ?_, ?_⟩
    · by_cases hr0 : IsRankZeroSingularPoint x q₀
      · obtain ⟨_, _, _, ⟨hk1_div, _⟩, _⟩ := prop_5_1 hf ⟨hVU hq₀.1, hq₀.2⟩ hr0
        have hnhds : 𝓝[V \ singularSet x] q₀ = 𝓝[U \ singularSet x] q₀ :=
          nhdsWithin_eq_iff_eventuallyEqSet.mpr (by
            filter_upwards [hV.mem_nhds hq₀.1] with q hqV
            simp only [Set.mem_sdiff]; exact ⟨fun h ↦ ⟨hVU h.1, h.2⟩, fun h ↦ ⟨hqV, h.2⟩⟩)
        rwa [hnhds]
      · have hrk1 : IsRankOneSingularPoint x q₀ :=
          ((isSingularPoint_iff_rankZero_or_rankOne x q₀).mp hq₀.2).resolve_left hr0
        have hk1_ne : tmbRelPrincipalCurv1 x w q₀ ≠ 0 :=
          (hk1Ω_lt_zero hH_le q₀ ⟨hq₀.1, hr0⟩).ne
        have hlam_q₀ : tmbDensity x w q₀ = 0 :=
          not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hq₀.1)).not.mp
            fun h ↦ h.2 hq₀.2)
        have hΔq₀ : 0 < Δ q₀ := by
          have hHq₀ : tmbRelMeanCurv x w q₀ ≠ 0 :=
            (isFrontNear_rankOne_iff hw (hVU hq₀.1) hq₀.2).mp
              ⟨U, hw.isOpen, hVU hq₀.1, Subset.rfl, hf.2, hrk1⟩
          dsimp [Δ]; rw [hlam_q₀, zero_mul, sub_zero]; exact sq_pos_of_ne_zero hHq₀
        have hk1_cont : ContinuousAt (tmbRelPrincipalCurv1 x w) q₀ :=
          ((hw.contDiffOn_tmbRelMeanCurv.contDiffAt (hw.isOpen.mem_nhds (hVU hq₀.1))).sub
            ((hΔ_cd.contDiffAt (hw.isOpen.mem_nhds (hVU hq₀.1))).sqrt hΔq₀.ne')).continuousAt
        have hlam_cont : ContinuousAt (tmbDensity x w) q₀ :=
          hw.contDiffOn_tmbDensity.continuousOn.continuousAt (hw.isOpen.mem_nhds (hVU hq₀.1))
        refine (tendsto_abs_div_atTop_of_ne_zero hk1_cont hk1_ne hlam_cont hlam_q₀
          (fun q hq ↦ hlam_ne q ⟨hVU hq.1, hq.2⟩)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q hq
        rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).1,
          mul_div_cancel_left₀ _ (hlam_ne q ⟨hVU hq.1, hq.2⟩)]
    · rcases hlam_sign_reg with hlam_pos | hlam_neg
      · refine Or.inl fun q hq ↦ ?_
        have hnot0 : ¬IsRankZeroSingularPoint x q :=
          fun hr0 ↦ hq.2 ((isSingularPoint_iff_rankZero_or_rankOne x q).mpr (Or.inl hr0))
        have hk1Ω_neg : tmbRelPrincipalCurv1 x w q < 0 := hk1Ω_lt_zero hH_le q ⟨hq.1, hnot0⟩
        rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).1] at hk1Ω_neg
        exact neg_of_mul_neg_right hk1Ω_neg (hlam_pos q hq).le
      · refine Or.inr fun q hq ↦ ?_
        have hnot0 : ¬IsRankZeroSingularPoint x q :=
          fun hr0 ↦ hq.2 ((isSingularPoint_iff_rankZero_or_rankOne x q).mpr (Or.inl hr0))
        have hk1Ω_neg : tmbRelPrincipalCurv1 x w q < 0 := hk1Ω_lt_zero hH_le q ⟨hq.1, hnot0⟩
        rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).1] at hk1Ω_neg
        exact pos_of_mul_neg_right hk1Ω_neg (hlam_neg q hq).le
  have hdiv2_of_ge : (∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) →
      (∀ q₀ ∈ V ∩ singularSet x,
        Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[V \ singularSet x] q₀) atTop) ∧
      ((∀ q ∈ V \ singularSet x, tmbPrincipalCurv2 x w q < 0) ∨
       (∀ q ∈ V \ singularSet x, 0 < tmbPrincipalCurv2 x w q)) := by
    intro hH_ge
    refine ⟨fun q₀ hq₀ ↦ ?_, ?_⟩
    · by_cases hr0 : IsRankZeroSingularPoint x q₀
      · obtain ⟨_, _, _, ⟨_, hk2_div⟩, _⟩ := prop_5_1 hf ⟨hVU hq₀.1, hq₀.2⟩ hr0
        have hnhds : 𝓝[V \ singularSet x] q₀ = 𝓝[U \ singularSet x] q₀ :=
          nhdsWithin_eq_iff_eventuallyEqSet.mpr (by
            filter_upwards [hV.mem_nhds hq₀.1] with q hqV
            simp only [Set.mem_sdiff]; exact ⟨fun h ↦ ⟨hVU h.1, h.2⟩, fun h ↦ ⟨hqV, h.2⟩⟩)
        rwa [hnhds]
      · have hrk1 : IsRankOneSingularPoint x q₀ :=
          ((isSingularPoint_iff_rankZero_or_rankOne x q₀).mp hq₀.2).resolve_left hr0
        have hk2_ne : tmbRelPrincipalCurv2 x w q₀ ≠ 0 :=
          (hk2Ω_gt_zero hH_ge q₀ ⟨hq₀.1, hr0⟩).ne'
        have hlam_q₀ : tmbDensity x w q₀ = 0 :=
          not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hq₀.1)).not.mp
            fun h ↦ h.2 hq₀.2)
        have hΔq₀ : 0 < Δ q₀ := by
          have hHq₀ : tmbRelMeanCurv x w q₀ ≠ 0 :=
            (isFrontNear_rankOne_iff hw (hVU hq₀.1) hq₀.2).mp
              ⟨U, hw.isOpen, hVU hq₀.1, Subset.rfl, hf.2, hrk1⟩
          dsimp [Δ]; rw [hlam_q₀, zero_mul, sub_zero]; exact sq_pos_of_ne_zero hHq₀
        have hk2_cont : ContinuousAt (tmbRelPrincipalCurv2 x w) q₀ :=
          ((hw.contDiffOn_tmbRelMeanCurv.contDiffAt (hw.isOpen.mem_nhds (hVU hq₀.1))).add
            ((hΔ_cd.contDiffAt (hw.isOpen.mem_nhds (hVU hq₀.1))).sqrt hΔq₀.ne')).continuousAt
        have hlam_cont : ContinuousAt (tmbDensity x w) q₀ :=
          hw.contDiffOn_tmbDensity.continuousOn.continuousAt (hw.isOpen.mem_nhds (hVU hq₀.1))
        refine (tendsto_abs_div_atTop_of_ne_zero hk2_cont hk2_ne hlam_cont hlam_q₀
          (fun q hq ↦ hlam_ne q ⟨hVU hq.1, hq.2⟩)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q hq
        rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).2,
          mul_div_cancel_left₀ _ (hlam_ne q ⟨hVU hq.1, hq.2⟩)]
    · rcases hlam_sign_reg with hlam_pos | hlam_neg
      · refine Or.inr fun q hq ↦ ?_
        have hnot0 : ¬IsRankZeroSingularPoint x q :=
          fun hr0 ↦ hq.2 ((isSingularPoint_iff_rankZero_or_rankOne x q).mpr (Or.inl hr0))
        have hk2Ω_pos : 0 < tmbRelPrincipalCurv2 x w q := hk2Ω_gt_zero hH_ge q ⟨hq.1, hnot0⟩
        rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).2] at hk2Ω_pos
        exact pos_of_mul_pos_right hk2Ω_pos (hlam_pos q hq).le
      · refine Or.inl fun q hq ↦ ?_
        have hnot0 : ¬IsRankZeroSingularPoint x q :=
          fun hr0 ↦ hq.2 ((isSingularPoint_iff_rankZero_or_rankOne x q).mpr (Or.inl hr0))
        have hk2Ω_pos : 0 < tmbRelPrincipalCurv2 x w q := hk2Ω_gt_zero hH_ge q ⟨hq.1, hnot0⟩
        rw [(relPrincipalCurv_eq_mul_on_regular hw ⟨hVU hq.1, hq.2⟩).2] at hk2Ω_pos
        exact neg_of_mul_pos_right hk2Ω_pos (hlam_neg q hq).le
  have hrk1_sign_imp : ∀ {q₁ : ℝ²}, q₁ ∈ V ∩ singularSet x → IsRankOneSingularPoint x q₁ →
      (HasSmoothExtensionOn (tmbPrincipalCurv2 x w) (singularSet x) (V \ relUmbilicalSet x w) →
        ∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) ∧
      (HasSmoothExtensionOn (tmbPrincipalCurv1 x w) (singularSet x) (V \ relUmbilicalSet x w) →
        ∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) ∧
      ((∀ q₀ ∈ V ∩ singularSet x,
          Tendsto (fun q ↦ |tmbPrincipalCurv1 x w q|) (𝓝[V \ singularSet x] q₀) atTop) →
        ∀ q ∈ V, tmbRelMeanCurv x w q ≤ 0) ∧
      ((∀ q₀ ∈ V ∩ singularSet x,
          Tendsto (fun q ↦ |tmbPrincipalCurv2 x w q|) (𝓝[V \ singularSet x] q₀) atTop) →
        ∀ q ∈ V, 0 ≤ tmbRelMeanCurv x w q) := by
    intro q₁ hq₁ hrk1
    have : NeBot (𝓝[V \ singularSet x] q₁) :=
      mem_closure_iff_nhdsWithin_neBot.mp (hf.1.subset_closure_diff hV hVU hq₁.1)
    have hHq₁_ne : tmbRelMeanCurv x w q₁ ≠ 0 :=
      (isFrontNear_rankOne_iff hw (hVU hq₁.1) hq₁.2).mp
        ⟨U, hw.isOpen, hVU hq₁.1, Subset.rfl, hf.2, hrk1⟩
    have hlam_q₁ : tmbDensity x w q₁ = 0 :=
      not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU hq₁.1)).not.mp
        fun h ↦ h.2 hq₁.2)
    have hq₁_dom : q₁ ∈ V \ relUmbilicalSet x w := ⟨hq₁.1, fun humb ↦ by
      simp only [relUmbilicalSet, mem_ofPred_eq, hlam_q₁, zero_mul, sq_eq_zero_iff] at humb
      exact hHq₁_ne humb⟩
    have not_ext_of_div : ∀ (f : ℝ² → ℝ),
        HasSmoothExtensionOn f (singularSet x) (V \ relUmbilicalSet x w) →
        Tendsto (fun q ↦ |f q|) (𝓝[V \ singularSet x] q₁) atTop → False := by
      rintro f ⟨g, hg_cd, hg_eq⟩ hdiv
      have hlim : Tendsto (fun q ↦ |f q|) (𝓝[V \ singularSet x] q₁) (𝓝 |g q₁|) := by
        have hg_lim : Tendsto (fun q ↦ |g q|) (𝓝[V \ singularSet x] q₁) (𝓝 |g q₁|) := by
          simpa only [Real.norm_eq_abs] using
            (hg_cd.continuousOn.continuousAt (hV_umb_open.mem_nhds hq₁_dom)).norm.tendsto.mono_left
              nhdsWithin_le_nhds
        refine hg_lim.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hV_umb_open.mem_nhds hq₁_dom), self_mem_nhdsWithin] with
          q hqD hqreg
        rw [hg_eq q ⟨hqD, hqreg.2⟩]
      exact not_tendsto_atTop_of_tendsto_nhds hlim hdiv
    refine ⟨fun hext2 ↦ ?_, fun hext1 ↦ ?_, fun hdiv1 ↦ ?_, fun hdiv2 ↦ ?_⟩
    · rcases hH_sign with hge | hle
      · exact absurd ((hdiv2_of_ge hge).1 q₁ hq₁) (not_ext_of_div _ hext2)
      · exact hle
    · rcases hH_sign with hge | hle
      · exact hge
      · exact absurd ((hdiv1_of_le hle).1 q₁ hq₁) (not_ext_of_div _ hext1)
    · rcases hH_sign with hge | hle
      · exact absurd (hdiv1 q₁ hq₁) (not_ext_of_div _ (hext1_of_ge hge))
      · exact hle
    · rcases hH_sign with hge | hle
      · exact hge
      · exact absurd (hdiv2 q₁ hq₁) (not_ext_of_div _ (hext2_of_le hle))
  refine ⟨V, hVU, hV, hpV, hK_ne, hprod_nn, hH_sign,
    fun hle ↦ ⟨hext2_of_le hle, fun hno ↦ humb_eq_rk0 hno ▸ hext2_of_le hle⟩,
    fun hge ↦ ⟨hext1_of_ge hge, fun hno ↦ humb_eq_rk0 hno ▸ hext1_of_ge hge⟩,
    fun ⟨q₁, hq₁, hrk1⟩ ↦ ⟨⟨(hrk1_sign_imp hq₁ hrk1).1, hext2_of_le⟩,
      ⟨(hrk1_sign_imp hq₁ hrk1).2.1, hext1_of_ge⟩⟩,
    hdiv1_of_le, hdiv2_of_ge,
    fun ⟨q₁, hq₁, hrk1⟩ ↦ ⟨⟨(hrk1_sign_imp hq₁ hrk1).2.2.1, fun hle ↦ (hdiv1_of_le hle).1⟩,
      ⟨(hrk1_sign_imp hq₁ hrk1).2.2.2, fun hge ↦ (hdiv2_of_ge hge).1⟩⟩⟩

end

end Papers.arxiv_2011_09511
