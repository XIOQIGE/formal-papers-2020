module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Optimization.Conic.ExponentialCone
public import Papers.arxiv_2005_01136.GeomAndRootDetCones

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Logarithm Cones, Dual Logarithm Cones, and Extended Formulations

This module formalizes under standard Lean axioms the logarithm cone ($\mathcal{K}_{\log}$),
its dual cone ($\mathcal{K}_{\log}^\ast$), regularity, exact Hilbert duality, the repaired
exponential-cone extended formulation, and the counterexample to `eq:cones:log` with constant $1$
from Coey, Kapelevich, and Vielma, *Solving natural conic formulations with Hypatia.jl*
(`arXiv:2005.01136`, Subsection 4.5).

## Main declarations

- `Papers.arxiv_2005_01136.logConeOpen`, `Papers.arxiv_2005_01136.logConeSet`,
  `Papers.arxiv_2005_01136.logCone`, `Papers.arxiv_2005_01136.logDualConeOpen`,
  `Papers.arxiv_2005_01136.logDualConeSet`, `Papers.arxiv_2005_01136.logDualCone`,
  `Papers.arxiv_2005_01136.innerDual_logCone`, `Papers.arxiv_2005_01136.isRegular_logCone`,
  `Papers.arxiv_2005_01136.logConeEF`, `Papers.arxiv_2005_01136.not_logCone_ef_const_one_d_two`.

## Source correspondence

- `sections/cones.tex` (, , lines 251–278):
  `logConeOpen`, `logCone`, `logDualCone`, `innerDual_logCone`, `isRegular_logCone`,
  repaired `logConeEF`, and counterexample `not_logCone_ef_const_one_d_two`.

## Formalization Notes

- In `sections/cones.tex` (, line 276), the extended formulation of
  $\mathcal{K}_{\log}$ writes $(\theta_i, 1, w_i) \in \mathcal{K}_{\log}$ with the constant $1$
  in place of the perspective variable $v$. As proved in `not_logCone_ef_const_one_d_two`, for
  $d = 2$ both $(1, 2, (2, 2)) \notin \mathcal{K}_{\log}$ (which satisfies the RHS with
  $\theta = (1/2, 1/2)$) and $(0, 1/2, (1/2, 1/2)) \in \mathcal{K}_{\log}$ (for which no
  $\theta$ satisfies the RHS) violate the stated equivalence. Replacing the constant $1$ by $v$
  (equivalently $(\theta_i, v, w_i) \in \mathcal{K}_{\exp}$) restores exact equivalence
  (`logConeEF`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

lemma continuous_tripleVec (d : ℕ) :
    Continuous (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ tripleVec p.1 p.2.1 p.2.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (WithLp.toLp 2 (p.1, p.2.1), p.2.2)) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      (((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  exact (splitTwoEquiv d).continuous.comp h1

/-- Continuous linear functional projecting onto the first coordinate `fstCoord z`. -/
noncomputable def fstCoordCLM (d : ℕ) : EuclideanSpace ℝ (Fin (2 + d)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fstCoord, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear functional projecting onto the second coordinate `sndCoord z`. -/
noncomputable def sndCoordCLM (d : ℕ) : EuclideanSpace ℝ (Fin (2 + d)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := sndCoord, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear map projecting onto the trailing `d` coordinates `restVec z`. -/
noncomputable def restVecCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (2 + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := restVec
      map_add' := fun x y ↦ by
        ext i; rw [restVec_apply, PiLp.add_apply, PiLp.add_apply, restVec_apply, restVec_apply]
      map_smul' := fun c x ↦ by
        ext i
        rw [restVec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply,
          smul_eq_mul, restVec_apply] }

lemma restVec_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin (2 + d))) :
    restVec (x + y) = restVec x + restVec y := (restVecCLM d).map_add x y

lemma restVec_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (2 + d))) :
    restVec (c • x) = c • restVec x := (restVecCLM d).map_smul c x

lemma restVec_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin (2 + d))) :
    restVec (-x) = -restVec x := (restVecCLM d).map_neg x

lemma restVec_zero (d : ℕ) :
    restVec (0 : EuclideanSpace ℝ (Fin (2 + d))) = 0 := (restVecCLM d).map_zero

private lemma tendsto_finset_sum_nhds {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_nhds {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {U : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Logarithm cone, dual cone, repaired EF, and `eq:cones:log` counterexample -/

/-- Open generating set of `logCone`:
`{(u, v, w) : 0 < v ∧ (∀ i, 0 < w i) ∧ u ≤ ∑ i, v * Real.log (w i / v)}`. -/
def logConeOpen (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + d))) :=
  {z | 0 < sndCoord z ∧ (∀ i : Fin d, 0 < restVec z i) ∧
    fstCoord z ≤ ∑ i : Fin d, sndCoord z * Real.log (restVec z i / sndCoord z)}

/-- Closed carrier set of `logCone`, coinciding with `closure (logConeOpen d)` when `0 < d`. -/
def logConeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + d))) :=
  {z | (0 < sndCoord z ∧ (∀ i : Fin d, 0 < restVec z i) ∧
      fstCoord z ≤ ∑ i : Fin d, sndCoord z * Real.log (restVec z i / sndCoord z)) ∨
    (sndCoord z = 0 ∧ fstCoord z ≤ 0 ∧ ∀ i : Fin d, 0 ≤ restVec z i)}

theorem mem_logConeSet_iff_exists_expCone {d : ℕ} (hd : 0 < d)
    (z : EuclideanSpace ℝ (Fin (2 + d))) :
    z ∈ logConeSet d ↔ ∃ θ : EuclideanSpace ℝ (Fin d),
      fstCoord z ≤ inner ℝ (onesVec d) θ ∧
      ∀ i : Fin d, ProperCone.expTriple (θ i) (sndCoord z) (restVec z i) ∈ expCone3 := by
  refine ⟨fun hz ↦ ?_, fun ⟨θ, hsum, hexp⟩ ↦ ?_⟩
  · rcases hz with ⟨hv, hw, hu⟩ | ⟨hv0, hu0, hw0⟩
    · refine ⟨WithLp.toLp 2 fun i ↦ sndCoord z * Real.log (restVec z i / sndCoord z), ?_,
        fun i ↦ ?_⟩
      · rw [inner_onesVec_left]; exact hu
      · rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff]
        refine Or.inl ⟨hv, ?_⟩
        change sndCoord z * Real.exp (sndCoord z * Real.log (restVec z i / sndCoord z) /
          sndCoord z) ≤ restVec z i
        rw [mul_div_cancel_left₀ _ hv.ne', Real.exp_log (div_pos (hw i) hv),
          mul_div_cancel₀ _ hv.ne']
    · refine ⟨0, ?_, fun i ↦ ?_⟩
      · simpa [inner_onesVec_left] using hu0
      · rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff]
        exact Or.inr ⟨le_rfl, hv0, hw0 i⟩
  · rw [inner_onesVec_left] at hsum
    have h0 := hexp ⟨0, hd⟩
    rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at h0
    rcases h0 with ⟨hv, _⟩ | ⟨_, hv0, _⟩
    · have hw : ∀ i : Fin d, 0 < restVec z i := fun i ↦ by
        have hi := hexp i
        rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at hi
        rcases hi with ⟨_, hle⟩ | ⟨_, hv0, _⟩
        · exact (mul_pos hv (Real.exp_pos _)).trans_le hle
        · exact False.elim (hv.ne' hv0)
      have hθ : ∀ i : Fin d, θ i ≤ sndCoord z * Real.log (restVec z i / sndCoord z) := fun i ↦ by
        have hi := hexp i
        rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at hi
        rcases hi with ⟨_, hle⟩ | ⟨_, hv0, _⟩
        · have hexp_le : Real.exp (θ i / sndCoord z) ≤ restVec z i / sndCoord z :=
            (le_div_iff₀' hv).mpr hle
          have hdiv : θ i / sndCoord z ≤ Real.log (restVec z i / sndCoord z) :=
            (Real.le_log_iff_exp_le (div_pos (hw i) hv)).mpr hexp_le
          exact ((div_le_iff₀ hv).mp hdiv).trans_eq (mul_comm _ _)
        · exact False.elim (hv.ne' hv0)
      exact Or.inl ⟨hv, hw, hsum.trans (Finset.sum_le_sum fun i _ ↦ hθ i)⟩
    · have hθ : ∀ i : Fin d, θ i ≤ 0 := fun i ↦ by
        have hi := hexp i
        rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at hi
        rcases hi with ⟨hv, _⟩ | ⟨hθi, _, _⟩
        · exact False.elim (hv.ne hv0.symm)
        · exact hθi
      have hw : ∀ i : Fin d, 0 ≤ restVec z i := fun i ↦ by
        have hi := hexp i
        rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff] at hi
        rcases hi with ⟨hv, _⟩ | ⟨_, _, hwi⟩
        · exact False.elim (hv.ne hv0.symm)
        · exact hwi
      exact Or.inr ⟨hv0, hsum.trans (Finset.sum_nonpos fun i _ ↦ hθ i), hw⟩

theorem isClosed_logConeSet (d : ℕ) : IsClosed (logConeSet d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro z_seq z hz_seq hz_lim
  have hv_lim : Filter.Tendsto (fun n ↦ sndCoord (z_seq n)) Filter.atTop (nhds (sndCoord z)) :=
    (sndCoordCLM d).continuous.continuousAt.tendsto.comp hz_lim
  have hu_lim : Filter.Tendsto (fun n ↦ fstCoord (z_seq n)) Filter.atTop (nhds (fstCoord z)) :=
    (fstCoordCLM d).continuous.continuousAt.tendsto.comp hz_lim
  have hw_lim : ∀ i : Fin d, Filter.Tendsto (fun n ↦ restVec (z_seq n) i) Filter.atTop
      (nhds (restVec z i)) := fun i ↦
    ((PiLp.continuous_apply 2 _ i).comp (restVecCLM d).continuous).continuousAt.tendsto.comp
      hz_lim
  have hv_nn : 0 ≤ sndCoord z :=
    ge_of_tendsto hv_lim (Filter.Eventually.of_forall fun n ↦ by
      rcases hz_seq n with ⟨hv, _⟩ | ⟨hv, _⟩ <;> linarith)
  have hw_nn : ∀ i : Fin d, 0 ≤ restVec z i := fun i ↦
    ge_of_tendsto (hw_lim i) (Filter.Eventually.of_forall fun n ↦ by
      rcases hz_seq n with ⟨_, hw, _⟩ | ⟨_, _, hw⟩
      · exact (hw i).le
      · exact hw i)
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hbound : ∀ n : ℕ, fstCoord (z_seq n) ≤ ∑ _i : Fin d,
        (sndCoord (z_seq n) * (restVec (z_seq n) _i - 1) -
          sndCoord (z_seq n) * Real.log (sndCoord (z_seq n))) := fun n ↦ by
      rcases hz_seq n with ⟨hv_n, hw_n, hu_n⟩ | ⟨hv_n0, hu_n0, _⟩
      · refine hu_n.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Real.log_div (hw_n i).ne' hv_n.ne', mul_sub]
        have hlog : Real.log (restVec (z_seq n) i) ≤ restVec (z_seq n) i - 1 :=
          Real.log_le_sub_one_of_pos (hw_n i)
        linarith [mul_le_mul_of_nonneg_left hlog hv_n.le]
      · simp [hv_n0, hu_n0]
    have hrhs_lim : Filter.Tendsto (fun n ↦ ∑ i : Fin d,
        (sndCoord (z_seq n) * (restVec (z_seq n) i - 1) -
          sndCoord (z_seq n) * Real.log (sndCoord (z_seq n)))) Filter.atTop (nhds 0) := by
      have hterm : ∀ i : Fin d, Filter.Tendsto (fun n ↦
          sndCoord (z_seq n) * (restVec (z_seq n) i - 1) -
            sndCoord (z_seq n) * Real.log (sndCoord (z_seq n))) Filter.atTop (nhds 0) := fun i ↦ by
        have hsub : Filter.Tendsto (fun n ↦ restVec (z_seq n) i - 1) Filter.atTop
            (nhds (restVec z i - 1)) :=
          (hw_lim i).sub (tendsto_const_nhds (x := (1 : ℝ)))
        have h1 := hv_lim.mul hsub
        have h2 := Real.continuous_mul_log.continuousAt.tendsto.comp hv_lim
        simpa [← hv0] using h1.sub h2
      simpa using tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hterm i
    exact Or.inr ⟨hv0.symm, le_of_tendsto_of_tendsto' hu_lim hrhs_lim hbound, hw_nn⟩
  · have hev_v : ∀ᶠ n in Filter.atTop, sndCoord z / 2 < sndCoord (z_seq n) :=
      hv_lim (Ioi_mem_nhds (by linarith))
    have hw_pos : ∀ i : Fin d, 0 < restVec z i := fun i₀ ↦ by
      by_contra hle; push Not at hle
      have hi₀_eq : restVec z i₀ = 0 := le_antisymm hle (hw_nn i₀)
      let S₀ : ℝ := ∑ j ∈ Finset.univ.erase i₀, restVec z j
      let B : ℝ := |fstCoord z| + 1 + S₀ + 1
      have hdiv_tend : Filter.Tendsto (fun n ↦ restVec (z_seq n) i₀ / sndCoord (z_seq n))
          Filter.atTop (nhds 0) := by
        have h := (hw_lim i₀).div hv_lim hv_pos.ne'
        rw [hi₀_eq, zero_div] at h
        exact h
      let M : ℝ := -(2 * B / sndCoord z + 1)
      have hev_small : ∀ᶠ n in Filter.atTop,
          restVec (z_seq n) i₀ / sndCoord (z_seq n) < Real.exp M :=
        hdiv_tend (Iio_mem_nhds (Real.exp_pos M))
      have hev_u : ∀ᶠ n in Filter.atTop, fstCoord z - 1 < fstCoord (z_seq n) :=
        hu_lim (Ioi_mem_nhds (by linarith))
      have hev_sum : ∀ᶠ n in Filter.atTop,
          ∑ j ∈ Finset.univ.erase i₀, restVec (z_seq n) j < S₀ + 1 :=
        (tendsto_finset_sum_nhds (Finset.univ.erase i₀) fun j _ ↦ hw_lim j)
          (Iio_mem_nhds (by dsimp [S₀]; linarith))
      obtain ⟨n, hv_n, hu_n, hsum_n, hsm_n⟩ :=
        (hev_v.and (hev_u.and (hev_sum.and hev_small))).exists
      have hv_pos_n : 0 < sndCoord (z_seq n) := by linarith
      rcases hz_seq n with ⟨_, hw_n, hle_n⟩ | ⟨hv_n0, _⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hle_n
        have hrem : ∑ j ∈ Finset.univ.erase i₀,
            sndCoord (z_seq n) * Real.log (restVec (z_seq n) j / sndCoord (z_seq n)) ≤
            ∑ j ∈ Finset.univ.erase i₀, restVec (z_seq n) j :=
          Finset.sum_le_sum fun j _ ↦ by
            have hlog : Real.log (restVec (z_seq n) j / sndCoord (z_seq n)) ≤
                restVec (z_seq n) j / sndCoord (z_seq n) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos (hw_n j) hv_pos_n)
            have hmul := mul_le_mul_of_nonneg_left hlog hv_pos_n.le
            rw [mul_sub, mul_div_cancel₀ _ hv_pos_n.ne'] at hmul
            linarith
        have hlog_i0 : Real.log (restVec (z_seq n) i₀ / sndCoord (z_seq n)) < M :=
          (Real.log_lt_iff_lt_exp (div_pos (hw_n i₀) hv_pos_n)).mpr hsm_n
        have hM_neg : M < 0 := by
          have : 0 ≤ B := by
            have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun j _ ↦ hw_nn j
            positivity
          dsimp [M]; linarith [div_nonneg (mul_nonneg zero_le_two this) hv_pos.le]
        have hprod_i0 : sndCoord (z_seq n) * Real.log (restVec (z_seq n) i₀ / sndCoord (z_seq n)) ≤
            -B := by
          have h1 := mul_lt_mul_of_pos_left hlog_i0 hv_pos_n
          have h2 : sndCoord (z_seq n) * M < (sndCoord z / 2) * M :=
            mul_lt_mul_of_neg_right hv_n hM_neg
          have h3 : (sndCoord z / 2) * M = -B - sndCoord z / 2 := by
            dsimp [M]; field_simp [hv_pos.ne']; ring
          linarith
        linarith [neg_abs_le (fstCoord z)]
      · linarith
    have hu_lim_rhs : Filter.Tendsto (fun n ↦ ∑ i : Fin d,
        sndCoord (z_seq n) * Real.log (restVec (z_seq n) i / sndCoord (z_seq n)))
        Filter.atTop (nhds (∑ i : Fin d, sndCoord z * Real.log (restVec z i / sndCoord z))) :=
      tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        hv_lim.mul ((Real.continuousAt_log (div_pos (hw_pos i) hv_pos).ne').tendsto.comp
          ((hw_lim i).div hv_lim hv_pos.ne'))
    refine Or.inl ⟨hv_pos, hw_pos, le_of_tendsto_of_tendsto hu_lim hu_lim_rhs ?_⟩
    filter_upwards [hev_v] with n hv_n
    rcases hz_seq n with ⟨_, _, hu_n⟩ | ⟨hv_n0, _⟩
    · exact hu_n
    · linarith

theorem closure_logConeOpen_eq (d : ℕ) :
    closure (logConeOpen d) = logConeSet d := by
  refine subset_antisymm (closure_minimal (fun _ h ↦ Or.inl h) (isClosed_logConeSet d)) ?_
  intro z hz
  rcases hz with hz_open | ⟨hv0, hu0, hw0⟩
  · exact subset_closure hz_open
  · rw [mem_closure_iff_seq_limit]
    let seq : ℕ → EuclideanSpace ℝ (Fin (2 + d)) := fun n ↦
      tripleVec (fstCoord z) (1 / ((n : ℝ) + 1)) (WithLp.toLp 2 fun i ↦ restVec z i + 1 / (n + 1))
    refine ⟨seq, fun n ↦ ?_, ?_⟩
    · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨by simpa [seq] using hε, fun i ↦ ?_, ?_⟩
      · simpa [seq] using add_pos_of_nonneg_of_pos (hw0 i) hε
      · have hlog : ∀ i : Fin d, 0 ≤ (1 / ((n : ℝ) + 1)) *
            Real.log ((restVec z i + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1))) := fun i ↦ by
          refine mul_nonneg hε.le (Real.log_nonneg ?_)
          exact (one_le_div hε).mpr (by linarith [hw0 i])
        simpa [seq] using hu0.trans (Finset.sum_nonneg fun i _ ↦ hlog i)
    · have hz_eq : z = tripleVec (fstCoord z) 0 (restVec z) := by rw [← hv0, tripleVec_eta]
      rw [hz_eq]
      have hvec : Filter.Tendsto (fun n : ℕ ↦ WithLp.toLp 2 fun i : Fin d ↦
          restVec z i + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (restVec z)) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ fun i : Fin d ↦
            restVec z i + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds fun i : Fin d ↦ restVec z i) :=
          tendsto_pi_nhds.mpr fun i ↦ by
            have hadd := (tendsto_const_nhds (x := restVec z i)).add
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using hadd
        have h2 : Filter.Tendsto (fun n : ℕ ↦ WithLp.toLp 2 fun i : Fin d ↦
            restVec z i + 1 / ((n : ℝ) + 1)) Filter.atTop
            (nhds (WithLp.toLp 2 fun i : Fin d ↦ restVec z i)) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp h1
        exact h2
      have htriple : Filter.Tendsto (fun n : ℕ ↦ (fstCoord z, 1 / ((n : ℝ) + 1),
          WithLp.toLp 2 fun i : Fin d ↦ restVec z i + 1 / ((n : ℝ) + 1)))
          Filter.atTop (nhds (fstCoord z, (0 : ℝ), restVec z)) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact (tendsto_const_nhds (x := fstCoord z)).prodMk
          (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk hvec)
      exact (continuous_tripleVec d).continuousAt.tendsto.comp htriple

/-- Logarithm cone $\mathcal{K}_{\log} = \mathrm{cl}\{(u, v, w) \in \mathbb{R} \times
\mathbb{R}_{>} \times \mathbb{R}_{>}^d : u \le \sum_i v \log(w_i / v)\}$ (`eq:log`, $d \ge 1$). -/
noncomputable def logCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (2 + d))) where
  carrier := closure (logConeOpen d)
  add_mem' {a b} ha hb := by
    rw [closure_logConeOpen_eq d, mem_logConeSet_iff_exists_expCone hd] at ha hb ⊢
    obtain ⟨θa, ha_sum, ha_exp⟩ := ha
    obtain ⟨θb, hb_sum, hb_exp⟩ := hb
    refine ⟨θa + θb, ?_, fun i ↦ ?_⟩
    · rw [inner_add_right, show fstCoord (a + b) = fstCoord a + fstCoord b from rfl]
      exact add_le_add ha_sum hb_sum
    · have htri : ProperCone.expTriple ((θa + θb) i) (sndCoord (a + b)) (restVec (a + b) i) =
          ProperCone.expTriple (θa i) (sndCoord a) (restVec a i) +
            ProperCone.expTriple (θb i) (sndCoord b) (restVec b i) := by
        rw [PiLp.add_apply, restVec_add, PiLp.add_apply,
          show sndCoord (a + b) = sndCoord a + sndCoord b from rfl, ProperCone.expTriple_add]
      rw [htri]
      exact expCone3.add_mem (ha_exp i) (hb_exp i)
  zero_mem' := by
    rw [closure_logConeOpen_eq d]
    exact Or.inr ⟨rfl, le_rfl, fun i ↦ by simp⟩
  smul_mem' c {a} ha := by
    change c • a ∈ closure (logConeOpen d)
    rw [closure_logConeOpen_eq d, mem_logConeSet_iff_exists_expCone hd] at ha ⊢
    obtain ⟨θ, hsum, hexp⟩ := ha
    refine ⟨(c : ℝ) • θ, ?_, fun i ↦ ?_⟩
    · rw [inner_smul_right, show fstCoord (c • a) = (c : ℝ) * fstCoord a from rfl]
      exact mul_le_mul_of_nonneg_left hsum c.2
    · have htri : ProperCone.expTriple (((c : ℝ) • θ) i) (sndCoord (c • a))
          (restVec (c • a) i) =
          (c : ℝ) • ProperCone.expTriple (θ i) (sndCoord a) (restVec a i) := by
        rw [PiLp.smul_apply, smul_eq_mul,
          show restVec (c • a) i = (c : ℝ) * restVec a i from by
            rw [show (c • a : EuclideanSpace ℝ (Fin (2 + d))) = (c : ℝ) • a from rfl,
              restVec_smul, PiLp.smul_apply, smul_eq_mul],
          show sndCoord (c • a) = (c : ℝ) * sndCoord a from rfl, ProperCone.expTriple_smul]
      change ProperCone.expTriple (((c : ℝ) • θ) i) (sndCoord (c • a))
        (restVec (c • a) i) ∈ expCone3
      rw [htri]
      exact expCone3.smul_mem (hexp i) c.2
  isClosed' := isClosed_closure

lemma logCone_def (d : ℕ) (hd : 0 < d) :
    (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d)))) = closure (logConeOpen d) := rfl

lemma logCone_coe_eq_logConeSet (d : ℕ) (hd : 0 < d) :
    (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d)))) = logConeSet d :=
  closure_logConeOpen_eq d

@[simp, grind =] lemma mem_logCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (2 + d))} :
    z ∈ logCone d hd ↔
      (0 < sndCoord z ∧ (∀ i : Fin d, 0 < restVec z i) ∧
        fstCoord z ≤ ∑ i : Fin d, sndCoord z * Real.log (restVec z i / sndCoord z)) ∨
      (sndCoord z = 0 ∧ fstCoord z ≤ 0 ∧ ∀ i : Fin d, 0 ≤ restVec z i) := by
  change z ∈ closure (logConeOpen d) ↔ _
  rw [closure_logConeOpen_eq d]; rfl

theorem mem_logCone_iff_exists_expCone {d : ℕ} (hd : 0 < d)
    (z : EuclideanSpace ℝ (Fin (2 + d))) :
    z ∈ logCone d hd ↔ ∃ θ : EuclideanSpace ℝ (Fin d),
      fstCoord z ≤ inner ℝ (onesVec d) θ ∧
      ∀ i : Fin d, ProperCone.expTriple (θ i) (sndCoord z) (restVec z i) ∈ expCone3 := by
  change z ∈ closure (logConeOpen d) ↔ _
  rw [closure_logConeOpen_eq d, mem_logConeSet_iff_exists_expCone hd]

/-- Open generating set of `logDualCone`:
`{(u, v, w) : u < 0 ∧ (∀ i, 0 < w i) ∧ ∑ i, u * (Real.log (-w i / u) + 1) ≤ v}`. -/
def logDualConeOpen (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + d))) :=
  {z | fstCoord z < 0 ∧ (∀ i : Fin d, 0 < restVec z i) ∧
    ∑ i : Fin d, fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1) ≤ sndCoord z}

/-- Closed carrier set of `logDualCone`, coinciding with `closure (logDualConeOpen d)`. -/
def logDualConeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin (2 + d))) :=
  {z | (fstCoord z < 0 ∧ (∀ i : Fin d, 0 < restVec z i) ∧
      ∑ i : Fin d, fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1) ≤ sndCoord z) ∨
    (fstCoord z = 0 ∧ 0 ≤ sndCoord z ∧ ∀ i : Fin d, 0 ≤ restVec z i)}

theorem isClosed_logDualConeSet (d : ℕ) : IsClosed (logDualConeSet d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro z_seq z hz_seq hz_lim
  have hu_lim : Filter.Tendsto (fun n ↦ fstCoord (z_seq n)) Filter.atTop (nhds (fstCoord z)) :=
    (fstCoordCLM d).continuous.continuousAt.tendsto.comp hz_lim
  have hv_lim : Filter.Tendsto (fun n ↦ sndCoord (z_seq n)) Filter.atTop (nhds (sndCoord z)) :=
    (sndCoordCLM d).continuous.continuousAt.tendsto.comp hz_lim
  have hw_lim : ∀ i : Fin d, Filter.Tendsto (fun n ↦ restVec (z_seq n) i) Filter.atTop
      (nhds (restVec z i)) := fun i ↦
    ((PiLp.continuous_apply 2 _ i).comp (restVecCLM d).continuous).continuousAt.tendsto.comp
      hz_lim
  have hu_np : fstCoord z ≤ 0 :=
    le_of_tendsto hu_lim (Filter.Eventually.of_forall fun n ↦ by
      rcases hz_seq n with ⟨hu, _⟩ | ⟨hu, _⟩ <;> linarith)
  have hw_nn : ∀ i : Fin d, 0 ≤ restVec z i := fun i ↦
    ge_of_tendsto (hw_lim i) (Filter.Eventually.of_forall fun n ↦ by
      rcases hz_seq n with ⟨_, hw, _⟩ | ⟨_, _, hw⟩
      · exact (hw i).le
      · exact hw i)
  rcases eq_or_lt_of_le hu_np with hu0 | hu_neg
  · have hbound : ∀ n : ℕ, ∑ _i : Fin d,
        ((-fstCoord (z_seq n)) * Real.log (-fstCoord (z_seq n)) -
          (-fstCoord (z_seq n)) * restVec (z_seq n) _i) ≤ sndCoord (z_seq n) := fun n ↦ by
      rcases hz_seq n with ⟨hu_n, hw_n, hv_n⟩ | ⟨hu_n0, hv_n0, _⟩
      · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hv_n
        have hpos : 0 < -fstCoord (z_seq n) := neg_pos.mpr hu_n
        rw [show -restVec (z_seq n) i / fstCoord (z_seq n) =
            restVec (z_seq n) i / (-fstCoord (z_seq n)) by ring,
          Real.log_div (hw_n i).ne' hpos.ne']
        have hlog : Real.log (restVec (z_seq n) i) ≤ restVec (z_seq n) i - 1 :=
          Real.log_le_sub_one_of_pos (hw_n i)
        nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le]
      · simp [hu_n0, hv_n0]
    have hlhs_lim : Filter.Tendsto (fun n ↦ ∑ i : Fin d,
        ((-fstCoord (z_seq n)) * Real.log (-fstCoord (z_seq n)) -
          (-fstCoord (z_seq n)) * restVec (z_seq n) i)) Filter.atTop (nhds 0) := by
      have hterm : ∀ i : Fin d, Filter.Tendsto (fun n ↦
          (-fstCoord (z_seq n)) * Real.log (-fstCoord (z_seq n)) -
            (-fstCoord (z_seq n)) * restVec (z_seq n) i) Filter.atTop (nhds 0) := fun i ↦ by
        have h1 := Real.continuous_mul_log.continuousAt.tendsto.comp hu_lim.neg
        have h2 := hu_lim.neg.mul (hw_lim i)
        simpa [hu0] using h1.sub h2
      simpa using tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hterm i
    exact Or.inr ⟨hu0, le_of_tendsto_of_tendsto' hlhs_lim hv_lim hbound, hw_nn⟩
  · have hev_u : ∀ᶠ n in Filter.atTop, fstCoord (z_seq n) < fstCoord z / 2 :=
      hu_lim (Iio_mem_nhds (by linarith))
    have hw_pos : ∀ i : Fin d, 0 < restVec z i := fun i₀ ↦ by
      by_contra hle; push Not at hle
      have hi₀_eq : restVec z i₀ = 0 := le_antisymm hle (hw_nn i₀)
      let S₀ : ℝ := ∑ j ∈ Finset.univ.erase i₀, restVec z j
      let B : ℝ := |sndCoord z| + 1 + S₀ + 1
      have hdiv_tend : Filter.Tendsto (fun n ↦ -restVec (z_seq n) i₀ / fstCoord (z_seq n))
          Filter.atTop (nhds 0) := by
        have h := (hw_lim i₀).neg.div hu_lim hu_neg.ne
        rw [hi₀_eq, neg_zero, zero_div] at h
        exact h
      let M : ℝ := -(2 * B / (-fstCoord z) + 2)
      have hev_small : ∀ᶠ n in Filter.atTop,
          -restVec (z_seq n) i₀ / fstCoord (z_seq n) < Real.exp M :=
        hdiv_tend (Iio_mem_nhds (Real.exp_pos M))
      have hev_v : ∀ᶠ n in Filter.atTop, sndCoord (z_seq n) < sndCoord z + 1 :=
        hv_lim (Iio_mem_nhds (by linarith))
      have hev_sum : ∀ᶠ n in Filter.atTop,
          ∑ j ∈ Finset.univ.erase i₀, restVec (z_seq n) j < S₀ + 1 :=
        (tendsto_finset_sum_nhds (Finset.univ.erase i₀) fun j _ ↦ hw_lim j)
          (Iio_mem_nhds (by dsimp [S₀]; linarith))
      obtain ⟨n, hu_n, hv_n, hsum_n, hsm_n⟩ :=
        (hev_u.and (hev_v.and (hev_sum.and hev_small))).exists
      have hu_neg_n : fstCoord (z_seq n) < 0 := by linarith
      rcases hz_seq n with ⟨_, hw_n, hle_n⟩ | ⟨hu_n0, _⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hle_n
        have hrem : -(∑ j ∈ Finset.univ.erase i₀, restVec (z_seq n) j) ≤
            ∑ j ∈ Finset.univ.erase i₀,
              fstCoord (z_seq n) * (Real.log (-restVec (z_seq n) j / fstCoord (z_seq n)) + 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hpos_neg : 0 < -fstCoord (z_seq n) := neg_pos.mpr hu_neg_n
          have hlog : Real.log (-restVec (z_seq n) j / fstCoord (z_seq n)) ≤
              -restVec (z_seq n) j / fstCoord (z_seq n) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw_n j)) hu_neg_n)
          have hstep : -restVec (z_seq n) j / fstCoord (z_seq n) =
              restVec (z_seq n) j / (-fstCoord (z_seq n)) := by ring
          have hmul := mul_le_mul_of_nonneg_left (by linarith :
            Real.log (-restVec (z_seq n) j / fstCoord (z_seq n)) + 1 ≤
              restVec (z_seq n) j / (-fstCoord (z_seq n))) hpos_neg.le
          rw [mul_div_cancel₀ _ hpos_neg.ne'] at hmul
          linarith
        have hlog_i0 : Real.log (-restVec (z_seq n) i₀ / fstCoord (z_seq n)) < M :=
          (Real.log_lt_iff_lt_exp
            (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw_n i₀)) hu_neg_n)).mpr hsm_n
        have hM1 : M + 1 < 0 := by
          have : 0 ≤ B := by
            have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun j _ ↦ hw_nn j
            positivity
          dsimp [M]; linarith [div_nonneg (mul_nonneg zero_le_two this) (neg_pos.mpr hu_neg).le]
        have hprod_i0 : B ≤ fstCoord (z_seq n) *
            (Real.log (-restVec (z_seq n) i₀ / fstCoord (z_seq n)) + 1) := by
          have h1 : (-fstCoord (z_seq n)) * (-(M + 1)) <
              (-fstCoord (z_seq n)) *
                (-(Real.log (-restVec (z_seq n) i₀ / fstCoord (z_seq n)) + 1)) :=
            mul_lt_mul_of_pos_left (by linarith) (neg_pos.mpr hu_neg_n)
          have h2 : (-fstCoord z / 2) * (-(M + 1)) < (-fstCoord (z_seq n)) * (-(M + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by linarith)
          have h3 : (-fstCoord z / 2) * (-(M + 1)) = B + (-fstCoord z) / 2 := by
            dsimp [M]; field_simp [hu_neg.ne]; ring
          linarith
        linarith [le_abs_self (sndCoord z)]
      · linarith
    have hlhs_lim : Filter.Tendsto (fun n ↦ ∑ i : Fin d,
        fstCoord (z_seq n) * (Real.log (-restVec (z_seq n) i / fstCoord (z_seq n)) + 1))
        Filter.atTop (nhds (∑ i : Fin d,
          fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1))) :=
      tendsto_finset_sum_nhds Finset.univ fun i _ ↦
        hu_lim.mul (((Real.continuousAt_log
          (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw_pos i)) hu_neg).ne').tendsto.comp
          ((hw_lim i).neg.div hu_lim hu_neg.ne)).add tendsto_const_nhds)
    refine Or.inl ⟨hu_neg, hw_pos, le_of_tendsto_of_tendsto hlhs_lim hv_lim ?_⟩
    filter_upwards [hev_u] with n hu_n
    rcases hz_seq n with ⟨_, _, hv_n⟩ | ⟨hu_n0, _⟩
    · exact hv_n
    · linarith

theorem closure_logDualConeOpen_eq (d : ℕ) :
    closure (logDualConeOpen d) = logDualConeSet d := by
  refine subset_antisymm (closure_minimal (fun _ h ↦ Or.inl h) (isClosed_logDualConeSet d)) ?_
  intro z hz
  rcases hz with hz_open | ⟨hu0, hv0, hw0⟩
  · exact subset_closure hz_open
  · rw [mem_closure_iff_seq_limit]
    let seq : ℕ → EuclideanSpace ℝ (Fin (2 + d)) := fun n ↦
      tripleVec (-1 / ((n : ℝ) + 1)) (sndCoord z) (WithLp.toLp 2 fun i ↦ restVec z i + 1 / (n + 1))
    refine ⟨seq, fun n ↦ ?_, ?_⟩
    · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hneg_eps : (-1 : ℝ) / ((n : ℝ) + 1) < 0 := by
        simpa [neg_div] using neg_lt_zero.mpr hε
      refine ⟨by simpa [seq] using hneg_eps, fun i ↦ ?_, ?_⟩
      · simpa [seq] using add_pos_of_nonneg_of_pos (hw0 i) hε
      · have hterm : ∀ i : Fin d, (-1 / ((n : ℝ) + 1)) *
            (Real.log (-(restVec z i + 1 / ((n : ℝ) + 1)) / (-1 / ((n : ℝ) + 1))) + 1) ≤ 0 := by
          intro i
          refine mul_nonpos_of_nonpos_of_nonneg hneg_eps.le ?_
          have hge1 : 1 ≤ -(restVec z i + 1 / ((n : ℝ) + 1)) / (-1 / ((n : ℝ) + 1)) := by
            rw [show -(restVec z i + 1 / ((n : ℝ) + 1)) / (-1 / ((n : ℝ) + 1)) =
              (restVec z i + 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) by ring]
            exact (one_le_div hε).mpr (by linarith [hw0 i])
          linarith [Real.log_nonneg hge1]
        simpa [seq] using (Finset.sum_nonpos fun i _ ↦ hterm i).trans hv0
    · have hz_eq : z = tripleVec 0 (sndCoord z) (restVec z) := by rw [← hu0, tripleVec_eta]
      rw [hz_eq]
      have hneg : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds (-(0 : ℝ))) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.neg
        simpa [neg_div] using h
      have hvec : Filter.Tendsto (fun n : ℕ ↦ WithLp.toLp 2 fun i : Fin d ↦
          restVec z i + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (restVec z)) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ fun i : Fin d ↦
            restVec z i + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds fun i : Fin d ↦ restVec z i) :=
          tendsto_pi_nhds.mpr fun i ↦ by
            have hadd := (tendsto_const_nhds (x := restVec z i)).add
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using hadd
        have h2 : Filter.Tendsto (fun n : ℕ ↦ WithLp.toLp 2 fun i : Fin d ↦
            restVec z i + 1 / ((n : ℝ) + 1)) Filter.atTop
            (nhds (WithLp.toLp 2 fun i : Fin d ↦ restVec z i)) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp h1
        exact h2
      have htriple : Filter.Tendsto (fun n : ℕ ↦ ((-1 : ℝ) / ((n : ℝ) + 1), sndCoord z,
          WithLp.toLp 2 fun i : Fin d ↦ restVec z i + 1 / ((n : ℝ) + 1)))
          Filter.atTop (nhds ((0 : ℝ), sndCoord z, restVec z)) := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact hneg.prodMk ((tendsto_const_nhds (x := sndCoord z)).prodMk hvec)
      exact (continuous_tripleVec d).continuousAt.tendsto.comp htriple

private theorem mem_innerDual_logCone_iff_mem_logDualConeSet {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (2 + d))} :
    z ∈ ProperCone.innerDual (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d)))) ↔
      z ∈ logDualConeSet d := by
  rw [ProperCone.mem_innerDual]
  refine ⟨fun hz ↦ ?_, fun hz x hx ↦ ?_⟩
  · have hu : fstCoord z ≤ 0 := by
      have hmem : tripleVec (-1) 0 (0 : EuclideanSpace ℝ (Fin d)) ∈ logCone d hd := by
        rw [mem_logCone_iff]; exact Or.inr ⟨rfl, by norm_num, fun _ ↦ by simp⟩
      have h0 := hz hmem
      rw [← tripleVec_eta z, inner_tripleVec] at h0
      change 0 ≤ -1 * fstCoord z + 0 * sndCoord z + inner ℝ 0 (restVec z) at h0
      rw [zero_mul, inner_zero_left, add_zero, add_zero] at h0
      linarith
    have hw : ∀ i : Fin d, 0 ≤ restVec z i := fun i ↦ by
      let eᵢ : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j : Fin d ↦ if j = i then (1 : ℝ) else 0
      have hmem : tripleVec 0 0 eᵢ ∈ logCone d hd := by
        rw [mem_logCone_iff]; refine Or.inr ⟨rfl, le_rfl, fun j ↦ ?_⟩
        rw [restVec_tripleVec]; change 0 ≤ if j = i then (1 : ℝ) else 0; split_ifs <;> norm_num
      have h0 := hz hmem
      rw [← tripleVec_eta z, inner_tripleVec, zero_mul, zero_mul, zero_add, zero_add,
        PiLp.inner_apply] at h0
      have hsum : (∑ j : Fin d, inner ℝ (eᵢ j) (restVec z j)) = restVec z i := by
        rw [Finset.sum_eq_single i]
        · change inner ℝ (if i = i then (1 : ℝ) else 0) (restVec z i) = restVec z i; simp
        · intro j _ hne
          change inner ℝ (if j = i then (1 : ℝ) else 0) (restVec z j) = 0
          split_ifs with h
          · exact False.elim (hne h)
          · simp
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rwa [hsum] at h0
    rcases eq_or_lt_of_le hu with hu0 | hu_neg
    · have hv : 0 ≤ sndCoord z := by
        by_contra hlt; push Not at hlt
        let S : ℝ := ∑ i : Fin d, restVec z i
        let ε : ℝ := (-sndCoord z) / (2 * (|S| + 1))
        have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
        let x : EuclideanSpace ℝ (Fin (2 + d)) :=
          tripleVec (d * Real.log ε) 1 (WithLp.toLp 2 fun _ ↦ ε)
        have hx_mem : x ∈ logCone d hd := by
          rw [mem_logCone_iff]
          refine Or.inl ⟨zero_lt_one, fun _ ↦ by simpa [x], ?_⟩
          simp [x]
        have h0 := hz hx_mem
        rw [← tripleVec_eta z, inner_tripleVec, hu0, mul_zero, zero_add] at h0
        change 0 ≤ 1 * sndCoord z + inner ℝ (WithLp.toLp 2 fun _ : Fin d ↦ ε) (restVec z) at h0
        rw [one_mul, PiLp.inner_apply] at h0
        have hsum : (∑ i : Fin d, inner ℝ ((WithLp.toLp 2 fun _ : Fin d ↦ ε) i)
            (restVec z i)) = ε * S := by
          simp_rw [RCLike.inner_apply, conj_trivial]
          change (∑ i : Fin d, restVec z i * ε) = ε * S
          rw [← Finset.sum_mul, mul_comm]
        rw [hsum] at h0
        have hprod : ε * S ≤ (-sndCoord z) / 2 := by
          have hS : S ≤ |S| + 1 := by linarith [le_abs_self S]
          calc ε * S ≤ ε * (|S| + 1) := mul_le_mul_of_nonneg_left hS hε_pos.le
            _ = (-sndCoord z) / 2 := by dsimp [ε]; field_simp
        linarith
      exact Or.inr ⟨hu0, hv, hw⟩
    · have hw_pos : ∀ i : Fin d, 0 < restVec z i := fun i₀ ↦ by
        by_contra hle; push Not at hle
        have hi₀_eq : restVec z i₀ = 0 := le_antisymm hle (hw i₀)
        let S : ℝ := ∑ j ∈ Finset.univ.erase i₀, restVec z j
        let T : ℝ := Real.exp ((|S| + |sndCoord z| + 1) / (-fstCoord z))
        let w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ if j = i₀ then T else 1
        have hx_mem : tripleVec (Real.log T) 1 w' ∈ logCone d hd := by
          rw [mem_logCone_iff]
          refine Or.inl ⟨zero_lt_one, fun j ↦ ?_, ?_⟩
          · rw [restVec_tripleVec]; change 0 < if j = i₀ then T else 1
            split_ifs <;> [exact Real.exp_pos _; exact zero_lt_one]
          · have hsum : (∑ j : Fin d, 1 * Real.log (w' j / 1)) = Real.log T := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
              have h1 : ∑ j ∈ Finset.univ.erase i₀, 1 * Real.log (w' j / 1) = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  change 1 * Real.log ((if j = i₀ then T else 1) / 1) = 0
                  split_ifs with heq
                  · exact False.elim (Finset.ne_of_mem_erase hj heq)
                  · simp
              rw [h1, add_zero]
              change 1 * Real.log ((if i₀ = i₀ then T else 1) / 1) = Real.log T
              simp
            have hsum' : (∑ i : Fin d, sndCoord (tripleVec (Real.log T) 1 w') *
                Real.log (restVec (tripleVec (Real.log T) 1 w') i /
                  sndCoord (tripleVec (Real.log T) 1 w'))) = Real.log T := by
              simpa using hsum
            rw [hsum', fstCoord_tripleVec]
        have h0 := hz hx_mem
        rw [← tripleVec_eta z, inner_tripleVec] at h0
        change 0 ≤ Real.log T * fstCoord z + 1 * sndCoord z + inner ℝ w' (restVec z) at h0
        rw [one_mul, PiLp.inner_apply] at h0
        have hsum : (∑ j : Fin d, inner ℝ (w' j) (restVec z j)) = S := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hi0 : inner ℝ (w' i₀) (restVec z i₀) = 0 := by rw [hi₀_eq, inner_zero_right]
          rw [hi0, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [RCLike.inner_apply, conj_trivial]
          change restVec z j * (if j = i₀ then T else 1) = restVec z j
          split_ifs with heq
          · exact False.elim (Finset.ne_of_mem_erase hj heq)
          · exact mul_one _
        rw [hsum] at h0
        have hlog : Real.log T * fstCoord z = -(|S| + |sndCoord z| + 1) := by
          dsimp [T]; rw [Real.log_exp]; field_simp [hu_neg.ne]
        linarith [le_abs_self S, le_abs_self (sndCoord z)]
      refine Or.inl ⟨hu_neg, hw_pos, ?_⟩
      let w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (-fstCoord z) / restVec z i
      let u' : ℝ := ∑ i : Fin d, Real.log ((-fstCoord z) / restVec z i)
      have hx_mem : tripleVec u' 1 w' ∈ logCone d hd := by
        rw [mem_logCone_iff]
        refine Or.inl ⟨zero_lt_one, fun i ↦ ?_, ?_⟩
        · rw [restVec_tripleVec]; exact div_pos (neg_pos.mpr hu_neg) (hw_pos i)
        · simp [u', w']
      have h0 := hz hx_mem
      rw [← tripleVec_eta z, inner_tripleVec] at h0
      change 0 ≤ u' * fstCoord z + 1 * sndCoord z + inner ℝ w' (restVec z) at h0
      rw [one_mul, PiLp.inner_apply] at h0
      have hsum : (∑ i : Fin d, inner ℝ (w' i) (restVec z i)) = (d : ℝ) * (-fstCoord z) := by
        have hterm (i : Fin d) : inner ℝ (w' i) (restVec z i) = -fstCoord z := by
          rw [RCLike.inner_apply, conj_trivial]
          change restVec z i * ((-fstCoord z) / restVec z i) = -fstCoord z
          rw [mul_div_cancel₀ _ (hw_pos i).ne']
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum] at h0
      have hrewrite : u' * fstCoord z + (d : ℝ) * (-fstCoord z) =
          -(∑ i : Fin d, fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1)) := by
        dsimp [u']
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        have hconst : (d : ℝ) * (-fstCoord z) = ∑ _i : Fin d, (-fstCoord z) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hconst, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinv : (-fstCoord z) / restVec z i = (-restVec z i / fstCoord z)⁻¹ := by
          field_simp [hu_neg.ne, (hw_pos i).ne']
        have hgoal : Real.log ((-fstCoord z) / restVec z i) * fstCoord z + (-fstCoord z) =
            -(fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1)) := by
          rw [hinv, Real.log_inv]; ring
        exact hgoal
      linarith
  · rw [SetLike.mem_coe, mem_logCone_iff] at hx
    rcases hz with ⟨hz_u, hz_w, hz_v⟩ | ⟨hz_u0, hz_v0, hz_w0⟩
    · rcases hx with ⟨hx_v, hx_w, hx_u⟩ | ⟨hx_v0, hx_u0, hx_w0⟩
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec, PiLp.inner_apply]
        have hneg_u : 0 < -fstCoord z := neg_pos.mpr hz_u
        have hterm : ∀ i : Fin d,
            (sndCoord x * Real.log (restVec x i / sndCoord x)) * (-fstCoord z) +
              (-fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1)) * sndCoord x ≤
              restVec x i * restVec z i := fun i ↦ by
          let q : ℝ := (restVec x i * restVec z i) / (sndCoord x * (-fstCoord z))
          have hq_pos : 0 < q := div_pos (mul_pos (hx_w i) (hz_w i)) (mul_pos hx_v hneg_u)
          have hq_eq : q = (restVec x i / sndCoord x) * (-restVec z i / fstCoord z) := by
            dsimp [q]; field_simp [hx_v.ne', hz_u.ne]
          have hlog : Real.log (restVec x i / sndCoord x) +
              Real.log (-restVec z i / fstCoord z) + 1 ≤ q := by
            rw [← Real.log_mul (div_pos (hx_w i) hx_v).ne'
              (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hz_w i)) hz_u).ne', ← hq_eq]
            linarith [Real.log_le_sub_one_of_pos hq_pos]
          have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hx_v hneg_u).le
          have hrhs : (sndCoord x * (-fstCoord z)) * q = restVec x i * restVec z i := by
            dsimp [q]; field_simp [hx_v.ne', hz_u.ne]
          rw [hrhs] at hmul
          linarith
        have hsum_le : (∑ i : Fin d, sndCoord x * Real.log (restVec x i / sndCoord x)) *
            (-fstCoord z) + (∑ i : Fin d, -fstCoord z *
            (Real.log (-restVec z i / fstCoord z) + 1)) * sndCoord x ≤
            ∑ i : Fin d, inner ℝ (restVec x i) (restVec z i) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial, mul_comm (restVec z i) (restVec x i)]
          exact hterm i
        have h1 : fstCoord x * (-fstCoord z) ≤
            (∑ i : Fin d, sndCoord x * Real.log (restVec x i / sndCoord x)) * (-fstCoord z) :=
          mul_le_mul_of_nonneg_right hx_u hneg_u.le
        have h2 : (-sndCoord z) * sndCoord x ≤
            (∑ i : Fin d, -fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1)) *
              sndCoord x := by
          have hsum_neg : -sndCoord z ≤ ∑ i : Fin d, -fstCoord z *
              (Real.log (-restVec z i / fstCoord z) + 1) := by
            have hneg_eq : -(∑ i : Fin d, fstCoord z *
                (Real.log (-restVec z i / fstCoord z) + 1)) =
                ∑ i : Fin d, -fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            linarith
          exact mul_le_mul_of_nonneg_right hsum_neg hx_v.le
        linarith
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec, hx_v0, zero_mul, add_zero,
          PiLp.inner_apply]
        have h1 : 0 ≤ fstCoord x * fstCoord z := mul_nonneg_of_nonpos_of_nonpos hx_u0 hz_u.le
        have h2 : 0 ≤ ∑ i : Fin d, inner ℝ (restVec x i) (restVec z i) :=
          Finset.sum_nonneg fun i _ ↦ by
            rw [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hz_w i).le (hx_w0 i)
        linarith
    · rcases hx with ⟨hx_v, hx_w, _⟩ | ⟨hx_v0, _, hx_w0⟩
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec, hz_u0, mul_zero, zero_add,
          PiLp.inner_apply]
        have h1 : 0 ≤ sndCoord x * sndCoord z := mul_nonneg hx_v.le hz_v0
        have h2 : 0 ≤ ∑ i : Fin d, inner ℝ (restVec x i) (restVec z i) :=
          Finset.sum_nonneg fun i _ ↦ by
            rw [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hz_w0 i) (hx_w i).le
        linarith
      · rw [← tripleVec_eta x, ← tripleVec_eta z, inner_tripleVec, hz_u0, mul_zero, hx_v0,
          zero_mul, zero_add, zero_add, PiLp.inner_apply]
        exact Finset.sum_nonneg fun i _ ↦ by
          rw [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hz_w0 i) (hx_w0 i)

private lemma innerDual_logCone_coe_eq (d : ℕ) (hd : 0 < d) :
    (ProperCone.innerDual (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d)))) :
      Set (EuclideanSpace ℝ (Fin (2 + d)))) = closure (logDualConeOpen d) := by
  ext z
  rw [closure_logDualConeOpen_eq d]
  exact mem_innerDual_logCone_iff_mem_logDualConeSet

/-- Dual logarithm cone $\mathcal{K}_{\log}^\ast = \mathrm{cl}\{(u, v, w) \in \mathbb{R}_{<} \times
\mathbb{R} \times \mathbb{R}_{>}^d : v \ge \sum_i u (\log(-w_i / u) + 1)\}$ (`eq:log` dual,
for $d \ge 1$). -/
noncomputable def logDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (2 + d))) where
  carrier := closure (logDualConeOpen d)
  add_mem' {a b} ha hb := by
    let K := ProperCone.innerDual (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d))))
    have ha' : a ∈ K := by rwa [← innerDual_logCone_coe_eq d hd] at ha
    have hb' : b ∈ K := by rwa [← innerDual_logCone_coe_eq d hd] at hb
    rw [← innerDual_logCone_coe_eq d hd]; exact K.add_mem ha' hb'
  zero_mem' := by
    let K := ProperCone.innerDual (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d))))
    rw [← innerDual_logCone_coe_eq d hd]; exact K.zero_mem
  smul_mem' c {a} ha := by
    let K := ProperCone.innerDual (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d))))
    have ha' : a ∈ K := by rwa [← innerDual_logCone_coe_eq d hd] at ha
    change c • a ∈ closure (logDualConeOpen d)
    rw [← innerDual_logCone_coe_eq d hd]; exact K.smul_mem ha' c.2
  isClosed' := isClosed_closure

lemma logDualCone_def (d : ℕ) (hd : 0 < d) :
    (logDualCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d)))) = closure (logDualConeOpen d) := rfl

@[simp] theorem innerDual_logCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (logCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d)))) =
      logDualCone d hd :=
  SetLike.ext' (innerDual_logCone_coe_eq d hd)

@[simp] theorem innerDual_logDualCone (d : ℕ) (hd : 0 < d) :
    ProperCone.innerDual (logDualCone d hd : Set (EuclideanSpace ℝ (Fin (2 + d)))) =
      logCone d hd := by
  rw [← innerDual_logCone d hd, ProperCone.innerDual_innerDual]

@[simp, grind =] theorem mem_logDualCone_iff {d : ℕ} {hd : 0 < d}
    {z : EuclideanSpace ℝ (Fin (2 + d))} :
    z ∈ logDualCone d hd ↔
      (fstCoord z < 0 ∧ (∀ i : Fin d, 0 < restVec z i) ∧
        ∑ i : Fin d, fstCoord z * (Real.log (-restVec z i / fstCoord z) + 1) ≤ sndCoord z) ∨
      (fstCoord z = 0 ∧ 0 ≤ sndCoord z ∧ ∀ i : Fin d, 0 ≤ restVec z i) := by
  change z ∈ closure (logDualConeOpen d) ↔ _
  rw [closure_logDualConeOpen_eq d]; rfl

/-- For $d = 1$, the logarithm cone $\mathcal{K}_{\log}$ coincides identically with the standard
$3$-dimensional exponential cone $\mathcal{K}_{\exp}$ (`sections/cones.tex`, line 35). -/
theorem logCone_one_eq_expCone3 : logCone 1 zero_lt_one = expCone3 := by
  ext z
  rw [mem_logCone_iff_exists_expCone zero_lt_one]
  refine ⟨fun ⟨θ, hsum, hexp⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hsum' : fstCoord z ≤ θ 0 := by simpa [inner_onesVec_left] using hsum
    have hexp0 := hexp 0
    have hray : ProperCone.expTriple (fstCoord z - θ 0) 0 0 ∈ expCone3 := by
      rw [expCone3_def, ProperCone.expTriple_mem_exponentialCone_iff]
      exact Or.inr ⟨by linarith, rfl, le_rfl⟩
    have hadd := expCone3.add_mem hexp0 hray
    rw [ProperCone.expTriple_add, add_sub_cancel, add_zero, add_zero] at hadd
    have hz_eq : ProperCone.expTriple (fstCoord z) (sndCoord z) (restVec z 0) = z := by
      ext k; fin_cases k <;> rfl
    rwa [hz_eq] at hadd
  · refine ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ fstCoord z, by simp [inner_onesVec_left], fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]
    have hz_eq : ProperCone.expTriple (fstCoord z) (sndCoord z) (restVec z 0) = z := by
      ext k; fin_cases k <;> rfl
    rwa [hz_eq]

/-- For $d = 1$, the dual logarithm cone $\mathcal{K}_{\log}^\ast$ coincides identically with the
dual $3$-dimensional exponential cone $\mathcal{K}_{\exp}^\ast$. -/
theorem logDualCone_one_eq_dualExponentialCone :
    logDualCone 1 zero_lt_one = ProperCone.dualExponentialCone := by
  rw [← innerDual_logCone, logCone_one_eq_expCone3, expCone3_def,
    ProperCone.innerDual_exponentialCone]

theorem isSalient_logCone (d : ℕ) (hd : 0 < d) : (logCone d hd).IsSalient := by
  intro z hz hnz
  have h1 := mem_logCone_iff.mp hz
  have h2 := mem_logCone_iff.mp hnz
  have hu_eq : fstCoord (-z) = -fstCoord z := rfl
  have hv_eq : sndCoord (-z) = -sndCoord z := rfl
  have hv0 : sndCoord z = 0 := by
    rcases h1 with ⟨h1v, _⟩ | ⟨h1v0, _⟩ <;> rcases h2 with ⟨h2v, _⟩ | ⟨h2v0, _⟩
    · rw [hv_eq] at h2v; linarith
    · rw [hv_eq] at h2v0; linarith
    · exact h1v0
    · exact h1v0
  have hu0 : fstCoord z = 0 := by
    rcases h1 with ⟨h1v, _⟩ | ⟨_, h1u, _⟩
    · linarith
    · rcases h2 with ⟨h2v, _⟩ | ⟨_, h2u, _⟩
      · rw [hv_eq] at h2v; linarith
      · rw [hu_eq] at h2u; linarith
  have hw0 : restVec z = 0 := by
    ext i
    have hw1 : 0 ≤ restVec z i := by
      rcases h1 with ⟨_, hw, _⟩ | ⟨_, _, hw⟩ <;> [exact (hw i).le; exact hw i]
    have hw2 : 0 ≤ restVec (-z) i := by
      rcases h2 with ⟨_, hw, _⟩ | ⟨_, _, hw⟩ <;> [exact (hw i).le; exact hw i]
    rw [restVec_neg] at hw2
    change 0 ≤ -restVec z i at hw2
    change restVec z i = 0
    linarith
  rw [← tripleVec_eta z, hu0, hv0, hw0, tripleVec_zero]

theorem isSolid_logCone (d : ℕ) (hd : 0 < d) : (logCone d hd).IsSolid := by
  refine ⟨tripleVec (-1) 1 (onesVec d), ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin (2 + d))) :=
    {z | 0 < sndCoord z ∧ (∀ i : Fin d, 0 < restVec z i) ∧
      fstCoord z < ∑ i : Fin d, sndCoord z * Real.log (restVec z i / sndCoord z)}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {z : EuclideanSpace ℝ (Fin (2 + d)) | 0 < sndCoord z} :=
      isOpen_lt continuous_const (sndCoordCLM d).continuous
    have h2 : IsOpen {z : EuclideanSpace ℝ (Fin (2 + d)) | ∀ i : Fin d, 0 < restVec z i} := by
      rw [show {z : EuclideanSpace ℝ (Fin (2 + d)) | ∀ i : Fin d, 0 < restVec z i} =
        ⋂ i : Fin d, {z | 0 < restVec z i} by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp (restVecCLM d).continuous)
    let U : Set (EuclideanSpace ℝ (Fin (2 + d))) :=
      {z | 0 < sndCoord z} ∩ {z | ∀ i : Fin d, 0 < restVec z i}
    have hU_open : IsOpen U := h1.inter h2
    let f : EuclideanSpace ℝ (Fin (2 + d)) → ℝ := fun z ↦
      (∑ i : Fin d, sndCoord z * Real.log (restVec z i / sndCoord z)) - fstCoord z
    have hf_cont : ContinuousOn f U := by
      refine (continuousOn_finset_sum_nhds Finset.univ fun i _ ↦ ?_).sub
        (fstCoordCLM d).continuous.continuousOn
      refine (sndCoordCLM d).continuous.continuousOn.mul ?_
      intro z hz
      have hdiv_cont : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin (2 + d)) ↦
          restVec w i / sndCoord w) U z :=
        (((PiLp.continuous_apply 2 _ i).comp (restVecCLM d).continuous).continuousOn.div
          (sndCoordCLM d).continuous.continuousOn fun _ (h : _ ∈ U) ↦ h.1.ne') z hz
      exact hdiv_cont.log (div_pos (hz.2 i) hz.1).ne'
    have h3 : IsOpen (U ∩ f ⁻¹' Set.Ioi 0) :=
      hf_cont.isOpen_inter_preimage hU_open isOpen_Ioi
    convert h3 using 1
    ext z; simp [S, U, f, sub_pos, and_assoc]
  have hS_sub : S ⊆ logCone d hd := fun z hz ↦
    mem_logCone_iff.mpr (Or.inl ⟨hz.1, hz.2.1, hz.2.2.le⟩)
  refine interior_maximal hS_sub hS_open ⟨by simp, fun i ↦ by simp, ?_⟩
  simp

theorem isRegular_logCone (d : ℕ) (hd : 0 < d) : (logCone d hd).IsRegular :=
  ⟨isSalient_logCone d hd, isSolid_logCone d hd⟩

theorem isRegular_logDualCone (d : ℕ) (hd : 0 < d) : (logDualCone d hd).IsRegular := by
  rw [← innerDual_logCone d hd, ProperCone.isRegular_innerDual_iff]
  exact isRegular_logCone d hd

/-- Packs scalar `a` and `d` triples `T` into `EuclideanSpace ℝ (Fin (1 + 3 * d))`. -/
noncomputable def packLogExpCoords {d : ℕ} (a : ℝ)
    (T : Fin d → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin (1 + 3 * d)) :=
  WithLp.toLp 2 fun k : Fin (1 + 3 * d) ↦
    if k.1 = 0 then a
    else
      let idx := (k.1 - 1) / 3
      let rem := (k.1 - 1) % 3
      if h : idx < d then T ⟨idx, h⟩ ⟨rem, by omega⟩ else 0

lemma packLogExpCoords_zero {d : ℕ} (a : ℝ) (T : Fin d → EuclideanSpace ℝ (Fin 3)) :
    packLogExpCoords a T ⟨0, by omega⟩ = a := rfl

private lemma packLogExpCoords_tri {d : ℕ} (a : ℝ) (T : Fin d → EuclideanSpace ℝ (Fin 3))
    (i : Fin d) (r : ℕ) (hr : r < 3) (hlt : 1 + 3 * i.1 + r < 1 + 3 * d) :
    packLogExpCoords a T ⟨1 + 3 * i.1 + r, hlt⟩ = T i ⟨r, hr⟩ := by
  have hdiv : (1 + 3 * i.1 + r - 1) / 3 = i.1 := by
    rw [show 1 + 3 * i.1 + r - 1 = r + 3 * i.1 by omega,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hr, zero_add]
  have hmod : (1 + 3 * i.1 + r - 1) % 3 = r := by
    rw [show 1 + 3 * i.1 + r - 1 = r + 3 * i.1 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  dsimp only [packLogExpCoords]
  split_ifs with h0 hd_lt
  · omega
  · have hi : (⟨(1 + 3 * i.1 + r - 1) / 3, hd_lt⟩ : Fin d) = i := Fin.ext hdiv
    have hr' : (⟨(1 + 3 * i.1 + r - 1) % 3, by omega⟩ : Fin 3) = ⟨r, hr⟩ := Fin.ext hmod
    simp only [hi, hr']
  · omega

private lemma packLogExpCoords_add {d : ℕ} (a₁ a₂ : ℝ)
    (T₁ T₂ : Fin d → EuclideanSpace ℝ (Fin 3)) :
    packLogExpCoords (a₁ + a₂) (fun i ↦ T₁ i + T₂ i) =
      packLogExpCoords a₁ T₁ + packLogExpCoords a₂ T₂ := by
  ext k; simp only [packLogExpCoords, PiLp.add_apply]; split_ifs <;> simp

private lemma packLogExpCoords_smul {d : ℕ} (c a : ℝ)
    (T : Fin d → EuclideanSpace ℝ (Fin 3)) :
    packLogExpCoords (c * a) (fun i ↦ c • T i) = c • packLogExpCoords a T := by
  ext k; simp only [packLogExpCoords, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Continuous linear projection extracting the `i`-th 3-coordinate exponential-cone block
from `EuclideanSpace ℝ (Fin (1 + 3 * d))`. -/
noncomputable def logExpBlockCLM (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin (1 + 3 * d)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ProperCone.expTriple
        (z ⟨1 + 3 * i.1, by have := i.2; omega⟩)
        (z ⟨1 + 3 * i.1 + 1, by have := i.2; omega⟩)
        (z ⟨1 + 3 * i.1 + 2, by have := i.2; omega⟩)
      map_add' := fun _ _ ↦ by rw [ProperCone.expTriple_add]; rfl
      map_smul' := fun _ _ ↦ by rw [ProperCone.expTriple_smul]; rfl }

lemma logExpBlockCLM_packLogExpCoords {d : ℕ} (a : ℝ)
    (T : Fin d → EuclideanSpace ℝ (Fin 3)) (i : Fin d) :
    logExpBlockCLM d i (packLogExpCoords a T) = T i := by
  ext k; fin_cases k
  · exact packLogExpCoords_tri a T i 0 (by decide) _
  · exact packLogExpCoords_tri a T i 1 (by decide) _
  · exact packLogExpCoords_tri a T i 2 (by decide) _

/-- Flattened target cone `ℝ_{≥ 0} × (K_exp)^d` via explicit block projections. -/
noncomputable def flatOneExpProdCone (d : ℕ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + 3 * d))) where
  carrier := {z | 0 ≤ z ⟨0, by omega⟩ ∧ ∀ i : Fin d, logExpBlockCLM d i z ∈ expCone3}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    refine ⟨add_nonneg ha.1 hb.1, fun i ↦ ?_⟩
    rw [map_add]; exact expCone3.add_mem (ha.2 i) (hb.2 i)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨le_rfl, fun i ↦ by rw [map_zero]; exact expCone3.zero_mem⟩
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change 0 ≤ (c : ℝ) * a ⟨0, by omega⟩ ∧
      ∀ i : Fin d, logExpBlockCLM d i ((c : ℝ) • a) ∈ expCone3
    refine ⟨mul_nonneg c.2 ha.1, fun i ↦ ?_⟩
    rw [map_smul]; exact expCone3.smul_mem (ha.2 i) c.2
  isClosed' := by
    have h0 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + 3 * d)) | 0 ≤ z ⟨0, by omega⟩} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin (1 + 3 * d)) |
        ∀ i : Fin d, logExpBlockCLM d i z ∈ expCone3} := by
      rw [show {z : EuclideanSpace ℝ (Fin (1 + 3 * d)) |
          ∀ i : Fin d, logExpBlockCLM d i z ∈ expCone3} =
        ⋂ i : Fin d, {z | logExpBlockCLM d i z ∈ expCone3} by ext; simp]
      exact isClosed_iInter fun i ↦ expCone3.isClosed.preimage (logExpBlockCLM d i).continuous
    rw [show {z : EuclideanSpace ℝ (Fin (1 + 3 * d)) | 0 ≤ z ⟨0, by omega⟩ ∧
        ∀ i : Fin d, logExpBlockCLM d i z ∈ expCone3} =
      {z | 0 ≤ z ⟨0, by omega⟩} ∩ {z | ∀ i : Fin d, logExpBlockCLM d i z ∈ expCone3} by
      ext; simp]
    exact h0.inter h1

@[simp, grind =] lemma mem_flatOneExpProdCone_iff {d : ℕ}
    {z : EuclideanSpace ℝ (Fin (1 + 3 * d))} :
    z ∈ flatOneExpProdCone d ↔ 0 ≤ z ⟨0, by omega⟩ ∧
      ∀ i : Fin d, logExpBlockCLM d i z ∈ expCone3 := .rfl

/-- **Repaired** `ExtendedFormulation` (`eq:cones:log`) for `logCone d hd`:
`(u, v, w) ∈ K_log ↔ ∃ θ ∈ ℝ^d, e' θ - u ≥ 0 ∧ ∀ i, (θ_i, v, w_i) ∈ K_exp`. -/
noncomputable def logConeEF (d : ℕ) (hd : 0 < d) :
    ExtendedFormulation (logCone d hd) d 0 (1 + 3 * d) where
  C := 0
  D := 0
  H₀ := 0
  Hs := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ packLogExpCoords (-fstCoord z) fun i ↦
        ProperCone.expTriple 0 (sndCoord z) (restVec z i)
      map_add' := fun x y ↦ by
        rw [← packLogExpCoords_add, show -(fstCoord (x + y)) = -fstCoord x + -fstCoord y by
          change -(fstCoord x + fstCoord y) = _; ring]
        congr 1; funext i
        rw [ProperCone.expTriple_add, show sndCoord (x + y) = sndCoord x + sndCoord y from rfl,
          restVec_add, PiLp.add_apply, add_zero]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← packLogExpCoords_smul c (-fstCoord x),
          show -(fstCoord (c • x)) = c * (-fstCoord x) by
            change -(c * fstCoord x) = _; ring]
        congr 1; funext i
        rw [ProperCone.expTriple_smul, show sndCoord (c • x) = c * sndCoord x from rfl,
          restVec_smul, PiLp.smul_apply, smul_eq_mul, mul_zero] }
  Hu := LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ packLogExpCoords (inner ℝ (onesVec d) θ) fun i ↦
        ProperCone.expTriple (θ i) 0 0
      map_add' := fun x y ↦ by
        rw [← packLogExpCoords_add, inner_add_right]
        congr 1; funext i
        rw [ProperCone.expTriple_add, PiLp.add_apply, add_zero]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← packLogExpCoords_smul, inner_smul_right]
        congr 1; funext i
        rw [ProperCone.expTriple_smul, PiLp.smul_apply, smul_eq_mul, mul_zero] }
  KBar := flatOneExpProdCone d
  equiv_iff s := by
    have hpack : ∀ θ : EuclideanSpace ℝ (Fin d),
        (0 : EuclideanSpace ℝ (Fin (1 + 3 * d))) +
          packLogExpCoords (-fstCoord s)
            (fun i ↦ ProperCone.expTriple 0 (sndCoord s) (restVec s i)) +
          packLogExpCoords (inner ℝ (onesVec d) θ)
            (fun i ↦ ProperCone.expTriple (θ i) 0 0) =
          packLogExpCoords (inner ℝ (onesVec d) θ - fstCoord s)
            (fun i ↦ ProperCone.expTriple (θ i) (sndCoord s) (restVec s i)) := by
      intro θ
      rw [zero_add, ← packLogExpCoords_add, show -fstCoord s + inner ℝ (onesVec d) θ =
        inner ℝ (onesVec d) θ - fstCoord s by ring]
      congr 1; funext i
      rw [ProperCone.expTriple_add, zero_add, add_zero, add_zero]
    rw [mem_logCone_iff_exists_expCone hd]
    refine ⟨fun ⟨θ, hsum, hexp⟩ ↦ ⟨θ, by simp, ?_⟩, fun ⟨θ, _, hmem⟩ ↦ ?_⟩
    · dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, zero_apply]
      rw [hpack θ, mem_flatOneExpProdCone_iff, packLogExpCoords_zero]
      refine ⟨sub_nonneg.mpr hsum, fun i ↦ ?_⟩
      rw [logExpBlockCLM_packLogExpCoords]
      exact hexp i
    · dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, zero_apply] at hmem
      rw [hpack θ, mem_flatOneExpProdCone_iff, packLogExpCoords_zero] at hmem
      refine ⟨θ, sub_nonneg.mp hmem.1, fun i ↦ ?_⟩
      have hi := hmem.2 i
      rwa [logExpBlockCLM_packLogExpCoords] at hi

/-- Counterexample for `sections/cones.tex`  (line 276) when the
second argument of $(\theta_i, 1, w_i) \in \mathcal{K}_{\log}$ is fixed to the constant $1$
instead of the perspective variable $v$ ($d = 2$): both `(1, 2, (2, 2))` and `(0, 1/2, (1/2, 1/2))`
witness failure of the stated equivalence. -/
theorem not_logCone_ef_const_one_d_two :
    let z₁ : EuclideanSpace ℝ (Fin (2 + 2)) :=
      tripleVec 1 2 (WithLp.toLp 2 fun _ : Fin 2 ↦ (2 : ℝ))
    let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)
    let z₂ : EuclideanSpace ℝ (Fin (2 + 2)) :=
      tripleVec 0 (1 / 2) (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    (z₁ ∉ logCone 2 (by decide) ∧
      0 ≤ inner ℝ (onesVec 2) θ₁ - fstCoord z₁ ∧
      ∀ i : Fin 2, tripleVec (θ₁ i) 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ restVec z₁ i) ∈
        logCone 1 (by decide)) ∧
    (z₂ ∈ logCone 2 (by decide) ∧
      ¬ ∃ θ : EuclideanSpace ℝ (Fin 2),
        0 ≤ inner ℝ (onesVec 2) θ - fstCoord z₂ ∧
        ∀ i : Fin 2, tripleVec (θ i) 1 (WithLp.toLp 2 fun _ : Fin 1 ↦ restVec z₂ i) ∈
          logCone 1 (by decide)) := by
  dsimp only
  let z₁ : EuclideanSpace ℝ (Fin (2 + 2)) :=
    tripleVec 1 2 (WithLp.toLp 2 fun _ : Fin 2 ↦ (2 : ℝ))
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)
  let z₂ : EuclideanSpace ℝ (Fin (2 + 2)) :=
    tripleVec 0 (1 / 2) (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_logCone_iff, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, hle⟩
      simp only [fstCoord_tripleVec, sndCoord_tripleVec, restVec_tripleVec, Fin.sum_univ_two,
        div_self (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero] at hle
      norm_num at hle
    · rintro ⟨hv0, _⟩
      simp at hv0
  · simp [inner_onesVec_left]
  · intro i
    rw [mem_logCone_iff]
    refine Or.inl ⟨zero_lt_one, fun _ ↦ by simp, ?_⟩
    simp only [fstCoord_tripleVec, sndCoord_tripleVec, restVec_tripleVec, Fin.sum_univ_one,
      div_one, one_mul]
    have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hneg := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at hneg
      have hhalf : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
      have hmul := mul_lt_mul_of_pos_left hhalf (Real.exp_pos (1 / 2 : ℝ))
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
      linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hlt.le
  · rw [mem_logCone_iff]
    refine Or.inl ⟨by simp, fun i ↦ by simp, ?_⟩
    simp
  · rintro ⟨θ, hsum, hmem⟩
    have hbound : ∀ i : Fin 2, θ i ≤ Real.log (1 / 2 : ℝ) := fun i ↦ by
      rcases mem_logCone_iff.mp (hmem i) with ⟨_, _, hle⟩ | ⟨h10, _⟩
      · simpa using hle
      · simp at h10
    have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    simp only [fstCoord_tripleVec, inner_onesVec_left, Fin.sum_univ_two, sub_zero] at hsum
    linarith [hbound 0, hbound 1]

end Papers.arxiv_2005_01136
