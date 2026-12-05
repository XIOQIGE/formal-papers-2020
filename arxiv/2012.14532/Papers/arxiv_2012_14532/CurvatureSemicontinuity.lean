module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2012_14532.CurveReparam
import PaperLib.Analysis.Sobolev.HellyCompactness
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Length Continuity and Curvature / Energy Lower Semicontinuity (Lemma 2.2)

Uniform-limit length and velocity convergence under bounded squared curvature (Lemma 2.2 /
`\label{length C0}`), sublevel `H²`-closure and lower semicontinuity of `curvatureSqIntegral`
on `(𝒞, m)`, and lower semicontinuity of `ℰ_μ^{λ,ε,p}` (`lowerSemicontinuous_curvPenalizedEnergy`).

## Main declarations

- `Papers.«arxiv-2012.14532».exists_tendsto_velMap_and_length_of_tendsto_uniform`: uniform
  Arzelà–Ascoli velocity convergence and length limit under uniform length and curvature bounds.
- `Papers.«arxiv-2012.14532».tendsto_length_of_tendsto_uniform_of_curvatureSqIntegral_bdd`:
  Lemma 2.2 (`\label{length C0}`).
- `Papers.«arxiv-2012.14532».memH2_and_curvatureSqIntegral_le_of_tendsto`,
  `memH2_and_curvatureSqIntegral_le_liminf_of_tendsto`: weak-`L²` closure and lower
  semicontinuity of squared curvature on `𝒞`.
- `Papers.«arxiv-2012.14532».lowerSemicontinuous_curvPenalizedEnergy`: lower semicontinuity of
  `ℰ_μ^{λ,ε,p}` on `(𝒞, m)` for `ε > 0` and `p ≥ 0`.

## Source correspondence

- `curve-pen-arXiv.tex`, Lemma 2.2 (`\label{length C0}`, lines 775–899)
- `curve-pen-arXiv.tex`, curvature lower semicontinuity in Theorem 2.4
  (`\eqref{goal}`–`\eqref{curve lsc}`, lines 1275–1307)

-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace Topology ContDiff Distributions

private theorem tendsto_apply_of_tendsto_continuousMap {α X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [SeminormedAddCommGroup Y] {l : Filter α} {F : α → C(X, Y)} {f : C(X, Y)}
    (h : Tendsto F l (𝓝 f)) (x : X) : Tendsto (fun n ↦ F n x) l (𝓝 (f x)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ContinuousMap.norm_coe_le_norm (F n - f) x) (tendsto_iff_norm_sub_tendsto_zero.1 h)

private theorem intervalIntegral_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin d) :
    (∫ t in a..b, f t) i = ∫ t in a..b, f t i :=
  ((EuclideanSpace.proj i).intervalIntegral_comp_comm hf).symm

private theorem tendsto_sum_finset {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s ha ih =>
    simpa [Finset.sum_cons] using (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-! ### Uniform-limit length and velocity convergence under curvature bounds -/

/-- Joint uniform convergence of `constSpeedVelMap`, constant-speed structure of the limit, and
length convergence for `H²` constant-speed curves converging uniformly to a continuous curve under
uniform length and squared-curvature bounds. -/
theorem exists_tendsto_velMap_and_length_of_tendsto_uniform {d : ℕ}
    {γs : ℕ → ConstSpeedCurve d} {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))}
    (hpos : ∀ n, 0 < (γs n).length) (hH2 : ∀ n, (γs n).MemH2)
    (hunif : Tendsto (fun n ↦ (γs n).toContinuousMap) atTop (𝓝 γ))
    {B C : ℝ} (hlen : ∀ n, (γs n).length ≤ B)
    (hcurv : ∀ n, (γs n).curvatureSqIntegral ≤ C) :
    ∃ (γc : ConstSpeedCurve d),
      γc.toContinuousMap = γ ∧
      Tendsto (fun n ↦ (γs n).length) atTop (𝓝 γc.length) ∧
      eVariationOn (fun t ↦ γ (projIcc 0 1 zero_le_one t)) (Icc 0 1) =
        ENNReal.ofReal γc.length ∧
      ∃ w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)),
        Tendsto (fun n ↦ constSpeedVelMap (γs n) (hpos n) (hH2 n)) atTop (𝓝 w) ∧
        (∀ t, ‖w t‖ = γc.length) ∧
        (∀ t (ht : t ∈ Icc (0 : ℝ) 1),
          γ ⟨t, ht⟩ - γ ⟨0, left_mem_Icc.2 zero_le_one⟩ =
            ∫ s in (0 : ℝ)..t, w (projIcc 0 1 zero_le_one s)) := by
  let V : ℕ → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ constSpeedVelMap (γs n) (hpos n) (hH2 n)
  let γf : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ γ (projIcc 0 1 zero_le_one r)
  set B₀ := max B 0; set K := B₀ ^ 4 * max C 0 + 1
  have hK_pos : 0 < K := by positivity
  have hV_norm : ∀ n t, ‖V n t‖ = (γs n).length :=
    fun n t ↦ constSpeedVelMap_norm (γs n) (hpos n) (hH2 n) t
  have hV_sub : ∀ n s t, ‖V n t - V n s‖ ^ 2 ≤ K * |t.1 - s.1| := fun n s t ↦
    (constSpeedVelMap_sub_sq_le (γs n) (hpos n) (hH2 n) s t).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul
        (pow_le_pow_left₀ (hpos n).le ((hlen n).trans (le_max_left B 0)) 4)
        ((hcurv n).trans (le_max_left C 0)) (γs n).curvatureSqIntegral_nonneg
        (by positivity)).trans (by linarith)) (abs_nonneg _))
  have hequi : Equicontinuous fun n ↦ ⇑(V n) :=
    UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.2 fun ε hε ↦
      ⟨ε ^ 2 / K, div_pos (sq_pos_of_pos hε) hK_pos, fun s t hst n ↦ by
        rw [dist_eq_norm, norm_sub_rev]
        have hd : |t.1 - s.1| < ε ^ 2 / K := by
          simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hst
        have hsq := (hV_sub n s t).trans_lt ((mul_lt_mul_of_pos_left hd hK_pos).trans_eq
          (mul_div_cancel₀ _ hK_pos.ne'))
        nlinarith [norm_nonneg (V n t - V n s)]⟩)
  have hrel_cpt : IsCompact (closure (range V)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun _ ↦
      ⟨closedBall 0 B₀, isCompact_closedBall 0 B₀, fun n ↦ by
        rw [mem_closedBall_zero_iff, hV_norm]; exact (hlen n).trans (le_max_left B 0)⟩
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hsubseq_id : ∀ ns : ℕ → ℕ, StrictMono ns →
      ∃ (ms : ℕ → ℕ) (w : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))),
        StrictMono ms ∧ Tendsto (fun j ↦ V (ns (ms j))) atTop (𝓝 w) ∧
        (∀ t, ‖w t‖ = ‖w t₀‖) ∧
        (∀ t (ht : t ∈ Icc (0 : ℝ) 1),
          γ ⟨t, ht⟩ - γ t₀ = ∫ s in (0 : ℝ)..t, w (projIcc 0 1 zero_le_one s)) ∧
        (∀ t (ht : t ∈ Ioo (0 : ℝ) 1), deriv γf t = w ⟨t, Ioo_subset_Icc_self ht⟩) := by
    intro ns hns
    obtain ⟨w, -, ms, hms, hw_lim⟩ :=
      hrel_cpt.tendsto_subseq (x := fun k ↦ V (ns k)) fun _ ↦ subset_closure (mem_range_self _)
    let idx : ℕ → ℕ := fun j ↦ ns (ms j)
    have hγ_sub : Tendsto (fun j ↦ (γs (idx j)).toContinuousMap) atTop (𝓝 γ) :=
      hunif.comp (hns.tendsto_atTop.comp hms.tendsto_atTop)
    have hpt_γ : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
        Tendsto (fun j ↦ γs (idx j) t) atTop (𝓝 (γ ⟨t, ht⟩)) := fun t ht ↦ by
      simpa only [ConstSpeedCurve.toContinuousMap_apply] using
        tendsto_apply_of_tendsto_continuousMap hγ_sub ⟨t, ht⟩
    have hftc_w : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
        γ ⟨t, ht⟩ - γ t₀ = ∫ s in (0 : ℝ)..t, w (projIcc 0 1 zero_le_one s) := fun t ht ↦ by
      have hInt_lim : Tendsto
          (fun j ↦ ∫ s in (0 : ℝ)..t, V (idx j) (projIcc 0 1 zero_le_one s))
          atTop (𝓝 (∫ s in (0 : ℝ)..t, w (projIcc 0 1 zero_le_one s))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.1 hw_lim)
        rw [← intervalIntegral.integral_sub
          (f := fun s ↦ V (idx j) (projIcc 0 1 zero_le_one s))
          (g := fun s ↦ w (projIcc 0 1 zero_le_one s))
          (((V (idx j)).continuous.comp continuous_projIcc).intervalIntegrable 0 t)
          ((w.continuous.comp continuous_projIcc).intervalIntegrable 0 t),
          intervalIntegral.integral_of_le ht.1]
        refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
          ((((V (idx j)).continuous.sub w.continuous).comp
            continuous_projIcc).norm.integrableOn_Ioc) (integrable_const ‖V (idx j) - w‖)
          (Eventually.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm (V (idx j) - w) _)).trans ?_)
        rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal ht.1, smul_eq_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have heq_j : (fun j ↦ γs (idx j) t - γs (idx j) 0) =
          fun j ↦ ∫ s in (0 : ℝ)..t, V (idx j) (projIcc 0 1 zero_le_one s) :=
        funext fun j ↦ constSpeedCurve_sub_eq_integral_velMap (γs (idx j)) (hpos _) (hH2 _) ht
      exact tendsto_nhds_unique ((hpt_γ t ht).sub (hpt_γ 0 (left_mem_Icc.2 zero_le_one)))
        (heq_j ▸ hInt_lim)
    have hderiv_w : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1),
        deriv γf t = w ⟨t, Ioo_subset_Icc_self ht⟩ := fun t ht ↦ by
      let G : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ w (projIcc 0 1 zero_le_one s)
      have hG : Continuous G := w.continuous.comp continuous_projIcc
      have hdP : HasDerivAt (fun r ↦ γ t₀ + ∫ s in (0 : ℝ)..r, G s) (G t) t := by
        simpa using (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
          (hG.stronglyMeasurableAtFilter volume (𝓝 t)) hG.continuousAt).const_add (γ t₀)
      have heq_ev : γf =ᶠ[𝓝 t] fun r ↦ γ t₀ + ∫ s in (0 : ℝ)..r, G s := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        have hrIcc := Ioo_subset_Icc_self hr
        dsimp only [γf]; rw [projIcc_of_mem zero_le_one hrIcc, ← hftc_w r hrIcc, add_sub_cancel]
      rw [heq_ev.deriv_eq, hdP.deriv]
      simp [G, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    have hw_lim' : Tendsto (fun j ↦ V (idx j)) atTop (𝓝 w) := hw_lim
    have hlen_sub : Tendsto (fun j ↦ (γs (idx j)).length) atTop (𝓝 ‖w t₀‖) := by
      simpa only [hV_norm] using (tendsto_apply_of_tendsto_continuousMap hw_lim' t₀).norm
    have hw_const_norm : ∀ t, ‖w t‖ = ‖w t₀‖ := fun t ↦
      tendsto_nhds_unique (by simpa only [hV_norm] using
        (tendsto_apply_of_tendsto_continuousMap hw_lim' t).norm) hlen_sub
    exact ⟨ms, w, hms, hw_lim, hw_const_norm, hftc_w, hderiv_w⟩
  obtain ⟨_, w₀, _, _, hw₀_norm, hw₀_ftc, hw₀_deriv⟩ := hsubseq_id id strictMono_id
  have hV_lim : Tendsto V atTop (𝓝 w₀) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨φ, _, hnsφ_mono⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ms, w, _, hw_lim, _, _, hw_deriv⟩ := hsubseq_id (ns ∘ φ) hnsφ_mono
    have hw_eq : w = w₀ := ContinuousMap.ext fun t ↦ by
      have hEqIoo : EqOn (fun s : ℝ ↦ w (projIcc 0 1 zero_le_one s))
          (fun s : ℝ ↦ w₀ (projIcc 0 1 zero_le_one s)) (Ioo 0 1) := fun s hs ↦ by
        simp only [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs), ← hw_deriv s hs,
          ← hw₀_deriv s hs]
      have hEqIcc := (hEqIoo.closure (w.continuous.comp continuous_projIcc)
        (w₀.continuous.comp continuous_projIcc)).mono (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).ge
      simpa only [projIcc_of_mem zero_le_one t.2] using hEqIcc t.2
    exact ⟨φ ∘ ms, hw_eq ▸ hw_lim⟩
  let L : ℝ := ‖w₀ t₀‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  let γc : ConstSpeedCurve d :=
    { toFun := γf
      eq_projIcc := fun t ↦ by
        dsimp only [γf]; congr 1
        exact (projIcc_of_mem zero_le_one (projIcc 0 1 zero_le_one t).2).symm
      lipschitzOn := ⟨Real.toNNReal L, fun s hs t ht ↦ by
        rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
        refine (ENNReal.ofReal_le_ofReal (q := L * |s - t|) ?_).trans_eq ?_
        · have hsub_eq : γf s - γf t = ∫ u in t..s, w₀ (projIcc 0 1 zero_le_one u) := by
            have hcont : Continuous (fun u ↦ w₀ (projIcc 0 1 zero_le_one u)) :=
              w₀.continuous.comp continuous_projIcc
            have hsplit := intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable (μ := volume) 0 t)
              (hcont.intervalIntegrable (μ := volume) t s)
            dsimp only [γf]
            rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
              show γ ⟨s, hs⟩ - γ ⟨t, ht⟩ = (γ ⟨s, hs⟩ - γ t₀) - (γ ⟨t, ht⟩ - γ t₀) by abel,
              hw₀_ftc s hs, hw₀_ftc t ht]
            exact (eq_sub_of_add_eq' hsplit).symm
          rw [hsub_eq]
          exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) fun u _ ↦
            (hw₀_norm _).le).trans_eq (by rw [mul_comm, abs_sub_comm])
        · rw [ENNReal.ofReal_mul hL_nn]; rfl⟩
      const_speed := ⟨L, hL_nn, (ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t ht ↦ by rw [hw₀_deriv t ht, hw₀_norm])⟩ }
  have hγc_eq : γc.toContinuousMap = γ := ContinuousMap.ext fun t ↦ by
    rw [ConstSpeedCurve.toContinuousMap_apply]
    change γ (projIcc 0 1 zero_le_one t.1) = γ t
    rw [projIcc_of_mem zero_le_one t.2]
  have hγc_len : γc.length = L :=
    γc.length_eq_of_ae_speed hL_nn ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ by
        rw [show (γc : ℝ → EuclideanSpace ℝ (Fin d)) = γf from rfl, hw₀_deriv t ht, hw₀_norm]))
  have hγc_var : eVariationOn γf (Icc 0 1) = ENNReal.ofReal γc.length := by
    simpa [γc, γf] using γc.eVariationOn_subinterval le_rfl zero_le_one le_rfl
  exact ⟨γc, hγc_eq, by rw [hγc_len]; simpa only [hV_norm] using
      (tendsto_apply_of_tendsto_continuousMap hV_lim t₀).norm,
    hγc_var, w₀, hV_lim, fun t ↦ hγc_len ▸ hw₀_norm t, hw₀_ftc⟩

/-- Uniform-limit length continuity for `H²` constant-speed curves converging uniformly to an
arbitrary continuous curve under uniform length and squared-curvature bounds. -/
theorem tendsto_length_of_tendsto_uniform_of_curvatureSqIntegral_bdd {d : ℕ}
    {γs : ℕ → ConstSpeedCurve d} {γ : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))}
    (hpos : ∀ n, 0 < (γs n).length) (hH2 : ∀ n, (γs n).MemH2)
    (hunif : Tendsto (fun n ↦ (γs n).toContinuousMap) atTop (𝓝 γ))
    (hbdd : ∃ B C : ℝ, (∀ n, (γs n).length ≤ B) ∧ (∀ n, (γs n).curvatureSqIntegral ≤ C)) :
    ∃ (γc : ConstSpeedCurve d),
      γc.toContinuousMap = γ ∧
      Tendsto (fun n ↦ (γs n).length) atTop (𝓝 γc.length) ∧
      eVariationOn (fun t ↦ γ (projIcc 0 1 zero_le_one t)) (Icc 0 1) =
        ENNReal.ofReal γc.length := by
  rcases hbdd with ⟨B, C, hlen, hcurv⟩
  obtain ⟨γc, hγc_eq, hlim, hvar, -⟩ :=
    exists_tendsto_velMap_and_length_of_tendsto_uniform hpos hH2 hunif hlen hcurv
  exact ⟨γc, hγc_eq, hlim, hvar⟩

/-! ### Curvature and penalized-energy lower semicontinuity on `𝒞` -/

private theorem tangentMap_congr_curve {d : ℕ} {φ ψ : ArcLengthCurve d} (h : φ = ψ)
    (hLφ : 0 < φ.length) (hH2φ : φ.MemH2) (hLψ : 0 < ψ.length) (hH2ψ : ψ.MemH2)
    (t : Icc 0 φ.length) :
    φ.tangentMap hLφ hH2φ t = ψ.tangentMap hLψ hH2ψ ⟨t.1, h ▸ t.2⟩ := by subst h; rfl

/-- Sublevel closure of `H²` regularity and `curvatureSqIntegral` on `(𝒞, m)`. -/
theorem memH2_and_curvatureSqIntegral_le_of_tendsto {d : ℕ}
    {φs : ℕ → ArcLengthCurve d} {φ : ArcLengthCurve d}
    (htend : Tendsto φs atTop (𝓝 φ)) (hH2 : ∀ n, (φs n).MemH2)
    {M : ℝ} (hcurv : ∀ n, (φs n).curvatureSqIntegral ≤ M) :
    φ.MemH2 ∧ φ.curvatureSqIntegral ≤ M := by
  have hM_nn : 0 ≤ M := (φs 0).curvatureSqIntegral_nonneg.trans (hcurv 0)
  rcases eq_or_lt_of_le φ.length_nonneg with hL0 | hL
  · refine ⟨by rw [ArcLengthCurve.memH2_def]; intro hpos; linarith, ?_⟩
    rw [ArcLengthCurve.curvatureSqIntegral_def, ← hL0, Ioo_self]; simpa using hM_nn
  · have : IsFiniteMeasure (volume.restrict (Ioo 0 φ.length)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    let ψs : ℕ → ArcLengthCurve d := fun n ↦
      if ‖(φs n).toConstSpeedMap - φ.toConstSpeedMap‖ ≤
          ‖(φs n).reverse.toConstSpeedMap - φ.toConstSpeedMap‖ then φs n else (φs n).reverse
    have hψ_len : ∀ n, (ψs n).length = (φs n).length := fun n ↦ by dsimp [ψs]; split_ifs <;> simp
    have hψ_H2 : ∀ n, (ψs n).MemH2 := fun n ↦ by dsimp [ψs]; split_ifs <;> simp [hH2 n]
    have hψ_curv : ∀ n, (ψs n).curvatureSqIntegral ≤ M := fun n ↦ by
      dsimp [ψs]; split_ifs <;> simpa using hcurv n
    have hcs_map : ∀ c : ArcLengthCurve d, c.toConstSpeed.toContinuousMap = c.toConstSpeedMap :=
      fun c ↦ ContinuousMap.ext fun t ↦ by
        rw [ConstSpeedCurve.toContinuousMap_apply, ArcLengthCurve.toConstSpeedMap_apply,
          ArcLengthCurve.toConstSpeed_apply_of_mem _ t.2]
    obtain ⟨hlen_lim, hunif_pref⟩ := tendsto_arcLengthCurve_iff.1 htend
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
      ((tendsto_order.1 hlen_lim).1 (φ.length / 2) (half_lt_self hL))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
      ((tendsto_order.1 hlen_lim).2 (φ.length + 1) (by linarith))
    set N := max N₀ N₁; let ηs : ℕ → ArcLengthCurve d := fun n ↦ ψs (n + N)
    have hη_lb : ∀ n, φ.length / 2 < (ηs n).length := fun n ↦ by
      dsimp [ηs]; rw [hψ_len]; exact hN₀ (n + N) ((le_max_left N₀ N₁).trans (Nat.le_add_left N n))
    have hη_pos : ∀ n, 0 < (ηs n).length := fun n ↦ (half_pos hL).trans (hη_lb n)
    have hη_bdd : ∀ n, (ηs n).length ≤ φ.length + 1 := fun n ↦ by
      dsimp [ηs]; rw [hψ_len]
      exact (hN₁ (n + N) ((le_max_right N₀ N₁).trans (Nat.le_add_left N n))).le
    have hη_H2 : ∀ n, (ηs n).MemH2 := fun n ↦ hψ_H2 (n + N)
    have hη_curv : ∀ n, (ηs n).curvatureSqIntegral ≤ M := fun n ↦ hψ_curv (n + N)
    have hη_len_lim : Tendsto (fun n ↦ (ηs n).length) atTop (𝓝 φ.length) := by
      simpa only [Function.comp_def, ηs, hψ_len] using hlen_lim.comp (tendsto_add_atTop_nat N)
    have hη_unif : Tendsto (fun n ↦ (ηs n).toConstSpeed.toContinuousMap) atTop
        (𝓝 φ.toConstSpeed.toContinuousMap) := by
      have hψ_map : ∀ n, (ψs n).toConstSpeedMap = preferredOrientation (φs n) φ := fun n ↦ by
        rw [preferredOrientation_def]; dsimp [ψs]; split_ifs <;> rfl
      simpa only [Function.comp_def, hcs_map, ηs, hψ_map] using
        hunif_pref.comp (tendsto_add_atTop_nat N)
    have hη_cs_pos : ∀ n, 0 < (ηs n).toConstSpeed.length := fun n ↦ by simp [hη_pos n]
    have hη_cs_H2 : ∀ n, (ηs n).toConstSpeed.MemH2 := fun n ↦ by
      rw [← (ηs n).toConstSpeed.memH2_toArcLength_iff (hη_cs_pos n),
        ArcLengthCurve.toArcLength_toConstSpeed (hη_pos n)]; exact hη_H2 n
    have hη_cs_curv : ∀ n, (ηs n).toConstSpeed.curvatureSqIntegral ≤ 2 * M / φ.length := fun n ↦ by
      rw [(ηs n).curvatureSqIntegral_toConstSpeed (hη_pos n) (hη_H2 n)]
      exact (div_le_div₀ hM_nn (hη_curv n) (half_pos hL) (hη_lb n).le).trans_eq (by ring)
    obtain ⟨-, -, -, -, w, hw_lim, -, hw_ftc⟩ :=
      exists_tendsto_velMap_and_length_of_tendsto_uniform hη_cs_pos hη_cs_H2 hη_unif
        (fun n ↦ by simpa using hη_bdd n) hη_cs_curv
    simp only [ConstSpeedCurve.toContinuousMap_apply] at hw_ftc
    let uMap : ℕ → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) := fun n ↦
      ((ηs n).length)⁻¹ • constSpeedVelMap (ηs n).toConstSpeed (hη_cs_pos n) (hη_cs_H2 n)
    let uLim : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) := (φ.length)⁻¹ • w
    have hu_lim : Tendsto uMap atTop (𝓝 uLim) := (hη_len_lim.inv₀ hL.ne').smul hw_lim
    have hu_apply : ∀ n (s : Icc (0 : ℝ) 1), uMap n s =
        (ηs n).tangentMap (hη_pos n) (hη_H2 n)
          ⟨s.1 * (ηs n).length, mul_nonneg s.2.1 (hη_pos n).le,
            mul_le_of_le_one_left (hη_pos n).le s.2.2⟩ := fun n s ↦ by
      dsimp only [uMap]
      rw [ContinuousMap.smul_apply, constSpeedVelMap_def, smul_smul,
        show ((ηs n).length)⁻¹ * (ηs n).toConstSpeed.length = 1 by
          rw [ArcLengthCurve.length_toConstSpeed, inv_mul_cancel₀ (hη_pos n).ne'], one_smul]
      refine (tangentMap_congr_curve (ArcLengthCurve.toArcLength_toConstSpeed (hη_pos n)) _ _
        (hη_pos n) (hη_H2 n) _).trans ?_; congr 1; ext; simp [ArcLengthCurve.length_toConstSpeed]
    let aSeq : ℕ → Fin d → ℝ := fun n i ↦
      ‖W1p.gradient (Wkp.derivW1pL 0 (ηs n).length 2 ((ηs n).wkpCoord (hη_pos n) (hη_H2 n) i))‖ ^ 2
    have ha_mem : ∀ n, aSeq n ∈ Set.pi univ fun _ : Fin d ↦ Icc (0 : ℝ) M := fun n i _ ↦ by
      refine ⟨sq_nonneg _, (Finset.single_le_sum (f := fun j ↦ aSeq n j)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans ?_⟩
      rw [← (ηs n).curvatureSqIntegral_eq_sum_norm_gradient_sq (hη_pos n) (hη_H2 n)]
      exact hη_curv n
    obtain ⟨aLim, -, σ, hσ, ha_lim⟩ := (isCompact_univ_pi fun _ : Fin d ↦
      isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq ha_mem
    have ha_nn : ∀ i, 0 ≤ aLim i := fun i ↦
      ge_of_tendsto ((continuous_apply i).tendsto _ |>.comp ha_lim)
        (Eventually.of_forall fun k ↦ (ha_mem (σ k) i trivial).1)
    have ha_sum : ∑ i : Fin d, aLim i ≤ M :=
      le_of_tendsto (tendsto_sum_finset _ fun i _ ↦ (continuous_apply i).tendsto _ |>.comp ha_lim)
        (Eventually.of_forall fun k ↦ by
          dsimp only [Function.comp_def, aSeq]
          rw [← (ηs (σ k)).curvatureSqIntegral_eq_sum_norm_gradient_sq (hη_pos _) (hη_H2 _)]
          exact hη_curv (σ k))
    let Ulim : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ uLim (projIcc 0 1 zero_le_one (t / φ.length))
    have hUlim_cont : Continuous Ulim :=
      uLim.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))
    have hφ_ftc : ∀ t ∈ Icc 0 φ.length, φ t - φ 0 = ∫ r in (0 : ℝ)..t, Ulim r := fun t ht ↦ by
      have hs01 : t / φ.length ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩
      rw [show φ t - φ 0 = φ.toConstSpeed (t / φ.length) - φ.toConstSpeed 0 by
          rw [φ.toConstSpeed_apply_of_mem hs01,
            φ.toConstSpeed_apply_of_mem (left_mem_Icc.2 zero_le_one),
            div_mul_cancel₀ _ hL.ne', zero_mul], hw_ftc (t / φ.length) hs01]
      have hcomp := intervalIntegral.integral_comp_mul_right
        (fun s ↦ uLim (projIcc 0 1 zero_le_one s)) (inv_ne_zero hL.ne') (a := 0) (b := t)
      simp only [zero_mul, inv_inv] at hcomp
      rw [show (∫ r in (0 : ℝ)..t, Ulim r) =
          ∫ x in (0 : ℝ)..t, uLim (projIcc 0 1 zero_le_one (x * φ.length⁻¹)) by
          simp_rw [Ulim, div_eq_mul_inv], hcomp,
        show (∫ x in (0 : ℝ)..(t * φ.length⁻¹), uLim (projIcc 0 1 zero_le_one x)) =
          φ.length⁻¹ • ∫ x in (0 : ℝ)..(t * φ.length⁻¹), w (projIcc 0 1 zero_le_one x) by
          dsimp [uLim]; rw [← intervalIntegral.integral_smul],
        smul_inv_smul₀ hL.ne', ← div_eq_mul_inv]
    have hcoord_wkp : ∀ i : Fin d, ∃ (w_i : Wkp volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩ 2 2),
        (Wkp.value 2 w_i =ᵐ[volume.restrict (Ioo 0 φ.length)] fun t ↦ φ t i) ∧
        ‖W1p.gradient (Wkp.derivW1pL 0 φ.length 2 w_i)‖ ^ 2 ≤ aLim i := fun i ↦ by
      have hU_memLp := memLp_of_continuousOn_Icc (a := 0) (b := φ.length)
        (((EuclideanSpace.proj i).continuous.comp hUlim_cont).continuousOn) 2
      have hφ_memLp := memLp_of_continuousOn_Icc (a := 0) (b := φ.length)
        (((EuclideanSpace.proj i).continuous.comp φ.continuous).continuousOn) 2
      have hφ_weak1 : HasWeakLineDerivOn volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩
          (fun t ↦ φ t i) (fun t ↦ Ulim t i) 1 := by
        have hP : HasWeakLineDerivOn volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩
            (fun t ↦ φ 0 i + ∫ r in (0 : ℝ)..t, Ulim r i) (fun t ↦ Ulim t i) 1 := by
          simpa only [Pi.add_def, zero_add] using (hasWeakLineDerivOn_const (μ := volume)
            (Ω := ⟨Ioo 0 φ.length, isOpen_Ioo⟩) (v := (1 : ℝ)) (φ 0 i)).add
            (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
              (u' := fun t ↦ Ulim t i) (hU_memLp.integrable one_le_two))
        refine hP.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun t ht ↦ ?_))
        have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
          (hφ_ftc t (Ioo_subset_Icc_self ht))
        rw [PiLp.sub_apply, intervalIntegral_coord (hUlim_cont.intervalIntegrable 0 t) i] at hproj
        dsimp only; linarith
      obtain ⟨g_i, hg_norm, hg_weak⟩ :=
        TauCeti.exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le
          (Omega := ⟨Ioo 0 φ.length, isOpen_Ioo⟩)
          (IntegrableOn.locallyIntegrableOn (hU_memLp.integrable one_le_two)) 1
          (Real.sqrt_nonneg (aLim i)) fun chi ↦ by
        let U_k : ℕ → ℝ → ℝ := fun k t ↦ uMap (σ k) (projIcc 0 1 zero_le_one (t / φ.length)) i
        have hld_eq : ∀ t, lineDeriv ℝ (chi : ℝ → ℝ) t 1 = deriv (chi : ℝ → ℝ) t := fun t ↦ by
          rw [((chi.contDiff.differentiable (by simp)).differentiableAt
            (x := t)).lineDeriv_eq_fderiv]; rfl
        have hsupp_sub : Function.support (fun t ↦ lineDeriv ℝ (chi : ℝ → ℝ) t 1) ⊆
            Ioo 0 φ.length := fun t ht ↦
          chi.tsupport_subset (support_deriv_subset (Function.mem_support.2
            (by rwa [Function.mem_support, hld_eq] at ht)))
        have hchi1 : ContDiff ℝ 1 (chi : ℝ → ℝ) := chi.contDiff.of_le (by simp)
        have hInt_lim : Tendsto (fun k ↦ ∫ t, lineDeriv ℝ (chi : ℝ → ℝ) t 1 * U_k k t)
            atTop (𝓝 (∫ t, lineDeriv ℝ (chi : ℝ → ℝ) t 1 * Ulim t i)) := by
          have hrew : ∀ F : ℝ → ℝ, (∫ t, lineDeriv ℝ (chi : ℝ → ℝ) t 1 * F t) =
              ∫ t in Ioo 0 φ.length, deriv (chi : ℝ → ℝ) t * F t := fun F ↦ by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
              rw [Function.notMem_support.1 fun h ↦ ht (hsupp_sub h), zero_mul]]
            simp_rw [hld_eq]
          simp_rw [hrew]
          obtain ⟨C₁, hC₁_nn, hC₁⟩ := bdd_of_continuousOn_Icc (a := 0) (b := φ.length)
            (hchi1.continuous_deriv le_rfl).continuousOn
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1
              (hu_lim.comp hσ.tendsto_atTop)).const_mul (C₁ * φ.length))
          have hint1 : IntegrableOn (fun t ↦ deriv (chi : ℝ → ℝ) t * U_k k t)
              (Ioo 0 φ.length) volume :=
            (((hchi1.continuous_deriv le_rfl).mul ((EuclideanSpace.proj i).continuous.comp
              ((uMap (σ k)).continuous.comp
                (continuous_projIcc.comp (continuous_id.div_const _))))).integrableOn_Icc).mono_set
              Ioo_subset_Icc_self
          have hint2 : IntegrableOn (fun t ↦ deriv (chi : ℝ → ℝ) t * Ulim t i)
              (Ioo 0 φ.length) volume :=
            (((hchi1.continuous_deriv le_rfl).mul
              ((EuclideanSpace.proj i).continuous.comp hUlim_cont)).integrableOn_Icc).mono_set
              Ioo_subset_Icc_self
          rw [← integral_sub hint1 hint2]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hconst_int : ∫ _t in Ioo 0 φ.length, C₁ * ‖uMap (σ k) - uLim‖ =
              C₁ * φ.length * ‖uMap (σ k) - uLim‖ := by
            rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal hL.le, smul_eq_mul]; ring
          rw [← hconst_int]
          refine integral_mono_ae (hint1.sub hint2).norm (integrable_const _)
            ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_))
          dsimp only; rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          have hd_le : |deriv (chi : ℝ → ℝ) t| ≤ C₁ := by
            rw [← Real.norm_eq_abs]; exact hC₁ t (Ioo_subset_Icc_self ht)
          have hu_le : |U_k k t - Ulim t i| ≤ ‖uMap (σ k) - uLim‖ := by
            rw [← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le
              ((uMap (σ k) - uLim) (projIcc 0 1 zero_le_one (t / φ.length))) i).trans
              (ContinuousMap.norm_coe_le_norm (uMap (σ k) - uLim) _)
          exact mul_le_mul hd_le hu_le (abs_nonneg _) hC₁_nn
        have hbound_k : ∀ k, |∫ t, lineDeriv ℝ (chi : ℝ → ℝ) t 1 * U_k k t| ≤
            Real.sqrt ((ηs (σ k)).length / φ.length) * Real.sqrt (aSeq (σ k) i) *
              (eLpNorm (chi : ℝ → ℝ) 2 volume).toReal := fun k ↦ by
          set Lk := (ηs (σ k)).length; have hLk : 0 < Lk := hη_pos (σ k)
          set uk := (ηs (σ k)).wkpCoord hLk (hη_H2 (σ k)) i
          let v₂ : ℝ → ℝ := fun r ↦ W1p.value (Wkp.derivW1pL 0 Lk 2 uk) r
          let g₂ : ℝ → ℝ := fun r ↦ W1p.gradient (Wkp.derivW1pL 0 Lk 2 uk) r
          have hmaps : MapsTo (fun t : ℝ ↦ (Lk / φ.length) * t + 0) (Ioo 0 φ.length) (Ioo 0 Lk) :=
            fun t ht ↦ by
              dsimp only; rw [add_zero]; exact ⟨mul_pos (div_pos hLk hL) ht.1,
                (mul_lt_mul_of_pos_left ht.2 (div_pos hLk hL)).trans_eq (div_mul_cancel₀ _ hL.ne')⟩
          have himg : (fun t : ℝ ↦ (Lk / φ.length) * t + 0) '' Icc 0 φ.length ⊆ Icc 0 Lk := by
            rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [add_zero]
            exact ⟨mul_nonneg (div_nonneg hLk.le hL.le) ht.1,
              (mul_le_mul_of_nonneg_left ht.2 (div_nonneg hLk.le hL.le)).trans_eq
                (div_mul_cancel₀ _ hL.ne')⟩
          have hv₂_lp : MemLp (fun t ↦ v₂ ((Lk / φ.length) * t + 0)) 2
              (volume.restrict (Ioo 0 φ.length)) :=
            memLp_two_comp_affine_Ioo (div_ne_zero hLk.ne' hL.ne') hL.le hLk.le himg (Lp.memLp _)
          have hg₂_lp : MemLp (fun t ↦ (Lk / φ.length) * g₂ ((Lk / φ.length) * t + 0)) 2
              (volume.restrict (Ioo 0 φ.length)) :=
            (memLp_two_comp_affine_Ioo (div_ne_zero hLk.ne' hL.ne') hL.le hLk.le himg
              (Lp.memLp _)).const_mul _
          have hw_aff : HasWeakLineDerivOn volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩
              (fun t ↦ v₂ ((Lk / φ.length) * t + 0))
              (fun t ↦ (Lk / φ.length) * g₂ ((Lk / φ.length) * t + 0)) 1 :=
            hasWeakLineDerivOn_comp_affine (div_ne_zero hLk.ne' hL.ne') hmaps
              (by simpa [v₂, g₂] using
                (W1p.hasWeakFDerivOn (Wkp.derivW1pL 0 Lk 2 uk)).hasWeakLineDerivOn 1)
              (IntegrableOn.locallyIntegrableOn (hv₂_lp.integrable one_le_two))
              (IntegrableOn.locallyIntegrableOn (hg₂_lp.integrable one_le_two))
          have hae_Uk : (fun t ↦ v₂ ((Lk / φ.length) * t + 0)) =ᵐ[volume.restrict (Ioo 0 φ.length)]
              U_k k := by
            filter_upwards [(qmp_affine_Ioo (div_ne_zero hLk.ne' hL.ne') hmaps).ae
              (W1p.value_ae_eq_intervalRepresentativeL hLk (Wkp.derivW1pL 0 Lk 2 uk)),
              ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
            dsimp only [v₂, U_k] at ht ⊢
            have hs01 : t / φ.length ∈ Icc (0 : ℝ) 1 :=
              ⟨div_nonneg ht_mem.1.le hL.le, (div_le_one hL).2 ht_mem.2.le⟩
            rw [ht, projIcc_of_mem zero_le_one hs01, hu_apply (σ k) ⟨t / φ.length, hs01⟩,
              ArcLengthCurve.tangentMap_apply_coord, Wkp.derivIntervalRepresentativeL_def]
            congr 1; ext
            have hp := congrArg Subtype.val
              (projIcc_of_mem hLk.le (Ioo_subset_Icc_self (hmaps ht_mem)))
            dsimp only at hp ⊢; rw [hp]; ring
          have hibp := (hasWeakLineDerivOn_iff_testFunction.1 (hw_aff.congr_ae hae_Uk)).2.2.2 chi
          simp only [smul_eq_mul] at hibp
          rw [hibp, abs_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (chi.tsupport_subset h), zero_mul]]
          have hcs := abs_integral_mul_le_l2
            (memLp_of_continuousOn_Icc (a := 0) (b := φ.length) chi.continuous.continuousOn 2)
            hg₂_lp
          have hg_eq : ∫ t in Ioo 0 φ.length,
              ((Lk / φ.length) * g₂ ((Lk / φ.length) * t + 0)) ^ 2 =
              (Lk / φ.length) * aSeq (σ k) i := by
            rw [show (fun t ↦ ((Lk / φ.length) * g₂ ((Lk / φ.length) * t + 0)) ^ 2) =
                fun t ↦ (Lk / φ.length) ^ 2 * ‖g₂ (t * (Lk / φ.length))‖ ^ 2 from funext fun t ↦ by
                  rw [add_zero, mul_comm (Lk / φ.length) t, mul_pow, Real.norm_eq_abs, sq_abs],
              integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
              ← intervalIntegral.integral_of_le hL.le,
              intervalIntegral.integral_comp_mul_right (fun r ↦ ‖g₂ r‖ ^ 2)
                (div_ne_zero hLk.ne' hL.ne'), zero_mul, mul_div_cancel₀ _ hL.ne',
              intervalIntegral.integral_of_le hLk.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
              smul_eq_mul,
              show ∫ r in Ioo 0 Lk, ‖g₂ r‖ ^ 2 = aSeq (σ k) i from Lp.integral_norm_sq_eq_norm_sq _]
            field_simp [hLk.ne', hL.ne']
          refine hcs.trans ?_
          have hres : eLpNorm (chi : ℝ → ℝ) 2 (volume.restrict (Ioo 0 φ.length)) =
              eLpNorm (chi : ℝ → ℝ) 2 volume :=
            eLpNorm_restrict_eq_of_support_subset chi.continuous.aestronglyMeasurable
              ((subset_tsupport _).trans chi.tsupport_subset)
          rw [hres, hg_eq, Real.sqrt_mul (div_nonneg hLk.le hL.le)]
          exact le_of_eq (by ring)
        have h1 : Tendsto (fun k ↦ Real.sqrt ((ηs (σ k)).length / φ.length)) atTop (𝓝 1) := by
          have hdiv : Tendsto (fun k ↦ (ηs (σ k)).length / φ.length) atTop (𝓝 1) := by
            simpa [div_self hL.ne'] using (hη_len_lim.comp hσ.tendsto_atTop).div_const φ.length
          simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
        have h2 : Tendsto (fun k ↦ Real.sqrt (aSeq (σ k) i)) atTop (𝓝 (Real.sqrt (aLim i))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            ((continuous_apply i).tendsto _ |>.comp ha_lim)
        exact le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp hInt_lim)
          (by simpa [one_mul] using (h1.mul h2).mul_const _) (Eventually.of_forall hbound_k)
      obtain ⟨w_i, hw_val, -, hw_grad2⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
        hφ_memLp hU_memLp (Lp.memLp g_i) hφ_weak1 hg_weak
      refine ⟨w_i, hw_val, ?_⟩
      rw [Lp.ext ((Wkp.gradient_derivW1pL_ae (a := 0) (b := φ.length) (p := 2) w_i).trans hw_grad2)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hg_norm 2).trans (Real.sq_sqrt (ha_nn i)).le
    choose w_coord hw_val hw_grad_sq using hcoord_wkp
    have hφ_H2 : φ.MemH2 := by rw [ArcLengthCurve.memH2_def]; exact fun _ i ↦ ⟨w_coord i, hw_val i⟩
    refine ⟨hφ_H2, ?_⟩
    rw [φ.curvatureSqIntegral_eq_sum_norm_gradient_sq hL hφ_H2]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ha_sum
    have hderiv_eq : Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hφ_H2 i) =
        Wkp.derivW1pL 0 φ.length 2 (w_coord i) := by
      have hlo : Wkp.lowerOrder 1 (φ.wkpCoord hL hφ_H2 i) = Wkp.lowerOrder 1 (w_coord i) := by
        apply W1p.ext_value; apply Lp.ext
        have hae := (φ.value_wkpCoord_ae hL hφ_H2 i).trans (hw_val i).symm
        rwa [Wkp.value_succ, Wkp.value_one, Wkp.value_succ, Wkp.value_one] at hae
      exact W1p.ext_value (by rw [Wkp.value_derivW1pL, Wkp.value_derivW1pL, hlo])
    rw [hderiv_eq]; exact hw_grad_sq i

/-- Lower semicontinuity of `curvatureSqIntegral` along convergent sequences in `(𝒞, m)`. -/
theorem memH2_and_curvatureSqIntegral_le_liminf_of_tendsto {d : ℕ}
    {φs : ℕ → ArcLengthCurve d} {φ : ArcLengthCurve d}
    (htend : Tendsto φs atTop (𝓝 φ)) (hH2 : ∀ n, (φs n).MemH2)
    (hbdd : ∃ C : ℝ, ∀ n, (φs n).curvatureSqIntegral ≤ C) :
    φ.MemH2 ∧ φ.curvatureSqIntegral ≤ liminf (fun n ↦ (φs n).curvatureSqIntegral) atTop := by
  rcases hbdd with ⟨C, hC⟩
  obtain ⟨ns, hlim_ns, hns_top⟩ :=
    exists_seq_tendsto_liminf (u := fun n ↦ (φs n).curvatureSqIntegral) (f := atTop)
      (Filter.isBoundedUnder_of ⟨C, hC⟩).isCobounded_ge
      (Filter.isBoundedUnder_of ⟨0, fun n ↦ (φs n).curvatureSqIntegral_nonneg⟩)
  obtain ⟨ms, hms_mono, hnsms_mono⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns_top
  refine ⟨(memH2_and_curvatureSqIntegral_le_of_tendsto htend hH2 hC).1,
    le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 (hlim_ns.comp hms_mono.tendsto_atTop)).2
      (liminf (fun n ↦ (φs n).curvatureSqIntegral) atTop + δ) (by linarith))
  exact (memH2_and_curvatureSqIntegral_le_of_tendsto
    (htend.comp (hnsms_mono.tendsto_atTop.comp (tendsto_add_atTop_nat K₀)))
    (fun _ ↦ hH2 _) (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).le)).2

/-- Lower semicontinuity of `ℰ_μ^{λ,ε,p}` on `(𝒞, m)` for `0 < eps` and `0 ≤ p`. -/
theorem lowerSemicontinuous_curvPenalizedEnergy {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {eps : ℝ} (heps : 0 < eps) {p : ℝ} (hp : 0 ≤ p) :
    LowerSemicontinuous (curvPenalizedEnergy μ lam eps p) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  cases y using EReal.rec with
  | bot =>
    rw [show curvPenalizedEnergy μ lam eps p ⁻¹' Iic ⊥ = ∅ by
      ext φ; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      by_cases h : φ.MemH2
      · rw [curvPenalizedEnergy_of_memH2 _ _ _ _ h]; exact EReal.coe_ne_bot _
      · rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ h]; exact top_ne_bot]; exact isClosed_empty
  | top =>
    rw [eq_univ_of_forall fun _ ↦ mem_preimage.2 (mem_Iic.2 le_top)]; exact isClosed_univ
  | coe r =>
    rw [← isSeqClosed_iff_isClosed]; intro φs φ hmem htend
    have hH2 : ∀ n, (φs n).MemH2 := fun n ↦
      curvPenalizedEnergy_lt_top_iff.1 (lt_of_le_of_lt (hmem n) (EReal.coe_lt_top r))
    have hineq : ∀ n, avgDistCurveEnergy μ lam p (φs n) + eps * (φs n).curvatureSqIntegral ≤ r :=
      fun n ↦ by
        have h : curvPenalizedEnergy μ lam eps p (φs n) ≤ r := hmem n
        rwa [curvPenalizedEnergy_of_memH2 _ _ _ _ (hH2 n), EReal.coe_le_coe_iff] at h
    have havg_lim : Tendsto (fun n ↦ avgDistCurveEnergy μ lam p (φs n)) atTop
        (𝓝 (avgDistCurveEnergy μ lam p φ)) :=
      ((continuous_avgDistCurveEnergy hsupp lam hp).tendsto φ).comp htend
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
      ((tendsto_order.1 havg_lim).1 (avgDistCurveEnergy μ lam p φ - 1) (by linarith))
    have hcurv_tail : ∀ k, (φs (k + N₀)).curvatureSqIntegral ≤
        (r - (avgDistCurveEnergy μ lam p φ - 1)) / eps := fun k ↦ by
      rw [le_div_iff₀ heps]; linarith [hineq (k + N₀), hN₀ (k + N₀) (Nat.le_add_left N₀ k)]
    obtain ⟨hφ_H2, hφ_curv_le⟩ := memH2_and_curvatureSqIntegral_le_liminf_of_tendsto
      (htend.comp (tendsto_add_atTop_nat N₀)) (fun k ↦ hH2 (k + N₀)) ⟨_, hcurv_tail⟩
    change curvPenalizedEnergy μ lam eps p φ ≤ (r : EReal)
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
      ((tendsto_order.1 (havg_lim.comp (tendsto_add_atTop_nat N₀))).1
        (avgDistCurveEnergy μ lam p φ - δ / 2) (by linarith))
    obtain ⟨ns, hlim_ns, hns_top⟩ :=
      exists_seq_tendsto_liminf (u := fun k ↦ (φs (k + N₀)).curvatureSqIntegral) (f := atTop)
        (Filter.isBoundedUnder_of ⟨_, hcurv_tail⟩).isCobounded_ge
        (Filter.isBoundedUnder_of ⟨0, fun k ↦ (φs (k + N₀)).curvatureSqIntegral_nonneg⟩)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hns_top.eventually_ge_atTop N₁)
    have hliminf_le : liminf (fun k ↦ (φs (k + N₀)).curvatureSqIntegral) atTop ≤
        (r - avgDistCurveEnergy μ lam p φ + δ / 2) / eps :=
      le_of_tendsto hlim_ns (Filter.eventually_atTop.2 ⟨K, fun j hj ↦ by
        have h1 : avgDistCurveEnergy μ lam p φ - δ / 2 <
            avgDistCurveEnergy μ lam p (φs (ns j + N₀)) := hN₁ (ns j) (hK j hj)
        have h2 : avgDistCurveEnergy μ lam p (φs (ns j + N₀)) +
            eps * (φs (ns j + N₀)).curvatureSqIntegral ≤ r := hineq (ns j + N₀)
        rw [le_div_iff₀ heps]; simp only [Function.comp_apply]
        linarith [mul_comm eps (φs (ns j + N₀)).curvatureSqIntegral]⟩)
    have hmul := mul_le_mul_of_nonneg_left (hφ_curv_le.trans hliminf_le) heps.le
    rw [mul_div_cancel₀ _ heps.ne'] at hmul; linarith

end Papers.arxiv_2012_14532
