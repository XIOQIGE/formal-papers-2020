/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin and Claire M. Postlethwaite, "Excitable Networks for Finite State Computation with
Continuous Time Recurrent Neural Networks", arXiv:2012.04129v1, https://arxiv.org/abs/2012.04129.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_04129.MainTheorem

/-!
# Planar Absence of Excitable Connections for Non-Edges (Appendix B.2)

This module formalizes Appendix B.2 of Peter Ashwin and Claire M.
Postlethwaite (`arXiv:2012.04129`): for `defaultParams δ` with `θ = 1 / 2` and `0 < δ < 1 / 4`,
whenever `k ≠ l` and `¬ G.Adj k l`, every planar perturbation `ζ = ξ_k + a e_k + b e_l` with
`a^2 + b^2 ≤ δ^2` remains inside `sinkRegion (δ / 8) (1 / 2) k` and therefore converges
asymptotically back to `ξ_k`.

## Main declarations

- `Papers.«arxiv-2012.04129».no_planar_connection_of_not_adj`: Appendix B.2
  planar absence of extra connections for $0 < \delta < 1 / 4$.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Appendix B.2 (lines 1064–1076).

## Formalization notes

See `README.md#formalization-notes` (Appendix A vs. Appendix B.2 distinction between planar
perturbations and general `B_δ(ξ_k)` perturbations).
-/

@[expose] public section

namespace Papers.arxiv_2012_04129

/-- **Appendix B.2**: for `defaultParams δ` with `0 < δ < 1 / 4`, if
`¬ G.Adj k l` (`k ≠ l`), every perturbation `ζ = ξ_k + a e_k + b e_l` with `a^2 + b^2 ≤ δ^2` lies
inside `sinkRegion (δ / 8) (1 / 2) k` and therefore converges asymptotically back to `ξ_k`. -/
theorem no_planar_connection_of_not_adj {N : ℕ} {G : Digraph (Fin N)}
    (hvalid : IsAdmissibleGraph G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {k l : Fin N} (hkl_ne : k ≠ l) (hkl_not : ¬ G.Adj k l) {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ δ ^ 2) :
    let p := defaultParams δ
    let hp : 0 < p.eps := by change 0 < δ / 8; linarith
    let Φ := ctrnnFlow (lipschitzWith_phiP hp p.theta)
      (ctrnnWeight G p.ws p.wm p.wt p.wp) 0
    let ζ : EuclideanSpace ℝ (Fin N) :=
      (WithLp.equiv 2 (Fin N → ℝ)).symm fun j ↦
        equilibriumVec G p k j + (if j = k then a else 0) + (if j = l then b else 0)
    ζ ∈ Φ.stableSet (equilibriumVec G p k) := by
  intro p hp Φ ζ
  have hp_valid : IsExcitableParam δ p := by
    have := defaultParams_mem_excitableParamOpen hδ0 (by linarith : δ < 1 / 2)
    rw [excitableParamOpen_def] at this
    simpa using this
  have ha_bounds : -δ ≤ a ∧ a ≤ δ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg b]) hδ0.le
  have hb_bounds : -δ ≤ b ∧ b ≤ δ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg a]) hδ0.le
  have hsink : ζ ∈ sinkRegion p.eps p.theta k := by
    have hcases := equilibriumVec_cases hvalid.isLoopless hvalid.isOriented p k
    have hth_add : p.theta + 2 * p.eps = 1 / 2 + δ / 4 := by
      change (1 / 2 : ℝ) + 2 * (δ / 8) = 1 / 2 + δ / 4; ring
    have hth_sub : p.theta - 2 * p.eps = 1 / 2 - δ / 4 := by
      change (1 / 2 : ℝ) - 2 * (δ / 8) = 1 / 2 - δ / 4; ring
    refine ⟨?_, fun j hjk ↦ ?_⟩
    · have hk_eq : ζ k = 1 + a := by
        change (equilibriumVec G p k k + (if k = k then a else 0)) +
          (if k = l then b else 0) = 1 + a
        simp only [↓reduceIte, hkl_ne, add_zero, (hcases k).1 rfl]
        change (1 : ℝ) + a = 1 + a
        rfl
      rw [hk_eq, hth_add]
      linarith
    · rw [hth_sub]
      by_cases hjl : j = l
      · subst hjl
        have hj_eq : ζ j = equilibriumVec G p k j + b := by
          change (equilibriumVec G p k j + (if j = k then a else 0)) + (if j = j then b else 0) = _
          simp only [hjk, ↓reduceIte, add_zero]
        rw [hj_eq]
        by_cases hjk_adj : G.Adj j k
        · rw [(hcases j).2.2.1 hjk_adj]
          change (-1 / 2 - δ / 2) + b < 1 / 2 - δ / 4
          linarith
        · rw [(hcases j).2.2.2 hjk hkl_not hjk_adj]
          change (0 : ℝ) + b < 1 / 2 - δ / 4
          linarith
      · have hj_eq : ζ j = equilibriumVec G p k j := by
          change (equilibriumVec G p k j + (if j = k then a else 0)) + (if j = l then b else 0) = _
          simp only [hjk, ↓reduceIte, add_zero, hjl]
        rw [hj_eq, ← hth_sub]
        exact (equilibriumVec_mem_sinkRegion hvalid.isLoopless hvalid.isOriented hp_valid k).2 j hjk
  exact (tendsto_equilibriumVec_of_mem_sinkRegion hvalid.isLoopless hvalid.isOriented hp_valid k
    hsink).2

end Papers.arxiv_2012_04129
