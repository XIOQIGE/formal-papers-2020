module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonPacking
public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# Planted $k$-Densest Sub-Hypergraph: Combinatorial Shells and Asymptotic Lemmas

This module formalizes the combinatorial overlap-shell counts, binomial logarithm and
secant-slope inequalities, threshold separation lemmas, SNR constant bounds (including the
literal-subscript erratum and finite-$p$/asymptotic repairs), and Gilbert--Varshamov coverage
rate lower bounds for Luca Corinzia, Paolo Penna, Wojciech Szpankowski, and Joachim M. Buhmann,
*Statistical and computational thresholds for the planted $k$-densest sub-hypergraph problem*
(`arXiv:2011.11500v1`).

## Main declarations

* `Papers.arxiv_2011_11500.card_fixedOverlapShell`,
  `Papers.arxiv_2011_11500.card_overlapShell`,
  `Papers.arxiv_2011_11500.nonempty_fixedOverlapShell_iff`: exact cardinalities and nonemptiness
  of fixed-intersection and fixed-size overlap shells.
* `Papers.arxiv_2011_11500.log_choose_bounds`,
  `Papers.arxiv_2011_11500.log_choose_bounds_zero`,
  `Papers.arxiv_2011_11500.edge_diff_secant_le`: two-sided binomial logarithm bounds and the
  hyperedge-difference secant-slope inequality.
* `Papers.arxiv_2011_11500.exists_threshold_between_deltas`: separation threshold between
  upper and lower deviation exponents.
* `Papers.arxiv_2011_11500.exists_gammaUBEpsilon_gt_literal_rhs`,
  `Papers.arxiv_2011_11500.gammaUBEpsilon_le_secant`,
  `Papers.arxiv_2011_11500.gammaUBEpsilon_le_uniform`,
  `Papers.arxiv_2011_11500.eventually_gammaUBEpsilon_le_with_diffRate`: counterexample to the
  literal $\alpha_{k'}$ subscript in Lemma 16, uniform finite-$p$ upper
  bounds, and repaired asymptotic upper bound in terms of $\alpha_{k - k'}$.
* `Papers.arxiv_2011_11500.overlapBallCard_le`,
  `Papers.arxiv_2011_11500.exists_coverage_card_ge_div_overlapBallCard`,
  `Papers.arxiv_2011_11500.eventually_coverage_logRatio_ge`: overlap-ball upper bound, greedy
  coverage existence, and asymptotic rate lower bound Lemma 8.

## Source correspondence

* `appendix/useful_lemmas.tex`:
  * Lemma 12: `log_choose_bounds`, `log_choose_bounds_zero`.
  * Lemma 13: `edge_diff_secant_le`.
  * Lemma 15: `exists_threshold_between_deltas`.
  * Lemma 16: `exists_gammaUBEpsilon_gt_literal_rhs`,
    `gammaUBEpsilon_le_secant`, `gammaUBEpsilon_le_uniform`,
    `eventually_gammaUBEpsilon_le_with_diffRate`.
* `appendix/postponed_proofs_reloaded.tex`:
  * Lines 12--17: `card_fixedOverlapShell`, `card_overlapShell`, `nonempty_fixedOverlapShell_iff`.
  * Lemma 8: `overlapBallCard_le`, `exists_coverage_card_ge_div_overlapBallCard`,
    `eventually_coverage_logRatio_ge`.

## Formalization notes

* In `appendix/useful_lemmas.tex` (Lemma 16, lines 139--143) of
  `arXiv:2011.11500v1`, the literal statement writes $\alpha_{k'}$ (`\rate{k}'`) in place of
  $\alpha_{k - k'}$ (`\rate{k - k'}`) and omits the finite-$p$ $o(1)$ margin. Choosing $d_p = 1$,
  $k_p = \lfloor \sqrt{p} \rfloor$, $k'_p = \lfloor \sqrt{p} \rfloor - 1$, and $\varepsilon =
  1/100$ gives $\alpha_k = \alpha_{k'} = 1/2$ while $\gamma_{\mathrm{UB}_\varepsilon}^{(k')}$
  strictly exceeds the literal bound (`exists_gammaUBEpsilon_gt_literal_rhs`). The repaired form
  using $\alpha_{k - k'}$ and an additive $\delta > 0$ margin holds in
  `eventually_gammaUBEpsilon_le_with_diffRate`. See `Papers/arxiv_2011_11500/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter Topology
open scoped Papers.arxiv_2011_11500

/-! ### 1. Combinatorial Shell Counts -/

/-- Exact cardinality of the fixed-intersection overlap shell `fixedOverlapShell x F`
(`appendix/postponed_proofs_reloaded.tex`, lines 12--16): for $F \subseteq x$ with $|F| = k'$,
$|\mathcal{S}_{k'}^F(\mathbf{x})| = Q(k') = \binom{p - k}{k - k'}$. -/
theorem card_fixedOverlapShell {p k k' : ℕ} {x : Solution p k} {F : Finset (Fin p)}
    (hFx : F ⊆ x.nodes) (hFcard : F.card = k') :
    (fixedOverlapShell x F).card = shellCountFixed p k k' := by
  have hbij : (fixedOverlapShell x F).card =
      ((Finset.univ \ x.nodes).powersetCard (k - k')).card := by
    refine Finset.card_bij (fun xHat _ ↦ xHat.nodes \ F) ?_ ?_ ?_
    · intro xHat hxHat
      have hinter : x.nodes ∩ xHat.nodes = F := mem_fixedOverlapShell_iff.mp hxHat
      have hsub_compl : xHat.nodes \ F ⊆ Finset.univ \ x.nodes := by
        intro a ha
        rcases Finset.mem_sdiff.mp ha with ⟨ha_xHat, ha_notF⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun ha_x ↦ ha_notF ?_⟩
        rw [← hinter]
        exact Finset.mem_inter.mpr ⟨ha_x, ha_xHat⟩
      have hFxHat : F ⊆ xHat.nodes := hinter ▸ Finset.inter_subset_right
      have hcard : (xHat.nodes \ F).card = k - k' := by
        rw [Finset.card_sdiff_of_subset hFxHat, xHat.card_nodes, hFcard]
      exact Finset.mem_powersetCard.mpr ⟨hsub_compl, hcard⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hFx₁ : F ⊆ x₁.nodes := (mem_fixedOverlapShell_iff.mp hx₁) ▸ Finset.inter_subset_right
      have hFx₂ : F ⊆ x₂.nodes := (mem_fixedOverlapShell_iff.mp hx₂) ▸ Finset.inter_subset_right
      apply Solution.ext
      rw [← Finset.sdiff_union_of_subset hFx₁, ← Finset.sdiff_union_of_subset hFx₂, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj_x : Disjoint T x.nodes :=
        Finset.disjoint_left.mpr fun a haT ha_x ↦ (Finset.mem_sdiff.mp (hTsub haT)).2 ha_x
      have hdisj_FT : Disjoint F T := (hdisj_x.symm).mono_left hFx
      have hk'k : k' ≤ k := by rw [← hFcard, ← x.card_nodes]; exact Finset.card_le_card hFx
      have hFT_card : (F ∪ T).card = k := by
        rw [Finset.card_union_of_disjoint hdisj_FT, hFcard, hTcard]
        omega
      let xHat := Solution.mkOfCard (F ∪ T) hFT_card
      refine ⟨xHat, mem_fixedOverlapShell_iff.mpr ?_, ?_⟩
      · have hinter : x.nodes ∩ (F ∪ T) = F := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha_x, ha_F | ha_T⟩
            · exact ha_F
            · exact absurd ha_x (Finset.disjoint_left.mp hdisj_x ha_T)
          · intro ha_F
            exact ⟨hFx ha_F, Or.inl ha_F⟩
        simpa [xHat] using hinter
      · simpa [xHat] using Finset.union_sdiff_cancel_left hdisj_FT
  have hcompl : (Finset.univ \ x.nodes).card = p - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ x.nodes), Finset.card_univ,
      Fintype.card_fin, x.card_nodes]
  rw [hbij, Finset.card_powersetCard, hcompl, shellCountFixed_def]

/-- Exact cardinality of the overlap shell `overlapShell x m`
(`appendix/postponed_proofs_reloaded.tex`, line 13, line 17): for $m \le k$,
$|\mathcal{S}_m(\mathbf{x})| = M(m) = \binom{k}{m} \binom{p - k}{k - m}$. -/
theorem card_overlapShell {p k m : ℕ} (x : Solution p k) (hm : m ≤ k) :
    (overlapShell x m).card = shellCountTotal p k m := by
  have hbij : (overlapShell x m).card =
      ((x.nodes.powersetCard m) ×ˢ ((Finset.univ \ x.nodes).powersetCard (k - m))).card := by
    refine Finset.card_bij (fun xHat _ ↦ (x.nodes ∩ xHat.nodes, xHat.nodes \ x.nodes)) ?_ ?_ ?_
    · intro xHat hxHat
      have hov : (x.nodes ∩ xHat.nodes).card = m := by
        rw [← solutionOverlap_def]
        exact mem_overlapShell_iff.mp hxHat
      have hcard_sdiff : (xHat.nodes \ x.nodes).card = k - m := by
        have hadd := Finset.card_sdiff_add_card_inter xHat.nodes x.nodes
        rw [xHat.card_nodes, Finset.inter_comm, hov] at hadd
        omega
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hov⟩
      · exact Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, hcard_sdiff⟩
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq
      apply Solution.ext
      rw [← Finset.sdiff_union_inter x₁.nodes x.nodes,
        ← Finset.sdiff_union_inter x₂.nodes x.nodes, Finset.inter_comm x₁.nodes x.nodes,
        Finset.inter_comm x₂.nodes x.nodes, heq.1, heq.2]
    · rintro ⟨F, T⟩ hFT
      rcases Finset.mem_product.mp hFT with ⟨hF, hT⟩
      rcases Finset.mem_powersetCard.mp hF with ⟨hFx, hFcard⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj_x : Disjoint T x.nodes :=
        Finset.disjoint_left.mpr fun a haT ha_x ↦ (Finset.mem_sdiff.mp (hTsub haT)).2 ha_x
      have hdisj_FT : Disjoint F T := (hdisj_x.symm).mono_left hFx
      have hFT_card : (F ∪ T).card = k := by
        rw [Finset.card_union_of_disjoint hdisj_FT, hFcard, hTcard]
        omega
      let xHat := Solution.mkOfCard (F ∪ T) hFT_card
      have hinter : x.nodes ∩ xHat.nodes = F := by
        ext a
        simp only [xHat, Solution.nodes_mkOfCard, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨ha_x, ha_F | ha_T⟩
          · exact ha_F
          · exact absurd ha_x (Finset.disjoint_left.mp hdisj_x ha_T)
        · intro ha_F
          exact ⟨hFx ha_F, Or.inl ha_F⟩
      have hsdiff : xHat.nodes \ x.nodes = T := by
        ext a
        simp only [xHat, Solution.nodes_mkOfCard, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨ha_F | ha_T, ha_notx⟩
          · exact absurd (hFx ha_F) ha_notx
          · exact ha_T
        · intro ha_T
          exact ⟨Or.inr ha_T, fun ha_x ↦ Finset.disjoint_left.mp hdisj_x ha_T ha_x⟩
      refine ⟨xHat, mem_overlapShell_iff.mpr ?_, Prod.ext hinter hsdiff⟩
      rw [solutionOverlap_def, hinter, hFcard]
  have hcompl : (Finset.univ \ x.nodes).card = p - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ x.nodes), Finset.card_univ,
      Fintype.card_fin, x.card_nodes]
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    x.card_nodes, hcompl, shellCountTotal_def]

/-- Nonemptiness criterion for `fixedOverlapShell x F`
(`appendix/postponed_proofs_reloaded.tex`, line 12): when $F \subseteq x$ has $|F| = k'$,
$\mathcal{S}_{k'}^F(\mathbf{x})$ is nonempty if and only if $k - k' \le p - k$. -/
theorem nonempty_fixedOverlapShell_iff {p k k' : ℕ} {x : Solution p k} {F : Finset (Fin p)}
    (hFx : F ⊆ x.nodes) (hFcard : F.card = k') :
    (fixedOverlapShell x F).Nonempty ↔ k - k' ≤ p - k := by
  rw [← Finset.card_pos, card_fixedOverlapShell hFx hFcard, shellCountFixed_def,
    Nat.pos_iff_ne_zero, ne_eq, Nat.choose_eq_zero_iff, not_lt]

/-! ### 2. Binomial Logarithm and Secant-Slope Lemmas -/

/-- Two-sided logarithmic bounds for binomial coefficients (Lemma 12):
$a(\log b - \log a) \le \log\binom{b}{a} \le a(1 + \log b - \log a)$ for $1 \le a \le b$. -/
theorem log_choose_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) * (Real.log b - Real.log a) ≤ Real.log (Nat.choose b a) ∧
      Real.log (Nat.choose b a) ≤ (a : ℝ) * (1 + Real.log b - Real.log a) :=
  ⟨Finset.log_choose_ge_mul_log_div ha hab, Finset.log_choose_le_mul_one_add_log_div ha hab⟩

/-- Degenerate $a = 0$ case of Lemma 12. -/
theorem log_choose_bounds_zero (b : ℕ) :
    (0 : ℝ) * (Real.log b - Real.log 0) ≤ Real.log (Nat.choose b 0) ∧
      Real.log (Nat.choose b 0) ≤ (0 : ℝ) * (1 + Real.log b - Real.log 0) := by
  simp

/-- Secant-slope inequality for hyperedge differences (Lemma 13):
$\frac{k - k'}{D(k')} \le \frac{k}{\binom{k}{d}}$ for $1 \le d \le k$ and $k' < k$. -/
theorem edge_diff_secant_le {k d k' : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) :
    ((k - k' : ℕ) : ℝ) / (edgeDiffCount k d k' : ℝ) ≤ (k : ℝ) / (Nat.choose k d : ℝ) := by
  rw [edgeDiffCount_def]
  exact Finset.sub_choose_div_ge_div hd hdk hk'

/-! ### 3. Threshold Separation -/

private lemma edgeDiffCount_pos {k d k' : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) :
    0 < edgeDiffCount k d k' := by
  rw [edgeDiffCount_def]
  refine Nat.sub_pos_of_lt ?_
  by_cases hdk' : d ≤ k'
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have he_pos : 0 < Nat.choose k' e := Nat.choose_pos (by omega)
    have hsucc := Nat.choose_le_choose (e + 1) hk'
    rw [Nat.choose_succ_succ] at hsucc
    change Nat.choose k' e + Nat.choose k' (e + 1) ≤ Nat.choose k (e + 1) at hsucc
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.choose_pos hdk

/-- Existence of a separating threshold $t$ between the two Gaussian concentration thresholds
$t_{\Delta'}$ and $D(k')\beta - t_{\Delta''}$ whenever
$\gamma > \gamma_{\mathrm{UB}_\varepsilon}^{(k')}$ (Lemma 15). -/
theorem exists_threshold_between_deltas {p k d k' : ℕ} {ε γ : ℝ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k) (hk' : k' < k) (hε : 0 < ε)
    (hγ : gammaUBEpsilon p k d k' ε < γ) :
    let Δ' : ℝ := (edgeDiffCount k d k' : ℝ) * (logRatio p (shellCountTotal p k k') + ε)
    let Δ'' : ℝ := (edgeDiffCount k d k' : ℝ) * (logRatio p (Nat.choose k k') + ε)
    ∃ t : ℝ, Real.sqrt (2 * Δ' * Real.log p) < t ∧
      t < (edgeDiffCount k d k' : ℝ) * biasOfSNR p k d γ - Real.sqrt (2 * Δ'' * Real.log p) := by
  intro Δ' Δ''
  refine exists_between ?_
  have hD_pos : (0 : ℝ) < edgeDiffCount k d k' :=
    Nat.cast_pos.mpr (edgeDiffCount_pos hd hdk hk')
  have hK_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hd hdk)
  have hC_pos : (0 : ℝ) < Nat.choose k d := Nat.cast_pos.mpr (Nat.choose_pos hdk)
  have hL_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog_nonneg : ∀ n : ℕ, 0 ≤ logRatio p (n : ℝ) := by
    intro n
    rw [logRatio_def]
    refine div_nonneg ?_ hL_pos.le
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have ha_nonneg : 0 ≤ logRatio p (shellCountTotal p k k') + ε :=
    add_nonneg (hlog_nonneg _) hε.le
  have hb_nonneg : 0 ≤ logRatio p (Nat.choose k k') + ε :=
    add_nonneg (hlog_nonneg _) hε.le
  have hsqrt1 : Real.sqrt (2 * Δ' * Real.log p) =
      Real.sqrt (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) *
        Real.sqrt (logRatio p (shellCountTotal p k k') + ε) := by
    have hmul : 2 * Δ' * Real.log p =
        (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) *
          (logRatio p (shellCountTotal p k k') + ε) := by
      dsimp [Δ']
      ring
    rw [hmul, Real.sqrt_mul (by positivity)]
  have hsqrt2 : Real.sqrt (2 * Δ'' * Real.log p) =
      Real.sqrt (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) *
        Real.sqrt (logRatio p (Nat.choose k k') + ε) := by
    have hmul : 2 * Δ'' * Real.log p =
        (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) *
          (logRatio p (Nat.choose k k') + ε) := by
      dsimp [Δ'']
      ring
    rw [hmul, Real.sqrt_mul (by positivity)]
  have hsum : Real.sqrt (2 * Δ' * Real.log p) + Real.sqrt (2 * Δ'' * Real.log p) =
      Real.sqrt (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) * ubEpsilonTerm p k k' ε := by
    rw [hsqrt1, hsqrt2, ubEpsilonTerm_def, mul_add]
  have hfac : (edgeDiffCount k d k' : ℝ) *
      Real.sqrt ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ)) *
      Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) =
      Real.sqrt (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hmul_eq : ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ)) *
        ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) =
        (2 * Real.log p) / (edgeDiffCount k d k' : ℝ) := by
      field_simp
    rw [hmul_eq]
    calc
      (edgeDiffCount k d k' : ℝ) * Real.sqrt ((2 * Real.log p) / (edgeDiffCount k d k' : ℝ))
          = Real.sqrt ((edgeDiffCount k d k' : ℝ) ^ 2) *
              Real.sqrt ((2 * Real.log p) / (edgeDiffCount k d k' : ℝ)) := by
            rw [Real.sqrt_sq hD_pos.le]
      _ = Real.sqrt (((edgeDiffCount k d k' : ℝ) ^ 2) *
            ((2 * Real.log p) / (edgeDiffCount k d k' : ℝ))) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) := by
          congr 1
          field_simp
  have hscale_pos :
      0 < (edgeDiffCount k d k' : ℝ) *
        Real.sqrt ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ)) := by
    positivity
  have hlt : Real.sqrt (2 * Δ' * Real.log p) + Real.sqrt (2 * Δ'' * Real.log p) <
      (edgeDiffCount k d k' : ℝ) * biasOfSNR p k d γ := by
    rw [hsum, biasOfSNR_def]
    calc
      Real.sqrt (2 * (edgeDiffCount k d k' : ℝ) * Real.log p) * ubEpsilonTerm p k k' ε
          = (edgeDiffCount k d k' : ℝ) *
              Real.sqrt ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ)) *
              gammaUBEpsilon p k d k' ε := by
            rw [gammaUBEpsilon_def, ← mul_assoc, hfac]
      _ < (edgeDiffCount k d k' : ℝ) *
            Real.sqrt ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ)) * γ :=
          mul_lt_mul_of_pos_left hγ hscale_pos
      _ = (edgeDiffCount k d k' : ℝ) *
            (γ * Real.sqrt ((2 * (k : ℝ) * Real.log p) / (Nat.choose k d : ℝ))) := by ring
  linarith

/-! ### 4. SNR Constant Bounds and Erratum on Lemma 16 -/

private lemma hasRate_sqrt_nat : HasRate (fun p ↦ Nat.sqrt p) (1 / 2) := by
  have hlim : Tendsto (fun p : ℕ ↦ logRatio p (Nat.sqrt p : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hbound : ∀ᶠ p : ℕ in atTop,
        (Real.log (Real.sqrt p / 2)) / Real.log p ≤ logRatio p (Nat.sqrt p : ℝ) ∧
          logRatio p (Nat.sqrt p : ℝ) ≤ Real.log (Real.sqrt p) / Real.log p := by
      filter_upwards [eventually_ge_atTop 4] with p hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hsq_pos : 2 ≤ Nat.sqrt p := by
        rw [Nat.le_sqrt]
        omega
      have hle_sqrt : (Nat.sqrt p : ℝ) ≤ Real.sqrt p := by
        rw [Real.le_sqrt' (by positivity)]
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le p : Nat.sqrt p ^ 2 ≤ p)
      have hge_half : Real.sqrt p / 2 ≤ (Nat.sqrt p : ℝ) := by
        have hlt : Real.sqrt p < (Nat.sqrt p : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity)]
          have h1 : p < (Nat.sqrt p + 1) ^ 2 := by
            simpa [sq] using Nat.lt_succ_sqrt p
          exact_mod_cast h1
        have h1 : (1 : ℝ) ≤ Nat.sqrt p := by exact_mod_cast (by omega : 1 ≤ Nat.sqrt p)
        linarith
      rw [logRatio_def]
      refine ⟨div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hge_half) hlog_pos.le,
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle_sqrt) hlog_pos.le⟩
    have hupper : Tendsto (fun p : ℕ ↦ Real.log (Real.sqrt p) / Real.log p) atTop (𝓝 (1 / 2)) := by
      have hev : ∀ᶠ p : ℕ in atTop,
          Real.log (Real.sqrt p) / Real.log p = (1 / 2 : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with p hp
        have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
        field_simp [hlog_ne]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hlower :
        Tendsto (fun p : ℕ ↦ Real.log (Real.sqrt p / 2) / Real.log p) atTop (𝓝 (1 / 2)) := by
      have hev : ∀ᶠ p : ℕ in atTop,
          Real.log (Real.sqrt p / 2) / Real.log p =
            (1 / 2 : ℝ) - Real.log 2 / Real.log p := by
        filter_upwards [eventually_ge_atTop 2] with p hp
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have hlog_ne : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
        rw [Real.log_div (Real.sqrt_pos.mpr hp_pos).ne' two_ne_zero, Real.sqrt_eq_rpow,
          Real.log_rpow hp_pos]
        field_simp [hlog_ne]
      have hlim_sub : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) - Real.log 2 / Real.log p) atTop
          (𝓝 ((1 / 2 : ℝ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      rw [sub_zero] at hlim_sub
      exact hlim_sub.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  rwa [hasRate_def]

private lemma hasRate_sqrt_nat_sub_one : HasRate (fun p ↦ Nat.sqrt p - 1) (1 / 2) := by
  have h1 := hasRate_sqrt_nat
  rw [hasRate_def] at h1 ⊢
  have hbound : ∀ᶠ p : ℕ in atTop,
      Real.log ((Nat.sqrt p : ℝ) / 2) / Real.log p ≤ logRatio p ((Nat.sqrt p - 1 : ℕ) : ℝ) ∧
        logRatio p ((Nat.sqrt p - 1 : ℕ) : ℝ) ≤ logRatio p (Nat.sqrt p : ℝ) := by
    filter_upwards [eventually_ge_atTop 4] with p hp
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hsq2 : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
    have hge_half : (Nat.sqrt p : ℝ) / 2 ≤ ((Nat.sqrt p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.sqrt p), Nat.cast_one]
      have h2 : (2 : ℝ) ≤ Nat.sqrt p := by exact_mod_cast hsq2
      linarith
    have hle_self : ((Nat.sqrt p - 1 : ℕ) : ℝ) ≤ (Nat.sqrt p : ℝ) := by
      exact_mod_cast Nat.sub_le (Nat.sqrt p) 1
    have hsub_pos : (0 : ℝ) < ((Nat.sqrt p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ Nat.sqrt p - 1 := by omega
      exact_mod_cast this
    rw [logRatio_def, logRatio_def]
    refine ⟨div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hge_half) hlog_pos.le,
      div_le_div_of_nonneg_right (Real.log_le_log hsub_pos hle_self) hlog_pos.le⟩
  have hlower :
      Tendsto (fun p : ℕ ↦ Real.log ((Nat.sqrt p : ℝ) / 2) / Real.log p) atTop (𝓝 (1 / 2)) := by
    have hev : ∀ᶠ p : ℕ in atTop,
        Real.log ((Nat.sqrt p : ℝ) / 2) / Real.log p =
          logRatio p (Nat.sqrt p : ℝ) - Real.log 2 / Real.log p := by
      filter_upwards [eventually_ge_atTop 4] with p hp
      have hsq2 : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
      have hsq_pos : (0 : ℝ) < Nat.sqrt p := by exact_mod_cast (by omega : 0 < Nat.sqrt p)
      rw [logRatio_def, Real.log_div hsq_pos.ne' two_ne_zero, sub_div]
    have hsub : Tendsto (fun p : ℕ ↦ logRatio p (Nat.sqrt p : ℝ) - Real.log 2 / Real.log p) atTop
        (𝓝 (1 / 2 - 0)) :=
      h1.sub (tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [sub_zero] at hsub
    exact hsub.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower h1
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Counterexample refuting the literal $\alpha_{k'}$ subscript in
Lemma 16 (Eq. (32) and Eq. (33)):
for $d_p = 1$, $k_p = \lfloor \sqrt{p} \rfloor$, $k'_p = \lfloor \sqrt{p} \rfloor - 1$, and
$\varepsilon = 1/100$, both $\alpha_k = \alpha_{k'} = 1/2$ and the secant factor equals $1$, yet
$\gamma_{\mathrm{UB}_\varepsilon}^{(k')}$ strictly exceeds the literal bound for all large $p$. -/
theorem exists_gammaUBEpsilon_gt_literal_rhs :
    ∃ (k d k' : ℕ → ℕ) (αk αk' ε : ℝ),
      0 < ε ∧ HasRate k αk ∧ HasRate k' αk' ∧
        (∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ k' p < k p ∧ 1 < k p) ∧
        ∀ᶠ p in atTop,
          (Real.sqrt (1 + αk - 2 * αk' + ε) + Real.sqrt (αk - αk' + ε)) *
              Real.sqrt (((k p - k' p : ℕ) : ℝ) * (Nat.choose (k p) (d p) : ℝ) /
                ((edgeDiffCount (k p) (d p) (k' p) : ℝ) * (k p : ℝ))) <
            gammaUBEpsilon p (k p) (d p) (k' p) ε ∧
          Real.sqrt (1 + αk - 2 * αk' + ε) + Real.sqrt (αk - αk' + ε) <
            gammaUBEpsilon p (k p) (d p) (k' p) ε := by
  refine ⟨fun p ↦ Nat.sqrt p, fun _ ↦ 1, fun p ↦ Nat.sqrt p - 1,
    1 / 2, 1 / 2, 1 / 100, by norm_num, hasRate_sqrt_nat, hasRate_sqrt_nat_sub_one, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 4] with p hp
    have hsq : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
    have hsq_sq : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    have hsq_le : Nat.sqrt p ≤ p := by nlinarith
    exact ⟨le_rfl, by omega, hsq_le, by omega, by omega⟩
  · have hM_lim : Tendsto (fun p : ℕ ↦
        logRatio p (shellCountTotal p (Nat.sqrt p) (Nat.sqrt p - 1) : ℝ)) atTop (𝓝 (3 / 2)) := by
      have hev : ∀ᶠ p : ℕ in atTop,
          logRatio p (shellCountTotal p (Nat.sqrt p) (Nat.sqrt p - 1) : ℝ) =
            logRatio p (Nat.sqrt p : ℝ) + logRatio p ((p - Nat.sqrt p : ℕ) : ℝ) := by
        filter_upwards [eventually_ge_atTop 4] with p hp
        have hsq2 : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
        have h1 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
        have hsq_le : Nat.sqrt p ≤ p := by nlinarith
        have hsub_pos : 0 < p - Nat.sqrt p := by
          have h2 : 2 * Nat.sqrt p ≤ p := by nlinarith
          omega
        rw [shellCountTotal_def, show Nat.sqrt p - (Nat.sqrt p - 1) = 1 by omega,
          Nat.choose_one_right, show Nat.sqrt p - 1 = Nat.sqrt p - 1 from rfl]
        have hchoose_symm : Nat.choose (Nat.sqrt p) (Nat.sqrt p - 1) = Nat.sqrt p := by
          rw [← Nat.choose_symm (by omega : Nat.sqrt p - 1 ≤ Nat.sqrt p),
            show Nat.sqrt p - (Nat.sqrt p - 1) = 1 by omega, Nat.choose_one_right]
        rw [hchoose_symm, Nat.cast_mul, logRatio_def, logRatio_def, logRatio_def,
          Real.log_mul (by exact_mod_cast (by omega : Nat.sqrt p ≠ 0))
            (by exact_mod_cast (by omega : p - Nat.sqrt p ≠ 0)), add_div]
      have h_pk : Tendsto (fun p : ℕ ↦ logRatio p ((p - Nat.sqrt p : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hbound : ∀ᶠ p : ℕ in atTop,
            Real.log ((p : ℝ) / 2) / Real.log p ≤ logRatio p ((p - Nat.sqrt p : ℕ) : ℝ) ∧
              logRatio p ((p - Nat.sqrt p : ℕ) : ℝ) ≤ 1 := by
          filter_upwards [eventually_ge_atTop 4] with p hp
          have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
          have hsq_le : (Nat.sqrt p : ℝ) ≤ (p : ℝ) / 2 := by
            have h2sq : 2 * Nat.sqrt p ≤ p := by
              have h1 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
              have h2 : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
              nlinarith
            have h2sq_real : (2 : ℝ) * (Nat.sqrt p : ℝ) ≤ p := by exact_mod_cast h2sq
            linarith
          have hsub_ge : (p : ℝ) / 2 ≤ ((p - Nat.sqrt p : ℕ) : ℝ) := by
            have hle : Nat.sqrt p ≤ p := by
              have : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
              nlinarith
            rw [Nat.cast_sub hle]
            linarith
          have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hp
          have hsub_le : ((p - Nat.sqrt p : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p _
          have hsub_pos : (0 : ℝ) < ((p - Nat.sqrt p : ℕ) : ℝ) := by linarith
          rw [logRatio_def]
          refine ⟨div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hsub_ge) hlog_pos.le,
            (div_le_one hlog_pos).mpr (Real.log_le_log hsub_pos hsub_le)⟩
        have hlow : Tendsto (fun p : ℕ ↦ Real.log ((p : ℝ) / 2) / Real.log p) atTop (𝓝 1) := by
          have hev2 : ∀ᶠ p : ℕ in atTop,
              Real.log ((p : ℝ) / 2) / Real.log p = 1 - Real.log 2 / Real.log p := by
            filter_upwards [eventually_ge_atTop 4] with p hp
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
            have hlog_ne : Real.log p ≠ 0 :=
              (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
            rw [Real.log_div hp_pos.ne' two_ne_zero, sub_div, div_self hlog_ne]
          have hsub : Tendsto (fun p : ℕ ↦ 1 - Real.log 2 / Real.log p) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
          rw [sub_zero] at hsub
          exact hsub.congr' (hev2.mono fun _ h ↦ h.symm)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
          (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
      have hsum : Tendsto (fun p : ℕ ↦
          logRatio p (Nat.sqrt p : ℝ) + logRatio p ((p - Nat.sqrt p : ℕ) : ℝ)) atTop
          (𝓝 (1 / 2 + 1)) := (hasRate_def _ _ |>.mp hasRate_sqrt_nat).add h_pk
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hsum
      exact hsum.congr' (hev.mono fun _ h ↦ h.symm)
    have hC_lim : Tendsto (fun p : ℕ ↦
        logRatio p (Nat.choose (Nat.sqrt p) (Nat.sqrt p - 1) : ℝ)) atTop (𝓝 (1 / 2)) := by
      have hev : ∀ᶠ p : ℕ in atTop,
          logRatio p (Nat.choose (Nat.sqrt p) (Nat.sqrt p - 1) : ℝ) =
            logRatio p (Nat.sqrt p : ℝ) := by
        filter_upwards [eventually_ge_atTop 4] with p hp
        have hsq2 : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
        rw [← Nat.choose_symm (by omega : Nat.sqrt p - 1 ≤ Nat.sqrt p),
          show Nat.sqrt p - (Nat.sqrt p - 1) = 1 by omega, Nat.choose_one_right]
      exact (hasRate_def _ _ |>.mp hasRate_sqrt_nat).congr' (hev.mono fun _ h ↦ h.symm)
    have hgamma_lim : Tendsto (fun p : ℕ ↦
        gammaUBEpsilon p (Nat.sqrt p) 1 (Nat.sqrt p - 1) (1 / 100)) atTop
        (𝓝 (Real.sqrt (3 / 2 + 1 / 100) + Real.sqrt (1 / 2 + 1 / 100))) := by
      have hev : ∀ᶠ p : ℕ in atTop,
          gammaUBEpsilon p (Nat.sqrt p) 1 (Nat.sqrt p - 1) (1 / 100) =
            ubEpsilonTerm p (Nat.sqrt p) (Nat.sqrt p - 1) (1 / 100) := by
        filter_upwards [eventually_ge_atTop 4] with p hp
        have hsq2 : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
        have hD : edgeDiffCount (Nat.sqrt p) 1 (Nat.sqrt p - 1) = 1 := by
          rw [edgeDiffCount_def, Nat.choose_one_right, Nat.choose_one_right]
          omega
        rw [gammaUBEpsilon_def, hD, Nat.choose_one_right, Nat.cast_one, mul_one,
          div_self (by exact_mod_cast (by omega : Nat.sqrt p ≠ 0)), Real.sqrt_one, one_mul]
      have h_ub_lim : Tendsto (fun p : ℕ ↦
          ubEpsilonTerm p (Nat.sqrt p) (Nat.sqrt p - 1) (1 / 100)) atTop
          (𝓝 (Real.sqrt (3 / 2 + 1 / 100) + Real.sqrt (1 / 2 + 1 / 100))) := by
        simp_rw [ubEpsilonTerm_def]
        exact (hM_lim.add_const _).sqrt.add ((hC_lim.add_const _).sqrt)
      exact h_ub_lim.congr' (hev.mono fun _ h ↦ h.symm)
    have hgap : Real.sqrt (1 + 1 / 2 - 2 * (1 / 2) + 1 / 100) +
          Real.sqrt (1 / 2 - 1 / 2 + 1 / 100) <
        Real.sqrt (3 / 2 + 1 / 100) + Real.sqrt (1 / 2 + 1 / 100) := by
      have h1 : Real.sqrt (1 + 1 / 2 - 2 * (1 / 2) + 1 / 100) = Real.sqrt (51 / 100) := by
        norm_num
      have h2 : Real.sqrt (1 / 2 - 1 / 2 + 1 / 100) = Real.sqrt (1 / 100) := by norm_num
      have hlt1 : Real.sqrt (51 / 100) < Real.sqrt (3 / 2 + 1 / 100) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hlt2 : Real.sqrt (1 / 100) < Real.sqrt (1 / 2 + 1 / 100) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    filter_upwards [eventually_ge_atTop 4,
      hgamma_lim.eventually (lt_mem_nhds hgap)] with p hp hgt
    have hsq2 : 2 ≤ Nat.sqrt p := by rw [Nat.le_sqrt]; omega
    have hD : edgeDiffCount (Nat.sqrt p) 1 (Nat.sqrt p - 1) = 1 := by
      rw [edgeDiffCount_def, Nat.choose_one_right, Nat.choose_one_right]
      omega
    have hfac1 : Real.sqrt (((Nat.sqrt p - (Nat.sqrt p - 1) : ℕ) : ℝ) *
        (Nat.choose (Nat.sqrt p) 1 : ℝ) /
        ((edgeDiffCount (Nat.sqrt p) 1 (Nat.sqrt p - 1) : ℝ) * (Nat.sqrt p : ℝ))) = 1 := by
      rw [hD, show Nat.sqrt p - (Nat.sqrt p - 1) = 1 by omega, Nat.choose_one_right,
        Nat.cast_one, one_mul,
        div_self (by exact_mod_cast (by omega : Nat.sqrt p ≠ 0)), Real.sqrt_one]
    rw [hfac1, mul_one]
    exact ⟨hgt, hgt⟩

/-- Finite-$p$ secant-scaled upper bound for `gammaUBEpsilon` (Lemma 16,
Eq. (32), repaired with `logRatio p (k - k')`):
valid for all `2 ≤ p`, `1 ≤ d ≤ k ≤ p`, `k' < k`, `k - k' ≤ p - k`, `0 < ε`. -/
theorem gammaUBEpsilon_le_secant {p k d k' : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hkp : k ≤ p) (hk' : k' < k) (hpk : k - k' ≤ p - k) {ε : ℝ} (hε : 0 < ε) :
    gammaUBEpsilon p k d k' ε ≤
      (Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
            2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
          Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
            logRatio p ((k - k' : ℕ) : ℝ) + ε)) *
        Real.sqrt (((k - k' : ℕ) : ℝ) * (Nat.choose k d : ℝ) /
          ((edgeDiffCount k d k' : ℝ) * (k : ℝ))) := by
  have hlog_p : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hD_pos : (0 : ℝ) < edgeDiffCount k d k' := by
    exact_mod_cast edgeDiffCount_pos hd hdk hk'
  have hC_pos : (0 : ℝ) < Nat.choose k d := by exact_mod_cast Nat.choose_pos hdk
  have hsub_ge : 1 ≤ k - k' := Nat.sub_pos_of_lt hk'
  have hsub_le_k : k - k' ≤ k := Nat.sub_le k k'
  have hsub_pos : (0 : ℝ) < (k - k' : ℕ) := by exact_mod_cast hsub_ge
  have hlog_kk' : logRatio p (Nat.choose k k' : ℝ) ≤
      ((k - k' : ℕ) : ℝ) * (1 / Real.log p + logRatio p (k : ℝ) -
        logRatio p ((k - k' : ℕ) : ℝ)) := by
    rw [← Nat.choose_symm hk'.le]
    have hlog := (log_choose_bounds hsub_ge hsub_le_k).2
    rw [logRatio_def, logRatio_def, logRatio_def]
    calc
      Real.log (Nat.choose k (k - k') : ℝ) / Real.log p
          ≤ (((k - k' : ℕ) : ℝ) * (1 + Real.log k - Real.log ((k - k' : ℕ) : ℝ))) /
              Real.log p := div_le_div_of_nonneg_right hlog hlog_p.le
      _ = ((k - k' : ℕ) : ℝ) *
            (1 / Real.log p + Real.log k / Real.log p -
              Real.log ((k - k' : ℕ) : ℝ) / Real.log p) := by ring
  have hlog_M : logRatio p (shellCountTotal p k k' : ℝ) ≤
      ((k - k' : ℕ) : ℝ) * (2 / Real.log p + 1 + logRatio p (k : ℝ) -
        2 * logRatio p ((k - k' : ℕ) : ℝ)) := by
    have hlog1 := (log_choose_bounds hsub_ge hsub_le_k).2
    have hlog2 := (log_choose_bounds hsub_ge hpk).2
    have hchoose1 : (0 : ℝ) < Nat.choose k k' := Nat.cast_pos.mpr (Nat.choose_pos hk'.le)
    have hchoose2 : (0 : ℝ) < Nat.choose (p - k) (k - k') :=
      Nat.cast_pos.mpr (Nat.choose_pos hpk)
    have hpk_pos : (0 : ℝ) < (p - k : ℕ) := by exact_mod_cast (lt_of_lt_of_le hsub_ge hpk)
    have hpk_le : ((p - k : ℕ) : ℝ) ≤ p := by
      rw [Nat.cast_sub hkp]
      linarith
    have hlog_pk : Real.log ((p - k : ℕ) : ℝ) ≤ Real.log p :=
      Real.log_le_log hpk_pos hpk_le
    rw [shellCountTotal_def, Nat.cast_mul, logRatio_def,
      Real.log_mul hchoose1.ne' hchoose2.ne', ← Nat.choose_symm hk'.le]
    rw [logRatio_def, logRatio_def]
    calc
      (Real.log (Nat.choose k (k - k') : ℝ) + Real.log (Nat.choose (p - k) (k - k') : ℝ)) /
            Real.log p
          ≤ (((k - k' : ℕ) : ℝ) * (1 + Real.log k - Real.log ((k - k' : ℕ) : ℝ)) +
              ((k - k' : ℕ) : ℝ) * (1 + Real.log (p - k : ℕ) -
                Real.log ((k - k' : ℕ) : ℝ))) / Real.log p :=
            div_le_div_of_nonneg_right (add_le_add hlog1 hlog2) hlog_p.le
      _ ≤ (((k - k' : ℕ) : ℝ) * (1 + Real.log k - Real.log ((k - k' : ℕ) : ℝ)) +
              ((k - k' : ℕ) : ℝ) * (1 + Real.log p -
                Real.log ((k - k' : ℕ) : ℝ))) / Real.log p := by
            refine div_le_div_of_nonneg_right
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hsub_pos.le))
              hlog_p.le
      _ = ((k - k' : ℕ) : ℝ) *
            (2 / Real.log p + 1 + Real.log k / Real.log p -
              2 * (Real.log ((k - k' : ℕ) : ℝ) / Real.log p)) := by
            have hne : Real.log p ≠ 0 := hlog_p.ne'
            field_simp [hne]
            ring
  have heps : ε ≤ ((k - k' : ℕ) : ℝ) * ε := by
    have h1 : (1 : ℝ) ≤ (k - k' : ℕ) := by exact_mod_cast hsub_ge
    nlinarith
  have hsq1 : Real.sqrt (logRatio p (shellCountTotal p k k') + ε) ≤
      Real.sqrt ((k - k' : ℕ) : ℝ) *
        Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
          2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) := by
    rw [← Real.sqrt_mul hsub_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have h1 := add_le_add hlog_M heps
    linarith
  have hsq2 : Real.sqrt (logRatio p (Nat.choose k k') + ε) ≤
      Real.sqrt ((k - k' : ℕ) : ℝ) *
        Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
          logRatio p ((k - k' : ℕ) : ℝ) + ε) := by
    rw [← Real.sqrt_mul hsub_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have h1 := add_le_add hlog_kk' heps
    linarith
  have hscale : Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) *
      Real.sqrt ((k - k' : ℕ) : ℝ) =
      Real.sqrt (((k - k' : ℕ) : ℝ) * (Nat.choose k d : ℝ) /
        ((edgeDiffCount k d k' : ℝ) * (k : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [gammaUBEpsilon_def, ubEpsilonTerm_def]
  calc
    Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) *
        (Real.sqrt (logRatio p (shellCountTotal p k k') + ε) +
          Real.sqrt (logRatio p (Nat.choose k k') + ε))
        ≤ Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) *
            (Real.sqrt ((k - k' : ℕ) : ℝ) *
              (Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
                  2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
                Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
                  logRatio p ((k - k' : ℕ) : ℝ) + ε))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          linarith [hsq1, hsq2]
    _ = (Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
              2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
            Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
              logRatio p ((k - k' : ℕ) : ℝ) + ε)) *
          (Real.sqrt ((Nat.choose k d : ℝ) / ((k : ℝ) * (edgeDiffCount k d k' : ℝ))) *
            Real.sqrt ((k - k' : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hscale]

/-- Finite-$p$ uniform upper bound for `gammaUBEpsilon` (Lemma 16,
Eq. (33), repaired with `logRatio p (k - k')`). -/
theorem gammaUBEpsilon_le_uniform {p k d k' : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hkp : k ≤ p) (hk' : k' < k) (hpk : k - k' ≤ p - k) {ε : ℝ} (hε : 0 < ε) :
    gammaUBEpsilon p k d k' ε ≤
      Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
          2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
        Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
          logRatio p ((k - k' : ℕ) : ℝ) + ε) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hd hdk)
  have hD_pos : (0 : ℝ) < edgeDiffCount k d k' := by
    exact_mod_cast edgeDiffCount_pos hd hdk hk'
  have hC_pos : (0 : ℝ) < Nat.choose k d := by exact_mod_cast Nat.choose_pos hdk
  have hsec := edge_diff_secant_le hd hdk hk'
  have hfac_le : Real.sqrt (((k - k' : ℕ) : ℝ) * (Nat.choose k d : ℝ) /
      ((edgeDiffCount k d k' : ℝ) * (k : ℝ))) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hmul := mul_le_mul_of_nonneg_right hsec (div_nonneg hC_pos.le hk_pos.le)
    have h1 : (((k - k' : ℕ) : ℝ) / (edgeDiffCount k d k' : ℝ)) * ((Nat.choose k d : ℝ) / k) =
        ((k - k' : ℕ) : ℝ) * (Nat.choose k d : ℝ) / ((edgeDiffCount k d k' : ℝ) * (k : ℝ)) := by
      ring
    have h2 : ((k : ℝ) / (Nat.choose k d : ℝ)) * ((Nat.choose k d : ℝ) / k) = 1 := by
      field_simp
    linarith
  have hsum_nonneg : 0 ≤ Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
      2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
      Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
        logRatio p ((k - k' : ℕ) : ℝ) + ε) := by positivity
  calc
    gammaUBEpsilon p k d k' ε
        ≤ (Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
              2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
            Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
              logRatio p ((k - k' : ℕ) : ℝ) + ε)) *
            Real.sqrt (((k - k' : ℕ) : ℝ) * (Nat.choose k d : ℝ) /
              ((edgeDiffCount k d k' : ℝ) * (k : ℝ))) :=
          gammaUBEpsilon_le_secant hp hd hdk hkp hk' hpk hε
    _ ≤ (Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
              2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
            Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
              logRatio p ((k - k' : ℕ) : ℝ) + ε)) * 1 :=
          mul_le_mul_of_nonneg_left hfac_le hsum_nonneg
    _ = _ := mul_one _

/-- Uniform-in-shell finite-$p$ bound: for any shell index `m < k'` (with `k' < k ≤ p` and
`k - m ≤ p - k`), `gammaUBEpsilon p k d m ε` is bounded independently of `m` using
`logRatio p (k - k')`. -/
theorem gammaUBEpsilon_le_uniform_of_lt {p k d k' m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hkp : k ≤ p) (hk'k : k' < k) (hm : m < k') (hpk : k - m ≤ p - k) {ε : ℝ} (hε : 0 < ε) :
    gammaUBEpsilon p k d m ε ≤
      Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) -
          2 * logRatio p ((k - k' : ℕ) : ℝ) + ε) +
        Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) -
          logRatio p ((k - k' : ℕ) : ℝ) + ε) := by
  have hmk : m < k := lt_trans hm hk'k
  have hlog_p : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hmono : logRatio p ((k - k' : ℕ) : ℝ) ≤ logRatio p ((k - m : ℕ) : ℝ) := by
    rw [logRatio_def, logRatio_def]
    refine div_le_div_of_nonneg_right ?_ hlog_p.le
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k - k'))
      (by exact_mod_cast (by omega : k - k' ≤ k - m))
  refine (gammaUBEpsilon_le_uniform hp hd hdk hkp hmk hpk hε).trans ?_
  exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))

/-- Uniform-in-shell finite-$p$ bound for exact recovery (`m < k`): when `k ≤ p` and
`k - m ≤ p - k`, `gammaUBEpsilon p k d m ε` is bounded without evaluating `log 0`. -/
theorem gammaUBEpsilon_le_uniform_of_lt_exact {p k d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hdk : d ≤ k) (hkp : k ≤ p) (hm : m < k) (hpk : k - m ≤ p - k) {ε : ℝ} (hε : 0 < ε) :
    gammaUBEpsilon p k d m ε ≤
      Real.sqrt (1 + 2 / Real.log p + logRatio p (k : ℝ) + ε) +
        Real.sqrt (1 / Real.log p + logRatio p (k : ℝ) + ε) := by
  have hlog_p : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlog_sub : 0 ≤ logRatio p ((k - m : ℕ) : ℝ) := by
    rw [logRatio_def]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k - m))) hlog_p.le
  refine (gammaUBEpsilon_le_uniform hp hd hdk hkp hm hpk hε).trans ?_
  exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))

/-- Repaired asymptotic bound for Lemma 16 in terms of $\alpha_{k - k'}$:
for any $\delta > 0$, eventually in $p$,
$\gamma_{\mathrm{UB}_\varepsilon}^{(k')} \le \sqrt{1 + \alpha_k - 2\alpha_{k-k'} + \varepsilon} +
\sqrt{\alpha_k - \alpha_{k-k'} + \varepsilon} + \delta$. -/
theorem eventually_gammaUBEpsilon_le_with_diffRate {k d k' : ℕ → ℕ} {αk αkSub ε δ : ℝ}
    (hk : HasRate k αk) (hkSub : HasRate (fun p ↦ k p - k' p) αkSub)
    (hdom : ∀ᶠ p in atTop, 1 ≤ d p ∧ d p ≤ k p ∧ k p ≤ p ∧ k' p < k p ∧ k p - k' p ≤ p - k p)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ p in atTop,
      gammaUBEpsilon p (k p) (d p) (k' p) ε ≤
        Real.sqrt (1 + αk - 2 * αkSub + ε) + Real.sqrt (αk - αkSub + ε) + δ := by
  have hk' : Tendsto (fun p ↦ logRatio p (k p : ℝ)) atTop (𝓝 αk) := (hasRate_def _ _).mp hk
  have hks' : Tendsto (fun p ↦ logRatio p ((k p - k' p : ℕ) : ℝ)) atTop (𝓝 αkSub) :=
    (hasRate_def _ _).mp hkSub
  have hinv : Tendsto (fun p : ℕ ↦ (1 : ℝ) / Real.log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv2 : Tendsto (fun p : ℕ ↦ (2 : ℝ) / Real.log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim1 : Tendsto (fun p : ℕ ↦
      Real.sqrt (1 + 2 / Real.log p + logRatio p (k p : ℝ) -
        2 * logRatio p ((k p - k' p : ℕ) : ℝ) + ε)) atTop
      (𝓝 (Real.sqrt (1 + αk - 2 * αkSub + ε))) := by
    have hinner : Tendsto (fun p : ℕ ↦
        (1 : ℝ) + 2 / Real.log p + logRatio p (k p : ℝ) -
          2 * logRatio p ((k p - k' p : ℕ) : ℝ) + ε) atTop
        (𝓝 ((1 : ℝ) + 0 + αk - 2 * αkSub + ε)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add hinv2).add hk').sub
        (hks'.const_mul 2) |>.add_const ε
    simpa [add_zero] using hinner.sqrt
  have hlim2 : Tendsto (fun p : ℕ ↦
      Real.sqrt (1 / Real.log p + logRatio p (k p : ℝ) -
        logRatio p ((k p - k' p : ℕ) : ℝ) + ε)) atTop
      (𝓝 (Real.sqrt (αk - αkSub + ε))) := by
    have hinner : Tendsto (fun p : ℕ ↦
        1 / Real.log p + logRatio p (k p : ℝ) - logRatio p ((k p - k' p : ℕ) : ℝ) + ε) atTop
        (𝓝 (0 + αk - αkSub + ε)) :=
      ((hinv.add hk').sub hks').add_const ε
    simpa [zero_add] using hinner.sqrt
  have hsum : Tendsto (fun p : ℕ ↦
      Real.sqrt (1 + 2 / Real.log p + logRatio p (k p : ℝ) -
          2 * logRatio p ((k p - k' p : ℕ) : ℝ) + ε) +
        Real.sqrt (1 / Real.log p + logRatio p (k p : ℝ) -
          logRatio p ((k p - k' p : ℕ) : ℝ) + ε)) atTop
      (𝓝 (Real.sqrt (1 + αk - 2 * αkSub + ε) + Real.sqrt (αk - αkSub + ε))) :=
    hlim1.add hlim2
  filter_upwards [eventually_ge_atTop 2, hdom,
    hsum.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with
      p hp ⟨hd, hdk, hkp, hkk, hpk⟩ hlt
  exact (gammaUBEpsilon_le_uniform hp hd hdk hkp hkk hpk hε).trans hlt.le

/-! ### 5. Coverage Size and Rate Lower Bounds (Lemma 8) -/

private lemma choose_le_choose_of_two_mul_le {p a b : ℕ} (hab : a ≤ b) (hbp : 2 * b ≤ p) :
    Nat.choose p a ≤ Nat.choose p b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hm1 : 2 * m ≤ p := by omega
    have hstep : Nat.choose p m ≤ Nat.choose p (m + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
      rw [Nat.choose_succ_right_eq p m]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (ih hm1).trans hstep

/-- Upper bound on the Johnson overlap ball cardinality (Lemma 8, line 232):
when `r ≤ k` and `2 * (k - r) ≤ p`, `overlapBallCard p k r ≤ 2^k * (k - r + 1) * choose p (k - r)`.
-/
theorem overlapBallCard_le {p k r : ℕ} (hrk : r ≤ k) (hhalf : 2 * (k - r) ≤ p) :
    Finset.overlapBallCard p k r ≤ 2 ^ k * (k - r + 1) * Nat.choose p (k - r) := by
  rw [Finset.overlapBallCard_def]
  have hterm : ∀ l ∈ Finset.Icc r k,
      Nat.choose k l * Nat.choose (p - k) (k - l) ≤ 2 ^ k * Nat.choose p (k - r) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hkl : Nat.choose k l ≤ 2 ^ k := by
      calc
        Nat.choose k l ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose k i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ k := Nat.sum_range_choose k
    have hpk : Nat.choose (p - k) (k - l) ≤ Nat.choose p (k - r) := by
      have h1 : Nat.choose (p - k) (k - l) ≤ Nat.choose p (k - l) :=
        Nat.choose_le_choose _ (Nat.sub_le p k)
      have h2 : Nat.choose p (k - l) ≤ Nat.choose p (k - r) :=
        choose_le_choose_of_two_mul_le (by omega) hhalf
      exact h1.trans h2
    exact Nat.mul_le_mul hkl hpk
  calc
    ∑ l ∈ Finset.Icc r k, Nat.choose k l * Nat.choose (p - k) (k - l)
        ≤ ∑ _l ∈ Finset.Icc r k, 2 ^ k * Nat.choose p (k - r) := Finset.sum_le_sum hterm
    _ = (Finset.Icc r k).card * (2 ^ k * Nat.choose p (k - r)) := by simp
    _ = 2 ^ k * (k - r + 1) * Nat.choose p (k - r) := by
        rw [Nat.card_Icc]
        have hcard : k + 1 - r = k - r + 1 := by omega
        rw [hcard]
        ring

/-- Existence of a greedy Gilbert–Varshamov coverage `C : Finset (Solution p k)` with overlap
parameter `r` satisfying `choose p k ≤ C.card * overlapBallCard p k r` (Lemma 8,
Eq. (23)). -/
theorem exists_coverage_card_ge_div_overlapBallCard {p k r : ℕ} (hkp : k ≤ p) (hrk : r ≤ k) :
    ∃ C : Finset (Solution p k),
      IsCoverageWithOverlap r C ∧
        1 ≤ C.card ∧
        Nat.choose p k ≤ C.card * Finset.overlapBallCard p k r := by
  obtain ⟨F, hFmax, hFvol⟩ := Finset.exists_maximalOverlapPacking_card_ge (α := Fin p) hrk
  rw [Fintype.card_fin] at hFvol
  let hcard_eq : ∀ s ∈ F, s.card = k := fun s hs ↦ hFmax.isOverlapPacking.card_eq hs
  let C : Finset (Solution p k) :=
    F.attach.image fun s ↦ Solution.mkOfCard s.1 (hcard_eq s.1 s.2)
  have hCF : coverageFinset C = F := by
    ext s
    rw [mem_coverageFinset_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨⟨t, htF⟩, _, rfl⟩
      simpa [Solution.nodes_mkOfCard] using htF
    · intro hsF
      refine ⟨Solution.mkOfCard s (hcard_eq s hsF), ?_, Solution.nodes_mkOfCard s _⟩
      exact Finset.mem_image.mpr ⟨⟨s, hsF⟩, Finset.mem_attach F _, rfl⟩
  have hC_cov : IsCoverageWithOverlap r C :=
    (isCoverageWithOverlap_iff_isMaximalOverlapPacking r C).mpr (hCF ▸ hFmax)
  have hC_card : C.card = F.card := by
    rw [← card_coverageFinset C, hCF]
  have hC_pos : 1 ≤ C.card := by
    by_contra hzero
    have h0 : C.card = 0 := by omega
    rw [← hC_card, h0, zero_mul] at hFvol
    exact absurd hFvol (not_le_of_gt (Nat.choose_pos hkp))
  exact ⟨C, hC_cov, hC_pos, hC_card ▸ hFvol⟩

/-- Asymptotic coverage-rate lower bound (Lemma 8):
for $\alpha_k \in (0, 1)$, $r_p \le \lambda k_p$ with $\lambda \in (0, 1)$, and
$r_p \in \omega(k_p / \log p)$, for any $\delta > 0$, eventually in $p$ there exists a coverage
$\mathcal{C}(r_p)$ with $|\mathcal{C}(r_p)| \ge 2$ and
$\mathrm{logRatio}(p, |\mathcal{C}(r_p)|) \ge (1 - \delta) r_p (1 - \alpha_k)$. -/
theorem eventually_coverage_logRatio_ge {k r : ℕ → ℕ} {αk lam : ℝ}
    (hk : HasRate k αk) (hα₀ : 0 < αk) (hα₁ : αk < 1)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hr_le : ∀ᶠ p in atTop, (r p : ℝ) ≤ lam * k p)
    (hr_omega : Tendsto (fun p ↦ ((r p : ℝ) * Real.log p) / (k p : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in atTop, ∃ C : Finset (Solution p (k p)),
      IsCoverageWithOverlap (r p) C ∧
        2 ≤ C.card ∧
        (1 - δ) * (r p : ℝ) * (1 - αk) ≤ logRatio p (C.card : ℝ) := by
  have hk_lim : Tendsto (fun p ↦ logRatio p (k p : ℝ)) atTop (𝓝 αk) := (hasRate_def _ _).mp hk
  have hk_large : ∀ᶠ (p : ℕ) in atTop, (p : ℝ) ^ (αk / 2) ≤ (k p : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hk_lim.eventually (lt_mem_nhds (by linarith : αk / 2 < αk))] with p hp hgt
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    rw [logRatio_def, lt_div_iff₀ hlog_pos] at hgt
    have hk_pos : (0 : ℝ) < k p := by
      by_contra hle
      have hk_le : k p ≤ 0 := by exact_mod_cast (not_lt.mp hle)
      have h0 : k p = 0 := Nat.eq_zero_of_le_zero hk_le
      rw [h0, Nat.cast_zero, Real.log_zero] at hgt
      linarith [mul_pos (by positivity : 0 < αk / 2) hlog_pos]
    rw [Real.rpow_def_of_pos hp_pos]
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hk_pos)
  have h2k_le_p : ∀ᶠ (p : ℕ) in atTop, 2 * k p ≤ p := by
    have hgap : Tendsto (fun p : ℕ ↦ logRatio p (k p : ℝ) - 1) atTop (𝓝 (αk - 1)) :=
      hk_lim.sub_const 1
    have hlog_atTop : Tendsto (fun p : ℕ ↦ Real.log p) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hgap.eventually (gt_mem_nhds (by linarith : αk - 1 < (αk - 1) / 2)),
      hlog_atTop.eventually_ge_atTop (Real.log 2 / ((1 - αk) / 2))] with p hp hlt hlog_big
    have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    have hprod : Real.log 2 ≤ ((1 - αk) / 2) * Real.log p := by
      have hpos : 0 < (1 - αk) / 2 := by linarith
      exact (div_le_iff₀' hpos).mp hlog_big
    have hdiv : logRatio p (k p : ℝ) ≤ 1 + (αk - 1) / 2 := by linarith
    rw [logRatio_def, div_le_iff₀ hlog_pos] at hdiv
    rcases eq_or_ne (k p) 0 with hk0 | hk_ne
    · rw [hk0, mul_zero]; exact Nat.zero_le p
    · have hk_pos : (0 : ℝ) < k p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
      have hlog_le : Real.log (2 * (k p : ℝ)) ≤ Real.log p := by
        rw [Real.log_mul two_ne_zero hk_pos.ne']
        linarith
      exact_mod_cast (Real.log_le_log_iff (by positivity)
        (by exact_mod_cast (by omega : 0 < p))).mp hlog_le
  have hr_pos : ∀ᶠ (p : ℕ) in atTop, 1 ≤ r p := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hr_omega.eventually_ge_atTop 1] with p _ hge
    by_contra hr0
    have hr_eq : r p = 0 := by omega
    rw [hr_eq, Nat.cast_zero, zero_mul, zero_div] at hge
    linarith
  have hr_inv_lim : Tendsto (fun p : ℕ ↦ (k p : ℝ) / ((r p : ℝ) * Real.log p)) atTop (𝓝 0) := by
    exact (tendsto_inv_atTop_zero.comp hr_omega).congr (fun p ↦ inv_div _ _)
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_half : δ' ≤ 1 / 2 := min_le_right _ _
  have hrpow_atTop : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (αk / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < αk / 2)).comp tendsto_natCast_atTop_atTop
  have hk_ge_inv : ∀ᶠ (p : ℕ) in atTop, 2 / (1 - lam) ≤ (k p : ℝ) := by
    filter_upwards [hk_large, hrpow_atTop.eventually_ge_atTop (2 / (1 - lam))] with p hk_big hp_big
    exact hp_big.trans hk_big
  have hlog_le_k : ∀ᶠ (p : ℕ) in atTop, Real.log p ≤ (k p : ℝ) := by
    have hlim_o : Tendsto (fun p : ℕ ↦ Real.log p / (p : ℝ) ^ (αk / 2)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by positivity : 0 < αk / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2 : ℕ), hk_large,
      hlim_o.eventually (gt_mem_nhds one_pos)] with p hp hk_big hlt
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hrpow_pos : 0 < (p : ℝ) ^ (αk / 2) := Real.rpow_pos_of_pos hp_pos _
    have h1 : Real.log p ≤ (p : ℝ) ^ (αk / 2) := by
      have := (div_lt_one hrpow_pos).mp hlt
      exact this.le
    exact h1.trans hk_big
  let C₀ : ℝ := 1 - Real.log (1 - lam) + Real.log 2 + 1
  have h1mlam_pos : 0 < 1 - lam := sub_pos.mpr hlam₁
  have h1mlam_lt : 1 - lam < 1 := sub_lt_self 1 hlam₀
  have hlog_1mlam_neg : Real.log (1 - lam) < 0 := Real.log_neg h1mlam_pos h1mlam_lt
  have h_err_small : ∀ᶠ (p : ℕ) in atTop,
      C₀ * ((k p : ℝ) / ((r p : ℝ) * Real.log p)) ≤ (δ' / 2) * (1 - αk) := by
    have hlim_C : Tendsto (fun p : ℕ ↦ C₀ * ((k p : ℝ) / ((r p : ℝ) * Real.log p))) atTop (𝓝 0) :=
      by simpa using hr_inv_lim.const_mul C₀
    have hpos_rhs : 0 < (δ' / 2) * (1 - αk) := by nlinarith
    exact (hlim_C.eventually (gt_mem_nhds hpos_rhs)).mono fun _ h ↦ h.le
  have h_rate_close : ∀ᶠ (p : ℕ) in atTop,
      logRatio p (k p : ℝ) ≤ αk + (δ' / 2) * (1 - αk) := by
    have hpos_rhs : 0 < (δ' / 2) * (1 - αk) := by nlinarith
    exact (hk_lim.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have h_log2_small : ∀ᶠ (p : ℕ) in atTop, Real.log 2 / Real.log p < (1 / 2) * (1 - αk) := by
    have hlim2 : Tendsto (fun p : ℕ ↦ Real.log 2 / Real.log p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact hlim2.eventually (gt_mem_nhds (by nlinarith : (0 : ℝ) < (1 / 2) * (1 - αk)))
  filter_upwards [eventually_ge_atTop (2 : ℕ), h2k_le_p, hr_pos, hr_le, hk_ge_inv, hlog_le_k,
    h_err_small, h_rate_close, h_log2_small] with p hp h2kp hr1 hrk_le hk_big hlogk herr hrate hlog2
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hk_ge2 : 2 ≤ k p := by
    have h1 : (2 : ℝ) ≤ 2 / (1 - lam) := by
      rw [le_div_iff₀ h1mlam_pos]
      nlinarith
    exact_mod_cast h1.trans hk_big
  have hr_lt_k_real : (r p : ℝ) < (k p : ℝ) := by nlinarith
  have hr_lt_k : r p < k p := by exact_mod_cast hr_lt_k_real
  have hkr_ge1 : 1 ≤ k p - r p := by omega
  have hkp : k p ≤ p := by omega
  have h2kr_le_p : 2 * (k p - r p) ≤ p := by omega
  obtain ⟨C, hC_cov, hC_pos, hC_vol⟩ := exists_coverage_card_ge_div_overlapBallCard hkp hr_lt_k.le
  have hball := overlapBallCard_le hr_lt_k.le h2kr_le_p
  have hvol :
      Nat.choose p (k p) ≤ C.card * (2 ^ k p * (k p - r p + 1) * Nat.choose p (k p - r p)) :=
    hC_vol.trans (Nat.mul_le_mul_left C.card hball)
  have hchoose_k_pos : (0 : ℝ) < Nat.choose p (k p) := Nat.cast_pos.mpr (Nat.choose_pos hkp)
  have hchoose_kr_pos : (0 : ℝ) < Nat.choose p (k p - r p) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : k p - r p ≤ p))
  have hC_pos_real : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_pos
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k p := by positivity
  have hkr1_pos : (0 : ℝ) < ((k p - r p + 1 : ℕ) : ℝ) := by positivity
  have hvol_real : (Nat.choose p (k p) : ℝ) ≤
      (C.card : ℝ) * ((2 : ℝ) ^ k p * ((k p - r p + 1 : ℕ) : ℝ) *
        (Nat.choose p (k p - r p) : ℝ)) := by
    exact_mod_cast hvol
  have hlog_vol : Real.log (Nat.choose p (k p) : ℝ) ≤
      Real.log (C.card : ℝ) + (k p : ℝ) * Real.log 2 +
        Real.log ((k p - r p + 1 : ℕ) : ℝ) + Real.log (Nat.choose p (k p - r p) : ℝ) := by
    have hlog := Real.log_le_log hchoose_k_pos hvol_real
    rw [Real.log_mul hC_pos_real.ne' (by positivity),
      Real.log_mul (by positivity) hchoose_kr_pos.ne',
      Real.log_mul h2k_pos.ne' hkr1_pos.ne', Real.log_pow] at hlog
    linarith
  have hlog_pk_lb : (k p : ℝ) * (Real.log p - Real.log (k p)) ≤ Real.log (Nat.choose p (k p) : ℝ) :=
    (log_choose_bounds (by omega : 1 ≤ k p) hkp).1
  have hlog_pkr_ub : Real.log (Nat.choose p (k p - r p) : ℝ) ≤
      ((k p - r p : ℕ) : ℝ) * (1 + Real.log p - Real.log ((k p - r p : ℕ) : ℝ)) :=
    (log_choose_bounds hkr_ge1 (by omega : k p - r p ≤ p)).2
  have hlog_kr1_le : Real.log ((k p - r p + 1 : ℕ) : ℝ) ≤ Real.log p :=
    Real.log_le_log hkr1_pos (by exact_mod_cast (by omega : k p - r p + 1 ≤ p))
  have hkr_cast : ((k p - r p : ℕ) : ℝ) = (k p : ℝ) - (r p : ℝ) := by
    rw [Nat.cast_sub hr_lt_k.le]
  have hkr_ge_mul : (1 - lam) * (k p : ℝ) ≤ ((k p - r p : ℕ) : ℝ) := by
    rw [hkr_cast]
    linarith
  have hk_pos_real : (0 : ℝ) < (k p : ℝ) := by exact_mod_cast (by omega : 0 < k p)
  have hlog_kr_lb : Real.log (1 - lam) + Real.log (k p) ≤ Real.log ((k p - r p : ℕ) : ℝ) := by
    rw [← Real.log_mul h1mlam_pos.ne' hk_pos_real.ne']
    exact Real.log_le_log (mul_pos h1mlam_pos hk_pos_real) hkr_ge_mul
  have hC_log_lb :
      (k p : ℝ) * (Real.log p - Real.log (k p)) -
          ((k p - r p : ℕ) : ℝ) * (1 - Real.log (1 - lam) + Real.log p - Real.log (k p)) -
          ((k p : ℝ) * Real.log 2 + Real.log p) ≤
        Real.log (C.card : ℝ) := by
    have h1 : Real.log (Nat.choose p (k p - r p) : ℝ) ≤
        ((k p - r p : ℕ) : ℝ) * (1 - Real.log (1 - lam) + Real.log p - Real.log (k p)) := by
      refine hlog_pkr_ub.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      linarith
    linarith
  have hdiv :
      (k p : ℝ) * (1 - logRatio p (k p : ℝ)) -
          ((k p - r p : ℕ) : ℝ) *
            ((1 - Real.log (1 - lam)) / Real.log p + 1 - logRatio p (k p : ℝ)) -
          ((k p : ℝ) * Real.log 2 / Real.log p + 1) ≤
        logRatio p (C.card : ℝ) := by
    have hdiv1 := div_le_div_of_nonneg_right hC_log_lb hlog_pos.le
    rw [← logRatio_def] at hdiv1
    refine le_trans (le_of_eq ?_) hdiv1
    rw [logRatio_def]
    have hne : Real.log p ≠ 0 := hlog_pos.ne'
    field_simp [hne]
  have h_err_split :
      ((k p - r p : ℕ) : ℝ) * ((1 - Real.log (1 - lam)) / Real.log p) +
          ((k p : ℝ) * Real.log 2 / Real.log p + 1) ≤
        (r p : ℝ) * (C₀ * ((k p : ℝ) / ((r p : ℝ) * Real.log p))) := by
    have hc1 : 0 ≤ 1 - Real.log (1 - lam) := by linarith
    have hkr_le_k : ((k p - r p : ℕ) : ℝ) ≤ (k p : ℝ) := by exact_mod_cast Nat.sub_le (k p) (r p)
    have hterm1 : ((k p - r p : ℕ) : ℝ) * ((1 - Real.log (1 - lam)) / Real.log p) ≤
        (k p : ℝ) * ((1 - Real.log (1 - lam)) / Real.log p) :=
      mul_le_mul_of_nonneg_right hkr_le_k (div_nonneg hc1 hlog_pos.le)
    have hterm3 : (1 : ℝ) ≤ (k p : ℝ) / Real.log p := (one_le_div hlog_pos).mpr hlogk
    have hr_pos_real : (0 : ℝ) < (r p : ℝ) := by exact_mod_cast (by omega : 0 < r p)
    have hr_eq_cancel :
        (r p : ℝ) * (C₀ * ((k p : ℝ) / ((r p : ℝ) * Real.log p))) =
          (k p : ℝ) * ((1 - Real.log (1 - lam)) / Real.log p) +
            ((k p : ℝ) * Real.log 2 / Real.log p + (k p : ℝ) / Real.log p) := by
      dsimp [C₀]
      field_simp [hr_pos_real.ne', hlog_pos.ne']
      ring
    linarith
  have h_main_ge :
      (1 - δ' / 2) * (r p : ℝ) * (1 - αk) ≤ (r p : ℝ) * (1 - logRatio p (k p : ℝ)) := by
    have hr_nonneg : (0 : ℝ) ≤ r p := Nat.cast_nonneg _
    have h1 : (1 - δ' / 2) * (1 - αk) ≤ 1 - logRatio p (k p : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h1 hr_nonneg
    linarith
  have h_logRatio_lb' : (1 - δ') * (r p : ℝ) * (1 - αk) ≤ logRatio p (C.card : ℝ) := by
    have hr_nonneg : (0 : ℝ) ≤ r p := Nat.cast_nonneg _
    have herr_mul : (r p : ℝ) * (C₀ * ((k p : ℝ) / ((r p : ℝ) * Real.log p))) ≤
        (δ' / 2) * (r p : ℝ) * (1 - αk) := by
      have := mul_le_mul_of_nonneg_left herr hr_nonneg
      linarith
    have hdiff_eq :
        (k p : ℝ) * (1 - logRatio p (k p : ℝ)) -
            ((k p - r p : ℕ) : ℝ) *
              ((1 - Real.log (1 - lam)) / Real.log p + 1 - logRatio p (k p : ℝ)) -
            ((k p : ℝ) * Real.log 2 / Real.log p + 1) =
          (r p : ℝ) * (1 - logRatio p (k p : ℝ)) -
            (((k p - r p : ℕ) : ℝ) * ((1 - Real.log (1 - lam)) / Real.log p) +
              ((k p : ℝ) * Real.log 2 / Real.log p + 1)) := by
      rw [hkr_cast]
      ring
    linarith
  have hC_ge2 : 2 ≤ C.card := by
    have hr_ge1_real : (1 : ℝ) ≤ r p := by exact_mod_cast hr1
    have h1_αk_pos : 0 < 1 - αk := sub_pos.mpr hα₁
    have h12 : (1 / 2 : ℝ) ≤ (1 - δ') * (r p : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - δ' := by linarith
      exact h1.trans (le_mul_of_one_le_right (by linarith) hr_ge1_real)
    have h_mid : (1 / 2 : ℝ) * (1 - αk) ≤ (1 - δ') * (r p : ℝ) * (1 - αk) := by
      rw [mul_assoc]
      calc (1 / 2 : ℝ) * (1 - αk) ≤ ((1 - δ') * (r p : ℝ)) * (1 - αk) :=
            mul_le_mul_of_nonneg_right h12 h1_αk_pos.le
        _ = (1 - δ') * ((r p : ℝ) * (1 - αk)) := by ring
    have h_lt_logRatio : Real.log 2 / Real.log p < logRatio p (C.card : ℝ) := by linarith
    rw [logRatio_def, div_lt_div_iff_of_pos_right hlog_pos] at h_lt_logRatio
    have h2_lt_C : (2 : ℝ) < (C.card : ℝ) :=
      (Real.log_lt_log_iff (by norm_num) hC_pos_real).mp h_lt_logRatio
    exact_mod_cast h2_lt_C.le
  have h_final : (1 - δ) * (r p : ℝ) * (1 - αk) ≤ logRatio p (C.card : ℝ) := by
    have hr_nonneg : (0 : ℝ) ≤ r p := Nat.cast_nonneg _
    have h1_αk_nonneg : 0 ≤ 1 - αk := (sub_pos.mpr hα₁).le
    have h1 : 1 - δ ≤ 1 - δ' := by linarith
    have hmono : (1 - δ) * (r p : ℝ) * (1 - αk) ≤ (1 - δ') * (r p : ℝ) * (1 - αk) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hr_nonneg) h1_αk_nonneg
    exact hmono.trans h_logRatio_lb'
  exact ⟨C, hC_cov, hC_ge2, h_final⟩

end Papers.arxiv_2011_11500

end
