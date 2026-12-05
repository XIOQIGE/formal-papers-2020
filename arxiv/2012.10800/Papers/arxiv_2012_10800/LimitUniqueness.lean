module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Richardson, Joseph Y Halpern,
   "Probabilistic Dependency Graphs", arXiv:2012.10800 (v1), https://arxiv.org/abs/2012.10800v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10800.ScoringConvexity

/-!
# Probabilistic Dependency Graphs: Small-$\gamma$ Limit Uniqueness (Propositions 3.3 and 3.4)

This module formalizes uniform boundedness of information deficiency, Lemma A.2,
Proposition 3.3, and Proposition 3.4 under standard Lean axioms, following Oliver Richardson and
Joseph Y. Halpern, *Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`).

## Main declarations

- `Papers.arxiv_2012_10800.NonnegPDG.exists_bounds_infoDeficiency`,
  `Papers.arxiv_2012_10800.PDG.exists_bounds_infoDeficiency`: uniform upper and lower bounds on
  $\mathrm{IDef}_{\mathcal{M}}(\mu)$ over $\Delta\mathcal{V}(\mathcal{M})$ via sequential
  compactness (`exists_tendstoPMF_subseq`) and continuity (`tendsto_infoDeficiency_of_tendstoPMF`).
- `Papers.arxiv_2012_10800.PDG.limitOptimalDists_subset_optimalDists_zero`: Lemma A.2
  ($\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^* \subseteq [\![\mathcal{M}]\!]_0^*$).
- `Papers.arxiv_2012_10800.PDG.limitOptimalDists_nonempty`,
  `Papers.arxiv_2012_10800.PDG.subsingleton_limitOptimalDists`,
  `Papers.arxiv_2012_10800.PDG.existsUnique_mem_limitOptimalDists`,
  `Papers.arxiv_2012_10800.PDG.optimalDist`,
  `Papers.arxiv_2012_10800.PDG.limitOptimalDists_eq_singleton`,
  `Papers.arxiv_2012_10800.PDG.limitOptimalDists_eq_singleton_of_cpd_ne_zero`,
  `Papers.arxiv_2012_10800.PDG.exists_incompatibility_ne_top_of_isConsistent`:
  Proposition 3.3 establishing nonemptiness, uniqueness, and canonical selection
  $[\![\mathcal{M}]\!]^*$ of the small-$\gamma$ limit
  $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$.
- `Papers.arxiv_2012_10800.PDG.optimalDist_mem_optimalDists_zero`,
  `Papers.arxiv_2012_10800.PDG.optimalDist_mem_setSemantics_of_isConsistent`:
  Proposition 3.4 showing $[\![\mathcal{M}]\!]^* \in [\![\mathcal{M}]\!]_0^*$, and hence
  $[\![\mathcal{M}]\!]^* \in [\![\mathcal{M}]\!]_{\mathrm{sd}}$ whenever $\mathcal{M}$ is
  consistent.

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Lemma A.2 (, lines 1807–1842):
  `PDG.exists_bounds_infoDeficiency`, `PDG.limitOptimalDists_subset_optimalDists_zero`.
- Proposition 3.3 (, lines 1091–1095, 1847–1921):
  `PDG.limitOptimalDists_nonempty`, `PDG.subsingleton_limitOptimalDists`,
  `PDG.existsUnique_mem_limitOptimalDists`, `PDG.optimalDist`,
  `PDG.optimalDist_mem_limitOptimalDists`, `PDG.eq_optimalDist_of_mem_limitOptimalDists`,
  `PDG.limitOptimalDists_eq_singleton`, `PDG.limitOptimalDists_eq_singleton_of_cpd_ne_zero`,
  `PDG.exists_incompatibility_ne_top_of_isConsistent`.
- Proposition 3.4 (, lines 1098–1101, 1924–1938):
  `PDG.optimalDist_mem_optimalDists_zero`, `PDG.optimalDist_mem_setSemantics_of_isConsistent`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

section SmallGammaLimit

/-- Uniform boundedness of `NonnegPDG.infoDeficiency`: on any finite world space, there exist
real constants $k, K$ such that $k \le \mathrm{IDef}_{\mathcal{M}}(\mu) \le K$ for all
$\mu \in \Delta\mathcal{V}(\mathcal{M})$. -/
theorem NonnegPDG.exists_bounds_infoDeficiency {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : NonnegPDG N E val) :
    ∃ (k K : ℝ), ∀ μ : PMF (World val), k ≤ M.infoDeficiency μ ∧ M.infoDeficiency μ ≤ K := by
  have hlow : ∃ k : ℝ, ∀ μ : PMF (World val), k ≤ M.infoDeficiency μ := by
    by_contra! hall
    have hex : ∀ n : ℕ, ∃ μ : PMF (World val), M.infoDeficiency μ < -(n : ℝ) :=
      fun n ↦ hall (-(n : ℝ))
    choose μs hμs using hex
    obtain ⟨μ, φ, hφ_mono, hφ_tend⟩ := exists_tendstoPMF_subseq μs
    have htend := tendsto_infoDeficiency_of_tendstoPMF M hφ_tend
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (htend.eventually (eventually_gt_nhds (sub_one_lt (M.infoDeficiency μ))))
    obtain ⟨m, hm⟩ := exists_nat_ge (1 - M.infoDeficiency μ)
    let j : ℕ := max N₀ m
    have hj_bound := hN₀ j (le_max_left N₀ m)
    dsimp only [Function.comp_def] at hj_bound
    have hφj : (j : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.2 (hφ_mono.id_le j)
    have hm_le : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 (le_max_right N₀ m)
    have hμ_φj := hμs (φ j)
    linarith
  have hhigh : ∃ K : ℝ, ∀ μ : PMF (World val), M.infoDeficiency μ ≤ K := by
    by_contra! hall
    have hex : ∀ n : ℕ, ∃ μ : PMF (World val), (n : ℝ) < M.infoDeficiency μ := fun n ↦ hall (n : ℝ)
    choose μs hμs using hex
    obtain ⟨μ, φ, hφ_mono, hφ_tend⟩ := exists_tendstoPMF_subseq μs
    have htend := tendsto_infoDeficiency_of_tendstoPMF M hφ_tend
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (htend.eventually (eventually_lt_nhds (lt_add_one (M.infoDeficiency μ))))
    obtain ⟨m, hm⟩ := exists_nat_ge (M.infoDeficiency μ + 1)
    let j : ℕ := max N₀ m
    have hj_bound := hN₀ j (le_max_left N₀ m)
    dsimp only [Function.comp_def] at hj_bound
    have hφj : (j : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.2 (hφ_mono.id_le j)
    have hm_le : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 (le_max_right N₀ m)
    have hμ_φj := hμs (φ j)
    linarith
  rcases hlow with ⟨k, hk⟩
  rcases hhigh with ⟨K, hK⟩
  exact ⟨k, K, fun μ ↦ ⟨hk μ, hK μ⟩⟩

/-- Uniform boundedness of `PDG.infoDeficiency` (Lemma A.2 setup): there exist real constants
$k, K$ such that $k \le \mathrm{IDef}_{\mathcal{M}}(\mu) \le K$ for all
$\mu \in \Delta\mathcal{V}(\mathcal{M})$. -/
theorem PDG.exists_bounds_infoDeficiency {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) :
    ∃ (k K : ℝ), ∀ μ : PMF (World val), k ≤ M.infoDeficiency μ ∧ M.infoDeficiency μ ≤ K := by
  simp_rw [PDG.infoDeficiency_def]
  exact M.toNonnegPDG.exists_bounds_infoDeficiency

private lemma tendstoPMF_shift {Ω : Type*} {μs : ℕ → PMF Ω} {μ : PMF Ω} (hμ : TendstoPMF μs μ)
    (N₀ : ℕ) : TendstoPMF (fun j ↦ μs (j + N₀)) μ := by
  rw [tendstoPMF_def] at hμ ⊢
  exact hμ.comp (tendsto_add_atTop_nat N₀)

/-- **Lemma A.2**: every small-$\gamma$ limit distribution is an
incompatibility minimizer at $\gamma = 0$, i.e.,
$\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^* \subseteq [\![\mathcal{M}]\!]_0^*$. -/
theorem PDG.limitOptimalDists_subset_optimalDists_zero {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val) :
    M.limitOptimalDists ⊆ M.optimalDists 0 := by
  intro μ hμ
  rw [PDG.mem_limitOptimalDists_iff, mem_seqZeroLimit_iff] at hμ
  rcases hμ with ⟨γs, μs, hγ_bounds, hγ_tend, hμs_opt, hμs_tend⟩
  rw [PDG.mem_optimalDists_iff]
  intro ν
  rw [PDG.score_zero, PDG.score_zero]
  rcases eq_or_ne (M.incompatibility ν) ⊤ with htop | hfin_ν
  · rw [htop]; exact le_top
  obtain ⟨k, K, hbounds⟩ := M.exists_bounds_infoDeficiency
  have h_step : ∀ i : ℕ,
      (M.incompatibility (μs i)).toReal ≤ (M.incompatibility ν).toReal + γs i * (K - k) := by
    intro i
    have hopt_i := PDG.mem_optimalDists_iff.1 (hμs_opt i) ν
    have hγi_pos : 0 < γs i := (hγ_bounds i).1
    have hs_ν_top : M.score (γs i) ν ≠ ⊤ := by
      rw [PDG.score_apply]
      exact EReal.add_ne_top hfin_ν (EReal.coe_ne_top _)
    have hinc_i_top : M.incompatibility (μs i) ≠ ⊤ := fun htop_i ↦ by
      rw [PDG.score_apply, htop_i, EReal.top_add_coe, top_le_iff] at hopt_i
      exact hs_ν_top hopt_i
    have hreal := EReal.toReal_le_toReal hopt_i (M.score_ne_bot _ _) hs_ν_top
    rw [PDG.score_apply, PDG.score_apply,
      EReal.toReal_add hinc_i_top (M.incompatibility_ne_bot _)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_add hfin_ν (M.incompatibility_ne_bot _)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe, EReal.toReal_coe] at hreal
    have hk := (hbounds (μs i)).1
    have hK := (hbounds ν).2
    nlinarith
  have h_eps : ∀ ε : ℝ, 0 < ε →
      M.incompatibility μ ≤ (((M.incompatibility ν).toReal + ε : ℝ) : EReal) := by
    intro ε hε
    have h_zero : Tendsto (fun i ↦ γs i * (K - k)) atTop (𝓝 0) := by
      simpa using hγ_tend.mul_const (K - k)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h_zero.eventually (eventually_lt_nhds hε))
    rw [PDG.incompatibility_def]
    refine le_of_tendstoPMF_incompatibility M.toNonnegPDG (tendstoPMF_shift hμs_tend N₀) fun j ↦ ?_
    have hj_step := h_step (j + N₀)
    have hj_eps : γs (j + N₀) * (K - k) < ε := hN₀ (j + N₀) (Nat.le_add_left N₀ j)
    have hinc_j_top : M.incompatibility (μs (j + N₀)) ≠ ⊤ := fun htop_j ↦ by
      have hopt_j := PDG.mem_optimalDists_iff.1 (hμs_opt (j + N₀)) ν
      have hs_ν_top : M.score (γs (j + N₀)) ν ≠ ⊤ := by
        rw [PDG.score_apply]; exact EReal.add_ne_top hfin_ν (EReal.coe_ne_top _)
      rw [PDG.score_apply, htop_j, EReal.top_add_coe, top_le_iff] at hopt_j
      exact hs_ν_top hopt_j
    rw [← PDG.incompatibility_def,
      ← EReal.coe_toReal hinc_j_top (M.incompatibility_ne_bot _), EReal.coe_le_coe_iff]
    linarith
  have hfin_μ : M.incompatibility μ ≠ ⊤ := fun htop_μ ↦ by
    have h1 := h_eps 1 zero_lt_one
    rw [htop_μ, top_le_iff] at h1
    exact EReal.coe_ne_top _ h1
  rw [← EReal.coe_toReal hfin_μ (M.incompatibility_ne_bot _),
    ← EReal.coe_toReal hfin_ν (M.incompatibility_ne_bot _), EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε_le := h_eps ε hε
  rw [← EReal.coe_toReal hfin_μ (M.incompatibility_ne_bot _), EReal.coe_le_coe_iff] at hε_le
  exact hε_le

/-- **Proposition 3.3, nonemptiness**: whenever
$\mathcal{V}(\mathcal{M})$ is nonempty, the small-$\gamma$ limit set
$\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$ is nonempty. -/
theorem PDG.limitOptimalDists_nonempty {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val) :
    M.limitOptimalDists.Nonempty := by
  let γs : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have hγ_bounds : ∀ i : ℕ, 0 < γs i ∧ γs i ≤ 1 := fun i ↦ by
    refine ⟨by dsimp [γs]; positivity, ?_⟩
    dsimp [γs]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
  have hγ_tend : Tendsto γs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ i : ℕ, ∃ μ, μ ∈ M.optimalDists (γs i) := fun i ↦ M.exists_mem_optimalDists (γs i)
  choose μ₀ hμ₀ using hex
  obtain ⟨μ, φ, hφ_mono, hφ_tend⟩ := exists_tendstoPMF_subseq μ₀
  refine ⟨μ, ?_⟩
  rw [PDG.mem_limitOptimalDists_iff, mem_seqZeroLimit_iff]
  exact ⟨γs ∘ φ, μ₀ ∘ φ, fun k ↦ hγ_bounds (φ k), hγ_tend.comp hφ_mono.tendsto_atTop,
    fun k ↦ hμ₀ (φ k), hφ_tend⟩

private lemma infoDeficiency_le_of_limit_witness {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val)
    {γs : ℕ → ℝ} {μs : ℕ → PMF (World val)} {ν ν' : PMF (World val)}
    (hγ_pos : ∀ i, 0 < γs i) (hμs_opt : ∀ i, μs i ∈ M.optimalDists (γs i))
    (hμs_tend : TendstoPMF μs ν) (hν_opt0 : ν ∈ M.optimalDists 0)
    (hfin_ν : M.incompatibility ν ≠ ⊤) (hinc_le : M.incompatibility ν' ≤ M.incompatibility ν) :
    M.infoDeficiency ν ≤ M.infoDeficiency ν' := by
  by_contra hnot
  push Not at hnot
  have hid_tend : Tendsto (fun i ↦ M.infoDeficiency (μs i)) atTop (𝓝 (M.infoDeficiency ν)) := by
    simp_rw [PDG.infoDeficiency_def]
    exact tendsto_infoDeficiency_of_tendstoPMF M.toNonnegPDG hμs_tend
  obtain ⟨i, hi⟩ := (hid_tend.eventually (eventually_gt_nhds hnot)).exists
  have hfin_ν' : M.incompatibility ν' ≠ ⊤ := fun htop ↦ by
    rw [htop, top_le_iff] at hinc_le; exact hfin_ν hinc_le
  have hopt_i := PDG.mem_optimalDists_iff.1 (hμs_opt i) ν'
  have hs_ν'_top : M.score (γs i) ν' ≠ ⊤ := by
    rw [PDG.score_apply]; exact EReal.add_ne_top hfin_ν' (EReal.coe_ne_top _)
  have hinc_i_top : M.incompatibility (μs i) ≠ ⊤ := fun htop_i ↦ by
    rw [PDG.score_apply, htop_i, EReal.top_add_coe, top_le_iff] at hopt_i
    exact hs_ν'_top hopt_i
  have hopt0_i := PDG.mem_optimalDists_iff.1 hν_opt0 (μs i)
  rw [PDG.score_zero, PDG.score_zero] at hopt0_i
  have hinc_ν'_le_i : (M.incompatibility ν').toReal ≤ (M.incompatibility (μs i)).toReal := by
    have htrans := hinc_le.trans hopt0_i
    rwa [← EReal.coe_toReal hfin_ν' (M.incompatibility_ne_bot _),
      ← EReal.coe_toReal hinc_i_top (M.incompatibility_ne_bot _), EReal.coe_le_coe_iff] at htrans
  have hreal := EReal.toReal_le_toReal hopt_i (M.score_ne_bot _ _) hs_ν'_top
  rw [PDG.score_apply, PDG.score_apply,
    EReal.toReal_add hinc_i_top (M.incompatibility_ne_bot _)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add hfin_ν' (M.incompatibility_ne_bot _)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe, EReal.toReal_coe] at hreal
  have hγi := hγ_pos i
  nlinarith

/-- **Proposition 3.3, subsingleton**: whenever at least one
distribution has finite incompatibility, $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$ has
at most one element. -/
theorem PDG.subsingleton_limitOptimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) :
    M.limitOptimalDists.Subsingleton := by
  intro ν₁ hν₁ ν₂ hν₂
  have hν₁_opt0 : ν₁ ∈ M.optimalDists 0 := M.limitOptimalDists_subset_optimalDists_zero hν₁
  have hν₂_opt0 : ν₂ ∈ M.optimalDists 0 := M.limitOptimalDists_subset_optimalDists_zero hν₂
  have hinc_eq : M.incompatibility ν₁ = M.incompatibility ν₂ := by
    have h12 := PDG.mem_optimalDists_iff.1 hν₁_opt0 ν₂
    have h21 := PDG.mem_optimalDists_iff.1 hν₂_opt0 ν₁
    rw [PDG.score_zero, PDG.score_zero] at h12 h21
    exact le_antisymm h12 h21
  rcases hfin with ⟨μ₀, hfin₀⟩
  have hfin₁ : M.incompatibility ν₁ ≠ ⊤ := fun htop ↦ by
    have hle := PDG.mem_optimalDists_iff.1 hν₁_opt0 μ₀
    rw [PDG.score_zero, PDG.score_zero, htop, top_le_iff] at hle
    exact hfin₀ hle
  have hfin₂ : M.incompatibility ν₂ ≠ ⊤ := hinc_eq ▸ hfin₁
  rw [PDG.mem_limitOptimalDists_iff, mem_seqZeroLimit_iff] at hν₁ hν₂
  rcases hν₁ with ⟨γs₁, μs₁, hγ₁, _, hμs₁_opt, hμs₁_tend⟩
  rcases hν₂ with ⟨γs₂, μs₂, hγ₂, _, hμs₂_opt, hμs₂_tend⟩
  have hidef_eq : M.infoDeficiency ν₁ = M.infoDeficiency ν₂ :=
    le_antisymm
      (infoDeficiency_le_of_limit_witness M (fun i ↦ (hγ₁ i).1) hμs₁_opt hμs₁_tend hν₁_opt0 hfin₁
        hinc_eq.ge)
      (infoDeficiency_le_of_limit_witness M (fun i ↦ (hγ₂ i).1) hμs₂_opt hμs₂_tend hν₂_opt0 hfin₂
        hinc_eq.le)
  by_contra hne
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  set ν₃ : PMF (World val) := ν₁.mix hhalf ν₂
  set v : ℝ := (M.incompatibility ν₁).toReal
  have hv₁ : M.incompatibility ν₁ = (v : EReal) :=
    (EReal.coe_toReal hfin₁ (M.incompatibility_ne_bot ν₁)).symm
  have hv₂ : M.incompatibility ν₂ = (v : EReal) := hinc_eq.symm.trans hv₁
  have hinc₃_le : M.incompatibility ν₃ ≤ (v : EReal) := by
    have hcvx := M.toNonnegPDG.incompatibility_mix_le hhalf ν₁ ν₂
    rw [← PDG.incompatibility_def, ← PDG.incompatibility_def, ← PDG.incompatibility_def,
      hv₁, hv₂, NNReal.coe_inv, NNReal.coe_ofNat, ← EReal.coe_mul, ← EReal.coe_add] at hcvx
    have hlin : (2⁻¹ * v + 2⁻¹ * v : ℝ) = v := by ring
    rwa [hlin] at hcvx
  have hinc₃_ge : (v : EReal) ≤ M.incompatibility ν₃ := by
    have hle := PDG.mem_optimalDists_iff.1 hν₁_opt0 ν₃
    rwa [PDG.score_zero, PDG.score_zero, hv₁] at hle
  have hinc₃_eq : M.incompatibility ν₃ = (v : EReal) := le_antisymm hinc₃_le hinc₃_ge
  let S : ℝ := ∑ e : E, M.alpha e / M.beta e
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun e _ ↦ div_nonneg (M.alpha_nonneg e) (M.beta_pos e).le
  let γ₀ : ℝ := 1 / (1 + S)
  have hγ₀_pos : 0 < γ₀ := by dsimp [γ₀]; positivity
  have hαγ₀ : ∀ e : E, M.alpha e * γ₀ ≤ M.beta e := fun e ↦ by
    have he_le : M.alpha e / M.beta e ≤ 1 + S :=
      le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (fun e' _ ↦ div_nonneg (M.alpha_nonneg e') (M.beta_pos e').le) (Finset.mem_univ e))
    have hdiv : (M.alpha e / M.beta e) * γ₀ ≤ 1 := by
      dsimp [γ₀]
      rw [div_mul_div_comm, mul_one, div_le_one (mul_pos (M.beta_pos e) (by linarith)), mul_comm]
      exact (div_le_iff₀ (M.beta_pos e)).1 he_le
    rw [div_mul_eq_mul_div, div_le_one (M.beta_pos e)] at hdiv
    exact hdiv
  have hstrict := M.score_mix_lt hγ₀_pos hαγ₀ (by norm_num) (by norm_num) hhalf hne hfin₁ hfin₂
  rw [PDG.score_apply, PDG.score_apply, PDG.score_apply, hinc₃_eq, hv₁, hv₂, hidef_eq,
    NNReal.coe_inv, NNReal.coe_ofNat, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_lt_coe_iff] at hstrict
  change v + γ₀ * M.infoDeficiency ν₃ <
    2⁻¹ * (v + γ₀ * M.infoDeficiency ν₂) + 2⁻¹ * (v + γ₀ * M.infoDeficiency ν₂) at hstrict
  have hidef₃_lt : M.infoDeficiency ν₃ < M.infoDeficiency ν₁ := by nlinarith
  have hidef₁_le : M.infoDeficiency ν₁ ≤ M.infoDeficiency ν₃ :=
    infoDeficiency_le_of_limit_witness M (fun i ↦ (hγ₁ i).1) hμs₁_opt hμs₁_tend hν₁_opt0 hfin₁
      (hinc₃_eq.trans hv₁.symm).le
  exact not_lt_of_ge hidef₁_le hidef₃_lt

/-- **Proposition 3.3, unique existence**: when
$\mathcal{V}(\mathcal{M})$ is nonempty and at least one distribution has finite incompatibility,
there exists a unique distribution in $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$. -/
theorem PDG.existsUnique_mem_limitOptimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) :
    ∃! μ : PMF (World val), μ ∈ M.limitOptimalDists :=
  existsUnique_of_exists_of_unique M.limitOptimalDists_nonempty
    (fun _ _ h₁ h₂ ↦ M.subsingleton_limitOptimalDists hfin h₁ h₂)

/-- **Proposition 3.3**: the canonical optimal distribution
$[\![\mathcal{M}]\!]^*$, defined as the unique element of
$\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$. -/
def PDG.optimalDist {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) : PMF (World val) :=
  Classical.choose (M.existsUnique_mem_limitOptimalDists hfin).exists

/-- Definitional unfolding of `PDG.optimalDist`. -/
lemma PDG.optimalDist_def {N E : Type*} [Fintype E] {val : N → Type*} [∀ X, Fintype (val X)]
    [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) :
    M.optimalDist hfin =
      Classical.choose (M.existsUnique_mem_limitOptimalDists hfin).exists := (rfl)

/-- The canonical optimal distribution $[\![\mathcal{M}]\!]^*$ belongs to
$\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$. -/
theorem PDG.optimalDist_mem_limitOptimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) :
    M.optimalDist hfin ∈ M.limitOptimalDists :=
  Classical.choose_spec (M.existsUnique_mem_limitOptimalDists hfin).exists

/-- Any member of $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$ equals
$[\![\mathcal{M}]\!]^*$. -/
theorem PDG.eq_optimalDist_of_mem_limitOptimalDists {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) {μ : PMF (World val)}
    (hμ : μ ∈ M.limitOptimalDists) :
    μ = M.optimalDist hfin :=
  M.subsingleton_limitOptimalDists hfin hμ (M.optimalDist_mem_limitOptimalDists hfin)

/-- **Proposition 3.3, singleton form**:
$\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^* = \{[\![\mathcal{M}]\!]^*\}$. -/
theorem PDG.limitOptimalDists_eq_singleton {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) :
    M.limitOptimalDists = {M.optimalDist hfin} :=
  Set.eq_singleton_iff_unique_mem.2
    ⟨M.optimalDist_mem_limitOptimalDists hfin,
      fun _ hμ ↦ M.eq_optimalDist_of_mem_limitOptimalDists hfin hμ⟩

/-- **Proposition 3.3 for strictly positive CPDs**: when every CPD
entry $\mathbf{p}_e(y \mid x)$ is nonzero, $\lim_{\gamma \to 0} [\![\mathcal{M}]\!]_\gamma^*$ is
unconditionally a singleton. -/
theorem PDG.limitOptimalDists_eq_singleton_of_cpd_ne_zero {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)]
    (M : PDG N E val) (hcpd : ∀ e x y, M.cpd e x y ≠ 0) :
    ∃ μ : PMF (World val), M.limitOptimalDists = {μ} := by
  have hfin : ∃ μ : PMF (World val), M.incompatibility μ ≠ ⊤ := by
    refine ⟨PMF.pure (Classical.arbitrary (World val)), ?_⟩
    rw [PDG.incompatibility_apply]
    simp only [ne_eq, EReal.coe_ennreal_eq_top_iff, ENNReal.sum_ne_top]
    intro e _
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [edgeIncompatibility_ne_top_iff]
    exact fun x y _ ↦ hcpd e x y
  exact ⟨M.optimalDist hfin, M.limitOptimalDists_eq_singleton hfin⟩

/-- Any consistent PDG admits a distribution with zero (hence finite) incompatibility. -/
theorem PDG.exists_incompatibility_ne_top_of_isConsistent {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] (M : PDG N E val) (hcons : M.IsConsistent) :
    ∃ μ : PMF (World val), M.incompatibility μ ≠ ⊤ := by
  rcases PDG.isConsistent_iff.1 hcons with ⟨μ, hμ⟩
  refine ⟨μ, ?_⟩
  rw [(M.incompatibility_eq_zero_iff μ).2 hμ]
  exact EReal.zero_ne_top

/-- **Proposition 3.4, part 1**: the canonical optimal distribution
$[\![\mathcal{M}]\!]^*$ minimizes $\gamma = 0$ score (incompatibility), i.e.,
$[\![\mathcal{M}]\!]^* \in [\![\mathcal{M}]\!]_0^*$. -/
theorem PDG.optimalDist_mem_optimalDists_zero {N E : Type*} [Fintype E] {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)] (M : PDG N E val)
    (hfin : ∃ μ, M.incompatibility μ ≠ ⊤) :
    M.optimalDist hfin ∈ M.optimalDists 0 :=
  M.limitOptimalDists_subset_optimalDists_zero (M.optimalDist_mem_limitOptimalDists hfin)

/-- **Proposition 3.4, part 2**: if $\mathcal{M}$ is consistent, then
its canonical optimal distribution $[\![\mathcal{M}]\!]^*$ belongs to the set-of-distributions
semantics $[\![\mathcal{M}]\!]_{\mathrm{sd}}$. -/
theorem PDG.optimalDist_mem_setSemantics_of_isConsistent {N E : Type*} [Fintype E]
    {val : N → Type*} [∀ X, Fintype (val X)] [Fintype (World val)] [Nonempty (World val)]
    (M : PDG N E val) (hcons : M.IsConsistent) :
    M.optimalDist (M.exists_incompatibility_ne_top_of_isConsistent hcons) ∈ M.setSemantics := by
  have hopt0 :=
    M.optimalDist_mem_optimalDists_zero (M.exists_incompatibility_ne_top_of_isConsistent hcons)
  rcases PDG.isConsistent_iff.1 hcons with ⟨μ₀, hμ₀⟩
  have h0 : M.score 0 μ₀ = 0 := by
    rw [M.setSemantics_eq_score_zero_zero_set] at hμ₀
    exact hμ₀
  have hle : M.score 0 (M.optimalDist (M.exists_incompatibility_ne_top_of_isConsistent hcons)) ≤
      M.score 0 μ₀ :=
    PDG.mem_optimalDists_iff.1 hopt0 μ₀
  rw [h0] at hle
  have hge :
      0 ≤ M.score 0 (M.optimalDist (M.exists_incompatibility_ne_top_of_isConsistent hcons)) := by
    rw [PDG.score_zero]
    exact M.incompatibility_nonneg _
  rw [M.setSemantics_eq_score_zero_zero_set]
  exact le_antisymm hle hge

end SmallGammaLimit

end Papers.arxiv_2012_10800

end
