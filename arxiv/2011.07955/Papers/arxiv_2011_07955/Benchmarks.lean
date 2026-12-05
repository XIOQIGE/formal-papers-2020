module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Tran-Dinh, Sumit Gautam, Symeon
   Chatzinotas, Bjorn Ottersten, "Throughput Maximization for Wireless Communication systems
   with Backscatter- and Cache-assisted UAV Technology", arXiv:2011.07955 (v1),
   https://arxiv.org/abs/2011.07955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2011_07955.Formulation

/-!
# Backscatter- and Cache-Assisted UAV Communications: Benchmark Schemes and Section V Geometry

Table I benchmark feasibility predicates, structural dominance and comparative monotonicity
theorems, and Section V horizontal geometry joint-feasibility witness for `arXiv:2011.07955v1`
(`Main_Arxiv.tex`, lines 790–814 and 825–870), proved under
standard Lean axioms.

## Main declarations

- **Table I benchmark feasibility predicates**: `IsLNCFeasible`, `isLNCFeasible_iff`,
  `IsNLNCFeasible`, `isNLNCFeasible_iff`, `IsLFTauFeasible`, `isLFTauFeasible_iff`,
  `IsNLFTauFeasible`, `isNLFTauFeasible_iff`, `IsLFTraFeasible`, `isLFTraFeasible_iff`,
  `IsNLFTraFeasible`, `isNLFTraFeasible_iff`.
- **Dominance and monotonicity**: `IsP1Feasible.mono_sigma`, `IsP2Feasible.mono_sigma`,
  `IsP1Feasible.mono_etaMax`, `IsP2Feasible.mono_etaMax`, `IsLNCFeasible.isP1Feasible`,
  `IsNLNCFeasible.isP2Feasible`, `IsLFTauFeasible.isP1Feasible`, `IsNLFTauFeasible.isP2Feasible`,
  `IsLFTraFeasible.isP1Feasible`, `IsNLFTraFeasible.isP2Feasible`,
  `lnc_cache_constraint_independent_of_S`, `leh_dominates_nleh_of_efficiency_bound`.
- **Section V numerical geometry witness**: `simSourcePos`, `simSourcePos_def`, `simDestPos`,
  `simDestPos_def`, `simInitPos`, `simInitPos_def`, `simFinalPos`, `simFinalPos_def`,
  `simMidpointPos`, `simMidpointPos_def`, `exists_section5_geometry_p1_and_p2_feasible`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Section V (lines 790–814 and 825–870) and Table I:
  `IsLNCFeasible` through `exists_section5_geometry_p1_and_p2_feasible`.

## Implementation notes

- Table I (line 810) prints `LFTra` in the Notation column for the
  `NLEH model-based fixed trajectory` scheme, whereas line 792 calls it `NLFTra`;
  `IsNLFTraFeasible` follows the line 792 `NLFTra` naming.
- Line 792 writes `${\bw}_s=[5 m,0]^T$ and ${\bw}_s=[15 m,0]^T$` for the source and destination
  positions; `simSourcePos` and `simDestPos` assign `vec2 5 0` and `vec2 15 0`, respectively, with
  midpoint `simMidpointPos = vec2 10 0`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_07955

section BenchmarkPredicates

/-- Feasibility predicate for the LEH model-based no-caching benchmark (`LNC`), obtained from
`\mathcal{P}_1` by setting the caching coefficient `σ = 0`. -/
def IsLNCFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
    (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsP1Feasible B δt ω0 Θ Ps Pc μ α H 0 S Vmax ηmax ws wd qI qF q η τ

/-- Characterization of `IsLNCFeasible`. -/
@[simp, grind =]
theorem isLNCFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsLNCFeasible B δt ω0 Θ Ps Pc μ α H S Vmax ηmax ws wd qI qF q η τ ↔
      IsP1Feasible B δt ω0 Θ Ps Pc μ α H 0 S Vmax ηmax ws wd qI qF q η τ := Iff.rfl

/-- Feasibility predicate for the NLEH model-based no-caching benchmark (`NLNC`), obtained from
`\mathcal{P}_2` by setting the caching coefficient `σ = 0`. -/
def IsNLNCFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
    (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H 0 S Vmax ηmax ws wd qI qF q η τ

/-- Characterization of `IsNLNCFeasible`. -/
@[simp, grind =]
theorem isNLNCFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsNLNCFeasible B δt ω0 Θ Ps Pc Ξ β ν α H S Vmax ηmax ws wd qI qF q η τ ↔
      IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H 0 S Vmax ηmax ws wd qI qF q η τ := Iff.rfl

/-- Feasibility predicate for the LEH fixed-DTS-ratio benchmark (`LFTau`), restricting
`\mathcal{P}_1` to `τ n = 1 / 2` in every slot. -/
def IsLFTauFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
    (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ∧ ∀ n : Fin N, τ n = 1 / 2

/-- Characterization of `IsLFTauFeasible`. -/
@[simp, grind =]
theorem isLFTauFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsLFTauFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ∧
        ∀ n : Fin N, τ n = 1 / 2 := Iff.rfl

/-- Feasibility predicate for the NLEH fixed-DTS-ratio benchmark (`NLFTau`), restricting
`\mathcal{P}_2` to `τ n = 1 / 2` in every slot. -/
def IsNLFTauFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ∧
    ∀ n : Fin N, τ n = 1 / 2

/-- Characterization of `IsNLFTauFeasible`. -/
@[simp, grind =]
theorem isNLFTauFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsNLFTauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ∧
        ∀ n : Fin N, τ n = 1 / 2 := Iff.rfl

/-- Feasibility predicate for the LEH fixed-trajectory benchmark (`LFTra`), restricting
`\mathcal{P}_1` to a prescribed trajectory `qFixed`. -/
def IsLFTraFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
    (qFixed q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ∧ q = qFixed

/-- Characterization of `IsLFTraFeasible`. -/
@[simp, grind =]
theorem isLFTraFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (qFixed q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsLFTraFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qFixed q η τ ↔
      IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ∧ q = qFixed := Iff.rfl

/-- Feasibility predicate for the NLEH fixed-trajectory benchmark (`NLFTra`), restricting
`\mathcal{P}_2` to a prescribed trajectory `qFixed`. -/
def IsNLFTraFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (qFixed q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ∧ q = qFixed

/-- Characterization of `IsNLFTraFeasible`. -/
@[simp, grind =]
theorem isNLFTraFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (qFixed q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsNLFTraFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF qFixed q η τ ↔
      IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ∧ q = qFixed :=
  Iff.rfl

end BenchmarkPredicates

section DominanceAndMonotonicity

/-- Increasing the caching coefficient `σ₁ ≤ σ₂` with non-negative demand `0 ≤ S` preserves
feasibility for `\mathcal{P}_1`. -/
theorem IsP1Feasible.mono_sigma {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ₁ σ₂ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ₁ S Vmax ηmax ws wd qI qF q η τ)
    (hσ : σ₁ ≤ σ₂) (hS : 0 ≤ S) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ₂ S Vmax ηmax ws wd qI qF q η τ := by
  rw [isP1Feasible_iff] at h ⊢
  rcases h with ⟨hc, hd, he, hq, hτ, hη⟩
  rw [isCacheFeasible_iff] at hc ⊢
  refine ⟨hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hσ hS)), hd, he, hq, hτ, hη⟩

/-- Increasing the caching coefficient `σ₁ ≤ σ₂` with non-negative demand `0 ≤ S` preserves
feasibility for `\mathcal{P}_2`. -/
theorem IsP2Feasible.mono_sigma {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ₁ σ₂ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ₁ S Vmax ηmax ws wd qI qF q η τ)
    (hσ : σ₁ ≤ σ₂) (hS : 0 ≤ S) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ₂ S Vmax ηmax ws wd qI qF q η τ := by
  rw [isP2Feasible_iff] at h ⊢
  rcases h with ⟨hc, hd, he, hq, hτ, hη⟩
  rw [isCacheFeasible_iff] at hc ⊢
  refine ⟨hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hσ hS)), hd, he, hq, hτ, hη⟩

/-- Increasing the backscatter ceiling `ηmax₁ ≤ ηmax₂ < 1` preserves feasibility for
`\mathcal{P}_1`. -/
theorem IsP1Feasible.mono_etaMax {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax₁ ηmax₂ : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax₁ ws wd qI qF q η τ)
    (hη : ηmax₁ ≤ ηmax₂) (hηlt : ηmax₂ < 1) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax₂ ws wd qI qF q η τ := by
  rw [isP1Feasible_iff] at h ⊢
  rcases h with ⟨hc, hd, he, hq, hτ, hηbox⟩
  rw [isBackscatterBoxFeasible_iff] at hηbox ⊢
  rcases hηbox with ⟨⟨hpos, _⟩, hbounds⟩
  exact ⟨hc, hd, he, hq, hτ, ⟨⟨hpos.trans_le hη, hηlt⟩,
    fun n ↦ ⟨(hbounds n).1, (hbounds n).2.trans hη⟩⟩⟩

/-- Increasing the backscatter ceiling `ηmax₁ ≤ ηmax₂ < 1` preserves feasibility for
`\mathcal{P}_2`. -/
theorem IsP2Feasible.mono_etaMax {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax₁ ηmax₂ : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax₁ ws wd qI qF q η τ)
    (hη : ηmax₁ ≤ ηmax₂) (hηlt : ηmax₂ < 1) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax₂ ws wd qI qF q η τ := by
  rw [isP2Feasible_iff] at h ⊢
  rcases h with ⟨hc, hd, he, hq, hτ, hηbox⟩
  rw [isBackscatterBoxFeasible_iff] at hηbox ⊢
  rcases hηbox with ⟨⟨hpos, _⟩, hbounds⟩
  exact ⟨hc, hd, he, hq, hτ, ⟨⟨hpos.trans_le hη, hηlt⟩,
    fun n ↦ ⟨(hbounds n).1, (hbounds n).2.trans hη⟩⟩⟩

/-- Any `LNC`-feasible configuration is feasible for `\mathcal{P}_1` whenever `0 ≤ σ` and
`0 ≤ S`. -/
theorem IsLNCFeasible.isP1Feasible {N : ℕ} {B δt ω0 Θ Ps Pc μ α H S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsLNCFeasible B δt ω0 Θ Ps Pc μ α H S Vmax ηmax ws wd qI qF q η τ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS : 0 ≤ S) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ := by
  rw [isLNCFeasible_iff] at h
  exact h.mono_sigma hσ hS

/-- Any `NLNC`-feasible configuration is feasible for `\mathcal{P}_2` whenever `0 ≤ σ` and
`0 ≤ S`. -/
theorem IsNLNCFeasible.isP2Feasible {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsNLNCFeasible B δt ω0 Θ Ps Pc Ξ β ν α H S Vmax ηmax ws wd qI qF q η τ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS : 0 ≤ S) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ := by
  rw [isNLNCFeasible_iff] at h
  exact h.mono_sigma hσ hS

/-- Any `LFTau`-feasible configuration is feasible for `\mathcal{P}_1`. -/
theorem IsLFTauFeasible.isP1Feasible {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsLFTauFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ :=
  h.1

/-- Any `NLFTau`-feasible configuration is feasible for `\mathcal{P}_2`. -/
theorem IsNLFTauFeasible.isP2Feasible {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsNLFTauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ :=
  h.1

/-- Any `LFTra`-feasible configuration is feasible for `\mathcal{P}_1`. -/
theorem IsLFTraFeasible.isP1Feasible {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {qFixed q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsLFTraFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qFixed q η τ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ :=
  h.1

/-- Any `NLFTra`-feasible configuration is feasible for `\mathcal{P}_2`. -/
theorem IsNLFTraFeasible.isP2Feasible {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {qFixed q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ}
    (h : IsNLFTraFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF qFixed q η τ) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ :=
  h.1

/-- In the no-caching regime (`σ = 0`), the cache constraint reduces to `totalThroughput ≤
totalUplinkData`, independent of the demanded data `S`. -/
theorem lnc_cache_constraint_independent_of_S {N : ℕ} (B δt ω0 Θ Ps α H S : ℝ)
    (ws wd : HorizPos) (τ η : Fin N → ℝ) (q : Fin N → HorizPos) :
    IsCacheFeasible B δt ω0 Θ Ps α H 0 S ws wd τ η q ↔
      totalThroughput B δt Θ Ps α H ws wd τ η q ≤ totalUplinkData B δt ω0 Ps α H ws τ q := by
  rw [isCacheFeasible_iff, zero_mul, add_zero]

/-- Whenever the NLEH harvested power along the active trajectory slots does not exceed the
corresponding LEH harvested power `μ * Prx`, any `\mathcal{P}_2`-feasible configuration is also
`\mathcal{P}_1`-feasible. -/
theorem leh_dominates_nleh_of_efficiency_bound {N : ℕ}
    {B δt ω0 Θ Ps Pc μ Ξ β ν α H σ S Vmax ηmax : ℝ} {ws wd qI qF : HorizPos}
    {q : Fin (N + 1) → HorizPos} {η τ : Fin N → ℝ} (hδt : 0 ≤ δt)
    (h : IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ)
    (hpow : ∀ n : Fin N,
      nlehHarvestedPower Ξ β ν (Ps * ω0 / (H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2)) ≤
        μ * (Ps * ω0 / (H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2))) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ := by
  rw [isP2Feasible_iff] at h
  rw [isP1Feasible_iff]
  rcases h with ⟨hc, hd, he, hq, hτ, hη⟩
  refine ⟨hc, hd, ?_, hq, hτ, hη⟩
  rw [isCumulativeNLEHEnergyFeasible_iff] at he
  rw [isCumulativeLEHEnergyFeasible_iff]
  rw [isDTSBoxFeasible_iff] at hτ
  intro n
  refine (he n).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [nlehHarvestedEnergy_eq_mul_nlehHarvestedPower, lehHarvestedEnergy_def]
  have h1τ : 0 ≤ 1 - τ i := sub_nonneg.mpr (hτ i).2
  have hmul := mul_le_mul_of_nonneg_left (hpow i) (mul_nonneg h1τ hδt)
  have heq :
      (1 - τ i) * δt * (μ * (Ps * ω0 / (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2))) =
        μ * (1 - τ i) * δt * ω0 * Ps /
          (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2) := by ring
  rwa [heq] at hmul

end DominanceAndMonotonicity

section Section5Geometry

/-- Source horizontal location `w_s = [5, 0]^T` from Section V. -/
noncomputable def simSourcePos : HorizPos := vec2 5 0

/-- Unfolding lemma for `simSourcePos`. -/
theorem simSourcePos_def : simSourcePos = vec2 5 0 := by rfl

/-- Destination horizontal location `w_d = [15, 0]^T` from Section V. -/
noncomputable def simDestPos : HorizPos := vec2 15 0

/-- Unfolding lemma for `simDestPos`. -/
theorem simDestPos_def : simDestPos = vec2 15 0 := by rfl

/-- Initial UAV horizontal location `q_I = [0, 10]^T` from Section V. -/
noncomputable def simInitPos : HorizPos := vec2 0 10

/-- Unfolding lemma for `simInitPos`. -/
theorem simInitPos_def : simInitPos = vec2 0 10 := by rfl

/-- Final UAV horizontal location `q_F = [20, 10]^T` from Section V. -/
noncomputable def simFinalPos : HorizPos := vec2 20 10

/-- Unfolding lemma for `simFinalPos`. -/
theorem simFinalPos_def : simFinalPos = vec2 20 10 := by rfl

/-- Midpoint `q_mid = [10, 0]^T` between `w_s` and `w_d` used by the `LFTra`/`NLFTra`
benchmark. -/
noncomputable def simMidpointPos : HorizPos := vec2 10 0

/-- Unfolding lemma for `simMidpointPos`. -/
theorem simMidpointPos_def : simMidpointPos = vec2 10 0 := by rfl

private lemma thetaFactor_one_one_bounds :
    1 / 3 < thetaFactor 1 1 ∧ thetaFactor 1 1 < 1 := by
  rw [thetaFactor_def]
  have hE_pos : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hE_lt : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hexp_lt : Real.exp (-Real.eulerMascheroniConstant) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_gt : 1 / 3 < Real.exp (-Real.eulerMascheroniConstant) := by
    linarith [Real.add_one_le_exp (-Real.eulerMascheroniConstant)]
  simp only [one_pow, mul_one, div_one]
  exact ⟨hexp_gt, hexp_lt⟩

/-- Joint multi-slot (`N = 2`) intended-domain feasibility witness on the exact Section V
horizontal geometry, simultaneously inhabiting `IsP1Feasible`, `IsP2Feasible`, `IsLFTraFeasible`,
and `IsNLFTraFeasible` with strictly positive throughput. -/
theorem exists_section5_geometry_p1_and_p2_feasible :
    ∃ (B δt ω0 Θ Ps Pc μ Ξ β ν σ S Vmax ηmax : ℝ)
      (q : Fin 3 → HorizPos) (η τ : Fin 2 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < Θ ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < μ ∧ 0 < Ξ ∧ 0 < β ∧ 0 < ν ∧
        0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ ηmax = 1 / 2 ∧
        q 0 = simInitPos ∧ q 1 = simMidpointPos ∧ q 2 = simFinalPos ∧
        IsP1Feasible B δt ω0 Θ Ps Pc μ 2 10 σ S Vmax ηmax
          simSourcePos simDestPos simInitPos simFinalPos q η τ ∧
        IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν 2 10 σ S Vmax ηmax
          simSourcePos simDestPos simInitPos simFinalPos q η τ ∧
        IsLFTraFeasible B δt ω0 Θ Ps Pc μ 2 10 σ S Vmax ηmax
          simSourcePos simDestPos simInitPos simFinalPos q q η τ ∧
        IsNLFTraFeasible B δt ω0 Θ Ps Pc Ξ β ν 2 10 σ S Vmax ηmax
          simSourcePos simDestPos simInitPos simFinalPos q q η τ ∧
        0 < totalThroughput B δt Θ Ps 2 10 simSourcePos simDestPos τ η (activeSlotPos q) := by
  let q : Fin 3 → HorizPos := ![simInitPos, simMidpointPos, simFinalPos]
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let τ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Θ : ℝ := thetaFactor 1 1
  have hΘ : 1 / 3 < Θ ∧ Θ < 1 := thetaFactor_one_one_bounds
  have hΘ_pos : 0 < Θ := by linarith [hΘ.1]
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hns0 : ‖activeSlotPos q 0 - simSourcePos‖ ^ 2 = 25 := by
    rw [activeSlotPos_apply]
    change ‖vec2 10 0 - vec2 5 0‖ ^ 2 = 25
    rw [norm_sq_vec2_sub]
    norm_num
  have hnd0 : ‖activeSlotPos q 0 - simDestPos‖ ^ 2 = 25 := by
    rw [activeSlotPos_apply]
    change ‖vec2 10 0 - vec2 15 0‖ ^ 2 = 25
    rw [norm_sq_vec2_sub]
    norm_num
  have hns1 : ‖activeSlotPos q 1 - simSourcePos‖ ^ 2 = 325 := by
    rw [activeSlotPos_apply]
    change ‖vec2 20 10 - vec2 5 0‖ ^ 2 = 325
    rw [norm_sq_vec2_sub]
    norm_num
  have hnd1 : ‖activeSlotPos q 1 - simDestPos‖ ^ 2 = 125 := by
    rw [activeSlotPos_apply]
    change ‖vec2 20 10 - vec2 15 0‖ ^ 2 = 125
    rw [norm_sq_vec2_sub]
    norm_num
  have hnorm_le : ∀ n : Fin 2, ‖activeSlotPos q n - simSourcePos‖ ^ 2 ≤ 325 :=
    Fin.cases (by linarith [hns0]) fun k ↦ by rw [Fin.eq_zero k]; exact hns1.le
  have hcache :
      IsCacheFeasible 1000000 1 1 Θ 5 2 10 (1 / 2) 1 simSourcePos simDestPos τ η
        (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_def, totalUplinkData_def]
    have hsum :
        ∑ n : Fin 2, τ n * 1 * Real.logb 2
            (1 + Θ * η n * 5 /
              ((10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) ^ ((2 : ℝ) / 2) *
                (10 ^ 2 + ‖activeSlotPos q n - simDestPos‖ ^ 2) ^ ((2 : ℝ) / 2))) ≤
          ∑ n : Fin 2, τ n * 1 * Real.logb 2
            (1 + 1 * 5 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) ^ ((2 : ℝ) / 2)) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [hpow2, Real.rpow_one, Real.rpow_one]
      have hds_pos : 0 < 10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2 := by positivity
      have hdd_ge : 1 ≤ 10 ^ 2 + ‖activeSlotPos q n - simDestPos‖ ^ 2 := by
        linarith [sq_nonneg ‖activeSlotPos q n - simDestPos‖]
      have hηn : η n = 1 / 4 := rfl
      have hnum_nn : 0 ≤ Θ * η n * 5 := by rw [hηn]; linarith [hΘ.1]
      have hnum_le : Θ * η n * 5 ≤ 1 * 5 := by rw [hηn]; linarith [hΘ.2]
      have hfrac_le :
          Θ * η n * 5 /
              ((10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) *
                (10 ^ 2 + ‖activeSlotPos q n - simDestPos‖ ^ 2)) ≤
            1 * 5 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) := by
        calc
          Θ * η n * 5 /
              ((10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) *
                (10 ^ 2 + ‖activeSlotPos q n - simDestPos‖ ^ 2))
              ≤ Θ * η n * 5 /
                  ((10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) * 1) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity)
              (mul_le_mul_of_nonneg_left hdd_ge hds_pos.le)
          _ = Θ * η n * 5 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) := by rw [mul_one]
          _ ≤ 1 * 5 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) :=
            div_le_div_of_nonneg_right hnum_le hds_pos.le
      have hden_pos :
          0 < (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) *
            (10 ^ 2 + ‖activeSlotPos q n - simDestPos‖ ^ 2) :=
        mul_pos hds_pos (by linarith)
      have hpos1 :
          0 < 1 + Θ * η n * 5 /
            ((10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) *
              (10 ^ 2 + ‖activeSlotPos q n - simDestPos‖ ^ 2)) := by
        linarith [div_nonneg hnum_nn hden_pos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le one_lt_two hpos1 (add_le_add le_rfl hfrac_le))
        (by norm_num [τ])
    linarith
  have hdemand :
      IsDemandFeasible 1000000 1 Θ 5 2 10 1 simSourcePos simDestPos τ η (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_def, Fin.sum_univ_two, hpow2]
    simp only [Real.rpow_one, τ, mul_one]
    have hx_gt :
        (1 : ℝ) / 37500 < Θ * η 0 * 5 /
          ((10 ^ 2 + ‖activeSlotPos q 0 - simSourcePos‖ ^ 2) *
            (10 ^ 2 + ‖activeSlotPos q 0 - simDestPos‖ ^ 2)) := by
      rw [hns0, hnd0]; norm_num [η]; linarith [hΘ.1]
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlog0 :
        1 / 37501 < Real.logb 2 (1 + Θ * η 0 * 5 /
          ((10 ^ 2 + ‖activeSlotPos q 0 - simSourcePos‖ ^ 2) *
            (10 ^ 2 + ‖activeSlotPos q 0 - simDestPos‖ ^ 2))) := by
      have hpos : 0 < 1 + (1 : ℝ) / 37500 := by norm_num
      have hinv : 1 - 1 / (1 + (1 : ℝ) / 37500) = 1 / 37501 := by norm_num
      have hle_log : 1 / 37501 ≤ Real.log (1 + (1 : ℝ) / 37500) := by
        have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
        rw [Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub] at h
        linarith
      have hlogb_ge : 1 / 37501 < Real.logb 2 (1 + (1 : ℝ) / 37500) := by
        rw [← Real.log_div_log]
        exact (lt_div_iff₀ (Real.log_pos one_lt_two)).mpr
          (by nlinarith [Real.log_pos one_lt_two])
      refine hlogb_ge.trans (Real.logb_lt_logb one_lt_two hpos (by linarith))
    have hlog1 :
        0 ≤ Real.logb 2 (1 + Θ * η 1 * 5 /
          ((10 ^ 2 + ‖activeSlotPos q 1 - simSourcePos‖ ^ 2) *
            (10 ^ 2 + ‖activeSlotPos q 1 - simDestPos‖ ^ 2))) := by
      rw [hns1, hnd1]; norm_num [η]
      exact Real.logb_nonneg one_lt_two (by linarith [hΘ.1])
    linarith
  have htraj : IsTrajectoryFeasible q simInitPos simFinalPos 20 1 := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨fun n ↦ ?_, rfl, rfl⟩
    rw [maxStepDist_def, mul_one]
    refine Fin.cases ?_ ?_ n
    · have hstep : ‖q 1 - q 0‖ ^ 2 = 200 := by
        change ‖vec2 10 0 - vec2 0 10‖ ^ 2 = 200
        rw [norm_sq_vec2_sub]
        norm_num
      change ‖q 1 - q 0‖ ≤ 20
      nlinarith [norm_nonneg (q 1 - q 0)]
    · intro k
      rw [Fin.eq_zero k]
      have hstep : ‖q 2 - q 1‖ ^ 2 = 200 := by
        change ‖vec2 20 10 - vec2 10 0‖ ^ 2 = 200
        rw [norm_sq_vec2_sub]
        norm_num
      change ‖q 2 - q 1‖ ≤ 20
      nlinarith [norm_nonneg (q 2 - q 1)]
  have hτ : IsDTSBoxFeasible τ := (isDTSBoxFeasible_iff τ).mpr fun _ ↦ by norm_num [τ]
  have hη : IsBackscatterBoxFeasible (1 / 2) η :=
    (isBackscatterBoxFeasible_iff (1 / 2) η).mpr
      ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η]⟩
  have hleh :
      IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) 1 (1 / 1000000) (9 / 10) 5 1 2 10
        simSourcePos := by
    refine IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible
      ((isSlotLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [backcomEnergyConsumption_def, lehHarvestedEnergy_def, hpow2, Real.rpow_one]
    have hden_le : 10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2 ≤ 425 := by
      linarith [hnorm_le n]
    have hden_pos : 0 < 10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2 := by positivity
    have hτn : τ n = 1 / 2 := rfl
    rw [hτn]
    have hdiv : (9 : ℝ) / 1700 ≤
        (9 / 10) * (1 - 1 / 2) * 1 * 1 * 5 /
          (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) := by
      calc (9 : ℝ) / 1700 = (9 / 4) / 425 := by norm_num
        _ ≤ (9 / 4) / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
        _ = (9 / 10) * (1 - 1 / 2) * 1 * 1 * 5 /
              (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) := by ring
    linarith
  have hnleh :
      IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) 1 (1 / 1000000)
        (28 / 10000) 1500 (22 / 10000) 5 1 2 10 simSourcePos := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1φ_pos : 0 < 1 - nlehOffset 1500 (22 / 10000) :=
      one_sub_nlehOffset_pos 1500 (22 / 10000)
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [h3]; nlinarith
    have he33 : (8 : ℝ) ≤ Real.exp (1500 * (22 / 10000)) :=
      he3.trans (Real.exp_le_exp.mpr (by norm_num))
    have hφ_le : nlehOffset 1500 (22 / 10000) ≤ 1 / 9 := by
      rw [nlehOffset_def]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine IsSlotNLEHEnergyFeasible.isCumulativeNLEHEnergyFeasible
      ((isSlotNLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_mul_nlehHarvestedPower,
      nlehHarvestedPower_def, hpow2, Real.rpow_one]
    have hden_le : 10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2 ≤ 425 := by
      linarith [hnorm_le n]
    have hden_pos : 0 < 10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2 := by positivity
    have hprx_ge : (1 : ℝ) / 100 ≤
        5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) := by
      calc (1 : ℝ) / 100 ≤ 5 / 425 := by norm_num
        _ ≤ 5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2) := by
          rw [mul_one]; exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    have hexp_le :
        Real.exp (-1500 * (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
            1500 * (22 / 10000)) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_term_le :
        Real.exp (-1500 * (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
            1500 * (22 / 10000)) ≤ 1 / 8 := by
      refine hexp_le.trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he3
    have hsig_ge :
        (8 : ℝ) / 9 ≤ 1 / (1 + Real.exp (-1500 *
            (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
            1500 * (22 / 10000))) := by
      calc (8 : ℝ) / 9 = 1 / (9 / 8) := by norm_num
        _ ≤ 1 / (1 + Real.exp (-1500 *
            (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
            1500 * (22 / 10000))) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcoeff_ge : (1 : ℝ) ≤ 1 / (1 - nlehOffset 1500 (22 / 10000)) := by
      rw [le_div_iff₀ h1φ_pos, one_mul]; linarith [nlehOffset_pos 1500 (22 / 10000)]
    have hpow_ge :
        (7 : ℝ) / 9 ≤
          1 / (1 - nlehOffset 1500 (22 / 10000)) *
            (1 / (1 + Real.exp (-1500 *
              (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
              1500 * (22 / 10000))) - nlehOffset 1500 (22 / 10000)) := by
      calc (7 : ℝ) / 9 = 1 * (7 / 9) := (one_mul _).symm
        _ ≤ 1 / (1 - nlehOffset 1500 (22 / 10000)) *
              (1 / (1 + Real.exp (-1500 *
                (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
                1500 * (22 / 10000))) - nlehOffset 1500 (22 / 10000)) :=
          mul_le_mul hcoeff_ge (by linarith) (by norm_num) (by positivity)
    have hτn : τ n = 1 / 2 := rfl
    have hmul_pow :
        (28 : ℝ) / 10000 * (7 / 9) ≤
          (28 / 10000 / (1 - nlehOffset 1500 (22 / 10000))) *
            (1 / (1 + Real.exp (-1500 *
              (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
              1500 * (22 / 10000))) - nlehOffset 1500 (22 / 10000)) := by
      have heq :
          (28 / 10000 / (1 - nlehOffset 1500 (22 / 10000))) *
              (1 / (1 + Real.exp (-1500 *
                (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
                1500 * (22 / 10000))) - nlehOffset 1500 (22 / 10000)) =
            (28 / 10000) * (1 / (1 - nlehOffset 1500 (22 / 10000)) *
              (1 / (1 + Real.exp (-1500 *
                (5 * 1 / (10 ^ 2 + ‖activeSlotPos q n - simSourcePos‖ ^ 2)) +
                1500 * (22 / 10000))) - nlehOffset 1500 (22 / 10000))) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
    rw [hτn]
    have hnum_le : (1 / 2 : ℝ) * 1 * (1 / 1000000) ≤ (1 - 1 / 2) * 1 * ((28 / 10000) * (7 / 9)) :=
      by norm_num
    exact hnum_le.trans (mul_le_mul_of_nonneg_left hmul_pow (by norm_num))
  have hP1 :
      IsP1Feasible 1000000 1 1 Θ 5 (1 / 1000000) (9 / 10) 2 10 (1 / 2) 1 20 (1 / 2)
        simSourcePos simDestPos simInitPos simFinalPos q η τ :=
    (isP1Feasible_iff ..).mpr ⟨hcache, hdemand, hleh, htraj, hτ, hη⟩
  have hP2 :
      IsP2Feasible 1000000 1 1 Θ 5 (1 / 1000000) (28 / 10000) 1500 (22 / 10000) 2 10 (1 / 2) 1
        20 (1 / 2) simSourcePos simDestPos simInitPos simFinalPos q η τ :=
    (isP2Feasible_iff ..).mpr ⟨hcache, hdemand, hnleh, htraj, hτ, hη⟩
  have hpos_tp :
      0 < totalThroughput 1000000 1 Θ 5 2 10 simSourcePos simDestPos τ η (activeSlotPos q) := by
    rw [isDemandFeasible_iff] at hdemand
    linarith
  exact ⟨1000000, 1, 1, Θ, 5, 1 / 1000000, 9 / 10, 28 / 10000, 1500, 22 / 10000, 1 / 2, 1, 20,
    1 / 2, q, η, τ, by norm_num, by norm_num, by norm_num, hΘ_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, rfl, rfl, rfl, hP1, hP2, ⟨hP1, rfl⟩, ⟨hP2, rfl⟩, hpos_tp⟩

end Section5Geometry

end Papers.arxiv_2011_07955
