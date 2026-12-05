module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushri Dixit, Mohamadreza Ahmadi, Joel W.
   Burdick, "Risk-Sensitive Motion Planning using Entropic Value-at-Risk", arXiv:2011.11211
   (v1), https://arxiv.org/abs/2011.11211. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ExponentialCone
public import PaperLib.Probability.Decision.RiskEnvelope.Examples

/-!
# Section II Preliminaries: Exponential Cones, KL Envelopes, CVaR, and EVaR

This module formalizes Section II of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick,
*Risk-Sensitive Motion Planning using Entropic Value-at-Risk*, European Control Conference
(ECC) 2021 (`arXiv:2011.11211v1`), under standard Lean axioms:

1. **Paper-convention primal and dual exponential cones**:
   - `Papers.arxiv_2011_11211.paperExpCone` and `Papers.arxiv_2011_11211.paperDualExpCone`
     align `(p, q, -δ) ∈ K_exp` (`t ≥ x ln(x/y) ⇔ (y, x, -t) ∈ K_exp`) with
     `ProperCone.exponentialCone` and `ProperCone.dualExponentialCone`.
2. **Continuous and discrete EVaR, KL risk envelopes, and risk hierarchy**:
   - `Papers.arxiv_2011_11211.measureKlEnvelope` and `Papers.arxiv_2011_11211.rvEVaR` capture
     the continuous KL risk envelope (Eq. (3)) and primal Chernoff EVaR functional (Eq. (2)).
   - `Papers.arxiv_2011_11211.finEVaR` and `Papers.arxiv_2011_11211.klConeEnvelope` formalize
     discrete EVaR, its primal Chernoff representation (`finEVaR_eq_iInf_chernoff`), its
     exponential-cone KL envelope (Eq. (4) with repaired radius `-Real.log (1 - α)`),
     coherence, the sound inequality chain `VaR ≤ CVaR ≤ EVaR ≤ max` and `E_p[X] ≤ CVaR`
     (Figure 2), and Ahmadi-Javid's risk-averse limit
     `lim_{α → 1⁻} EVaR_{1-α}(X) = max X`.
   - `Papers.arxiv_2011_11211.EvarDualCert` bundles the conic dual variables `(η, β, s, v, z)`
     shared across Section IV.

## Main declarations

* `Papers.arxiv_2011_11211.paperExpCone`, `Papers.arxiv_2011_11211.paperDualExpCone`
* `Papers.arxiv_2011_11211.measureKlEnvelope`, `Papers.arxiv_2011_11211.rvEVaR`,
  `Papers.arxiv_2011_11211.finEVaR`, `Papers.arxiv_2011_11211.klConeEnvelope`
* `Papers.arxiv_2011_11211.finEVaR_eq_iInf_chernoff`,
  `Papers.arxiv_2011_11211.klConeEnvelope_eq_ambiguitySet`,
  `Papers.arxiv_2011_11211.finVaR_le_finCVaR_le_finEVaR`,
  `Papers.arxiv_2011_11211.tendsto_finEVaR_nhdsWithin_one`
* `Papers.arxiv_2011_11211.EvarDualCert`

## Formalization Notes

* `root.tex` (`arXiv:2011.11211v1`), Section II (lines 127–197, Eqs. (1)–(4)) and Figure 2
  (line 289).
* In Eq. (4) (`root.tex:193`), the discrete KL bound is written `-\ln \alpha` rather than
  `-\ln(1 - \alpha)` (compare Eqs. (2)–(3), `root.tex:165, 179`); `klConeEnvelope` and
  `EvarDualCert.obj` use `-Real.log (1 - α)`, while `Papers/arxiv_2011_11211/Errata.lean` disproves
  the literal `-\ln \alpha` formula.
* In Figure 2 (`root.tex:289`), the caption states
  `\mathbb{E}(\zeta) \le \mathrm{VaR}_{1-\alpha}(\zeta)`, which does not hold in general;
  `finVaR_le_finCVaR_le_finEVaR` proves `VaR ≤ CVaR ≤ EVaR ≤ max` together with
  `E_p[X] ≤ CVaR`, while `Papers/arxiv_2011_11211/Errata.lean` disproves `E_p[X] ≤ VaR`.
-/

public section

namespace Papers.arxiv_2011_11211

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory.RiskEnvelope Set
open scoped BigOperators ENNReal Topology

/-! ### Paper-convention primal and dual exponential cones -/

/-- Coordinate-reversing continuous linear map `(r₀, r₁, r₂) ↦ (r₂, r₁, r₀)` on
`EuclideanSpace ℝ (Fin 3)` bridging `ProperCone.exponentialCone` with `(y, x, -t) ∈ K_exp`. -/
noncomputable def expCoordSwapCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toContinuousLinearEquiv

/-- Definitional unfolding of `expCoordSwapCLM`. -/
theorem expCoordSwapCLM_def :
    expCoordSwapCLM =
      ↑(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.swap (0 : Fin 3) 2)).toContinuousLinearEquiv := by
  rfl

@[simp, grind =]
lemma expCoordSwapCLM_expTriple (a b c : ℝ) :
    expCoordSwapCLM (ProperCone.expTriple a b c) = ProperCone.expTriple c b a := by
  ext i
  fin_cases i <;>
    simp [expCoordSwapCLM_def, ProperCone.expTriple_def, LinearIsometryEquiv.piLpCongrLeft,
      Equiv.swap_apply_def]

@[simp]
lemma expCoordSwapCLM_involutive (v : EuclideanSpace ℝ (Fin 3)) :
    expCoordSwapCLM (expCoordSwapCLM v) = v := by
  rw [ProperCone.eq_expTriple v, expCoordSwapCLM_expTriple, expCoordSwapCLM_expTriple]

/-- Primal exponential cone in the coordinate ordering `(p, q, r)` of `arXiv:2011.11211v1`, where
`(p, q, -δ) ∈ K_exp` encodes `q * log (q / p) ≤ δ`. -/
noncomputable def paperExpCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ProperCone.exponentialCone.comap expCoordSwapCLM

/-- Definitional unfolding of `paperExpCone`. -/
theorem paperExpCone_def :
    paperExpCone = ProperCone.exponentialCone.comap expCoordSwapCLM := by
  rfl

@[simp, grind =]
lemma mem_paperExpCone_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ paperExpCone ↔ expCoordSwapCLM v ∈ ProperCone.exponentialCone := by
  rfl

@[grind =]
lemma expTriple_mem_paperExpCone_iff {p q r : ℝ} :
    ProperCone.expTriple p q r ∈ paperExpCone ↔
      ProperCone.expTriple r q p ∈ ProperCone.exponentialCone := by
  rw [mem_paperExpCone_iff, expCoordSwapCLM_expTriple]

/-- Explicit coordinate characterization of `paperExpCone`. -/
theorem expTriple_mem_paperExpCone_explicit_iff {p q r : ℝ} :
    ProperCone.expTriple p q r ∈ paperExpCone ↔
      (0 < q ∧ q * Real.exp (r / q) ≤ p) ∨ (r ≤ 0 ∧ q = 0 ∧ 0 ≤ p) := by
  rw [expTriple_mem_paperExpCone_iff, ProperCone.expTriple_mem_exponentialCone_iff]

/-- Interior characterization for `paperExpCone`: `(p, q, r) ∈ interior K_exp` iff `0 < q` and
`q * exp (r / q) < p`. -/
@[simp, grind =]
theorem expTriple_mem_interior_paperExpCone_iff {p q r : ℝ} :
    ProperCone.expTriple p q r ∈ interior (paperExpCone : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 < q ∧ q * Real.exp (r / q) < p := by
  let e := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toHomeomorph
  have hpre : (paperExpCone : Set (EuclideanSpace ℝ (Fin 3))) =
      e ⁻¹' (ProperCone.exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) := rfl
  rw [hpre, ← e.preimage_interior, Set.mem_preimage]
  change expCoordSwapCLM (ProperCone.expTriple p q r) ∈
    interior (ProperCone.exponentialCone : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
  rw [expCoordSwapCLM_expTriple, ProperCone.expTriple_mem_interior_exponentialCone_iff]

/-- Exact KL-epigraph characterization `klTerm q p ≤ δ ↔ (p, q, -δ) ∈ paperExpCone` across both
`q > 0` and the boundary ray `q = 0` when `0 < p` and `0 ≤ q`. -/
theorem klTerm_le_iff_mem_paperExpCone {p q δ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    klTerm q p ≤ δ ↔ ProperCone.expTriple p q (-δ) ∈ paperExpCone := by
  rw [expTriple_mem_paperExpCone_iff]
  rcases hq.eq_or_lt with rfl | hq_pos
  · rw [klTerm_zero, ProperCone.zero_relEntropy_iff_expTriple_mem_exponentialCone hp.le]
  · rw [klTerm_of_pos hq_pos,
      ProperCone.relEntropy_le_iff_expTriple_mem_exponentialCone hq_pos hp]

/-- Dual exponential cone `(K_exp)_*` in the paper's `(s, v, z)` coordinate convention. -/
noncomputable def paperDualExpCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ProperCone.dualExponentialCone.comap expCoordSwapCLM

/-- Definitional unfolding of `paperDualExpCone`. -/
theorem paperDualExpCone_def :
    paperDualExpCone = ProperCone.dualExponentialCone.comap expCoordSwapCLM := by
  rfl

@[simp, grind =]
lemma mem_paperDualExpCone_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ paperDualExpCone ↔ expCoordSwapCLM w ∈ ProperCone.dualExponentialCone := by
  rfl

@[grind =]
lemma expTriple_mem_paperDualExpCone_iff {s v z : ℝ} :
    ProperCone.expTriple s v z ∈ paperDualExpCone ↔
      ProperCone.expTriple z v s ∈ ProperCone.dualExponentialCone := by
  rw [mem_paperDualExpCone_iff, expCoordSwapCLM_expTriple]

/-- Explicit coordinate characterization of `paperDualExpCone`. -/
theorem expTriple_mem_paperDualExpCone_explicit_iff {s v z : ℝ} :
    ProperCone.expTriple s v z ∈ paperDualExpCone ↔
      (z < 0 ∧ 0 ≤ s ∧ -z * Real.exp (v / z - 1) ≤ s) ∨ (z = 0 ∧ 0 ≤ v ∧ 0 ≤ s) := by
  rw [expTriple_mem_paperDualExpCone_iff, ProperCone.expTriple_mem_dualExponentialCone_iff]

/-- Pairing nonnegativity between `paperExpCone` and `paperDualExpCone`: if `(p, q, r) ∈ K_exp`
and `(s, v, z) ∈ (K_exp)_*`, then `0 ≤ p * s + q * v + r * z`. -/
theorem inner_nonneg_of_mem_paperExpCone_of_mem_paperDualExpCone {p q r s v z : ℝ}
    (hp : ProperCone.expTriple p q r ∈ paperExpCone)
    (hd : ProperCone.expTriple s v z ∈ paperDualExpCone) :
    0 ≤ p * s + q * v + r * z := by
  rw [expTriple_mem_paperExpCone_iff] at hp
  rw [expTriple_mem_paperDualExpCone_iff, ← ProperCone.innerDual_exponentialCone,
    ProperCone.mem_innerDual] at hd
  have h := hd hp
  rw [ProperCone.inner_expTriple] at h
  linarith

/-- Exact Hilbert inner-dual identification `(paperExpCone)^* = paperDualExpCone`. -/
theorem innerDual_paperExpCone :
    ProperCone.innerDual (paperExpCone : Set (EuclideanSpace ℝ (Fin 3))) = paperDualExpCone := by
  ext w
  rw [ProperCone.mem_innerDual, mem_paperDualExpCone_iff,
    ← ProperCone.innerDual_exponentialCone, ProperCone.mem_innerDual]
  constructor
  · intro hw u hu
    have hu' : expCoordSwapCLM u ∈ (paperExpCone : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [SetLike.mem_coe, mem_paperExpCone_iff, expCoordSwapCLM_involutive]
      exact hu
    have h := hw hu'
    rw [ProperCone.eq_expTriple u, ProperCone.eq_expTriple w] at h ⊢
    simp only [expCoordSwapCLM_expTriple, ProperCone.inner_expTriple] at h ⊢
    linarith
  · intro hw u hu
    rw [SetLike.mem_coe, mem_paperExpCone_iff] at hu
    have h := hw hu
    rw [ProperCone.eq_expTriple u, ProperCone.eq_expTriple w] at h ⊢
    simp only [expCoordSwapCLM_expTriple, ProperCone.inner_expTriple] at h ⊢
    linarith

/-! ### Continuous and discrete EVaR, KL risk envelopes, and coherent risk hierarchy -/

/-- Continuous KL-divergence ambiguity set `{Q ≪ P | D_KL(Q ‖ P) ≤ -ln(1 - α)}` (`root.tex:179`). -/
def measureKlEnvelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) :
    Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧
    InformationTheory.klDiv Q P ≤ ENNReal.ofReal (-Real.log (1 - α))}

/-- Definitional unfolding of `measureKlEnvelope`. -/
theorem measureKlEnvelope_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) :
    measureKlEnvelope P α = {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧
      InformationTheory.klDiv Q P ≤ ENNReal.ofReal (-Real.log (1 - α))} := by
  rfl

@[simp, grind =]
lemma mem_measureKlEnvelope_iff {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} {α : ℝ} :
    Q ∈ measureKlEnvelope P α ↔ IsProbabilityMeasure Q ∧ Q ≪ P ∧
      InformationTheory.klDiv Q P ≤ ENNReal.ofReal (-Real.log (1 - α)) := by
  rfl

/-- Measure-theoretic Entropic Value-at-Risk `EVaR_{1-α}(X) = inf_{z > 0} z⁻¹ ln(E[e^{X z}]/(1-α))`
in `EReal` (Eq. (2)), taking the infimum over `z > 0` for which `e^{X z}` is
`P`-integrable (returning `⊤` when no such `z` exists). -/
noncomputable def rvEVaR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ)
    (X : Ω → ℝ) : EReal :=
  ⨅ z : {z : ℝ // 0 < z ∧ Integrable (fun ω ↦ Real.exp (X ω * z)) P},
    ((z.1⁻¹ * Real.log ((∫ ω, Real.exp (X ω * z.1) ∂P) / (1 - α)) : ℝ) : EReal)

/-- Definitional unfolding of `rvEVaR`. -/
theorem rvEVaR_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvEVaR P α X =
      ⨅ z : {z : ℝ // 0 < z ∧ Integrable (fun ω ↦ Real.exp (X ω * z)) P},
        ((z.1⁻¹ * Real.log ((∫ ω, Real.exp (X ω * z.1) ∂P) / (1 - α)) : ℝ) : EReal) := by
  rfl

/-- When `e^{X z}` is not `P`-integrable for any `z > 0`, `rvEVaR P α X = ⊤`. -/
theorem rvEVaR_eq_top_of_forall_not_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (X : Ω → ℝ) (h : ∀ z : ℝ, 0 < z → ¬ Integrable (fun ω ↦ Real.exp (X ω * z)) P) :
    rvEVaR P α X = ⊤ := by
  have : IsEmpty {z : ℝ // 0 < z ∧ Integrable (fun ω ↦ Real.exp (X ω * z)) P} :=
    ⟨fun ⟨z, hz, hint⟩ ↦ h z hz hint⟩
  rw [rvEVaR_def, iInf_of_empty]

/-- Continuous weak duality: every probability measure `Q` in `measureKlEnvelope P α` satisfies
`E_Q[X] ≤ EVaR_{1-α}(X)` for bounded measurable `X` and `α ∈ (0, 1)`. -/
theorem integral_le_rvEVaR_of_mem_measureKlEnvelope {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hQ : Q ∈ measureKlEnvelope P α) {X : Ω → ℝ} (hXm : Measurable X)
    (hXb : ∃ M, ∀ ω, |X ω| ≤ M) :
    ((∫ ω, X ω ∂Q : ℝ) : EReal) ≤ rvEVaR P α X := by
  rw [mem_measureKlEnvelope_iff] at hQ
  rcases hQ with ⟨hQprob, _, hkl_le⟩
  rw [rvEVaR_def]
  refine le_iInf fun ⟨z, hz, _⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlog_nn : 0 ≤ -Real.log (1 - α) :=
    neg_nonneg.mpr (Real.log_nonpos h1α.le (by linarith [hα.1]))
  have hkl_top : InformationTheory.klDiv Q P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_real : (InformationTheory.klDiv Q P).toReal ≤ -Real.log (1 - α) := by
    have h := (ENNReal.toReal_le_toReal hkl_top ENNReal.ofReal_ne_top).mpr hkl_le
    rwa [ENNReal.toReal_ofReal hlog_nn] at h
  have hdv := ProbabilityTheory.entropicRisk_duality_le (P := P) (Q := Q) hz hXm hXb hkl_top
  rw [ProbabilityTheory.entropicRisk_apply] at hdv
  obtain ⟨_, hexp_int⟩ := ProbabilityTheory.integrable_exp_mul_of_measurable_of_bdd P z hXm hXb
  have hexp_pos : 0 < ∫ ω, Real.exp (z * X ω) ∂P := by
    refine (MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun ω ↦ (Real.exp_pos _).le) hexp_int).mpr ?_
    simp [Function.support]
  have hcomm : (∫ ω, Real.exp (X ω * z) ∂P) = ∫ ω, Real.exp (z * X ω) ∂P := by
    congr 1 with ω; ring_nf
  rw [hcomm, Real.log_div hexp_pos.ne' h1α.ne', mul_sub]
  have hmul : z⁻¹ * (InformationTheory.klDiv Q P).toReal ≤ z⁻¹ * (-Real.log (1 - α)) :=
    mul_le_mul_of_nonneg_left hkl_real (inv_nonneg.mpr hz.le)
  linarith

section DiscreteRisk

variable {J : Type*} [Fintype J]

/-- Discrete Entropic Value-at-Risk `EVaR_{1-α}(X)` on a finite scenario space `J` with nominal
distribution `p : J → ℝ`, backed by `ProbabilityTheory.RiskEnvelope.evarGenerator`. -/
noncomputable def finEVaR (p : J → ℝ) (α : ℝ) (X : J → ℝ) : ℝ :=
  riskMeasure (evarGenerator p α) X

/-- Definitional unfolding of `finEVaR`. -/
theorem finEVaR_def (p : J → ℝ) (α : ℝ) : finEVaR p α = riskMeasure (evarGenerator p α) := by
  rfl

@[simp, grind =]
lemma finEVaR_apply (p : J → ℝ) (α : ℝ) (X : J → ℝ) :
    finEVaR p α X = riskMeasure (evarGenerator p α) X := by
  rfl

/-- Discrete exponential-cone KL ambiguity set `\mathfrak{D}` (Eq. (4) with repaired
radius `-Real.log (1 - α)`):
`{q ∈ Δ_J | ∃ δ, ∑_j δ(j) ≤ -ln(1 - α) ∧ ∀ j, (p(j), q(j), -δ(j)) ∈ K_exp}`. -/
def klConeEnvelope (p : J → ℝ) (α : ℝ) : Set (J → ℝ) :=
  {q | IsProbDist q ∧ ∃ δ : J → ℝ, (∑ j, δ j) ≤ -Real.log (1 - α) ∧
    ∀ j, ProperCone.expTriple (p j) (q j) (-δ j) ∈ paperExpCone}

/-- Definitional unfolding of `klConeEnvelope`. -/
theorem klConeEnvelope_def (p : J → ℝ) (α : ℝ) :
    klConeEnvelope p α = {q | IsProbDist q ∧ ∃ δ : J → ℝ, (∑ j, δ j) ≤ -Real.log (1 - α) ∧
      ∀ j, ProperCone.expTriple (p j) (q j) (-δ j) ∈ paperExpCone} := by
  rfl

@[simp, grind =]
lemma mem_klConeEnvelope_iff {p : J → ℝ} {α : ℝ} {q : J → ℝ} :
    q ∈ klConeEnvelope p α ↔ IsProbDist q ∧ ∃ δ : J → ℝ, (∑ j, δ j) ≤ -Real.log (1 - α) ∧
      ∀ j, ProperCone.expTriple (p j) (q j) (-δ j) ∈ paperExpCone := by
  rfl

/-- Exact identification of `klConeEnvelope p α` with `ambiguitySet (evarGenerator p α)`. -/
theorem klConeEnvelope_eq_ambiguitySet {p : J → ℝ} (hp_pos : ∀ j, 0 < p j) (α : ℝ) :
    klConeEnvelope p α = ambiguitySet (evarGenerator p α) := by
  ext q
  rw [mem_klConeEnvelope_iff, mem_ambiguitySet_evarGenerator_iff]
  refine ⟨fun ⟨hq, δ, hsum, hcone⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hkl⟩ ↦ ⟨hq, fun j ↦ klTerm (q j) (p j),
    hkl, fun j ↦ (klTerm_le_iff_mem_paperExpCone (hp_pos j) (hq.nonneg j)).mp le_rfl⟩⟩
  have hle : ∀ j, klTerm (q j) (p j) ≤ δ j := fun j ↦
    (klTerm_le_iff_mem_paperExpCone (hp_pos j) (hq.nonneg j)).mpr (hcone j)
  exact (Finset.sum_le_sum fun j _ ↦ hle j).trans hsum

/-- Dual representation of discrete EVaR over `klConeEnvelope p α` (Eq. (2)). -/
theorem isGreatest_klConeEnvelope_finEVaR {p : J → ℝ} (hp : IsProbDist p) (hp_pos : ∀ j, 0 < p j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (X : J → ℝ) :
    IsGreatest ((fun q : J → ℝ ↦ ∑ j, q j * X j) '' klConeEnvelope p α) (finEVaR p α X) := by
  rw [klConeEnvelope_eq_ambiguitySet hp_pos α, finEVaR_apply]
  exact isGreatest_riskMeasure (isGenerator_evarGenerator hp hp_pos hα) X

/-- Primal Chernoff infimum representation of discrete EVaR (Eq. (2)). -/
theorem finEVaR_eq_iInf_chernoff {p : J → ℝ} (hp : IsProbDist p) (hp_pos : ∀ j, 0 < p j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (X : J → ℝ) :
    ((finEVaR p α X : ℝ) : EReal) =
      ⨅ z : {z : ℝ // 0 < z},
        ((z.1⁻¹ * Real.log ((∑ j, p j * Real.exp (X j * z.1)) / (1 - α)) : ℝ) : EReal) := by
  rw [finEVaR_apply, coe_riskMeasure_evarGenerator_eq_iInf_pos hp hp_pos hα X]
  let invEquiv : {z : ℝ // 0 < z} ≃ {lam : ℝ // 0 < lam} :=
    { toFun := fun z ↦ ⟨z.1⁻¹, inv_pos.mpr z.2⟩
      invFun := fun lam ↦ ⟨lam.1⁻¹, inv_pos.mpr lam.2⟩
      left_inv := fun z ↦ Subtype.ext (inv_inv z.1)
      right_inv := fun lam ↦ Subtype.ext (inv_inv lam.1) }
  rw [← invEquiv.iInf_comp]
  congr 1 with z
  congr 1
  dsimp [invEquiv]
  rw [div_eq_inv_mul]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_inv_eq_mul]

/-- Coherence (`IsCoherentRiskMeasure`) of `finEVaR p α` for `α ∈ (0, 1)`. -/
theorem isCoherentRiskMeasure_finEVaR {p : J → ℝ} (hp : IsProbDist p) (hp_pos : ∀ j, 0 < p j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsCoherentRiskMeasure (1 : J → ℝ) (finEVaR p α) := by
  rw [finEVaR_def]
  exact isCoherentRiskMeasure_riskMeasure (isGenerator_evarGenerator hp hp_pos hα)

/-- Inclusion of the CVaR density-ratio envelope inside the EVaR KL-divergence envelope. -/
theorem ambiguitySet_cvarGenerator_subset_evarGenerator [Nonempty J] {p : J → ℝ}
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ambiguitySet (cvarGenerator p α) ⊆ ambiguitySet (evarGenerator p α) := by
  intro q hq
  rw [mem_ambiguitySet_cvarGenerator_iff hp_pos hα] at hq
  rw [mem_ambiguitySet_evarGenerator_iff]
  refine ⟨hq.1, ?_⟩
  have hpt : ∀ j, klTerm (q j) (p j) ≤ q j * (-Real.log (1 - α)) := fun j ↦ by
    rcases (hq.1.nonneg j).eq_or_lt with h0 | hq_pos
    · rw [← h0, klTerm_zero, zero_mul]
    · rw [klTerm_of_pos hq_pos]
      have hrat : q j / p j ≤ (1 - α)⁻¹ := by
        rw [div_le_iff₀ (hp_pos j), ← div_eq_inv_mul]
        exact hq.2 j
      have hlog : Real.log (q j / p j) ≤ -Real.log (1 - α) := by
        calc Real.log (q j / p j)
            ≤ Real.log (1 - α)⁻¹ := Real.log_le_log (div_pos hq_pos (hp_pos j)) hrat
          _ = -Real.log (1 - α) := Real.log_inv (1 - α)
      exact mul_le_mul_of_nonneg_left hlog hq_pos.le
  calc ∑ j, klTerm (q j) (p j)
      ≤ ∑ j, q j * (-Real.log (1 - α)) := Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (∑ j, q j) * (-Real.log (1 - α)) := (Finset.sum_mul _ _ _).symm
    _ = -Real.log (1 - α) := by rw [hq.1.sum_eq_one, one_mul]

/-- Sound risk-measure hierarchy `VaR ≤ CVaR ≤ EVaR ≤ max` and `E_p[X] ≤ CVaR` for Figure 2
(`root.tex:289`, replacing `E_p[X] ≤ VaR` which is disproved in `Errata.lean`). -/
theorem finVaR_le_finCVaR_le_finEVaR [Nonempty J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (X : J → ℝ) :
    finVaR p α X ≤ finCVaR p α X ∧
      (∑ j, p j * X j) ≤ finCVaR p α X ∧
      finCVaR p α X ≤ finEVaR p α X ∧
      finEVaR p α X ≤ Finset.univ.sup' Finset.univ_nonempty X := by
  have hva_cva : finVaR p α X ≤ finCVaR p α X := by
    rw [finCVaR_of_mem_Ioo p hα X]
    have hnn : 0 ≤ (1 - α)⁻¹ * ∑ j, p j * max (X j - finVaR p α X) 0 :=
      mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j) (le_max_right _ _))
    linarith
  have hexp_cva : (∑ j, p j * X j) ≤ finCVaR p α X := by
    rw [← riskMeasure_cvarGenerator_eq_finCVaR hp hp_pos hα X]
    obtain ⟨_, hmax⟩ := isGreatest_riskMeasure (isGenerator_cvarGenerator hp hp_pos hα) X
    refine hmax ⟨p, ?_, rfl⟩
    rw [mem_ambiguitySet_cvarGenerator_iff hp_pos hα]
    refine ⟨hp, fun j ↦ ?_⟩
    rw [le_div_iff₀ (sub_pos.mpr hα.2)]
    nlinarith [hp.nonneg j, hα.1]
  have hcva_eva : finCVaR p α X ≤ finEVaR p α X := by
    rw [← riskMeasure_cvarGenerator_eq_finCVaR hp hp_pos hα X, finEVaR_apply]
    obtain ⟨⟨q, hq, hq_eq⟩, _⟩ :=
      isGreatest_riskMeasure (isGenerator_cvarGenerator hp hp_pos hα) X
    obtain ⟨_, hmax_e⟩ := isGreatest_riskMeasure (isGenerator_evarGenerator hp hp_pos hα) X
    rw [← hq_eq]
    exact hmax_e ⟨q, ambiguitySet_cvarGenerator_subset_evarGenerator hp_pos hα hq, rfl⟩
  exact ⟨hva_cva, hexp_cva, hcva_eva, riskMeasure_evarGenerator_le_sup' hp hp_pos hα X⟩

/-- Ahmadi-Javid's risk-averse limit (`root.tex:175`): as `α → 1⁻`, `finEVaR p α X` converges to
`max_{j ∈ J} X(j)`. -/
theorem tendsto_finEVaR_nhdsWithin_one [Nonempty J] {p : J → ℝ} (hp : IsProbDist p)
    (hp_pos : ∀ j, 0 < p j) (X : J → ℝ) :
    Tendsto (fun α ↦ finEVaR p α X) (𝓝[<] (1 : ℝ))
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty X)) := by
  classical
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  have hp₀ : p j₀ ≤ 1 := hp.le_one j₀
  have hp₀_pos : 0 < p j₀ := hp_pos j₀
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ α in 𝓝[<] (1 : ℝ), α ∈ Set.Ioo (max 0 (1 - p j₀)) 1 := by
    rw [eventually_nhdsWithin_iff]
    have hlt : max 0 (1 - p j₀) < 1 := max_lt zero_lt_one (by linarith)
    filter_upwards [Ioi_mem_nhds hlt] with α hα1 hα2
    exact ⟨hα1, hα2⟩
  filter_upwards [hev] with α hα
  have hα01 : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hα.1, hα.2⟩
  symm
  rw [finEVaR_apply]
  refine le_antisymm (riskMeasure_evarGenerator_le_sup' hp hp_pos hα01 X) ?_
  obtain ⟨_, hmax⟩ := isGreatest_riskMeasure (isGenerator_evarGenerator hp hp_pos hα01) X
  let q₀ : J → ℝ := fun j ↦ if j = j₀ then 1 else 0
  have hq₀ : q₀ ∈ ambiguitySet (evarGenerator p α) := by
    rw [mem_ambiguitySet_evarGenerator_iff]
    refine ⟨isProbDist_ite_eq j₀, ?_⟩
    have hterm : ∀ j, klTerm (q₀ j) (p j) = if j = j₀ then -Real.log (p j₀) else 0 := fun j ↦ by
      dsimp only [q₀]
      split_ifs with hj
      · subst hj
        rw [klTerm_of_pos zero_lt_one, one_mul, one_div, Real.log_inv]
      · exact klTerm_zero (p j)
    have hsum : ∑ j, klTerm (q₀ j) (p j) = -Real.log (p j₀) := by simp [hterm]
    rw [hsum, neg_le_neg_iff]
    have h1α : 1 - α < p j₀ := by
      have h := lt_of_le_of_lt (le_max_right 0 (1 - p j₀)) hα.1
      linarith
    exact Real.log_le_log (sub_pos.mpr hα.2) h1α.le
  have hval : ∑ j, q₀ j * X j = Finset.univ.sup' Finset.univ_nonempty X := by simp [q₀, hj₀]
  exact hval ▸ hmax ⟨q₀, hq₀, rfl⟩

end DiscreteRisk

/-! ### Conic dual variable certificate for EVaR reformulations -/

/-- Dual exponential-cone variables `(η, β, s, v, z)` for discrete EVaR conic reformulations in
Section IV (Eqs. (12), (16), (17), (27)). -/
@[ext]
structure EvarDualCert (J : Type*) where
  /-- Simplex normalization multiplier `\eta ∈ ℝ`. -/
  eta : ℝ
  /-- KL-budget multiplier `\beta ∈ ℝ_{\ge 0}`. -/
  beta : ℝ
  /-- First dual-cone coordinate `s : J → ℝ`. -/
  s : J → ℝ
  /-- Second dual-cone coordinate `v : J → ℝ`. -/
  v : J → ℝ
  /-- Third dual-cone coordinate `z : J → ℝ`. -/
  z : J → ℝ

/-- Repaired conic dual objective `\eta - \beta \ln(1 - \alpha) + \sum_{j \in J} p(j) s(j)`
(Eq. (16)). -/
noncomputable def EvarDualCert.obj {J : Type*} [Fintype J] (d : EvarDualCert J) (p : J → ℝ)
    (α : ℝ) : ℝ :=
  d.eta - d.beta * Real.log (1 - α) + ∑ j, p j * d.s j

/-- Definitional unfolding of `EvarDualCert.obj`. -/
theorem EvarDualCert.obj_def {J : Type*} [Fintype J] (d : EvarDualCert J) (p : J → ℝ) (α : ℝ) :
    d.obj p α = d.eta - d.beta * Real.log (1 - α) + ∑ j, p j * d.s j := by
  rfl

@[simp, grind =]
lemma EvarDualCert.obj_apply {J : Type*} [Fintype J] (d : EvarDualCert J) (p : J → ℝ) (α : ℝ) :
    d.obj p α = d.eta - d.beta * Real.log (1 - α) + ∑ j, p j * d.s j := by
  rfl

/-- Feasibility of `d : EvarDualCert J` against scenario loss vector `h : J → ℝ` in
Eq. (16) (`root.tex:491-496`). -/
def EvarDualCert.Feasible {J : Type*} (d : EvarDualCert J) (h : J → ℝ) : Prop :=
  0 ≤ d.beta ∧
    (∀ j, h j ≤ d.eta - d.v j) ∧
    (∀ j, d.beta + d.z j = 0) ∧
    ∀ j, ProperCone.expTriple (d.s j) (d.v j) (d.z j) ∈ paperDualExpCone

/-- Definitional unfolding of `EvarDualCert.Feasible`. -/
theorem EvarDualCert.feasible_def {J : Type*} (d : EvarDualCert J) (h : J → ℝ) :
    d.Feasible h =
      (0 ≤ d.beta ∧
        (∀ j, h j ≤ d.eta - d.v j) ∧
        (∀ j, d.beta + d.z j = 0) ∧
        ∀ j, ProperCone.expTriple (d.s j) (d.v j) (d.z j) ∈ paperDualExpCone) := by
  rfl

@[simp, grind =]
lemma EvarDualCert.feasible_iff {J : Type*} (d : EvarDualCert J) (h : J → ℝ) :
    d.Feasible h ↔
      0 ≤ d.beta ∧
        (∀ j, h j ≤ d.eta - d.v j) ∧
        (∀ j, d.beta + d.z j = 0) ∧
        ∀ j, ProperCone.expTriple (d.s j) (d.v j) (d.z j) ∈ paperDualExpCone := by
  rfl

end Papers.arxiv_2011_11211
