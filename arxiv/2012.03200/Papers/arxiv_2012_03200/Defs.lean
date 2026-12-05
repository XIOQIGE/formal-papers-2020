module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Chen, Wing Fung Chong, Runhuan
   Feng, Linfeng Zhang, "Pandemic risk management: resources contingency planning and
   allocation", arXiv:2012.03200 (v1), https://arxiv.org/abs/2012.03200v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.EReal.Basic

/-!
# Core Definitions for Pandemic Risk Management (`arXiv:2012.03200v1`)

This module defines the mathematical objects across all three pillars of Chen, Chong, Feng,
and Zhang, *Pandemic Risk Management: Resources Contingency Planning and Allocation*
(`arXiv:2012.03200v1`), formalized under standard Lean axioms on canonical `Mathlib` and
`PaperLib` carriers:

1. **Pillar I (Epidemic dynamics and resource demand forecast)**:
   the seven-compartment `SEIRD` vector field on `EuclideanSpace ℝ (Fin 7)` and its basic
   reproductive ratio $R_0$, together with discretized regional and aggregate demand forecasts
   for durable resources (mechanical ventilators) and single-use resources (personal protective
   equipment).
2. **Pillar II (Centralized stockpiling and distribution)**:
   the asymmetric quadratic shortage/oversupply cost functional, the durable-resource initial
   stockpiling optimization objective, sorted unstocked shortage thresholds, and the closed-form
   optimal initial stockpile $K_0^*$, as well as the single-use recursive centralized storage
   trajectory and both original and demand-capped distribution optimization models.
3. **Pillar III (Centralized regional resources allocation)**:
   multi-period and single-period regional allocation objectives over `ODE.massSimplex` and
   `BoxProjection.boxSimplexSet`, harmonic-weight surplus allocations, frugality-test water-filling
   conditions, and holistic shortage allocations.

## Main declarations

* `Papers.arxiv_2012_03200.seirdVectorField`, `Papers.arxiv_2012_03200.basicReproductionNumber`
* `Papers.arxiv_2012_03200.regionalVentilatorDemand`,
  `Papers.arxiv_2012_03200.aggregateVentilatorDemand`,
  `Papers.arxiv_2012_03200.regionalPpeDemand`,
  `Papers.arxiv_2012_03200.aggregatePpeDemand`
* `Papers.arxiv_2012_03200.imbalanceCost`, `Papers.arxiv_2012_03200.durableStockpileObj`,
  `Papers.arxiv_2012_03200.IsDurableThreshold`,
  `Papers.arxiv_2012_03200.durableUnconstrainedStockpile`,
  `Papers.arxiv_2012_03200.durableOptimalStockpile`
* `Papers.arxiv_2012_03200.singleUseStorage`,
  `Papers.arxiv_2012_03200.singleUseStockpileObj`,
  `Papers.arxiv_2012_03200.simplifiedSingleUseObj`
* `Papers.arxiv_2012_03200.multiPeriodAllocObj`, `Papers.arxiv_2012_03200.regionalAllocObj`,
  `Papers.arxiv_2012_03200.surplusOptimalAlloc`,
  `Papers.arxiv_2012_03200.PassesFrugalityTest`,
  `Papers.arxiv_2012_03200.shortageHolisticAlloc`

## Source correspondence

* Pillar I (`jri-manuscript.tex:258-395`): seven-compartment `SEIRD` ODE system (`L264-272`),
  basic reproductive ratio $R_0$ (`L274-276`), regional and aggregate ventilator/PPE demand
  forecasts (`L314`, `L324`, `L372`).
* Pillar II (`jri-manuscript.tex:396-562`, Appendix A.1  `L2228-2242`):
  durable stockpiling objective  (`L440`, `L2231`), possession-discounted optimal
  stockpile (`L487-490`), Appendix A.1 threshold conditions and optimal stockpile (`L2234-2242`),
  single-use storage recursion (`L520`), original and simplified single-use optimization
  problems (`L550-560`).
* Pillar III (`jri-manuscript.tex:563-799`, Appendix A.2  `L2294-2317`):
  multi-period ventilator and PPE allocation models (`L655-656`, `L672-673`, `L2297-2298`),
  system-wide surplus formulas  and  (`L691-693`, `L707`,
  `L2302-2305`), frugality test  and holistic shortage allocation (`L722-735`,
  `L2307-2317`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2012_03200/Errata.lean` regarding
region-ranking under heterogeneous shortage cost weights in Pillar III and Appendix A.2.
-/

public section

namespace Papers.arxiv_2012_03200

open scoped BigOperators

/-! ### Pillar I: Seven-compartment SEIRD dynamics and demand forecasts -/

/-- Susceptible population $S$ (coordinate `0`) of a seven-compartment SEIRD state vector. -/
def susceptiblePop (x : EuclideanSpace ℝ (Fin 7)) : ℝ := x 0

@[simp]
theorem susceptiblePop_apply (x : EuclideanSpace ℝ (Fin 7)) : susceptiblePop x = x 0 := by rfl

theorem susceptiblePop_def : susceptiblePop = fun x : EuclideanSpace ℝ (Fin 7) ↦ x 0 := by rfl

/-- Exposed population $E$ (coordinate `1`) of a seven-compartment SEIRD state vector. -/
def exposedPop (x : EuclideanSpace ℝ (Fin 7)) : ℝ := x 1

@[simp]
theorem exposedPop_apply (x : EuclideanSpace ℝ (Fin 7)) : exposedPop x = x 1 := by rfl

theorem exposedPop_def : exposedPop = fun x : EuclideanSpace ℝ (Fin 7) ↦ x 1 := by rfl

/-- Mildly infected population $I_1$ (coordinate `2`) of a seven-compartment SEIRD state vector. -/
def mildInfectedPop (x : EuclideanSpace ℝ (Fin 7)) : ℝ := x 2

@[simp]
theorem mildInfectedPop_apply (x : EuclideanSpace ℝ (Fin 7)) : mildInfectedPop x = x 2 := by rfl

theorem mildInfectedPop_def : mildInfectedPop = fun x : EuclideanSpace ℝ (Fin 7) ↦ x 2 := by rfl

/-- Hospitalized infected population $I_2$ (coordinate `3`) of a seven-compartment SEIRD state. -/
def hospitalizedPop (x : EuclideanSpace ℝ (Fin 7)) : ℝ := x 3

@[simp]
theorem hospitalizedPop_apply (x : EuclideanSpace ℝ (Fin 7)) : hospitalizedPop x = x 3 := by rfl

theorem hospitalizedPop_def : hospitalizedPop = fun x : EuclideanSpace ℝ (Fin 7) ↦ x 3 := by rfl

/-- Intensive-care infected population $I_3$ (coordinate `4`) of a seven-compartment SEIRD state. -/
def icuPop (x : EuclideanSpace ℝ (Fin 7)) : ℝ := x 4

@[simp]
theorem icuPop_apply (x : EuclideanSpace ℝ (Fin 7)) : icuPop x = x 4 := by rfl

theorem icuPop_def : icuPop = fun x : EuclideanSpace ℝ (Fin 7) ↦ x 4 := by rfl

/-- Recovered population $R$ (coordinate `5`) of a seven-compartment SEIRD state vector. -/
def recoveredPop (x : EuclideanSpace ℝ (Fin 7)) : ℝ := x 5

@[simp]
theorem recoveredPop_apply (x : EuclideanSpace ℝ (Fin 7)) : recoveredPop x = x 5 := by rfl

theorem recoveredPop_def : recoveredPop = fun x : EuclideanSpace ℝ (Fin 7) ↦ x 5 := by rfl

/-- Deceased population $D$ (coordinate `6`) of a seven-compartment SEIRD state vector. -/
def deceasedPop (x : EuclideanSpace ℝ (Fin 7)) : ℝ := x 6

@[simp]
theorem deceasedPop_apply (x : EuclideanSpace ℝ (Fin 7)) : deceasedPop x = x 6 := by rfl

theorem deceasedPop_def : deceasedPop = fun x : EuclideanSpace ℝ (Fin 7) ↦ x 6 := by rfl

/-- Autonomous mass-action vector field for the seven-compartment $(S, E, I_1, I_2, I_3, R, D)$
epidemic differential system on `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def seirdVectorField (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun k : Fin 7 ↦
    let infRate := (β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0
    match k with
    | ⟨0, _⟩ => -infRate
    | ⟨1, _⟩ => infRate - γ * x 1
    | ⟨2, _⟩ => γ * x 1 - (δ₁ + p₁) * x 2
    | ⟨3, _⟩ => p₁ * x 2 - (δ₂ + p₂) * x 3
    | ⟨4, _⟩ => p₂ * x 3 - (δ₃ + μ) * x 4
    | ⟨5, _⟩ => δ₁ * x 2 + δ₂ * x 3 + δ₃ * x 4
    | ⟨6, _⟩ => μ * x 4

@[simp]
theorem seirdVectorField_apply_zero (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x 0 =
      -((β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0) := by rfl

@[simp]
theorem seirdVectorField_apply_one (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x 1 =
      (β₁ * x 2 + β₂ * x 3 + β₃ * x 4) * x 0 - γ * x 1 := by rfl

@[simp]
theorem seirdVectorField_apply_two (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x 2 =
      γ * x 1 - (δ₁ + p₁) * x 2 := by rfl

@[simp]
theorem seirdVectorField_apply_three (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x 3 =
      p₁ * x 2 - (δ₂ + p₂) * x 3 := by rfl

@[simp]
theorem seirdVectorField_apply_four (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x 4 =
      p₂ * x 3 - (δ₃ + μ) * x 4 := by rfl

@[simp]
theorem seirdVectorField_apply_five (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x 5 =
      δ₁ * x 2 + δ₂ * x 3 + δ₃ * x 4 := by rfl

@[simp]
theorem seirdVectorField_apply_six (β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    seirdVectorField β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ x 6 = μ * x 4 := by rfl

/-- Basic reproductive ratio
$R_0 = \frac{N}{p_1 + \delta_1}\left(\beta_1 + \frac{p_1}{p_2 + \delta_2}
\left(\beta_2 + \beta_3 \frac{p_2}{\mu + \delta_3}\right)\right)$
associated with the seven-compartment SEIRD model. -/
noncomputable def basicReproductionNumber (N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) : ℝ :=
  N / (p₁ + δ₁) * (β₁ + p₁ / (p₂ + δ₂) * (β₂ + β₃ * (p₂ / (μ + δ₃))))

theorem basicReproductionNumber_def (N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ : ℝ) :
    basicReproductionNumber N β₁ β₂ β₃ δ₁ δ₂ δ₃ p₁ p₂ μ =
      N / (p₁ + δ₁) * (β₁ + p₁ / (p₂ + δ₂) * (β₂ + β₃ * (p₂ / (μ + δ₃)))) := by rfl

/-- Projected regional ventilator demand $X_j^{\mathrm{VEN}(i)} = \alpha^{(i)} I_{3,j}^{(i)}$
for region `i` on period `j` (`1`-indexed day `j + 1` along a discretized SEIRD sequence
indexed by `Fin (m + 1)`). -/
def regionalVentilatorDemand {n m : ℕ} (α : Fin n → ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (i : Fin n) (j : Fin m) : ℝ :=
  α i * icuPop (traj i j.succ)

@[simp]
theorem regionalVentilatorDemand_apply {n m : ℕ} (α : Fin n → ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (i : Fin n) (j : Fin m) :
    regionalVentilatorDemand α traj i j = α i * traj i j.succ 4 := by rfl

/-- Aggregate ventilator demand $X_j^{\mathrm{VEN}} = \sum_{i=1}^n X_j^{\mathrm{VEN}(i)}$ across
all $n$ participating regions on period `j`. -/
def aggregateVentilatorDemand {n m : ℕ} (α : Fin n → ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (j : Fin m) : ℝ :=
  ∑ i : Fin n, regionalVentilatorDemand α traj i j

@[simp]
theorem aggregateVentilatorDemand_apply {n m : ℕ} (α : Fin n → ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (j : Fin m) :
    aggregateVentilatorDemand α traj j = ∑ i : Fin n, regionalVentilatorDemand α traj i j := by rfl

/-- Projected regional personal protective equipment demand
$X_j^{\mathrm{PPE}(i)} = \theta^E (S_{j-1}^{(i)} - S_j^{(i)}) + \theta^{I_2} I_{2,j}^{(i)}
+ \theta^{I_3} I_{3,j}^{(i)}$ for region `i` on period `j`. -/
def regionalPpeDemand {n m : ℕ} (θE θI₂ θI₃ : ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (i : Fin n) (j : Fin m) : ℝ :=
  θE * (susceptiblePop (traj i j.castSucc) - susceptiblePop (traj i j.succ)) +
    θI₂ * hospitalizedPop (traj i j.succ) + θI₃ * icuPop (traj i j.succ)

@[simp]
theorem regionalPpeDemand_apply {n m : ℕ} (θE θI₂ θI₃ : ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (i : Fin n) (j : Fin m) :
    regionalPpeDemand θE θI₂ θI₃ traj i j =
      θE * (traj i j.castSucc 0 - traj i j.succ 0) +
        θI₂ * traj i j.succ 3 + θI₃ * traj i j.succ 4 := by rfl

/-- Aggregate personal protective equipment demand
$X_j^{\mathrm{PPE}} = \sum_{i=1}^n X_j^{\mathrm{PPE}(i)}$ across all $n$ regions on period `j`. -/
def aggregatePpeDemand {n m : ℕ} (θE θI₂ θI₃ : ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (j : Fin m) : ℝ :=
  ∑ i : Fin n, regionalPpeDemand θE θI₂ θI₃ traj i j

@[simp]
theorem aggregatePpeDemand_apply {n m : ℕ} (θE θI₂ θI₃ : ℝ)
    (traj : Fin n → Fin (m + 1) → EuclideanSpace ℝ (Fin 7)) (j : Fin m) :
    aggregatePpeDemand θE θI₂ θI₃ traj j =
      ∑ i : Fin n, regionalPpeDemand θE θI₂ θI₃ traj i j := by rfl

/-! ### Pillar II: Centralized stockpiling and distribution -/

/-- Asymmetric quadratic supply-demand imbalance penalty
$\frac{\theta^+}{2}(x - k)_+^2 + \frac{\theta^-}{2}(x - k)_-^2$, where
$(x - k)_- = \max(k - x, 0)$. -/
noncomputable def imbalanceCost (θPos θNeg demand supply : ℝ) : ℝ :=
  θPos / 2 * max (demand - supply) 0 ^ 2 + θNeg / 2 * max (supply - demand) 0 ^ 2

@[simp]
theorem imbalanceCost_apply (θPos θNeg demand supply : ℝ) :
    imbalanceCost θPos θNeg demand supply =
      θPos / 2 * max (demand - supply) 0 ^ 2 + θNeg / 2 * max (supply - demand) 0 ^ 2 := by rfl

theorem imbalanceCost_def :
    imbalanceCost = fun θPos θNeg demand supply : ℝ ↦
      θPos / 2 * max (demand - supply) 0 ^ 2 + θNeg / 2 * max (supply - demand) 0 ^ 2 := by rfl

/-- Accumulated durable supply $K_j = K_0 + a j$ on period `j` (`1`-indexed day `(j : ℕ) + 1`). -/
def durableDailySupply {m : ℕ} (K₀ a : ℝ) (j : Fin m) : ℝ :=
  K₀ + a * ((j : ℕ) + 1 : ℝ)

@[simp]
theorem durableDailySupply_apply {m : ℕ} (K₀ a : ℝ) (j : Fin m) :
    durableDailySupply K₀ a j = K₀ + a * ((j : ℕ) + 1 : ℝ) := by rfl

/-- Projected daily shortage without initial stockpile $Y_j = X_j - a j$ for period `j`. -/
def unstockedShortage {m : ℕ} (X : Fin m → ℝ) (a : ℝ) (j : Fin m) : ℝ :=
  X j - a * ((j : ℕ) + 1 : ℝ)

@[simp]
theorem unstockedShortage_apply {m : ℕ} (X : Fin m → ℝ) (a : ℝ) (j : Fin m) :
    unstockedShortage X a j = X j - a * ((j : ℕ) + 1 : ℝ) := by rfl

/-- Total marginal stockpile possession and acquisition cost
$S = \sum_{j=1}^m \omega_j c_j + c_0$. -/
def totalMarginalStockpileCost {m : ℕ} (ω c : Fin m → ℝ) (c₀ : ℝ) : ℝ :=
  (∑ j : Fin m, ω j * c j) + c₀

@[simp]
theorem totalMarginalStockpileCost_apply {m : ℕ} (ω c : Fin m → ℝ) (c₀ : ℝ) :
    totalMarginalStockpileCost ω c c₀ = (∑ j : Fin m, ω j * c j) + c₀ := by rfl

/-- Durable-resource initial stockpiling objective function $F(K_0)$ over $m$ periods:
$\sum_{j=1}^m \omega_j \left(\frac{\theta_j^+}{2}(X_j - (K_0 + a j))_+^2
+ \frac{\theta_j^-}{2}(X_j - (K_0 + a j))_-^2 + c_j(K_0 + a j)\right) + c_0 K_0$. -/
noncomputable def durableStockpileObj {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ K₀ : ℝ) : ℝ :=
  (∑ j : Fin m,
      ω j * (imbalanceCost (θPos j) (θNeg j) (X j) (durableDailySupply K₀ a j) +
        c j * durableDailySupply K₀ a j)) +
    c₀ * K₀

theorem durableStockpileObj_def {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) :
    durableStockpileObj X ω θPos θNeg c a c₀ = fun K₀ ↦
      (∑ j : Fin m,
          ω j * (imbalanceCost (θPos j) (θNeg j) (X j) (durableDailySupply K₀ a j) +
            c j * durableDailySupply K₀ a j)) +
        c₀ * K₀ := by rfl

@[simp]
theorem durableStockpileObj_apply {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ K₀ : ℝ) :
    durableStockpileObj X ω θPos θNeg c a c₀ K₀ =
      (∑ j : Fin m,
          ω j * (imbalanceCost (θPos j) (θNeg j) (X j) (durableDailySupply K₀ a j) +
            c j * durableDailySupply K₀ a j)) +
        c₀ * K₀ := by rfl

/-- Pure supply-demand imbalance component $G(K_0)$ of the durable stockpiling objective in
terms of unstocked shortages $Y_j$. -/
noncomputable def durableImbalanceObj {m : ℕ} (Y ω θPos θNeg : Fin m → ℝ) (K₀ : ℝ) : ℝ :=
  ∑ j : Fin m, ω j * imbalanceCost (θPos j) (θNeg j) (Y j) K₀

theorem durableImbalanceObj_def {m : ℕ} (Y ω θPos θNeg : Fin m → ℝ) :
    durableImbalanceObj Y ω θPos θNeg = fun K₀ ↦
      ∑ j : Fin m, ω j * imbalanceCost (θPos j) (θNeg j) (Y j) K₀ := by rfl

@[simp]
theorem durableImbalanceObj_apply {m : ℕ} (Y ω θPos θNeg : Fin m → ℝ) (K₀ : ℝ) :
    durableImbalanceObj Y ω θPos θNeg K₀ =
      ∑ j : Fin m, ω j * imbalanceCost (θPos j) (θNeg j) (Y j) K₀ := by rfl

/-- Weighted shortage-surplus slope expression
$\sum_{j < J} \omega_{[j]} \theta_{[j]}^- (Y_{[j]} - y)
+ \sum_{j \ge J} \omega_{[j]} \theta_{[j]}^+ (Y_{[j]} - y)$
evaluated at split index `J : Fin m` and reference level `y : ℝ` under permutation `σ`. -/
def durableThresholdAt {m : ℕ} (σ : Equiv.Perm (Fin m)) (Y ω θPos θNeg : Fin m → ℝ)
    (J : Fin m) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j) * (Y (σ j) - y)) +
    ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j) * (Y (σ j) - y)

@[simp]
theorem durableThresholdAt_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (Y ω θPos θNeg : Fin m → ℝ)
    (J : Fin m) (y : ℝ) :
    durableThresholdAt σ Y ω θPos θNeg J y =
      (∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j) * (Y (σ j) - y)) +
        ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j) * (Y (σ j) - y) := by rfl

/-- Extended-real upper bracket bound for split index `J : Fin m`: equals $+\infty$ (`⊤ : EReal`)
when `(J : ℕ) = 0` ($1$-indexed $J = 1$) and `durableThresholdAt σ Y ω θPos θNeg J (Y (σ prev))`
at `prev = ⟨J - 1, _⟩` when `0 < (J : ℕ)`. -/
noncomputable def durableUpperBoundEReal {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (J : Fin m) : EReal :=
  if (J : ℕ) = 0 then ⊤
  else
    ((durableThresholdAt σ Y ω θPos θNeg J
        (Y (σ ⟨(J : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩)) : ℝ) : EReal)

@[simp]
theorem durableUpperBoundEReal_of_eq_zero {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) {J : Fin m} (hJ : (J : ℕ) = 0) :
    durableUpperBoundEReal σ Y ω θPos θNeg J = ⊤ := by
  simp [durableUpperBoundEReal, hJ]

theorem durableUpperBoundEReal_of_pos {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) {J : Fin m} (hJ : 0 < (J : ℕ)) :
    durableUpperBoundEReal σ Y ω θPos θNeg J =
      ((durableThresholdAt σ Y ω θPos θNeg J
          (Y (σ ⟨(J : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩)) : ℝ) : EReal) := by
  have hne : (J : ℕ) ≠ 0 := Nat.ne_of_gt hJ
  simp only [durableUpperBoundEReal, hne, ↓reduceIte]

/-- Bracket condition identifying the adjacent order-statistic interval $[Y_{[J-1]}, Y_{[J]}]$
(with $Y_{[0]} = -\infty$ and upper threshold $+\infty$ when $J = 1$) for marginal cost $S$. -/
def IsDurableThreshold {m : ℕ} (σ : Equiv.Perm (Fin m)) (Y ω θPos θNeg : Fin m → ℝ)
    (S : ℝ) (J : Fin m) : Prop :=
  ((durableThresholdAt σ Y ω θPos θNeg J (Y (σ J)) : ℝ) : EReal) ≤ (S : EReal) ∧
    (S : EReal) ≤ durableUpperBoundEReal σ Y ω θPos θNeg J

@[simp]
theorem isDurableThreshold_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (Y ω θPos θNeg : Fin m → ℝ)
    (S : ℝ) (J : Fin m) :
    IsDurableThreshold σ Y ω θPos θNeg S J ↔
      durableThresholdAt σ Y ω θPos θNeg J (Y (σ J)) ≤ S ∧
        (0 < (J : ℕ) →
          S ≤ durableThresholdAt σ Y ω θPos θNeg J
            (Y (σ ⟨(J : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩))) := by
  unfold IsDurableThreshold durableUpperBoundEReal
  by_cases h0 : (J : ℕ) = 0
  · simp only [h0, ↓reduceIte, le_top, and_true, EReal.coe_le_coe_iff, lt_self_iff_false,
      IsEmpty.forall_iff]
  · have hpos : 0 < (J : ℕ) := Nat.pos_of_ne_zero h0
    simp only [h0, ↓reduceIte, EReal.coe_le_coe_iff, hpos, forall_true_left]

/-- Unconstrained stationary initial stockpile level
$K_0' = \frac{\sum_{j < J} \omega_{[j]} \theta_{[j]}^- Y_{[j]}
+ \sum_{j \ge J} \omega_{[j]} \theta_{[j]}^+ Y_{[j]} - S}
{\sum_{j < J} \omega_{[j]} \theta_{[j]}^- + \sum_{j \ge J} \omega_{[j]} \theta_{[j]}^+}$. -/
noncomputable def durableUnconstrainedStockpile {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (S : ℝ) (J : Fin m) : ℝ :=
  ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j) * Y (σ j)) +
      (∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j) * Y (σ j)) - S) /
    ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j)) +
      ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j))

@[simp]
theorem durableUnconstrainedStockpile_apply {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (S : ℝ) (J : Fin m) :
    durableUnconstrainedStockpile σ Y ω θPos θNeg S J =
      ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j) * Y (σ j)) +
          (∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j) * Y (σ j)) - S) /
        ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j)) +
          ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j)) := by rfl

/-- Possession-discounted unconstrained initial stockpile formula from the main text:
$\frac{\sum_{j < J} \omega_{[j]} \theta_{[j]}^- (Y_{[j]} - c_{[j]} / \theta_{[j]}^-)
+ \sum_{j \ge J} \omega_{[j]} \theta_{[j]}^+ (Y_{[j]} - c_{[j]} / \theta_{[j]}^+) - c_0}
{\sum_{j < J} \omega_{[j]} \theta_{[j]}^- + \sum_{j \ge J} \omega_{[j]} \theta_{[j]}^+}$. -/
noncomputable def durableDiscountedStockpile {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg c : Fin m → ℝ) (c₀ : ℝ) (J : Fin m) : ℝ :=
  ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j) * (Y (σ j) - c (σ j) / θNeg (σ j))) +
      (∑ j ∈ Finset.univ.filter (J ≤ ·),
        ω (σ j) * θPos (σ j) * (Y (σ j) - c (σ j) / θPos (σ j))) - c₀) /
    ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j)) +
      ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j))

@[simp]
theorem durableDiscountedStockpile_apply {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg c : Fin m → ℝ) (c₀ : ℝ) (J : Fin m) :
    durableDiscountedStockpile σ Y ω θPos θNeg c c₀ J =
      ((∑ j ∈ Finset.univ.filter (· < J),
            ω (σ j) * θNeg (σ j) * (Y (σ j) - c (σ j) / θNeg (σ j))) +
          (∑ j ∈ Finset.univ.filter (J ≤ ·),
            ω (σ j) * θPos (σ j) * (Y (σ j) - c (σ j) / θPos (σ j))) - c₀) /
        ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j)) +
          ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j)) := by rfl

/-- Closed-form optimal initial durable stockpile $K_0^*$: equals $0$ if $K_0' < 0$, and $K_0'$
if $K_0' \ge 0$. -/
noncomputable def durableOptimalStockpile {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (S : ℝ) (J : Fin m) : ℝ :=
  if durableUnconstrainedStockpile σ Y ω θPos θNeg S J < 0 then 0
  else durableUnconstrainedStockpile σ Y ω θPos θNeg S J

@[simp]
theorem durableOptimalStockpile_eq_max {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (S : ℝ) (J : Fin m) :
    durableOptimalStockpile σ Y ω θPos θNeg S J =
      max (durableUnconstrainedStockpile σ Y ω θPos θNeg S J) 0 := by
  unfold durableOptimalStockpile
  split_ifs with h
  · exact (max_eq_right (le_of_lt h)).symm
  · exact (max_eq_left (not_lt.mp h)).symm

private def singleUseStorageAux {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ) :
    (t : ℕ) → t ≤ m → ℝ
  | 0, _ => K₀
  | t + 1, ht =>
      singleUseStorageAux K₀ a X k t (Nat.le_of_succ_le ht) + a - k ⟨t, ht⟩ +
        max (k ⟨t, ht⟩ - X ⟨t, ht⟩) 0

/-- Centralized single-use resource inventory trajectory $\{K_0, K_1, \dots, K_m\}$ defined by
$K_0$ at time `0` and $K_j = K_{j-1} + a - k_j + (k_j - X_j)_+$ on each period `j : Fin m`. -/
def singleUseStorage {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ) (t : Fin (m + 1)) : ℝ :=
  singleUseStorageAux K₀ a X k t.1 (Nat.le_of_lt_succ t.2)

@[simp]
theorem singleUseStorage_zero {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ) :
    singleUseStorage K₀ a X k 0 = K₀ := by rfl

@[simp]
theorem singleUseStorage_succ {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ) (j : Fin m) :
    singleUseStorage K₀ a X k j.succ =
      singleUseStorage K₀ a X k j.castSucc + a - k j + max (k j - X j) 0 := by rfl

private def simplifiedSingleUseStorageAux {m : ℕ} (K₀ a : ℝ) (k : Fin m → ℝ) :
    (t : ℕ) → t ≤ m → ℝ
  | 0, _ => K₀
  | t + 1, ht =>
      simplifiedSingleUseStorageAux K₀ a k t (Nat.le_of_succ_le ht) + a - k ⟨t, ht⟩

/-- Simplified linear centralized inventory trajectory $K_j = K_{j-1} + a - k_j$ for single-use
resources without oversupply return. -/
def simplifiedSingleUseStorage {m : ℕ} (K₀ a : ℝ) (k : Fin m → ℝ) (t : Fin (m + 1)) : ℝ :=
  simplifiedSingleUseStorageAux K₀ a k t.1 (Nat.le_of_lt_succ t.2)

@[simp]
theorem simplifiedSingleUseStorage_zero {m : ℕ} (K₀ a : ℝ) (k : Fin m → ℝ) :
    simplifiedSingleUseStorage K₀ a k 0 = K₀ := by rfl

@[simp]
theorem simplifiedSingleUseStorage_succ {m : ℕ} (K₀ a : ℝ) (k : Fin m → ℝ) (j : Fin m) :
    simplifiedSingleUseStorage K₀ a k j.succ =
      simplifiedSingleUseStorage K₀ a k j.castSucc + a - k j := by rfl

/-- Feasible set of pairs `(K₀, k)` for the original single-use stockpiling and distribution
problem: $K_0 \ge 0$, $k_j \ge 0$, and $K_j = K_{j-1} + a - k_j + (k_j - X_j)_+ \ge 0$ for all
$j = 1, \dots, m$. -/
def singleUseFeasibleSet {m : ℕ} (a : ℝ) (X : Fin m → ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | 0 ≤ p.1 ∧ (∀ j : Fin m, 0 ≤ p.2 j) ∧ ∀ j : Fin m, 0 ≤ singleUseStorage p.1 a X p.2 j.succ}

@[simp]
theorem mem_singleUseFeasibleSet_iff {m : ℕ} {a : ℝ} {X : Fin m → ℝ} {p : ℝ × (Fin m → ℝ)} :
    p ∈ singleUseFeasibleSet a X ↔
      0 ≤ p.1 ∧ (∀ j : Fin m, 0 ≤ p.2 j) ∧
        ∀ j : Fin m, 0 ≤ singleUseStorage p.1 a X p.2 j.succ := by rfl

/-- Objective function of the original single-use stockpiling and distribution problem:
$\sum_{j=1}^m \omega_j \left(\frac{\theta_j^+}{2}(X_j - k_j)_+^2
+ \frac{\theta_j^-}{2}(X_j - k_j)_-^2 + c_j K_j\right) + c_0 K_0$. -/
noncomputable def singleUseStockpileObj {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ)
    (p : ℝ × (Fin m → ℝ)) : ℝ :=
  (∑ j : Fin m,
      ω j * (imbalanceCost (θPos j) (θNeg j) (X j) (p.2 j) +
        c j * singleUseStorage p.1 a X p.2 j.succ)) +
    c₀ * p.1

@[simp]
theorem singleUseStockpileObj_apply {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ)
    (p : ℝ × (Fin m → ℝ)) :
    singleUseStockpileObj X ω θPos θNeg c a c₀ p =
      (∑ j : Fin m,
          ω j * (imbalanceCost (θPos j) (θNeg j) (X j) (p.2 j) +
            c j * singleUseStorage p.1 a X p.2 j.succ)) +
        c₀ * p.1 := by rfl

/-- Feasible set of pairs `(K₀, k)` for the simplified demand-capped single-use stockpiling and
distribution problem: $K_0 \ge 0$, $0 \le k_j \le X_j$, and $K_j = K_{j-1} + a - k_j \ge 0$ for
all $j = 1, \dots, m$. -/
def simplifiedSingleUseFeasibleSet {m : ℕ} (a : ℝ) (X : Fin m → ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | 0 ≤ p.1 ∧ (∀ j : Fin m, 0 ≤ p.2 j ∧ p.2 j ≤ X j) ∧
    ∀ j : Fin m, 0 ≤ simplifiedSingleUseStorage p.1 a p.2 j.succ}

@[simp]
theorem mem_simplifiedSingleUseFeasibleSet_iff {m : ℕ} {a : ℝ} {X : Fin m → ℝ}
    {p : ℝ × (Fin m → ℝ)} :
    p ∈ simplifiedSingleUseFeasibleSet a X ↔
      0 ≤ p.1 ∧ (∀ j : Fin m, 0 ≤ p.2 j ∧ p.2 j ≤ X j) ∧
        ∀ j : Fin m, 0 ≤ simplifiedSingleUseStorage p.1 a p.2 j.succ := by rfl

/-- Objective function of the simplified convex single-use stockpiling and distribution problem:
$\sum_{j=1}^m \omega_j \left(\frac{\theta_j^+}{2}(X_j - k_j)^2 + c_j K_j\right) + c_0 K_0$. -/
noncomputable def simplifiedSingleUseObj {m : ℕ} (X ω θPos c : Fin m → ℝ) (a c₀ : ℝ)
    (p : ℝ × (Fin m → ℝ)) : ℝ :=
  (∑ j : Fin m,
      ω j * (θPos j / 2 * (X j - p.2 j) ^ 2 +
        c j * simplifiedSingleUseStorage p.1 a p.2 j.succ)) +
    c₀ * p.1

@[simp]
theorem simplifiedSingleUseObj_apply {m : ℕ} (X ω θPos c : Fin m → ℝ) (a c₀ : ℝ)
    (p : ℝ × (Fin m → ℝ)) :
    simplifiedSingleUseObj X ω θPos c a c₀ p =
      (∑ j : Fin m,
          ω j * (θPos j / 2 * (X j - p.2 j) ^ 2 +
            c j * simplifiedSingleUseStorage p.1 a p.2 j.succ)) +
        c₀ * p.1 := by rfl

/-! ### Pillar III: Centralized regional resources allocation -/

/-- Single-period regional resource allocation objective across $n$ regions:
$\sum_{i=1}^n \omega^{(i)} \left(\frac{\theta^{+(i)}}{2}(X^{(i)} - K^{(i)})_+^2
+ \frac{\theta^{-(i)}}{2}(X^{(i)} - K^{(i)})_-^2\right)$ for an allocation vector
`alloc : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def regionalAllocObj {n : ℕ} (X ω θPos θNeg : Fin n → ℝ)
    (alloc : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ω i * imbalanceCost (θPos i) (θNeg i) (X i) (alloc i)

theorem regionalAllocObj_def {n : ℕ} (X ω θPos θNeg : Fin n → ℝ) :
    regionalAllocObj X ω θPos θNeg = fun alloc : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ω i * imbalanceCost (θPos i) (θNeg i) (X i) (alloc i) := by rfl

@[simp]
theorem regionalAllocObj_apply {n : ℕ} (X ω θPos θNeg : Fin n → ℝ)
    (alloc : EuclideanSpace ℝ (Fin n)) :
    regionalAllocObj X ω θPos θNeg alloc =
      ∑ i : Fin n, ω i * imbalanceCost (θPos i) (θNeg i) (X i) (alloc i) := by rfl

/-- Multi-period regional resource allocation objective over $m$ periods and $n$ regions:
$\sum_{j=1}^m \sum_{i=1}^n \omega_j^{(i)} \left(\frac{\theta_j^{+(i)}}{2}
(X_j^{(i)} - K_j^{(i)})_+^2 + \frac{\theta_j^{-(i)}}{2}(X_j^{(i)} - K_j^{(i)})_-^2\right)$. -/
noncomputable def multiPeriodAllocObj {m n : ℕ} (X ω θPos θNeg : Fin m → Fin n → ℝ)
    (alloc : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin m, regionalAllocObj (X j) (ω j) (θPos j) (θNeg j) (alloc j)

@[simp]
theorem multiPeriodAllocObj_apply {m n : ℕ} (X ω θPos θNeg : Fin m → Fin n → ℝ)
    (alloc : Fin m → EuclideanSpace ℝ (Fin n)) :
    multiPeriodAllocObj X ω θPos θNeg alloc =
      ∑ j : Fin m, regionalAllocObj (X j) (ω j) (θPos j) (θNeg j) (alloc j) := by rfl

/-- Feasible set of multi-period regional allocations: for each period `j : Fin m`, the regional
allocation belongs to `ODE.massSimplex (Fin n) (K j)`, i.e. $K_j^{(i)} \ge 0$ and
$\sum_{i=1}^n K_j^{(i)} = K_j$. -/
def multiPeriodAllocFeasibleSet {m n : ℕ} (K : Fin m → ℝ) :
    Set (Fin m → EuclideanSpace ℝ (Fin n)) :=
  {alloc | ∀ j : Fin m, alloc j ∈ ODE.massSimplex (Fin n) (K j)}

@[simp]
theorem mem_multiPeriodAllocFeasibleSet_iff {m n : ℕ} {K : Fin m → ℝ}
    {alloc : Fin m → EuclideanSpace ℝ (Fin n)} :
    alloc ∈ multiPeriodAllocFeasibleSet K ↔
      ∀ j : Fin m, alloc j ∈ ODE.massSimplex (Fin n) (K j) := by rfl

/-- Altruistic optimal supply $K - \sum_{r \ne i} X^{(r)}$ for region `i` when all other regions
receive their exact demands first. -/
def altruisticSupply {n : ℕ} (X : Fin n → ℝ) (K : ℝ) (i : Fin n) : ℝ :=
  K - ∑ r ∈ Finset.univ.erase i, X r

@[simp]
theorem altruisticSupply_apply {n : ℕ} (X : Fin n → ℝ) (K : ℝ) (i : Fin n) :
    altruisticSupply X K i = K - ∑ r ∈ Finset.univ.erase i, X r := by rfl

/-- Harmonic oversupply weight
$B^{(i)} = \frac{1 / (\omega^{(i)} \theta^{-(i)})}
{\sum_{r=1}^n 1 / (\omega^{(r)} \theta^{-(r)})}$ for region `i` under system-wide surplus. -/
noncomputable def surplusHarmonicWeight {n : ℕ} (ω θNeg : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / (ω i * θNeg i)) / ∑ r : Fin n, 1 / (ω r * θNeg r)

@[simp]
theorem surplusHarmonicWeight_apply {n : ℕ} (ω θNeg : Fin n → ℝ) (i : Fin n) :
    surplusHarmonicWeight ω θNeg i =
      (1 / (ω i * θNeg i)) / ∑ r : Fin n, 1 / (ω r * θNeg r) := by rfl

/-- System-wide surplus optimal allocation vector on `EuclideanSpace ℝ (Fin n)`:
$K^{(i)} = (1 - B^{(i)}) X^{(i)} + B^{(i)} (K - \sum_{r \ne i} X^{(r)})$. -/
noncomputable def surplusOptimalAlloc {n : ℕ} (X ω θNeg : Fin n → ℝ) (K : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (1 - surplusHarmonicWeight ω θNeg i) * X i +
      surplusHarmonicWeight ω θNeg i * altruisticSupply X K i

@[simp]
theorem surplusOptimalAlloc_apply {n : ℕ} (X ω θNeg : Fin n → ℝ) (K : ℝ) (i : Fin n) :
    surplusOptimalAlloc X ω θNeg K i =
      (1 - surplusHarmonicWeight ω θNeg i) * X i +
        surplusHarmonicWeight ω θNeg i * altruisticSupply X K i := by rfl

/-- Partial harmonic shortage weight
$\tilde{B}^{[i]} = \frac{1 / (\omega^{[i]} \theta^{+[i]})}
{\sum_{r=1}^I 1 / (\omega^{[r]} \theta^{+[r]})}$
relative to the first `I + 1` ranked regions `{r : Fin n | r ≤ I}` under permutation `σ`. -/
noncomputable def shortageHarmonicWeight {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ω θPos : Fin n → ℝ) (I i : Fin n) : ℝ :=
  (1 / (ω (σ i) * θPos (σ i))) /
    ∑ r ∈ Finset.univ.filter (· ≤ I), 1 / (ω (σ r) * θPos (σ r))

@[simp]
theorem shortageHarmonicWeight_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ω θPos : Fin n → ℝ) (I i : Fin n) :
    shortageHarmonicWeight σ ω θPos I i =
      (1 / (ω (σ i) * θPos (σ i))) /
        ∑ r ∈ Finset.univ.filter (· ≤ I), 1 / (ω (σ r) * θPos (σ r)) := by rfl

/-- Virtual unconstrained allocation rule
$\tilde{K}^{[i]} = X^{[i]} + \tilde{B}^{[i]} \left(K - \sum_{r=1}^I X^{[r]}\right)$
tested across all ranked indices `i : Fin n` at candidate support cutoff `I : Fin n`. -/
noncomputable def frugalityVirtualAlloc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) (I i : Fin n) : ℝ :=
  X (σ i) + shortageHarmonicWeight σ ω θPos I i *
    (K - ∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r))

@[simp]
theorem frugalityVirtualAlloc_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) (I i : Fin n) :
    frugalityVirtualAlloc σ X ω θPos K I i =
      X (σ i) + shortageHarmonicWeight σ ω θPos I i *
        (K - ∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) := by rfl

/-- Frugality-test conditions on candidate cutoff `I : Fin n` under region-ranking permutation
`σ`:
1. $K \le \sum_{r=1}^I X^{[r]}$,
2. $X^{[i]} \ge \tilde{B}^{[i]} \left(\sum_{r=1}^I X^{[r]} - K\right)$ for all $i \le I$, and
3. $X^{[i]} < \tilde{B}^{[i]} \left(\sum_{r=1}^I X^{[r]} - K\right)$ for all $i > I$. -/
def PassesFrugalityTest {n : ℕ} (σ : Equiv.Perm (Fin n)) (X ω θPos : Fin n → ℝ)
    (K : ℝ) (I : Fin n) : Prop :=
  (K ≤ ∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) ∧
    (∀ i : Fin n, i ≤ I →
      shortageHarmonicWeight σ ω θPos I i *
        ((∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) - K) ≤ X (σ i)) ∧
    (∀ i : Fin n, I < i →
      X (σ i) < shortageHarmonicWeight σ ω θPos I i *
        ((∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) - K))

@[simp]
theorem passesFrugalityTest_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (X ω θPos : Fin n → ℝ)
    (K : ℝ) (I : Fin n) :
    PassesFrugalityTest σ X ω θPos K I ↔
      (K ≤ ∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) ∧
        (∀ i : Fin n, i ≤ I →
          shortageHarmonicWeight σ ω θPos I i *
            ((∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) - K) ≤ X (σ i)) ∧
        (∀ i : Fin n, I < i →
          X (σ i) < shortageHarmonicWeight σ ω θPos I i *
            ((∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) - K)) := by rfl

/-- Holistic system-wide shortage allocation on `EuclideanSpace ℝ (Fin n)` associated with
ranking permutation `σ` and cutoff `I : Fin n`: assigns
$(1 - \tilde{B}^{[r]}) X^{[r]} + \tilde{B}^{[r]} \left(K - \sum_{s \le I,\, s \ne r} X^{[s]}\right)$
to each ranked region `r ≤ I` and $0$ to each ranked region `r > I`. -/
noncomputable def shortageHolisticAlloc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) (I : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    let r := σ.symm i
    if r ≤ I then
      (1 - shortageHarmonicWeight σ ω θPos I r) * X (σ r) +
        shortageHarmonicWeight σ ω θPos I r *
          (K - ∑ s ∈ (Finset.univ.filter (· ≤ I)).erase r, X (σ s))
    else 0

theorem shortageHolisticAlloc_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) (I i : Fin n) :
    shortageHolisticAlloc σ X ω θPos K I i =
      if σ.symm i ≤ I then
        (1 - shortageHarmonicWeight σ ω θPos I (σ.symm i)) * X i +
          shortageHarmonicWeight σ ω θPos I (σ.symm i) *
            (K - ∑ s ∈ (Finset.univ.filter (· ≤ I)).erase (σ.symm i), X (σ s))
      else 0 := by
  simp [shortageHolisticAlloc]

@[simp]
theorem shortageHolisticAlloc_apply_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) (I r : Fin n) :
    shortageHolisticAlloc σ X ω θPos K I (σ r) =
      if r ≤ I then
        (1 - shortageHarmonicWeight σ ω θPos I r) * X (σ r) +
          shortageHarmonicWeight σ ω θPos I r *
            (K - ∑ s ∈ (Finset.univ.filter (· ≤ I)).erase r, X (σ s))
      else 0 := by
  simp [shortageHolisticAlloc]

end Papers.arxiv_2012_03200
