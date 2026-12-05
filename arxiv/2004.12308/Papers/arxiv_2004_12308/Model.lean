module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenzhen Lu, Yongguang Yu, YangQuan Chen,
   Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin, "A fractional-order SEIHDR model for COVID-19
   with inter-city networked coupling effects", arXiv:2004.12308 (v1),
   https://arxiv.org/abs/2004.12308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inter-City Networked Fractional-Order SEIHDR Epidemic Model

Formalizes the compartmental state space, parameter structure, time-varying hospitalization
recovery and mortality rate parameterizations, right-hand side vector field, population
conservation identity, and disease-free equilibrium manifold for the networked SEIHDR epidemic
model with $n$ coupled cities.

## Main declarations

- `Papers.arxiv_2004_12308.CityState`: single-city six-compartment state $(S, E, I, H, R, D)$
  with total population `CityState.total`, componentwise nonnegativity `CityState.Nonneg`, and
  equivalence `CityState.toFin6Equiv : CityState ≃ (Fin 6 → ℝ)`.
- `Papers.arxiv_2004_12308.SEIHDRParams`, `Papers.arxiv_2004_12308.IsValidSEIHDRParams`:
  model parameters $(\alpha, \beta_{kj}, N_k, \mu_{1k}, \mu_{2k}, r_k, \delta_k, \lambda_k(t),
  \kappa_k(t), M_{1k}, M_{2k})$ and standing positivity, continuity, and boundedness hypotheses.
- `Papers.arxiv_2004_12308.seihdrRhs`, `Papers.arxiv_2004_12308.total_seihdrRhs_eq_zero`:
  right-hand side of the coupled $6n$-dimensional SEIHDR system and exact per-city population
  balance identity.
- `Papers.arxiv_2004_12308.diseaseFreeEquilibrium`,
  `Papers.arxiv_2004_12308.seihdrRhs_diseaseFreeEquilibrium`: disease-free equilibrium
  $E^0 = (S_1(0), 0, 0, 0, 0, 0, \dots, S_n(0), 0, 0, 0, 0, 0)$ and vanishing of the vector field
  at $E^0$.
- `Papers.arxiv_2004_12308.expRecoveryRate`, `Papers.arxiv_2004_12308.expDeathRate`,
  `Papers.arxiv_2004_12308.sampleSEIHDRParams`,
  `Papers.arxiv_2004_12308.sampleValidSEIHDRParams`: exponential time-varying rate
  parameterizations and a concrete non-vacuous parameter witness.

## Source correspondence

* `ND_luzhenzhen-submitted_version.tex` (`arXiv:2004.12308v1`):
  - Section 2.2 (lines 177–198): `CityState`, `SEIHDRParams`, `IsValidSEIHDRParams`, `seihdrRhs`,
    `total_seihdrRhs_eq_zero`.
  - Section 3.2 (line 249): `diseaseFreeEquilibrium`, `seihdrRhs_diseaseFreeEquilibrium`.
  - Section 4 (line 323): `expRecoveryRate`, `expDeathRate`, `expRecoveryRate_nonneg`,
    `expRecoveryRate_le`, `expDeathRate_nonneg`, `expDeathRate_le`.

## Formalization notes

* In eq. (1) (lines 184–185), $\lambda_k$ and $\kappa_k$ appear without explicit time arguments
  in the $R_k$ and $D_k$ equations, whereas line 183 and line 197 specify time-dependent bounded
  functions $\lambda_k(t)$ and $\kappa_k(t)$. `seihdrRhs` uses $\lambda_k(t)$ and $\kappa_k(t)$
  consistently across all compartments.
-/

@[expose] public section

namespace Papers.arxiv_2004_12308

noncomputable section

/-- Single-city six-compartment state $(S, E, I, H, R, D)$ representing susceptible, exposed,
infective (non-hospitalized), hospitalized, recovered, and deceased individuals. -/
@[ext]
structure CityState where
  /-- Susceptible individuals $S_k$. -/
  S : ℝ
  /-- Exposed (incubating) individuals $E_k$. -/
  E : ℝ
  /-- Infective (symptomatic, non-hospitalized) individuals $I_k$. -/
  I : ℝ
  /-- Hospitalized individuals $H_k$. -/
  H : ℝ
  /-- Recovered individuals $R_k$. -/
  R : ℝ
  /-- Deceased individuals $D_k$. -/
  D : ℝ

/-- Zero compartmental state $(0, 0, 0, 0, 0, 0)$. -/
def CityState.zero : CityState :=
  ⟨0, 0, 0, 0, 0, 0⟩

instance : Zero CityState where
  zero := CityState.zero

@[simp]
lemma CityState.zero_S : (0 : CityState).S = 0 := rfl

@[simp]
lemma CityState.zero_E : (0 : CityState).E = 0 := rfl

@[simp]
lemma CityState.zero_I : (0 : CityState).I = 0 := rfl

@[simp]
lemma CityState.zero_H : (0 : CityState).H = 0 := rfl

@[simp]
lemma CityState.zero_R : (0 : CityState).R = 0 := rfl

@[simp]
lemma CityState.zero_D : (0 : CityState).D = 0 := rfl

/-- Total population $S + E + I + H + R + D$ in a single city. -/
def CityState.total (x : CityState) : ℝ :=
  x.S + x.E + x.I + x.H + x.R + x.D

lemma CityState.total_def (x : CityState) :
    x.total = x.S + x.E + x.I + x.H + x.R + x.D := rfl

@[simp]
lemma CityState.total_zero : (0 : CityState).total = 0 := by
  simp [CityState.total_def]

/-- Componentwise nonnegativity $S, E, I, H, R, D \ge 0$ of a single-city state. -/
def CityState.Nonneg (x : CityState) : Prop :=
  0 ≤ x.S ∧ 0 ≤ x.E ∧ 0 ≤ x.I ∧ 0 ≤ x.H ∧ 0 ≤ x.R ∧ 0 ≤ x.D

@[simp]
lemma CityState.nonneg_iff (x : CityState) :
    x.Nonneg ↔ 0 ≤ x.S ∧ 0 ≤ x.E ∧ 0 ≤ x.I ∧ 0 ≤ x.H ∧ 0 ≤ x.R ∧ 0 ≤ x.D := Iff.rfl

/-- Componentwise upper bound $S, E, I, H, R, D \le M$ on a single-city state. -/
def CityState.BoundedBy (x : CityState) (M : ℝ) : Prop :=
  x.S ≤ M ∧ x.E ≤ M ∧ x.I ≤ M ∧ x.H ≤ M ∧ x.R ≤ M ∧ x.D ≤ M

@[simp]
lemma CityState.boundedBy_iff (x : CityState) (M : ℝ) :
    x.BoundedBy M ↔ x.S ≤ M ∧ x.E ≤ M ∧ x.I ≤ M ∧ x.H ≤ M ∧ x.R ≤ M ∧ x.D ≤ M := Iff.rfl

lemma CityState.boundedBy_total_of_nonneg {x : CityState} (hx : x.Nonneg) :
    x.BoundedBy x.total := by
  rcases hx with ⟨hS, hE, hI, hH, hR, hD⟩
  rw [CityState.boundedBy_iff, CityState.total_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Coordinate encoding of `CityState` as a vector in `Fin 6 → ℝ`. -/
def CityState.toFin6 (x : CityState) : Fin 6 → ℝ
  | ⟨0, _⟩ => x.S
  | ⟨1, _⟩ => x.E
  | ⟨2, _⟩ => x.I
  | ⟨3, _⟩ => x.H
  | ⟨4, _⟩ => x.R
  | ⟨5, _⟩ => x.D

/-- Coordinate decoding of `Fin 6 → ℝ` into `CityState`. -/
def CityState.ofFin6 (v : Fin 6 → ℝ) : CityState :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩

@[simp]
lemma CityState.ofFin6_toFin6 (x : CityState) : CityState.ofFin6 x.toFin6 = x := by
  cases x; rfl

@[simp]
lemma CityState.toFin6_ofFin6 (v : Fin 6 → ℝ) : (CityState.ofFin6 v).toFin6 = v := by
  ext i
  fin_cases i <;> rfl

/-- Bundled equivalence `CityState ≃ (Fin 6 → ℝ)` between single-city states and 6-vectors. -/
def CityState.toFin6Equiv : CityState ≃ (Fin 6 → ℝ) where
  toFun := CityState.toFin6
  invFun := CityState.ofFin6
  left_inv := CityState.ofFin6_toFin6
  right_inv := CityState.toFin6_ofFin6

@[simp]
lemma CityState.toFin6Equiv_apply (x : CityState) :
    CityState.toFin6Equiv x = x.toFin6 := rfl

@[simp]
lemma CityState.toFin6Equiv_symm_apply (v : Fin 6 → ℝ) :
    CityState.toFin6Equiv.symm v = CityState.ofFin6 v := rfl

/-- Parameters of the $n$-city fractional-order SEIHDR epidemic model. -/
structure SEIHDRParams (n : ℕ) where
  /-- Caputo fractional derivative order $\alpha \in (0, 1]$. -/
  α : ℝ
  /-- Inter-city transmission matrix $(\beta_{kj})_{k, j \in \mathrm{Fin}\,n}$. -/
  β : Matrix (Fin n) (Fin n) ℝ
  /-- Positive reference total population $N_k$ of each city $k$. -/
  N : Fin n → ℝ
  /-- Disease-related mortality rate $\mu_{1k}$ during exposure in city $k$. -/
  μ₁ : Fin n → ℝ
  /-- Disease-related mortality rate $\mu_{2k}$ during non-hospitalized infection in city $k$. -/
  μ₂ : Fin n → ℝ
  /-- Incubation-to-infective transit rate $r_k$ in city $k$. -/
  r : Fin n → ℝ
  /-- Hospitalization rate $\delta_k$ of infective individuals in city $k$. -/
  δ : Fin n → ℝ
  /-- Time-varying hospitalization recovery rate $\lambda_k(t)$ in city $k$. -/
  lam : Fin n → ℝ → ℝ
  /-- Time-varying hospitalization mortality rate $\kappa_k(t)$ in city $k$. -/
  κ : Fin n → ℝ → ℝ
  /-- Positive uniform bound $M_{1k}$ on $|\lambda_k(t)|$ for $t \ge 0$. -/
  M₁ : Fin n → ℝ
  /-- Positive uniform bound $M_{2k}$ on $|\kappa_k(t)|$ for $t \ge 0$. -/
  M₂ : Fin n → ℝ

/-- Standing positivity, continuity, and boundedness conditions on `SEIHDRParams n`.

Note that $\beta_{kj} \ge 0$ accommodates both strictly positive coupling ($\beta_{kj} > 0$) and
the isolated-city regime ($\beta_{kj} = 0$ for $j \ne k$), while $\lambda_k(t), \kappa_k(t) \ge 0$
encodes biological nonnegativity of recovery and mortality rates. -/
structure IsValidSEIHDRParams {n : ℕ} (p : SEIHDRParams n) : Prop where
  /-- Positivity of the fractional derivative order $\alpha > 0$. -/
  hα_pos : 0 < p.α
  /-- Upper bound $\alpha \le 1$ on the fractional derivative order. -/
  hα_le : p.α ≤ 1
  /-- Nonnegativity of all inter-city transmission rates $\beta_{kj} \ge 0$. -/
  hβ_nonneg : ∀ k j, 0 ≤ p.β k j
  /-- Positivity of city reference populations $N_k > 0$. -/
  hN_pos : ∀ k, 0 < p.N k
  /-- Positivity of exposed mortality rates $\mu_{1k} > 0$. -/
  hμ₁_pos : ∀ k, 0 < p.μ₁ k
  /-- Positivity of infective mortality rates $\mu_{2k} > 0$. -/
  hμ₂_pos : ∀ k, 0 < p.μ₂ k
  /-- Positivity of incubation transit rates $r_k > 0$. -/
  hr_pos : ∀ k, 0 < p.r k
  /-- Positivity of hospitalization rates $\delta_k > 0$. -/
  hδ_pos : ∀ k, 0 < p.δ k
  /-- Positivity of recovery-rate upper bounds $M_{1k} > 0$. -/
  hM₁_pos : ∀ k, 0 < p.M₁ k
  /-- Positivity of hospitalization-mortality upper bounds $M_{2k} > 0$. -/
  hM₂_pos : ∀ k, 0 < p.M₂ k
  /-- Continuity of $\lambda_k$ on $\mathbb{R}$. -/
  hlam_cont : ∀ k, Continuous (p.lam k)
  /-- Continuity of $\kappa_k$ on $\mathbb{R}$. -/
  hκ_cont : ∀ k, Continuous (p.κ k)
  /-- Nonnegativity of $\lambda_k(t)$ for $t \ge 0$. -/
  hlam_nonneg : ∀ k t, 0 ≤ t → 0 ≤ p.lam k t
  /-- Nonnegativity of $\kappa_k(t)$ for $t \ge 0$. -/
  hκ_nonneg : ∀ k t, 0 ≤ t → 0 ≤ p.κ k t
  /-- Uniform bound $|\lambda_k(t)| \le M_{1k}$ for $t \ge 0$. -/
  hlam_bound : ∀ k t, 0 ≤ t → |p.lam k t| ≤ p.M₁ k
  /-- Uniform bound $|\kappa_k(t)| \le M_{2k}$ for $t \ge 0$. -/
  hκ_bound : ∀ k t, 0 ≤ t → |p.κ k t| ≤ p.M₂ k

/-- Force of infection
$\sum_{j=1}^n \beta_{kj} \left(\frac{S_k I_j}{N_k} + \frac{S_k E_j}{N_k}\right)$
entering city $k$ at state $x$. -/
def forceOfInfection {n : ℕ} (p : SEIHDRParams n) (x : Fin n → CityState) (k : Fin n) : ℝ :=
  ∑ j : Fin n, p.β k j * ((x k).S * (x j).I / p.N k + (x k).S * (x j).E / p.N k)

lemma forceOfInfection_def {n : ℕ} (p : SEIHDRParams n) (x : Fin n → CityState) (k : Fin n) :
    forceOfInfection p x k =
      ∑ j : Fin n, p.β k j * ((x k).S * (x j).I / p.N k + (x k).S * (x j).E / p.N k) := rfl

/-- Right-hand side vector field $F(t, x)$ of the $n$-city SEIHDR system. -/
def seihdrRhs {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState) (k : Fin n) :
    CityState where
  S := -forceOfInfection p x k
  E := forceOfInfection p x k - p.μ₁ k * (x k).E - p.r k * (x k).E
  I := p.r k * (x k).E - p.δ k * (x k).I - p.μ₂ k * (x k).I
  H := p.δ k * (x k).I - p.lam k t * (x k).H - p.κ k t * (x k).H
  R := p.lam k t * (x k).H
  D := p.μ₁ k * (x k).E + p.μ₂ k * (x k).I + p.κ k t * (x k).H

@[simp]
lemma seihdrRhs_S {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState) (k : Fin n) :
    (seihdrRhs p t x k).S = -forceOfInfection p x k := rfl

@[simp]
lemma seihdrRhs_E {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState) (k : Fin n) :
    (seihdrRhs p t x k).E =
      forceOfInfection p x k - p.μ₁ k * (x k).E - p.r k * (x k).E := rfl

@[simp]
lemma seihdrRhs_I {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState) (k : Fin n) :
    (seihdrRhs p t x k).I = p.r k * (x k).E - p.δ k * (x k).I - p.μ₂ k * (x k).I := rfl

@[simp]
lemma seihdrRhs_H {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState) (k : Fin n) :
    (seihdrRhs p t x k).H =
      p.δ k * (x k).I - p.lam k t * (x k).H - p.κ k t * (x k).H := rfl

@[simp]
lemma seihdrRhs_R {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState) (k : Fin n) :
    (seihdrRhs p t x k).R = p.lam k t * (x k).H := rfl

@[simp]
lemma seihdrRhs_D {n : ℕ} (p : SEIHDRParams n) (t : ℝ) (x : Fin n → CityState) (k : Fin n) :
    (seihdrRhs p t x k).D =
      p.μ₁ k * (x k).E + p.μ₂ k * (x k).I + p.κ k t * (x k).H := rfl

/-- Exact per-city population conservation identity: the sum of the six right-hand side rates
in city $k$ vanishes identically for every state $x$ and time $t$. -/
theorem total_seihdrRhs_eq_zero {n : ℕ} (p : SEIHDRParams n) (t : ℝ)
    (x : Fin n → CityState) (k : Fin n) :
    (seihdrRhs p t x k).total = 0 := by
  simp only [CityState.total_def, seihdrRhs_S, seihdrRhs_E, seihdrRhs_I,
    seihdrRhs_H, seihdrRhs_R, seihdrRhs_D]
  ring

/-- Disease-free equilibrium $E^0 = (S_1(0), 0, 0, 0, 0, 0, \dots, S_n(0), 0, 0, 0, 0, 0)$. -/
def diseaseFreeEquilibrium {n : ℕ} (S₀ : Fin n → ℝ) (k : Fin n) : CityState :=
  ⟨S₀ k, 0, 0, 0, 0, 0⟩

@[simp]
lemma diseaseFreeEquilibrium_S {n : ℕ} (S₀ : Fin n → ℝ) (k : Fin n) :
    (diseaseFreeEquilibrium S₀ k).S = S₀ k := rfl

@[simp]
lemma diseaseFreeEquilibrium_E {n : ℕ} (S₀ : Fin n → ℝ) (k : Fin n) :
    (diseaseFreeEquilibrium S₀ k).E = 0 := rfl

@[simp]
lemma diseaseFreeEquilibrium_I {n : ℕ} (S₀ : Fin n → ℝ) (k : Fin n) :
    (diseaseFreeEquilibrium S₀ k).I = 0 := rfl

@[simp]
lemma diseaseFreeEquilibrium_H {n : ℕ} (S₀ : Fin n → ℝ) (k : Fin n) :
    (diseaseFreeEquilibrium S₀ k).H = 0 := rfl

@[simp]
lemma diseaseFreeEquilibrium_R {n : ℕ} (S₀ : Fin n → ℝ) (k : Fin n) :
    (diseaseFreeEquilibrium S₀ k).R = 0 := rfl

@[simp]
lemma diseaseFreeEquilibrium_D {n : ℕ} (S₀ : Fin n → ℝ) (k : Fin n) :
    (diseaseFreeEquilibrium S₀ k).D = 0 := rfl

/-- The SEIHDR vector field vanishes identically at every disease-free equilibrium $E^0$. -/
theorem seihdrRhs_diseaseFreeEquilibrium {n : ℕ} (p : SEIHDRParams n) (t : ℝ)
    (S₀ : Fin n → ℝ) :
    seihdrRhs p t (diseaseFreeEquilibrium S₀) = 0 := by
  ext k <;> simp [seihdrRhs, forceOfInfection]

/-- Exponentially saturating hospitalization recovery rate
$\lambda(t) = \lambda_0 (1 - e^{\lambda_1 t})$. -/
def expRecoveryRate (lam₀ lam₁ t : ℝ) : ℝ :=
  lam₀ * (1 - Real.exp (lam₁ * t))

/-- Exponentially decaying hospitalization mortality rate
$\kappa(t) = \kappa_0 e^{-\kappa_1 t}$. -/
def expDeathRate (κ₀ κ₁ t : ℝ) : ℝ :=
  κ₀ * Real.exp (-κ₁ * t)

lemma expRecoveryRate_nonneg {lam₀ lam₁ t : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam₁ : lam₁ ≤ 0)
    (ht : 0 ≤ t) :
    0 ≤ expRecoveryRate lam₀ lam₁ t := by
  unfold expRecoveryRate
  have hexp : Real.exp (lam₁ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hlam₁ ht
  exact mul_nonneg hlam₀ (sub_nonneg.mpr hexp)

lemma expRecoveryRate_le {lam₀ lam₁ t : ℝ} (hlam₀ : 0 ≤ lam₀) :
    expRecoveryRate lam₀ lam₁ t ≤ lam₀ := by
  unfold expRecoveryRate
  have h1 : 1 - Real.exp (lam₁ * t) ≤ 1 := by
    linarith [Real.exp_pos (lam₁ * t)]
  calc
    lam₀ * (1 - Real.exp (lam₁ * t)) ≤ lam₀ * 1 :=
      mul_le_mul_of_nonneg_left h1 hlam₀
    _ = lam₀ := mul_one lam₀

lemma expDeathRate_nonneg {κ₀ κ₁ t : ℝ} (hκ₀ : 0 ≤ κ₀) :
    0 ≤ expDeathRate κ₀ κ₁ t :=
  mul_nonneg hκ₀ (Real.exp_nonneg _)

lemma expDeathRate_le {κ₀ κ₁ t : ℝ} (hκ₀ : 0 ≤ κ₀) (hκ₁ : 0 ≤ κ₁) (ht : 0 ≤ t) :
    expDeathRate κ₀ κ₁ t ≤ κ₀ := by
  unfold expDeathRate
  have hexp : Real.exp (-κ₁ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc
    κ₀ * Real.exp (-κ₁ * t) ≤ κ₀ * 1 := mul_le_mul_of_nonneg_left hexp hκ₀
    _ = κ₀ := mul_one κ₀

/-- Concrete $2$-city parameter instance with exponential time-varying recovery and death rates,
serving as a non-vacuous witness for `IsValidSEIHDRParams`. -/
def sampleSEIHDRParams : SEIHDRParams 2 where
  α := 1 / 2
  β := Matrix.of fun k j ↦ if k = j then 1 / 4 else 1 / 20
  N := fun _ ↦ 1000
  μ₁ := fun _ ↦ 1 / 100
  μ₂ := fun _ ↦ 1 / 50
  r := fun _ ↦ 1 / 5
  δ := fun _ ↦ 1 / 4
  lam := fun _ t ↦ expRecoveryRate (1 / 10) (-1 / 10) t
  κ := fun _ t ↦ expDeathRate (1 / 50) (1 / 10) t
  M₁ := fun _ ↦ 1 / 10
  M₂ := fun _ ↦ 1 / 50

/-- Proof that `sampleSEIHDRParams` satisfies all hypotheses of `IsValidSEIHDRParams`. -/
theorem sampleValidSEIHDRParams : IsValidSEIHDRParams sampleSEIHDRParams where
  hα_pos := by norm_num [sampleSEIHDRParams]
  hα_le := by norm_num [sampleSEIHDRParams]
  hβ_nonneg k j := by
    simp only [sampleSEIHDRParams, Matrix.of_apply]
    split_ifs <;> norm_num
  hN_pos _ := by norm_num [sampleSEIHDRParams]
  hμ₁_pos _ := by norm_num [sampleSEIHDRParams]
  hμ₂_pos _ := by norm_num [sampleSEIHDRParams]
  hr_pos _ := by norm_num [sampleSEIHDRParams]
  hδ_pos _ := by norm_num [sampleSEIHDRParams]
  hM₁_pos _ := by norm_num [sampleSEIHDRParams]
  hM₂_pos _ := by norm_num [sampleSEIHDRParams]
  hlam_cont _ := by
    unfold sampleSEIHDRParams expRecoveryRate
    fun_prop
  hκ_cont _ := by
    unfold sampleSEIHDRParams expDeathRate
    fun_prop
  hlam_nonneg _ t ht :=
    expRecoveryRate_nonneg (by norm_num) (by norm_num) ht
  hκ_nonneg _ _ _ :=
    expDeathRate_nonneg (by norm_num)
  hlam_bound _ t ht := by
    dsimp only [sampleSEIHDRParams]
    have h0 := expRecoveryRate_nonneg (lam₀ := 1 / 10) (lam₁ := -1 / 10) (by norm_num)
      (by norm_num) ht
    have h1 := expRecoveryRate_le (lam₀ := 1 / 10) (lam₁ := -1 / 10) (t := t) (by norm_num)
    rw [abs_of_nonneg h0]
    exact h1
  hκ_bound _ t ht := by
    dsimp only [sampleSEIHDRParams]
    have h0 := expDeathRate_nonneg (κ₀ := 1 / 50) (κ₁ := 1 / 10) (t := t) (by norm_num)
    have h1 := expDeathRate_le (κ₀ := 1 / 50) (κ₁ := 1 / 10) (by norm_num) (by norm_num) ht
    rw [abs_of_nonneg h0]
    exact h1

end

end Papers.arxiv_2004_12308

end
