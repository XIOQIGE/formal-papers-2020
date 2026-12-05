module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Crosson, Samuel Slezak,
   "Classical Simulation of High Temperature Quantum Ising Models", arXiv:2002.02232,
   https://arxiv.org/abs/2002.02232, DOI: https://doi.org/10.22331/q-2025-07-09-1788. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Papers.arxiv_2002_02232.Model
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Path Integral Monte Carlo, Suzuki–Trotter Mapping, and Worldline Heat-Bath Dynamics

This module formalizes Section 2 (`eq:measure`, `eq:conddistrubution`, and worldline heat-bath
updates) of Elizabeth Crosson and Samuel Slezak, *Classical Simulation of High Temperature Quantum
Ising Models* (`arXiv:2002.02232`), together with the exact finite-`L` Suzuki–Trotter
quantum-to-classical mapping and its `L → ∞` Lie–Trotter convergence.

## Main definitions

* `Papers.arxiv_2002_02232.Worldline`, `Papers.arxiv_2002_02232.Config`: classical worldlines
  `Fin L → Bool` and full PIMC spin configurations `V → Fin L → Bool` (`main.tex:76`).
* `Papers.arxiv_2002_02232.pimcPMF`: the classical PIMC equilibrium distribution `π(z)`
  (`eq:measure`, `main.tex:78`).
* `Papers.arxiv_2002_02232.trotterOperator`: the `L`-slice Suzuki–Trotter operator
  `(exp(-(β/L) H_z) exp(-(β/L) H_x))^L`.
* `Papers.arxiv_2002_02232.condEnergy`, `Papers.arxiv_2002_02232.condWorldlinePMF`: the
  conditional worldline energy `g_j(z̄'_j | z)` and conditional distribution `π_j(z̄'_j | z)`
  (`eq:conddistrubution`, `main.tex:90-96`).
* `Papers.arxiv_2002_02232.worldlineHeatBath`: the worldline heat-bath Markov chain `P` on
  `Config V L` (`main.tex:84-87`).

## Main results

* `Papers.arxiv_2002_02232.trotterOperator_trace_eq` and
  `Papers.arxiv_2002_02232.pimcPMF_marginal_eq_trotter`: exact finite-`L` proportionality
  between the PIMC partition function `Z` and `Tr(T_L)`, and exact single-replica marginal
  identity (`main.tex:80-81`).
* `Papers.arxiv_2002_02232.tendsto_trotterOperator`,
  `Papers.arxiv_2002_02232.tendsto_pimcPMF_marginal`: Lie–Trotter convergence as `L → ∞` to the
  exact quantum Gibbs operator `exp(-β H)`, quantum partition function `𝒵`, and thermal
  computational-basis distribution `μ_β`.
* `Papers.arxiv_2002_02232.condWorldlinePMF_apply_toReal_eq_ratio`: exact verification that
  `condWorldlinePMF` is the conditional distribution of `pimcPMF` fixing all other worldlines.
* `Papers.arxiv_2002_02232.isReversible_worldlineHeatBath` and
  `Papers.arxiv_2002_02232.isStationary_worldlineHeatBath`: reversibility and stationarity of
  worldline heat-bath updates with respect to `pimcPMF`.
-/

public section

open Matrix Complex Filter Topology Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2002_02232

/-! ### Classical PIMC configurations, worldlines, and replicas -/

/-- A single qubit's classical worldline across `L` imaginary-time slices (`main.tex:76`). -/
abbrev Worldline (L : ℕ) := Fin L → Bool

/-- A classical PIMC configuration `z = [z̄_1, …, z̄_n]` on `V` qubits and `L` Trotter slices
(`main.tex:76`). -/
abbrev Config (V : Type*) (L : ℕ) := V → Worldline L

/-- The `k`-th replica (imaginary-time slice) `z_k ∈ Bool^V` of a PIMC configuration. -/
def replica {V : Type*} {L : ℕ} (z : Config V L) (k : Fin L) : V → Bool :=
  fun j ↦ z j k

/-- Cyclic successor `(k + 1) mod L` on Trotter slices `Fin L`. -/
def nextSlice {L : ℕ} (k : Fin L) : Fin L :=
  ⟨(k.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

theorem nextSlice_val {L : ℕ} (k : Fin L) : (nextSlice k).val = (k.val + 1) % L := by
  rfl

/-- Cyclic shift `(k + r) mod L` on Trotter slices `Fin L`. -/
def shiftSlice {L : ℕ} (r k : Fin L) : Fin L :=
  ⟨(k.val + r.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

private theorem shiftSlice_nextSlice {L : ℕ} (r k : Fin L) :
    shiftSlice r (nextSlice k) = nextSlice (shiftSlice r k) := by
  ext
  simp only [shiftSlice, nextSlice, Nat.mod_add_mod]
  congr 1
  omega

private theorem shiftSlice_bijective {L : ℕ} (r : Fin L) :
    Function.Bijective (shiftSlice r) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro k₁ k₂ h
  have hval : (k₁.val + r.val) % L = (k₂.val + r.val) % L := congr_arg Fin.val h
  have hL : 0 < L := Nat.zero_lt_of_lt k₁.isLt
  have hmod : (k₁.val + r.val + (L - r.val)) % L = (k₂.val + r.val + (L - r.val)) % L := by
    rw [Nat.add_mod, hval, ← Nat.add_mod]
  have h1 : k₁.val + r.val + (L - r.val) = k₁.val + L := by omega
  have h2 : k₂.val + r.val + (L - r.val) = k₂.val + L := by omega
  rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt k₁.isLt,
    Nat.mod_eq_of_lt k₂.isLt] at hmod
  exact Fin.ext hmod

/-- The number of imaginary-time spin flips `|{k : z_{jk} ≠ z_{j(k+1)}}|` along a periodic
worldline (`main.tex:81`). -/
def jumpCount {L : ℕ} (w : Worldline L) : ℕ :=
  (Finset.univ.filter fun k : Fin L ↦ w k ≠ w (nextSlice k)).card

/-- A constant worldline has zero jumps. -/
theorem jumpCount_const {L : ℕ} (b : Bool) : jumpCount (fun _ : Fin L ↦ b) = 0 := by
  simp [jumpCount]

/-- Cyclic shifts of a worldline preserve its jump count. -/
theorem jumpCount_shift {L : ℕ} (r : Fin L) (w : Worldline L) :
    jumpCount (fun k ↦ w (shiftSlice r k)) = jumpCount w := by
  unfold jumpCount
  refine Finset.card_bij (fun k _ ↦ shiftSlice r k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [← shiftSlice_nextSlice]
  · intro k₁ _ k₂ _ h
    exact (shiftSlice_bijective r).1 h
  · intro k hk
    obtain ⟨k₀, rfl⟩ := (shiftSlice_bijective r).2 k
    refine ⟨k₀, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [shiftSlice_nextSlice]

/-- The single-worldline kinetic weight `φ_j(w) = tanh(β Γ_j / L)^{jumpCount w}`
(`main.tex:81`). -/
noncomputable def worldlineWeight (β Γj : ℝ) (L : ℕ) (w : Worldline L) : ℝ :=
  (Real.tanh (β * Γj / L)) ^ jumpCount w

theorem worldlineWeight_nonneg {β Γj : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γj) (L : ℕ)
    (w : Worldline L) : 0 ≤ worldlineWeight β Γj L w := by
  unfold worldlineWeight
  exact pow_nonneg (Real.tanh_nonneg (by positivity)) _

theorem worldlineWeight_const (β Γj : ℝ) (L : ℕ) (b : Bool) :
    worldlineWeight β Γj L (fun _ ↦ b) = 1 := by
  simp [worldlineWeight, jumpCount_const]

theorem worldlineWeight_shift (β Γj : ℝ) {L : ℕ} (r : Fin L) (w : Worldline L) :
    worldlineWeight β Γj L (fun k ↦ w (shiftSlice r k)) = worldlineWeight β Γj L w := by
  simp [worldlineWeight, jumpCount_shift]

/-! ### PIMC Equilibrium Distribution (`eq:measure`, `main.tex:78`) -/

section Weight

variable {V : Type*} [Fintype V] (M : TransverseIsingModel V)

/-- Total classical energy summed across all `L` Trotter slices. -/
noncomputable def configEnergy {L : ℕ} (z : Config V L) : ℝ :=
  ∑ k : Fin L, M.classicalEnergy (replica z k)

theorem configEnergy_eq {L : ℕ} (z : Config V L) :
    configEnergy M z = ∑ k : Fin L, M.classicalEnergy (replica z k) := by
  rfl

theorem configEnergy_scaleClassical {L : ℕ} (s : ℝ) (z : Config V L) :
    configEnergy (M.scaleClassical s) z = s * configEnergy M z := by
  simp only [configEnergy, TransverseIsingModel.classicalEnergy_scaleClassical, Finset.mul_sum]

/-- Unnormalized PIMC Boltzmann weight
`exp(-(β / L) ∑_k E_cl(z_k)) ∏_j φ_j(z̄_j)` (`eq:measure`, `main.tex:78`). -/
noncomputable def pimcWeight (β : ℝ) {L : ℕ} (z : Config V L) : ℝ :=
  Real.exp (-(β / L) * configEnergy M z) * ∏ j : V, worldlineWeight β (M.Γ j) L (z j)

theorem pimcWeight_eq (β : ℝ) {L : ℕ} (z : Config V L) :
    pimcWeight M β z =
      Real.exp (-(β / L) * configEnergy M z) * ∏ j : V, worldlineWeight β (M.Γ j) L (z j) := by
  rfl

theorem pimcWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (hM : M.IsStoquastic) {L : ℕ}
    (z : Config V L) : 0 ≤ pimcWeight M β z := by
  unfold pimcWeight
  exact mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun j _ ↦ worldlineWeight_nonneg hβ (hM.nonneg j) L (z j))

/-- Shifting all worldlines cyclically by `r : Fin L` preserves `pimcWeight`. -/
theorem pimcWeight_shift (β : ℝ) {L : ℕ} (r : Fin L) (z : Config V L) :
    pimcWeight M β (fun j k ↦ z j (shiftSlice r k)) = pimcWeight M β z := by
  unfold pimcWeight configEnergy
  congr 1
  · congr 2
    exact Fintype.sum_bijective (shiftSlice r) (shiftSlice_bijective r) _ _ fun _ ↦ rfl
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact worldlineWeight_shift β (M.Γ j) r (z j)

/-- The `L`-slice `cosh` prefactor `∏_j cosh(β Γ_j / L)^L` relating `Tr(T_L)` to `pimcPartition`. -/
noncomputable def trotterCoshFactor (β : ℝ) (L : ℕ) : ℝ :=
  ∏ j : V, Real.cosh (β * M.Γ j / L) ^ L

theorem trotterCoshFactor_pos (β : ℝ) (L : ℕ) :
    0 < trotterCoshFactor M β L :=
  Finset.prod_pos fun _ _ ↦ pow_pos (Real.cosh_pos _) L

theorem trotterCoshFactor_scaleClassical (s β : ℝ) (L : ℕ) :
    trotterCoshFactor (M.scaleClassical s) β L = trotterCoshFactor M β L := by
  simp [trotterCoshFactor, TransverseIsingModel.scaleClassical_Γ]

end Weight

section Equilibrium

variable {V : Type*} [Fintype V] [DecidableEq V] (M : TransverseIsingModel V)

/-- The PIMC classical partition function `Z` normalizing `eq:measure` (`main.tex:78-80`). -/
noncomputable def pimcPartition (β : ℝ) (L : ℕ) : ℝ :=
  ∑ z : Config V L, pimcWeight M β z

theorem pimcPartition_eq (β : ℝ) (L : ℕ) :
    pimcPartition M β L = ∑ z : Config V L, pimcWeight M β z := by
  rfl

/-- The PIMC partition function is strictly positive for any `β ≥ 0` and stoquastic model `M`. -/
theorem pimcPartition_pos {β : ℝ} (hβ : 0 ≤ β) (hM : M.IsStoquastic) (L : ℕ) :
    0 < pimcPartition M β L := by
  unfold pimcPartition
  refine Finset.sum_pos' (fun z _ ↦ pimcWeight_nonneg M hβ hM z) ?_
  refine ⟨fun _ _ ↦ false, Finset.mem_univ _, ?_⟩
  simp only [pimcWeight, worldlineWeight_const, Finset.prod_const_one, mul_one]
  exact Real.exp_pos _

/-- The PIMC equilibrium distribution `π(z)` on `Config V L` (`eq:measure`, `main.tex:78`). -/
noncomputable def pimcPMF (β : ℝ) (L : ℕ) (hβ : 0 ≤ β) (hM : M.IsStoquastic) :
    PMF (Config V L) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (pimcWeight M β z / pimcPartition M β L)) <| by
    have hZ : 0 < pimcPartition M β L := pimcPartition_pos M hβ hM L
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun z _ ↦ div_nonneg (pimcWeight_nonneg M hβ hM z) hZ.le),
      ← Finset.sum_div, show (∑ z : Config V L, pimcWeight M β z) = pimcPartition M β L from rfl,
      div_self hZ.ne', ENNReal.ofReal_one]

theorem pimcPMF_apply {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic) (z : Config V L) :
    pimcPMF M β L hβ hM z = ENNReal.ofReal (pimcWeight M β z / pimcPartition M β L) := by
  simp [pimcPMF]

theorem pimcPMF_apply_toReal {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (z : Config V L) :
    (pimcPMF M β L hβ hM z).toReal = pimcWeight M β z / pimcPartition M β L := by
  rw [pimcPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (pimcWeight_nonneg M hβ hM z) (pimcPartition_pos M hβ hM L).le)]

/-- Every Trotter slice `k : Fin L` has the same single-replica marginal distribution under
`pimcPMF`. -/
theorem pimcPMF_marginal_eq_zero {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (k : Fin L) :
    (pimcPMF M β L hβ hM).map (fun z ↦ replica z k) =
      (pimcPMF M β L hβ hM).map (fun z ↦ replica z ⟨0, Nat.zero_lt_of_lt k.isLt⟩) := by
  ext s
  simp only [PMF.map_apply, tsum_fintype]
  let φ : Config V L → Config V L := fun z j t ↦ z j (shiftSlice k t)
  have hbij : Function.Bijective φ := by
    refine ⟨fun z₁ z₂ h ↦ ?_, fun z ↦ ?_⟩
    · ext j t
      obtain ⟨t₀, rfl⟩ := (shiftSlice_bijective k).2 t
      exact congr_fun (congr_fun h j) t₀
    · refine ⟨fun j t ↦ z j ((Equiv.ofBijective _ (shiftSlice_bijective k)).symm t), ?_⟩
      ext j t
      change z j ((Equiv.ofBijective _ (shiftSlice_bijective k)).symm (shiftSlice k t)) = z j t
      simp
  refine Fintype.sum_bijective φ hbij _ _ fun z ↦ ?_
  have hrep : replica (φ z) ⟨0, Nat.zero_lt_of_lt k.isLt⟩ = replica z k := by
    ext j
    simp only [replica, φ, shiftSlice, zero_add, Nat.mod_eq_of_lt k.isLt]
  rw [hrep, pimcPMF_apply, pimcPMF_apply, pimcWeight_shift]

end Equilibrium

/-! ### Exact Finite-`L` Suzuki–Trotter Mapping and `L → ∞` Convergence -/

section SuzukiTrotter

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pow_smul_eq_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X P₁ P₂ : Matrix ι ι ℂ) (hsum : P₁ + P₂ = 1) (h1 : P₁ * X = P₁) (h2 : P₂ * X = -P₂)
    (θ : ℝ) : ∀ n : ℕ, ((θ : ℂ) • X) ^ n = (θ ^ n : ℝ) • P₁ + ((-θ) ^ n : ℝ) • P₂ := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, one_smul, hsum]
  | succ n ih =>
    have hX : (θ : ℂ) • X = θ • X := rfl
    rw [pow_succ, ih, hX, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, h1, h2, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul, ← pow_succ]
    congr 2
    rw [pow_succ]
    ring

/-- For any involutive matrix `X` (`X * X = 1`), `exp (θ • X) = cosh θ • 1 + sinh θ • X`. -/
theorem exp_smul_of_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : X * X = 1) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • X) =
      (Real.cosh θ : ℂ) • (1 : Matrix ι ι ℂ) + (Real.sinh θ : ℂ) • X := by
  let P₁ : Matrix ι ι ℂ := ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) + X)
  let P₂ : Matrix ι ι ℂ := ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) - X)
  have hsumP : P₁ + P₂ = 1 := by
    ext i j
    simp only [P₁, P₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hP1X : P₁ * X = P₁ := by
    simp only [P₁, Matrix.smul_mul, add_mul, one_mul, hX, add_comm]
  have hP2X : P₂ * X = -P₂ := by
    simp only [P₂, Matrix.smul_mul, sub_mul, one_mul, hX, ← smul_neg, neg_sub]
  have hpow := pow_smul_eq_idempotent X P₁ P₂ hsumP hP1X hP2X θ
  ext i j
  have hseries := Matrix.exp_series_hasSum_exp_apply ((θ : ℂ) • X) i j
  have h1 : HasSum (fun n : ℕ ↦ (θ ^ n / n.factorial : ℝ) • P₁ i j) (Real.exp θ • P₁ i j) := by
    have hr := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) θ
    rw [← Real.exp_eq_exp_ℝ] at hr
    exact hr.smul_const (P₁ i j)
  have h2 : HasSum (fun n : ℕ ↦ ((-θ) ^ n / n.factorial : ℝ) • P₂ i j)
      (Real.exp (-θ) • P₂ i j) := by
    have hr := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-θ)
    rw [← Real.exp_eq_exp_ℝ] at hr
    exact hr.smul_const (P₂ i j)
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • (((θ : ℂ) • X) ^ n) i j)
      (Real.exp θ • P₁ i j + Real.exp (-θ) • P₂ i j) := by
    refine (h1.add h2).congr_fun fun n ↦ ?_
    rw [hpow n, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_add]
    congr 1
    · rw [Rat.smul_def, Complex.real_smul, Complex.real_smul, ← mul_assoc]
      congr 1; push_cast; ring
    · rw [Rat.smul_def, Complex.real_smul, Complex.real_smul, ← mul_assoc]
      congr 1; push_cast; ring
  rw [hseries.unique hsum]
  simp only [P₁, P₂, Real.cosh_eq, Real.sinh_eq, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- Closed form of the single-qubit transverse exponential `exp(θ X_i)`. -/
theorem exp_smul_pauliXAt (i : V) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • pauliXAt i) =
      (Real.cosh θ : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        (Real.sinh θ : ℂ) • pauliXAt i :=
  exp_smul_of_mul_self_eq_one (pauliXAt i) (pauliXAt_mul_self i) θ

private theorem noncommProd_exp_pauliXAt_apply (s : Finset V) (θ : V → ℝ)
    (hcomm : (s : Set V).Pairwise
      (Function.onFun Commute fun i ↦ NormedSpace.exp ((θ i : ℂ) • pauliXAt i)))
    (z z' : V → Bool) :
    s.noncommProd (fun i ↦ NormedSpace.exp ((θ i : ℂ) • pauliXAt i)) hcomm z z' =
      if ∀ j ∉ s, z j = z' j then
        ∏ j ∈ s, if z j = z' j then (Real.cosh (θ j) : ℂ) else (Real.sinh (θ j) : ℂ)
      else 0 := by
  induction s using Finset.induction generalizing z with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp only [Matrix.one_apply, Finset.notMem_empty, not_false_eq_true, forall_const,
      Finset.prod_empty]
    by_cases h : z = z'
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun hall ↦ h (funext hall))]
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem s i _ hcomm hi, Matrix.mul_apply, exp_smul_pauliXAt]
    set hcs := hcomm.mono fun _ ↦ Finset.mem_insert_of_mem
    have hmul :
        ∑ w : V → Bool,
            (((Real.cosh (θ i) : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
              (Real.sinh (θ i) : ℂ) • pauliXAt i) z w) *
            s.noncommProd (fun j ↦ NormedSpace.exp ((θ j : ℂ) • pauliXAt j)) hcs w z' =
          (Real.cosh (θ i) : ℂ) *
            s.noncommProd (fun j ↦ NormedSpace.exp ((θ j : ℂ) • pauliXAt j)) hcs z z' +
          (Real.sinh (θ i) : ℂ) *
            s.noncommProd (fun j ↦ NormedSpace.exp ((θ j : ℂ) • pauliXAt j)) hcs
              (Function.update z i (!z i)) z' := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ z) h
      · rw [Finset.sum_eq_single (Function.update z i (!z i))]
        · simp [pauliXAt_apply]
        · intro w _ hw; simp [pauliXAt_apply, hw]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul, ih hcs z, ih hcs (Function.update z i (!z i))]
    by_cases hall : ∀ j ∉ insert i s, z j = z' j
    · rw [ite_eq_left hall, Finset.prod_insert hi]
      have hupd_prod :
          ∏ j ∈ s, (if Function.update z i (!z i) j = z' j then (Real.cosh (θ j) : ℂ)
            else (Real.sinh (θ j) : ℂ)) =
          ∏ j ∈ s, (if z j = z' j then (Real.cosh (θ j) : ℂ) else (Real.sinh (θ j) : ℂ)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        rw [Function.update_of_ne hji]
      by_cases hzi : z i = z' i
      · have hs1 : ∀ j ∉ s, z j = z' j := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; exact hzi
          · exact hall j (by simp [hji, hj])
        have hs2 : ¬(∀ j ∉ s, Function.update z i (!z i) j = z' j) := fun h ↦ by
          have := h i hi
          rw [Function.update_self, ← hzi] at this
          exact (Bool.not_eq_self _).mp this
        rw [ite_eq_left hs1, ite_eq_right hs2, ite_eq_left hzi, mul_zero, add_zero]
      · have hs1 : ¬(∀ j ∉ s, z j = z' j) := fun h ↦ hzi (h i hi)
        have hs2 : ∀ j ∉ s, Function.update z i (!z i) j = z' j := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self]
            cases h1 : z j <;> cases h2 : z' j <;> simp_all
          · rw [Function.update_of_ne hji]
            exact hall j (by simp [hji, hj])
        rw [ite_eq_right hs1, ite_eq_left hs2, ite_eq_right hzi, mul_zero, zero_add, hupd_prod]
    · rw [ite_eq_right hall]
      have hs1 : ¬(∀ j ∉ s, z j = z' j) := fun h ↦ hall fun j hj ↦
        h j (fun hjs ↦ hj (Finset.mem_insert_of_mem hjs))
      have hs2 : ¬(∀ j ∉ s, Function.update z i (!z i) j = z' j) := fun h ↦ hall fun j hj ↦ by
        have hji : j ≠ i := fun heq ↦ hj (heq ▸ Finset.mem_insert_self i s)
        have hjs : j ∉ s := fun hjs ↦ hj (Finset.mem_insert_of_mem hjs)
        simpa [Function.update_of_ne hji] using h j hjs
      rw [ite_eq_right hs1, ite_eq_right hs2, mul_zero, mul_zero, add_zero]

/-- Entrywise formula for `exp(-t H_x) = exp(t ∑_i Γ_i X_i)` in the computational basis. -/
theorem exp_transverseHamiltonian_apply (M : TransverseIsingModel V) (t : ℝ) (z z' : V → Bool) :
    NormedSpace.exp (-(t : ℂ) • M.transverseHamiltonian) z z' =
      (((∏ j : V, Real.cosh (t * M.Γ j)) *
        ∏ j : V, (Real.tanh (t * M.Γ j)) ^ (if z j ≠ z' j then 1 else 0) : ℝ) : ℂ) := by
  have harg : -(t : ℂ) • M.transverseHamiltonian =
      ∑ j : V, ((t * M.Γ j : ℝ) : ℂ) • pauliXAt j := by
    rw [M.transverseHamiltonian_eq, neg_smul, smul_neg, neg_neg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, Complex.ofReal_mul]
  have hcomm_sum : ((Finset.univ : Finset V) : Set V).Pairwise
      (Function.onFun Commute fun j ↦ ((t * M.Γ j : ℝ) : ℂ) • pauliXAt j) :=
    fun i _ j _ _ ↦ ((commute_pauliXAt i j).smul_left _).smul_right _
  rw [harg, Matrix.exp_sum_of_commute Finset.univ
    (fun j ↦ ((t * M.Γ j : ℝ) : ℂ) • pauliXAt j) hcomm_sum]
  have hprod_eq := noncommProd_exp_pauliXAt_apply Finset.univ (fun j ↦ t * M.Γ j)
    (fun i _ j _ _ ↦ ((commute_pauliXAt i j).smul_left _).smul_right _ |>.exp) z z'
  rw [show Finset.univ.noncommProd (fun i ↦ NormedSpace.exp (((t * M.Γ i : ℝ) : ℂ) • pauliXAt i))
      (fun _ hi _ hj _ ↦ (hcomm_sum.forall₂ hi hj).exp) z z' =
      Finset.univ.noncommProd (fun i ↦ NormedSpace.exp (((t * M.Γ i : ℝ) : ℂ) • pauliXAt i))
      (fun i _ j _ _ ↦ ((commute_pauliXAt i j).smul_left _).smul_right _ |>.exp) z z' from rfl,
    hprod_eq]
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, ite_true]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : z j = z' j
  · simp [h]
  · simp only [ite_eq_right h, ite_eq_left h, pow_one]
    have hct : Real.cosh (t * M.Γ j) * Real.tanh (t * M.Γ j) = Real.sinh (t * M.Γ j) := by
      rw [Real.tanh_eq, Real.cosh_eq, Real.sinh_eq]
      have hpos : Real.exp (t * M.Γ j) + Real.exp (-(t * M.Γ j)) ≠ 0 := by positivity
      field_simp
    exact_mod_cast hct.symm

/-- Single Suzuki–Trotter slice transfer operator `exp(-(β/L) H_z) exp(-(β/L) H_x)`. -/
noncomputable def trotterStep (M : TransverseIsingModel V) (β : ℝ) (L : ℕ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp (-((β / L : ℝ) : ℂ) • M.diagHamiltonian) *
    NormedSpace.exp (-((β / L : ℝ) : ℂ) • M.transverseHamiltonian)

theorem trotterStep_eq (M : TransverseIsingModel V) (β : ℝ) (L : ℕ) :
    trotterStep M β L =
      NormedSpace.exp (-((β / L : ℝ) : ℂ) • M.diagHamiltonian) *
        NormedSpace.exp (-((β / L : ℝ) : ℂ) • M.transverseHamiltonian) := by
  rfl

/-- Full `L`-slice Suzuki–Trotter operator `(exp(-(β/L) H_z) exp(-(β/L) H_x))^L`. -/
noncomputable def trotterOperator (M : TransverseIsingModel V) (β : ℝ) (L : ℕ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  (trotterStep M β L) ^ L

theorem trotterOperator_eq (M : TransverseIsingModel V) (β : ℝ) (L : ℕ) :
    trotterOperator M β L = (trotterStep M β L) ^ L := by
  rfl

private theorem exp_diagonal_entry {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    NormedSpace.exp (Matrix.diagonal fun w ↦ (d w : ℂ)) =
      Matrix.diagonal fun w ↦ (Real.exp (d w) : ℂ) := by
  ext u v
  have hs := Matrix.exp_series_hasSum_exp_apply (Matrix.diagonal fun w ↦ (d w : ℂ)) u v
  by_cases huv : u = v
  · subst huv
    have h1 : HasSum (fun n : ℕ ↦ ((d u ^ n / n.factorial : ℝ) : ℂ)) (Real.exp (d u) : ℂ) := by
      have hr := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (d u)
      rw [← Real.exp_eq_exp_ℝ] at hr
      simpa using hr.smul_const (1 : ℂ)
    have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) •
        ((Matrix.diagonal fun w ↦ (d w : ℂ)) ^ n) u u) (Real.exp (d u) : ℂ) := by
      refine h1.congr_fun fun n ↦ ?_
      rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply, Rat.smul_def]
      push_cast; ring
    rw [hs.unique h2, Matrix.diagonal_apply_eq]
  · have h0 : HasSum (fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) •
        ((Matrix.diagonal fun w ↦ (d w : ℂ)) ^ n) u v) 0 := by
      refine hasSum_zero.congr_fun fun n ↦ ?_
      rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ huv, smul_zero]
    rw [hs.unique h0, Matrix.diagonal_apply_ne _ huv]

private theorem trotterStep_apply (M : TransverseIsingModel V) (β : ℝ) (L : ℕ)
    (z z' : V → Bool) :
    trotterStep M β L z z' =
      ((Real.exp (-(β / L) * M.classicalEnergy z) *
        (∏ j : V, Real.cosh (β * M.Γ j / L)) *
        (∏ j : V, (Real.tanh (β * M.Γ j / L)) ^ (if z j ≠ z' j then 1 else 0)) : ℝ) : ℂ) := by
  unfold trotterStep
  have hsmul_diag : -((β / L : ℝ) : ℂ) • M.diagHamiltonian =
      Matrix.diagonal fun w ↦ ((-(β / L) * M.classicalEnergy w : ℝ) : ℂ) := by
    rw [M.diagHamiltonian_eq_diagonal]
    ext u v
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · push_cast; ring
    · simp
  have hdiag : NormedSpace.exp (-((β / L : ℝ) : ℂ) • M.diagHamiltonian) =
      Matrix.diagonal fun w ↦ (Real.exp (-(β / L) * M.classicalEnergy w) : ℂ) := by
    rw [hsmul_diag, exp_diagonal_entry]
  rw [hdiag, Matrix.diagonal_mul, exp_transverseHamiltonian_apply]
  have hmul : ∀ j : V, (β / L) * M.Γ j = β * M.Γ j / L := fun j ↦ by ring
  simp only [hmul]
  push_cast
  ring

private theorem matrix_pow_apply_eq_sum_paths {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : ∀ (m : ℕ) (a b : α),
    (A ^ (m + 1)) a b =
      ∑ p : Fin m → α,
        (∏ k : Fin m, A (if k.val = 0 then a else p ⟨k.val - 1, by omega⟩) (p k)) *
          A (if hm : m = 0 then a else p ⟨m - 1, by omega⟩) b := by
  intro m
  induction m with
  | zero =>
    intro a b
    simp [pow_one]
  | succ m ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    let e : (Fin (m + 1) → α) ≃ (Fin m → α) × α :=
      { toFun := fun f ↦ (fun k ↦ f k.castSucc, f (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ by
          ext k
          cases k using Fin.lastCases <;> simp [Fin.snoc]
        right_inv := fun ⟨g, x⟩ ↦ by
          ext k <;> simp [Fin.snoc] }
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv e _ _ fun f ↦ ?_).symm
    simp only [e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]
    have hlast : (if h : m + 1 = 0 then a else f ⟨m + 1 - 1, by omega⟩) = f (Fin.last m) := by
      simp [Fin.last]
    rw [hlast]
    have hmid : (if (Fin.last m).val = 0 then a else f ⟨(Fin.last m).val - 1, by omega⟩) =
        if hm : m = 0 then a else f ⟨m - 1, by omega⟩ := by
      simp only [Fin.val_last]
      split_ifs with hm <;> rfl
    rw [hmid]
    congr 1

/-- Exact finite-`L` diagonal Suzuki–Trotter identity (`main.tex:80-81`): for `L > 0`, the
`(z, z)` diagonal entry of `T_L` is `trotterCoshFactor` times the sum of `pimcWeight` over all
configurations with slice `0` equal to `z`. -/
theorem trotterOperator_diag_eq (M : TransverseIsingModel V) (β : ℝ) {L : ℕ} (hL : 0 < L)
    (z : V → Bool) :
    trotterOperator M β L z z =
      ((trotterCoshFactor M β L *
        ∑ cfg ∈ Finset.univ.filter (fun c : Config V L ↦ replica c ⟨0, hL⟩ = z),
          pimcWeight M β cfg : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
  unfold trotterOperator
  rw [matrix_pow_apply_eq_sum_paths]
  let S : Finset (Config V (m + 1)) :=
    Finset.univ.filter fun c ↦ replica c ⟨0, Nat.succ_pos m⟩ = z
  let toCfg : (Fin m → V → Bool) → Config V (m + 1) :=
    fun p j k ↦ if hk : k.val = 0 then z j else p ⟨k.val - 1, by omega⟩ j
  have hmem : ∀ p, toCfg p ∈ S := fun p ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    ext j
    simp [replica, toCfg]
  have hinj : ∀ p₁ p₂, toCfg p₁ = toCfg p₂ → p₁ = p₂ := fun p₁ p₂ h ↦ by
    ext k j
    have hk := congr_fun (congr_fun h j) k.succ
    simpa [toCfg] using hk
  have hsurj : ∀ c ∈ S, ∃ p, toCfg p = c := fun c hc ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨fun k j ↦ c j k.succ, ?_⟩
    ext j k
    cases k using Fin.cases with
    | zero =>
      have hj := congr_fun hc j
      simpa [toCfg, replica] using hj.symm
    | succ k' =>
      simp [toCfg]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun p _ ↦ toCfg p) (fun p _ ↦ hmem p) (fun p₁ _ p₂ _ h ↦ hinj p₁ p₂ h)
    (fun c hc ↦ let ⟨p, hp⟩ := hsurj c hc; ⟨p, Finset.mem_univ _, hp⟩) ?_
  intro p _
  have hprod_step :
      (∏ k : Fin m, trotterStep M β (m + 1)
          (if k.val = 0 then z else p ⟨k.val - 1, by omega⟩) (p k)) *
        trotterStep M β (m + 1) (if hm : m = 0 then z else p ⟨m - 1, by omega⟩) z =
      ∏ k : Fin (m + 1),
        trotterStep M β (m + 1) (replica (toCfg p) k) (replica (toCfg p) (nextSlice k)) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hr1 : replica (toCfg p) k.castSucc =
          if k.val = 0 then z else p ⟨k.val - 1, by omega⟩ := by
        ext j; simp only [replica, toCfg, Fin.val_castSucc]; split_ifs <;> rfl
      have hr2 : replica (toCfg p) (nextSlice k.castSucc) = p k := by
        ext j
        have hlt : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
        simp only [replica, toCfg, nextSlice, Fin.val_castSucc, Nat.mod_eq_of_lt hlt,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hr1, hr2]
    · have hr1 : replica (toCfg p) (Fin.last m) =
          if hm : m = 0 then z else p ⟨m - 1, by omega⟩ := by
        ext j; simp only [replica, toCfg, Fin.val_last]; split_ifs <;> rfl
      have hr2 : replica (toCfg p) (nextSlice (Fin.last m)) = z := by
        ext j
        simp only [replica, toCfg, nextSlice, Fin.val_last, Nat.mod_self, ↓reduceDIte]
      rw [hr1, hr2]
  rw [hprod_step]
  simp_rw [trotterStep_apply]
  norm_cast
  simp only [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hcosh : (∏ j : V, Real.cosh (β * M.Γ j / ↑(m + 1))) ^ (m + 1) =
      trotterCoshFactor M β (m + 1) := by
    unfold trotterCoshFactor
    rw [Finset.prod_pow]
  have htanh :
      ∏ k : Fin (m + 1),
          ∏ j : V, (Real.tanh (β * M.Γ j / ↑(m + 1))) ^
            (if replica (toCfg p) k j ≠ replica (toCfg p) (nextSlice k) j then 1 else 0) =
        ∏ j : V, worldlineWeight β (M.Γ j) (m + 1) (toCfg p j) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    unfold worldlineWeight jumpCount
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [replica]
    by_cases h : toCfg p j k = toCfg p j (nextSlice k) <;> simp [h]
  rw [hcosh, htanh]
  unfold pimcWeight configEnergy
  ring

/-- Exact finite-`L` trace proportionality (`main.tex:80`):
`Tr(T_L) = trotterCoshFactor M β L * pimcPartition M β L`. -/
theorem trotterOperator_trace_eq (M : TransverseIsingModel V) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    (trotterOperator M β L).trace =
      ((trotterCoshFactor M β L * pimcPartition M β L : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [trotterOperator_diag_eq M β hL]
  norm_cast
  rw [← Finset.mul_sum]
  congr 1
  unfold pimcPartition
  exact Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Config V L)))
    (t := (Finset.univ : Finset (V → Bool))) (g := fun c : Config V L ↦ replica c ⟨0, hL⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun c ↦ pimcWeight M β c)

/-- Exact finite-`L` single-replica marginal identity (`main.tex:81`): for every Trotter slice
`k : Fin L`, the single-replica marginal of `pimcPMF` equals the Trotter diagonal distribution
`⟨z | T_L | z⟩ / Tr(T_L)`. -/
theorem pimcPMF_marginal_eq_trotter (M : TransverseIsingModel V) {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) (k : Fin L) (z : V → Bool) :
    ((pimcPMF M β L hβ hM).map (fun c ↦ replica c k) z).toReal =
      (trotterOperator M β L z z).re / (trotterOperator M β L).trace.re := by
  have hL : 0 < L := Nat.zero_lt_of_lt k.isLt
  rw [pimcPMF_marginal_eq_zero M hβ hM k, trotterOperator_diag_eq M β hL z,
    trotterOperator_trace_eq M β hL, Complex.ofReal_re, Complex.ofReal_re]
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun c _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
  have hsum :
      ∑ c : Config V L,
          (if z = replica c ⟨0, hL⟩ then pimcPMF M β L hβ hM c else 0).toReal =
        (∑ c ∈ Finset.univ.filter (fun c : Config V L ↦ replica c ⟨0, hL⟩ = z),
          pimcWeight M β c) / pimcPartition M β L := by
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h : replica c ⟨0, hL⟩ = z
    · rw [ite_eq_left h.symm, ite_eq_left h, pimcPMF_apply_toReal]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
  trans ((∑ c ∈ Finset.univ.filter (fun c : Config V L ↦ replica c ⟨0, hL⟩ = z),
    pimcWeight M β c) / pimcPartition M β L)
  · rw [← hsum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h : z = replica c ⟨0, hL⟩ <;> simp [h]
  · have hC : trotterCoshFactor M β L ≠ 0 := (trotterCoshFactor_pos M β L).ne'
    rw [mul_div_mul_left _ _ hC]

/-! ### Lie–Trotter Convergence (`L → ∞`) -/

private theorem norm_pow_sub_pow_le {A : Type*} [NormedRing A] {a b : A} {r : ℝ}
    (hr : 0 ≤ r) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖a - b‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hsplit : a ^ (m + 2) - b ^ (m + 2) =
          a ^ (m + 1) * (a - b) + (a ^ (m + 1) - b ^ (m + 1)) * b := by
        rw [pow_succ a (m + 1), pow_succ b (m + 1), mul_sub, sub_mul]; abel
      rw [hsplit]
      have ha_pow : ‖a ^ (m + 1)‖ ≤ r ^ (m + 1) :=
        (norm_pow_le' a (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)
      calc ‖a ^ (m + 1) * (a - b) + (a ^ (m + 1) - b ^ (m + 1)) * b‖
          ≤ ‖a ^ (m + 1) * (a - b)‖ + ‖(a ^ (m + 1) - b ^ (m + 1)) * b‖ := norm_add_le _ _
        _ ≤ ‖a ^ (m + 1)‖ * ‖a - b‖ + ‖a ^ (m + 1) - b ^ (m + 1)‖ * ‖b‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ r ^ (m + 1) * ‖a - b‖ +
              ((m + 1 : ℕ) * r ^ m * ‖a - b‖) * r := by
            gcongr
            exact ih
        _ = ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖a - b‖ := by
            push_cast
            rw [pow_succ]
            ring

private theorem norm_exp_sub_one_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := A) x
  have hshift := (hasSum_nat_add_iff' 2).mpr hsum
  have hinit : ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ : ℝ) • x ^ i = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hinit] at hshift
  have hsub : NormedSpace.exp x - (1 + x) = NormedSpace.exp x - 1 - x := by abel
  rw [hsub] at hshift
  have hbd : HasSum (fun n : ℕ ↦ ‖x‖ ^ 2 * (‖x‖ ^ n / (n.factorial : ℝ)))
      (‖x‖ ^ 2 * Real.exp ‖x‖) := by
    have hr := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖x‖).mul_left (‖x‖ ^ 2)
    rwa [← Real.exp_eq_exp_ℝ] at hr
  have hterm : ∀ n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹ : ℝ) • x ^ (n + 2)‖ ≤
      ‖x‖ ^ 2 * (‖x‖ ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hfac_le : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    calc ‖x ^ (n + 2)‖ / ((n + 2).factorial : ℝ)
        ≤ ‖x‖ ^ (n + 2) / ((n + 2).factorial : ℝ) := by
          gcongr
          exact norm_pow_le' x (by omega)
      _ ≤ ‖x‖ ^ (n + 2) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
      _ = ‖x‖ ^ 2 * (‖x‖ ^ n / (n.factorial : ℝ)) := by rw [pow_add]; ring
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(((n + 2).factorial : ℝ)⁻¹ : ℝ) • x ^ (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hbd.summable
  rw [← hshift.tsum_eq, ← hbd.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum hterm hbd.summable)

/-- Lie–Trotter product formula in a complete normed `ℝ`-algebra (`‖1‖ ≤ 1`). -/
private theorem tendsto_lie_trotter_normedRing {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (X Y : A) :
    Tendsto (fun L : ℕ ↦ (NormedSpace.exp ((1 / (L : ℝ)) • X) *
      NormedSpace.exp ((1 / (L : ℝ)) • Y)) ^ L) atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ‖X‖ + ‖Y‖ with hMdef
  have hM : 0 ≤ M := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  set C : ℝ := M ^ 2 * Real.exp M * (1 + 2 * Real.exp (2 * M) + Real.exp M)
  have hC : 0 ≤ C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max N 1, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := le_of_max_le_right hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hLN : (N : ℝ) ≤ L := Nat.cast_le.mpr (le_of_max_le_left hL)
  set u : A := (1 / (L : ℝ)) • X
  set v : A := (1 / (L : ℝ)) • Y
  set a : A := NormedSpace.exp u * NormedSpace.exp v
  set b : A := NormedSpace.exp (u + v)
  have hbL : b ^ L = NormedSpace.exp (X + Y) := by
    rw [← NormedSpace.exp_nsmul]
    congr 1
    simp only [u, v, ← smul_add]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hLpos.ne', one_smul]
  have hu : ‖u‖ ≤ M / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg Y)) hLpos.le
  have hv : ‖v‖ ≤ M / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg X)) hLpos.le
  have huv : ‖u + v‖ ≤ M / L := by
    have h1' : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    have h2' : ‖u‖ + ‖v‖ = M / L := by
      simp only [u, v, hMdef, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L)]
      ring
    linarith
  have hML : M / L ≤ M := div_le_self hM (by exact_mod_cast hL1)
  have ha_le : ‖a‖ ≤ Real.exp (M / L) := by
    calc ‖NormedSpace.exp u * NormedSpace.exp v‖
        ≤ ‖NormedSpace.exp u‖ * ‖NormedSpace.exp v‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖u‖ * Real.exp ‖v‖ :=
          mul_le_mul (TauCeti.norm_exp_le_exp_norm h1 u) (TauCeti.norm_exp_le_exp_norm h1 v)
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (‖u‖ + ‖v‖) := (Real.exp_add _ _).symm
      _ = Real.exp (M / L) := by
          congr 1
          simp only [u, v, hMdef, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L)]
          ring
  have hb_le : ‖b‖ ≤ Real.exp (M / L) :=
    (TauCeti.norm_exp_le_exp_norm h1 (u + v)).trans (Real.exp_le_exp.mpr huv)
  set Ru : A := NormedSpace.exp u - 1 - u
  set Rv : A := NormedSpace.exp v - 1 - v
  set Ruv : A := NormedSpace.exp (u + v) - 1 - (u + v)
  have hdecomp : a - b = u * v + NormedSpace.exp u * Rv + Ru * (1 + v) - Ruv := by
    simp only [a, b, Ru, Rv, Ruv]
    noncomm_ring
  have hRu : ‖Ru‖ ≤ (M / L) ^ 2 * Real.exp M :=
    (norm_exp_sub_one_sub_le u).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
        (Real.exp_le_exp.mpr (hu.trans hML)) (Real.exp_pos _).le (by positivity))
  have hRv : ‖Rv‖ ≤ (M / L) ^ 2 * Real.exp M :=
    (norm_exp_sub_one_sub_le v).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        (Real.exp_le_exp.mpr (hv.trans hML)) (Real.exp_pos _).le (by positivity))
  have hRuv : ‖Ruv‖ ≤ (M / L) ^ 2 * Real.exp M :=
    (norm_exp_sub_one_sub_le (u + v)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) huv 2)
        (Real.exp_le_exp.mpr (huv.trans hML)) (Real.exp_pos _).le (by positivity))
  have hexpu : ‖NormedSpace.exp u‖ ≤ Real.exp M :=
    (TauCeti.norm_exp_le_exp_norm h1 u).trans (Real.exp_le_exp.mpr (hu.trans hML))
  have h1v : ‖(1 : A) + v‖ ≤ Real.exp M := by
    calc ‖(1 : A) + v‖ ≤ ‖(1 : A)‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add h1 (hv.trans hML)
      _ ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have hexp2 : Real.exp M * Real.exp M = Real.exp (2 * M) := by
    rw [← Real.exp_add, two_mul]
  have hab : ‖a - b‖ ≤ (M / L) ^ 2 * (1 + 2 * Real.exp (2 * M) + Real.exp M) := by
    rw [hdecomp]
    have h1' : ‖u * v‖ ≤ (M / L) ^ 2 :=
      (norm_mul_le u v).trans (by rw [sq]; exact mul_le_mul hu hv (norm_nonneg _) (by positivity))
    have h2' : ‖NormedSpace.exp u * Rv‖ ≤ (M / L) ^ 2 * Real.exp (2 * M) := by
      calc ‖NormedSpace.exp u * Rv‖ ≤ ‖NormedSpace.exp u‖ * ‖Rv‖ := norm_mul_le _ _
        _ ≤ Real.exp M * ((M / L) ^ 2 * Real.exp M) :=
            mul_le_mul hexpu hRv (norm_nonneg _) (Real.exp_pos _).le
        _ = (M / L) ^ 2 * (Real.exp M * Real.exp M) := by ring
        _ = (M / L) ^ 2 * Real.exp (2 * M) := by rw [hexp2]
    have h3' : ‖Ru * (1 + v)‖ ≤ (M / L) ^ 2 * Real.exp (2 * M) := by
      calc ‖Ru * (1 + v)‖ ≤ ‖Ru‖ * ‖(1 : A) + v‖ := norm_mul_le _ _
        _ ≤ ((M / L) ^ 2 * Real.exp M) * Real.exp M :=
            mul_le_mul hRu h1v (norm_nonneg _) (by positivity)
        _ = (M / L) ^ 2 * (Real.exp M * Real.exp M) := by ring
        _ = (M / L) ^ 2 * Real.exp (2 * M) := by rw [hexp2]
    have htri : ‖u * v + NormedSpace.exp u * Rv + Ru * (1 + v) - Ruv‖ ≤
        ‖u * v‖ + ‖NormedSpace.exp u * Rv‖ + ‖Ru * (1 + v)‖ + ‖Ruv‖ := by
      calc ‖u * v + NormedSpace.exp u * Rv + Ru * (1 + v) - Ruv‖
          ≤ ‖u * v + NormedSpace.exp u * Rv + Ru * (1 + v)‖ + ‖Ruv‖ := norm_sub_le _ _
        _ ≤ ‖u * v + NormedSpace.exp u * Rv‖ + ‖Ru * (1 + v)‖ + ‖Ruv‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖u * v‖ + ‖NormedSpace.exp u * Rv‖ + ‖Ru * (1 + v)‖ + ‖Ruv‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    linarith
  have hpow_bd := norm_pow_sub_pow_le (Real.exp_pos (M / L)).le ha_le hb_le L
  have hr_pow : Real.exp (M / L) ^ (L - 1) ≤ Real.exp M := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : ((L - 1 : ℕ) : ℝ) ≤ L := Nat.cast_le.mpr (Nat.sub_le L 1)
    calc ((L - 1 : ℕ) : ℝ) * (M / L) ≤ (L : ℝ) * (M / L) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = M := mul_div_cancel₀ M hLpos.ne'
  rw [dist_eq_norm, ← hbL]
  calc ‖a ^ L - b ^ L‖
      ≤ (L : ℝ) * Real.exp (M / L) ^ (L - 1) * ‖a - b‖ := hpow_bd
    _ ≤ (L : ℝ) * Real.exp M * ((M / L) ^ 2 * (1 + 2 * Real.exp (2 * M) + Real.exp M)) := by
        gcongr
    _ = C / L := by
        simp only [C]
        field_simp
    _ < ε := by
        rw [div_lt_iff₀ hLpos]
        have hlt : C / ε < L := lt_of_lt_of_le hN hLN
        linarith [(div_lt_iff₀ hε).mp hlt]

private theorem linfty_entry_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (u v : ι) :
    ‖B u v‖ ≤ (open scoped Matrix.Norms.Operator in ‖B‖) := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNorm_def]
  have hnn : ‖B u v‖₊ ≤ Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖B i j‖₊ :=
    (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := fun i ↦ ∑ j, ‖B i j‖₊) (Finset.mem_univ u))
  exact_mod_cast hnn

/-- **Lie–Trotter convergence** (`main.tex:76-82`): as the Trotter number `L → ∞`, the
Suzuki–Trotter operator `T_L` converges to the exact quantum Gibbs operator `exp(-β H)`. -/
theorem tendsto_trotterOperator (M : TransverseIsingModel V) (β : ℝ) :
    Tendsto (fun L : ℕ ↦ trotterOperator M β L) atTop (𝓝 (M.gibbsOperator β)) := by
  have hexp_eq : ∀ (A : Matrix (V → Bool) (V → Bool) ℂ),
      (open scoped Matrix.Norms.Operator in NormedSpace.exp A) = NormedSpace.exp A := fun A ↦ by
    ext u v
    have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ : ℚ) • (A ^ k) u v)
        ((open scoped Matrix.Norms.Operator in NormedSpace.exp A) u v) := by
      rw [HasSum, Metric.tendsto_nhds]
      intro ε hε
      have h' : open scoped Matrix.Norms.Operator in
          ∀ᶠ s : Finset ℕ in atTop,
            ‖(∑ k ∈ s, ((k.factorial : ℚ)⁻¹ : ℚ) • A ^ k) - NormedSpace.exp A‖ < ε := by
        open scoped Matrix.Norms.Operator in
        have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ)
          (𝔸 := Matrix (V → Bool) (V → Bool) ℂ) A
        filter_upwards [Metric.tendsto_nhds.mp h ε hε] with s hs
        rw [dist_eq_norm] at hs
        exact hs
      filter_upwards [h'] with s hs
      have hsub : (∑ k ∈ s, ((k.factorial : ℚ)⁻¹ : ℚ) • (A ^ k) u v) -
          (open scoped Matrix.Norms.Operator in NormedSpace.exp A) u v =
          ((∑ k ∈ s, ((k.factorial : ℚ)⁻¹ : ℚ) • A ^ k) -
            (open scoped Matrix.Norms.Operator in NormedSpace.exp A)) u v := by
        simp [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
      rw [dist_eq_norm, hsub]
      exact lt_of_le_of_lt (linfty_entry_norm_le _ u v) hs
    exact h1.unique (Matrix.exp_series_hasSum_exp_apply A u v)
  have hlim_eps : ∀ ε > 0, ∃ N : ℕ, ∀ L ≥ N,
      (open scoped Matrix.Norms.Operator in
        ‖trotterOperator M β L - M.gibbsOperator β‖) < ε := by
    open scoped Matrix.Norms.Operator in
    have h1 : ‖(1 : Matrix (V → Bool) (V → Bool) ℂ)‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]
      have hsup : (Finset.univ.sup fun z : V → Bool ↦
          ∑ j : V → Bool, ‖(1 : Matrix (V → Bool) (V → Bool) ℂ) z j‖₊) ≤ 1 := by
        refine Finset.sup_le fun z _ ↦ ?_
        rw [Finset.sum_eq_single z]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hz; exact absurd (Finset.mem_univ z) hz
      exact_mod_cast hsup
    have hlim := tendsto_lie_trotter_normedRing h1
      (-(β : ℂ) • M.diagHamiltonian) (-(β : ℂ) • M.transverseHamiltonian)
    have htarget : -(β : ℂ) • M.diagHamiltonian + -(β : ℂ) • M.transverseHamiltonian =
        -(β : ℂ) • M.hamiltonian := by
      rw [M.hamiltonian_eq, smul_add]
    have hlim' :
        Tendsto (fun L : ℕ ↦ trotterOperator M β L) atTop (𝓝 (M.gibbsOperator β)) := by
      rw [M.gibbsOperator_eq β, ← hexp_eq, ← htarget]
      refine hlim.congr fun L ↦ ?_
      unfold trotterOperator trotterStep
      congr 1
      have hsmul (A : Matrix (V → Bool) (V → Bool) ℂ) :
          (1 / (L : ℝ)) • (-(β : ℂ) • A) = -((β / L : ℝ) : ℂ) • A := by
        rw [← Complex.coe_smul, smul_smul]
        congr 1
        push_cast
        ring
      rw [hsmul, hsmul]
      congr 1
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim' ε hε
    exact ⟨N, fun L hL ↦ by simpa [dist_eq_norm] using hN L hL⟩
  have hentry_tendsto :
      Tendsto (fun (L : ℕ) (u v : V → Bool) ↦ trotterOperator M β L u v) atTop
        (𝓝 (fun u v : V → Bool ↦ M.gibbsOperator β u v)) := by
    rw [tendsto_pi_nhds]
    intro u
    rw [tendsto_pi_nhds]
    intro v
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hlim_eps ε hε
    refine ⟨N, fun L hL ↦ ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (linfty_entry_norm_le (trotterOperator M β L - M.gibbsOperator β) u v)
      (hN L hL)
  have hof : Continuous (Matrix.of : ((V → Bool) → (V → Bool) → ℂ) →
      Matrix (V → Bool) (V → Bool) ℂ) :=
    continuous_matrixOf.mpr continuous_id
  have hcomp := (hof.continuousAt.tendsto).comp hentry_tendsto
  have hfn : (Matrix.of ∘ fun (L : ℕ) (u v : V → Bool) ↦ trotterOperator M β L u v) =
      fun L ↦ trotterOperator M β L := by
    funext L; ext u v; rfl
  have hlim_eq : Matrix.of (fun u v : V → Bool ↦ M.gibbsOperator β u v) = M.gibbsOperator β := by
    ext u v; rfl
  rwa [hfn, hlim_eq] at hcomp

/-- As `L → ∞`, the scaled PIMC partition function `trotterCoshFactor * pimcPartition` converges to
the quantum partition function `𝒵 = Tr(exp(-β H))`. -/
theorem tendsto_trotterCoshFactor_mul_pimcPartition (M : TransverseIsingModel V) (β : ℝ) :
    Tendsto (fun L : ℕ ↦ trotterCoshFactor M β L * pimcPartition M β L) atTop
      (𝓝 (M.quantumPartition β)) := by
  have hcont : Continuous (fun A : Matrix (V → Bool) (V → Bool) ℂ ↦ A.trace.re) := by
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have htr : Tendsto (fun L : ℕ ↦ (trotterOperator M β L).trace.re) atTop
      (𝓝 (M.quantumPartition β)) := by
    rw [M.quantumPartition_eq β]
    exact (hcont.continuousAt.tendsto).comp (tendsto_trotterOperator M β)
  refine htr.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with L hL
  rw [trotterOperator_trace_eq M β hL, Complex.ofReal_re]

/-- As `L → ∞`, the single-replica marginal of `pimcPMF` converges to the exact quantum
computational-basis thermal distribution `μ_β(z) = ⟨z | exp(-β H) | z⟩ / 𝒵`
(`main.tex:45, 81`). -/
theorem tendsto_pimcPMF_marginal (M : TransverseIsingModel V) {β : ℝ} (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) (z : V → Bool) :
    Tendsto (fun L : ℕ ↦ if hL : 0 < L then
        ((pimcPMF M β L hβ hM).map (fun c ↦ replica c ⟨0, hL⟩) z).toReal else 0)
      atTop (𝓝 (M.thermalProb β z)) := by
  have hcont_entry : Continuous (fun A : Matrix (V → Bool) (V → Bool) ℂ ↦ (A z z).re) := by
    fun_prop
  have hnum : Tendsto (fun L : ℕ ↦ (trotterOperator M β L z z).re) atTop
      (𝓝 (M.gibbsOperator β z z).re) :=
    (hcont_entry.continuousAt.tendsto).comp (tendsto_trotterOperator M β)
  have hden : Tendsto (fun L : ℕ ↦ (trotterOperator M β L).trace.re) atTop
      (𝓝 (M.quantumPartition β)) := by
    have hcont : Continuous (fun A : Matrix (V → Bool) (V → Bool) ℂ ↦ A.trace.re) := by
      simp only [Matrix.trace, Matrix.diag]
      fun_prop
    rw [M.quantumPartition_eq β]
    exact (hcont.continuousAt.tendsto).comp (tendsto_trotterOperator M β)
  have hdiv : Tendsto (fun L : ℕ ↦
      (trotterOperator M β L z z).re / (trotterOperator M β L).trace.re)
      atTop (𝓝 (M.thermalProb β z)) := by
    rw [M.thermalProb_eq β z]
    exact hnum.div hden (M.quantumPartition_pos β).ne'
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with L hL
  rw [dite_eq_left hL, pimcPMF_marginal_eq_trotter M hβ hM ⟨0, hL⟩ z]

end SuzukiTrotter

/-! ### Conditional Worldline Distribution and Worldline Heat-Bath Dynamics -/

section CondBasic

variable {V : Type*} [Fintype V] (M : TransverseIsingModel V)

/-- The conditional energy `g_j(w | z) = ∑_k (∑_{i ∈ 𝒩(j)} a_{ij} z_{ki} w_k + b_j w_k)`
of worldline `j` in state `w` given the remaining worldlines of `z` (`main.tex:94`). -/
noncomputable def condEnergy {L : ℕ} (j : V) (w : Worldline L) (z : Config V L) : ℝ :=
  ∑ k : Fin L,
    ((∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i k) * spinVal (w k)) +
      M.b j * spinVal (w k))

theorem condEnergy_eq {L : ℕ} (j : V) (w : Worldline L) (z : Config V L) :
    condEnergy M j w z =
      ∑ k : Fin L,
        ((∑ i ∈ M.neighborFinset j, M.a i j * spinVal (z i k) * spinVal (w k)) +
          M.b j * spinVal (w k)) := by
  rfl

/-- `condEnergy` equals the sum over Trotter slices of `localField * spinVal`. -/
theorem condEnergy_eq_sum_localField {L : ℕ} (j : V) (w : Worldline L) (z : Config V L) :
    condEnergy M j w z = ∑ k : Fin L, M.localField j (replica z k) * spinVal (w k) := by
  unfold condEnergy replica
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [M.localField_eq, add_mul, Finset.sum_mul]

/-- Unnormalized conditional worldline weight
`exp(-(β / L) g_j(w | z)) φ_j(w)` (`eq:conddistrubution`, `main.tex:90`). -/
noncomputable def condWorldlineWeight (β : ℝ) {L : ℕ} (j : V) (z : Config V L)
    (w : Worldline L) : ℝ :=
  Real.exp (-(β / L) * condEnergy M j w z) * worldlineWeight β (M.Γ j) L w

theorem condWorldlineWeight_eq (β : ℝ) {L : ℕ} (j : V) (z : Config V L) (w : Worldline L) :
    condWorldlineWeight M β j z w =
      Real.exp (-(β / L) * condEnergy M j w z) * worldlineWeight β (M.Γ j) L w := by
  rfl

theorem condWorldlineWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (hM : M.IsStoquastic) {L : ℕ}
    (j : V) (z : Config V L) (w : Worldline L) :
    0 ≤ condWorldlineWeight M β j z w :=
  mul_nonneg (Real.exp_pos _).le (worldlineWeight_nonneg hβ (hM.nonneg j) L w)

/-- Normalization factor `∑_{w''} exp(-(β / L) g_j(w'' | z)) φ_j(w'')` of the conditional
worldline distribution (`eq:conddistrubution`, `main.tex:90`). -/
noncomputable def condWorldlineZ (β : ℝ) {L : ℕ} (j : V) (z : Config V L) : ℝ :=
  ∑ w : Worldline L, condWorldlineWeight M β j z w

theorem condWorldlineZ_eq (β : ℝ) {L : ℕ} (j : V) (z : Config V L) :
    condWorldlineZ M β j z = ∑ w : Worldline L, condWorldlineWeight M β j z w := by
  rfl

theorem condWorldlineZ_pos {β : ℝ} (hβ : 0 ≤ β) (hM : M.IsStoquastic) {L : ℕ}
    (j : V) (z : Config V L) : 0 < condWorldlineZ M β j z := by
  unfold condWorldlineZ
  refine Finset.sum_pos' (fun w _ ↦ condWorldlineWeight_nonneg M hβ hM j z w) ?_
  refine ⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩
  simp only [condWorldlineWeight, worldlineWeight_const, mul_one]
  exact Real.exp_pos _

/-- The conditional distribution `π_j(· | z)` on worldline `j` (`eq:conddistrubution`,
`main.tex:90`). -/
noncomputable def condWorldlinePMF (β : ℝ) (L : ℕ) (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (j : V) (z : Config V L) : PMF (Worldline L) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (condWorldlineWeight M β j z w / condWorldlineZ M β j z)) <|
    by
      have hZ := condWorldlineZ_pos M hβ hM j z
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun w _ ↦ div_nonneg (condWorldlineWeight_nonneg M hβ hM j z w) hZ.le),
        ← Finset.sum_div, show (∑ w : Worldline L, condWorldlineWeight M β j z w) =
          condWorldlineZ M β j z from rfl, div_self hZ.ne', ENNReal.ofReal_one]

theorem condWorldlinePMF_apply {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (j : V) (z : Config V L) (w : Worldline L) :
    condWorldlinePMF M β L hβ hM j z w =
      ENNReal.ofReal (condWorldlineWeight M β j z w / condWorldlineZ M β j z) := by
  simp [condWorldlinePMF]

theorem condWorldlinePMF_apply_toReal {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (j : V) (z : Config V L) (w : Worldline L) :
    (condWorldlinePMF M β L hβ hM j z w).toReal =
      condWorldlineWeight M β j z w / condWorldlineZ M β j z := by
  rw [condWorldlinePMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (condWorldlineWeight_nonneg M hβ hM j z w)
      (condWorldlineZ_pos M hβ hM j z).le)]

end CondBasic

section HeatBath

variable {V : Type*} [Fintype V] [DecidableEq V] (M : TransverseIsingModel V)

/-- `condEnergy M j w z` is independent of the `j`-th worldline of `z`. -/
theorem condEnergy_update_self {L : ℕ} (j : V) (w w' : Worldline L) (z : Config V L) :
    condEnergy M j w (Function.update z j w') = condEnergy M j w z := by
  rw [condEnergy_eq_sum_localField, condEnergy_eq_sum_localField]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrep : replica (Function.update z j w') k = Function.update (replica z k) j (w' k) := by
    ext i
    by_cases hij : i = j
    · subst hij; simp [replica]
    · simp [replica, Function.update_of_ne hij]
  rw [hrep, M.localField_update_self]

/-- Splitting the full configuration energy into the `j`-independent part and `condEnergy`. -/
theorem configEnergy_update_eq {L : ℕ} (j : V) (w : Worldline L) (z : Config V L) :
    configEnergy M (Function.update z j w) =
      (∑ k : Fin L, M.restClassicalEnergy j (replica z k)) + condEnergy M j w z := by
  unfold configEnergy
  rw [condEnergy_eq_sum_localField, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrep : replica (Function.update z j w) k = Function.update (replica z k) j (w k) := by
    ext i
    by_cases hij : i = j
    · subst hij; simp [replica]
    · simp [replica, Function.update_of_ne hij]
  rw [hrep, M.classicalEnergy_eq_rest_add_localField j, M.restClassicalEnergy_update_self,
    M.localField_update_self, Function.update_self]

theorem condWorldlineWeight_update_self (β : ℝ) {L : ℕ} (j : V) (z : Config V L)
    (w' w : Worldline L) :
    condWorldlineWeight M β j (Function.update z j w') w = condWorldlineWeight M β j z w := by
  simp [condWorldlineWeight, condEnergy_update_self]

theorem condWorldlineZ_update_self (β : ℝ) {L : ℕ} (j : V) (z : Config V L) (w' : Worldline L) :
    condWorldlineZ M β j (Function.update z j w') = condWorldlineZ M β j z := by
  unfold condWorldlineZ
  exact Finset.sum_congr rfl fun w _ ↦ condWorldlineWeight_update_self M β j z w' w

theorem condWorldlinePMF_update_self {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (j : V) (z : Config V L) (w' : Worldline L) :
    condWorldlinePMF M β L hβ hM j (Function.update z j w') =
      condWorldlinePMF M β L hβ hM j z := by
  ext w
  rw [condWorldlinePMF_apply, condWorldlinePMF_apply, condWorldlineWeight_update_self,
    condWorldlineZ_update_self]

/-- Factoring `pimcWeight` of an updated configuration into a `j`-independent factor times
`condWorldlineWeight`. -/
theorem pimcWeight_update_eq (β : ℝ) {L : ℕ} (j : V) (z : Config V L) (w : Worldline L) :
    pimcWeight M β (Function.update z j w) =
      (Real.exp (-(β / L) * ∑ k : Fin L, M.restClassicalEnergy j (replica z k)) *
        ∏ i ∈ Finset.univ.erase j, worldlineWeight β (M.Γ i) L (z i)) *
      condWorldlineWeight M β j z w := by
  unfold pimcWeight condWorldlineWeight
  rw [configEnergy_update_eq M j w z, mul_add, Real.exp_add]
  have hprod :
      ∏ i : V, worldlineWeight β (M.Γ i) L (Function.update z j w i) =
        worldlineWeight β (M.Γ j) L w *
          ∏ i ∈ Finset.univ.erase j, worldlineWeight β (M.Γ i) L (z i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  ring

/-- Verification of Eq. (`eq:conddistrubution`, `main.tex:86, 90`): `condWorldlinePMF` equals the
exact conditional distribution of `pimcPMF` fixing all worldlines other than `j`, whenever the
conditioning fiber has positive probability. -/
theorem condWorldlinePMF_apply_toReal_eq_ratio {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (j : V) (z : Config V L) (w : Worldline L)
    (hfiber : 0 < ∑ w' : Worldline L, (pimcPMF M β L hβ hM (Function.update z j w')).toReal) :
    (condWorldlinePMF M β L hβ hM j z w).toReal =
      (pimcPMF M β L hβ hM (Function.update z j w)).toReal /
        ∑ w' : Worldline L, (pimcPMF M β L hβ hM (Function.update z j w')).toReal := by
  set C : ℝ := Real.exp (-(β / L) * ∑ k : Fin L, M.restClassicalEnergy j (replica z k)) *
    ∏ i ∈ Finset.univ.erase j, worldlineWeight β (M.Γ i) L (z i)
  have hnum : (pimcPMF M β L hβ hM (Function.update z j w)).toReal =
      (C / pimcPartition M β L) * condWorldlineWeight M β j z w := by
    rw [pimcPMF_apply_toReal, pimcWeight_update_eq]
    ring
  have hden :
      ∑ w' : Worldline L, (pimcPMF M β L hβ hM (Function.update z j w')).toReal =
        (C / pimcPartition M β L) * condWorldlineZ M β j z := by
    unfold condWorldlineZ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [pimcPMF_apply_toReal, pimcWeight_update_eq]
    ring
  have hCne : C / pimcPartition M β L ≠ 0 := by
    intro h0
    rw [hden, h0, zero_mul] at hfiber
    exact lt_irrefl 0 hfiber
  rw [condWorldlinePMF_apply_toReal, hnum, hden, mul_div_mul_left _ _ hCne]

/-- Heat-bath update resampling worldline `j` from `condWorldlinePMF` while fixing all other
worldlines (`main.tex:84-87`). -/
noncomputable def worldlineUpdate (β : ℝ) (L : ℕ) (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (z : Config V L) (j : V) : PMF (Config V L) :=
  (condWorldlinePMF M β L hβ hM j z).map (Function.update z j)

theorem worldlineUpdate_eq {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (z : Config V L) (j : V) :
    worldlineUpdate M β L hβ hM z j =
      (condWorldlinePMF M β L hβ hM j z).map (Function.update z j) := by
  rfl

theorem worldlineUpdate_apply {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (z z' : Config V L) (j : V) :
    worldlineUpdate M β L hβ hM z j z' =
      if Function.update z j (z' j) = z' then condWorldlinePMF M β L hβ hM j z (z' j) else 0 := by
  unfold worldlineUpdate
  rw [PMF.map_apply, tsum_eq_single (z' j)]
  · by_cases h : Function.update z j (z' j) = z'
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · intro w hw
    exact ite_eq_right fun heq ↦ hw (by rw [heq, Function.update_self])

/-- Detailed balance for a single worldline heat-bath update at site `j`. -/
theorem worldlineUpdate_balance {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (j : V) (z z' : Config V L) :
    pimcPMF M β L hβ hM z * worldlineUpdate M β L hβ hM z j z' =
      pimcPMF M β L hβ hM z' * worldlineUpdate M β L hβ hM z' j z := by
  rw [worldlineUpdate_apply, worldlineUpdate_apply]
  by_cases h : Function.update z j (z' j) = z'
  · have h' : Function.update z' j (z j) = z := by
      rw [← h, Function.update_idem, Function.update_eq_self]
    rw [ite_eq_left h, ite_eq_left h', pimcPMF_apply, pimcPMF_apply,
      condWorldlinePMF_apply, condWorldlinePMF_apply]
    have hZ1 : condWorldlineZ M β j z' = condWorldlineZ M β j z := by
      rw [← h, condWorldlineZ_update_self]
    rw [hZ1, ← ENNReal.ofReal_mul (div_nonneg (pimcWeight_nonneg M hβ hM z)
        (pimcPartition_pos M hβ hM L).le),
      ← ENNReal.ofReal_mul (div_nonneg (pimcWeight_nonneg M hβ hM z')
        (pimcPartition_pos M hβ hM L).le)]
    congr 1
    have hwz : pimcWeight M β z =
        (Real.exp (-(β / L) * ∑ k : Fin L, M.restClassicalEnergy j (replica z k)) *
          ∏ i ∈ Finset.univ.erase j, worldlineWeight β (M.Γ i) L (z i)) *
        condWorldlineWeight M β j z (z j) := by
      simpa [Function.update_eq_self] using pimcWeight_update_eq M β j z (z j)
    have hwz' : pimcWeight M β z' =
        (Real.exp (-(β / L) * ∑ k : Fin L, M.restClassicalEnergy j (replica z k)) *
          ∏ i ∈ Finset.univ.erase j, worldlineWeight β (M.Γ i) L (z i)) *
        condWorldlineWeight M β j z (z' j) := by
      simpa [h] using pimcWeight_update_eq M β j z (z' j)
    have hcw : condWorldlineWeight M β j z' (z j) = condWorldlineWeight M β j z (z j) := by
      rw [← h, condWorldlineWeight_update_self]
    rw [hwz, hwz', hcw]
    ring
  · have h' : Function.update z' j (z j) ≠ z := fun heq ↦
      h (by rw [← heq, Function.update_idem, Function.update_eq_self])
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

/-- The **worldline heat-bath Markov chain** (`main.tex:84-87`): select a worldline `j ∈ V`
uniformly at random and resample it from `condWorldlinePMF M β L hβ hM j z`. -/
noncomputable def worldlineHeatBath [Nonempty V] (β : ℝ) (L : ℕ) (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) : MarkovChain (Config V L) where
  step z := (uniformOfFintype V).bind (worldlineUpdate M β L hβ hM z)

theorem worldlineHeatBath_apply [Nonempty V] {β : ℝ} {L : ℕ} (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) (z : Config V L) :
    worldlineHeatBath M β L hβ hM z =
      (uniformOfFintype V).bind (worldlineUpdate M β L hβ hM z) := by
  rfl

/-- Exact transition probability (`main.tex:86`): if `z` and `z'` differ on the single worldline
`j`, then `P(z, z') = (1 / n) π_j(z'_j | z)`. -/
theorem worldlineHeatBath_apply_of_diff_single [Nonempty V] {β : ℝ} {L : ℕ} (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) {z z' : Config V L} {j : V} (hne : z j ≠ z' j)
    (hother : ∀ i, i ≠ j → z i = z' i) :
    worldlineHeatBath M β L hβ hM z z' =
      (Fintype.card V : ℝ≥0∞)⁻¹ * condWorldlinePMF M β L hβ hM j z (z' j) := by
  rw [worldlineHeatBath_apply, PMF.bind_apply, tsum_eq_single j]
  · have hupd : Function.update z j (z' j) = z' := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij, hother i hij]
    rw [uniformOfFintype_apply, worldlineUpdate_apply, ite_eq_left hupd]
  · intro i hi
    have hnot : Function.update z i (z' i) ≠ z' := fun heq ↦ by
      have hj := congr_fun heq j
      rw [Function.update_of_ne (Ne.symm hi)] at hj
      exact hne hj
    rw [worldlineUpdate_apply, ite_eq_right hnot, mul_zero]

/-- **Reversibility**: the worldline heat-bath Markov chain is reversible with respect to the PIMC
equilibrium distribution `pimcPMF`. -/
theorem isReversible_worldlineHeatBath [Nonempty V] {β : ℝ} {L : ℕ} (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) :
    (worldlineHeatBath M β L hβ hM).IsReversible (pimcPMF M β L hβ hM) := by
  intro z z'
  rw [worldlineHeatBath_apply, worldlineHeatBath_apply, PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [mul_left_comm, worldlineUpdate_balance M hβ hM j z z', mul_left_comm]

/-- **Stationarity**: `pimcPMF` is a stationary distribution of `worldlineHeatBath`. -/
theorem isStationary_worldlineHeatBath [Nonempty V] {β : ℝ} {L : ℕ} (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) :
    (worldlineHeatBath M β L hβ hM).IsStationary (pimcPMF M β L hβ hM) :=
  (isReversible_worldlineHeatBath M hβ hM).isStationary

end HeatBath

end Papers.arxiv_2002_02232
