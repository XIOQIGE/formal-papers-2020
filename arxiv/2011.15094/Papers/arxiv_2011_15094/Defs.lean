module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MarkovChain.Metropolis
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Simulated Quantum Annealing on the Spike Hamiltonian

This module defines the mathematical objects of Thiago Bergamaschi, *Simulated Quantum Annealing
is Efficient on the Spike Hamiltonian* (`arXiv:2011.15094`, Sections 1, 2.1, 2.3, 2.4, and 4):

- The Hamming-weight spike region `spikeRegion` (`main.tex:83`), spike-less cost `spikelessCost`,
  and spike cost function `spikeCost` (`main.tex:76`).
- The $n$-qubit diagonal cost Hamiltonian `diagHamiltonian`, uniform transverse-field initial
  Hamiltonian `transverseFieldHamiltonian`, interpolated spike and spike-less Hamiltonians
  `spikeHamiltonian` and `spikelessHamiltonian` (`main.tex:163`), and thermal Gibbs density
  matrix `gibbsDensityMatrix`.
- The Trotterized path-integral weights, partition functions `spikePartitionFn` ($Z$) and
  `spikelessPartitionFn` ($\tilde{Z}$), stationary distributions `spikePMF` ($\pi$) and
  `spikelessPMF` ($\tilde{\pi}$) on $\{0,1\}^{nL}$ (`main.tex:214-218`), single-slice marginal
  `timeSliceMarginal` (`main.tex:222`), spike time `spikeTime` (`main.tex:283`), low-ratio set
  `omegaTheta` (`main.tex:130,272`), and threshold `spikeThreshold` (`main.tex:290`).
- The lazy single-site Metropolis updates Markov chain `singleSiteMetropolis` (`main.tex:230`),
  constructed via `Cslib.Probability.MarkovChain.metropolis` and proved reversible and stationary
  with respect to any target `PMF`.
- The exact likelihood-ratio identity (`main.tex:278`) and Markov/Chernoff leakage inequalities
  (`main.tex:288,292`).
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators ENNReal Matrix

/-! ### Bitstrings, Hamming Weight, and the Spike Objective -/

/-- Hamming weight `|w|` of an `n`-bit string `w : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ w i = true).card

theorem hammingWeight_le {n : ℕ} (w : Fin n → Bool) : hammingWeight w ≤ n := by
  simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ w i = true)

theorem hammingWeight_eq_sum {n : ℕ} (w : Fin n → Bool) :
    (hammingWeight w : ℝ) = ∑ j : Fin n, if w j = true then (1 : ℝ) else 0 := by
  simp [hammingWeight]

/-- The spike region `R = {w ∈ {0,1}^n : n/4 - n^η/2 ≤ |w| ≤ n/4 + n^η/2}` (`main.tex:83`). -/
def spikeRegion (n : ℕ) (η : ℝ) : Set (Fin n → Bool) :=
  {w | (n : ℝ) / 4 - (n : ℝ) ^ η / 2 ≤ (hammingWeight w : ℝ) ∧
    (hammingWeight w : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2}

theorem mem_spikeRegion_iff {n : ℕ} {η : ℝ} {w : Fin n → Bool} :
    w ∈ spikeRegion n η ↔
      (n : ℝ) / 4 - (n : ℝ) ^ η / 2 ≤ (hammingWeight w : ℝ) ∧
      (hammingWeight w : ℝ) ≤ (n : ℝ) / 4 + (n : ℝ) ^ η / 2 := by
  rfl

/-- For `n ≥ 4` and `0 ≤ η`, the spike region `spikeRegion n η` is nonempty: any bitstring of
Hamming weight `(n + 2) / 4` (nearest integer to `n / 4`) belongs to `spikeRegion n η`. -/
theorem spikeRegion_nonempty {n : ℕ} {η : ℝ} (hn : 4 ≤ n) (hη : 0 ≤ η) :
    (spikeRegion n η).Nonempty := by
  let k : ℕ := (n + 2) / 4
  let w : Fin n → Bool := fun j ↦ decide (j.val < k)
  refine ⟨w, ?_⟩
  have hk_le : k ≤ n := by omega
  have hhw : hammingWeight w = k := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ w j = true) =
        Finset.univ.filter fun j : Fin n ↦ j.val < k := by
      ext j
      simp [w]
    rw [hammingWeight, hfilt]
    have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmk hk_le⟩, by simp [hmk], rfl⟩
    rw [hbij, Finset.card_range]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow hn1 hη
  have hlo : n ≤ 4 * k + 1 := by omega
  have hhi : 4 * k ≤ n + 2 := by omega
  have hlo_r : (n : ℝ) ≤ 4 * (k : ℝ) + 1 := by exact_mod_cast hlo
  have hhi_r : 4 * (k : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hhi
  rw [mem_spikeRegion_iff, hhw]
  constructor <;> linarith

/-- The spike-less objective function `\tilde{f}(w) = |w|` (Hamming weight). -/
def spikelessCost {n : ℕ} (w : Fin n → Bool) : ℝ :=
  (hammingWeight w : ℝ)

theorem spikelessCost_eq_hammingWeight {n : ℕ} (w : Fin n → Bool) :
    spikelessCost w = (hammingWeight w : ℝ) := by
  rfl

theorem hammingWeight_const_false {n : ℕ} : hammingWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [hammingWeight]

theorem hammingWeight_single {n : ℕ} (k : Fin n) :
    hammingWeight (fun j : Fin n ↦ decide (j = k)) = 1 := by
  rw [hammingWeight]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ decide (j = k) = true) = {k} := by
    ext j; simp
  rw [hfilt, Finset.card_singleton]

/-- The spike objective function `f(w) = |w| + n^α` if `w ∈ R`, else `|w|` (`main.tex:76`). -/
noncomputable def spikeCost (n : ℕ) (α η : ℝ) (w : Fin n → Bool) : ℝ := by
  classical
  exact if w ∈ spikeRegion n η then (hammingWeight w : ℝ) + (n : ℝ) ^ α else (hammingWeight w : ℝ)

theorem spikeCost_sub_spikelessCost {n : ℕ} {α η : ℝ} (w : Fin n → Bool) :
    spikeCost n α η w - spikelessCost w =
      by classical exact if w ∈ spikeRegion n η then (n : ℝ) ^ α else 0 := by
  classical
  simp only [spikeCost, spikelessCost]
  split_ifs <;> ring

theorem spikelessCost_le_spikeCost {n : ℕ} {α η : ℝ} (w : Fin n → Bool) :
    spikelessCost w ≤ spikeCost n α η w := by
  classical
  simp only [spikeCost, spikelessCost]
  split_ifs
  · linarith [Real.rpow_nonneg (Nat.cast_nonneg n) α]
  · exact le_rfl

/-! ### Quantum Annealing Hamiltonians and Gibbs Density Matrix -/

/-- Diagonal cost Hamiltonian `H_f = ∑_x f(x) |x⟩⟨x|` on `n` qubits (`main.tex:161`). -/
def diagHamiltonian {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ (f x : ℂ)

theorem diagHamiltonian_apply_eq {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    diagHamiltonian f x x = (f x : ℂ) := by
  simp [diagHamiltonian]

theorem diagHamiltonian_apply_ne {n : ℕ} (f : (Fin n → Bool) → ℝ) {x y : Fin n → Bool}
    (h : x ≠ y) : diagHamiltonian f x y = 0 := by
  simp [diagHamiltonian, h]

theorem diagHamiltonian_mulVec {n : ℕ} (f : (Fin n → Bool) → ℝ) (v : (Fin n → Bool) → ℂ)
    (x : Fin n → Bool) : (diagHamiltonian f *ᵥ v) x = (f x : ℂ) * v x := by
  rw [diagHamiltonian, Matrix.mulVec_diagonal]

theorem diagHamiltonian_trace {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (diagHamiltonian f).trace = ∑ x : Fin n → Bool, (f x : ℂ) := by
  simp [diagHamiltonian]

theorem diagHamiltonian_mul_self {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    diagHamiltonian f * diagHamiltonian f =
      Matrix.diagonal fun x : Fin n → Bool ↦ ((f x ^ 2 : ℝ) : ℂ) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [diagHamiltonian, sq]
  · simp [diagHamiltonian, h]

theorem diagHamiltonian_isHermitian {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (diagHamiltonian f).IsHermitian := by
  ext x y
  by_cases h : x = y
  · subst h; simp [diagHamiltonian]
  · simp [diagHamiltonian, h, Ne.symm h]

/-- Uniform transverse-field initial Hamiltonian `H_0 = -∑_i σ_x^i` on `n` qubits
(`main.tex:165`): entry `(x, y)` is `-1` when `x` and `y` differ in exactly one bit, and `0`
otherwise. -/
def transverseFieldHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦
    if (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card = 1 then (-1 : ℂ) else 0

theorem transverseFieldHamiltonian_isHermitian (n : ℕ) :
    (transverseFieldHamiltonian n).IsHermitian := by
  ext x y
  simp only [transverseFieldHamiltonian, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ y i ≠ x i).card =
        (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card := by
    congr 1
    ext i
    simp [ne_comm]
  rw [hcard]
  split_ifs <;> simp

/-- Interpolated adiabatic Hamiltonian `H(s) = (1 - s) H_0 + s H_f` (`main.tex:163`). -/
def interpolatedHamiltonian {n : ℕ} (f : (Fin n → Bool) → ℝ) (s : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 - s : ℝ) : ℂ) • transverseFieldHamiltonian n + (s : ℂ) • diagHamiltonian f

theorem interpolatedHamiltonian_isHermitian {n : ℕ} (f : (Fin n → Bool) → ℝ) (s : ℝ) :
    (interpolatedHamiltonian f s).IsHermitian := by
  unfold interpolatedHamiltonian
  have h1 : (((1 - s : ℝ) : ℂ) • transverseFieldHamiltonian n).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using
      congrArg (((1 - s : ℝ) : ℂ) • ·) (transverseFieldHamiltonian_isHermitian n)
  have h2 : ((s : ℂ) • diagHamiltonian f).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using
      congrArg ((s : ℂ) • ·) (diagHamiltonian_isHermitian f)
  exact h1.add h2

/-- The spike Hamiltonian `H(s) = (1 - s) H_0 + s H_f` (`main.tex:163`). -/
noncomputable def spikeHamiltonian (n : ℕ) (α η s : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  interpolatedHamiltonian (spikeCost n α η) s

/-- The spike-less Hamiltonian `\tilde{H}(s) = (1 - s) H_0 + s H_{\tilde{f}}`. -/
def spikelessHamiltonian (n : ℕ) (s : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  interpolatedHamiltonian spikelessCost s

theorem spikeHamiltonian_isHermitian (n : ℕ) (α η s : ℝ) :
    (spikeHamiltonian n α η s).IsHermitian :=
  interpolatedHamiltonian_isHermitian (spikeCost n α η) s

theorem spikelessHamiltonian_isHermitian (n : ℕ) (s : ℝ) :
    (spikelessHamiltonian n s).IsHermitian :=
  interpolatedHamiltonian_isHermitian spikelessCost s

/-- Thermal equilibrium Gibbs density matrix `σ = e^{-β H} / Tr(e^{-β H})` (`main.tex:171,181`). -/
noncomputable def gibbsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  (NormedSpace.exp (-(β • H))).trace⁻¹ • NormedSpace.exp (-(β • H))

theorem gibbsDensityMatrix_eq_smul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbsDensityMatrix H β =
      (NormedSpace.exp (-(β • H))).trace⁻¹ • NormedSpace.exp (-(β • H)) := by
  rfl

/-! ### Path-Integral Trajectories, Trotterized Distributions, and Spike Time -/

/-- Cyclic successor time slice `(i + 1) mod L` on `Fin L`. -/
def nextSlice {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem nextSlice_val {L : ℕ} (i : Fin L) : (nextSlice i).val = (i.val + 1) % L := by
  rfl

/-- Coupling factor `δ_{a, b} + (1 - δ_{a, b}) tanh(ω)` between adjacent time slices
(`main.tex:214,218`). -/
noncomputable def worldlineFactor (ω : ℝ) (a b : Bool) : ℝ :=
  if a = b then 1 else Real.tanh ω

theorem worldlineFactor_self (ω : ℝ) (a : Bool) : worldlineFactor ω a a = 1 := by
  simp [worldlineFactor]

theorem worldlineFactor_of_ne (ω : ℝ) {a b : Bool} (h : a ≠ b) :
    worldlineFactor ω a b = Real.tanh ω := by
  simp [worldlineFactor, h]

theorem worldlineFactor_pos {ω : ℝ} (hω : 0 < ω) (a b : Bool) :
    0 < worldlineFactor ω a b := by
  unfold worldlineFactor
  split_ifs
  · exact zero_lt_one
  · rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh : 0 < Real.sinh ω := by
      rw [Real.sinh_eq]
      have hlt : Real.exp (-ω) < Real.exp ω := Real.exp_lt_exp.mpr (by linarith)
      linarith
    exact div_pos hsinh (Real.cosh_pos ω)

/-- Product of worldline coupling factors over all `L` time slices and `n` spins
(`main.tex:214,218`). -/
noncomputable def worldlineWeight {n L : ℕ} (ω : ℝ) (x : Fin L → Fin n → Bool) : ℝ :=
  ∏ i : Fin L, ∏ j : Fin n, worldlineFactor ω (x i j) (x (nextSlice i) j)

theorem worldlineWeight_eq_prod {n L : ℕ} (ω : ℝ) (x : Fin L → Fin n → Bool) :
    worldlineWeight ω x =
      ∏ i : Fin L, ∏ j : Fin n, worldlineFactor ω (x i j) (x (nextSlice i) j) := by
  rfl

theorem worldlineWeight_const {n L : ℕ} (ω : ℝ) (w : Fin n → Bool) :
    worldlineWeight (L := L) ω (fun _ ↦ w) = 1 := by
  simp [worldlineWeight, worldlineFactor_self]

theorem worldlineWeight_pos {n L : ℕ} {ω : ℝ} (hω : 0 < ω) (x : Fin L → Fin n → Bool) :
    0 < worldlineWeight ω x :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ worldlineFactor_pos hω _ _

/-- Trotter transverse-field parameter `ω = β (1 - s) / L` (`main.tex:216`). -/
noncomputable def trotterOmega (L : ℕ) (β s : ℝ) : ℝ :=
  β * (1 - s) / (L : ℝ)

theorem trotterOmega_eq (L : ℕ) (β s : ℝ) : trotterOmega L β s = β * (1 - s) / (L : ℝ) := by
  rfl

theorem trotterOmega_pos {L : ℕ} {β s : ℝ} (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) :
    0 < trotterOmega L β s := by
  unfold trotterOmega
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hs' : 0 < 1 - s := sub_pos.mpr hs
  positivity

/-- Unnormalized path-integral trajectory weight for cost `f` (`main.tex:218`). -/
noncomputable def costWeight {n L : ℕ} (f : (Fin n → Bool) → ℝ) (β s : ℝ)
    (x : Fin L → Fin n → Bool) : ℝ :=
  Real.exp (-(β * s / (L : ℝ)) * ∑ i : Fin L, f (x i)) *
    worldlineWeight (trotterOmega L β s) x

theorem costWeight_eq {n L : ℕ} (f : (Fin n → Bool) → ℝ) (β s : ℝ)
    (x : Fin L → Fin n → Bool) :
    costWeight f β s x =
      Real.exp (-(β * s / (L : ℝ)) * ∑ i : Fin L, f (x i)) *
        worldlineWeight (trotterOmega L β s) x := by
  rfl

theorem costWeight_pos {n L : ℕ} (f : (Fin n → Bool) → ℝ) {β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) (x : Fin L → Fin n → Bool) :
    0 < costWeight f β s x :=
  mul_pos (Real.exp_pos _) (worldlineWeight_pos (trotterOmega_pos hL hβ hs) x)

/-- Unnormalized spike-less trajectory weight. -/
noncomputable def spikelessWeight (n L : ℕ) (β s : ℝ) (x : Fin L → Fin n → Bool) : ℝ :=
  costWeight spikelessCost β s x

theorem spikelessWeight_eq (n L : ℕ) (β s : ℝ) (x : Fin L → Fin n → Bool) :
    spikelessWeight n L β s x = costWeight spikelessCost β s x := by
  rfl

/-- Unnormalized spike trajectory weight. -/
noncomputable def spikeWeight (n L : ℕ) (α η β s : ℝ) (x : Fin L → Fin n → Bool) : ℝ :=
  costWeight (spikeCost n α η) β s x

/-- Trotterized partition function `Z_f(s) = ∑_{x ∈ {0,1}^{nL}} w_f(x)` (`main.tex:214`). -/
noncomputable def partitionFn (n L : ℕ) (f : (Fin n → Bool) → ℝ) (β s : ℝ) : ℝ :=
  ∑ x : Fin L → Fin n → Bool, costWeight f β s x

/-- Spike-less partition function `\tilde{Z}(s)`. -/
noncomputable def spikelessPartitionFn (n L : ℕ) (β s : ℝ) : ℝ :=
  partitionFn n L spikelessCost β s

theorem spikelessPartitionFn_eq_sum (n L : ℕ) (β s : ℝ) :
    spikelessPartitionFn n L β s = ∑ x : Fin L → Fin n → Bool, spikelessWeight n L β s x := by
  rfl

/-- Spike partition function `Z(s)` (`main.tex:214`). -/
noncomputable def spikePartitionFn (n L : ℕ) (α η β s : ℝ) : ℝ :=
  partitionFn n L (spikeCost n α η) β s

theorem spikePartitionFn_eq_sum (n L : ℕ) (α η β s : ℝ) :
    spikePartitionFn n L α η β s = ∑ x : Fin L → Fin n → Bool, spikeWeight n L α η β s x := by
  rfl

theorem partitionFn_pos (n L : ℕ) (f : (Fin n → Bool) → ℝ) {β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) :
    0 < partitionFn n L f β s :=
  Finset.sum_pos (fun x _ ↦ costWeight_pos f hL hβ hs x) Finset.univ_nonempty

/-- Stationary path-integral probability mass function on `{0, 1}^{nL}` for cost `f`
(`main.tex:218`). -/
noncomputable def trotterPMF (n L : ℕ) (f : (Fin n → Bool) → ℝ) {β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) : PMF (Fin L → Fin n → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (costWeight f β s x / partitionFn n L f β s)) <| by
    have hZ : 0 < partitionFn n L f β s := partitionFn_pos n L f hL hβ hs
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ ↦ div_nonneg (costWeight_pos f hL hβ hs x).le hZ.le)]
    rw [← Finset.sum_div]
    change ENNReal.ofReal (partitionFn n L f β s / partitionFn n L f β s) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]

theorem trotterPMF_apply_toReal (n L : ℕ) (f : (Fin n → Bool) → ℝ) {β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) (x : Fin L → Fin n → Bool) :
    (trotterPMF n L f hL hβ hs x).toReal = costWeight f β s x / partitionFn n L f β s := by
  have hZ : 0 < partitionFn n L f β s := partitionFn_pos n L f hL hβ hs
  rw [trotterPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (costWeight_pos f hL hβ hs x).le hZ.le)]

theorem trotterPMF_apply_pos (n L : ℕ) (f : (Fin n → Bool) → ℝ) {β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) (x : Fin L → Fin n → Bool) :
    0 < (trotterPMF n L f hL hβ hs x).toReal := by
  rw [trotterPMF_apply_toReal]
  exact div_pos (costWeight_pos f hL hβ hs x) (partitionFn_pos n L f hL hβ hs)

theorem trotterPMF_apply_ne_zero (n L : ℕ) (f : (Fin n → Bool) → ℝ) {β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) (x : Fin L → Fin n → Bool) :
    trotterPMF n L f hL hβ hs x ≠ 0 := by
  intro h0
  have hp := trotterPMF_apply_pos n L f hL hβ hs x
  simp [h0] at hp

/-- Spike-less stationary distribution `\tilde{\pi}` on `{0, 1}^{nL}` (`main.tex:218`). -/
noncomputable def spikelessPMF (n L : ℕ) {β s : ℝ} (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) :
    PMF (Fin L → Fin n → Bool) :=
  trotterPMF n L spikelessCost hL hβ hs

theorem spikelessPMF_apply_toReal (n L : ℕ) {β s : ℝ} (hL : 0 < L) (hβ : 0 < β) (hs : s < 1)
    (x : Fin L → Fin n → Bool) :
    (spikelessPMF n L hL hβ hs x).toReal =
      spikelessWeight n L β s x / spikelessPartitionFn n L β s :=
  trotterPMF_apply_toReal n L spikelessCost hL hβ hs x

/-- Spike stationary distribution `\pi` on `{0, 1}^{nL}` (`main.tex:218`). -/
noncomputable def spikePMF (n L : ℕ) (α η : ℝ) {β s : ℝ} (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) :
    PMF (Fin L → Fin n → Bool) :=
  trotterPMF n L (spikeCost n α η) hL hβ hs

theorem spikePMF_apply_toReal (n L : ℕ) (α η : ℝ) {β s : ℝ} (hL : 0 < L) (hβ : 0 < β) (hs : s < 1)
    (x : Fin L → Fin n → Bool) :
    (spikePMF n L α η hL hβ hs x).toReal =
      spikeWeight n L α η β s x / spikePartitionFn n L α η β s :=
  trotterPMF_apply_toReal n L (spikeCost n α η) hL hβ hs x

/-- First-slice marginal distribution `\Pi(z) = ∑_{x_2, …, x_L} \pi(z, x_2, …, x_L)`
(`main.tex:222`). -/
noncomputable def timeSliceMarginal {n L : ℕ} (hL : 0 < L)
    (π : PMF (Fin L → Fin n → Bool)) : PMF (Fin n → Bool) :=
  π.map fun x ↦ x ⟨0, hL⟩

/-- The spike time `ST(x) = ∑_{i=1}^L 𝟙_R(x_i)` counting time slices in `R` (`main.tex:283`). -/
noncomputable def spikeTime (n L : ℕ) (η : ℝ) (x : Fin L → Fin n → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin L ↦ x i ∈ spikeRegion n η).card

theorem spikeTime_le {n L : ℕ} {η : ℝ} (x : Fin L → Fin n → Bool) :
    spikeTime n L η x ≤ L := by
  classical
  simpa [spikeTime] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin L ↦ x i ∈ spikeRegion n η)

theorem spikeTime_eq_sum {n L : ℕ} {η : ℝ} (x : Fin L → Fin n → Bool) :
    (spikeTime n L η x : ℝ) =
      by classical exact ∑ i : Fin L, if x i ∈ spikeRegion n η then (1 : ℝ) else 0 := by
  classical
  simp [spikeTime]

/-- Real-valued expectation `𝔼_μ[g]` over a finite type `α`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ :=
  ∑ x : α, (μ x).toReal * g x

theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) :
    pmfExpect μ g = ∑ x : α, (μ x).toReal * g x := by
  rfl

/-- Real-valued event probability `ℙ_μ[S]` over a finite type `α`. -/
noncomputable def pmfProb {α : Type*} [Fintype α] (μ : PMF α) (S : Set α) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (· ∈ S), (μ x).toReal

theorem pmfProb_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (S : Set α)
    [DecidablePred (· ∈ S)] :
    pmfProb μ S = ∑ x ∈ Finset.univ.filter (· ∈ S), (μ x).toReal := by
  classical
  unfold pmfProb
  congr 1
  ext x
  simp

theorem pmfProb_nonneg {α : Type*} [Fintype α] (μ : PMF α) (S : Set α) :
    0 ≤ pmfProb μ S := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem pmfProb_le_one {α : Type*} [Fintype α] (μ : PMF α) (S : Set α) :
    pmfProb μ S ≤ 1 := by
  classical
  calc pmfProb μ S ≤ ∑ x : α, (μ x).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := Cslib.Probability.PMF.sum_toReal μ

theorem pmfProb_mono {α : Type*} [Fintype α] (μ : PMF α) {S T : Set α} (hST : S ⊆ T) :
    pmfProb μ S ≤ pmfProb μ T := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hST hx

theorem pmfProb_compl {α : Type*} [Fintype α] (μ : PMF α) (S : Set α) :
    pmfProb μ Sᶜ = 1 - pmfProb μ S := by
  classical
  have h1 : pmfProb μ S + pmfProb μ Sᶜ = ∑ x : α, (μ x).toReal := by
    unfold pmfProb
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
      exact ⟨fun _ ↦ trivial, fun _ ↦ em (x ∈ S)⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff] at hx1 hx2
      exact hx2 hx1
  rw [Cslib.Probability.PMF.sum_toReal μ] at h1
  linarith

/-- The low-ratio bad subset `Ω_θ = {x ∈ Ω : π(x) / \tilde{π}(x) < θ}` (`main.tex:130,272`). -/
def omegaTheta {α : Type*} (π πtilde : PMF α) (θ : ℝ) : Set α :=
  {x | (π x).toReal < θ * (πtilde x).toReal}

theorem mem_omegaTheta_iff {α : Type*} {π πtilde : PMF α} {θ : ℝ} {x : α} :
    x ∈ omegaTheta π πtilde θ ↔ (π x).toReal < θ * (πtilde x).toReal := by
  rfl

/-- The spike-time threshold `b_θ = (L / (β n^α)) ln(θ⁻¹)` (`main.tex:290`). -/
noncomputable def spikeThreshold (L n : ℕ) (α β θ : ℝ) : ℝ :=
  (L : ℝ) / (β * (n : ℝ) ^ α) * Real.log θ⁻¹

theorem spikeThreshold_eq (L n : ℕ) (α β θ : ℝ) :
    spikeThreshold L n α β θ = (L : ℝ) / (β * (n : ℝ) ^ α) * Real.log θ⁻¹ := by
  rfl

/-! ### Exact Ratio Identity and Leakage Concentration Inequalities -/

/-- Exact ratio between unnormalized spike and spike-less weights:
`w(x) = \tilde{w}(x) · exp(-(β s n^α / L) ST(x))`. -/
theorem spikeWeight_eq_spikelessWeight_mul {n L : ℕ} {α η β s : ℝ}
    (x : Fin L → Fin n → Bool) :
    spikeWeight n L α η β s x =
      spikelessWeight n L β s x *
        Real.exp (-(β * s * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) := by
  classical
  have hsum :
      ∑ i : Fin L, spikeCost n α η (x i) =
        (∑ i : Fin L, spikelessCost (x i)) + (n : ℝ) ^ α * (spikeTime n L η x : ℝ) := by
    have hdiff :
        ∑ i : Fin L, (spikeCost n α η (x i) - spikelessCost (x i)) =
          (n : ℝ) ^ α * (spikeTime n L η x : ℝ) := by
      simp_rw [spikeCost_sub_spikelessCost]
      rw [spikeTime_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  unfold spikeWeight spikelessWeight costWeight
  rw [hsum, mul_add, Real.exp_add]
  have hexp :
      -(β * s / (L : ℝ)) * ((n : ℝ) ^ α * (spikeTime n L η x : ℝ)) =
        -(β * s * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ) := by ring
  rw [hexp]
  ring

/-- Because the spike cost is everywhere at least the spike-less cost, `Z ≤ \tilde{Z}` for
`β s ≥ 0`. -/
theorem spikePartitionFn_le_spikelessPartitionFn {n L : ℕ} {α η β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    spikePartitionFn n L α η β s ≤ spikelessPartitionFn n L β s := by
  unfold spikePartitionFn spikelessPartitionFn partitionFn
  refine Finset.sum_le_sum fun x _ ↦ ?_
  change spikeWeight n L α η β s x ≤ spikelessWeight n L β s x
  rw [spikeWeight_eq_spikelessWeight_mul]
  have hw : 0 < spikelessWeight n L β s x := costWeight_pos spikelessCost hL hβ hs1 x
  have harg : -(β * s * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ) ≤ 0 := by
    have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hn' : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
    have hst' : 0 ≤ (spikeTime n L η x : ℝ) := Nat.cast_nonneg _
    nlinarith [div_nonneg (mul_nonneg (mul_nonneg hβ.le hs0) hn') hL'.le]
  calc spikelessWeight n L β s x *
        Real.exp (-(β * s * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ))
      ≤ spikelessWeight n L β s x * 1 := by
        gcongr
        exact Real.exp_le_one_iff.mpr harg
    _ = spikelessWeight n L β s x := mul_one _

/-- Exact stationary probability ratio identity (`main.tex:278`):
`π(x) / \tilde{π}(x) = (\tilde{Z} / Z) · exp(-(β s n^α / L) ST(x))`. -/
theorem spikePMF_div_spikelessPMF {n L : ℕ} {α η β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs : s < 1) (x : Fin L → Fin n → Bool) :
    (spikePMF n L α η hL hβ hs x).toReal / (spikelessPMF n L hL hβ hs x).toReal =
      (spikelessPartitionFn n L β s / spikePartitionFn n L α η β s) *
        Real.exp (-(β * s * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) := by
  simp only [spikePMF, spikelessPMF, trotterPMF_apply_toReal]
  change (spikeWeight n L α η β s x / spikePartitionFn n L α η β s) /
      (spikelessWeight n L β s x / spikelessPartitionFn n L β s) = _
  rw [spikeWeight_eq_spikelessWeight_mul]
  have hw : spikelessWeight n L β s x ≠ 0 := (costWeight_pos spikelessCost hL hβ hs x).ne'
  have hZ : spikePartitionFn n L α η β s ≠ 0 := (partitionFn_pos n L _ hL hβ hs).ne'
  have hZt : spikelessPartitionFn n L β s ≠ 0 := (partitionFn_pos n L _ hL hβ hs).ne'
  field_simp [hw, hZ, hZt]

/-- Lower bound on the ratio `π(x) / \tilde{π}(x)` (`main.tex:278`): for `0 ≤ s < 1`,
`exp(-(β n^α / L) ST(x)) ≤ π(x) / \tilde{π}(x)`. -/
theorem exp_neg_spikeTime_le_spikePMF_div {n L : ℕ} {α η β s : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) (x : Fin L → Fin n → Bool) :
    Real.exp (-(β * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) ≤
      (spikePMF n L α η hL hβ hs1 x).toReal / (spikelessPMF n L hL hβ hs1 x).toReal := by
  rw [spikePMF_div_spikelessPMF hL hβ hs1 x]
  have hZpos : 0 < spikePartitionFn n L α η β s := partitionFn_pos n L _ hL hβ hs1
  have hZle : spikePartitionFn n L α η β s ≤ spikelessPartitionFn n L β s :=
    spikePartitionFn_le_spikelessPartitionFn hL hβ hs0 hs1
  have hratio : 1 ≤ spikelessPartitionFn n L β s / spikePartitionFn n L α η β s :=
    (one_le_div hZpos).mpr hZle
  have hexp_le :
      Real.exp (-(β * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) ≤
        Real.exp (-(β * s * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hn' : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
    have hst' : 0 ≤ (spikeTime n L η x : ℝ) := Nat.cast_nonneg _
    have hs_le : s ≤ 1 := hs1.le
    have hmul : β * s * (n : ℝ) ^ α ≤ β * (n : ℝ) ^ α := by
      have h1 : β * s ≤ β * 1 := mul_le_mul_of_nonneg_left hs_le hβ.le
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 hn'
    have hdiv : β * s * (n : ℝ) ^ α / (L : ℝ) ≤ β * (n : ℝ) ^ α / (L : ℝ) :=
      div_le_div_of_nonneg_right hmul hL'.le
    nlinarith
  calc Real.exp (-(β * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ))
      = 1 * Real.exp (-(β * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) := (one_mul _).symm
    _ ≤ (spikelessPartitionFn n L β s / spikePartitionFn n L α η β s) *
          Real.exp (-(β * s * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) := by
        exact mul_le_mul hratio hexp_le (Real.exp_pos _).le (by linarith)

/-- Membership in `Ω_θ` implies `ST(x) > b_θ` (`main.tex:148,288`). -/
theorem spikeThreshold_lt_spikeTime_of_mem_omegaTheta {n L : ℕ} {α η β s θ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) (hθ : 0 < θ)
    {x : Fin L → Fin n → Bool}
    (hx : x ∈ omegaTheta (spikePMF n L α η hL hβ hs1) (spikelessPMF n L hL hβ hs1) θ) :
    spikeThreshold L n α β θ < (spikeTime n L η x : ℝ) := by
  have hpt : 0 < (spikelessPMF n L hL hβ hs1 x).toReal :=
    trotterPMF_apply_pos n L _ hL hβ hs1 x
  have hlt : (spikePMF n L α η hL hβ hs1 x).toReal / (spikelessPMF n L hL hβ hs1 x).toReal < θ :=
    (div_lt_iff₀ hpt).mpr hx
  have hexp : Real.exp (-(β * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ)) < θ :=
    lt_of_le_of_lt (exp_neg_spikeTime_le_spikePMF_div hL hβ hs0 hs1 x) hlt
  have hlog : -(β * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ) < Real.log θ := by
    rwa [← Real.exp_log hθ, Real.exp_lt_exp] at hexp
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hn' : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α
  have hc : 0 < β * (n : ℝ) ^ α / (L : ℝ) := div_pos (mul_pos hβ hn') hL'
  have h1 : Real.log θ⁻¹ < (β * (n : ℝ) ^ α / (L : ℝ)) * (spikeTime n L η x : ℝ) := by
    rw [Real.log_inv]; linarith
  unfold spikeThreshold
  rw [show (L : ℝ) / (β * (n : ℝ) ^ α) * Real.log θ⁻¹ =
      Real.log θ⁻¹ / (β * (n : ℝ) ^ α / (L : ℝ)) by field_simp]
  exact (div_lt_iff₀ hc).mpr (by linarith)

/-- Markov's moment bound on the leakage probability (`main.tex:288`):
`\tilde{π}(Ω_θ) ≤ 𝔼_{\tilde{π}}[ST^m] / b_θ^m` for `b_θ > 0`. -/
theorem spikelessPMF_omegaTheta_le_moment {n L : ℕ} {α η β s θ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hθ : 0 < θ) (hb : 0 < spikeThreshold L n α β θ) (m : ℕ) :
    pmfProb (spikelessPMF n L hL hβ hs1)
        (omegaTheta (spikePMF n L α η hL hβ hs1) (spikelessPMF n L hL hβ hs1) θ) ≤
      pmfExpect (spikelessPMF n L hL hβ hs1) (fun x ↦ (spikeTime n L η x : ℝ) ^ m) /
        spikeThreshold L n α β θ ^ m := by
  classical
  have hbm : 0 < spikeThreshold L n α β θ ^ m := pow_pos hb m
  rw [le_div_iff₀ hbm]
  unfold pmfProb pmfExpect
  rw [Finset.sum_mul]
  let S := Finset.univ.filter
    (· ∈ omegaTheta (spikePMF n L α η hL hβ hs1) (spikelessPMF n L hL hβ hs1) θ)
  calc ∑ x ∈ S, (spikelessPMF n L hL hβ hs1 x).toReal * spikeThreshold L n α β θ ^ m
      ≤ ∑ x ∈ S, (spikelessPMF n L hL hβ hs1 x).toReal * (spikeTime n L η x : ℝ) ^ m := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hlt := spikeThreshold_lt_spikeTime_of_mem_omegaTheta hn hL hβ hs0 hs1 hθ hx
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hlt.le m) ENNReal.toReal_nonneg
    _ ≤ ∑ x : Fin L → Fin n → Bool,
          (spikelessPMF n L hL hβ hs1 x).toReal * (spikeTime n L η x : ℝ) ^ m :=
        Finset.sum_le_univ_sum_of_nonneg fun x ↦
          mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (Nat.cast_nonneg _) m)

/-- Chernoff / MGF upper bound on the leakage probability (`main.tex:292`):
`\tilde{π}(Ω_θ) ≤ 𝔼_{\tilde{π}}[e^{λ ST}] / e^{λ b_θ}` for any `λ > 0`. -/
theorem spikelessPMF_omegaTheta_le_mgf {n L : ℕ} {α η β s θ lam : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hθ : 0 < θ) (hlam : 0 < lam) :
    pmfProb (spikelessPMF n L hL hβ hs1)
        (omegaTheta (spikePMF n L α η hL hβ hs1) (spikelessPMF n L hL hβ hs1) θ) ≤
      pmfExpect (spikelessPMF n L hL hβ hs1) (fun x ↦ Real.exp (lam * (spikeTime n L η x : ℝ))) /
        Real.exp (lam * spikeThreshold L n α β θ) := by
  classical
  have hexp_pos : 0 < Real.exp (lam * spikeThreshold L n α β θ) := Real.exp_pos _
  rw [le_div_iff₀ hexp_pos]
  unfold pmfProb pmfExpect
  rw [Finset.sum_mul]
  let S := Finset.univ.filter
    (· ∈ omegaTheta (spikePMF n L α η hL hβ hs1) (spikelessPMF n L hL hβ hs1) θ)
  calc ∑ x ∈ S, (spikelessPMF n L hL hβ hs1 x).toReal * Real.exp (lam * spikeThreshold L n α β θ)
      ≤ ∑ x ∈ S, (spikelessPMF n L hL hβ hs1 x).toReal *
          Real.exp (lam * (spikeTime n L η x : ℝ)) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hlt := spikeThreshold_lt_spikeTime_of_mem_omegaTheta hn hL hβ hs0 hs1 hθ hx
        have hle : Real.exp (lam * spikeThreshold L n α β θ) ≤
            Real.exp (lam * (spikeTime n L η x : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hlam.le)
        exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    _ ≤ ∑ x : Fin L → Fin n → Bool,
          (spikelessPMF n L hL hβ hs1 x).toReal * Real.exp (lam * (spikeTime n L η x : ℝ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun x ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

/-! ### The Single-Site Metropolis Updates Markov Chain (Section 2.4) -/

/-- Number of spin-slice coordinates `(i, j) ∈ Fin L × Fin n` where trajectories `x` and `y`
differ. -/
def bitDiffCount {n L : ℕ} (x y : Fin L → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin L × Fin n ↦ x p.1 p.2 ≠ y p.1 p.2).card

/-- Trajectory obtained from `x` by flipping the single bit at coordinate `p = (i, j)`. -/
def flipBit {n L : ℕ} (x : Fin L → Fin n → Bool) (p : Fin L × Fin n) : Fin L → Fin n → Bool :=
  fun i j ↦ if (i, j) = p then !(x i j) else x i j

theorem flipBit_ne_self {n L : ℕ} (x : Fin L → Fin n → Bool) (p : Fin L × Fin n) :
    flipBit x p ≠ x := by
  intro h
  have hp := congrFun (congrFun h p.1) p.2
  simp [flipBit] at hp

theorem flipBit_involutive {n L : ℕ} (x : Fin L → Fin n → Bool) (p : Fin L × Fin n) :
    flipBit (flipBit x p) p = x := by
  funext i j
  simp only [flipBit]
  split_ifs <;> simp

theorem bitDiffCount_flipBit {n L : ℕ} (x : Fin L → Fin n → Bool) (p : Fin L × Fin n) :
    bitDiffCount x (flipBit x p) = 1 := by
  have hfilt : (Finset.univ.filter fun q : Fin L × Fin n ↦ x q.1 q.2 ≠ flipBit x p q.1 q.2) =
      {p} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h : (i, j) = p
    · subst h; simp [flipBit]
    · simp [flipBit, h]
  simp [bitDiffCount, hfilt]

theorem exists_unique_flipBit_of_bitDiffCount_eq_one {n L : ℕ} {x y : Fin L → Fin n → Bool}
    (h : bitDiffCount x y = 1) : ∃! p : Fin L × Fin n, y = flipBit x p := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  refine ⟨p, ?_, ?_⟩
  · funext i j
    have hmem : (i, j) ∈ Finset.univ.filter (fun q : Fin L × Fin n ↦ x q.1 q.2 ≠ y q.1 q.2) ↔
        (i, j) = p := by
      rw [hp, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp only [flipBit]
    split_ifs with hij
    · have hne : x i j ≠ y i j := hmem.mpr hij
      cases hx : x i j <;> cases hy : y i j <;> simp_all
    · by_contra hne
      exact hij (hmem.mp (Ne.symm hne))
  · intro q hq
    have hq_mem : q ∈ Finset.univ.filter (fun r : Fin L × Fin n ↦ x r.1 r.2 ≠ y r.1 r.2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq, flipBit, ite_true]
      cases x q.1 q.2 <;> decide
    rw [hp, Finset.mem_singleton] at hq_mem
    exact hq_mem

/-- Lazy single-site spin-flip proposal chain: stay at `x` with probability `1 / 2`, or pick one
of the `n L` coordinates uniformly at random and flip it with probability `1 / (2 n L)`
(`main.tex:237`). -/
noncomputable def singleSiteProposal (n L : ℕ) (hn : 0 < n) (hL : 0 < L) :
    Cslib.Probability.MarkovChain (Fin L → Fin n → Bool) where
  step x :=
    have : Nonempty (Fin L × Fin n) := ⟨(⟨0, hL⟩, ⟨0, hn⟩)⟩
    (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun flip ↦
      if flip then
        (Cslib.Probability.PMF.uniformOfFintype (Fin L × Fin n)).map (flipBit x)
      else
        PMF.pure x

theorem singleSiteProposal_apply_self {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (x : Fin L → Fin n → Bool) :
    singleSiteProposal n L hn hL x x = (2 : ℝ≥0∞)⁻¹ := by
  have : Nonempty (Fin L × Fin n) := ⟨(⟨0, hL⟩, ⟨0, hn⟩)⟩
  change ((Cslib.Probability.PMF.uniformOfFintype Bool).bind _) x = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have htrue :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin L × Fin n)).map (flipBit x)) x = 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [(flipBit_ne_self x p).symm]
  simp [htrue, Cslib.Probability.PMF.uniformOfFintype_apply]

theorem singleSiteProposal_apply_of_bitDiffCount_eq_one {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    {x y : Fin L → Fin n → Bool} (h : bitDiffCount x y = 1) :
    singleSiteProposal n L hn hL x y = (2 * (n * L : ℝ≥0∞))⁻¹ := by
  have : Nonempty (Fin L × Fin n) := ⟨(⟨0, hL⟩, ⟨0, hn⟩)⟩
  obtain ⟨p, hp, huniq⟩ := exists_unique_flipBit_of_bitDiffCount_eq_one h
  have hxy : y ≠ x := hp ▸ flipBit_ne_self x p
  change ((Cslib.Probability.PMF.uniformOfFintype Bool).bind _) y = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hmap :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin L × Fin n)).map (flipBit x)) y =
        ((L * n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single p]
    · simp [hp, Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro q _ hqp
      have hne : y ≠ flipBit x q := fun hyq ↦ hqp (huniq q hyq)
      simp [hne]
    · intro hp'; exact absurd (Finset.mem_univ p) hp'
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply, hxy, mul_zero, add_zero, hmap,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [Nat.cast_mul, mul_comm (L : ℝ≥0∞) (n : ℝ≥0∞), ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl ENNReal.ofNat_ne_top)]

theorem singleSiteProposal_apply_of_bitDiffCount_gt_one {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    {x y : Fin L → Fin n → Bool} (h : 1 < bitDiffCount x y) :
    singleSiteProposal n L hn hL x y = 0 := by
  have : Nonempty (Fin L × Fin n) := ⟨(⟨0, hL⟩, ⟨0, hn⟩)⟩
  have hxy : y ≠ x := by
    intro hyx
    subst hyx
    have : bitDiffCount y y = 0 := by simp [bitDiffCount]
    omega
  change ((Cslib.Probability.PMF.uniformOfFintype Bool).bind _) y = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hmap :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin L × Fin n)).map (flipBit x)) y = 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : y ≠ flipBit x p := by
      intro hy
      have hc := bitDiffCount_flipBit x p
      rw [← hy] at hc
      omega
    simp [hne]
  simp [hmap, hxy]

theorem singleSiteProposal_symm {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (x y : Fin L → Fin n → Bool) :
    singleSiteProposal n L hn hL x y = singleSiteProposal n L hn hL y x := by
  have hsymm : bitDiffCount x y = bitDiffCount y x := by
    unfold bitDiffCount
    congr 1; ext p; simp [ne_comm]
  rcases lt_trichotomy (bitDiffCount x y) 1 with hlt | heq | hgt
  · have h0 : bitDiffCount x y = 0 := Nat.lt_one_iff.mp hlt
    have hxy : x = y := by
      funext i j
      by_contra hne
      have hpos : 0 < bitDiffCount x y := Finset.card_pos.mpr ⟨(i, j), by simp [hne]⟩
      omega
    subst hxy; rfl
  · rw [singleSiteProposal_apply_of_bitDiffCount_eq_one hn hL heq,
      singleSiteProposal_apply_of_bitDiffCount_eq_one hn hL (hsymm ▸ heq)]
  · rw [singleSiteProposal_apply_of_bitDiffCount_gt_one hn hL hgt,
      singleSiteProposal_apply_of_bitDiffCount_gt_one hn hL (hsymm ▸ hgt)]

/-- The single-site Metropolis updates Markov chain `P_M` for a target distribution `π`
(`main.tex:230`), built via `Cslib.Probability.MarkovChain.metropolis`. -/
noncomputable def singleSiteMetropolis {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (π : PMF (Fin L → Fin n → Bool)) :
    Cslib.Probability.MarkovChain (Fin L → Fin n → Bool) :=
  Cslib.Probability.MarkovChain.metropolis (singleSiteProposal n L hn hL) π

theorem singleSiteMetropolis_isReversible {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (π : PMF (Fin L → Fin n → Bool)) :
    (singleSiteMetropolis hn hL π).IsReversible π :=
  Cslib.Probability.MarkovChain.isReversible_metropolis _ _

theorem singleSiteMetropolis_isStationary {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (π : PMF (Fin L → Fin n → Bool)) :
    (singleSiteMetropolis hn hL π).IsStationary π :=
  Cslib.Probability.MarkovChain.isStationary_metropolis _ _

/-- Off-diagonal transition probability of `P_M` between trajectories differing in 1 bit
(`main.tex:231`): `P_M(x, x') = (1 / (2 n L)) min(1, π(x') / π(x))`. -/
theorem singleSiteMetropolis_apply_bitDiff_one {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (π : PMF (Fin L → Fin n → Bool)) {x y : Fin L → Fin n → Bool}
    (h : bitDiffCount x y = 1) :
    singleSiteMetropolis hn hL π x y =
      (2 * (n * L : ℝ≥0∞))⁻¹ * min (π y / π x) 1 := by
  obtain ⟨p, hp, _⟩ := exists_unique_flipBit_of_bitDiffCount_eq_one h
  have hxy : x ≠ y := (hp ▸ flipBit_ne_self x p).symm
  have hprop := singleSiteProposal_apply_of_bitDiffCount_eq_one hn hL h
  have hne0 : singleSiteProposal n L hn hL x y ≠ 0 := by
    rw [hprop]
    have hmul_ne_top : (2 * ((n : ℝ≥0∞) * (L : ℝ≥0∞))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top L))
    exact ENNReal.inv_ne_zero.mpr hmul_ne_top
  rw [singleSiteMetropolis, Cslib.Probability.MarkovChain.metropolis_apply_of_ne _ _ hxy,
    Cslib.Probability.MarkovChain.metropolisRatio_of_symm _ _
      (singleSiteProposal_symm hn hL x y) hne0, hprop]

/-- Transition probability of `P_M` is `0` between trajectories differing in more than 1 bit
(`main.tex:232`). -/
theorem singleSiteMetropolis_apply_bitDiff_gt_one {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (π : PMF (Fin L → Fin n → Bool)) {x y : Fin L → Fin n → Bool}
    (h : 1 < bitDiffCount x y) :
    singleSiteMetropolis hn hL π x y = 0 := by
  have hxy : x ≠ y := by
    intro h'
    subst h'
    have : bitDiffCount x x = 0 := by simp [bitDiffCount]
    omega
  rw [singleSiteMetropolis, Cslib.Probability.MarkovChain.metropolis_apply_of_ne _ _ hxy,
    singleSiteProposal_apply_of_bitDiffCount_gt_one hn hL h, zero_mul]

/-- The single-site Metropolis chain is lazy: `P_M(x, x) ≥ 1 / 2` for every state `x`. -/
theorem half_le_singleSiteMetropolis_self {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (π : PMF (Fin L → Fin n → Bool)) (x : Fin L → Fin n → Bool) :
    (2 : ℝ≥0∞)⁻¹ ≤ singleSiteMetropolis hn hL π x x := by
  have hsum : ∑ y : Fin L → Fin n → Bool, singleSiteMetropolis hn hL π x y = 1 := by
    have h := (singleSiteMetropolis hn hL π x).tsum_coe
    rwa [tsum_fintype] at h
  have hoff : ∑ y ∈ Finset.univ.erase x, singleSiteMetropolis hn hL π x y ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc ∑ y ∈ Finset.univ.erase x, singleSiteMetropolis hn hL π x y
        ≤ ∑ y ∈ Finset.univ.erase x, singleSiteProposal n L hn hL x y := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
          rw [singleSiteMetropolis, Cslib.Probability.MarkovChain.metropolis_apply_of_ne _ _ hxy]
          calc singleSiteProposal n L hn hL x y * min _ 1
              ≤ singleSiteProposal n L hn hL x y * 1 := by gcongr; exact min_le_right _ _
            _ = singleSiteProposal n L hn hL x y := mul_one _
      _ = (2 : ℝ≥0∞)⁻¹ := by
          have hps : ∑ y : Fin L → Fin n → Bool, singleSiteProposal n L hn hL x y = 1 := by
            have h := (singleSiteProposal n L hn hL x).tsum_coe
            rwa [tsum_fintype] at h
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
            singleSiteProposal_apply_self hn hL x] at hps
          have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
          have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
          exact (ENNReal.add_right_inj hne).mp (hps.trans h1.symm)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hsum
  have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hne : ∑ y ∈ Finset.univ.erase x, singleSiteMetropolis hn hL π x y ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hoff
  calc (2 : ℝ≥0∞)⁻¹
      = 1 - (2 : ℝ≥0∞)⁻¹ := by
        rw [← h1, ENNReal.add_sub_cancel_right (by simp)]
    _ ≤ 1 - ∑ y ∈ Finset.univ.erase x, singleSiteMetropolis hn hL π x y :=
        tsub_le_tsub_left hoff 1
    _ = singleSiteMetropolis hn hL π x x := by
        rw [← hsum, ENNReal.add_sub_cancel_right hne]

end Papers.arxiv_2011_15094
