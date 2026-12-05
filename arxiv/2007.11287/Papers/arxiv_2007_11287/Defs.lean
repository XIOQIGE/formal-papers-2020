module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Satoshi
   Handa, Katsuhiro Kamakura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai, "Mixing time
   and simulated annealing for the stochastic cellular automata", arXiv:2007.11287 (v5),
   https://arxiv.org/abs/2007.11287. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.InformationTheory.Hamming

/-!
# Stochastic Cellular Automata and Glauber Dynamics for Ising Models

Core definitions and basic structural identities for the Ising Hamiltonian, ground states,
Glauber dynamics, cavity fields, extended Hamiltonian with pinning parameters, stochastic
cellular automata (SCA) transition matrix and equilibrium distribution, total-variation
min-overlap identity, pinning-parameter condition, and logarithmic cooling schedule.

## Main declarations

* `Papers.arxiv_2007_11287.minHamiltonian`: minimum energy of an Ising Hamiltonian on `V → Bool`.
* `Papers.arxiv_2007_11287.groundStates`: finite set `GS` of ground-state configurations.
* `Papers.arxiv_2007_11287.uniformGroundStateDist`: uniform distribution $\pi_\infty^{\mathrm{G}}$
  supported on `groundStates`.
* `Papers.arxiv_2007_11287.cavityField`: local cavity field $\tilde h_x(\sigma)$.
* `Papers.arxiv_2007_11287.glauberMatrix`: single-spin-flip Glauber transition matrix
  $P_\beta^{\mathrm{G}}$.
* `Papers.arxiv_2007_11287.extendedHamiltonian`: bipartite extended Hamiltonian
  $\tilde H(\sigma, \tau)$ with pinning parameters $q$.
* `Papers.arxiv_2007_11287.scaWeight`, `Papers.arxiv_2007_11287.scaPartition`,
  `Papers.arxiv_2007_11287.scaMatrix`, `Papers.arxiv_2007_11287.scaEquilibrium`: SCA weights,
  partition sum, parallel transition kernel $P_{\beta, q}^{\mathrm{SCA}}$, and stationary law
  $\pi_{\beta, q}^{\mathrm{SCA}}$.
* `Papers.arxiv_2007_11287.SatisfiesPinningCondition`: spectral and row-sum pinning condition on
  $q$.
* `Papers.arxiv_2007_11287.coolingSiteConst`, `Papers.arxiv_2007_11287.coolingConst`,
  `Papers.arxiv_2007_11287.coolingSchedule`: logarithmic cooling schedule
  $\beta_t = \log t / \Gamma$.

## Source correspondence

`sca.tex` (`arXiv:2007.11287v5`):
* Eqs. (1.1)–(1.3): `isingHamiltonian`, `minHamiltonian`, `groundStates`,
  `isingBoltzmannWeight`, `isingGibbsVec`.
* Eqs. (1.4)–(1.6):
  `glauberMatrix`, `cavityField`, `glauberMatrix_flip_eq_cosh`.
* Eqs. (1.7)–(1.12): `extendedHamiltonian`, `scaWeight`,
  `scaMatrix`, `scaEquilibrium`, `tvDistVec_eq_one_sub_sum_min`.
* Eq. (1.13): `SatisfiesPinningCondition`.
* Eq. (3.7): `coolingSiteConst`, `coolingConst`,
  `coolingSchedule`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2007_11287

section GroundStates

/-- Nonemptiness of the configuration space `V → Bool`. -/
lemma configSpace_nonempty {V : Type*} : Nonempty (V → Bool) := ⟨fun _ ↦ false⟩

variable {V : Type*} [Fintype V]

/-- Minimum energy $\min_{\sigma \in \Omega} H(\sigma)$ of the Ising Hamiltonian. -/
noncomputable def minHamiltonian (J : Matrix V V ℝ) (h : V → ℝ) : ℝ :=
  by classical exact univ.inf' ⟨fun _ ↦ false, mem_univ _⟩ (isingHamiltonian J h)

lemma minHamiltonian_le (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    minHamiltonian J h ≤ isingHamiltonian J h σ := by
  classical
  unfold minHamiltonian
  exact inf'_le _ (mem_univ σ)

lemma le_minHamiltonian_iff {J : Matrix V V ℝ} {h : V → ℝ} {c : ℝ} :
    c ≤ minHamiltonian J h ↔ ∀ σ : V → Bool, c ≤ isingHamiltonian J h σ := by
  refine ⟨fun H σ ↦ H.trans (minHamiltonian_le J h σ), fun H ↦ ?_⟩
  classical
  unfold minHamiltonian
  exact (le_inf'_iff _ _).mpr fun σ _ ↦ H σ

/-- Ground states $\mathrm{GS} = \arg\min_{\sigma \in \Omega} H(\sigma)$. -/
noncomputable def groundStates (J : Matrix V V ℝ) (h : V → ℝ) : Finset (V → Bool) :=
  by classical exact univ.filter fun σ ↦ isingHamiltonian J h σ = minHamiltonian J h

@[simp]
lemma mem_groundStates_iff {J : Matrix V V ℝ} {h : V → ℝ} {σ : V → Bool} :
    σ ∈ groundStates J h ↔ isingHamiltonian J h σ = minHamiltonian J h := by
  classical
  unfold groundStates
  simp

lemma groundStates_nonempty (J : Matrix V V ℝ) (h : V → ℝ) : (groundStates J h).Nonempty := by
  classical
  obtain ⟨σ, _, hσ⟩ := exists_min_image univ (isingHamiltonian J h) ⟨fun _ ↦ false, mem_univ _⟩
  refine ⟨σ, mem_groundStates_iff.mpr (le_antisymm ?_ (minHamiltonian_le J h σ))⟩
  exact le_minHamiltonian_iff.mpr fun τ ↦ hσ τ (mem_univ τ)

lemma groundStates_card_pos (J : Matrix V V ℝ) (h : V → ℝ) : 0 < (groundStates J h).card :=
  Finset.card_pos.mpr (groundStates_nonempty J h)

/-- Uniform limiting Gibbs distribution $\pi_\infty^{\mathrm{G}}$ supported on `groundStates`. -/
noncomputable def uniformGroundStateDist (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  by classical exact if σ ∈ groundStates J h then 1 / ((groundStates J h).card : ℝ) else 0

lemma uniformGroundStateDist_of_mem {J : Matrix V V ℝ} {h : V → ℝ} {σ : V → Bool}
    (hσ : σ ∈ groundStates J h) :
    uniformGroundStateDist J h σ = 1 / ((groundStates J h).card : ℝ) := by
  classical
  unfold uniformGroundStateDist
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hσ hnot

lemma uniformGroundStateDist_of_notMem {J : Matrix V V ℝ} {h : V → ℝ} {σ : V → Bool}
    (hσ : σ ∉ groundStates J h) :
    uniformGroundStateDist J h σ = 0 := by
  classical
  unfold uniformGroundStateDist
  exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hσ

lemma uniformGroundStateDist_nonneg (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    0 ≤ uniformGroundStateDist J h σ := by
  classical
  unfold uniformGroundStateDist
  split_ifs
  · positivity
  · exact le_rfl

lemma sum_uniformGroundStateDist [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) :
    ∑ σ : V → Bool, uniformGroundStateDist J h σ = 1 := by
  have hcard : ((groundStates J h).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (groundStates_card_pos J h).ne'
  have hterm (σ : V → Bool) :
      uniformGroundStateDist J h σ =
        if σ ∈ groundStates J h then 1 / ((groundStates J h).card : ℝ) else 0 := by
    by_cases hσ : σ ∈ groundStates J h
    · rw [uniformGroundStateDist_of_mem hσ, ite_eq_left_iff.mpr fun hnot ↦ absurd hσ hnot]
    · rw [uniformGroundStateDist_of_notMem hσ, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hσ]
  simp_rw [hterm]
  rw [← sum_filter, Finset.filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_one_div_cancel hcard]

lemma isProbDist_uniformGroundStateDist [DecidableEq V] (J : Matrix V V ℝ) (h : V → ℝ) :
    IsProbDist (uniformGroundStateDist J h) :=
  ⟨uniformGroundStateDist_nonneg J h, sum_uniformGroundStateDist J h⟩

end GroundStates

section CavityAndGlauber

variable {V : Type*} [Fintype V]

/-- Cavity field $\tilde h_x(\sigma) = \sum_{y \in V} J_{x,y} \sigma_y + h_x$. -/
def cavityField (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) : ℝ :=
  ∑ y : V, J x y * isingSpin (σ y) + h x

lemma cavityField_def (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    cavityField J h σ x = ∑ y : V, J x y * isingSpin (σ y) + h x := by
  unfold cavityField; rfl

@[simp]
lemma cavityField_apply (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    cavityField J h σ x = ∑ y : V, J x y * isingSpin (σ y) + h x := by
  unfold cavityField; rfl

/-- Change in cavity field under flipping spin at site `x` when `J` is symmetric and has zero
diagonal. -/
lemma cavityField_isingFlipSite_self [DecidableEq V] {J : Matrix V V ℝ} (hdiag : ∀ x, J x x = 0)
    (h : V → ℝ) (σ : V → Bool) (x : V) :
    cavityField J h (isingFlipSite σ x) x = cavityField J h σ x := by
  simp only [cavityField_apply]
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y = x
  · subst hy; simp [hdiag y]
  · simp [isingFlipSite_ne σ hy]

lemma cavityField_isingFlipSite_of_ne [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (h : V → ℝ) (σ : V → Bool) {x y : V} (_hy : y ≠ x) :
    cavityField J h (isingFlipSite σ x) y =
      cavityField J h σ y - 2 * J x y * isingSpin (σ x) := by
  have hsym : J y x = J x y := congrFun (congrFun hJ x) y
  simp only [cavityField_apply]
  have hsplit : ∑ v : V, J y v * isingSpin (isingFlipSite σ x v) =
      (∑ v : V, J y v * isingSpin (σ v)) +
        (J y x * isingSpin (isingFlipSite σ x x) - J y x * isingSpin (σ x)) := by
    rw [← sum_add_sum_compl {x}, ← sum_add_sum_compl {x} (f := fun v ↦ J y v * isingSpin (σ v))]
    simp only [sum_singleton, isingFlipSite_same, isingSpin_not]
    have hrest : ∑ v ∈ ({x} : Finset V)ᶜ, J y v * isingSpin (isingFlipSite σ x v) =
        ∑ v ∈ ({x} : Finset V)ᶜ, J y v * isingSpin (σ v) := by
      refine sum_congr rfl fun v hv ↦ ?_
      rw [isingFlipSite_ne σ (Finset.notMem_singleton.mp (Finset.mem_compl.mp hv))]
    rw [hrest]
    ring
  rw [hsplit, hsym, isingFlipSite_same, isingSpin_not]
  ring

/-- Energy difference $H(\sigma^x) - H(\sigma) = 2 \tilde h_x(\sigma) \sigma_x$ under symmetric
zero-diagonal couplings. -/
lemma isingHamiltonian_isingFlipSite_sub [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x, J x x = 0) (h : V → ℝ) (σ : V → Bool) (x : V) :
    isingHamiltonian J h (isingFlipSite σ x) - isingHamiltonian J h σ =
      2 * cavityField J h σ x * isingSpin (σ x) := by
  simp only [isingHamiltonian_def, cavityField_apply]
  have h1 : ∑ i : V, ∑ j : V, J i j * isingSpin (isingFlipSite σ x i) *
      isingSpin (isingFlipSite σ x j) =
      (∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) -
        4 * isingSpin (σ x) * ∑ y : V, J x y * isingSpin (σ y) := by
    have split_i (f : V → V → ℝ) :
        ∑ i : V, ∑ j : V, f i j =
          (∑ j : V, f x j) + ∑ i ∈ ({x} : Finset V)ᶜ, ∑ j : V, f i j := by
      rw [← sum_add_sum_compl {x}, sum_singleton]
    have split_j (f : V → ℝ) :
        ∑ j : V, f j = f x + ∑ j ∈ ({x} : Finset V)ᶜ, f j := by
      rw [← sum_add_sum_compl {x}, sum_singleton]
    rw [split_i (fun i j ↦ J i j * isingSpin (isingFlipSite σ x i) *
        isingSpin (isingFlipSite σ x j)),
      split_i (fun i j ↦ J i j * isingSpin (σ i) * isingSpin (σ j)),
      split_j (fun j ↦ J x j * isingSpin (isingFlipSite σ x x) *
        isingSpin (isingFlipSite σ x j)),
      split_j (fun j ↦ J x j * isingSpin (σ x) * isingSpin (σ j))]
    have hrow : ∑ j ∈ ({x} : Finset V)ᶜ,
        J x j * isingSpin (isingFlipSite σ x x) * isingSpin (isingFlipSite σ x j) =
        -(∑ j ∈ ({x} : Finset V)ᶜ, J x j * isingSpin (σ x) * isingSpin (σ j)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjx : j ≠ x := Finset.notMem_singleton.mp (Finset.mem_compl.mp hj)
      rw [isingFlipSite_same, isingSpin_not, isingFlipSite_ne σ hjx]
      ring
    have hrest : ∑ i ∈ ({x} : Finset V)ᶜ, ∑ j : V,
        J i j * isingSpin (isingFlipSite σ x i) * isingSpin (isingFlipSite σ x j) =
        (∑ i ∈ ({x} : Finset V)ᶜ, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) -
          2 * ∑ i ∈ ({x} : Finset V)ᶜ, J i x * isingSpin (σ i) * isingSpin (σ x) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have hix : i ≠ x := Finset.notMem_singleton.mp (Finset.mem_compl.mp hi)
      rw [split_j (fun j ↦ J i j * isingSpin (isingFlipSite σ x i) *
          isingSpin (isingFlipSite σ x j)),
        split_j (fun j ↦ J i j * isingSpin (σ i) * isingSpin (σ j))]
      have hinner : ∑ j ∈ ({x} : Finset V)ᶜ,
          J i j * isingSpin (isingFlipSite σ x i) * isingSpin (isingFlipSite σ x j) =
          ∑ j ∈ ({x} : Finset V)ᶜ, J i j * isingSpin (σ i) * isingSpin (σ j) := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hjx : j ≠ x := Finset.notMem_singleton.mp (Finset.mem_compl.mp hj)
        rw [isingFlipSite_ne σ hix, isingFlipSite_ne σ hjx]
      rw [hinner, isingFlipSite_ne σ hix, isingFlipSite_same, isingSpin_not]
      ring
    have hcol : ∑ i ∈ ({x} : Finset V)ᶜ, J i x * isingSpin (σ i) * isingSpin (σ x) =
        ∑ y ∈ ({x} : Finset V)ᶜ, J x y * isingSpin (σ x) * isingSpin (σ y) := by
      refine sum_congr rfl fun y _ ↦ ?_
      have hsym : J y x = J x y := congrFun (congrFun hJ x) y
      rw [hsym]
      ring
    have hfull : ∑ y : V, J x y * isingSpin (σ y) =
        ∑ y ∈ ({x} : Finset V)ᶜ, J x y * isingSpin (σ y) := by
      rw [split_j (fun y ↦ J x y * isingSpin (σ y)), hdiag x, zero_mul, zero_add]
    rw [hrow, hrest, hcol, hdiag x, hfull]
    set S1 := ∑ y ∈ ({x} : Finset V)ᶜ, J x y * isingSpin (σ x) * isingSpin (σ y)
    have hmulS1 : isingSpin (σ x) * ∑ y ∈ ({x} : Finset V)ᶜ, J x y * isingSpin (σ y) = S1 := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      ring
    rw [mul_assoc 4, hmulS1]
    ring
  have h2 : ∑ i : V, h i * isingSpin (isingFlipSite σ x i) =
      (∑ i : V, h i * isingSpin (σ i)) - 2 * h x * isingSpin (σ x) := by
    rw [← sum_add_sum_compl {x}, ← sum_add_sum_compl {x} (f := fun i ↦ h i * isingSpin (σ i))]
    simp only [sum_singleton, isingFlipSite_same, isingSpin_not]
    have hrest : ∑ i ∈ ({x} : Finset V)ᶜ, h i * isingSpin (isingFlipSite σ x i) =
        ∑ i ∈ ({x} : Finset V)ᶜ, h i * isingSpin (σ i) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [isingFlipSite_ne σ (Finset.notMem_singleton.mp (Finset.mem_compl.mp hi))]
    rw [hrest]
    ring
  rw [h1, h2]
  ring

/-- Discrete-time single-spin-flip Glauber dynamics transition matrix $P_\beta^{\mathrm{G}}$. -/
noncomputable def glauberMatrix [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ := fun σ τ ↦
  if τ = σ then
    1 - ∑ x : V, (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x
  else if hfl : ∃ x : V, τ = isingFlipSite σ x then
    (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ (Classical.choose hfl)
  else
    0

lemma glauberMatrix_diag [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    glauberMatrix β J h σ σ =
      1 - ∑ x : V, (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x := by
  unfold glauberMatrix; exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne

lemma glauberMatrix_flip [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (σ : V → Bool) (x : V) :
    glauberMatrix β J h σ (isingFlipSite σ x) =
      (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x := by
  have hne : isingFlipSite σ x ≠ σ := isingFlipSite_ne_self σ x
  have hex : ∃ y : V, isingFlipSite σ x = isingFlipSite σ y := ⟨x, rfl⟩
  unfold glauberMatrix
  split_ifs with h1
  · exact absurd h1 hne
  · exact congrArg (fun y ↦ (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ y)
      (isingFlipSite_injective_site (Classical.choose_spec hex).symm)

lemma glauberMatrix_eq_zero_of_ne [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {σ τ : V → Bool} (hne : τ ≠ σ) (hnoflip : ∀ x : V, τ ≠ isingFlipSite σ x) :
    glauberMatrix β J h σ τ = 0 := by
  unfold glauberMatrix
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne,
    dite_eq_right_iff.mpr fun hex ↦ absurd hex (not_exists.mpr hnoflip)]

/-- Cavity-field formula for the Glauber flip probability (Eq. 1.6). -/
lemma glauberMatrix_flip_eq_cosh [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x, J x x = 0) (β : ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    glauberMatrix β J h σ (isingFlipSite σ x) =
      (1 / (Fintype.card V : ℝ)) *
        (Real.exp (-β * cavityField J h σ x * isingSpin (σ x)) /
          (2 * Real.cosh (β * cavityField J h σ x))) := by
  rw [glauberMatrix_flip, isingGlauberFlipRate_def, isingBoltzmannWeight_def,
    isingBoltzmannWeight_def]
  have hdiff : -β * isingHamiltonian J h (isingFlipSite σ x) =
      -β * isingHamiltonian J h σ + (-2 * β * cavityField J h σ x * isingSpin (σ x)) := by
    have hsub := isingHamiltonian_isingFlipSite_sub hJ hdiag h σ x
    calc -β * isingHamiltonian J h (isingFlipSite σ x)
        = -β * (isingHamiltonian J h σ + 2 * cavityField J h σ x * isingSpin (σ x)) := by
            congr 1; linarith
      _ = -β * isingHamiltonian J h σ + (-2 * β * cavityField J h σ x * isingSpin (σ x)) := by
            ring
  rw [hdiff, Real.exp_add]
  have hwpos : 0 < Real.exp (-β * isingHamiltonian J h σ) := Real.exp_pos _
  have hcancel : Real.exp (-β * isingHamiltonian J h σ) *
      Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x)) /
      (Real.exp (-β * isingHamiltonian J h σ) +
        Real.exp (-β * isingHamiltonian J h σ) *
          Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x))) =
      Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x)) /
        (1 + Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x))) := by
    have hden : Real.exp (-β * isingHamiltonian J h σ) +
        Real.exp (-β * isingHamiltonian J h σ) *
          Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x)) =
        Real.exp (-β * isingHamiltonian J h σ) *
          (1 + Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x))) := by ring
    rw [hden, mul_div_mul_left _ _ hwpos.ne']
  rw [hcancel]
  have hcosh : 2 * Real.cosh (β * cavityField J h σ x) =
      Real.exp (β * cavityField J h σ x * isingSpin (σ x)) +
        Real.exp (-β * cavityField J h σ x * isingSpin (σ x)) := by
    cases hσ : σ x
    · simp only [isingSpin_false, mul_neg_one, neg_mul, neg_neg]
      rw [Real.cosh_eq]; field_simp; exact add_comm _ _
    · simp only [isingSpin_true, mul_one]
      rw [Real.cosh_eq]; field_simp
  have hcosh_pos : 0 < 2 * Real.cosh (β * cavityField J h σ x) := by
    linarith [Real.cosh_pos (β * cavityField J h σ x)]
  congr 1
  rw [div_eq_div_iff (by positivity) hcosh_pos.ne', hcosh]
  have hexp_prod : Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x)) *
      Real.exp (β * cavityField J h σ x * isingSpin (σ x)) =
      Real.exp (-β * cavityField J h σ x * isingSpin (σ x)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x)) *
        (Real.exp (β * cavityField J h σ x * isingSpin (σ x)) +
          Real.exp (-β * cavityField J h σ x * isingSpin (σ x)))
      = Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x)) *
          Real.exp (β * cavityField J h σ x * isingSpin (σ x)) +
          Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x)) *
            Real.exp (-β * cavityField J h σ x * isingSpin (σ x)) := by ring
    _ = Real.exp (-β * cavityField J h σ x * isingSpin (σ x)) *
          (1 + Real.exp (-2 * β * cavityField J h σ x * isingSpin (σ x))) := by
          rw [hexp_prod]; ring

lemma isStochasticMatrix_glauberMatrix [DecidableEq V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    IsStochasticMatrix (glauberMatrix β J h) := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · unfold glauberMatrix
    split_ifs with h1 h2
    · have hsum : ∑ x : V, (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x ≤ 1 := by
        calc ∑ x : V, (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x
            ≤ ∑ _x : V, (1 / (Fintype.card V : ℝ)) * 1 :=
              sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
                (isingGlauberFlipRate_le_one β J h σ x) (by positivity)
          _ = 1 := by simp [hcard.ne']
      linarith
    · exact mul_nonneg (by positivity) (isingGlauberFlipRate_nonneg β J h σ _)
    · exact le_rfl
  · let flips : Finset (V → Bool) := univ.image (isingFlipSite σ)
    have hnotmem : σ ∉ flips := by
      simp only [flips, mem_image, mem_univ, true_and, not_exists]
      exact fun x ↦ isingFlipSite_ne_self σ x
    have hsplit : ∑ τ : V → Bool, glauberMatrix β J h σ τ =
        glauberMatrix β J h σ σ + ∑ τ ∈ flips, glauberMatrix β J h σ τ := by
      rw [← sum_add_sum_compl (insert σ flips)]
      have hcompl : ∑ τ ∈ (insert σ flips)ᶜ, glauberMatrix β J h σ τ = 0 := by
        refine sum_eq_zero fun τ hτ ↦ ?_
        simp only [mem_compl, mem_insert, mem_image, mem_univ, true_and, not_or, not_exists,
          flips] at hτ
        exact glauberMatrix_eq_zero_of_ne β J h hτ.1 fun x hx ↦ hτ.2 x hx.symm
      rw [hcompl, add_zero, sum_insert hnotmem]
    have hflips : ∑ τ ∈ flips, glauberMatrix β J h σ τ =
        ∑ x : V, (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x := by
      rw [sum_image (fun x _ y _ hxy ↦ isingFlipSite_injective_site hxy)]
      exact sum_congr rfl fun x _ ↦ glauberMatrix_flip β J h σ x
    rw [hsplit, hflips, glauberMatrix_diag]
    ring

lemma isReversibleMeasure_glauberMatrix [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    IsReversibleMeasure (glauberMatrix β J h) (isingGibbsVec β J h) := by
  intro σ τ
  by_cases hστ : τ = σ
  · subst hστ; rfl
  · by_cases hfl : ∃ x : V, τ = isingFlipSite σ x
    · obtain ⟨x, rfl⟩ := hfl
      have hback : isingFlipSite (isingFlipSite σ x) x = σ := isingFlipSite_isingFlipSite σ x
      have h1 : glauberMatrix β J h σ (isingFlipSite σ x) =
          (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x :=
        glauberMatrix_flip β J h σ x
      have h2 : glauberMatrix β J h (isingFlipSite σ x) σ =
          (1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h (isingFlipSite σ x) x := by
        simpa [hback] using glauberMatrix_flip β J h (isingFlipSite σ x) x
      rw [h1, h2]
      calc isingGibbsVec β J h σ *
            ((1 / (Fintype.card V : ℝ)) * isingGlauberFlipRate β J h σ x)
          = (1 / (Fintype.card V : ℝ)) *
              (isingGibbsVec β J h σ * isingGlauberFlipRate β J h σ x) := by ring
        _ = (1 / (Fintype.card V : ℝ)) *
              (isingGibbsVec β J h (isingFlipSite σ x) *
                isingGlauberFlipRate β J h (isingFlipSite σ x) x) := by
              rw [isingGibbsVec_mul_isingGlauberFlipRate]
        _ = isingGibbsVec β J h (isingFlipSite σ x) *
              ((1 / (Fintype.card V : ℝ)) *
                isingGlauberFlipRate β J h (isingFlipSite σ x) x) := by ring
    · have hfl' : ∀ x : V, τ ≠ isingFlipSite σ x := not_exists.mp hfl
      have hrev : ∀ x : V, σ ≠ isingFlipSite τ x := by
        intro x hxeq
        exact hfl' x (by rw [hxeq, isingFlipSite_isingFlipSite])
      rw [glauberMatrix_eq_zero_of_ne β J h hστ hfl',
        glauberMatrix_eq_zero_of_ne β J h (Ne.symm hστ) hrev, mul_zero, mul_zero]

lemma isStationaryMeasure_glauberMatrix [DecidableEq V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    IsStationaryMeasure (glauberMatrix β J h) (isingGibbsVec β J h) :=
  (isReversibleMeasure_glauberMatrix β J h).isStationaryMeasure
    (isStochasticMatrix_glauberMatrix β J h)

end CavityAndGlauber

section ExtendedHamiltonianAndSCA

variable {V : Type*} [Fintype V]

/-- Extended Hamiltonian $\tilde H(\sigma, \tau)$ with pinning parameters $q$ (Eq. 1.7). -/
noncomputable def extendedHamiltonian (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) : ℝ :=
  -(1 / 2 : ℝ) * (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y)) -
    (1 / 2 : ℝ) * (∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x))) -
    (1 / 2 : ℝ) * (∑ x : V, q x * isingSpin (σ x) * isingSpin (τ x))

lemma extendedHamiltonian_def (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    extendedHamiltonian J h q σ τ =
      -(1 / 2 : ℝ) * (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y)) -
        (1 / 2 : ℝ) * (∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x))) -
        (1 / 2 : ℝ) * (∑ x : V, q x * isingSpin (σ x) * isingSpin (τ x)) := by
  unfold extendedHamiltonian; rfl

/-- Cavity-field factorization of $\tilde H(\sigma, \tau)$ (Eq. 1.7, second line). -/
lemma extendedHamiltonian_eq_cavity {J : Matrix V V ℝ} (hJ : J.IsSymm) (h q : V → ℝ)
    (σ τ : V → Bool) :
    extendedHamiltonian J h q σ τ =
      -(1 / 2 : ℝ) * ∑ x : V, (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x) -
        (1 / 2 : ℝ) * ∑ x : V, h x * isingSpin (σ x) := by
  rw [extendedHamiltonian_def]
  have hswap : ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y) =
      ∑ x : V, (∑ y : V, J x y * isingSpin (σ y)) * isingSpin (τ x) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ ↦ ?_
    have hsym : J y x = J x y := congrFun (congrFun hJ x) y
    rw [hsym]
  rw [hswap]
  simp only [cavityField_apply, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  ring

/-- Symmetry $\tilde H(\sigma, \tau) = \tilde H(\tau, \sigma)$ under symmetric couplings. -/
lemma extendedHamiltonian_comm {J : Matrix V V ℝ} (hJ : J.IsSymm) (h q : V → ℝ)
    (σ τ : V → Bool) :
    extendedHamiltonian J h q σ τ = extendedHamiltonian J h q τ σ := by
  simp only [extendedHamiltonian_def]
  have h1 : ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y) =
      ∑ x : V, ∑ y : V, J x y * isingSpin (τ x) * isingSpin (σ y) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have hsym : J y x = J x y := congrFun (congrFun hJ x) y
    rw [hsym]
    ring
  have h2 : ∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x)) =
      ∑ x : V, h x * (isingSpin (τ x) + isingSpin (σ x)) :=
    sum_congr rfl fun x _ ↦ by ring
  have h3 : ∑ x : V, q x * isingSpin (σ x) * isingSpin (τ x) =
      ∑ x : V, q x * isingSpin (τ x) * isingSpin (σ x) :=
    sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2, h3]

/-- Diagonal evaluation $\tilde H(\sigma, \sigma) = H(\sigma) - \frac{1}{2} \sum_x q_x$
(Eq. 1.8). -/
lemma extendedHamiltonian_diag (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    extendedHamiltonian J h q σ σ = isingHamiltonian J h σ - (1 / 2 : ℝ) * ∑ x : V, q x := by
  simp only [extendedHamiltonian_def, isingHamiltonian_def]
  have h2 : ∑ x : V, h x * (isingSpin (σ x) + isingSpin (σ x)) =
      2 * ∑ x : V, h x * isingSpin (σ x) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ ↦ by ring
  have h3 : ∑ x : V, q x * isingSpin (σ x) * isingSpin (σ x) = ∑ x : V, q x := by
    refine sum_congr rfl fun x _ ↦ ?_
    calc q x * isingSpin (σ x) * isingSpin (σ x) = q x * isingSpin (σ x) ^ 2 := by ring
      _ = q x * 1 := by rw [isingSpin_sq]
      _ = q x := mul_one _
  rw [h2, h3]
  ring

/-- SCA configuration weight
$w_{\beta, q}^{\mathrm{SCA}}(\sigma) = \sum_\tau e^{-\beta \tilde H(\sigma, \tau)}$. -/
noncomputable def scaWeight (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) : ℝ :=
  by classical exact ∑ τ : V → Bool, Real.exp (-β * extendedHamiltonian J h q σ τ)

lemma scaWeight_def [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    scaWeight β J h q σ = ∑ τ : V → Bool, Real.exp (-β * extendedHamiltonian J h q σ τ) := by
  unfold scaWeight; convert rfl

lemma scaWeight_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    0 < scaWeight β J h q σ := by
  classical
  rw [scaWeight_def]
  exact sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ false, mem_univ _⟩

/-- Product-form factorization of $w_{\beta, q}^{\mathrm{SCA}}(\sigma)$ (Eq. 1.9). -/
lemma scaWeight_eq_prod {J : Matrix V V ℝ} (hJ : J.IsSymm) (β : ℝ) (h q : V → ℝ) (σ : V → Bool) :
    scaWeight β J h q σ =
      ∏ x : V, (2 * Real.exp ((β / 2) * h x * isingSpin (σ x)) *
        Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)))) := by
  classical
  rw [scaWeight_def]
  have hterm (τ : V → Bool) :
      Real.exp (-β * extendedHamiltonian J h q σ τ) =
        ∏ x : V, Real.exp ((β / 2) * h x * isingSpin (σ x) +
          (β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x)) := by
    rw [extendedHamiltonian_eq_cavity hJ h q σ τ, ← Real.exp_sum]
    congr 1
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun x (b : Bool) ↦ Real.exp ((β / 2) * h x * isingSpin (σ x) +
    (β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin b))]
  refine prod_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, Real.exp_add, Real.exp_add, Real.cosh_eq]
  field_simp

/-- SCA normalizing partition function
$Z_{\beta, q}^{\mathrm{SCA}} = \sum_\sigma w_{\beta, q}^{\mathrm{SCA}}(\sigma)$. -/
noncomputable def scaPartition (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) : ℝ :=
  by classical exact ∑ σ : V → Bool, scaWeight β J h q σ

lemma scaPartition_def [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    scaPartition β J h q = ∑ σ : V → Bool, scaWeight β J h q σ := by
  unfold scaPartition; convert rfl

lemma scaPartition_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    0 < scaPartition β J h q := by
  classical
  rw [scaPartition_def]
  exact sum_pos (fun σ _ ↦ scaWeight_pos β J h q σ) ⟨fun _ ↦ false, mem_univ _⟩

/-- SCA transition matrix $P_{\beta, q}^{\mathrm{SCA}}(\sigma, \tau)$ (Eq. 1.10). -/
noncomputable def scaMatrix (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ := fun σ τ ↦
  Real.exp (-β * extendedHamiltonian J h q σ τ) / scaWeight β J h q σ

lemma scaMatrix_def (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    scaMatrix β J h q σ τ =
      Real.exp (-β * extendedHamiltonian J h q σ τ) / scaWeight β J h q σ := by
  unfold scaMatrix; rfl

lemma scaMatrix_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    0 < scaMatrix β J h q σ τ := by
  rw [scaMatrix_def]; exact div_pos (Real.exp_pos _) (scaWeight_pos β J h q σ)

lemma scaMatrix_nonneg (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    0 ≤ scaMatrix β J h q σ τ :=
  (scaMatrix_pos β J h q σ τ).le

/-- Independent simultaneous spin-update product form for $P_{\beta, q}^{\mathrm{SCA}}$
(Eq. 1.10). -/
lemma scaMatrix_eq_prod {J : Matrix V V ℝ} (hJ : J.IsSymm) (β : ℝ) (h q : V → ℝ)
    (σ τ : V → Bool) :
    scaMatrix β J h q σ τ =
      ∏ x : V, (Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) *
          isingSpin (τ x)) /
        (2 * Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x))))) := by
  rw [scaMatrix_def, scaWeight_eq_prod hJ β h q σ, extendedHamiltonian_eq_cavity hJ h q σ τ]
  have hexp : Real.exp (-β * (-(1 / 2 : ℝ) *
      ∑ x : V, (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x) -
      (1 / 2 : ℝ) * ∑ x : V, h x * isingSpin (σ x))) =
      ∏ x : V, (Real.exp ((β / 2) * h x * isingSpin (σ x)) *
        Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) *
          isingSpin (τ x))) := by
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hexp, ← prod_div_distrib]
  refine prod_congr rfl fun x _ ↦ ?_
  have hne : Real.exp ((β / 2) * h x * isingSpin (σ x)) ≠ 0 := Real.exp_ne_zero _
  calc (Real.exp ((β / 2) * h x * isingSpin (σ x)) *
        Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x))) /
      (2 * Real.exp ((β / 2) * h x * isingSpin (σ x)) *
        Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x))))
      = Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x)) /
          (2 * Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)))) := by
          field_simp [hne]

lemma isStochasticMatrix_scaMatrix [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    IsStochasticMatrix (scaMatrix β J h q) := by
  refine ⟨scaMatrix_nonneg β J h q, fun σ ↦ ?_⟩
  simp only [scaMatrix_def, ← sum_div, ← scaWeight_def]
  exact div_self (scaWeight_pos β J h q σ).ne'

/-- SCA stationary distribution $\pi_{\beta, q}^{\mathrm{SCA}}(\sigma)$ (Eq. 1.11). -/
noncomputable def scaEquilibrium (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) : ℝ :=
  scaWeight β J h q σ / scaPartition β J h q

lemma scaEquilibrium_def (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    scaEquilibrium β J h q σ = scaWeight β J h q σ / scaPartition β J h q := by
  unfold scaEquilibrium; rfl

lemma scaEquilibrium_pos (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    0 < scaEquilibrium β J h q σ := by
  rw [scaEquilibrium_def]; exact div_pos (scaWeight_pos β J h q σ) (scaPartition_pos β J h q)

lemma scaEquilibrium_nonneg (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) :
    0 ≤ scaEquilibrium β J h q σ :=
  (scaEquilibrium_pos β J h q σ).le

lemma isProbDist_scaEquilibrium [DecidableEq V] (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) :
    IsProbDist (scaEquilibrium β J h q) := by
  refine ⟨scaEquilibrium_nonneg β J h q, ?_⟩
  simp only [scaEquilibrium_def, ← sum_div, ← scaPartition_def]
  exact div_self (scaPartition_pos β J h q).ne'

lemma isReversibleMeasure_scaMatrix {J : Matrix V V ℝ} (hJ : J.IsSymm) (β : ℝ) (h q : V → ℝ) :
    IsReversibleMeasure (scaMatrix β J h q) (scaEquilibrium β J h q) := by
  intro σ τ
  simp only [scaEquilibrium_def, scaMatrix_def]
  have hwσ : scaWeight β J h q σ ≠ 0 := (scaWeight_pos β J h q σ).ne'
  have hwτ : scaWeight β J h q τ ≠ 0 := (scaWeight_pos β J h q τ).ne'
  have h1 : scaWeight β J h q σ / scaPartition β J h q *
      (Real.exp (-β * extendedHamiltonian J h q σ τ) / scaWeight β J h q σ) =
      Real.exp (-β * extendedHamiltonian J h q σ τ) / scaPartition β J h q := by
    field_simp [hwσ]
  have h2 : scaWeight β J h q τ / scaPartition β J h q *
      (Real.exp (-β * extendedHamiltonian J h q τ σ) / scaWeight β J h q τ) =
      Real.exp (-β * extendedHamiltonian J h q τ σ) / scaPartition β J h q := by
    field_simp [hwτ]
  rw [h1, h2, extendedHamiltonian_comm hJ]

lemma isStationaryMeasure_scaMatrix [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (β : ℝ) (h q : V → ℝ) :
    IsStationaryMeasure (scaMatrix β J h q) (scaEquilibrium β J h q) :=
  (isReversibleMeasure_scaMatrix hJ β h q).isStationaryMeasure
    (isStochasticMatrix_scaMatrix β J h q)

/-- Min-overlap formula for total-variation distance (Eq. 1.12):
$\|\mu - \nu\|_{\mathrm{TV}} = 1 - \sum_\sigma \min(\mu(\sigma), \nu(\sigma))$. -/
lemma tvDistVec_eq_one_sub_sum_min {S : Type*} [Fintype S] {μ ν : S → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec μ ν = 1 - ∑ x : S, min (μ x) (ν x) := by
  have hpt (x : S) : (1 / 2 : ℝ) * |μ x - ν x| = (μ x + ν x) / 2 - min (μ x) (ν x) := by
    rcases le_total (μ x) (ν x) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
  rw [tvDistVec_apply, mul_sum]
  simp_rw [hpt, sum_sub_distrib, ← sum_div, sum_add_distrib, hμ.sum_eq_one, hν.sum_eq_one]
  ring

end ExtendedHamiltonianAndSCA

section PinningAndCooling

variable {V : Type*} [Fintype V]

/-- Pinning-parameter condition (Eq. 1.13) with subset `C : Finset V` and largest eigenvalue
`sSup (spectrum ℝ (-J))` of `-J`. -/
noncomputable def SatisfiesPinningCondition [DecidableEq V] (J : Matrix V V ℝ) (C : Finset V)
    (q : V → ℝ) : Prop :=
  ∀ x : V,
    (if x ∈ C then
      (∑ y : V, |J x y|) - (1 / 2 : ℝ) * ∑ y ∈ C, |J x y|
    else
      sSup (spectrum ℝ (-J)) / 2) ≤ q x

lemma satisfiesPinningCondition_iff [DecidableEq V] {J : Matrix V V ℝ} {C : Finset V} {q : V → ℝ} :
    SatisfiesPinningCondition J C q ↔
      ∀ x : V,
        (if x ∈ C then
          (∑ y : V, |J x y|) - (1 / 2 : ℝ) * ∑ y ∈ C, |J x y|
        else
          sSup (spectrum ℝ (-J)) / 2) ≤ q x := by
  unfold SatisfiesPinningCondition; rfl

/-- Per-site cooling scale $\Gamma_x = q_x + |h_x| + \sum_{y \in V} |J_{x,y}|$ (Eq. 3.7). -/
def coolingSiteConst (J : Matrix V V ℝ) (h q : V → ℝ) (x : V) : ℝ :=
  q x + |h x| + ∑ y : V, |J x y|

lemma coolingSiteConst_apply (J : Matrix V V ℝ) (h q : V → ℝ) (x : V) :
    coolingSiteConst J h q x = q x + |h x| + ∑ y : V, |J x y| := by
  unfold coolingSiteConst; rfl

/-- Total cooling constant $\Gamma = \sum_{x \in V} \Gamma_x$ (Eq. 3.7). -/
def coolingConst (J : Matrix V V ℝ) (h q : V → ℝ) : ℝ :=
  ∑ x : V, coolingSiteConst J h q x

lemma coolingConst_apply (J : Matrix V V ℝ) (h q : V → ℝ) :
    coolingConst J h q = ∑ x : V, coolingSiteConst J h q x := by
  unfold coolingConst; rfl

/-- Logarithmic inverse-temperature cooling schedule $\beta_t = \log t / \Gamma$ (Eq. 3.7). -/
noncomputable def coolingSchedule (Γ : ℝ) (t : ℕ) : ℝ :=
  Real.log (t : ℝ) / Γ

lemma coolingSchedule_apply (Γ : ℝ) (t : ℕ) :
    coolingSchedule Γ t = Real.log (t : ℝ) / Γ := by
  unfold coolingSchedule; rfl

lemma coolingSchedule_monotone {Γ : ℝ} (hΓ : 0 ≤ Γ) : Monotone (coolingSchedule Γ) := by
  intro a b hab
  simp only [coolingSchedule_apply]
  rcases eq_or_lt_of_le hΓ with rfl | hpos
  · simp
  · by_cases ha : a = 0
    · subst ha
      simp only [Nat.cast_zero, Real.log_zero, zero_div]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hb)) hpos.le
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero ha)
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hab)) hpos.le

end PinningAndCooling

end Papers.arxiv_2007_11287
