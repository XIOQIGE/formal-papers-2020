module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10554.PercolationTheorem
public import Papers.arxiv_2011_10554.ClusterSpinEigenvalues
import all Papers.arxiv_2011_10554.FockAlgebra
import all Papers.arxiv_2011_10554.PercolationOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Half-Filling Ferromagnetism and Geometric Percolation Spin Average

Formalizes dual flat-band creation operators, saturated ferromagnetism at exact half filling of
the highest-energy flat band, and the exact geometric percolation spin-average formula
(Section III.B, lines 380 and 448, and Section III.C, `Eqs. (20)–(21)`) of
`arXiv:2011.10554v4`:

* Dual creation operator `dualCreate` (`b†_{R, σ}`) and canonical anticommutation
  `orthAnnihilate_mul_dualCreate_add_swap` (`{d_σ(m), b†_{R, σ'}} = 0`, Section III.B, following
  `Eq. (14)`).
* Single spanning cluster at full flat-band occupation (`clusterComponents_univ_card`),
  vanishing below half filling (`eq_zero_of_totalHam_ground_lt`), and saturated ferromagnetism at
  `N_e = 4|Λ_p| + |Λ_f|` (`half_filling_ph_ferromagnetism`, `half_filling_ferromagnetism`).
* Geometric percolation weight `percolationWeight` (`W(A) = ∏_c (|C_c| + 1)`), spin-multiplet
  average `percolationSpinAverage_eq` (`S_A^2 = ∑_c (|C_c|/2)(|C_c|/2 + 1)`), and sharp upper
  bound `percolationSpinAverage_le_maxSpinSq` / `percolationSpinAverage_eq_maxSpinSq_iff`
  (`↔ (clusterComponents A).card ≤ 1`).

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (lines 380, 448) and Section III.C
  (`Eqs. (20)–(21)`, lines 452–477), formalized under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex

public section

/-! ### Dual Creation Operators and Half-Filling Saturated Ferromagnetism -/

section DualCreateAndHalfFilling

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private lemma dualWavefn_def_priv (t_f t_fp : ℝ) (R : FCell L₁ L₂) (m : OrbitalSite L₁ L₂) :
    dualWavefn t_f t_fp R m =
      ∑ R' : FCell L₁ L₂, (gramMatrix L₁ L₂ t_f t_fp)⁻¹ R R' * localizedWavefn t_f t_fp R' m :=
  rfl

private lemma orthProjKernel_def_priv (t_f t_fp : ℝ) (m m' : OrbitalSite L₁ L₂) :
    orthProjKernel t_f t_fp m m' = (if m = m' then 1 else 0) -
      ∑ R : FCell L₁ L₂, localizedWavefn t_f t_fp R m * dualWavefn t_f t_fp R m' :=
  rfl

private lemma orthAnnihilate_def_priv (t_f t_fp : ℝ) (m : OrbitalSite L₁ L₂) (σ : Spin) :
    orthAnnihilate t_f t_fp m σ =
      ∑ m' : OrbitalSite L₁ L₂, (orthProjKernel t_f t_fp m m' : ℂ) • annihilateOp m' σ :=
  rfl

/-- Dual flat-band creation operator `b†_{R, σ} = ∑_m κ_R(m) c†_{m, σ}` (Section III.B,
following `Eq. (14)`). -/
noncomputable def dualCreate (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m : OrbitalSite L₁ L₂, (dualWavefn t_f t_fp R m : ℂ) • createOp m σ

/-- Definitional expansion of `dualCreate`. -/
lemma dualCreate_def (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    dualCreate t_f t_fp R σ =
      ∑ m : OrbitalSite L₁ L₂, (dualWavefn t_f t_fp R m : ℂ) • createOp m σ := by
  unfold dualCreate; rfl

/-- `d_σ(m)` anticommutes with every `b†_{R, σ'}`: `{d_σ(m), b†_{R, σ'}} = 0` (Section III.B,
following `Eq. (14)`). -/
theorem orthAnnihilate_mul_dualCreate_add_swap {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (m : OrbitalSite L₁ L₂) (R : FCell L₁ L₂) (σ σ' : Spin) :
    orthAnnihilate t_f t_fp m σ * dualCreate t_f t_fp R σ' +
      dualCreate t_f t_fp R σ' * orthAnnihilate t_f t_fp m σ = 0 := by
  have hk : (∑ m' : OrbitalSite L₁ L₂,
      orthProjKernel t_f t_fp m m' * dualWavefn t_f t_fp R m') = 0 := by
    have hdd (R' : FCell L₁ L₂) :
        (∑ m' : OrbitalSite L₁ L₂, dualWavefn t_f t_fp R' m' * dualWavefn t_f t_fp R m') =
          (gramMatrix L₁ L₂ t_f t_fp)⁻¹ R R' := by
      have hterm (m' : OrbitalSite L₁ L₂) :
          dualWavefn t_f t_fp R' m' * dualWavefn t_f t_fp R m' =
            ∑ Q : FCell L₁ L₂, (gramMatrix L₁ L₂ t_f t_fp)⁻¹ R Q *
              (dualWavefn t_f t_fp R' m' * localizedWavefn t_f t_fp Q m') := by
        nth_rw 2 [dualWavefn_def_priv]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single R' (fun Q _ hne ↦ by
        rw [← Finset.mul_sum, sum_dualWavefn_mul_localizedWavefn ht_fp R' Q]
        simp [hne.symm]) (fun h ↦ absurd (Finset.mem_univ R') h)]
      rw [← Finset.mul_sum, sum_dualWavefn_mul_localizedWavefn ht_fp R' R']
      simp
    simp only [orthProjKernel_def_priv, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have hd : (∑ m' : OrbitalSite L₁ L₂,
        (if m = m' then (1 : ℝ) else 0) * dualWavefn t_f t_fp R m') =
        dualWavefn t_f t_fp R m := by
      rw [Finset.sum_eq_single m (fun _ _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd (Finset.mem_univ m) h)]
      simp
    have hp : (∑ m' : OrbitalSite L₁ L₂, ∑ R' : FCell L₁ L₂,
        localizedWavefn t_f t_fp R' m * dualWavefn t_f t_fp R' m' *
          dualWavefn t_f t_fp R m') = dualWavefn t_f t_fp R m := by
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, hdd]
      rw [dualWavefn_def_priv]
      refine Finset.sum_congr rfl fun R' _ ↦ mul_comm _ _
    rw [hd, hp, sub_self]
  simp only [orthAnnihilate_def_priv, dualCreate, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hsum : (∑ m' : OrbitalSite L₁ L₂,
      ((∑ m'' : OrbitalSite L₁ L₂,
          (dualWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m'' : ℂ) •
            (annihilateOp m'' σ * createOp m' σ'))) +
        ∑ m'' : OrbitalSite L₁ L₂,
          (orthProjKernel t_f t_fp m m'' : ℂ) • ((dualWavefn t_f t_fp R m' : ℂ) •
            (createOp m' σ' * annihilateOp m'' σ)))) =
      ∑ m' : OrbitalSite L₁ L₂,
        if σ' = σ then
          (((orthProjKernel t_f t_fp m m' * dualWavefn t_f t_fp R m' : ℝ) : ℂ) •
            (1 : FockOp (OrbitalSite L₁ L₂)))
        else 0 := by
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single m']
    · have hcar := createOp_mul_annihilateOp_add_swap m' m' σ' σ
      simp only [Prod.mk.injEq, true_and] at hcar
      by_cases hσ : σ' = σ
      · subst hσ
        simp only [↓reduceIte] at hcar ⊢
        calc
          (dualWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m' : ℂ) •
              (annihilateOp m' σ' * createOp m' σ')) +
            (orthProjKernel t_f t_fp m m' : ℂ) • ((dualWavefn t_f t_fp R m' : ℂ) •
              (createOp m' σ' * annihilateOp m' σ'))
              = ((orthProjKernel t_f t_fp m m' * dualWavefn t_f t_fp R m' : ℝ) : ℂ) •
                  (createOp m' σ' * annihilateOp m' σ' + annihilateOp m' σ' * createOp m' σ') := by
                push_cast; module
          _ = ((orthProjKernel t_f t_fp m m' * dualWavefn t_f t_fp R m' : ℝ) : ℂ) • 1 := by
                rw [hcar]
      · simp only [hσ, ↓reduceIte] at hcar ⊢
        calc
          (dualWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m' : ℂ) •
              (annihilateOp m' σ * createOp m' σ')) +
            (orthProjKernel t_f t_fp m m' : ℂ) • ((dualWavefn t_f t_fp R m' : ℂ) •
              (createOp m' σ' * annihilateOp m' σ))
              = ((orthProjKernel t_f t_fp m m' * dualWavefn t_f t_fp R m' : ℝ) : ℂ) •
                  (createOp m' σ' * annihilateOp m' σ + annihilateOp m' σ * createOp m' σ') := by
                push_cast; module
          _ = 0 := by rw [hcar, smul_zero]
    · intro m'' _ hne
      have hcar := createOp_mul_annihilateOp_add_swap m' m'' σ' σ
      simp only [Prod.mk.injEq, hne.symm, false_and, ↓reduceIte] at hcar
      calc
        (dualWavefn t_f t_fp R m' : ℂ) • ((orthProjKernel t_f t_fp m m'' : ℂ) •
            (annihilateOp m'' σ * createOp m' σ')) +
          (orthProjKernel t_f t_fp m m'' : ℂ) • ((dualWavefn t_f t_fp R m' : ℂ) •
            (createOp m' σ' * annihilateOp m'' σ))
            = ((dualWavefn t_f t_fp R m' * orthProjKernel t_f t_fp m m'' : ℝ) : ℂ) •
                (createOp m' σ' * annihilateOp m'' σ + annihilateOp m'' σ * createOp m' σ') := by
              push_cast; module
        _ = 0 := by rw [hcar, smul_zero]
    · intro hm'; exact absurd (Finset.mem_univ m') hm'
  rw [hsum]
  by_cases hσ : σ' = σ
  · subst hσ
    simp only [↓reduceIte, ← Finset.sum_smul, ← ofReal_sum, hk, ofReal_zero, zero_smul]
  · simp [hσ]

private lemma connectedComponent_induce_univ_subsingleton (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (c₁ c₂ : ((overlapGraph L₁ L₂).induce
      ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))).ConnectedComponent) :
    c₁ = c₂ := by
  obtain ⟨⟨R₁, h₁⟩, rfl⟩ := c₁.exists_rep
  obtain ⟨⟨R₂, h₂⟩, rfl⟩ := c₂.exists_rep
  obtain ⟨p⟩ := (overlapGraph_connected hL₁ hL₂).preconnected R₁ R₂
  have hind : ∀ {x y : FCell L₁ L₂}, (overlapGraph L₁ L₂).Walk x y →
      ∀ (hx : x ∈ ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂)))
        (hy : y ∈ ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))),
        ((overlapGraph L₁ L₂).induce
          ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))).connectedComponentMk
          ⟨x, hx⟩ =
        ((overlapGraph L₁ L₂).induce
          ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))).connectedComponentMk
          ⟨y, hy⟩ := by
    intro x y q
    induction q with
    | nil => intro _ _; rfl
    | @cons a b c hadj _ ih =>
      intro ha hc
      have hb : b ∈ ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂)) :=
        Finset.mem_univ b
      have hadj' : ((overlapGraph L₁ L₂).induce
          ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))).Adj
          ⟨a, ha⟩ ⟨b, hb⟩ := hadj
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj').trans
        (ih hb hc)
  exact hind p h₁ h₂

/-- At full flat-band occupation `A = Finset.univ` (`2 ≤ L₁`, `2 ≤ L₂`), `clusterComponents A`
consists of a single spanning connected component. -/
theorem clusterComponents_univ_card (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    (clusterComponents (Finset.univ : Finset (FCell L₁ L₂))).card = 1 := by
  let c₀ := ((overlapGraph L₁ L₂).induce
    ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))).connectedComponentMk
    ⟨(0, 0), Finset.mem_univ _⟩
  exact Finset.card_eq_one.mpr ⟨c₀, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_clusterComponents _ c₀, fun c _ ↦
      connectedComponent_induce_univ_subsingleton hL₁ hL₂ c c₀⟩⟩

/-- When `A.card = |Λ_f|` on a `2 ≤ L₁, L₂` torus, every `phClusterBasisState t_f t_fp A r` has
saturated total spin `|Λ_f| / 2`. -/
theorem totalSpinSq_phClusterBasisState_of_card_eq (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (t_f t_fp : ℝ) {A : Finset (FCell L₁ L₂)} (hA : A.card = Fintype.card (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    totalSpinSq (OrbitalSite L₁ L₂) (phClusterBasisState t_f t_fp A r) =
      (((Fintype.card (FCell L₁ L₂) : ℝ) / 2 *
        ((Fintype.card (FCell L₁ L₂) : ℝ) / 2 + 1) : ℝ) : ℂ) •
        phClusterBasisState t_f t_fp A r := by
  have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
  subst hAu
  have hsub : ∀ c₁ c₂ : ((overlapGraph L₁ L₂).induce
      ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))).ConnectedComponent, c₁ = c₂ :=
    connectedComponent_induce_univ_subsingleton hL₁ hL₂
  let c₀ := ((overlapGraph L₁ L₂).induce
    ((Finset.univ : Finset (FCell L₁ L₂)) : Set (FCell L₁ L₂))).connectedComponentMk
    ⟨(0, 0), Finset.mem_univ _⟩
  have hsing : clusterComponents (Finset.univ : Finset (FCell L₁ L₂)) = {c₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_clusterComponents _ c₀, fun c _ ↦ hsub c c₀⟩
  have hcell : clusterCellFinset (Finset.univ : Finset (FCell L₁ L₂)) c₀ = Finset.univ := by
    ext R
    simp only [Finset.mem_univ, iff_true]
    exact mem_clusterCellFinset.mpr ⟨Finset.mem_univ R, hsub _ c₀⟩
  rw [totalSpinSq_phClusterBasisState_decomp, hsing, Finset.sum_singleton, Finset.sum_singleton,
    @Finset.erase_singleton _ (Classical.decEq _) c₀,
    Finset.sum_empty, add_zero, clusterSpinSq_phClusterBasisState, hcell, Finset.card_univ]

/-- When `A.card = |Λ_f|` on a `2 ≤ L₁, L₂` torus, every `clusterBasisState t_f t_fp A r` has
saturated total spin `|Λ_f| / 2`. -/
theorem totalSpinSq_clusterBasisState_of_card_eq (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (t_f t_fp : ℝ) {A : Finset (FCell L₁ L₂)} (hA : A.card = Fintype.card (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    totalSpinSq (OrbitalSite L₁ L₂) (clusterBasisState t_f t_fp A r) =
      (((Fintype.card (FCell L₁ L₂) : ℝ) / 2 *
        ((Fintype.card (FCell L₁ L₂) : ℝ) / 2 + 1) : ℝ) : ℂ) •
        clusterBasisState t_f t_fp A r := by
  have heq : phEquiv (OrbitalSite L₁ L₂) (totalSpinSq (OrbitalSite L₁ L₂)
      (phClusterBasisState t_f t_fp A r)) =
      totalSpinSq (OrbitalSite L₁ L₂) (clusterBasisState t_f t_fp A r) := by
    have hconj := LinearMap.congr_fun (phConj_totalSpinSq (M := OrbitalSite L₁ L₂))
      (phEquiv (OrbitalSite L₁ L₂) (phClusterBasisState t_f t_fp A r))
    rw [phConj_apply, LinearEquiv.symm_apply_apply, phEquiv_phClusterBasisState] at hconj
    exact hconj
  rw [← heq, totalSpinSq_phClusterBasisState_of_card_eq hL₁ hL₂ t_f t_fp hA r, map_smul,
    phEquiv_phClusterBasisState]

/-- Below half filling of the highest flat band (`N_e < 4 |Λ_p| + |Λ_f|`), no nonzero
`N_e`-particle state can achieve `totalGroundEnergy`. -/
theorem eq_zero_of_totalHam_ground_lt (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    {U_p U_f J : ℝ} (hUp : 0 < U_p) (hUf : 0 < U_f) (hJ : 0 < J) (μ_p : ℝ) {N_e : ℕ}
    (hlt : N_e < 4 * Fintype.card (PSite L₁ L₂) + Fintype.card (FCell L₁ L₂))
    {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (hnum : totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ)
    (heq : totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
      (totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • ψ) :
    ψ = 0 := by
  let N_h := 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_e
  have hNh_gt : Fintype.card (FCell L₁ L₂) < N_h := by omega
  have h42 : 2 * Fintype.card (OrbitalSite L₁ L₂) =
      4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) := by
    rw [card_orbitalSite]; ring
  have hle : N_e ≤ 2 * Fintype.card (OrbitalSite L₁ L₂) := by omega
  have hph_num : totalNumOp (OrbitalSite L₁ L₂) (phEquiv (OrbitalSite L₁ L₂) ψ) =
      (N_h : ℂ) • phEquiv (OrbitalSite L₁ L₂) ψ := by
    have ht := (totalNumOp_phEquiv_iff (OrbitalSite L₁ L₂) hle ψ).mp hnum
    simpa [N_h, h42] using ht
  have hph_heq : phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J
      (phEquiv (OrbitalSite L₁ L₂) ψ) =
      (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_h : ℂ) •
        phEquiv (OrbitalSite L₁ L₂) ψ := by
    have hp := congrArg (phEquiv (OrbitalSite L₁ L₂)) heq
    rw [show phEquiv (OrbitalSite L₁ L₂) (totalHam t_p t_f t_fp μ_p
        (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ) =
        phConj (totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J)
          (phEquiv (OrbitalSite L₁ L₂) ψ) from by
        rw [phConj_apply, LinearEquiv.symm_apply_apply],
      phConj_totalHam hL₁ hL₂, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      map_smul, totalGroundEnergy_def] at hp
    ext s
    have hs := congrFun hp s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    change _ = (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_h : ℂ) *
      phEquiv (OrbitalSite L₁ L₂) ψ s
    push_cast at hs ⊢; linear_combination hs
  have hzero := eq_zero_of_phHam_ground_lt ht_p ht_f ht_fp htop hUp hUf hJ μ_p hNh_gt hph_num
    hph_heq
  exact (phEquiv (OrbitalSite L₁ L₂)).injective (by simpa using hzero)

/-- Half-filling saturated ferromagnetism for `phHam` at `N_e = |Λ_f|` (`2 ≤ L₁`, `2 ≤ L₂`):
every ground state has saturated total spin `|Λ_f| / 2`. -/
theorem half_filling_ph_ferromagnetism (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    {U_p U_f J : ℝ} (hUp : 0 < U_p) (hUf : 0 < U_f) (hJ : 0 < J) (μ_p : ℝ) :
    (∃ φ : FockSpace (OrbitalSite L₁ L₂), φ ≠ 0 ∧
      totalNumOp (OrbitalSite L₁ L₂) φ = ((Fintype.card (FCell L₁ L₂) : ℕ) : ℂ) • φ ∧
      phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J φ =
        (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂
          (Fintype.card (FCell L₁ L₂)) : ℂ) • φ) ∧
    ∀ {ψ : FockSpace (OrbitalSite L₁ L₂)},
      totalNumOp (OrbitalSite L₁ L₂) ψ = ((Fintype.card (FCell L₁ L₂) : ℕ) : ℂ) • ψ →
      phHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
        (phGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂
          (Fintype.card (FCell L₁ L₂)) : ℂ) • ψ →
      totalSpinSq (OrbitalSite L₁ L₂) ψ =
        (((Fintype.card (FCell L₁ L₂) : ℝ) / 2 *
          ((Fintype.card (FCell L₁ L₂) : ℝ) / 2 + 1) : ℝ) : ℂ) • ψ := by
  have hgs := phHam_groundSpace_iff hL₁ hL₂ ht_p ht_f ht_fp htop hUp hUf hJ μ_p
    (le_refl (Fintype.card (FCell L₁ L₂)))
  refine ⟨hgs.1, fun hnum heig ↦ ?_⟩
  have hmem := (hgs.2 hnum).mp heig
  have hle : phClusterBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp (Fintype.card (FCell L₁ L₂)) ≤
      LinearMap.eqLocus (totalSpinSq (OrbitalSite L₁ L₂))
        ((((Fintype.card (FCell L₁ L₂) : ℝ) / 2 *
          ((Fintype.card (FCell L₁ L₂) : ℝ) / 2 + 1) : ℝ) : ℂ) • LinearMap.id) := by
    rw [phClusterBasisSpan_def, Submodule.span_le]
    rintro φ ⟨A, r, hAcard, _, rfl⟩
    exact totalSpinSq_phClusterBasisState_of_card_eq hL₁ hL₂ t_f t_fp hAcard r
  exact hle hmem

/-- **Half-filling saturated ferromagnetism** (`Section III.B`, line 448): at exact half filling
of the highest-energy flat band `N_e = 4 |Λ_p| + |Λ_f|` on a `2 ≤ L₁, L₂` torus, there exists a
nonzero ground state and every ground state of `totalHam` is fully spin polarized with total spin
`|Λ_f| / 2`. -/
theorem half_filling_ferromagnetism (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_p t_f t_fp : ℝ}
    (ht_p : 0 < t_p) (ht_f : 0 < t_f) (ht_fp : 0 < t_fp) (htop : 3 * t_p * t_f < t_fp ^ 2)
    {U_p U_f J : ℝ} (hUp : 0 < U_p) (hUf : 0 < U_f) (hJ : 0 < J) (μ_p : ℝ) :
    let N_e := 4 * Fintype.card (PSite L₁ L₂) + Fintype.card (FCell L₁ L₂)
    (∃ φ : FockSpace (OrbitalSite L₁ L₂), φ ≠ 0 ∧
      totalNumOp (OrbitalSite L₁ L₂) φ = (N_e : ℂ) • φ ∧
      totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J φ =
        (totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • φ) ∧
    ∀ {ψ : FockSpace (OrbitalSite L₁ L₂)},
      totalNumOp (OrbitalSite L₁ L₂) ψ = (N_e : ℂ) • ψ →
      totalHam t_p t_f t_fp μ_p (muFCritPh t_p t_f t_fp μ_p U_p U_f J) U_p U_f J ψ =
        (totalGroundEnergy t_p t_f t_fp μ_p U_p U_f J L₁ L₂ N_e : ℂ) • ψ →
      totalSpinSq (OrbitalSite L₁ L₂) ψ =
        (((Fintype.card (FCell L₁ L₂) : ℝ) / 2 *
          ((Fintype.card (FCell L₁ L₂) : ℝ) / 2 + 1) : ℝ) : ℂ) • ψ := by
  intro N_e
  have hlo : 4 * Fintype.card (PSite L₁ L₂) + Fintype.card (FCell L₁ L₂) ≤ N_e := le_refl _
  have hhi : N_e ≤ 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) := by omega
  have hgs := totalHam_groundSpace_iff hL₁ hL₂ ht_p ht_f ht_fp htop hUp hUf hJ μ_p hlo hhi
  refine ⟨hgs.1, fun hnum heig ↦ ?_⟩
  have hmem := (hgs.2 hnum).mp heig
  have hsub : 4 * Fintype.card (PSite L₁ L₂) + 2 * Fintype.card (FCell L₁ L₂) - N_e =
      Fintype.card (FCell L₁ L₂) := by omega
  rw [hsub] at hmem
  have hle : clusterBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp (Fintype.card (FCell L₁ L₂)) ≤
      LinearMap.eqLocus (totalSpinSq (OrbitalSite L₁ L₂))
        ((((Fintype.card (FCell L₁ L₂) : ℝ) / 2 *
          ((Fintype.card (FCell L₁ L₂) : ℝ) / 2 + 1) : ℝ) : ℂ) • LinearMap.id) := by
    rw [clusterBasisSpan_def, Submodule.span_le]
    rintro φ ⟨A, r, hAcard, _, rfl⟩
    exact totalSpinSq_clusterBasisState_of_card_eq hL₁ hL₂ t_f t_fp hAcard r
  exact hle hmem

end DualCreateAndHalfFilling

/-! ### Geometric Percolation Weight, `S_A^2`, and `S^2_{max}` (Section III.C, `Eqs. (20)–(21)`) -/

section PercolationAverage

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- Finite set of valid per-cluster spin-lowering multiplicities `{r}` (`0 ≤ r c ≤ |C_c|`)
for a hole configuration `A : Finset (FCell L₁ L₂)`. -/
noncomputable def validSpinConfigs (A : Finset (FCell L₁ L₂)) :
    Finset (((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :=
  @Fintype.piFinset _ (Classical.decEq _) (Fintype.ofFinite _) (fun _ ↦ ℕ)
    fun c ↦ Finset.range ((clusterCellFinset A c).card + 1)

/-- Membership criterion for `validSpinConfigs`. -/
@[simp]
lemma mem_validSpinConfigs (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    r ∈ validSpinConfigs A ↔ ∀ c, r c ≤ (clusterCellFinset A c).card := by
  classical
  unfold validSpinConfigs
  simp [Fintype.mem_piFinset, Finset.mem_range]

/-- Percolation configuration degeneracy weight `W(A) = ∏_{c ∈ C(A)} (|C_c| + 1)`. -/
noncomputable def percolationWeight (A : Finset (FCell L₁ L₂)) : ℕ :=
  ∏ c ∈ clusterComponents A, ((clusterCellFinset A c).card + 1)

omit [NeZero L₁] [NeZero L₂] in
/-- Definitional expansion of `percolationWeight`. -/
lemma percolationWeight_def (A : Finset (FCell L₁ L₂)) :
    percolationWeight A = ∏ c ∈ clusterComponents A, ((clusterCellFinset A c).card + 1) := by
  unfold percolationWeight; rfl

/-- The percolation weight `W(A)` equals the number of spin-multiplet configurations
`(validSpinConfigs A).card = ∑_{\{m_k\}} 1`. -/
theorem percolationWeight_eq_card_validSpinConfigs (A : Finset (FCell L₁ L₂)) :
    percolationWeight A = (validSpinConfigs A).card := by
  classical
  unfold percolationWeight validSpinConfigs
  have huniv : @Finset.univ _ (Fintype.ofFinite _) = clusterComponents A :=
    ((@Finset.eq_univ_iff_forall _ (Fintype.ofFinite _) _).mpr (mem_clusterComponents A)).symm
  rw [@Fintype.card_piFinset _ _ (Classical.decEq _) (Fintype.ofFinite _)]
  simp only [Finset.card_range, huniv]

omit [NeZero L₁] [NeZero L₂] in
/-- Strict positivity of the percolation degeneracy weight `0 < W(A)`. -/
lemma percolationWeight_pos (A : Finset (FCell L₁ L₂)) : 0 < percolationWeight A := by
  rw [percolationWeight_def]
  exact Finset.prod_pos fun c _ ↦ Nat.succ_pos _

/-- Maximum possible spin-squared value `S^2_{max}(N_h) = (N_h / 2) * (N_h / 2 + 1)`. -/
noncomputable def maxSpinSq (N_h : ℕ) : ℝ :=
  ((N_h : ℝ) / 2) * ((N_h : ℝ) / 2 + 1)

/-- Definitional expansion of `maxSpinSq`. -/
lemma maxSpinSq_def (N_h : ℕ) :
    maxSpinSq N_h = ((N_h : ℝ) / 2) * ((N_h : ℝ) / 2 + 1) := by
  unfold maxSpinSq; rfl

/-- Average spin-squared expectation value `S_A^2` over the cluster spin multiplet of `A`
(Section III.C, `Eq. (20)`). -/
noncomputable def percolationSpinAverage (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) : ℝ :=
  (1 / (percolationWeight A : ℝ)) *
    ∑ r ∈ validSpinConfigs A, spinExpectation (clusterBasisState t_f t_fp A r)

/-- Definitional expansion of `percolationSpinAverage`. -/
lemma percolationSpinAverage_def (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) :
    percolationSpinAverage t_f t_fp A = (1 / (percolationWeight A : ℝ)) *
      ∑ r ∈ validSpinConfigs A, spinExpectation (clusterBasisState t_f t_fp A r) := by
  unfold percolationSpinAverage; rfl

private def flipBound (k x : ℕ) : ℕ := if x ≤ k then k - x else x

private lemma flipBound_involutive (k x : ℕ) : flipBound k (flipBound k x) = x := by
  dsimp [flipBound]; split_ifs with h1 h2 <;> omega

private lemma flipBound_le {k x : ℕ} (hx : x ≤ k) : flipBound k x ≤ k := by
  simp [flipBound, hx]

/-- **Geometric Percolation Spin Average (Section III.C, `Eqs. (20)–(21)`)**: for any hole set
`A ⊂ Λ_f` and `t_fp ≠ 0`, averaging `spinExpectation (clusterBasisState t_f t_fp A r)` over the
`W(A)` spin-multiplet states yields `S_A^2 = ∑_{c ∈ C(A)} (|C_c| / 2) * (|C_c| / 2 + 1)`. -/
theorem percolationSpinAverage_eq {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) (A : Finset (FCell L₁ L₂)) :
    percolationSpinAverage t_f t_fp A =
      ∑ c ∈ clusterComponents A,
        (((clusterCellFinset A c).card : ℝ) / 2) *
          (((clusterCellFinset A c).card : ℝ) / 2 + 1) := by
  classical
  have hsum : (∑ r ∈ validSpinConfigs A, spinExpectation (clusterBasisState t_f t_fp A r)) =
      ∑ r ∈ validSpinConfigs A,
        ((∑ c ∈ clusterComponents A,
          (((clusterCellFinset A c).card : ℝ) / 2) *
            (((clusterCellFinset A c).card : ℝ) / 2 + 1)) +
        ∑ c₁ ∈ clusterComponents A,
          ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
            (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
              (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ))) :=
    Finset.sum_congr rfl fun r hr ↦
      spinExpectation_clusterBasisState ht_fp A ((mem_validSpinConfigs A r).mp hr)
  have hcross_zero : ∀ c₁ ∈ clusterComponents A,
      ∀ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
        (∑ r ∈ validSpinConfigs A,
          (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
            (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ))) = 0 := by
    intro c₁ _ c₂ hc₂
    have hne : c₁ ≠ c₂ := (@Finset.ne_of_mem_erase _ (Classical.decEq _) _ _ _ hc₂).symm
    let k₁ := (clusterCellFinset A c₁).card
    let e : (((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) ≃
        (((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :=
      { toFun := fun r ↦ Function.update r c₁ (flipBound k₁ (r c₁))
        invFun := fun r ↦ Function.update r c₁ (flipBound k₁ (r c₁))
        left_inv := fun r ↦ by
          ext c; by_cases hc : c = c₁
          · subst hc; simp [flipBound_involutive]
          · simp [hc]
        right_inv := fun r ↦ by
          ext c; by_cases hc : c = c₁
          · subst hc; simp [flipBound_involutive]
          · simp [hc] }
    have heq : (∑ r ∈ validSpinConfigs A,
        (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
          (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ))) =
        ∑ r ∈ validSpinConfigs A,
          -((((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
            (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ))) := by
      refine Finset.sum_equiv e (fun r ↦ ?_) (fun r hr ↦ ?_)
      · simp only [mem_validSpinConfigs, e, Equiv.coe_fn_mk]
        constructor
        · intro h c
          by_cases hc : c = c₁
          · subst hc; simp only [Function.update_self]; exact flipBound_le (h c)
          · simpa [Function.update_of_ne hc] using h c
        · intro h c
          by_cases hc : c = c₁
          · subst hc; have hc' := h c; simp only [Function.update_self] at hc'
            dsimp only [k₁] at hc' ⊢
            simpa [flipBound_involutive] using flipBound_le hc'
          · simpa [Function.update_of_ne hc] using h c
      · have hr1 : r c₁ ≤ k₁ := (mem_validSpinConfigs A r).mp hr c₁
        have he1 : e r c₁ = k₁ - r c₁ := by
          dsimp only [e]; simp [flipBound, hr1]
        have he2 : e r c₂ = r c₂ := by
          dsimp only [e]; exact Function.update_of_ne hne.symm _ _
        rw [he1, he2, Nat.cast_sub hr1]
        dsimp only [k₁]; ring
    rw [Finset.sum_neg_distrib] at heq
    linarith
  have hcross : (∑ r ∈ validSpinConfigs A,
      ∑ c₁ ∈ clusterComponents A,
        ∑ c₂ ∈ @Finset.erase _ (Classical.decEq _) (clusterComponents A) c₁,
          (((clusterCellFinset A c₁).card : ℝ) / 2 - (r c₁ : ℝ)) *
            (((clusterCellFinset A c₂).card : ℝ) / 2 - (r c₂ : ℝ))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c₁ hc₁ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c₂ hc₂ ↦ hcross_zero c₁ hc₁ c₂ hc₂
  rw [percolationSpinAverage_def, hsum, Finset.sum_add_distrib, hcross, add_zero, Finset.sum_const,
    ← percolationWeight_eq_card_validSpinConfigs, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel
      (Nat.cast_ne_zero.mpr (percolationWeight_pos A).ne'), one_mul]

/-- The geometric percolation spin average satisfies `S_A^2 ≤ S^2_{max}(|A|)`. -/
theorem percolationSpinAverage_le_maxSpinSq {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂)) :
    percolationSpinAverage t_f t_fp A ≤ maxSpinSq A.card := by
  classical
  rw [percolationSpinAverage_eq ht_fp A, maxSpinSq_def]
  let s := clusterComponents A
  let k := fun c ↦ ((clusterCellFinset A c).card : ℝ)
  have hsum_k : ∑ c ∈ s, k c = (A.card : ℝ) := by
    dsimp only [s, k]
    exact_mod_cast sum_card_clusterCellFinset A
  have hdiff : maxSpinSq A.card - ∑ c ∈ s, (k c / 2) * (k c / 2 + 1) =
      (1 / 4 : ℝ) * ∑ c₁ ∈ s, ∑ c₂ ∈ s.erase c₁, k c₁ * k c₂ := by
    have hsq : (A.card : ℝ) ^ 2 =
        (∑ c ∈ s, k c ^ 2) + ∑ c₁ ∈ s, ∑ c₂ ∈ s.erase c₁, k c₁ * k c₂ := by
      rw [← hsum_k, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun c₂ ↦ k c₁ * k c₂) hc₁, sq]
    have hs_eq : (∑ c ∈ s, (k c / 2) * (k c / 2 + 1)) =
        (1 / 4 : ℝ) * (∑ c ∈ s, k c ^ 2) + (1 / 2 : ℝ) * (∑ c ∈ s, k c) := by
      simp_rw [show ∀ c, (k c / 2) * (k c / 2 + 1) = (1 / 4 : ℝ) * k c ^ 2 + (1 / 2 : ℝ) * k c
        from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [maxSpinSq_def, hs_eq, hsum_k, show ((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) =
      (1 / 4 : ℝ) * (A.card : ℝ) ^ 2 + (1 / 2 : ℝ) * (A.card : ℝ) from by ring, hsq]
    ring
  have hnn : 0 ≤ (1 / 4 : ℝ) * ∑ c₁ ∈ s, ∑ c₂ ∈ s.erase c₁, k c₁ * k c₂ :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [maxSpinSq_def] at hdiff
  dsimp only [s, k] at hdiff hnn
  linarith

/-- Equality `S_A^2 = S^2_{max}(|A|)` holds if and only if `A` has at most one connected cluster
(Section III.C, line 477). -/
theorem percolationSpinAverage_eq_maxSpinSq_iff {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂)) :
    percolationSpinAverage t_f t_fp A = maxSpinSq A.card ↔ (clusterComponents A).card ≤ 1 := by
  classical
  rw [percolationSpinAverage_eq ht_fp A]
  let s := clusterComponents A
  let k := fun c ↦ ((clusterCellFinset A c).card : ℝ)
  have hsum_k : ∑ c ∈ s, k c = (A.card : ℝ) := by
    dsimp only [s, k]
    exact_mod_cast sum_card_clusterCellFinset A
  have hk_pos : ∀ c, 0 < k c := fun c ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr (clusterCellFinset_nonempty A c))
  have hdiff : maxSpinSq A.card - ∑ c ∈ s, (k c / 2) * (k c / 2 + 1) =
      (1 / 4 : ℝ) * ∑ c₁ ∈ s, ∑ c₂ ∈ s.erase c₁, k c₁ * k c₂ := by
    have hsq : (A.card : ℝ) ^ 2 =
        (∑ c ∈ s, k c ^ 2) + ∑ c₁ ∈ s, ∑ c₂ ∈ s.erase c₁, k c₁ * k c₂ := by
      rw [← hsum_k, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun c₂ ↦ k c₁ * k c₂) hc₁, sq]
    have hs_eq : (∑ c ∈ s, (k c / 2) * (k c / 2 + 1)) =
        (1 / 4 : ℝ) * (∑ c ∈ s, k c ^ 2) + (1 / 2 : ℝ) * (∑ c ∈ s, k c) := by
      simp_rw [show ∀ c, (k c / 2) * (k c / 2 + 1) = (1 / 4 : ℝ) * k c ^ 2 + (1 / 2 : ℝ) * k c
        from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [maxSpinSq_def, hs_eq, hsum_k, show ((A.card : ℝ) / 2) * ((A.card : ℝ) / 2 + 1) =
      (1 / 4 : ℝ) * (A.card : ℝ) ^ 2 + (1 / 2 : ℝ) * (A.card : ℝ) from by ring, hsq]
    ring
  constructor
  · intro heq
    have hz : (∑ c₁ ∈ s, ∑ c₂ ∈ s.erase c₁, k c₁ * k c₂) = 0 := by
      dsimp only [s, k] at hdiff
      have : maxSpinSq A.card - ∑ c ∈ clusterComponents A,
          (((clusterCellFinset A c).card : ℝ) / 2) *
            (((clusterCellFinset A c).card : ℝ) / 2 + 1) = 0 := by linarith
      dsimp only [s, k]
      linarith
    refine Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hab ↦ ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hz a ha
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c₂ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h1 b
        (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩)
    exact (mul_pos (hk_pos a) (hk_pos b)).ne' h2
  · intro hcard
    have hz : (∑ c₁ ∈ s, ∑ c₂ ∈ s.erase c₁, k c₁ * k c₂) = 0 :=
      Finset.sum_eq_zero fun c₁ hc₁ ↦ by
        have hemp : s.erase c₁ = ∅ := Finset.card_eq_zero.mp (by
          dsimp only [s] at hc₁ ⊢
          rw [Finset.card_erase_of_mem hc₁]; omega)
        simp [hemp]
    dsimp only [s, k] at hdiff hz
    linarith

end PercolationAverage

end

end Papers.arxiv_2011_10554
