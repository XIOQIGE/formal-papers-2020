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

public import Papers.arxiv_2011_10554.ClusterExpansion
import all Papers.arxiv_2011_10554.FockAlgebra
import all Papers.arxiv_2011_10554.LatticeModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero Interaction Energy and Positive Semidefiniteness of Hubbard and Hund Couplings

Formalizes the interaction-energy bounds and cluster zero-energy verification (Section III.B,
`Theorem 1` and `Eqs. (16)–(19)`) for `arXiv:2011.10554v4`:

* Vanishing of the normal-ordered Hubbard interaction `hubbardNormalHam` and Hund's coupling
  `hundHam` on every cluster basis state `phClusterBasisState t_f t_fp A r`.
* Positive semidefiniteness of `hubbardNormalHam` (`0 ≤ U_p, 0 ≤ U_f`) and `hundHam` (`0 ≤ J`),
  and exact kernel characterization for `0 < U_p, 0 < U_f, 0 < J`.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (`Theorem 1`, `Eqs. (16)–(19)`,
  lines 335–355, 388–444), formalized under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

public section

section ZeroInteractionEnergy

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private lemma commute_noncommProd_left {M ι : Type*} (s : Finset ι) (f : ι → FockOp M)
    (hf : (s : Set ι).Pairwise (Function.onFun Commute f)) (b : FockOp M)
    (hb : ∀ i ∈ s, Commute (f i) b) :
    Commute (s.noncommProd f hf) b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    exact (hb a (Finset.mem_insert_self a s)).mul_left
      (ih (hf.mono (Finset.subset_insert a s)) fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))

private lemma annihilateOp_down_prodSpinState_up (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (m : OrbitalSite L₁ L₂) :
    annihilateOp m .down (fmSeedState t_f t_fp A) = 0 := by
  rw [fmSeedState_def, prodSpinState_def, prodSpinCreate_def]
  induction (A.sort fCellLE) with
  | nil =>
    simp only [List.foldr_nil, one_apply_eq_self]
    convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m .down
  | cons R xs ih =>
    rw [List.foldr_cons, mul_apply_eq_comp]
    have hcar : annihilateOp m .down * localizedCreate t_f t_fp R .up =
        -(localizedCreate t_f t_fp R .up * annihilateOp m .down) := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [localizedCreate_def, Finset.mul_sum, Finset.sum_mul]
      simp_rw [mul_smul_comm, smul_mul_assoc]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      have h0 := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m' m .up .down
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h0
      rw [← smul_add, add_comm, h0, smul_zero]
    rw [← mul_apply_eq_comp, hcar, LinearMap.neg_apply, mul_apply_eq_comp, ih, map_zero, neg_zero]

private lemma annihilateOp_pSite_of_not_mem_support (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : PSite L₁ L₂) (o : POrbital) (σ : Spin) (hnot : .pSite r o ∉ clusterSupport t_f t_fp A)
    (τ : A → Spin) :
    annihilateOp (.pSite r o) σ (prodSpinState t_f t_fp A (extendSpin τ)) = 0 := by
  have hw : ∀ R ∈ A, localizedWavefn t_f t_fp R (.pSite r o) = 0 := fun R hR ↦ by
    by_contra hne; exact hnot (mem_clusterSupport.mpr ⟨R, hR, hne⟩)
  rw [prodSpinState_def, prodSpinCreate_def]
  have hind : ∀ l : List (FCell L₁ L₂), (∀ R ∈ l, R ∈ A) →
      annihilateOp (.pSite r o) σ
        ((l.foldr (fun R acc ↦ localizedCreate t_f t_fp R (extendSpin τ R) * acc) 1)
          vacuumState) = 0 := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.foldr_nil, one_apply_eq_self]
      convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) (.pSite r o) σ
    | cons R xs ih =>
      rw [List.foldr_cons, mul_apply_eq_comp]
      have hcar : annihilateOp (.pSite r o) σ * localizedCreate t_f t_fp R (extendSpin τ R) =
          -(localizedCreate t_f t_fp R (extendSpin τ R) * annihilateOp (.pSite r o) σ) := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [localizedCreate_def, Finset.mul_sum, Finset.sum_mul]
        simp_rw [mul_smul_comm, smul_mul_assoc]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        rw [← smul_add, add_comm, createOp_mul_annihilateOp_add_swap]
        split_ifs with h
        · rw [(Prod.mk.injEq .. |>.mp h).1, hw R (hl R List.mem_cons_self), ofReal_zero,
            zero_smul]
        · simp
      rw [← mul_apply_eq_comp, hcar, LinearMap.neg_apply, mul_apply_eq_comp,
        ih (fun Q hQ ↦ hl Q (List.mem_cons_of_mem R hQ)), map_zero, neg_zero]
  exact hind (A.sort fCellLE) fun R hR ↦ (Finset.mem_sort fCellLE).mp hR

private lemma commute_siteSpinMinus_annihilate_pair (m m' : OrbitalSite L₁ L₂) :
    Commute (createOp m .down * annihilateOp m .up : FockOp (OrbitalSite L₁ L₂))
      (annihilateOp m' .up * annihilateOp m' .down) := by
  dsimp [Commute, SemiconjBy]
  by_cases hmm : m = m'
  · subst hmm
    have haa : (annihilateOp m .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m .down =
        -(annihilateOp m .down * annihilateOp m .up) :=
      eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m m .up .down)
    have had : (annihilateOp m .down : FockOp (OrbitalSite L₁ L₂)) * createOp m .down =
        1 - createOp m .down * annihilateOp m .down := by
      have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m m .down .down
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h
    have hac : (annihilateOp m .up : FockOp (OrbitalSite L₁ L₂)) * createOp m .down =
        -(createOp m .down * annihilateOp m .up) := by
      have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m m .down .up
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have hsq : (annihilateOp m .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m .up = 0 :=
      annihilateOp_mul_self m .up
    have hL : (createOp m .down * annihilateOp m .up) *
        (annihilateOp m .up * annihilateOp m .down) = 0 := by
      rw [mul_assoc (createOp m .down), ← mul_assoc (annihilateOp m .up), hsq, zero_mul, mul_zero]
    have hR : (annihilateOp m .up * annihilateOp m .down) *
        (createOp m .down * annihilateOp m .up) = 0 := by
      rw [mul_assoc (annihilateOp m .up), ← mul_assoc (annihilateOp m .down) (createOp m .down),
        had]
      calc annihilateOp m .up * ((1 - createOp m .down * annihilateOp m .down) *
            annihilateOp m .up)
          = annihilateOp m .up * annihilateOp m .up -
              (annihilateOp m .up * createOp m .down) *
                (annihilateOp m .down * annihilateOp m .up) := by noncomm_ring
        _ = 0 - -(createOp m .down * annihilateOp m .up) *
              -(annihilateOp m .up * annihilateOp m .down) := by
            rw [hsq, hac, haa]; simp only [neg_neg]
        _ = -(createOp m .down * (annihilateOp m .up * annihilateOp m .up) *
              annihilateOp m .down) := by noncomm_ring
        _ = 0 := by rw [hsq, mul_zero, zero_mul, neg_zero]
    rw [hL, hR]
  · have hca1 : (annihilateOp m .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m' .up =
        -(annihilateOp m' .up * annihilateOp m .up) :=
      eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m m' .up .up)
    have hca2 : (annihilateOp m .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m' .down =
        -(annihilateOp m' .down * annihilateOp m .up) :=
      eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m m' .up .down)
    have hcc1 : (createOp m .down : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m' .up =
        -(annihilateOp m' .up * createOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m m' .down .up
      simp only [Prod.mk.injEq, hmm, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have hcc2 : (createOp m .down : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m' .down =
        -(annihilateOp m' .down * createOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m m' .down .down
      simp only [Prod.mk.injEq, hmm, false_and, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    calc (createOp m .down * annihilateOp m .up) * (annihilateOp m' .up * annihilateOp m' .down)
        = createOp m .down * (annihilateOp m .up * annihilateOp m' .up) *
            annihilateOp m' .down := by
          simp only [mul_assoc]
      _ = -(createOp m .down * annihilateOp m' .up *
            (annihilateOp m .up * annihilateOp m' .down)) := by
          rw [hca1]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(annihilateOp m' .up * (createOp m .down * annihilateOp m' .down) *
            annihilateOp m .up) := by
          rw [hca2, hcc1]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = (annihilateOp m' .up * annihilateOp m' .down) *
            (createOp m .down * annihilateOp m .up) := by
          rw [hcc2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

/-- Every `phClusterBasisState` has zero intra-orbital Hubbard interaction energy. -/
theorem hubbardNormalHam_phClusterBasisState (U_p U_f : ℝ) (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    hubbardNormalHam U_p U_f (phClusterBasisState t_f t_fp A r) = 0 := by
  have hann : ∀ m : OrbitalSite L₁ L₂,
      (annihilateOp m .up * annihilateOp m .down) (phClusterBasisState t_f t_fp A r) = 0 := by
    intro m
    rw [phClusterBasisState_def]
    have hcomm := commute_noncommProd_left (clusterComponents A)
      (fun c ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c)
      (fun _ _ _ _ _ ↦ (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _)
      (annihilateOp m .up * annihilateOp m .down) fun c _ ↦ Commute.pow_left (by
        rw [clusterSpinMinus_def]
        exact Commute.sum_left _ _ _ fun m' _ ↦ commute_siteSpinMinus_annihilate_pair m' m) _
    rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp]
    have h0 : (annihilateOp m .up * annihilateOp m .down) (fmSeedState t_f t_fp A) = 0 := by
      rw [mul_apply_eq_comp, annihilateOp_down_prodSpinState_up, map_zero]
    rw [h0, map_zero]
  rw [hubbardNormalHam_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]
  have hp : ∀ r' : PSite L₁ L₂, ∀ o : POrbital,
      (pNumOp r' o .up * pNumOp r' o .down) (phClusterBasisState t_f t_fp A r) = 0 := fun r' o ↦ by
    rw [pNumOp_def, pNumOp_def]
    exact (hubbardPairOp_apply_eq_zero_iff (OrbitalSite.pSite r' o) _).mpr
      (by simpa [mul_apply_eq_comp] using hann (.pSite r' o))
  have hf : ∀ R : FCell L₁ L₂,
      (fNumOp R .up * fNumOp R .down) (phClusterBasisState t_f t_fp A r) = 0 := fun R ↦ by
    rw [fNumOp_def, fNumOp_def]
    exact (hubbardPairOp_apply_eq_zero_iff (OrbitalSite.fSite R) _).mpr
      (by simpa [mul_apply_eq_comp] using hann (.fSite R))
  simp [LinearMap.sum_apply, hp, hf]

private lemma commute_siteSpinMinus_singletAnnihilate_of_ne
    {m m₁ m₂ : OrbitalSite L₁ L₂} (hm₁ : m ≠ m₁) (hm₂ : m ≠ m₂) :
    Commute (createOp m .down * annihilateOp m .up : FockOp (OrbitalSite L₁ L₂))
      (singletAnnihilate m₁ m₂) := by
  have h1 : ∀ σ₁ σ₂ : Spin,
      Commute (createOp m .down * annihilateOp m .up : FockOp (OrbitalSite L₁ L₂))
        (annihilateOp m₁ σ₁ * annihilateOp m₂ σ₂) := fun σ₁ σ₂ ↦ by
    have hca1 : (annihilateOp m .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m₁ σ₁ =
        -(annihilateOp m₁ σ₁ * annihilateOp m .up) :=
      eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m m₁ .up σ₁)
    have hca2 : (annihilateOp m .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m₂ σ₂ =
        -(annihilateOp m₂ σ₂ * annihilateOp m .up) :=
      eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m m₂ .up σ₂)
    have hcc1 : (createOp m .down : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m₁ σ₁ =
        -(annihilateOp m₁ σ₁ * createOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m m₁ .down σ₁
      simp only [Prod.mk.injEq, hm₁, false_and, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have hcc2 : (createOp m .down : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m₂ σ₂ =
        -(annihilateOp m₂ σ₂ * createOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m m₂ .down σ₂
      simp only [Prod.mk.injEq, hm₂, false_and, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    dsimp [Commute, SemiconjBy]
    calc (createOp m .down * annihilateOp m .up) * (annihilateOp m₁ σ₁ * annihilateOp m₂ σ₂)
        = createOp m .down * (annihilateOp m .up * annihilateOp m₁ σ₁) * annihilateOp m₂ σ₂ := by
          simp only [mul_assoc]
      _ = -(createOp m .down * annihilateOp m₁ σ₁ *
            (annihilateOp m .up * annihilateOp m₂ σ₂)) := by
          rw [hca1]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(annihilateOp m₁ σ₁ * (createOp m .down * annihilateOp m₂ σ₂) *
            annihilateOp m .up) := by
          rw [hca2, hcc1]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = (annihilateOp m₁ σ₁ * annihilateOp m₂ σ₂) * (createOp m .down * annihilateOp m .up) := by
          rw [hcc2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [singletAnnihilate_def]
  exact (h1 .up .down).sub_right (h1 .down .up)

private lemma singletAnnihilate_symm (m₁ m₂ : OrbitalSite L₁ L₂) :
    singletAnnihilate m₂ m₁ = singletAnnihilate m₁ m₂ := by
  rw [singletAnnihilate_def, singletAnnihilate_def,
    eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m₂ m₁ .up .down),
    eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m₂ m₁ .down .up)]
  abel

private lemma siteSpinMinus_comm_singletAnnihilate
    {m₁ m₂ : OrbitalSite L₁ L₂} (hm : m₁ ≠ m₂) :
    (createOp m₁ .down * annihilateOp m₁ .up) * singletAnnihilate m₁ m₂ -
      singletAnnihilate m₁ m₂ * (createOp m₁ .down * annihilateOp m₁ .up) =
    annihilateOp m₁ .up * annihilateOp m₂ .up := by
  have ha12 : ∀ σ₁ σ₂ : Spin,
      (annihilateOp m₁ σ₁ : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m₂ σ₂ =
        -(annihilateOp m₂ σ₂ * annihilateOp m₁ σ₁) := fun σ₁ σ₂ ↦
    eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m₁ m₂ σ₁ σ₂)
  have hca_ne : ∀ σ₁ σ₂ : Spin,
      (annihilateOp m₂ σ₁ : FockOp (OrbitalSite L₁ L₂)) * createOp m₁ σ₂ =
        -(createOp m₁ σ₂ * annihilateOp m₂ σ₁) := fun σ₁ σ₂ ↦ by
    have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m₁ m₂ σ₂ σ₁
    simp only [Prod.mk.injEq, hm, false_and, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  have hca_eq_ne : (annihilateOp m₁ .up : FockOp (OrbitalSite L₁ L₂)) * createOp m₁ .down =
      -(createOp m₁ .down * annihilateOp m₁ .up) := by
    have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m₁ m₁ .down .up
    simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  have hca_self : (annihilateOp m₁ .down : FockOp (OrbitalSite L₁ L₂)) * createOp m₁ .down =
      1 - createOp m₁ .down * annihilateOp m₁ .down := by
    have h := createOp_mul_annihilateOp_add_swap (M := OrbitalSite L₁ L₂) m₁ m₁ .down .down
    simp only [↓reduceIte] at h
    exact eq_sub_of_add_eq' h
  have haa_self : (annihilateOp m₁ .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m₁ .down =
      -(annihilateOp m₁ .down * annihilateOp m₁ .up) :=
    eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m₁ m₁ .up .down)
  have hsq : (annihilateOp m₁ .up : FockOp (OrbitalSite L₁ L₂)) * annihilateOp m₁ .up = 0 :=
    annihilateOp_mul_self m₁ .up
  have hL : (createOp m₁ .down * annihilateOp m₁ .up) * singletAnnihilate m₁ m₂ =
      createOp m₁ .down * annihilateOp m₁ .down * annihilateOp m₁ .up * annihilateOp m₂ .up := by
    rw [singletAnnihilate_def, mul_sub]
    have hA : (createOp m₁ .down * annihilateOp m₁ .up) *
        (annihilateOp m₁ .up * annihilateOp m₂ .down) = 0 := by
      rw [mul_assoc (createOp m₁ .down), ← mul_assoc (annihilateOp m₁ .up), hsq, zero_mul,
        mul_zero]
    have hB : (createOp m₁ .down * annihilateOp m₁ .up) *
        (annihilateOp m₁ .down * annihilateOp m₂ .up) =
        -(createOp m₁ .down * annihilateOp m₁ .down * annihilateOp m₁ .up *
          annihilateOp m₂ .up) := by
      calc (createOp m₁ .down * annihilateOp m₁ .up) *
            (annihilateOp m₁ .down * annihilateOp m₂ .up)
          = createOp m₁ .down * (annihilateOp m₁ .up * annihilateOp m₁ .down) *
              annihilateOp m₂ .up := by simp only [mul_assoc]
        _ = -(createOp m₁ .down * annihilateOp m₁ .down * annihilateOp m₁ .up *
              annihilateOp m₂ .up) := by rw [haa_self]; simp only [mul_neg, neg_mul, mul_assoc]
    rw [hA, hB, zero_sub, neg_neg]
  have hR : singletAnnihilate m₁ m₂ * (createOp m₁ .down * annihilateOp m₁ .up) =
      createOp m₁ .down * annihilateOp m₁ .down * annihilateOp m₁ .up * annihilateOp m₂ .up -
        annihilateOp m₁ .up * annihilateOp m₂ .up := by
    rw [singletAnnihilate_def, sub_mul]
    have hA : (annihilateOp m₁ .up * annihilateOp m₂ .down) *
        (createOp m₁ .down * annihilateOp m₁ .up) = 0 := by
      calc (annihilateOp m₁ .up * annihilateOp m₂ .down) *
            (createOp m₁ .down * annihilateOp m₁ .up)
          = annihilateOp m₁ .up * (annihilateOp m₂ .down * createOp m₁ .down) *
              annihilateOp m₁ .up := by simp only [mul_assoc]
        _ = -(annihilateOp m₁ .up * createOp m₁ .down *
              (annihilateOp m₂ .down * annihilateOp m₁ .up)) := by
            rw [hca_ne .down .down]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -(createOp m₁ .down * (annihilateOp m₁ .up * annihilateOp m₁ .up) *
              annihilateOp m₂ .down) := by
            rw [hca_eq_ne, show (annihilateOp m₂ .down : FockOp (OrbitalSite L₁ L₂)) *
              annihilateOp m₁ .up = -(annihilateOp m₁ .up * annihilateOp m₂ .down) from
              eq_neg_of_add_eq_zero_right (annihilateOp_mul_annihilateOp_add_swap m₁ m₂ .up .down)]
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = 0 := by rw [hsq, mul_zero, zero_mul, neg_zero]
    have hB : (annihilateOp m₁ .down * annihilateOp m₂ .up) *
        (createOp m₁ .down * annihilateOp m₁ .up) =
        annihilateOp m₁ .up * annihilateOp m₂ .up -
          createOp m₁ .down * annihilateOp m₁ .down * annihilateOp m₁ .up *
            annihilateOp m₂ .up := by
      calc (annihilateOp m₁ .down * annihilateOp m₂ .up) *
            (createOp m₁ .down * annihilateOp m₁ .up)
          = annihilateOp m₁ .down * (annihilateOp m₂ .up * createOp m₁ .down) *
              annihilateOp m₁ .up := by simp only [mul_assoc]
        _ = -((annihilateOp m₁ .down * createOp m₁ .down) *
              (annihilateOp m₂ .up * annihilateOp m₁ .up)) := by
            rw [hca_ne .up .down]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -((1 - createOp m₁ .down * annihilateOp m₁ .down) *
              (-(annihilateOp m₁ .up * annihilateOp m₂ .up))) := by
            rw [hca_self, eq_neg_of_add_eq_zero_right
              (annihilateOp_mul_annihilateOp_add_swap m₁ m₂ .up .up)]
        _ = (1 - createOp m₁ .down * annihilateOp m₁ .down) *
              (annihilateOp m₁ .up * annihilateOp m₂ .up) := by
            simp only [mul_neg, neg_neg]
        _ = annihilateOp m₁ .up * annihilateOp m₂ .up -
              createOp m₁ .down * annihilateOp m₁ .down * annihilateOp m₁ .up *
                annihilateOp m₂ .up := by noncomm_ring
    rw [hA, hB, zero_sub, neg_sub]
  rw [hL, hR]; abel

private lemma commute_pairSpinMinus_singletAnnihilate
    {m₁ m₂ : OrbitalSite L₁ L₂} (hm : m₁ ≠ m₂) :
    Commute (createOp m₁ .down * annihilateOp m₁ .up + createOp m₂ .down * annihilateOp m₂ .up :
        FockOp (OrbitalSite L₁ L₂))
      (singletAnnihilate m₁ m₂) := by
  refine sub_eq_zero.mp ?_
  rw [add_mul, mul_add, add_sub_add_comm, siteSpinMinus_comm_singletAnnihilate hm]
  rw [← singletAnnihilate_symm m₁ m₂, siteSpinMinus_comm_singletAnnihilate hm.symm]
  exact annihilateOp_mul_annihilateOp_add_swap m₁ m₂ .up .up

omit [NeZero L₁] [NeZero L₂] in
private lemma localizedWavefn_pSite_py_ne_zero_of_px
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {t_f t_fp : ℝ} (R : FCell L₁ L₂) (r : PSite L₁ L₂)
    (hpx : localizedWavefn t_f t_fp R (.pSite r .px) ≠ 0) :
    localizedWavefn t_f t_fp R (.pSite r .py) ≠ 0 := by
  have hi : ∃ i : Fin 6, r = hexVertex R i := by
    by_contra hnone; push Not at hnone
    apply hpx
    rw [localizedWavefn_pSite, lowerLoopWavefn_pSite_of_forall_ne R r .px hnone, mul_zero]
  obtain ⟨i, rfl⟩ := hi
  rw [localizedWavefn_hexVertex_px hL₁ hL₂] at hpx
  rw [localizedWavefn_hexVertex_py hL₁ hL₂]
  have ht_f : t_f / normFactor t_f t_fp ≠ 0 := fun h ↦ by
    apply hpx
    have : ((-1 : ℝ) ^ i.val * t_f / normFactor t_f t_fp) = 0 := by
      rw [mul_div_assoc, h, mul_zero]
    rw [this, zero_mul]
  have hy : (uPerpVec i).2 ≠ 0 := by
    fin_cases i <;> dsimp at hpx ⊢
    · rw [uPerpVec_zero] at hpx; simp at hpx
    · rw [uPerpVec_one]; norm_num
    · rw [uPerpVec_two]; norm_num
    · rw [uPerpVec_three] at hpx; simp at hpx
    · rw [uPerpVec_four]; norm_num
    · rw [uPerpVec_five]; norm_num
  refine mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_) hy
  · intro h0; apply ht_f; simp [h0]
  · intro h0; apply ht_f; simp [h0]

/-- Every `phClusterBasisState` has zero Hund's coupling interaction energy (`2 ≤ L₁`, `2 ≤ L₂`). -/
theorem hundHam_phClusterBasisState (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (J t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    hundHam J (phClusterBasisState t_f t_fp A r) = 0 := by
  classical
  have hsing : ∀ r' : PSite L₁ L₂,
      singletAnnihilate (.pSite r' .px) (.pSite r' .py) (phClusterBasisState t_f t_fp A r) = 0 := by
    intro r'
    by_cases hmem : OrbitalSite.pSite r' .px ∈ clusterSupport t_f t_fp A
    · obtain ⟨R, hRA, hpx⟩ := mem_clusterSupport.mp hmem
      have hpy : localizedWavefn t_f t_fp R (.pSite r' .py) ≠ 0 :=
        localizedWavefn_pSite_py_ne_zero_of_px hL₁ hL₂ R r' hpx
      let c₀ := ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk
        ⟨R, hRA⟩
      have hm1 : OrbitalSite.pSite r' .px ∈ clusterSupport t_f t_fp (clusterCellFinset A c₀) :=
        mem_clusterSupport.mpr ⟨R, mem_clusterCellFinset.mpr ⟨hRA, rfl⟩, hpx⟩
      have hm2 : OrbitalSite.pSite r' .py ∈ clusterSupport t_f t_fp (clusterCellFinset A c₀) :=
        mem_clusterSupport.mpr ⟨R, mem_clusterCellFinset.mpr ⟨hRA, rfl⟩, hpy⟩
      have hcomm := commute_noncommProd_left (clusterComponents A)
        (fun c ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c)
        (fun _ _ _ _ _ ↦ (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _)
        (singletAnnihilate (.pSite r' .px) (.pSite r' .py)) fun c _ ↦ Commute.pow_left (by
          by_cases hc : c = c₀
          · subst hc
            have hne12 : (OrbitalSite.pSite r' .px : OrbitalSite L₁ L₂) ≠ .pSite r' .py := by simp
            have hm2' : OrbitalSite.pSite r' .py ∈
                (clusterSupport t_f t_fp (clusterCellFinset A c₀)).erase (.pSite r' .px) :=
              Finset.mem_erase.mpr ⟨hne12.symm, hm2⟩
            rw [clusterSpinMinus_def, ← Finset.insert_erase hm1, Finset.sum_insert
              (Finset.notMem_erase _ _), ← Finset.insert_erase hm2',
              Finset.sum_insert (Finset.notMem_erase _ _), ← add_assoc]
            refine Commute.add_left (commute_pairSpinMinus_singletAnnihilate hne12) ?_
            refine Commute.sum_left _ _ _ fun m hm ↦ ?_
            have h1 := Finset.mem_erase.mp hm
            have h2 := Finset.mem_erase.mp h1.2
            exact commute_siteSpinMinus_singletAnnihilate_of_ne h2.1 h1.1
          · have hdisj := disjoint_clusterSupport t_f t_fp A hc
            have hnot1 : OrbitalSite.pSite r' .px ∉
                clusterSupport t_f t_fp (clusterCellFinset A c) :=
              Finset.disjoint_right.mp hdisj hm1
            have hnot2 : OrbitalSite.pSite r' .py ∉
                clusterSupport t_f t_fp (clusterCellFinset A c) :=
              Finset.disjoint_right.mp hdisj hm2
            rw [clusterSpinMinus_def]
            refine Commute.sum_left _ _ _ fun m hm ↦ ?_
            exact commute_siteSpinMinus_singletAnnihilate_of_ne
              (fun h ↦ hnot1 (h ▸ hm)) (fun h ↦ hnot2 (h ▸ hm))) _
      rw [phClusterBasisState_def, ← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp]
      have h0 : singletAnnihilate (.pSite r' .px) (.pSite r' .py) (fmSeedState t_f t_fp A) = 0 := by
        rw [singletAnnihilate_def, LinearMap.sub_apply, mul_apply_eq_comp,
          annihilateOp_down_prodSpinState_up, map_zero, zero_sub,
          eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap
            (OrbitalSite.pSite r' .px) (OrbitalSite.pSite r' .py) .down .up),
          LinearMap.neg_apply, neg_neg, mul_apply_eq_comp,
          annihilateOp_down_prodSpinState_up, map_zero]
      rw [h0, map_zero]
    · rw [phClusterBasisState_eq_factorial_smul_sum, map_smul, map_sum]
      suffices hzero : ∀ τ ∈ downCountConfigs A r,
          singletAnnihilate (.pSite r' .px) (.pSite r' .py)
            (prodSpinState t_f t_fp A (extendSpin τ)) = 0 by
        simp [Finset.sum_eq_zero hzero]
      intro τ _
      rw [singletAnnihilate_def, LinearMap.sub_apply,
        eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap
          (OrbitalSite.pSite r' .px) (OrbitalSite.pSite r' .py) .up .down),
        eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap
          (OrbitalSite.pSite r' .px) (OrbitalSite.pSite r' .py) .down .up)]
      simp only [LinearMap.neg_apply, mul_apply_eq_comp,
        annihilateOp_pSite_of_not_mem_support t_f t_fp A r' .px _ hmem τ, map_zero, neg_zero,
        sub_self]
  rw [hundHam_eq_sum_singlet, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero fun r' _ ↦ by rw [mul_apply_eq_comp, hsing r', map_zero], smul_zero]

private lemma fockInner_eq {M : Type*} [Fintype M] (φ ψ : FockSpace M) :
    fockInner φ ψ = ∑ s : Finset (M × Spin), conj (φ s) * ψ s := rfl

private lemma fockInner_self_re_eq_zero_iff {M : Type*} [Fintype M] (ψ : FockSpace M) :
    (fockInner ψ ψ).re = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    rw [fockInner_eq, re_sum] at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _).mp h
    ext s
    have hs := hall s (Finset.mem_univ s)
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hs
    exact hs
  · rintro rfl; simp [fockInner_eq]

private lemma fockInner_conj_symm {M : Type*} [Fintype M] (φ ψ : FockSpace M) :
    fockInner φ ψ = conj (fockInner ψ φ) := by
  rw [fockInner_eq, fockInner_eq]
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma fockInner_add_right {M : Type*} [Fintype M] (φ ψ₁ ψ₂ : FockSpace M) :
    fockInner φ (ψ₁ + ψ₂) = fockInner φ ψ₁ + fockInner φ ψ₂ := by
  rw [fockInner_eq, fockInner_eq, fockInner_eq]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma fockInner_smul_right {M : Type*} [Fintype M] (c : ℂ) (φ ψ : FockSpace M) :
    fockInner φ (c • ψ) = c * fockInner φ ψ := by
  rw [fockInner_eq, fockInner_eq]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private lemma fockInner_sum_right {M : Type*} [Fintype M] {ι : Type*} (φ : FockSpace M)
    (s : Finset ι) (f : ι → FockSpace M) :
    fockInner φ (∑ i ∈ s, f i) = ∑ i ∈ s, fockInner φ (f i) := by
  simp_rw [fockInner_eq]
  simp only [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

private lemma fockInner_createOp_right {M : Type*} [Fintype M] [LinearOrder M] (m : M) (σ : Spin)
    (φ ψ : FockSpace M) :
    fockInner φ (createOp m σ ψ) = fockInner (annihilateOp m σ φ) ψ := by
  calc fockInner φ (createOp m σ ψ)
      = conj (fockInner (createOp m σ ψ) φ) := fockInner_conj_symm _ _
    _ = conj (fockInner ψ (annihilateOp m σ φ)) := by rw [fockInner_createOp_left]
    _ = fockInner (annihilateOp m σ φ) ψ := (fockInner_conj_symm _ _).symm

private lemma fockInner_hubbardPairOp_re (m : OrbitalSite L₁ L₂)
    (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    (fockInner ψ ((numOp m .up * numOp m .down) ψ)).re =
      (fockInner (annihilateOp m .down (annihilateOp m .up ψ))
        (annihilateOp m .down (annihilateOp m .up ψ))).re := by
  rw [hubbardPairOp_eq_adjoint_pair, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    fockInner_createOp_right, fockInner_createOp_right]

private lemma fockInner_hubbardNormalHam_re_eq (U_p U_f : ℝ)
    (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    (fockInner ψ (hubbardNormalHam U_p U_f ψ)).re =
      U_p * ∑ r : PSite L₁ L₂, ∑ o : POrbital,
        (fockInner (annihilateOp (.pSite r o) .down (annihilateOp (.pSite r o) .up ψ))
          (annihilateOp (.pSite r o) .down (annihilateOp (.pSite r o) .up ψ))).re +
      U_f * ∑ R : FCell L₁ L₂,
        (fockInner (annihilateOp (.fSite R) .down (annihilateOp (.fSite R) .up ψ))
          (annihilateOp (.fSite R) .down (annihilateOp (.fSite R) .up ψ))).re := by
  rw [hubbardNormalHam_def, LinearMap.add_apply, fockInner_add_right, LinearMap.smul_apply,
    LinearMap.smul_apply, fockInner_smul_right, fockInner_smul_right, LinearMap.sum_apply,
    LinearMap.sum_apply, fockInner_sum_right, fockInner_sum_right]
  simp only [LinearMap.sum_apply, fockInner_sum_right, pNumOp_def, fNumOp_def,
    fockInner_hubbardPairOp_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    re_sum]

/-- Positive semidefiniteness of `hubbardNormalHam U_p U_f` for `0 ≤ U_p`, `0 ≤ U_f`. -/
theorem hubbardNormalHam_re_nonneg {U_p U_f : ℝ} (hUp : 0 ≤ U_p) (hUf : 0 ≤ U_f)
    (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    0 ≤ (fockInner ψ (hubbardNormalHam U_p U_f ψ)).re := by
  rw [fockInner_hubbardNormalHam_re_eq]
  exact add_nonneg
    (mul_nonneg hUp (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      fockInner_self_re_nonneg _))
    (mul_nonneg hUf (Finset.sum_nonneg fun _ _ ↦ fockInner_self_re_nonneg _))

/-- Zero Hubbard interaction energy for `0 < U_p`, `0 < U_f` eliminates all intra-orbital double
occupancies: `c_{m,↑} c_{m,↓} ψ = 0` for every mode `m`. -/
theorem annihilate_up_down_eq_zero_of_hubbardNormalHam_re_eq_zero {U_p U_f : ℝ}
    (hUp : 0 < U_p) (hUf : 0 < U_f) {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (h0 : (fockInner ψ (hubbardNormalHam U_p U_f ψ)).re = 0) (m : OrbitalSite L₁ L₂) :
    annihilateOp m .up (annihilateOp m .down ψ) = 0 := by
  rw [fockInner_hubbardNormalHam_re_eq] at h0
  have hpnn : 0 ≤ U_p * ∑ r : PSite L₁ L₂, ∑ o : POrbital,
      (fockInner (annihilateOp (.pSite r o) .down (annihilateOp (.pSite r o) .up ψ))
        (annihilateOp (.pSite r o) .down (annihilateOp (.pSite r o) .up ψ))).re :=
    mul_nonneg hUp.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      fockInner_self_re_nonneg _)
  have hfnn : 0 ≤ U_f * ∑ R : FCell L₁ L₂,
      (fockInner (annihilateOp (.fSite R) .down (annihilateOp (.fSite R) .up ψ))
        (annihilateOp (.fSite R) .down (annihilateOp (.fSite R) .up ψ))).re :=
    mul_nonneg hUf.le (Finset.sum_nonneg fun _ _ ↦ fockInner_self_re_nonneg _)
  have hp0 : ∑ r : PSite L₁ L₂, ∑ o : POrbital,
      (fockInner (annihilateOp (.pSite r o) .down (annihilateOp (.pSite r o) .up ψ))
        (annihilateOp (.pSite r o) .down (annihilateOp (.pSite r o) .up ψ))).re = 0 :=
    (mul_eq_zero.mp (le_antisymm (by linarith) hpnn)).resolve_left hUp.ne'
  have hf0 : ∑ R : FCell L₁ L₂,
      (fockInner (annihilateOp (.fSite R) .down (annihilateOp (.fSite R) .up ψ))
        (annihilateOp (.fSite R) .down (annihilateOp (.fSite R) .up ψ))).re = 0 :=
    (mul_eq_zero.mp (le_antisymm (by linarith) hfnn)).resolve_left hUf.ne'
  have hdn : annihilateOp m .down (annihilateOp m .up ψ) = 0 := by
    cases m with
    | fSite R =>
      have hR := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ fockInner_self_re_nonneg _).mp
        hf0 R (Finset.mem_univ R)
      exact (fockInner_self_re_eq_zero_iff _).mp hR
    | pSite r o =>
      have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        fockInner_self_re_nonneg _).mp hp0 r (Finset.mem_univ r)
      have ho := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ fockInner_self_re_nonneg _).mp
        hr o (Finset.mem_univ o)
      exact (fockInner_self_re_eq_zero_iff _).mp ho
  have hanti := LinearMap.congr_fun
    (annihilateOp_mul_annihilateOp_add_swap m m .up .down) ψ
  simpa [mul_apply_eq_comp, hdn] using hanti

private lemma fockInner_hundHam_re_eq (J : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    (fockInner ψ (hundHam J ψ)).re = (J / 2) * ∑ r : PSite L₁ L₂,
      (fockInner (singletAnnihilate (.pSite r .px) (.pSite r .py) ψ)
        (singletAnnihilate (.pSite r .px) (.pSite r .py) ψ)).re := by
  rw [hundHam_eq_sum_singlet, LinearMap.smul_apply, fockInner_smul_right, LinearMap.sum_apply,
    fockInner_sum_right]
  have hterm (r : PSite L₁ L₂) :
      fockInner ψ ((singletCreate (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) *
        singletAnnihilate (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py)) ψ) =
      fockInner (singletAnnihilate (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) ψ)
        (singletAnnihilate (OrbitalSite.pSite r .px) (OrbitalSite.pSite r .py) ψ) := by
    rw [mul_apply_eq_comp, fockInner_conj_symm, fockInner_singletCreate_left, ← fockInner_conj_symm]
  simp_rw [hterm]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_sum]

/-- Positive semidefiniteness of `hundHam J` for `0 ≤ J`. -/
theorem hundHam_re_nonneg {J : ℝ} (hJ : 0 ≤ J) (ψ : FockSpace (OrbitalSite L₁ L₂)) :
    0 ≤ (fockInner ψ (hundHam J ψ)).re := by
  rw [fockInner_hundHam_re_eq]
  exact mul_nonneg (div_nonneg hJ (by norm_num))
    (Finset.sum_nonneg fun _ _ ↦ fockInner_self_re_nonneg _)

/-- Zero Hund's coupling energy for `0 < J` annihilates all `p_x`/`p_y` singlets. -/
theorem singletAnnihilate_eq_zero_of_hundHam_re_eq_zero {J : ℝ} (hJ : 0 < J)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (h0 : (fockInner ψ (hundHam J ψ)).re = 0)
    (r : PSite L₁ L₂) :
    singletAnnihilate (.pSite r .px) (.pSite r .py) ψ = 0 := by
  rw [fockInner_hundHam_re_eq] at h0
  have hsum : ∑ r' : PSite L₁ L₂,
      (fockInner (singletAnnihilate (.pSite r' .px) (.pSite r' .py) ψ)
        (singletAnnihilate (.pSite r' .px) (.pSite r' .py) ψ)).re = 0 :=
    (mul_eq_zero.mp h0).resolve_left (half_pos hJ).ne'
  exact (fockInner_self_re_eq_zero_iff _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ fockInner_self_re_nonneg _).mp
      hsum r (Finset.mem_univ r))

end ZeroInteractionEnergy

end

end Papers.arxiv_2011_10554
