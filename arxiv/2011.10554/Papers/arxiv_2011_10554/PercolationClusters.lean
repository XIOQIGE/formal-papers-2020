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

public import Papers.arxiv_2011_10554.ZeroInteractionConds
import all Papers.arxiv_2011_10554.FockAlgebra
import all Papers.arxiv_2011_10554.ZeroInteractionConds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Ring

/-!
# Percolation Cluster Decomposition, Spin-Lowering Operators, and Basis States

Formalizes the connected-cluster decomposition, orbital supports, cluster spin-lowering operators,
and particle-hole cluster basis states of Section III.B (`Eqs. (11)–(12)`) of
`arXiv:2011.10554v4`:

* Connected components `clusterComponents A` and `clusterCellFinset A c` of
  `(overlapGraph L₁ L₂).induce A`, with partition identities and support disjointness
  `disjoint_clusterSupport`.
* Cluster spin-lowering operators `clusterSpinMinus` (`S⁻_C`) and `clusterHoleSpinMinus`
  (`S^{(h)-}_C`), pairwise commutativity, and particle-hole conjugation `phConj_clusterSpinMinus`.
* Ferromagnetic seed states `fmSeedState`, `holeFmSeedState`, cluster basis states
  `phClusterBasisState`, `clusterBasisState`, and particle-hole intertwining
  `phEquiv_phClusterBasisState`.
* Commutators between `clusterSpinMinus` and `localizedCreate`.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (`Eqs. (11)–(12)`, lines 330–355), formalized
  under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

public section

/-! ### Cluster Decomposition, Orbital Supports, and Spin-Lowering Operators -/

section ClusterOperators

variable {L₁ L₂ : ℕ}

/-- Connected component Finset `clusterComponents A` of `(overlapGraph L₁ L₂).induce A`. -/
noncomputable def clusterComponents (A : Finset (FCell L₁ L₂)) :
    Finset ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent :=
  @Finset.image _ _ (Classical.decEq _)
    (fun x : A ↦ ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk x)
    A.attach

/-- Every connected component of `(overlapGraph L₁ L₂).induce A` lies in
`clusterComponents A`. -/
@[simp]
lemma mem_clusterComponents (A : Finset (FCell L₁ L₂))
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    c ∈ clusterComponents A := by
  classical
  obtain ⟨x, rfl⟩ := c.exists_rep
  exact Finset.mem_image.mpr ⟨x, Finset.mem_attach A x, rfl⟩

/-- The finite subset of cells in `A` belonging to connected component `c` of
`(overlapGraph L₁ L₂).induce A`. -/
noncomputable def clusterCellFinset (A : Finset (FCell L₁ L₂))
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    Finset (FCell L₁ L₂) :=
  @Finset.filter _ (fun R ↦ ∃ h : R ∈ A,
    ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk ⟨R, h⟩ = c)
    (Classical.decPred _) A

/-- Membership criterion for `clusterCellFinset`. -/
@[simp]
lemma mem_clusterCellFinset {A : Finset (FCell L₁ L₂)}
    {c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent}
    {R : FCell L₁ L₂} :
    R ∈ clusterCellFinset A c ↔ ∃ h : R ∈ A,
      ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk ⟨R, h⟩ = c := by
  classical
  simp [clusterCellFinset]

lemma clusterCellFinset_subset {A : Finset (FCell L₁ L₂)}
    {c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent} :
    clusterCellFinset A c ⊆ A := fun _ hR ↦ (mem_clusterCellFinset.mp hR).1

lemma clusterCellFinset_nonempty (A : Finset (FCell L₁ L₂))
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    (clusterCellFinset A c).Nonempty := by
  obtain ⟨⟨R, hR⟩, rfl⟩ := c.exists_rep
  exact ⟨R, mem_clusterCellFinset.mpr ⟨hR, rfl⟩⟩

lemma clusterCellFinset_disjoint (A : Finset (FCell L₁ L₂))
    {c₁ c₂ : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent}
    (hne : c₁ ≠ c₂) :
    Disjoint (clusterCellFinset A c₁) (clusterCellFinset A c₂) := by
  rw [Finset.disjoint_left]
  intro R h1 h2
  obtain ⟨_, hc1⟩ := mem_clusterCellFinset.mp h1
  obtain ⟨_, hc2⟩ := mem_clusterCellFinset.mp h2
  exact hne (hc1.symm.trans hc2)

lemma biUnion_clusterCellFinset (A : Finset (FCell L₁ L₂)) :
    (clusterComponents A).biUnion (clusterCellFinset A) = A := by
  ext R
  simp only [Finset.mem_biUnion, mem_clusterComponents, true_and, mem_clusterCellFinset]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨_, h, rfl⟩⟩

lemma sum_card_clusterCellFinset (A : Finset (FCell L₁ L₂)) :
    (∑ c ∈ clusterComponents A, (clusterCellFinset A c).card) = A.card := by
  rw [← Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ clusterCellFinset_disjoint A hne,
    biUnion_clusterCellFinset]

section OrbitalOps

variable [NeZero L₁] [NeZero L₂]

/-- Finite set of lattice-orbital modes where at least one localized flat-band state in `C` is
nonzero. -/
noncomputable def clusterSupport (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    Finset (OrbitalSite L₁ L₂) :=
  Finset.univ.filter fun m ↦ ∃ R ∈ C, localizedWavefn t_f t_fp R m ≠ 0

/-- Membership criterion for `clusterSupport`. -/
@[simp]
lemma mem_clusterSupport {t_f t_fp : ℝ} {C : Finset (FCell L₁ L₂)} {m : OrbitalSite L₁ L₂} :
    m ∈ clusterSupport t_f t_fp C ↔ ∃ R ∈ C, localizedWavefn t_f t_fp R m ≠ 0 := by
  simp [clusterSupport]

/-- Distinct connected components of `(overlapGraph L₁ L₂).induce A` have disjoint orbital
supports `clusterSupport`. -/
theorem disjoint_clusterSupport (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    {c₁ c₂ : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent}
    (hne : c₁ ≠ c₂) :
    Disjoint (clusterSupport t_f t_fp (clusterCellFinset A c₁))
      (clusterSupport t_f t_fp (clusterCellFinset A c₂)) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  obtain ⟨R₁, hR1, hw1⟩ := mem_clusterSupport.mp hm1
  obtain ⟨R₂, hR2, hw2⟩ := mem_clusterSupport.mp hm2
  obtain ⟨hR1A, hc1⟩ := mem_clusterCellFinset.mp hR1
  obtain ⟨hR2A, hc2⟩ := mem_clusterCellFinset.mp hR2
  have hneq : R₁ ≠ R₂ := fun heq ↦ by subst heq; exact hne (hc1.symm.trans hc2)
  cases m with
  | fSite R₀ =>
    simp only [localizedWavefn_fSite, ne_eq, ite_eq_right_iff, not_forall] at hw1 hw2
    exact hneq (hw1.1.symm.trans hw2.1)
  | pSite r o =>
    have hhex : ∀ R : FCell L₁ L₂, localizedWavefn t_f t_fp R (.pSite r o) ≠ 0 →
        ∃ i : Fin 6, hexVertex R i = r := fun R hw ↦ by
      by_contra hnone; push Not at hnone
      apply hw
      rw [localizedWavefn_pSite, lowerLoopWavefn_pSite_of_forall_ne R r o (fun i ↦ (hnone i).symm),
        mul_zero]
    obtain ⟨i, hi⟩ := hhex R₁ hw1
    obtain ⟨j, hj⟩ := hhex R₂ hw2
    have hadj : (overlapGraph L₁ L₂).Adj R₁ R₂ :=
      (exists_hexVertex_eq_iff_overlapGraph_adj hneq).mp ⟨i, j, hi.trans hj.symm⟩
    have hadjA : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).Adj
        ⟨R₁, hR1A⟩ ⟨R₂, hR2A⟩ := hadj
    exact hne (hc1.symm.trans
      ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjA).trans hc2))

/-- Cluster spin-lowering operator `S⁻_C = ∑_{m ∈ clusterSupport C} c†_{m,↓} c_{m,↑}` acting
on electron states. -/
noncomputable def clusterSpinMinus (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m ∈ clusterSupport t_f t_fp C, createOp m .down * annihilateOp m .up

/-- Cluster hole spin-lowering operator `S^{(h)-}_C = ∑_{m ∈ clusterSupport C} c_{m,↓} c†_{m,↑}`
acting on hole states. -/
noncomputable def clusterHoleSpinMinus (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    FockOp (OrbitalSite L₁ L₂) :=
  ∑ m ∈ clusterSupport t_f t_fp C, annihilateOp m .down * createOp m .up

/-- Definitional expansion of `clusterSpinMinus`. -/
lemma clusterSpinMinus_def (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinMinus t_f t_fp C =
      ∑ m ∈ clusterSupport t_f t_fp C, createOp m .down * annihilateOp m .up := by
  unfold clusterSpinMinus; rfl

/-- Definitional expansion of `clusterHoleSpinMinus`. -/
lemma clusterHoleSpinMinus_def (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterHoleSpinMinus t_f t_fp C =
      ∑ m ∈ clusterSupport t_f t_fp C, annihilateOp m .down * createOp m .up := by
  unfold clusterHoleSpinMinus; rfl

private lemma phConj_sum_op {M : Type*} [Fintype M] [LinearOrder M] {ι : Type*}
    (s : Finset ι) (f : ι → FockOp M) :
    phConj (∑ i ∈ s, f i) = ∑ i ∈ s, phConj (f i) := by
  ext ψ s'; simp [phConj_apply]

/-- Particle-hole conjugation maps `clusterSpinMinus` to `clusterHoleSpinMinus`. -/
theorem phConj_clusterSpinMinus (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    phConj (clusterSpinMinus t_f t_fp C) = clusterHoleSpinMinus t_f t_fp C := by
  rw [clusterSpinMinus_def, clusterHoleSpinMinus_def, phConj_sum_op]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [phConj_mul, phConj_createOp, phConj_annihilateOp]

private lemma commute_siteSpinMinus {M : Type*} [Fintype M] [LinearOrder M] (m₁ m₂ : M) :
    Commute (createOp m₁ .down * annihilateOp m₁ .up : FockOp M)
      (createOp m₂ .down * annihilateOp m₂ .up) := by
  by_cases h : m₁ = m₂
  · subst h; exact Commute.refl _
  · have hcc : (createOp m₁ .down : FockOp M) * createOp m₂ .down =
        -(createOp m₂ .down * createOp m₁ .down) :=
      eq_neg_of_add_eq_zero_left (createOp_mul_createOp_add_swap m₁ m₂ .down .down)
    have haa : (annihilateOp m₁ .up : FockOp M) * annihilateOp m₂ .up =
        -(annihilateOp m₂ .up * annihilateOp m₁ .up) :=
      eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m₁ m₂ .up .up)
    have hca1 : (annihilateOp m₁ .up : FockOp M) * createOp m₂ .down =
        -(createOp m₂ .down * annihilateOp m₁ .up) := by
      have h0 := createOp_mul_annihilateOp_add_swap (M := M) m₂ m₁ .down .up
      simp only [Prod.mk.injEq, Ne.symm h, reduceCtorEq, and_false, ↓reduceIte] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hca2 : (createOp m₁ .down : FockOp M) * annihilateOp m₂ .up =
        -(annihilateOp m₂ .up * createOp m₁ .down) := by
      have h0 := createOp_mul_annihilateOp_add_swap (M := M) m₁ m₂ .down .up
      simp only [Prod.mk.injEq, h, reduceCtorEq, and_false, ↓reduceIte] at h0
      exact eq_neg_of_add_eq_zero_left h0
    dsimp [Commute, SemiconjBy]
    calc (createOp m₁ .down * annihilateOp m₁ .up) * (createOp m₂ .down * annihilateOp m₂ .up)
        = createOp m₁ .down * (annihilateOp m₁ .up * createOp m₂ .down) * annihilateOp m₂ .up := by
          simp only [mul_assoc]
      _ = -(createOp m₁ .down * createOp m₂ .down *
            (annihilateOp m₁ .up * annihilateOp m₂ .up)) := by
          rw [hca1]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(createOp m₂ .down * createOp m₁ .down *
            (annihilateOp m₂ .up * annihilateOp m₁ .up)) := by
          rw [hcc, haa, neg_mul, mul_neg, neg_neg]
      _ = createOp m₂ .down * (-(createOp m₁ .down * annihilateOp m₂ .up)) *
            annihilateOp m₁ .up := by
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = (createOp m₂ .down * annihilateOp m₂ .up) *
            (createOp m₁ .down * annihilateOp m₁ .up) := by
          rw [hca2, neg_neg]; simp only [mul_assoc]

/-- Any two cluster spin-lowering operators `clusterSpinMinus` commute. -/
theorem commute_clusterSpinMinus (t_f t_fp : ℝ) (C₁ C₂ : Finset (FCell L₁ L₂)) :
    Commute (clusterSpinMinus t_f t_fp C₁) (clusterSpinMinus t_f t_fp C₂) := by
  rw [clusterSpinMinus_def, clusterSpinMinus_def]
  exact Commute.sum_left _ _ _ fun m₁ _ ↦
    Commute.sum_right _ _ _ fun m₂ _ ↦ commute_siteSpinMinus m₁ m₂

/-- Any two cluster hole spin-lowering operators `clusterHoleSpinMinus` commute. -/
theorem commute_clusterHoleSpinMinus (t_f t_fp : ℝ) (C₁ C₂ : Finset (FCell L₁ L₂)) :
    Commute (clusterHoleSpinMinus t_f t_fp C₁) (clusterHoleSpinMinus t_f t_fp C₂) := by
  rw [← phConj_clusterSpinMinus, ← phConj_clusterSpinMinus]
  dsimp [Commute, SemiconjBy]
  rw [← phConj_mul, ← phConj_mul, (commute_clusterSpinMinus t_f t_fp C₁ C₂).eq]

/-- Fully spin-polarized ferromagnetic seed state `|Φ_{A↑}⟩ = ∏_{R ∈ A} a†_{R, ↑} |0⟩`. -/
noncomputable def fmSeedState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) :
    FockSpace (OrbitalSite L₁ L₂) :=
  prodSpinState t_f t_fp A (fun _ ↦ .up)

/-- Hole ferromagnetic seed state `|Φ^{(h)}_{A↑}⟩ = ∏_{R ∈ A} a_{R, ↑} |F⟩`. -/
noncomputable def holeFmSeedState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) :
    FockSpace (OrbitalSite L₁ L₂) :=
  ((A.sort fCellLE).foldr (fun R acc ↦ localizedAnnihilate t_f t_fp R .up * acc) 1) filledState

/-- Definitional expansion of `fmSeedState`. -/
lemma fmSeedState_def (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) :
    fmSeedState t_f t_fp A = prodSpinState t_f t_fp A (fun _ ↦ .up) := by
  unfold fmSeedState; rfl

/-- Definitional expansion of `holeFmSeedState`. -/
lemma holeFmSeedState_def (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) :
    holeFmSeedState t_f t_fp A =
      ((A.sort fCellLE).foldr (fun R acc ↦ localizedAnnihilate t_f t_fp R .up * acc) 1)
        filledState := by
  unfold holeFmSeedState; rfl

private lemma phEquiv_apply_op {M : Type*} [Fintype M] [LinearOrder M] (A : FockOp M)
    (φ : FockSpace M) :
    phEquiv M (A φ) = phConj A (phEquiv M φ) := by
  rw [phConj_apply, LinearEquiv.symm_apply_apply]

private lemma phEquiv_vacuumState_eq {M : Type*} [Fintype M] [LinearOrder M]
    (instDec : DecidableEq M) :
    phEquiv M (@vacuumState M instDec) = @filledState M _ instDec := by
  ext s
  obtain rfl : instDec = ‹LinearOrder M›.toDecidableEq := Subsingleton.elim _ _
  have hl : phEquiv M (vacuumState : FockSpace M) s =
      phSign sᶜ • (vacuumState : FockSpace M) sᶜ := rfl
  rw [hl, vacuumState_apply, filledState_apply]
  by_cases hs : s = Finset.univ
  · subst hs; simp [phSign]
  · have hsc : sᶜ ≠ ∅ := fun h ↦ hs (Finset.eq_univ_iff_forall.mpr fun x ↦ by
      have hx := congrArg (x ∈ ·) h; simpa using hx)
    simp [hs, hsc]

private lemma phConj_localizedCreate (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    phConj (localizedCreate t_f t_fp R σ) = localizedAnnihilate t_f t_fp R σ := by
  rw [localizedCreate_def, localizedAnnihilate_def, phConj_sum_op]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [phConj_smul, phConj_createOp]

/-- Particle-hole equivalence maps `fmSeedState` to `holeFmSeedState`. -/
theorem phEquiv_fmSeedState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) :
    phEquiv (OrbitalSite L₁ L₂) (fmSeedState t_f t_fp A) = holeFmSeedState t_f t_fp A := by
  rw [fmSeedState_def, prodSpinState_def, prodSpinCreate_def, holeFmSeedState_def,
    phEquiv_apply_op, phEquiv_vacuumState_eq]
  congr 1
  induction (A.sort fCellLE) with
  | nil => simp [phConj_one]
  | cons R l ih => simp only [List.foldr_cons, phConj_mul, phConj_localizedCreate, ih]

/-- Particle-hole cluster basis state `∏_c (S^-_{C_c})^{r(c)} |Φ_{A↑}⟩`. -/
noncomputable def phClusterBasisState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    FockSpace (OrbitalSite L₁ L₂) :=
  ((clusterComponents A).noncommProd
      (fun c ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c)
      (fun _ _ _ _ _ ↦ (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _))
    (fmSeedState t_f t_fp A)

/-- Hole cluster basis state `∏_c (S^{(h)-}_{C_c})^{r(c)} |Φ^{(h)}_{A↑}⟩`. -/
noncomputable def clusterBasisState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    FockSpace (OrbitalSite L₁ L₂) :=
  ((clusterComponents A).noncommProd
      (fun c ↦ clusterHoleSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c)
      (fun _ _ _ _ _ ↦
        (commute_clusterHoleSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _))
    (holeFmSeedState t_f t_fp A)

/-- Definitional expansion of `phClusterBasisState`. -/
lemma phClusterBasisState_def (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    phClusterBasisState t_f t_fp A r =
      ((clusterComponents A).noncommProd
          (fun c ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c)
          (fun _ _ _ _ _ ↦
            (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _))
        (fmSeedState t_f t_fp A) := by
  unfold phClusterBasisState; rfl

/-- Definitional expansion of `clusterBasisState`. -/
lemma clusterBasisState_def (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    clusterBasisState t_f t_fp A r =
      ((clusterComponents A).noncommProd
          (fun c ↦ clusterHoleSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c)
          (fun _ _ _ _ _ ↦
            (commute_clusterHoleSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _))
        (holeFmSeedState t_f t_fp A) := by
  unfold clusterBasisState; rfl

private lemma phConj_pow {M : Type*} [Fintype M] [LinearOrder M] (A : FockOp M) (k : ℕ) :
    phConj (A ^ k) = phConj A ^ k := by
  induction k with
  | zero => simpa using phConj_one (M := M)
  | succ k ih => rw [pow_succ, phConj_mul, ih, pow_succ]

private lemma phConj_commute {M : Type*} [Fintype M] [LinearOrder M] {a b : FockOp M}
    (h : Commute a b) : Commute (phConj a) (phConj b) := by
  dsimp [Commute, SemiconjBy] at h ⊢
  rw [← phConj_mul, ← phConj_mul, h]

private lemma phConj_noncommProd {M : Type*} [Fintype M] [LinearOrder M] {ι : Type*}
    (s : Finset ι) (f : ι → FockOp M) (hf : (s : Set ι).Pairwise (Function.onFun Commute f)) :
    phConj (s.noncommProd f hf) =
      s.noncommProd (fun i ↦ phConj (f i)) (fun _ hi _ hj hij ↦ phConj_commute (hf hi hj hij)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty, phConj_one]
    symm
    exact Finset.noncommProd_empty _ _
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, phConj_mul,
      ih (hf.mono (Finset.subset_insert a s))]
    symm
    exact Finset.noncommProd_insert_of_notMem _ _ _ _ ha

/-- Particle-hole equivalence maps `phClusterBasisState` to `clusterBasisState`. -/
theorem phEquiv_phClusterBasisState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    phEquiv (OrbitalSite L₁ L₂) (phClusterBasisState t_f t_fp A r) =
      clusterBasisState t_f t_fp A r := by
  classical
  let hf₁ : ((clusterComponents A : Set _)).Pairwise (Function.onFun Commute
      fun c ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c) :=
    fun _ _ _ _ _ ↦ (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _
  have heq := phConj_noncommProd (clusterComponents A)
    (fun c ↦ clusterSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c) hf₁
  rw [phClusterBasisState_def, clusterBasisState_def, phEquiv_apply_op, phEquiv_fmSeedState]
  convert congrArg (· (holeFmSeedState t_f t_fp A)) heq using 1
  congr 1
  refine Finset.noncommProd_congr rfl (fun c _ ↦ ?_) _
  rw [phConj_pow, phConj_clusterSpinMinus]

end OrbitalOps

end ClusterOperators

/-! ### Commutators of `clusterSpinMinus` with `localizedCreate` -/

section ClusterCreationComm

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

private lemma siteSpinMinus_comm_createOp (m m' : OrbitalSite L₁ L₂) (σ : Spin) :
    (createOp m .down * annihilateOp m .up) * createOp m' σ -
      createOp m' σ * (createOp m .down * annihilateOp m .up) =
    if m = m' ∧ σ = .up then createOp m .down else 0 := by
  have hd : (createOp m .down * annihilateOp m .up) * createOp m' σ -
      createOp m' σ * (createOp m .down * annihilateOp m .up) =
      createOp m .down * (createOp m' σ * annihilateOp m .up +
        annihilateOp m .up * createOp m' σ) -
      (createOp m .down * createOp m' σ + createOp m' σ * createOp m .down) *
        annihilateOp m .up := by noncomm_ring
  rw [hd, createOp_mul_createOp_add_swap, zero_mul, sub_zero, createOp_mul_annihilateOp_add_swap]
  simp only [Prod.mk.injEq, eq_comm]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp

/-- Commutator `[clusterSpinMinus t_f t_fp C, localizedCreate t_f t_fp R .up] =
localizedCreate t_f t_fp R .down` when `R ∈ C`. -/
theorem clusterSpinMinus_comm_localizedCreate_up_mem (t_f t_fp : ℝ)
    {C : Finset (FCell L₁ L₂)} {R : FCell L₁ L₂} (hR : R ∈ C) :
    clusterSpinMinus t_f t_fp C * localizedCreate t_f t_fp R .up -
        localizedCreate t_f t_fp R .up * clusterSpinMinus t_f t_fp C =
      localizedCreate t_f t_fp R .down := by
  rw [clusterSpinMinus_def, localizedCreate_def, localizedCreate_def,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib,
    ← smul_sub, siteSpinMinus_comm_createOp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  by_cases hm' : m' ∈ clusterSupport t_f t_fp C
  · rw [Finset.sum_eq_single m' (fun m _ hne ↦ by simp [hne]) (fun h ↦ absurd hm' h)]
    simp
  · have hw : localizedWavefn t_f t_fp R m' = 0 := by
      by_contra hne
      exact hm' (mem_clusterSupport.mpr ⟨R, hR, hne⟩)
    simp [hw]

/-- Commutator `[clusterSpinMinus t_f t_fp C, localizedCreate t_f t_fp R .up] = 0` when `R`'s
support is disjoint from `clusterSupport t_f t_fp C`. -/
theorem clusterSpinMinus_comm_localizedCreate_up_of_disjoint (t_f t_fp : ℝ)
    (C : Finset (FCell L₁ L₂)) (R : FCell L₁ L₂)
    (hdisj : ∀ m ∈ clusterSupport t_f t_fp C, localizedWavefn t_f t_fp R m = 0) :
    clusterSpinMinus t_f t_fp C * localizedCreate t_f t_fp R .up -
        localizedCreate t_f t_fp R .up * clusterSpinMinus t_f t_fp C = 0 := by
  rw [clusterSpinMinus_def, localizedCreate_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  rw [← smul_sub, siteSpinMinus_comm_createOp]
  split_ifs with h
  · rw [← h.1, hdisj m hm, ofReal_zero, zero_smul]
  · simp

/-- Every `clusterSpinMinus t_f t_fp C` commutes with `localizedCreate t_f t_fp R .down`. -/
theorem clusterSpinMinus_comm_localizedCreate_down (t_f t_fp : ℝ)
    (C : Finset (FCell L₁ L₂)) (R : FCell L₁ L₂) :
    clusterSpinMinus t_f t_fp C * localizedCreate t_f t_fp R .down =
      localizedCreate t_f t_fp R .down * clusterSpinMinus t_f t_fp C := by
  refine sub_eq_zero.mp ?_
  rw [clusterSpinMinus_def, localizedCreate_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  rw [← smul_sub, siteSpinMinus_comm_createOp]
  simp

end ClusterCreationComm

end

end Papers.arxiv_2011_10554
