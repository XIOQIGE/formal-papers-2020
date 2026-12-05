module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03933.StandardModelParticles
public import Papers.arxiv_2012_03933.StronglyRegularModels

import Papers.arxiv_2012_03933.GeneralizedQuadrangles

/-!
# Three Fermion Generations, Operator `H` Trimming, and the `GQ(2, 1) ↪ GQ(2, 2)` Quadrangle

Formalizes the three-generation `(ρ₃, √3 ρ₈)` star-decomposition, the `H`-operator partition and
eigenvalue trimming, and the generalized quadrangle and root inner-product structure of a single
fermion generation from Section 6 of Benjamin Nasmith's *An Exceptional Combinatorial Sequence and
Standard Model Particles* (`arXiv:2012.03933v1`).

## Main declarations

- `Papers.«arxiv-2012.03933».generationRoots`, `Papers.«arxiv-2012.03933».generationlessRoots`,
  `Papers.«arxiv-2012.03933».generation_partition_and_cards`,
  `Papers.«arxiv-2012.03933».nuR_starDecomp_eq_generationLines`: the `(ρ₃, √3 ρ₈)` partition of
  `E₇` (`30 + 30 + 30 + 6 + 30 = 126`, with `30 = 8 + 22` generationless roots) and its realization
  as the `starDecompA/B/C/D` star-decomposition of `rootLineSystem .E7` relative to the right-handed
  neutrino star.
- `Papers.«arxiv-2012.03933».generationParticleRoot`,
  `Papers.«arxiv-2012.03933».generationParticleRoots`,
  `Papers.«arxiv-2012.03933».generationAntiparticleRoots`,
  `Papers.«arxiv-2012.03933».generation_particle_antiparticle_split`: bijection of each generation's
  `15` particle roots with `FermionSpecies` and `15` anti-particle roots via `e7ReflSelf`.
- `Papers.«arxiv-2012.03933».mem_generationRoots_iff_opH`,
  `Papers.«arxiv-2012.03933».opH_eq_zero_iff`,
  `Papers.«arxiv-2012.03933».opH_abs_eq_one_card`,
  `Papers.«arxiv-2012.03933».trimming_unobserved_roots_iff`: `H ∈ {±1/3, ±2/3}` cuts out the `90`
  generation roots, `H = 0` cuts out `g_SM ⊔ ν_R ⊔ (A₄ \ A₁ × A₂)` (`8 + 6 + 12 = 26` roots),
  `H = ±1` has `10` roots, and forbidding `H = ±1` and `B = ±5/3` leaves precisely the `104`
  roots of `g_SM`, `ν_R`, and the three fermion generations.
- `Papers.«arxiv-2012.03933».generationLineSet`,
  `Papers.«arxiv-2012.03933».generationLineSet_srg15`,
  `Papers.«arxiv-2012.03933».particleTriad`,
  `Papers.«arxiv-2012.03933».instIsGeneralizedQuadrangleParticleTriad`,
  `Papers.«arxiv-2012.03933».maximal_indep_generationLineSet_iff_particleTriad`,
  `Papers.«arxiv-2012.03933».particleTriad_leptonFree_iff_zero_sum`,
  `Papers.«arxiv-2012.03933».gq21Species`,
  `Papers.«arxiv-2012.03933».isGeneralizedQuadrangle_gq21ParticleTriad`,
  `Papers.«arxiv-2012.03933».generation_particle_inner_product_signs`: each generation spans a
  star-free `15`-line system representing `srg(15, 8, 4, 4)` whose `15` orthogonal triads form
  `GQ(2, 2)`, whose `6` lepton-free zero-charge-sum triads form an embedded `GQ(2, 1)` on `9` quark
  species, and whose `15` particle roots have non-negative inner products within `GQ(2, 1)` and
  within `GQ(2, 2) \ GQ(2, 1)` and non-positive inner products (attaining `-1`) between them.

## Source correspondence

- `main.tex` (`arXiv:2012.03933v1`), Section 6 (lines 537–608) and
  Remark 6.2.
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace
open SimpleGraph BlockIncidence TauCeti.DynkinType

section ThreeGenerations

/-- Positive `(ρ₃, √3 ρ₈)` eigenpair defining generation `g : Fin 3` (`±(0, 2)`, `±(1, 1)`,
`±(1, -1)`). -/
def generationPosEigenpair : Fin 3 → ℚ × ℚ
  | 0 => (0, 2)
  | 1 => (1, 1)
  | 2 => (1, -1)

private def generationPosEigenpairSix : Fin 3 → ℤ × ℤ
  | 0 => (0, 12)
  | 1 => (6, 6)
  | 2 => (6, -6)

/-- The `30` roots of generation `g : Fin 3` in `E₇`, with `(ρ₃, √3 ρ₈)` equal to
`±generationPosEigenpair g`. -/
def generationRoots (g : Fin 3) : Finset (Fin 126) :=
  Finset.univ.filter fun γ ↦
    (rootWeight rho3VecRat γ, rootWeight sqrt3Rho8VecRat γ) = generationPosEigenpair g ∨
      (rootWeight rho3VecRat γ, rootWeight sqrt3Rho8VecRat γ) = -generationPosEigenpair g

/-- The `30` generationless roots in `E₇` with `(ρ₃, √3 ρ₈) = (0, 0)`. -/
def generationlessRoots : Finset (Fin 126) :=
  Finset.univ.filter fun γ ↦
    (rootWeight rho3VecRat γ, rootWeight sqrt3Rho8VecRat γ) = (0, 0)

private lemma mem_generationRoots_iff_six (g : Fin 3) (γ : Fin 126) :
    γ ∈ generationRoots g ↔
      (rootWeightSix 4 γ, rootWeightSix 5 γ) = generationPosEigenpairSix g ∨
        (rootWeightSix 4 γ, rootWeightSix 5 γ) = -generationPosEigenpairSix g := by
  simp only [generationRoots, Finset.mem_filter, Finset.mem_univ, true_and, rho3VecRat_def,
    sqrt3Rho8VecRat_def, rootWeight_smOpVecRat]
  fin_cases g <;>
    simp only [generationPosEigenpair, generationPosEigenpairSix, Prod.neg_mk, Prod.mk.injEq] <;>
    exact or_congr
      (and_congr (div_six_eq_iff (by norm_num)) (div_six_eq_iff (by norm_num)))
      (and_congr (div_six_eq_iff (by norm_num)) (div_six_eq_iff (by norm_num)))

private lemma mem_generationlessRoots_iff_six (γ : Fin 126) :
    γ ∈ generationlessRoots ↔ (rootWeightSix 4 γ, rootWeightSix 5 γ) = (0, 0) := by
  simp only [generationlessRoots, Finset.mem_filter, Finset.mem_univ, true_and, rho3VecRat_def,
    sqrt3Rho8VecRat_def, rootWeight_smOpVecRat, Prod.mk.injEq]
  exact and_congr (div_six_eq_iff (by norm_num)) (div_six_eq_iff (by norm_num))

/-- Partition and cardinalities of `(ρ₃, √3 ρ₈)` on `E₇`: three `30`-root generations, `6`
right-handed neutrino roots, and `30` generationless roots consisting of the `8` boson roots of
`g_SM` (`e7SubRoots smRootSet`) and `22` additional roots. -/
theorem generation_partition_and_cards :
    (∀ g : Fin 3, (generationRoots g).card = 30) ∧
      generationlessRoots.card = 30 ∧
      (e7SubRoots smRootSet).card = 8 ∧
      e7SubRoots smRootSet ⊆ generationlessRoots ∧
      (generationlessRoots \ e7SubRoots smRootSet).card = 22 ∧
      (∀ g₁ g₂ : Fin 3, g₁ ≠ g₂ → Disjoint (generationRoots g₁) (generationRoots g₂)) ∧
      (∀ γ : Fin 126,
        γ ∈ generationRoots 0 ∨ γ ∈ generationRoots 1 ∨ γ ∈ generationRoots 2 ∨
          γ ∈ e7SubRoots nuRRootSet ∨ γ ∈ generationlessRoots) := by
  have hgen_card : ∀ g : Fin 3, (generationRoots g).card = 30 := fun g ↦ by
    have hset : generationRoots g =
        Finset.univ.filter fun γ : Fin 126 ↦
          decide ((fastWeightSix 4 γ, fastWeightSix 5 γ) = generationPosEigenpairSix g ∨
            (fastWeightSix 4 γ, fastWeightSix 5 γ) = -generationPosEigenpairSix g) = true := by
      ext γ
      simp only [mem_generationRoots_iff_six, rootWeightSix_eq_fastWeightSix, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [hset, card_filter_fin126_eq_sum]; fin_cases g <;> decide
  have hless_card : generationlessRoots.card = 30 := by
    have hset : generationlessRoots =
        Finset.univ.filter fun γ : Fin 126 ↦
          decide ((fastWeightSix 4 γ, fastWeightSix 5 γ) = (0, 0)) = true := by
      ext γ
      simp only [mem_generationlessRoots_iff_six, rootWeightSix_eq_fastWeightSix,
        Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [hset, card_filter_fin126_eq_sum]; decide
  have hsm_card : (e7SubRoots smRootSet).card = 8 := by decide
  have hsm_sub : e7SubRoots smRootSet ⊆ generationlessRoots := fun γ hγ ↦ by
    rw [mem_generationlessRoots_iff_six, rootWeightSix_eq_fastWeightSix,
      rootWeightSix_eq_fastWeightSix]
    revert γ hγ; exact forall_fin126 (by decide)
  refine ⟨hgen_card, hless_card, hsm_card, hsm_sub, ?_, fun g₁ g₂ hne ↦ ?_, fun γ ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset hsm_sub, hless_card, hsm_card]
  · rw [Finset.disjoint_left]; intro γ h1 h2
    rw [mem_generationRoots_iff_six] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      fin_cases g₁ <;> fin_cases g₂ <;> simp_all [generationPosEigenpairSix]
  · simp only [mem_generationRoots_iff_six, mem_generationlessRoots_iff_six,
      rootWeightSix_eq_fastWeightSix]
    revert γ; exact forall_fin126 (by decide)

/-- The right-handed neutrino `A₂` star `{e7ProjectiveLine 5, e7ProjectiveLine 6,
e7ProjectiveLine 7}` induces the exact generation star-decomposition of `rootLineSystem .E7` into
the three `15`-line generations and `15` generationless lines. -/
theorem nuR_starDecomp_eq_generationLines :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank)))
    let L := rootLineSystem .E7 isSimplyLaced_E7 valid_E7
    let l5 := e7ProjectiveLine 5
    let l6 := e7ProjectiveLine 6
    let l7 := e7ProjectiveLine 7
    IsStar {l5, l6, l7} ∧
      {l5, l6, l7} = e7LineSet (e7SubRoots nuRRootSet) ∧
      starDecompA L l5 l6 l7 = e7LineSet (generationRoots 0) ∧
      starDecompB L l5 l6 l7 = e7LineSet (generationRoots 1) ∧
      starDecompC L l5 l6 l7 = e7LineSet (generationRoots 2) ∧
      starDecompD L l5 l6 l7 = e7LineSet generationlessRoots := by
  have hcheckA : ∀ γ : Fin 126,
      (γ ≠ 5 ∧ γ ≠ 68 ∧ γ ≠ 6 ∧ γ ≠ 69 ∧ γ ≠ 7 ∧ γ ≠ 70 ∧
          e7RootPairing γ 5 = 0 ∧ e7RootPairing γ 6 ≠ 0 ∧ e7RootPairing γ 7 ≠ 0) ↔
        ((rootWeightSix 4 γ, rootWeightSix 5 γ) = (0, 12) ∨
          (rootWeightSix 4 γ, rootWeightSix 5 γ) = (0, -12)) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcheckB : ∀ γ : Fin 126,
      (γ ≠ 5 ∧ γ ≠ 68 ∧ γ ≠ 6 ∧ γ ≠ 69 ∧ γ ≠ 7 ∧ γ ≠ 70 ∧
          e7RootPairing γ 5 ≠ 0 ∧ e7RootPairing γ 6 = 0 ∧ e7RootPairing γ 7 ≠ 0) ↔
        ((rootWeightSix 4 γ, rootWeightSix 5 γ) = (6, 6) ∨
          (rootWeightSix 4 γ, rootWeightSix 5 γ) = (-6, -6)) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcheckC : ∀ γ : Fin 126,
      (γ ≠ 5 ∧ γ ≠ 68 ∧ γ ≠ 6 ∧ γ ≠ 69 ∧ γ ≠ 7 ∧ γ ≠ 70 ∧
          e7RootPairing γ 5 ≠ 0 ∧ e7RootPairing γ 6 ≠ 0 ∧ e7RootPairing γ 7 = 0) ↔
        ((rootWeightSix 4 γ, rootWeightSix 5 γ) = (6, -6) ∨
          (rootWeightSix 4 γ, rootWeightSix 5 γ) = (-6, 6)) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcheckD : ∀ γ : Fin 126,
      (γ ≠ 5 ∧ γ ≠ 68 ∧ γ ≠ 6 ∧ γ ≠ 69 ∧ γ ≠ 7 ∧ γ ≠ 70 ∧
          e7RootPairing γ 5 = 0 ∧ e7RootPairing γ 6 = 0 ∧ e7RootPairing γ 7 = 0) ↔
        (rootWeightSix 4 γ, rootWeightSix 5 γ) = (0, 0) := by
    simp only [e7RootPairing_eq_fastRootPairing, rootWeightSix_eq_fastWeightSix]
    exact forall_fin126 (by decide)
  have hcor56_70 : e7CorootVec 5 + e7CorootVec 6 + e7CorootVec 70 = 0 := by decide
  classical
  let L := rootLineSystem .E7 isSimplyLaced_E7 valid_E7
  have h70 : e7ProjectiveLine 70 = e7ProjectiveLine 7 := by
    rw [show (70 : Fin 126) = e7ReflSelf 7 by rw [e7ReflSelf_eq_e7OppIdx]; rfl,
      e7ProjectiveLine_e7ReflSelf]
  have hstar : IsStar {e7ProjectiveLine 5, e7ProjectiveLine 6, e7ProjectiveLine 7} := by
    rw [← h70]; exact isStar_e7ProjectiveLine_triple hcor56_70
  have hmemL (γ : Fin 126) : e7ProjectiveLine γ ∈ L :=
    (mem_rootLineSystem .E7 _ _ _).mpr ⟨finCongr numRoots_E7.symm γ, (e7ProjectiveLine_def γ).symm⟩
  have hsurj (l : ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank))) (hl : l ∈ L) :
      ∃ γ : Fin 126, e7ProjectiveLine γ = l := by
    obtain ⟨k, rfl⟩ := (mem_rootLineSystem .E7 _ _ l).mp hl
    exact ⟨finCongr numRoots_E7 k, by
      rw [e7ProjectiveLine_def]
      exact congrArg (rootLine .E7 isSimplyLaced_E7 valid_E7) (Fin.ext rfl)⟩
  have hnur : ({e7ProjectiveLine 5, e7ProjectiveLine 6, e7ProjectiveLine 7} : Finset _) =
      e7LineSet (e7SubRoots nuRRootSet) := by
    rw [nuR_roots_eq_and_generation_eigenvalues.1]
    ext l; simp only [Finset.mem_insert, Finset.mem_singleton, mem_e7LineSet_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
      · exact ⟨7, by decide, rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      have hγ' : γ = 5 ∨ γ = 6 ∨ γ = 7 ∨ γ = 68 ∨ γ = 69 ∨ γ = 70 := by
        revert γ hγ; decide
      rcases hγ' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · rw [show (68 : Fin 126) = e7ReflSelf 5 by rw [e7ReflSelf_eq_e7OppIdx]; rfl,
          e7ProjectiveLine_e7ReflSelf]
        exact .inl rfl
      · rw [show (69 : Fin 126) = e7ReflSelf 6 by rw [e7ReflSelf_eq_e7OppIdx]; rfl,
          e7ProjectiveLine_e7ReflSelf]
        exact .inr (.inl rfl)
      · rw [h70]
        exact .inr (.inr rfl)
  have hne5 (γ : Fin 126) : e7ProjectiveLine γ ≠ e7ProjectiveLine 5 ↔ γ ≠ 5 ∧ γ ≠ 68 := by
    rw [ne_eq, e7ProjectiveLine_eq_iff,
      show e7ReflSelf 5 = 68 by rw [e7ReflSelf_eq_e7OppIdx]; rfl, not_or]
  have hne6 (γ : Fin 126) : e7ProjectiveLine γ ≠ e7ProjectiveLine 6 ↔ γ ≠ 6 ∧ γ ≠ 69 := by
    rw [ne_eq, e7ProjectiveLine_eq_iff,
      show e7ReflSelf 6 = 69 by rw [e7ReflSelf_eq_e7OppIdx]; rfl, not_or]
  have hne7 (γ : Fin 126) : e7ProjectiveLine γ ≠ e7ProjectiveLine 7 ↔ γ ≠ 7 ∧ γ ≠ 70 := by
    rw [ne_eq, e7ProjectiveLine_eq_iff,
      show e7ReflSelf 7 = 70 by rw [e7ReflSelf_eq_e7OppIdx]; rfl, not_or]
  refine ⟨hstar, hnur, ?_, ?_, ?_, ?_⟩
  · ext l; rw [mem_starDecompA, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h5, h6, h7, o5, o6, o7⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne5] at h5; rw [hne6] at h6; rw [hne7] at h7
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o5 o6 o7
      have hm := (hcheckA γ).mp ⟨h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, o5, o6, o7⟩
      exact ⟨γ, (mem_generationRoots_iff_six 0 γ).mpr
        (by simpa [generationPosEigenpairSix] using hm), rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      have hm : (rootWeightSix 4 γ, rootWeightSix 5 γ) = (0, 12) ∨
          (rootWeightSix 4 γ, rootWeightSix 5 γ) = (0, -12) := by
        simpa [generationPosEigenpairSix] using (mem_generationRoots_iff_six 0 γ).mp hγ
      obtain ⟨g5, g68, g6, g69, g7, g70, o5, o6, o7⟩ := (hcheckA γ).mpr hm
      exact ⟨hmemL γ, (hne5 γ).mpr ⟨g5, g68⟩, (hne6 γ).mpr ⟨g6, g69⟩, (hne7 γ).mpr ⟨g7, g70⟩,
        (lineOrthogonal_e7ProjectiveLine_iff γ 5).mpr o5,
        fun h ↦ o6 ((lineOrthogonal_e7ProjectiveLine_iff γ 6).mp h),
        fun h ↦ o7 ((lineOrthogonal_e7ProjectiveLine_iff γ 7).mp h)⟩
  · ext l; rw [mem_starDecompB, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h5, h6, h7, o5, o6, o7⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne5] at h5; rw [hne6] at h6; rw [hne7] at h7
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o5 o6 o7
      have hm := (hcheckB γ).mp ⟨h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, o5, o6, o7⟩
      exact ⟨γ, (mem_generationRoots_iff_six 1 γ).mpr
        (by simpa [generationPosEigenpairSix] using hm), rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      have hm : (rootWeightSix 4 γ, rootWeightSix 5 γ) = (6, 6) ∨
          (rootWeightSix 4 γ, rootWeightSix 5 γ) = (-6, -6) := by
        simpa [generationPosEigenpairSix] using (mem_generationRoots_iff_six 1 γ).mp hγ
      obtain ⟨g5, g68, g6, g69, g7, g70, o5, o6, o7⟩ := (hcheckB γ).mpr hm
      exact ⟨hmemL γ, (hne5 γ).mpr ⟨g5, g68⟩, (hne6 γ).mpr ⟨g6, g69⟩, (hne7 γ).mpr ⟨g7, g70⟩,
        fun h ↦ o5 ((lineOrthogonal_e7ProjectiveLine_iff γ 5).mp h),
        (lineOrthogonal_e7ProjectiveLine_iff γ 6).mpr o6,
        fun h ↦ o7 ((lineOrthogonal_e7ProjectiveLine_iff γ 7).mp h)⟩
  · ext l; rw [mem_starDecompC, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h5, h6, h7, o5, o6, o7⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne5] at h5; rw [hne6] at h6; rw [hne7] at h7
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o5 o6 o7
      have hm := (hcheckC γ).mp ⟨h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, o5, o6, o7⟩
      exact ⟨γ, (mem_generationRoots_iff_six 2 γ).mpr
        (by simpa [generationPosEigenpairSix] using hm), rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      have hm : (rootWeightSix 4 γ, rootWeightSix 5 γ) = (6, -6) ∨
          (rootWeightSix 4 γ, rootWeightSix 5 γ) = (-6, 6) := by
        simpa [generationPosEigenpairSix] using (mem_generationRoots_iff_six 2 γ).mp hγ
      obtain ⟨g5, g68, g6, g69, g7, g70, o5, o6, o7⟩ := (hcheckC γ).mpr hm
      exact ⟨hmemL γ, (hne5 γ).mpr ⟨g5, g68⟩, (hne6 γ).mpr ⟨g6, g69⟩, (hne7 γ).mpr ⟨g7, g70⟩,
        fun h ↦ o5 ((lineOrthogonal_e7ProjectiveLine_iff γ 5).mp h),
        fun h ↦ o6 ((lineOrthogonal_e7ProjectiveLine_iff γ 6).mp h),
        (lineOrthogonal_e7ProjectiveLine_iff γ 7).mpr o7⟩
  · ext l; rw [mem_starDecompD, mem_e7LineSet_iff]
    constructor
    · rintro ⟨hlL, h5, h6, h7, o5, o6, o7⟩
      obtain ⟨γ, rfl⟩ := hsurj l hlL
      rw [hne5] at h5; rw [hne6] at h6; rw [hne7] at h7
      rw [lineOrthogonal_e7ProjectiveLine_iff] at o5 o6 o7
      have hm := (hcheckD γ).mp ⟨h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, o5, o6, o7⟩
      exact ⟨γ, (mem_generationlessRoots_iff_six γ).mpr hm, rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨g5, g68, g6, g69, g7, g70, o5, o6, o7⟩ :=
        (hcheckD γ).mpr ((mem_generationlessRoots_iff_six γ).mp hγ)
      exact ⟨hmemL γ, (hne5 γ).mpr ⟨g5, g68⟩, (hne6 γ).mpr ⟨g6, g69⟩, (hne7 γ).mpr ⟨g7, g70⟩,
        (lineOrthogonal_e7ProjectiveLine_iff γ 5).mpr o5,
        (lineOrthogonal_e7ProjectiveLine_iff γ 6).mpr o6,
        (lineOrthogonal_e7ProjectiveLine_iff γ 7).mpr o7⟩

/-- The unique `E₇` root index in generation `g : Fin 3` realizing species `f : FermionSpecies`. -/
@[expose] def generationParticleRoot : Fin 3 → FermionSpecies → Fin 126
  | 0, .eR => 13 | 0, .uRr => 36 | 0, .uRg => 42 | 0, .uRb => 47 | 0, .dRr => 37
  | 0, .dRg => 43 | 0, .dRb => 48 | 0, .nuL => 114 | 0, .eL => 117 | 0, .uLr => 96
  | 0, .uLg => 88 | 0, .uLb => 82 | 0, .dLr => 101 | 0, .dLg => 94 | 0, .dLb => 89
  | 1, .eR => 4 | 1, .uRr => 28 | 1, .uRg => 35 | 1, .uRb => 40 | 1, .dRr => 45
  | 1, .dRg => 49 | 1, .dRb => 52 | 1, .nuL => 118 | 1, .eL => 121 | 1, .uLr => 86
  | 1, .uLg => 78 | 1, .uLb => 72 | 1, .dLr => 93 | 1, .dLg => 85 | 1, .dLb => 79
  | 2, .eR => 8 | 2, .uRr => 32 | 2, .uRg => 39 | 2, .uRb => 44 | 2, .dRr => 41
  | 2, .dRg => 46 | 2, .dRb => 50 | 2, .nuL => 116 | 2, .eL => 119 | 2, .uLr => 92
  | 2, .uLg => 83 | 2, .uLb => 77 | 2, .dLr => 97 | 2, .dLg => 90 | 2, .dLb => 84

/-- The `15` particle root indices of generation `g : Fin 3`. -/
@[expose] def generationParticleRoots (g : Fin 3) : Finset (Fin 126) :=
  Finset.univ.image (generationParticleRoot g)

/-- The `15` anti-particle root indices of generation `g : Fin 3`. -/
@[expose] noncomputable def generationAntiparticleRoots (g : Fin 3) : Finset (Fin 126) :=
  (generationParticleRoots g).image e7ReflSelf

/-- Each generation `g : Fin 3` splits disjointly into `15` particle roots (bijecting `1`-to-`1`
onto `FermionSpecies` via `smQuantumNumbers`) and `15` partner anti-particle roots. -/
theorem generation_particle_antiparticle_split (g : Fin 3) :
    Function.Injective (generationParticleRoot g) ∧
      (∀ f : FermionSpecies,
        generationParticleRoot g f ∈ generationRoots g ∧
          smQuantumNumbers (generationParticleRoot g f) = fermionQuantumNumbers f) ∧
      (generationParticleRoots g).card = 15 ∧
      (generationAntiparticleRoots g).card = 15 ∧
      Disjoint (generationParticleRoots g) (generationAntiparticleRoots g) ∧
      generationParticleRoots g ∪ generationAntiparticleRoots g = generationRoots g := by
  have hinj_idx : ∀ (g' : Fin 3) (i j : Fin 15),
      generationParticleRoot g' (fermionSpeciesFinEquiv.symm i) =
        generationParticleRoot g' (fermionSpeciesFinEquiv.symm j) → i = j := by decide
  have hinj : Function.Injective (generationParticleRoot g) := fun f₁ f₂ h ↦
    fermionSpeciesFinEquiv.injective
      (hinj_idx g (fermionSpeciesFinEquiv f₁) (fermionSpeciesFinEquiv f₂) (by simpa using h))
  have hspec_idx : ∀ (g' : Fin 3) (i : Fin 15),
      ((fastWeightSix 4 (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i)),
          fastWeightSix 5 (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))) =
            generationPosEigenpairSix g' ∨
        (fastWeightSix 4 (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i)),
          fastWeightSix 5 (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))) =
            -generationPosEigenpairSix g') ∧
      fastQuantumNumbersSix (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i)) =
        fermionQuantumNumbersSix (fermionSpeciesFinEquiv.symm i) := by decide
  have hspec : ∀ f : FermionSpecies,
      generationParticleRoot g f ∈ generationRoots g ∧
        smQuantumNumbers (generationParticleRoot g f) = fermionQuantumNumbers f := fun f ↦ by
    rw [mem_generationRoots_iff_six, smQuantumNumbers_eq_fermion_iff_six,
      rootWeightSix_eq_fastWeightSix, rootWeightSix_eq_fastWeightSix, smQuantumNumbersSix_eq_fast]
    simpa using hspec_idx g (fermionSpeciesFinEquiv f)
  have hcard_p : (generationParticleRoots g).card = 15 := by
    rw [generationParticleRoots, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      card_fermionSpecies]
  have hrefl_inj : Function.Injective e7ReflSelf := fun a b h ↦ by
    simpa using congrArg e7ReflSelf h
  have hcard_a : (generationAntiparticleRoots g).card = 15 := by
    rw [generationAntiparticleRoots, Finset.card_image_of_injective _ hrefl_inj, hcard_p]
  have hdisj : Disjoint (generationParticleRoots g) (generationAntiparticleRoots g) := by
    rw [Finset.disjoint_left]
    rintro _ hp ha
    rcases Finset.mem_image.mp hp with ⟨f₁, _, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨_, hp₂, heq⟩
    rcases Finset.mem_image.mp hp₂ with ⟨f₂, _, rfl⟩
    have hq1 := (hspec f₁).2
    have hq2 := (hspec f₂).2
    rw [← heq, (smQuantumNumbers_e7ReflSelf _).1] at hq1
    rw [hq2] at hq1
    have h1 := congrArg Prod.fst hq1
    rw [Prod.fst_neg, fermionQuantumNumbers_eq_div_six, fermionQuantumNumbers_eq_div_six] at h1
    dsimp only at h1
    have hdiv_neg {a b : ℤ} (h : -((a : ℚ) / 6) = (b : ℚ) / 6) : -a = b :=
      ((div_six_eq_iff (m := -a) (by push_cast; ring)).mp h.symm).symm
    have h6 : -(fermionQuantumNumbersSix
          (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₂))).1 =
        (fermionQuantumNumbersSix
          (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₁))).1 := by
      simpa only [Equiv.symm_apply_apply] using hdiv_neg h1
    have hno : ∀ (i j : Fin 15),
        -(fermionQuantumNumbersSix (fermionSpeciesFinEquiv.symm i)).1 ≠
          (fermionQuantumNumbersSix (fermionSpeciesFinEquiv.symm j)).1 := by decide
    exact hno (fermionSpeciesFinEquiv f₂) (fermionSpeciesFinEquiv f₁) h6
  have hopp_idx : ∀ (g' : Fin 3) (i : Fin 15),
      (fastWeightSix 4 (e7OppIdx (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))),
        fastWeightSix 5 (e7OppIdx (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i)))) =
          generationPosEigenpairSix g' ∨
      (fastWeightSix 4 (e7OppIdx (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))),
        fastWeightSix 5 (e7OppIdx (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i)))) =
          -generationPosEigenpairSix g' := by decide
  have hsub : generationParticleRoots g ∪ generationAntiparticleRoots g ⊆ generationRoots g := by
    rintro γ hγ
    rcases Finset.mem_union.mp hγ with hp | ha
    · rcases Finset.mem_image.mp hp with ⟨f, _, rfl⟩; exact (hspec f).1
    · rcases Finset.mem_image.mp ha with ⟨_, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨f, _, rfl⟩
      rw [mem_generationRoots_iff_six, e7ReflSelf_eq_e7OppIdx,
        rootWeightSix_eq_fastWeightSix, rootWeightSix_eq_fastWeightSix]
      simpa using hopp_idx g (fermionSpeciesFinEquiv f)
  have hunion : generationParticleRoots g ∪ generationAntiparticleRoots g = generationRoots g :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_union_of_disjoint hdisj, hcard_p, hcard_a,
        generation_partition_and_cards.1 g])
  exact ⟨hinj, hspec, hcard_p, hcard_a, hdisj, hunion⟩

end ThreeGenerations

section SeventhOperatorAndTrimming

/-- A root in `E₇` belongs to one of the three fermion generations iff its `H` eigenvalue lies in
`{±1/3, ±2/3}`. -/
theorem mem_generationRoots_iff_opH (γ : Fin 126) :
    (∃ g : Fin 3, γ ∈ generationRoots g) ↔
      rootWeight hVecRat γ ∈ ({-(2 / 3), -(1 / 3), 1 / 3, 2 / 3} : Finset ℚ) := by
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
    Fin.isValue, mem_generationRoots_iff_six, Finset.mem_insert, Finset.mem_singleton,
    hVecRat_def, rootWeight_smOpVecRat,
    div_six_eq_iff (m := -4) (q := -(2 / 3)) (by norm_num),
    div_six_eq_iff (m := -2) (q := -(1 / 3)) (by norm_num),
    div_six_eq_iff (m := 2) (q := 1 / 3) (by norm_num),
    div_six_eq_iff (m := 4) (q := 2 / 3) (by norm_num),
    rootWeightSix_eq_fastWeightSix]
  revert γ; exact forall_fin126 (by decide)

/-- The `26` roots with `H = 0` decompose disjointly into the `8` gauge boson roots of `g_SM`, the
`6` right-handed neutrino roots, and the `12` hypercharge-`±5/3` roots of `A₄ \ (A₁ × A₂)`. -/
theorem opH_eq_zero_iff (γ : Fin 126) :
    rootWeight hVecRat γ = 0 ↔
      γ ∈ e7SubRoots smRootSet ∪ e7SubRoots nuRRootSet ∪
        (e7SubRoots sl5NodeSet \ e7SubRoots smRootSet) := by
  rw [hVecRat_def, rootWeight_smOpVecRat, div_six_eq_iff (m := 0) (by norm_num),
    rootWeightSix_eq_fastWeightSix]
  revert γ; exact forall_fin126 (by decide)

/-- Exactly `10` roots of `E₇` have `H` eigenvalue `±1`. -/
theorem opH_abs_eq_one_card :
    (Finset.univ.filter fun γ : Fin 126 ↦
      rootWeight hVecRat γ = 1 ∨ rootWeight hVecRat γ = -1).card = 10 := by
  have heq : (Finset.univ.filter fun γ : Fin 126 ↦
        rootWeight hVecRat γ = 1 ∨ rootWeight hVecRat γ = -1) =
      Finset.univ.filter fun γ : Fin 126 ↦
        decide (fastWeightSix 6 γ = 6 ∨ fastWeightSix 6 γ = -6) = true := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hVecRat_def,
      rootWeight_smOpVecRat, div_six_eq_iff (m := 6) (q := 1) (by norm_num),
      div_six_eq_iff (m := -6) (q := -1) (by norm_num), rootWeightSix_eq_fastWeightSix]
  rw [heq, card_filter_fin126_eq_sum]; decide

/-- Forbidding `H = ±1` (`10` roots) and `B = ±5/3` (`12` roots) trims out all `22` unobserved
root spaces and leaves precisely the `104` roots of `g_SM` (`8`), `ν_R` (`6`), and the three
generations (`90`). -/
theorem trimming_unobserved_roots_iff (γ : Fin 126) :
    (rootWeight hVecRat γ ≠ 1 ∧ rootWeight hVecRat γ ≠ -1 ∧
        rootWeight bVecRat γ ≠ 5 / 3 ∧ rootWeight bVecRat γ ≠ -(5 / 3)) ↔
      γ ∈ e7SubRoots smRootSet ∪ e7SubRoots nuRRootSet ∪
        generationRoots 0 ∪ generationRoots 1 ∪ generationRoots 2 := by
  simp only [hVecRat_def, bVecRat_def, rootWeight_smOpVecRat, Finset.mem_union,
    mem_generationRoots_iff_six, ne_eq,
    div_six_eq_iff (m := 6) (q := 1) (by norm_num),
    div_six_eq_iff (m := -6) (q := -1) (by norm_num),
    div_six_eq_iff (m := 10) (q := 5 / 3) (by norm_num),
    div_six_eq_iff (m := -10) (q := -(5 / 3)) (by norm_num),
    rootWeightSix_eq_fastWeightSix]
  revert γ; exact forall_fin126 (by decide)

end SeventhOperatorAndTrimming

section GenerationGeneralizedQuadrangle

/-- The `15`-line projective system spanned by generation `g : Fin 3` in `rootLineSystem .E7`. -/
@[expose] noncomputable def generationLineSet (g : Fin 3) :
    Finset (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank))) :=
  e7LineSet (generationRoots g)

theorem generationLineSet_eq_particleLines (g : Fin 3) :
    generationLineSet g = e7LineSet (generationParticleRoots g) := by
  rw [generationLineSet, ← (generation_particle_antiparticle_split g).2.2.2.2.2]
  ext l; rw [mem_e7LineSet_iff, mem_e7LineSet_iff]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨γ, hp | ha, rfl⟩
    · exact ⟨γ, hp, rfl⟩
    · rcases Finset.mem_image.mp ha with ⟨δ, hδ, rfl⟩
      exact ⟨δ, hδ, (e7ProjectiveLine_e7ReflSelf δ).symm⟩
  · rintro ⟨γ, hp, rfl⟩
    exact ⟨γ, .inl hp, rfl⟩

/-- Explicit `15` orthogonal fermion triads of a single generation (`GQ(2, 2)` lines). -/
@[expose] def particleTriad : Fin 15 → Finset FermionSpecies
  | 0 => {.nuL, .uLr, .uRr}
  | 1 => {.nuL, .uLg, .uRg}
  | 2 => {.nuL, .uLb, .uRb}
  | 3 => {.eL, .dLr, .uRr}
  | 4 => {.eL, .dLg, .uRg}
  | 5 => {.eL, .dLb, .uRb}
  | 6 => {.eR, .uRr, .dRr}
  | 7 => {.eR, .uRg, .dRg}
  | 8 => {.eR, .uRb, .dRb}
  | 9 => {.uLr, .dLg, .dRb}
  | 10 => {.uLr, .dLb, .dRg}
  | 11 => {.uLg, .dLr, .dRb}
  | 12 => {.uLb, .dLr, .dRg}
  | 13 => {.uLg, .dLb, .dRr}
  | 14 => {.uLb, .dLg, .dRr}

private instance instDecidableCollinearParticleTriad :
    DecidableRel (Collinear particleTriad) := fun x y ↦
  decidable_of_iff (∃ i : Fin 15, x ∈ particleTriad i ∧ y ∈ particleTriad i) Iff.rfl

private instance instDecidableAdjCollinearityComplParticleTriad :
    DecidableRel (collinearityGraph particleTriad)ᶜ.Adj := fun x y ↦
  decidable_of_iff (x ≠ y ∧ ¬ Collinear particleTriad x y)
    (by rw [SimpleGraph.compl_adj, collinearityGraph_adj]; tauto)

/-- The `15` fermion triads `particleTriad` form a generalized quadrangle `GQ(2, 2)` on
`FermionSpecies`. -/
instance instIsGeneralizedQuadrangleParticleTriad :
    IsGeneralizedQuadrangle particleTriad 2 2 where
  lines_nonempty := ⟨0, Finset.mem_univ 0⟩
  card_lines i := by revert i; decide
  card_pointPencil f := by rw [card_pointPencil_eq_sum_ite]; revert f; decide
  inter_lines_subsingleton i j hne x hx y hy := by
    have hd : ∀ (a b : Fin 15), a ≠ b → ∀ (u v : FermionSpecies),
        u ∈ particleTriad a → u ∈ particleTriad b →
        v ∈ particleTriad a → v ∈ particleTriad b → u = v := by decide
    exact hd i j hne x y hx.1 hx.2 hy.1 hy.2
  existsUnique_collinear_on_line f i hfi := by
    have hex : ∀ (x : FermionSpecies) (a : Fin 15), x ∉ particleTriad a →
        ∃ y ∈ particleTriad a, Collinear particleTriad x y ∧
          ∀ z ∈ particleTriad a, Collinear particleTriad x z → z = y := by decide
    obtain ⟨y, hy1, hy2, huniq⟩ := hex f i hfi
    exact ⟨y, ⟨hy1, hy2⟩, fun z ⟨hz1, hz2⟩ ↦ huniq z hz1 hz2⟩

private def speciesToSrg15Vec : Vector (Fin 15) 15 :=
  #v[0, 12, 8, 3, 11, 7, 4, 6, 5, 9, 13, 2, 10, 14, 1]

private def srg15ToSpeciesVec : Vector (Fin 15) 15 :=
  #v[0, 14, 11, 3, 6, 8, 7, 5, 2, 9, 12, 4, 1, 10, 13]

private def speciesToSrg15Equiv : FermionSpecies ≃ Fin 15 :=
  fermionSpeciesFinEquiv.trans
    { toFun := fun i ↦ speciesToSrg15Vec[i.1]
      invFun := fun j ↦ srg15ToSpeciesVec[j.1]
      left_inv := by decide
      right_inv := by decide }

private def speciesComplIsoSrg15 : (collinearityGraph particleTriad)ᶜ ≃g srg15Graph where
  toEquiv := speciesToSrg15Equiv
  map_rel_iff' := fun {a b} ↦ by revert a b; decide

private lemma genParticleLine_inj (g : Fin 3) :
    Function.Injective (fun f : FermionSpecies ↦ e7ProjectiveLine (generationParticleRoot g f)) :=
  fun f₁ f₂ h ↦ by
    rcases (e7ProjectiveLine_eq_iff _ _).mp h with heq | href
    · exact (generation_particle_antiparticle_split g).1 heq
    · exfalso
      have hdisj := (generation_particle_antiparticle_split g).2.2.2.2.1
      have hp : generationParticleRoot g f₁ ∈ generationParticleRoots g :=
        Finset.mem_image_of_mem _ (Finset.mem_univ f₁)
      have ha : generationParticleRoot g f₁ ∈ generationAntiparticleRoots g := by
        rw [href]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ f₂))
      exact Finset.disjoint_left.mp hdisj hp ha

/-- Canonical graph isomorphism
`(collinearityGraph particleTriad)ᶜ ≃g nonOrthGraph (generationLineSet g)` sending `f` to
`e7ProjectiveLine (generationParticleRoot g f)`. -/
noncomputable def speciesComplIsoGenerationNonOrth (g : Fin 3) :
    (collinearityGraph particleTriad)ᶜ ≃g nonOrthGraph (generationLineSet g) where
  toEquiv := Equiv.ofBijective
    (fun f ↦ ⟨e7ProjectiveLine (generationParticleRoot g f), by
      rw [generationLineSet_eq_particleLines, mem_e7LineSet_iff]
      exact ⟨generationParticleRoot g f, Finset.mem_image_of_mem _ (Finset.mem_univ f), rfl⟩⟩)
    ⟨fun f₁ f₂ h ↦ genParticleLine_inj g (congrArg Subtype.val h),
     fun ⟨l, hl⟩ ↦ by
      rw [generationLineSet_eq_particleLines, mem_e7LineSet_iff] at hl
      rcases hl with ⟨γ, hγ, rfl⟩
      rcases Finset.mem_image.mp hγ with ⟨f, _, rfl⟩
      exact ⟨f, rfl⟩⟩
  map_rel_iff' := fun {f₁ f₂} ↦ by
    rw [nonOrthGraph_adj, SimpleGraph.compl_adj, collinearityGraph_adj, ne_eq, Subtype.ext_iff]
    change (¬ e7ProjectiveLine (generationParticleRoot g f₁) =
          e7ProjectiveLine (generationParticleRoot g f₂) ∧
        ¬ LineOrthogonal (e7ProjectiveLine (generationParticleRoot g f₁))
          (e7ProjectiveLine (generationParticleRoot g f₂))) ↔
      (f₁ ≠ f₂ ∧ ¬ (f₁ ≠ f₂ ∧ Collinear particleTriad f₁ f₂))
    rw [(genParticleLine_inj g).eq_iff, lineOrthogonal_e7ProjectiveLine_iff,
      e7RootPairing_eq_fastRootPairing]
    have hd : ∀ (g' : Fin 3) (i j : Fin 15),
        (fermionSpeciesFinEquiv.symm i ≠ fermionSpeciesFinEquiv.symm j ∧
          fastRootPairing
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm j)) ≠ 0) ↔
          (fermionSpeciesFinEquiv.symm i ≠ fermionSpeciesFinEquiv.symm j ∧
            ¬ Collinear particleTriad
              (fermionSpeciesFinEquiv.symm i) (fermionSpeciesFinEquiv.symm j)) := by decide
    have hmain := hd g (fermionSpeciesFinEquiv f₁) (fermionSpeciesFinEquiv f₂)
    simp only [Equiv.symm_apply_apply, ne_eq] at hmain
    tauto

/-- For every generation `g : Fin 3`, `generationLineSet g` has `15` lines, is star-free, has
non-orthogonality graph isomorphic to `srg15Graph` (`srg(15, 8, 4, 4)`), and represents
`srg15Graph`. -/
theorem generationLineSet_srg15 (g : Fin 3) :
    (generationLineSet g).card = 15 ∧
      IsStarFree (generationLineSet g) ∧
      Nonempty (nonOrthGraph (generationLineSet g) ≃g srg15Graph) ∧
      RepresentsGraph (generationLineSet g) srg15Graph := by
  classical
  let L := rootLineSystem .E7 isSimplyLaced_E7 valid_E7
  have hL : IsLineSystem L := isLineSystem_rootLineSystem .E7 isSimplyLaced_E7 valid_E7
  have hstar_info := nuR_starDecomp_eq_generationLines
  have hcard : (generationLineSet g).card = 15 :=
    (Fintype.card_coe (generationLineSet g)).symm.trans
      ((Fintype.card_congr (speciesComplIsoGenerationNonOrth g).toEquiv).symm.trans
        card_fermionSpecies)
  have hsub_star {a b c : Fin 126} :
      ({e7ProjectiveLine a, e7ProjectiveLine b, e7ProjectiveLine c} : Finset _) ⊆ L := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact (mem_rootLineSystem .E7 _ _ _).mpr
        ⟨finCongr numRoots_E7.symm _, (e7ProjectiveLine_def _).symm⟩
  have hrep_nonorth :
      RepresentsGraph (generationLineSet g) (nonOrthGraph (generationLineSet g)) := by
    fin_cases g
    · change RepresentsGraph (generationLineSet 0) (nonOrthGraph (generationLineSet 0))
      rw [generationLineSet, ← hstar_info.2.2.1]
      exact representsGraph_decompA_nonOrthGraph hL hstar_info.1 hsub_star
    · change RepresentsGraph (generationLineSet 1) (nonOrthGraph (generationLineSet 1))
      have hswap : starDecompB L (e7ProjectiveLine 5) (e7ProjectiveLine 6) (e7ProjectiveLine 7) =
          starDecompA L (e7ProjectiveLine 6) (e7ProjectiveLine 5) (e7ProjectiveLine 7) := by
        ext l; simp only [mem_starDecompB, mem_starDecompA]; tauto
      have hst' : IsStar {e7ProjectiveLine 6, e7ProjectiveLine 5, e7ProjectiveLine 7} := by
        convert hstar_info.1 using 1; ext x
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [generationLineSet, ← hstar_info.2.2.2.1, hswap]
      exact representsGraph_decompA_nonOrthGraph hL hst' hsub_star
    · change RepresentsGraph (generationLineSet 2) (nonOrthGraph (generationLineSet 2))
      have hswap : starDecompC L (e7ProjectiveLine 5) (e7ProjectiveLine 6) (e7ProjectiveLine 7) =
          starDecompA L (e7ProjectiveLine 7) (e7ProjectiveLine 5) (e7ProjectiveLine 6) := by
        ext l; simp only [mem_starDecompC, mem_starDecompA]; tauto
      have hst' : IsStar {e7ProjectiveLine 7, e7ProjectiveLine 5, e7ProjectiveLine 6} := by
        convert hstar_info.1 using 1; ext x
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [generationLineSet, ← hstar_info.2.2.2.2.1, hswap]
      exact representsGraph_decompA_nonOrthGraph hL hst' hsub_star
  have hiso : nonOrthGraph (generationLineSet g) ≃g srg15Graph :=
    (speciesComplIsoGenerationNonOrth g).symm.trans speciesComplIsoSrg15
  obtain ⟨f, v, hv, hadj⟩ := (representsGraph_def (generationLineSet g) _).mp hrep_nonorth
  have hrep_srg : RepresentsGraph (generationLineSet g) srg15Graph :=
    (representsGraph_def (generationLineSet g) srg15Graph).mpr
      ⟨hiso.symm.toEquiv.trans f, fun x ↦ v (hiso.symm x), fun x ↦ hv (hiso.symm x),
        fun x y hxy ↦
          ⟨fun ha ↦ (hadj _ _ (hiso.symm.injective.ne hxy)).1 (hiso.symm.map_rel_iff.mpr ha),
            fun hna ↦ (hadj _ _ (hiso.symm.injective.ne hxy)).2
              (fun ha ↦ hna (hiso.symm.map_rel_iff.mp ha))⟩⟩
  exact ⟨hcard, isStarFree_of_representsGraph hrep_nonorth, ⟨hiso⟩, hrep_srg⟩

/-- For every generation `g : Fin 3`, the maximal independent sets of
`nonOrthGraph (generationLineSet g)` (orthogonal triads) are precisely the images of the `15`
explicit `particleTriad` sets. -/
theorem maximal_indep_generationLineSet_iff_particleTriad (g : Fin 3)
    (S : Set (generationLineSet g)) :
    Maximal (nonOrthGraph (generationLineSet g)).IsIndepSet S ↔
      ∃ i : Fin 15, S = speciesComplIsoGenerationNonOrth g '' (particleTriad i : Set _) := by
  let e := speciesComplIsoGenerationNonOrth g
  have hind (T : Set FermionSpecies) :
      (nonOrthGraph (generationLineSet g)).IsIndepSet (e '' T) ↔
        (collinearityGraph particleTriad)ᶜ.IsIndepSet T := by
    constructor
    · intro h a ha b hb hab hadj
      exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab) (e.map_rel_iff.mpr hadj)
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
      exact h ha hb (fun heq ↦ hne (congrArg e heq)) (e.map_rel_iff.mp hadj)
  have he_img (X : Set (generationLineSet g)) : e '' (e.symm '' X) = X := by
    ext u; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [e.apply_symm_apply]
    · intro hu; exact ⟨e.symm u, ⟨u, hu, rfl⟩, e.apply_symm_apply u⟩
  have hmax_iff (T : Set FermionSpecies) :
      Maximal (nonOrthGraph (generationLineSet g)).IsIndepSet (e '' T) ↔
        Maximal (collinearityGraph particleTriad)ᶜ.IsIndepSet T := by
    rw [SimpleGraph.isMaximalIndepSet_iff, SimpleGraph.isMaximalIndepSet_iff, hind]
    refine and_congr_right fun _ ↦ ⟨fun hm U hU hTU x hxU ↦ ?_, fun hm W hW hTW y hyW ↦ ?_⟩
    · have hy := hm (e '' U) ((hind U).mpr hU) (Set.image_mono hTU) ⟨x, hxU, rfl⟩
      rcases hy with ⟨z, hz, hez⟩; rwa [← e.injective hez]
    · have hpre : (collinearityGraph particleTriad)ᶜ.IsIndepSet (e.symm '' W) := by
        rw [← hind, he_img]; exact hW
      have hsub : T ⊆ e.symm '' W := fun a ha ↦ ⟨e a, hTW ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩
      exact ⟨e.symm y, hm _ hpre hsub ⟨y, hyW, rfl⟩, e.apply_symm_apply y⟩
  conv_lhs => rw [← he_img S]
  rw [hmax_iff, maximal_isIndepSet_collinearityGraph_compl_iff (s := 2) (t := 2)]
  refine exists_congr fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← he_img S, h]
  · rw [h]
    change e.symm '' (e '' (particleTriad i : Set FermionSpecies)) = _
    ext a; constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rwa [e.symm_apply_apply]
    · intro ha; exact ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩

/-- Among the `15` particle triads, the `6` lepton-free triads (`i ∈ {9, 10, 11, 12, 13, 14}`) are
also the unique triads over which `(B, W₀, λ₃, √3 λ₈)` sums to `(0, 0, 0, 0)`. -/
theorem particleTriad_leptonFree_iff_zero_sum (i : Fin 15) :
    ((∀ f ∈ particleTriad i, f.isLepton = false) ↔
        i ∈ ({9, 10, 11, 12, 13, 14} : Finset (Fin 15))) ∧
      ((∑ f ∈ particleTriad i, fermionQuantumNumbers f = (0, 0, 0, 0)) ↔
        i ∈ ({9, 10, 11, 12, 13, 14} : Finset (Fin 15))) := by
  refine ⟨by revert i; decide, ?_⟩
  have hsum3 {a b c : ℤ} :
      ((a : ℚ) / 6 + ((b : ℚ) / 6 + (c : ℚ) / 6) = 0) ↔ a + b + c = 0 := by
    rw [show (a : ℚ) / 6 + ((b : ℚ) / 6 + (c : ℚ) / 6) = ((a + b + c : ℤ) : ℚ) / 6 by
      push_cast; ring]
    exact div_six_eq_iff (m := 0) (by norm_num)
  fin_cases i <;> dsimp only [particleTriad] <;>
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] <;>
    simp only [fermionQuantumNumbers_eq_div_six, Prod.mk_add_mk, Prod.mk.injEq, hsum3,
      Finset.mem_insert, Finset.mem_singleton, Fin.isValue] <;>
    decide

/-- The `9` quark species (`d_R^{r,g,b}`, `u_L^{r,g,b}`, `d_L^{r,g,b}`) spanning the embedded
`GQ(2, 1)` subquadrangle. -/
@[expose] def gq21Species : Finset FermionSpecies :=
  {.dRr, .dRg, .dRb, .uLr, .uLg, .uLb, .dLr, .dLg, .dLb}

/-- Boolean predicate characterizing membership in `gq21Species`. -/
@[expose] def FermionSpecies.inGq21 : FermionSpecies → Bool
  | .dRr | .dRg | .dRb | .uLr | .uLg | .uLb | .dLr | .dLg | .dLb => true
  | _ => false

private lemma mem_gq21Species_iff (f : FermionSpecies) :
    f ∈ gq21Species ↔ f.inGq21 = true := by
  cases f <;> decide

/-- The `6` lepton-free zero-sum triads restricted to `gq21Species`. -/
@[expose] def gq21ParticleTriad (k : Fin 6) : Finset {f : FermionSpecies // f ∈ gq21Species} :=
  Finset.univ.filter fun x ↦ x.1 ∈ particleTriad ⟨k.1 + 9, by omega⟩

private instance instDecidableCollinearGq21ParticleTriad :
    DecidableRel (Collinear gq21ParticleTriad) := fun x y ↦
  decidable_of_iff (∃ k : Fin 6, x ∈ gq21ParticleTriad k ∧ y ∈ gq21ParticleTriad k) Iff.rfl

/-- `gq21Species` has `9` points and `gq21ParticleTriad` forms an embedded generalized quadrangle
`GQ(2, 1)` inside `GQ(2, 2)`. -/
theorem isGeneralizedQuadrangle_gq21ParticleTriad :
    gq21Species.card = 9 ∧ IsGeneralizedQuadrangle gq21ParticleTriad 2 1 := by
  refine ⟨by decide, ⟨⟨0, Finset.mem_univ 0⟩, fun k ↦ by revert k; decide,
    fun x ↦ by rw [card_pointPencil_eq_sum_ite]; revert x; decide,
    fun k₁ k₂ hne x hx y hy ↦ ?_, fun x k hxk ↦ ?_⟩⟩
  · have hd : ∀ (a b : Fin 6), a ≠ b → ∀ (u v : {f : FermionSpecies // f ∈ gq21Species}),
        u ∈ gq21ParticleTriad a → u ∈ gq21ParticleTriad b →
        v ∈ gq21ParticleTriad a → v ∈ gq21ParticleTriad b → u = v := by decide
    exact hd k₁ k₂ hne x y hx.1 hx.2 hy.1 hy.2
  · have hex : ∀ (u : {f : FermionSpecies // f ∈ gq21Species}) (a : Fin 6),
        u ∉ gq21ParticleTriad a →
        ∃ y ∈ gq21ParticleTriad a, Collinear gq21ParticleTriad u y ∧
          ∀ z ∈ gq21ParticleTriad a, Collinear gq21ParticleTriad u z → z = y := by decide
    obtain ⟨y, hy1, hy2, huniq⟩ := hex x k hxk
    exact ⟨y, ⟨hy1, hy2⟩, fun z ⟨hz1, hz2⟩ ↦ huniq z hz1 hz2⟩

/-- **Inner-product sign theorem for generation particle roots**:
In every generation `g : Fin 3`, let `v f` be the Euclidean root vector of
`generationParticleRoot g f`:
1. Any two `GQ(2, 1)` particle roots (`f₁, f₂ ∈ gq21Species`) satisfy `0 ≤ ⟪v f₁, v f₂⟫_ℝ`
   (taking values in `{0, 1}` when `f₁ ≠ f₂`);
2. Any two `GQ(2, 2) \ GQ(2, 1)` particle roots (`f₁, f₂ ∉ gq21Species`) satisfy
   `0 ≤ ⟪v f₁, v f₂⟫_ℝ` (taking values in `{0, 1}` when `f₁ ≠ f₂`);
3. Any root in `gq21Species` and any root outside `gq21Species` satisfy `⟪v f₁, v f₂⟫_ℝ ≤ 0`
   (taking values in `{0, -1}`, and attaining `-1` so the `15` particle roots do not have all
   non-negative pairwise inner products). -/
theorem generation_particle_inner_product_signs (g : Fin 3) :
    let v (f : FermionSpecies) : EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank) :=
      rootVec .E7 isSimplyLaced_E7 valid_E7 (finCongr numRoots_E7.symm (generationParticleRoot g f))
    (∀ f₁ ∈ gq21Species, ∀ f₂ ∈ gq21Species, 0 ≤ ⟪v f₁, v f₂⟫_ℝ) ∧
      (∀ f₁ ∉ gq21Species, ∀ f₂ ∉ gq21Species, 0 ≤ ⟪v f₁, v f₂⟫_ℝ) ∧
      (∀ f₁ ∈ gq21Species, ∀ f₂ ∉ gq21Species, ⟪v f₁, v f₂⟫_ℝ ≤ 0) ∧
      (∃ f₁ ∈ gq21Species, ∃ f₂ ∉ gq21Species, ⟪v f₁, v f₂⟫_ℝ = -1) := by
  have h1 : ∀ (g' : Fin 3) (i j : Fin 15),
      (fermionSpeciesFinEquiv.symm i).inGq21 = true →
        (fermionSpeciesFinEquiv.symm j).inGq21 = true →
          (0 : ℤ) ≤ fastRootPairing
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm j)) := by decide
  have h2 : ∀ (g' : Fin 3) (i j : Fin 15),
      (fermionSpeciesFinEquiv.symm i).inGq21 = false →
        (fermionSpeciesFinEquiv.symm j).inGq21 = false →
          (0 : ℤ) ≤ fastRootPairing
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm j)) := by decide
  have h3 : ∀ (g' : Fin 3) (i j : Fin 15),
      (fermionSpeciesFinEquiv.symm i).inGq21 = true →
        (fermionSpeciesFinEquiv.symm j).inGq21 = false →
          fastRootPairing
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm i))
            (generationParticleRoot g' (fermionSpeciesFinEquiv.symm j)) ≤ 0 := by decide
  have h4 : ∀ (g' : Fin 3),
      fastRootPairing (generationParticleRoot g' .uLr) (generationParticleRoot g' .eR) = -1 := by
    decide
  intro v
  have hinner (f₁ f₂ : FermionSpecies) :
      ⟪v f₁, v f₂⟫_ℝ =
        (fastRootPairing (generationParticleRoot g f₁) (generationParticleRoot g f₂) : ℝ) := by
    dsimp only [v]
    rw [inner_rootVec_rootVec, e7_datum_pairing_eq, e7RootPairing_eq_fastRootPairing]
  simp_rw [hinner]
  refine ⟨fun f₁ hf₁ f₂ hf₂ ↦ ?_, fun f₁ hf₁ f₂ hf₂ ↦ ?_, fun f₁ hf₁ f₂ hf₂ ↦ ?_, ?_⟩
  · have hi : (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₁)).inGq21 = true := by
      simpa [mem_gq21Species_iff] using hf₁
    have hj : (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₂)).inGq21 = true := by
      simpa [mem_gq21Species_iff] using hf₂
    have hz := h1 g (fermionSpeciesFinEquiv f₁) (fermionSpeciesFinEquiv f₂) hi hj
    simp only [Equiv.symm_apply_apply] at hz
    exact_mod_cast hz
  · have hi : (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₁)).inGq21 = false := by
      simpa [mem_gq21Species_iff] using hf₁
    have hj : (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₂)).inGq21 = false := by
      simpa [mem_gq21Species_iff] using hf₂
    have hz := h2 g (fermionSpeciesFinEquiv f₁) (fermionSpeciesFinEquiv f₂) hi hj
    simp only [Equiv.symm_apply_apply] at hz
    exact_mod_cast hz
  · have hi : (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₁)).inGq21 = true := by
      simpa [mem_gq21Species_iff] using hf₁
    have hj : (fermionSpeciesFinEquiv.symm (fermionSpeciesFinEquiv f₂)).inGq21 = false := by
      simpa [mem_gq21Species_iff] using hf₂
    have hz := h3 g (fermionSpeciesFinEquiv f₁) (fermionSpeciesFinEquiv f₂) hi hj
    simp only [Equiv.symm_apply_apply] at hz
    exact_mod_cast hz
  · exact ⟨.uLr, by decide, .eR, by decide, by exact_mod_cast h4 g⟩

end GenerationGeneralizedQuadrangle

end Papers.arxiv_2012_03933
