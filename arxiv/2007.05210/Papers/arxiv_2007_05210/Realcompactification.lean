module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Kumar Acharyya, Rakesh Bharati, Atasi
   Deb Ray, "Intrinsic characterizations of $C$-realcompact spaces", arXiv:2007.05210,
   https://arxiv.org/abs/2007.05210v1, DOI: https://doi.org/10.4995/agt.2021.13696. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2007_05210.Permanence

/-!
# The $c_c$-Realcompactification $\upsilon^c X$

This module formalizes **Theorem 2.5** of Acharyya, Bharati, and Deb Ray (*Intrinsic
characterizations of $C$-realcompact spaces*, `arXiv:2007.05210v1`):

- Construction of the $c_c$-realcompactification $\upsilon^c X$ (`UpsilonC X`) adjoining all
  maximal $c$-stable families of closed sets in $X$ with the finite intersection property and
  empty intersection (`FreeMaxCStableFamily X`);
- `isDenseEmbedding_upsilonCUnit`: the canonical inclusion $\iota : X \hookrightarrow \upsilon^c X$
  (`upsilonCUnit X`) is a dense topological embedding;
- `isCCRealcompact_upsilonC`: $\upsilon^c X$ is $c_c$-realcompact;
- `upsilonCExtend`: every continuous map $t : C(X, Y)$ into a regular $c_c$-realcompact space
  $Y$ extends to a continuous map $t^0 : C(\upsilon^c X, Y)$;
- `isCCRealcompact_iff_surjective_upsilonCUnit`: $X$ is $c_c$-realcompact if and only if
  $\upsilon^c X = X$ (i.e. `upsilonCUnit X` is surjective);
- `theorem_2_5`: combined statement of Theorem 2.5.
-/

public section

namespace Papers.arxiv_2007_05210

open Filter Set Topology TopologicalSpace

universe u v

section Construction

/-- A maximal $c$-stable family of closed subsets of $X$ having the finite intersection property
and empty total intersection. -/
@[ext]
structure FreeMaxCStableFamily (X : Type u) [TopologicalSpace X] : Type u where
  /-- The underlying family of closed subsets of $X$. -/
  carrier : Set (Set X)
  /-- Every member of the family is closed in $X$. -/
  isClosed_of_mem : ∀ F ∈ carrier, IsClosed F
  /-- The family is $c$-stable. -/
  isCStable : IsCStable X carrier
  /-- The family has the finite intersection property. -/
  hasFIP : HasFiniteInterProp X carrier
  /-- The total intersection of the family is empty. -/
  sInter_eq_empty : ⋂₀ carrier = ∅
  /-- Maximality among families of closed sets with the finite intersection property. -/
  isMaximal : ∀ 𝒢 : Set (Set X), (∀ G ∈ 𝒢, IsClosed G) → HasFiniteInterProp X 𝒢 →
    carrier ⊆ 𝒢 → 𝒢 = carrier

/-- The $c_c$-realcompactification $\upsilon^c X$, formed by adjoining all free maximal $c$-stable
families of closed subsets of $X$ with the finite intersection property. -/
abbrev UpsilonC (X : Type u) [TopologicalSpace X] : Type u :=
  X ⊕ FreeMaxCStableFamily X

/-- The canonical embedding $\iota : X \to \upsilon^c X$. -/
@[expose] def upsilonCUnit (X : Type u) [TopologicalSpace X] : X → UpsilonC X :=
  Sum.inl

variable {X : Type u} [TopologicalSpace X]

/-- The maximal $c$-stable FIP family $\mathcal{G}^p$ associated with $p \in \upsilon^c X$. -/
def upsilonCFamily (p : UpsilonC X) : Set (Set X) :=
  match p with
  | Sum.inl x => {F : Set X | IsClosed F ∧ x ∈ F}
  | Sum.inr 𝒢 => 𝒢.carrier

lemma upsilonCFamily_isClosed (p : UpsilonC X) {F : Set X} (hF : F ∈ upsilonCFamily p) :
    IsClosed F := by
  cases p with
  | inl x => exact hF.1
  | inr 𝒢 => exact 𝒢.isClosed_of_mem F hF

lemma upsilonCFamily_isCStable (p : UpsilonC X) : IsCStable X (upsilonCFamily p) := by
  rw [isCStable_iff]
  cases p with
  | inl x =>
    intro f
    refine ⟨closure {x}, ⟨isClosed_closure, subset_closure rfl⟩, ?_⟩
    refine (Set.finite_singleton ((f x : ℝ))).isBounded.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hfy : f y ∈ closure (f '' ({x} : Set X)) :=
      image_closure_subset_closure_image f.continuous ⟨y, hy, rfl⟩
    rw [Set.image_singleton, (isClosed_discrete ({f x} : Set ℤ)).closure_eq,
      Set.mem_singleton_iff] at hfy
    simp [hfy]
  | inr 𝒢 => exact (isCStable_iff (X := X)).mp 𝒢.isCStable

lemma upsilonCFamily_hasFIP (p : UpsilonC X) : HasFiniteInterProp X (upsilonCFamily p) := by
  rw [hasFiniteInterProp_iff]
  cases p with
  | inl x =>
    intro s hs
    exact ⟨x, Set.mem_iInter₂.mpr fun F hFs ↦ (hs hFs).2⟩
  | inr 𝒢 => exact (hasFiniteInterProp_iff (X := X)).mp 𝒢.hasFIP

lemma freeMax_insert (𝒢₀ : FreeMaxCStableFamily X) {G : Set X} (hGcl : IsClosed G)
    (hinter : ∀ A ∈ 𝒢₀.carrier, (A ∩ G).Nonempty) : G ∈ 𝒢₀.carrier := by
  have hp_fip := (hasFiniteInterProp_iff (X := X)).mp 𝒢₀.hasFIP
  have heq := 𝒢₀.isMaximal (insert G 𝒢₀.carrier)
    (fun Z hZ ↦ by
      rcases Set.mem_insert_iff.mp hZ with rfl | hZ
      · exact hGcl
      · exact 𝒢₀.isClosed_of_mem Z hZ)
    ((hasFiniteInterProp_iff (X := X)).mpr fun s hs ↦ by
      classical
      let s' := s.erase G
      have hs' : (↑s' : Set (Set X)) ⊆ 𝒢₀.carrier := fun Z hZ ↦
        (Set.mem_insert_iff.mp (hs (Finset.mem_of_mem_erase hZ))).resolve_left
          (Finset.ne_of_mem_erase hZ)
      by_cases hGs : G ∈ s
      · have hfin_mem : (⋂ Z ∈ s', Z) ∈ 𝒢₀.carrier := by
          have heq' := 𝒢₀.isMaximal (insert (⋂ Z ∈ s', Z) 𝒢₀.carrier)
            (fun W hW ↦ by
              rcases Set.mem_insert_iff.mp hW with rfl | hW
              · exact isClosed_biInter fun Z hZ ↦ 𝒢₀.isClosed_of_mem Z (hs' hZ)
              · exact 𝒢₀.isClosed_of_mem W hW)
            ((hasFiniteInterProp_iff (X := X)).mpr fun t ht ↦ by
              let t' := t.erase (⋂ Z ∈ s', Z)
              have ht' : (↑t' : Set (Set X)) ⊆ 𝒢₀.carrier := fun W hW ↦
                (Set.mem_insert_iff.mp (ht (Finset.mem_of_mem_erase hW))).resolve_left
                  (Finset.ne_of_mem_erase hW)
              obtain ⟨x, hx⟩ := hp_fip (s' ∪ t') (by
                rw [Finset.coe_union]; exact Set.union_subset hs' ht')
              refine ⟨x, Set.mem_iInter₂.mpr fun W hWt ↦ ?_⟩
              by_cases hWeq : W = ⋂ Z ∈ s', Z
              · subst hWeq
                exact Set.mem_iInter₂.mpr fun Z hZs' ↦
                  Set.mem_iInter₂.mp hx Z (Finset.mem_union_left _ hZs')
              · exact Set.mem_iInter₂.mp hx W
                  (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hWeq, hWt⟩)))
            (Set.subset_insert _ _)
          exact heq' ▸ Set.mem_insert _ _
        obtain ⟨x, hx1, hx2⟩ := hinter _ hfin_mem
        refine ⟨x, Set.mem_iInter₂.mpr fun Z hZs ↦ ?_⟩
        by_cases hZG : Z = G
        · exact hZG ▸ hx2
        · exact Set.mem_iInter₂.mp hx1 Z (Finset.mem_erase.mpr ⟨hZG, hZs⟩)
      · exact hp_fip s fun Z hZ ↦
          (Set.mem_insert_iff.mp (hs hZ)).resolve_left fun hZG ↦ hGs (hZG ▸ hZ))
    (Set.subset_insert G _)
  exact heq ▸ Set.mem_insert G _

lemma upsilonCFamily_superset (p : UpsilonC X) {A B : Set X}
    (hA : A ∈ upsilonCFamily p) (hBcl : IsClosed B) (hAB : A ⊆ B) :
    B ∈ upsilonCFamily p := by
  cases p with
  | inl x => exact ⟨hBcl, hAB hA.2⟩
  | inr 𝒢₀ =>
    refine freeMax_insert 𝒢₀ hBcl fun C hC ↦ ?_
    obtain ⟨x, hx⟩ := (hasFiniteInterProp_iff (X := X)).mp 𝒢₀.hasFIP ({A, C} : Finset _) (by
      intro Z hZ
      simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl <;> assumption)
    refine ⟨x, Set.mem_iInter₂.mp hx C (by simp), hAB (Set.mem_iInter₂.mp hx A (by simp))⟩

lemma upsilonCFamily_inter (p : UpsilonC X) {A B : Set X}
    (hA : A ∈ upsilonCFamily p) (hB : B ∈ upsilonCFamily p) :
    A ∩ B ∈ upsilonCFamily p := by
  cases p with
  | inl x => exact ⟨hA.1.inter hB.1, ⟨hA.2, hB.2⟩⟩
  | inr 𝒢₀ =>
    refine freeMax_insert 𝒢₀ ((𝒢₀.isClosed_of_mem A hA).inter (𝒢₀.isClosed_of_mem B hB))
      fun C hC ↦ ?_
    obtain ⟨x, hx⟩ := (hasFiniteInterProp_iff (X := X)).mp 𝒢₀.hasFIP ({A, B, C} : Finset _) (by
      intro Z hZ
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption)
    exact ⟨x, Set.mem_iInter₂.mp hx C (by simp),
      ⟨Set.mem_iInter₂.mp hx A (by simp), Set.mem_iInter₂.mp hx B (by simp)⟩⟩

lemma upsilonCFamily_union_mem (p : UpsilonC X) {B₁ B₂ : Set X}
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hU : B₁ ∪ B₂ ∈ upsilonCFamily p) :
    B₁ ∈ upsilonCFamily p ∨ B₂ ∈ upsilonCFamily p := by
  cases p with
  | inl x =>
    rcases hU.2 with hx1 | hx2
    · exact Or.inl ⟨hB₁, hx1⟩
    · exact Or.inr ⟨hB₂, hx2⟩
  | inr 𝒢₀ =>
    by_contra hneither
    push Not at hneither
    obtain ⟨h1, h2⟩ := hneither
    have hex1 : ∃ A₁ ∈ 𝒢₀.carrier, Disjoint A₁ B₁ := by
      by_contra hall; push Not at hall
      exact h1 (freeMax_insert 𝒢₀ hB₁ fun A hA ↦ Set.not_disjoint_iff_nonempty_inter.mp (hall A hA))
    have hex2 : ∃ A₂ ∈ 𝒢₀.carrier, Disjoint A₂ B₂ := by
      by_contra hall; push Not at hall
      exact h2 (freeMax_insert 𝒢₀ hB₂ fun A hA ↦ Set.not_disjoint_iff_nonempty_inter.mp (hall A hA))
    obtain ⟨A₁, hA₁, hd₁⟩ := hex1
    obtain ⟨A₂, hA₂, hd₂⟩ := hex2
    obtain ⟨x, hx⟩ := (hasFiniteInterProp_iff (X := X)).mp 𝒢₀.hasFIP
      ({A₁, A₂, B₁ ∪ B₂} : Finset _) (by
        intro Z hZ
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hZ
        rcases hZ with rfl | rfl | rfl <;> assumption)
    have hx1 : x ∈ A₁ := Set.mem_iInter₂.mp hx A₁ (by simp)
    have hx2 : x ∈ A₂ := Set.mem_iInter₂.mp hx A₂ (by simp)
    have hxU : x ∈ B₁ ∪ B₂ := Set.mem_iInter₂.mp hx (B₁ ∪ B₂) (by simp)
    rcases hxU with hxB₁ | hxB₂
    · exact Set.disjoint_left.mp hd₁ hx1 hxB₁
    · exact Set.disjoint_left.mp hd₂ hx2 hxB₂

lemma upsilonCFamily_univ (p : UpsilonC X) : Set.univ ∈ upsilonCFamily p := by
  obtain ⟨F₀, hF₀, _⟩ := (isCStable_iff (X := X)).mp (upsilonCFamily_isCStable p)
    ⟨fun _ ↦ 0, continuous_const⟩
  exact upsilonCFamily_superset p hF₀ isClosed_univ (Set.subset_univ _)

/-- Extension $\bar{F} = \{p \in \upsilon^c X : F \in \mathcal{G}^p\}$ of a closed subset
$F \subseteq X$ to $\upsilon^c X$. -/
def upsilonCBar (F : Set X) : Set (UpsilonC X) :=
  {p : UpsilonC X | F ∈ upsilonCFamily p}

lemma upsilonCBar_empty : upsilonCBar (∅ : Set X) = ∅ := by
  ext p
  simp only [upsilonCBar, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hemp
  obtain ⟨x, hx⟩ := (hasFiniteInterProp_iff (X := X)).mp (upsilonCFamily_hasFIP p)
    {∅} (by simp [Finset.coe_singleton, hemp])
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_empty_iff_false] at hx

lemma upsilonCBar_univ : upsilonCBar (Set.univ : Set X) = Set.univ := by
  ext p
  simp [upsilonCBar, upsilonCFamily_univ p]

lemma upsilonCBar_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    upsilonCBar (A ∪ B) = upsilonCBar A ∪ upsilonCBar B := by
  ext p
  simp only [upsilonCBar, Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨upsilonCFamily_union_mem p hA hB, fun h ↦ ?_⟩
  rcases h with h1 | h2
  · exact upsilonCFamily_superset p h1 (hA.union hB) Set.subset_union_left
  · exact upsilonCFamily_superset p h2 (hA.union hB) Set.subset_union_right

lemma upsilonCBar_inter {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    upsilonCBar (A ∩ B) = upsilonCBar A ∩ upsilonCBar B := by
  ext p
  simp only [upsilonCBar, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨upsilonCFamily_superset p h hA Set.inter_subset_left,
      upsilonCFamily_superset p h hB Set.inter_subset_right⟩,
    fun ⟨h1, h2⟩ ↦ upsilonCFamily_inter p h1 h2⟩

/-- The topology on $\upsilon^c X$ generated by the closed basis $\{\bar{F} : F \text{ closed in }
X\}$. -/
instance instTopologicalSpaceUpsilonC : TopologicalSpace (UpsilonC X) :=
  TopologicalSpace.generateFrom
    {U : Set (UpsilonC X) | ∃ F : Set X, IsClosed F ∧ (upsilonCBar F)ᶜ = U}

lemma isClosed_upsilonCBar {F : Set X} (hF : IsClosed F) : IsClosed (upsilonCBar F) := by
  rw [← isOpen_compl_iff]
  exact isOpen_generateFrom_of_mem ⟨F, hF, rfl⟩

lemma isClosed_upsilonC_iff_eq_sInter (K : Set (UpsilonC X)) :
    IsClosed K ↔ K = ⋂ F ∈ {F : Set X | IsClosed F ∧ K ⊆ upsilonCBar F}, upsilonCBar F := by
  constructor
  · intro hK
    let 𝒞 : Set (Set (UpsilonC X)) :=
      {M : Set (UpsilonC X) | ∃ 𝒜 : Set (Set X), (∀ F ∈ 𝒜, IsClosed F) ∧
        M = ⋂ F ∈ 𝒜, upsilonCBar F}
    have huniv_𝒞 : (Set.univ : Set (UpsilonC X)) ∈ 𝒞 :=
      ⟨∅, by simp, by simp⟩
    have hunion_𝒞 : ∀ M₁ ∈ 𝒞, ∀ M₂ ∈ 𝒞, M₁ ∪ M₂ ∈ 𝒞 := by
      rintro _ ⟨𝒜₁, h𝒜₁, rfl⟩ _ ⟨𝒜₂, h𝒜₂, rfl⟩
      refine ⟨{A ∪ B | (A ∈ 𝒜₁) (B ∈ 𝒜₂)}, ?_, ?_⟩
      · rintro _ ⟨A, hA, B, hB, rfl⟩
        exact (h𝒜₁ A hA).union (h𝒜₂ B hB)
      · ext p
        simp only [Set.mem_union, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · rintro (h1 | h2) _ ⟨A, hA, B, hB, rfl⟩
          · rw [upsilonCBar_union (h𝒜₁ A hA) (h𝒜₂ B hB)]
            exact Or.inl (h1 A hA)
          · rw [upsilonCBar_union (h𝒜₁ A hA) (h𝒜₂ B hB)]
            exact Or.inr (h2 B hB)
        · intro hall
          by_cases h1 : ∀ A ∈ 𝒜₁, p ∈ upsilonCBar A
          · exact Or.inl h1
          · push Not at h1
            obtain ⟨A₀, hA₀, hpA₀⟩ := h1
            refine Or.inr fun B hB ↦ ?_
            have hmem := hall (A₀ ∪ B) ⟨A₀, hA₀, B, hB, rfl⟩
            rw [upsilonCBar_union (h𝒜₁ A₀ hA₀) (h𝒜₂ B hB)] at hmem
            exact hmem.resolve_left hpA₀
    have hsInter_𝒞 : ∀ ℳ : Set (Set (UpsilonC X)), (∀ M ∈ ℳ, M ∈ 𝒞) → ⋂₀ ℳ ∈ 𝒞 := by
      intro ℳ hℳ
      choose 𝒜 h𝒜 hM using fun M (hM : M ∈ ℳ) ↦ hℳ M hM
      refine ⟨⋃ M : ℳ, 𝒜 M.1 M.2, ?_, ?_⟩
      · rintro F hF
        rw [Set.mem_iUnion] at hF
        obtain ⟨M, hFM⟩ := hF
        exact h𝒜 M.1 M.2 F hFM
      · ext p
        refine ⟨fun hp ↦ Set.mem_iInter.mpr fun F ↦ Set.mem_iInter.mpr fun hF ↦ ?_,
          fun hp ↦ Set.mem_sInter.mpr fun M hMℳ ↦ ?_⟩
        · rw [Set.mem_iUnion] at hF
          obtain ⟨M, hFM⟩ := hF
          have hpM : p ∈ M.1 := Set.mem_sInter.mp hp M.1 M.2
          rw [hM M.1 M.2, Set.mem_iInter] at hpM
          exact Set.mem_iInter.mp (hpM F) hFM
        · rw [hM M hMℳ, Set.mem_iInter]
          intro F
          rw [Set.mem_iInter]
          intro hFM
          have hpF := Set.mem_iInter.mp hp F
          exact Set.mem_iInter.mp hpF (Set.mem_iUnion.mpr ⟨⟨M, hMℳ⟩, hFM⟩)
    have hopen_𝒞 : ∀ U : Set (UpsilonC X), IsOpen U → Uᶜ ∈ 𝒞 := by
      intro U hU
      induction hU with
      | basic U hUS =>
        obtain ⟨F, hF, rfl⟩ := hUS
        rw [compl_compl]
        exact ⟨{F}, by simp [hF], by simp⟩
      | univ =>
        rw [Set.compl_univ]
        exact ⟨{∅}, by simp, by simp [upsilonCBar_empty]⟩
      | inter U V _ _ ihU ihV =>
        rw [Set.compl_inter]
        exact hunion_𝒞 Uᶜ ihU Vᶜ ihV
      | sUnion 𝒮 _ ih𝒮 =>
        rw [Set.compl_sUnion]
        refine hsInter_𝒞 (compl '' 𝒮) ?_
        rintro _ ⟨U, hUS, rfl⟩
        exact ih𝒮 U hUS
    have hK_𝒞 : K ∈ 𝒞 := by
      have hKc : Kᶜᶜ ∈ 𝒞 := hopen_𝒞 Kᶜ hK.isOpen_compl
      rwa [compl_compl] at hKc
    obtain ⟨𝒜, h𝒜_cl, hK_eq⟩ := hK_𝒞
    subst hK_eq
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hp F ⟨_, hsub⟩ ↦ hsub (Set.mem_iInter₂.mpr hp), fun hp F hF ↦ ?_⟩
    exact hp F ⟨h𝒜_cl F hF, fun q hq ↦ Set.mem_iInter₂.mp hq F hF⟩
  · intro heq
    rw [heq]
    exact isClosed_biInter fun F hF ↦ isClosed_upsilonCBar hF.1

lemma preimage_upsilonCUnit_upsilonCBar {F : Set X} (hF : IsClosed F) :
    upsilonCUnit X ⁻¹' upsilonCBar F = F := by
  ext x
  change F ∈ {G : Set X | IsClosed G ∧ x ∈ G} ↔ x ∈ F
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hF, hx⟩⟩

lemma closure_upsilonCUnit_image {F : Set X} (hF : IsClosed F) :
    closure (upsilonCUnit X '' F) = upsilonCBar F := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ (isClosed_upsilonCBar hF)
    rintro _ ⟨x, hxF, rfl⟩
    exact ⟨hF, hxF⟩
  · intro p hp
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨U, hUV, hUo, hpU⟩ := mem_nhds_iff.mp hV
    have hUc_cl : IsClosed Uᶜ := hUo.isClosed_compl
    rw [isClosed_upsilonC_iff_eq_sInter] at hUc_cl
    have hp_not : p ∉ Uᶜ := not_not.mpr hpU
    rw [hUc_cl, Set.mem_iInter] at hp_not
    push Not at hp_not
    obtain ⟨G, hpG⟩ := hp_not
    rw [Set.mem_iInter] at hpG
    push Not at hpG
    obtain ⟨⟨hGcl, hUcG⟩, hpG⟩ := hpG
    have hnot_sub : ¬ (F ⊆ G) := fun hFG ↦ hpG (upsilonCFamily_superset p hp hGcl hFG)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨x, hxF, hxG⟩ := hnot_sub
    have hx_not_bar : upsilonCUnit X x ∉ upsilonCBar G := by
      rw [← Set.mem_preimage, preimage_upsilonCUnit_upsilonCBar hGcl]
      exact hxG
    have hxU : upsilonCUnit X x ∈ U := by
      by_contra hxUc
      exact hx_not_bar (hUcG hxUc)
    exact ⟨upsilonCUnit X x, hUV hxU, ⟨x, hxF, rfl⟩⟩

end Construction

section Properties

variable {X : Type u} [TopologicalSpace X]

/-- The canonical inclusion `upsilonCUnit X : X → UpsilonC X` is continuous. -/
theorem continuous_upsilonCUnit : Continuous (upsilonCUnit X) := by
  rw [continuous_iff_isClosed]
  intro K hK
  rw [isClosed_upsilonC_iff_eq_sInter] at hK
  rw [hK, Set.preimage_iInter]
  refine isClosed_iInter fun F ↦ ?_
  rw [Set.preimage_iInter]
  refine isClosed_iInter fun hF ↦ ?_
  rw [preimage_upsilonCUnit_upsilonCBar hF.1]
  exact hF.1

/-- The canonical inclusion `upsilonCUnit X : X → UpsilonC X` is a dense topological embedding. -/
theorem isDenseEmbedding_upsilonCUnit : IsDenseEmbedding (upsilonCUnit X) := by
  refine ⟨⟨?_, ?_⟩, Sum.inl_injective⟩
  · rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm continuous_upsilonCUnit.continuousAt.tendsto.le_comap
      (le_nhds_iff.mpr fun U hxU hUo ↦ ?_)
    have hnot_bar : upsilonCUnit X x ∉ upsilonCBar Uᶜ := by
      rw [← Set.mem_preimage, preimage_upsilonCUnit_upsilonCBar hUo.isClosed_compl]
      exact not_not.mpr hxU
    refine Filter.mem_comap.mpr ⟨(upsilonCBar Uᶜ)ᶜ,
      (isClosed_upsilonCBar hUo.isClosed_compl).isOpen_compl.mem_nhds hnot_bar, fun y hy ↦ ?_⟩
    by_contra hyU
    have hy_bar : upsilonCUnit X y ∈ upsilonCBar Uᶜ := by
      rw [← Set.mem_preimage, preimage_upsilonCUnit_upsilonCBar hUo.isClosed_compl]
      exact hyU
    exact hy hy_bar
  · intro p
    rw [← Set.image_univ, closure_upsilonCUnit_image isClosed_univ, upsilonCBar_univ]
    trivial

lemma existsUnique_preimage_singleton_mem (f : C(X, ℤ)) (p : UpsilonC X) :
    ∃! n : ℤ, f ⁻¹' {n} ∈ upsilonCFamily p := by
  classical
  have hp_fip := (hasFiniteInterProp_iff (X := X)).mp (upsilonCFamily_hasFIP p)
  obtain ⟨F₀, hF₀, hbnd⟩ := (isCStable_iff (X := X)).mp (upsilonCFamily_isCStable p) f
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hbnd
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hF₀_cov : F₀ ⊆ ⋃ n ∈ S, f ⁻¹' {n} := by
    intro x hxF₀
    have hball := Metric.mem_closedBall.mp (hR ⟨x, hxF₀, rfl⟩)
    rw [dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    dsimp only at hball
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    refine ⟨f x, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have h1 : ((-(N : ℤ) : ℤ) : ℝ) ≤ (f x : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast]
        linarith [hball.1, hN]
      exact Int.cast_le.mp h1
    · have h2 : (f x : ℝ) ≤ ((N : ℤ) : ℝ) := by
        rw [Int.cast_natCast]
        linarith [hball.2, hN]
      exact Int.cast_le.mp h2
  have hunion_mem : (⋃ n ∈ S, f ⁻¹' {n}) ∈ upsilonCFamily p :=
    upsilonCFamily_superset p hF₀
      (S.finite_toSet.isClosed_biUnion fun n _ ↦ (isClosed_discrete {n}).preimage f.continuous)
      hF₀_cov
  have hex_n : ∃ n ∈ S, f ⁻¹' {n} ∈ upsilonCFamily p := by
    clear hF₀_cov
    revert hunion_mem
    induction S using Finset.induction_on with
    | empty =>
      intro hunion_mem
      have hemp : (⋃ n ∈ (∅ : Finset ℤ), f ⁻¹' {n}) = ∅ := by simp
      rw [hemp] at hunion_mem
      obtain ⟨x, hx⟩ := hp_fip {∅} (by simp [Finset.coe_singleton, hunion_mem])
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_empty_iff_false] at hx
    | @insert a S' ha ih =>
      intro hunion_mem
      have hunion_eq : (⋃ n ∈ insert a S', f ⁻¹' {n}) = f ⁻¹' {a} ∪ ⋃ n ∈ S', f ⁻¹' {n} := by
        ext x; simp
      rw [hunion_eq] at hunion_mem
      have hcl1 : IsClosed (f ⁻¹' {a}) := (isClosed_discrete {a}).preimage f.continuous
      have hcl2 : IsClosed (⋃ n ∈ S', f ⁻¹' {n}) :=
        S'.finite_toSet.isClosed_biUnion fun n _ ↦ (isClosed_discrete {n}).preimage f.continuous
      rcases upsilonCFamily_union_mem p hcl1 hcl2 hunion_mem with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a S', h1⟩
      · obtain ⟨n, hn, hmem⟩ := ih h2
        exact ⟨n, Finset.mem_insert_of_mem hn, hmem⟩
  obtain ⟨n, _, hn_mem⟩ := hex_n
  refine ⟨n, hn_mem, fun m hm_mem ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := hp_fip ({f ⁻¹' {m}, f ⁻¹' {n}} : Finset _) (by
    intro Z hZ
    simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl <;> assumption)
  have hx1 : f x = m := Set.mem_iInter₂.mp hx (f ⁻¹' {m}) (by simp)
  have hx2 : f x = n := Set.mem_iInter₂.mp hx (f ⁻¹' {n}) (by simp)
  exact hne (hx1.symm.trans hx2)

/-- Every continuous integer-valued function $f \in C(X, \mathbb{Z})$ extends continuously to
$\upsilon^c X$. -/
noncomputable def upsilonCIntExtend (f : C(X, ℤ)) : C(UpsilonC X, ℤ) :=
  ⟨fun p ↦ Classical.choose (existsUnique_preimage_singleton_mem f p), by
    classical
    refine continuous_discrete_rng.mpr fun n ↦ ?_
    have hpre : (fun p ↦ Classical.choose (existsUnique_preimage_singleton_mem f p)) ⁻¹' {n} =
        (upsilonCBar (f ⁻¹' {n}ᶜ))ᶜ := by
      ext p
      have hp_fip := (hasFiniteInterProp_iff (X := X)).mp (upsilonCFamily_hasFIP p)
      have hfExt : f ⁻¹' {Classical.choose (existsUnique_preimage_singleton_mem f p)} ∈
          upsilonCFamily p :=
        (Classical.choose_spec (existsUnique_preimage_singleton_mem f p)).1
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, upsilonCBar,
        Set.mem_ofPred_eq]
      constructor
      · intro h_eq hcompl
        rw [← h_eq] at hcompl
        obtain ⟨x, hx⟩ := hp_fip
          ({f ⁻¹' {Classical.choose (existsUnique_preimage_singleton_mem f p)}, f ⁻¹' {n}ᶜ} :
            Finset _)
          (by
            intro Z hZ
            simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
            rcases hZ with hZ | hZ
            · rw [hZ]; exact hfExt
            · rw [hZ, ← h_eq]; exact hcompl)
        have hx1 : x ∈ f ⁻¹' {Classical.choose (existsUnique_preimage_singleton_mem f p)} :=
          Set.mem_iInter₂.mp hx _ (by simp)
        have hx2 : x ∈ f ⁻¹' {n}ᶜ := Set.mem_iInter₂.mp hx (f ⁻¹' {n}ᶜ) (by simp)
        exact hx2 (h_eq ▸ hx1)
      · intro hnot
        have huniv : f ⁻¹' {n} ∪ f ⁻¹' {n}ᶜ ∈ upsilonCFamily p := by
          rw [← Set.preimage_union, Set.union_compl_self, Set.preimage_univ]
          exact upsilonCFamily_univ p
        have hcl1 : IsClosed (f ⁻¹' {n}) := (isClosed_discrete {n}).preimage f.continuous
        have hcl2 : IsClosed (f ⁻¹' {n}ᶜ) := (isClosed_discrete {n}ᶜ).preimage f.continuous
        have hmem1 : f ⁻¹' {n} ∈ upsilonCFamily p :=
          (upsilonCFamily_union_mem p hcl1 hcl2 huniv).resolve_right hnot
        obtain ⟨x, hx⟩ := hp_fip
          ({f ⁻¹' {Classical.choose (existsUnique_preimage_singleton_mem f p)}, f ⁻¹' {n}} :
            Finset _)
          (by
            intro Z hZ
            simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
            rcases hZ with hZ | hZ
            · rw [hZ]; exact hfExt
            · rw [hZ]; exact hmem1)
        have hx1 : f x = Classical.choose (existsUnique_preimage_singleton_mem f p) :=
          Set.mem_iInter₂.mp hx
            (f ⁻¹' {Classical.choose (existsUnique_preimage_singleton_mem f p)}) (by simp)
        have hx2 : f x = n := Set.mem_iInter₂.mp hx (f ⁻¹' {n}) (by simp)
        exact hx1.symm.trans hx2
    rw [hpre]
    exact (isClosed_upsilonCBar ((isClosed_discrete {n}ᶜ).preimage f.continuous)).isOpen_compl⟩

lemma upsilonCIntExtend_spec (f : C(X, ℤ)) (p : UpsilonC X) :
    f ⁻¹' {upsilonCIntExtend f p} ∈ upsilonCFamily p :=
  (Classical.choose_spec (existsUnique_preimage_singleton_mem f p)).1

lemma upsilonCIntExtend_upsilonCUnit (f : C(X, ℤ)) (x : X) :
    upsilonCIntExtend f (upsilonCUnit X x) = f x :=
  (upsilonCIntExtend_spec f (upsilonCUnit X x)).2.symm

/-- The extension $\upsilon^c X$ is $c_c$-realcompact. -/
theorem isCCRealcompact_upsilonC : IsCCRealcompact (UpsilonC X) := by
  rw [isCCRealcompact_iff]
  intro ℱ hℱ_cl hℱ_stable hℱ_fip
  rw [isCStable_iff] at hℱ_stable
  rw [hasFiniteInterProp_iff] at hℱ_fip
  let ℱ₀ : Set (Set X) :=
    {F : Set X | IsClosed F ∧ ∃ K ∈ ℱ, K ⊆ upsilonCBar F}
  have hℱ₀_cl : ∀ F ∈ ℱ₀, IsClosed F := fun _ hF ↦ hF.1
  have hℱ₀_fip : HasFiniteInterProp X ℱ₀ := by
    rw [hasFiniteInterProp_iff]
    intro s hs
    classical
    choose K hKℱ hKsub using fun F (hF : F ∈ s) ↦ (hs hF).2
    obtain ⟨p, hp⟩ := hℱ_fip (s.attach.image fun F : {F : Set X // F ∈ s} ↦ K F.1 F.2) (by
      simp only [Finset.coe_image]
      rintro _ ⟨F, _, rfl⟩; exact hKℱ F.1 F.2)
    have hp_all : ∀ F (hFs : F ∈ s), F ∈ upsilonCFamily p := by
      intro F hFs
      have hpK : p ∈ K F hFs :=
        Set.mem_iInter₂.mp hp (K F hFs)
          (Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨F, hFs⟩))
      exact hKsub F hFs hpK
    have hinter_mem : (⋂ F ∈ s, F) ∈ upsilonCFamily p := by
      clear hs hp hKℱ hKsub K
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
        exact upsilonCFamily_univ p
      | @insert F s' hF ih =>
        rw [Finset.set_biInter_insert]
        exact upsilonCFamily_inter p (hp_all F (Finset.mem_insert_self F s'))
          (ih fun G hGs' ↦ hp_all G (Finset.mem_insert_of_mem hGs'))
    obtain ⟨x, hx⟩ := (hasFiniteInterProp_iff (X := X)).mp (upsilonCFamily_hasFIP p)
      ({⋂ F ∈ s, F} : Finset _) (by simp [Finset.coe_singleton, hinter_mem])
    refine ⟨x, ?_⟩
    simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left] using hx
  have hℱ₀_stable : IsCStable X ℱ₀ := by
    rw [isCStable_iff]
    intro f
    obtain ⟨K, hKℱ, hbnd⟩ := hℱ_stable (upsilonCIntExtend f)
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hbnd
    obtain ⟨N, hN⟩ := exists_nat_gt R
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let F : Set X := ⋃ n ∈ S, f ⁻¹' {n}
    have hFcl : IsClosed F :=
      S.finite_toSet.isClosed_biUnion fun n _ ↦ (isClosed_discrete {n}).preimage f.continuous
    have hKsub : K ⊆ upsilonCBar F := by
      intro p hpK
      have hball := Metric.mem_closedBall.mp (hR ⟨p, hpK, rfl⟩)
      rw [dist_zero_right, Real.norm_eq_abs, abs_le] at hball
      dsimp only at hball
      have hnS : upsilonCIntExtend f p ∈ S := by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have h1 : ((-(N : ℤ) : ℤ) : ℝ) ≤ (upsilonCIntExtend f p : ℝ) := by
            rw [Int.cast_neg, Int.cast_natCast]
            linarith [hball.1, hN]
          exact Int.cast_le.mp h1
        · have h2 : (upsilonCIntExtend f p : ℝ) ≤ ((N : ℤ) : ℝ) := by
            rw [Int.cast_natCast]
            linarith [hball.2, hN]
          exact Int.cast_le.mp h2
      exact upsilonCFamily_superset p (upsilonCIntExtend_spec f p) hFcl
        (Set.subset_biUnion_of_mem (u := fun n ↦ f ⁻¹' {n}) hnS)
    refine ⟨F, ⟨hFcl, K, hKℱ, hKsub⟩, ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨x, hxF, rfl⟩
    simp only [F, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at hxF
    obtain ⟨n, hnS, rfl⟩ := hxF
    rw [Finset.mem_Icc] at hnS
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    dsimp only
    refine ⟨?_, ?_⟩
    · have h1 : ((-(N : ℤ) : ℤ) : ℝ) ≤ (f x : ℝ) := Int.cast_le.mpr hnS.1
      rwa [Int.cast_neg, Int.cast_natCast] at h1
    · have h2 : (f x : ℝ) ≤ ((N : ℤ) : ℝ) := Int.cast_le.mpr hnS.2
      rwa [Int.cast_natCast] at h2
  let P : Set (Set (Set X)) :=
    {𝒢 | ℱ₀ ⊆ 𝒢 ∧ (∀ G ∈ 𝒢, IsClosed G) ∧ HasFiniteInterProp X 𝒢}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ 𝒢 ∈ c, 𝒢 ⊆ ub := by
    intro c hcP hch ⟨𝒢₀, h𝒢₀⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun 𝒢 h𝒢 ↦ Set.subset_sUnion_of_mem h𝒢⟩
    · exact (hcP h𝒢₀).1.trans (Set.subset_sUnion_of_mem h𝒢₀)
    · rintro G ⟨𝒢, h𝒢, hG⟩
      exact (hcP h𝒢).2.1 G hG
    · rw [hasFiniteInterProp_iff]
      intro s hs
      classical
      have hex_top : ∃ 𝒢_top ∈ c, ∀ B ∈ s, B ∈ 𝒢_top := by
        revert hs
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨𝒢₀, h𝒢₀, fun _ hB ↦ by simp at hB⟩
        | @insert B s' _ ihs =>
          intro hs
          have hs1 : (↑s' : Set (Set X)) ⊆ ⋃₀ c := by
            intro Z hZ
            exact hs (Finset.mem_insert_of_mem hZ)
          obtain ⟨𝒢₁, h𝒢₁c, h𝒢₁⟩ := ihs hs1
          have hB_mem : B ∈ ⋃₀ c := hs (Finset.mem_insert_self B s')
          obtain ⟨𝒢₂, h𝒢₂c, hB₂⟩ := hB_mem
          rcases hch.total h𝒢₁c h𝒢₂c with h12 | h21
          · refine ⟨𝒢₂, h𝒢₂c, fun Z hZ ↦ ?_⟩
            rcases Finset.mem_insert.mp hZ with rfl | hZ'
            · exact hB₂
            · exact h12 (h𝒢₁ Z hZ')
          · refine ⟨𝒢₁, h𝒢₁c, fun Z hZ ↦ ?_⟩
            rcases Finset.mem_insert.mp hZ with rfl | hZ'
            · exact h21 hB₂
            · exact h𝒢₁ Z hZ'
      obtain ⟨𝒢_top, h𝒢_top_c, h_all⟩ := hex_top
      exact (hasFiniteInterProp_iff (X := X)).mp (hcP h𝒢_top_c).2.2 s fun Z hZ ↦ h_all Z hZ
  obtain ⟨ℳ, hℱ₀ℳ, hℳP, hℳ_max⟩ := zorn_subset_nonempty P hchain ℱ₀ ⟨Subset.rfl, hℱ₀_cl, hℱ₀_fip⟩
  obtain ⟨_, hℳ_cl, hℳ_fip⟩ := hℳP
  have hℳ_stable : IsCStable X ℳ := by
    rw [isCStable_iff]
    intro f
    obtain ⟨F, hF, hbnd⟩ := (isCStable_iff (X := X)).mp hℱ₀_stable f
    exact ⟨F, hℱ₀ℳ hF, hbnd⟩
  have hℳ_maximal : ∀ 𝒢 : Set (Set X), (∀ G ∈ 𝒢, IsClosed G) → HasFiniteInterProp X 𝒢 →
      ℳ ⊆ 𝒢 → 𝒢 = ℳ :=
    fun 𝒢 h𝒢_cl h𝒢_fip hsub ↦
      Subset.antisymm (hℳ_max ⟨hℱ₀ℳ.trans hsub, h𝒢_cl, h𝒢_fip⟩ hsub) hsub
  have hex_p : ∃ p : UpsilonC X, ℳ ⊆ upsilonCFamily p := by
    by_cases hemp : (⋂₀ ℳ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      refine ⟨upsilonCUnit X x, fun F hF ↦ ⟨hℳ_cl F hF, Set.mem_sInter.mp hx F hF⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      let 𝒢_free : FreeMaxCStableFamily X :=
        { carrier := ℳ
          isClosed_of_mem := hℳ_cl
          isCStable := hℳ_stable
          hasFIP := hℳ_fip
          sInter_eq_empty := hemp
          isMaximal := hℳ_maximal }
      exact ⟨Sum.inr 𝒢_free, Subset.rfl⟩
  obtain ⟨p, hpℳ⟩ := hex_p
  refine ⟨p, Set.mem_sInter.mpr fun K hKℱ ↦ ?_⟩
  have hKcl := hℱ_cl K hKℱ
  rw [isClosed_upsilonC_iff_eq_sInter] at hKcl
  rw [hKcl, Set.mem_iInter]
  intro F
  rw [Set.mem_iInter]
  rintro ⟨hFcl, hKsub⟩
  exact hpℳ (hℱ₀ℳ ⟨hFcl, K, hKℱ, hKsub⟩)

lemma exists_upsilonCExtend_point {Y : Type v} [TopologicalSpace Y]
    (hY : IsCCRealcompact Y) (t : C(X, Y)) (𝒢 : FreeMaxCStableFamily X) :
    ∃ y : Y, ∀ G : Set Y, IsClosed G → t ⁻¹' G ∈ upsilonCFamily (Sum.inr 𝒢) → y ∈ G := by
  let ℋ : Set (Set Y) :=
    {G : Set Y | IsClosed G ∧ t ⁻¹' G ∈ upsilonCFamily (Sum.inr 𝒢)}
  have hℋ_cl : ∀ G ∈ ℋ, IsClosed G := fun _ hG ↦ hG.1
  have hℋ_stable : IsCStable Y ℋ := by
    rw [isCStable_iff]
    intro g
    obtain ⟨F, hF, hbnd⟩ :=
      (isCStable_iff (X := X)).mp (upsilonCFamily_isCStable (Sum.inr 𝒢)) (g.comp t)
    let G : Set Y := closure (t '' F)
    have hGcl : IsClosed G := isClosed_closure
    have hFsub : F ⊆ t ⁻¹' G := fun x hxF ↦ subset_closure ⟨x, hxF, rfl⟩
    have hGℋ : G ∈ ℋ :=
      ⟨hGcl, upsilonCFamily_superset (Sum.inr 𝒢) hF (hGcl.preimage t.continuous) hFsub⟩
    refine ⟨G, hGℋ, ?_⟩
    have himg_sub : (fun y : Y ↦ (g y : ℝ)) '' G ⊆
        (fun x : X ↦ ((g.comp t) x : ℝ)) '' F := by
      rintro _ ⟨y, hyG, rfl⟩
      have hy_cl : g y ∈ closure (g '' (t '' F)) :=
        image_closure_subset_closure_image g.continuous ⟨y, hyG, rfl⟩
      rw [(isClosed_discrete _).closure_eq] at hy_cl
      obtain ⟨_, ⟨x, hxF, rfl⟩, hgy⟩ := hy_cl
      exact ⟨x, hxF, congrArg Int.cast hgy⟩
    exact hbnd.subset himg_sub
  have hℋ_fip : HasFiniteInterProp Y ℋ := by
    rw [hasFiniteInterProp_iff]
    intro s hs
    classical
    let s' : Finset (Set X) := s.image fun G ↦ t ⁻¹' G
    have hs'_sub : (↑s' : Set (Set X)) ⊆ upsilonCFamily (Sum.inr 𝒢) := by
      dsimp only [s']
      simp only [Finset.coe_image]
      rintro _ ⟨G, hGs, rfl⟩
      exact (hs hGs).2
    obtain ⟨x, hx⟩ :=
      (hasFiniteInterProp_iff (X := X)).mp (upsilonCFamily_hasFIP (Sum.inr 𝒢)) s' hs'_sub
    refine ⟨t x, Set.mem_iInter₂.mpr fun G hGs ↦ ?_⟩
    exact Set.mem_iInter₂.mp hx (t ⁻¹' G) (Finset.mem_image_of_mem _ hGs)
  obtain ⟨y, hy⟩ := (isCCRealcompact_iff Y).mp hY ℋ hℋ_cl hℋ_stable hℋ_fip
  exact ⟨y, fun G hGcl hGmem ↦ Set.mem_sInter.mp hy G ⟨hGcl, hGmem⟩⟩

/-- Universal continuous extension property of $\upsilon^c X$: every continuous map
$t : C(X, Y)$ into a regular $c_c$-realcompact space $Y$ extends to a continuous map
$t^0 : C(\upsilon^c X, Y)$. -/
@[expose] noncomputable def upsilonCExtend {Y : Type v} [TopologicalSpace Y] [RegularSpace Y]
    (hY : IsCCRealcompact Y) (t : C(X, Y)) : C(UpsilonC X, Y) :=
  ⟨fun p ↦
    match p with
    | Sum.inl x => t x
    | Sum.inr 𝒢 => Classical.choose (exists_upsilonCExtend_point hY t 𝒢), by
    classical
    let t₀ : UpsilonC X → Y := fun p ↦
      match p with
      | Sum.inl x => t x
      | Sum.inr 𝒢 => Classical.choose (exists_upsilonCExtend_point hY t 𝒢)
    have ht₀_spec : ∀ (p : UpsilonC X) (G : Set Y),
        IsClosed G → t ⁻¹' G ∈ upsilonCFamily p → t₀ p ∈ G := by
      intro p G hGcl hGmem
      cases p with
      | inl x => exact hGmem.2
      | inr 𝒢 => exact Classical.choose_spec (exists_upsilonCExtend_point hY t 𝒢) G hGcl hGmem
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    rw [ContinuousAt]
    intro W hW
    rw [Filter.mem_map]
    obtain ⟨V, ⟨hVnhds, hVcl⟩, hVW⟩ := (closed_nhds_basis (t₀ p)).mem_iff.mp hW
    obtain ⟨U, hUV, hUo, hpU⟩ := mem_nhds_iff.mp hVnhds
    have hUc_not : t ⁻¹' Uᶜ ∉ upsilonCFamily p := by
      intro hmem
      have htp := ht₀_spec p Uᶜ hUo.isClosed_compl hmem
      exact htp hpU
    let O : Set (UpsilonC X) := (upsilonCBar (t ⁻¹' Uᶜ))ᶜ
    have hOo : IsOpen O :=
      (isClosed_upsilonCBar (hUo.isClosed_compl.preimage t.continuous)).isOpen_compl
    have hpO : p ∈ O := hUc_not
    refine Filter.mem_of_superset (hOo.mem_nhds hpO) fun q hqO ↦ hVW ?_
    have hq_not_Uc : t ⁻¹' Uᶜ ∉ upsilonCFamily q := hqO
    have huniv : t ⁻¹' Uᶜ ∪ t ⁻¹' V ∈ upsilonCFamily q := by
      have heq : Uᶜ ∪ V = Set.univ := by
        ext y
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
        by_cases hy : y ∈ U
        · exact Or.inr (hUV hy)
        · exact Or.inl hy
      rw [← Set.preimage_union, heq, Set.preimage_univ]
      exact upsilonCFamily_univ q
    have hq_V : t ⁻¹' V ∈ upsilonCFamily q :=
      (upsilonCFamily_union_mem q (hUo.isClosed_compl.preimage t.continuous)
        (hVcl.preimage t.continuous) huniv).resolve_left hq_not_Uc
    exact ht₀_spec q V hVcl hq_V⟩

theorem upsilonCExtend_upsilonCUnit {Y : Type v} [TopologicalSpace Y] [RegularSpace Y]
    (hY : IsCCRealcompact Y) (t : C(X, Y)) (x : X) :
    upsilonCExtend hY t (upsilonCUnit X x) = t x :=
  rfl

/-- A topological space $X$ is $c_c$-realcompact if and only if $\upsilon^c X = X$ (i.e., the
canonical embedding `upsilonCUnit X : X → UpsilonC X` is surjective). -/
theorem isCCRealcompact_iff_surjective_upsilonCUnit :
    IsCCRealcompact X ↔ Function.Surjective (upsilonCUnit X) := by
  constructor
  · intro hX p
    cases p with
    | inl x => exact ⟨x, rfl⟩
    | inr 𝒢 =>
      exfalso
      obtain ⟨x, hx⟩ := (isCCRealcompact_iff X).mp hX 𝒢.carrier 𝒢.isClosed_of_mem
        𝒢.isCStable 𝒢.hasFIP
      rw [𝒢.sInter_eq_empty] at hx
      exact hx
  · intro hsurj
    have heq : Set.range (upsilonCUnit X) = Set.univ := hsurj.range_eq
    let e : X ≃ₜ UpsilonC X :=
      ((Topology.IsEmbedding.mk isDenseEmbedding_upsilonCUnit.isInducing
        Sum.inl_injective).toHomeomorph).trans
        ((Homeomorph.setCongr heq).trans (Homeomorph.Set.univ (UpsilonC X)))
    rw [isCCRealcompact_iff]
    intro ℱ hℱ_cl hℱ_stable hℱ_fip
    rw [isCStable_iff] at hℱ_stable
    rw [hasFiniteInterProp_iff] at hℱ_fip
    let ℱ' : Set (Set (UpsilonC X)) := {G : Set (UpsilonC X) | ∃ F ∈ ℱ, e '' F = G}
    have hℱ'_cl : ∀ G ∈ ℱ', IsClosed G := by
      rintro _ ⟨F, hF, rfl⟩
      exact (e.isClosed_image (s := F)).mpr (hℱ_cl F hF)
    have hℱ'_stable : IsCStable (UpsilonC X) ℱ' := by
      rw [isCStable_iff]
      intro f
      obtain ⟨F, hF, hbnd⟩ := hℱ_stable (f.comp ⟨e, e.continuous⟩)
      refine ⟨e '' F, ⟨F, hF, rfl⟩, ?_⟩
      have heq' : (fun p : UpsilonC X ↦ (f p : ℝ)) '' (e '' F) =
          (fun x : X ↦ (f (e x) : ℝ)) '' F := by
        ext r; simp
      rwa [heq']
    have hℱ'_fip : HasFiniteInterProp (UpsilonC X) ℱ' := by
      rw [hasFiniteInterProp_iff]
      intro s hs
      classical
      choose F hF hFeq using fun G (hG : G ∈ s) ↦ hs hG
      obtain ⟨x, hx⟩ := hℱ_fip (s.attach.image fun G : {G : Set (UpsilonC X) // G ∈ s} ↦
        F G.1 G.2) (by
        simp only [Finset.coe_image]
        rintro _ ⟨G, _, rfl⟩; exact hF G.1 G.2)
      refine ⟨e x, Set.mem_iInter₂.mpr fun G hGs ↦ ?_⟩
      rw [← hFeq G hGs]
      exact ⟨x, Set.mem_iInter₂.mp hx (F G hGs)
        (Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨G, hGs⟩)), rfl⟩
    obtain ⟨p, hp⟩ := (isCCRealcompact_iff (UpsilonC X)).mp isCCRealcompact_upsilonC
      ℱ' hℱ'_cl hℱ'_stable hℱ'_fip
    refine ⟨e.symm p, Set.mem_sInter.mpr fun F hF ↦ ?_⟩
    obtain ⟨x, hxF, hx_eq⟩ := Set.mem_sInter.mp hp (e '' F) ⟨F, hF, rfl⟩
    have : e.symm p = x := e.symm_apply_eq.mpr hx_eq.symm
    rwa [this]

/-- **Theorem 2.5**: Every topological space $X$ embeds densely into the $c_c$-realcompact space
$\upsilon^c X$, every continuous map from $X$ into a regular $c_c$-realcompact space $Y$
extends continuously to $\upsilon^c X$, and $X$ is $c_c$-realcompact if and only if
`upsilonCUnit X` is surjective. -/
theorem theorem_2_5 :
    IsDenseEmbedding (upsilonCUnit X) ∧
    IsCCRealcompact (UpsilonC X) ∧
    (∀ (Y : Type v) [TopologicalSpace Y] [RegularSpace Y],
      IsCCRealcompact Y → ∀ t : C(X, Y),
        ∃ t₀ : C(UpsilonC X, Y), ∀ x : X, t₀ (upsilonCUnit X x) = t x) ∧
    (IsCCRealcompact X ↔ Function.Surjective (upsilonCUnit X)) :=
  ⟨isDenseEmbedding_upsilonCUnit,
   isCCRealcompact_upsilonC,
   fun _ _ _ hY t ↦ ⟨upsilonCExtend hY t, upsilonCExtend_upsilonCUnit hY t⟩,
   isCCRealcompact_iff_surjective_upsilonCUnit⟩

end Properties

end Papers.arxiv_2007_05210
