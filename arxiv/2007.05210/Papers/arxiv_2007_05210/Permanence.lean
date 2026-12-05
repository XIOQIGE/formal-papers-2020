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

public import «Papers».arxiv_2007_05210.Basic

/-!
# Permanence Properties of $c_c$-Realcompact Spaces

This module formalizes **Theorem 2.4** of Acharyya, Bharati, and Deb Ray (*Intrinsic
characterizations of $C$-realcompact spaces*, `arXiv:2007.05210v1`):

1. Every compact space is $c_c$-realcompact (`theorem_2_4_1`);
2. Every pseudocompact $c_c$-realcompact space is compact (`theorem_2_4_2`);
3. Every closed subspace of a $c_c$-realcompact space is $c_c$-realcompact (`theorem_2_4_3`);
4. Any product of $c_c$-realcompact spaces is $c_c$-realcompact (`theorem_2_4_4`);
5. If $X = E \cup F$ with $E$ compact and $F$ $\mathbb{Z}$-embedded and $c_c$-realcompact, then
   $X$ is $c_c$-realcompact (`theorem_2_4_5`);
6. Every $\mathbb{Z}$-embedded $c_c$-realcompact subset of a Hausdorff space is closed
   (`theorem_2_4_6`).
-/

public section

namespace Papers.arxiv_2007_05210

open Filter Set Topology TopologicalSpace

section ZEmbeddedDef

/-- A subset $F \subseteq X$ is *$\mathbb{Z}$-embedded* in $X$ if every continuous integer-valued
function $h \in C(F, \mathbb{Z})$ extends to a continuous integer-valued function
$\tilde{h} \in C(X, \mathbb{Z})$. -/
def IsZEmbedded (X : Type*) [TopologicalSpace X] (F : Set X) : Prop :=
  ∀ h : C(F, ℤ), ∃ g : C(X, ℤ), ∀ y : F, g y = h y

@[simp, grind =]
theorem isZEmbedded_iff {X : Type*} [TopologicalSpace X] {F : Set X} :
    IsZEmbedded X F ↔ ∀ h : C(F, ℤ), ∃ g : C(X, ℤ), ∀ y : F, g y = h y :=
  Iff.rfl

end ZEmbeddedDef

section Theorem24

/-- **Theorem 2.4 (1)**: Every compact topological space is $c_c$-realcompact. -/
theorem theorem_2_4_1 (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    IsCCRealcompact X := by
  rw [isCCRealcompact_iff]
  intro ℱ hℱ_cl _ hℱ_fip
  rw [hasFiniteInterProp_iff] at hℱ_fip
  obtain ⟨x, hx⟩ := IsCompact.inter_iInter_nonempty (s := Set.univ) isCompact_univ
    (fun (F : {F : Set X // F ∈ ℱ}) ↦ F.1)
    (fun F ↦ hℱ_cl F.1 F.2)
    fun s ↦ by
      classical
      obtain ⟨x, hx⟩ := hℱ_fip (s.image Subtype.val)
        (by simp only [Finset.coe_image]; rintro _ ⟨a, _, rfl⟩; exact a.2)
      refine ⟨x, Set.mem_univ x, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
      exact Set.mem_iInter₂.mp hx a.1 (Finset.mem_image_of_mem _ ha)
  refine ⟨x, Set.mem_sInter.mpr fun F hF ↦ ?_⟩
  exact Set.mem_iInter.mp hx.2 ⟨F, hF⟩

/-- **Theorem 2.4 (2)**: Every pseudocompact $c_c$-realcompact space is compact. -/
theorem theorem_2_4_2 (X : Type*) [TopologicalSpace X]
    (hps : IsPseudocompact X) (hcc : IsCCRealcompact X) :
    CompactSpace X := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · exact Finite.compactSpace
  · refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
    classical
    by_contra hno
    push Not at hno
    let ℱ : Set (Set X) := Set.range fun i : ι ↦ (U i)ᶜ
    have hℱ_cl : ∀ F ∈ ℱ, IsClosed F := by
      rintro _ ⟨i, rfl⟩
      exact (hUo i).isClosed_compl
    have hℱ_stable : IsCStable X ℱ := by
      rw [isCStable_iff]
      intro f
      obtain ⟨x₀⟩ := hne
      have hex_i : ∃ i : ι, x₀ ∈ U i := by
        have hx := hcov (Set.mem_univ x₀)
        simpa only [Set.mem_iUnion] using hx
      obtain ⟨i₀, _⟩ := hex_i
      refine ⟨(U i₀)ᶜ, ⟨i₀, rfl⟩, (hps.isBounded_range (intToRealMap X f)).subset ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, intToRealMap_apply X f x⟩
    have hℱ_fip : HasFiniteInterProp X ℱ := by
      rw [hasFiniteInterProp_iff]
      intro s hs
      choose i hi using fun F (hF : F ∈ s) ↦ hs hF
      let t : Finset ι := s.attach.image fun F : {F : Set X // F ∈ s} ↦ i F.1 F.2
      have hnot_cov : ¬ (Set.univ ⊆ ⋃ j ∈ t, U j) := hno t
      rw [Set.not_subset] at hnot_cov
      obtain ⟨x, _, hx_not⟩ := hnot_cov
      simp only [Set.mem_iUnion, not_exists] at hx_not
      refine ⟨x, Set.mem_iInter₂.mpr fun F hFs ↦ ?_⟩
      rw [← hi F hFs, Set.mem_compl_iff]
      exact hx_not (i F hFs) (Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨F, hFs⟩))
    rw [isCCRealcompact_iff] at hcc
    obtain ⟨x, hx⟩ := hcc ℱ hℱ_cl hℱ_stable hℱ_fip
    have hx_cov := hcov (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨i, hxi⟩ := hx_cov
    exact Set.mem_sInter.mp hx (U i)ᶜ ⟨i, rfl⟩ hxi

/-- **Theorem 2.4 (3)**: Every closed subspace of a $c_c$-realcompact space is
$c_c$-realcompact. -/
theorem theorem_2_4_3 {X : Type*} [TopologicalSpace X] (hX : IsCCRealcompact X)
    {Y : Set X} (hY : IsClosed Y) :
    IsCCRealcompact Y := by
  rw [isCCRealcompact_iff] at hX ⊢
  intro ℱ hℱ_cl hℱ_stable hℱ_fip
  rw [isCStable_iff] at hℱ_stable
  rw [hasFiniteInterProp_iff] at hℱ_fip
  let ι : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ℱ' : Set (Set X) := {G : Set X | ∃ F ∈ ℱ, Subtype.val '' F = G}
  have hℱ'_cl : ∀ G ∈ ℱ', IsClosed G := by
    rintro _ ⟨F, hF, rfl⟩
    exact hY.isClosedEmbedding_subtypeVal.isClosedMap F (hℱ_cl F hF)
  have hℱ'_stable : IsCStable X ℱ' := by
    rw [isCStable_iff]
    intro f
    obtain ⟨F, hF, hbnd⟩ := hℱ_stable (f.comp ι)
    refine ⟨Subtype.val '' F, ⟨F, hF, rfl⟩, ?_⟩
    have heq : (fun x : X ↦ (f x : ℝ)) '' (Subtype.val '' F) =
        (fun y : Y ↦ ((f.comp ι) y : ℝ)) '' F := by
      ext r; simp [ι]
    rwa [heq]
  have hℱ'_fip : HasFiniteInterProp X ℱ' := by
    rw [hasFiniteInterProp_iff]
    intro s hs
    classical
    choose F hF hFeq using fun G (hG : G ∈ s) ↦ hs hG
    obtain ⟨y, hy⟩ := hℱ_fip (s.attach.image fun G : {G : Set X // G ∈ s} ↦ F G.1 G.2) (by
      simp only [Finset.coe_image]
      rintro _ ⟨G, _, rfl⟩; exact hF G.1 G.2)
    refine ⟨(y : X), Set.mem_iInter₂.mpr fun G hGs ↦ ?_⟩
    rw [← hFeq G hGs]
    refine ⟨y, ?_, rfl⟩
    exact Set.mem_iInter₂.mp hy (F G hGs) (Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨G, hGs⟩))
  obtain ⟨x, hx⟩ := hX ℱ' hℱ'_cl hℱ'_stable hℱ'_fip
  obtain ⟨F₀, hF₀, _⟩ := hℱ_stable ⟨fun _ ↦ 0, continuous_const⟩
  obtain ⟨y₀, _, hy₀⟩ := Set.mem_sInter.mp hx (Subtype.val '' F₀) ⟨F₀, hF₀, rfl⟩
  subst hy₀
  refine ⟨y₀, Set.mem_sInter.mpr fun F hF ↦ ?_⟩
  obtain ⟨y, hyF, hy_eq⟩ := Set.mem_sInter.mp hx (Subtype.val '' F) ⟨F, hF, rfl⟩
  exact Subtype.ext hy_eq ▸ hyF

/-- **Theorem 2.4 (4)**: The product of any family of $c_c$-realcompact spaces is
$c_c$-realcompact. -/
theorem theorem_2_4_4 {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hX : ∀ i, IsCCRealcompact (X i)) :
    IsCCRealcompact (∀ i, X i) := by
  classical
  rw [isCCRealcompact_iff]
  intro ℱ hℱ_cl hℱ_stable hℱ_fip
  rw [isCStable_iff] at hℱ_stable
  rw [hasFiniteInterProp_iff] at hℱ_fip
  let P : Set (Set (Set (∀ i, X i))) :=
    {𝒢 | ℱ ⊆ 𝒢 ∧ (∀ G ∈ 𝒢, IsClosed G) ∧ HasFiniteInterProp (∀ i, X i) 𝒢}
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
          have hs1 : (↑s' : Set (Set (∀ i, X i))) ⊆ ⋃₀ c := by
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
      exact (hasFiniteInterProp_iff (X := ∀ i, X i)).mp (hcP h𝒢_top_c).2.2 s
        fun Z hZ ↦ h_all Z hZ
  obtain ⟨ℳ, hℱℳ, hℳP, hℳ_max⟩ := zorn_subset_nonempty P hchain ℱ
    ⟨Subset.rfl, hℱ_cl, (hasFiniteInterProp_iff (X := ∀ i, X i)).mpr hℱ_fip⟩
  obtain ⟨_, hℳ_cl, hℳ_fip⟩ := hℳP
  rw [hasFiniteInterProp_iff] at hℳ_fip
  have hℳ_stable : IsCStable (∀ i, X i) ℳ := by
    rw [isCStable_iff]
    intro f
    obtain ⟨F, hF, hbnd⟩ := hℱ_stable f
    exact ⟨F, hℱℳ hF, hbnd⟩
  rw [isCStable_iff] at hℳ_stable
  have hℳ_insert : ∀ G : Set (∀ i, X i), IsClosed G →
      (∀ A ∈ ℳ, (A ∩ G).Nonempty) → G ∈ ℳ := by
    intro G hGcl hinter
    have hP' : insert G ℳ ∈ P := by
      refine ⟨hℱℳ.trans (Set.subset_insert G ℳ), ?_, ?_⟩
      · intro Z hZ
        rcases Set.mem_insert_iff.mp hZ with rfl | hZ
        · exact hGcl
        · exact hℳ_cl Z hZ
      · rw [hasFiniteInterProp_iff]
        intro s hs
        classical
        let s' := s.erase G
        have hs' : (↑s' : Set (Set (∀ i, X i))) ⊆ ℳ := by
          intro Z hZ
          have hZs : Z ∈ s := Finset.mem_of_mem_erase hZ
          have hZne : Z ≠ G := Finset.ne_of_mem_erase hZ
          exact (Set.mem_insert_iff.mp (hs hZs)).resolve_left hZne
        by_cases hGs : G ∈ s
        · have hfin_mem : (⋂ Z ∈ s', Z) ∈ ℳ := by
            have hcl_inter : IsClosed (⋂ Z ∈ s', Z) :=
              isClosed_biInter fun Z hZ ↦ hℳ_cl Z (hs' hZ)
            have hsub : insert (⋂ Z ∈ s', Z) ℳ ∈ P := by
              refine ⟨hℱℳ.trans (Set.subset_insert _ ℳ), ?_, ?_⟩
              · intro W hW
                rcases Set.mem_insert_iff.mp hW with rfl | hW
                · exact hcl_inter
                · exact hℳ_cl W hW
              · rw [hasFiniteInterProp_iff]
                intro t ht
                let t' := t.erase (⋂ Z ∈ s', Z)
                have ht' : (↑t' : Set (Set (∀ i, X i))) ⊆ ℳ := by
                  intro W hW
                  exact (Set.mem_insert_iff.mp (ht (Finset.mem_of_mem_erase hW))).resolve_left
                    (Finset.ne_of_mem_erase hW)
                obtain ⟨x, hx⟩ := hℳ_fip (s' ∪ t') (by
                  rw [Finset.coe_union]; exact Set.union_subset hs' ht')
                refine ⟨x, Set.mem_iInter₂.mpr fun W hWt ↦ ?_⟩
                by_cases hWeq : W = ⋂ Z ∈ s', Z
                · subst hWeq
                  exact Set.mem_iInter₂.mpr fun Z hZs' ↦
                    Set.mem_iInter₂.mp hx Z (Finset.mem_union_left _ hZs')
                · exact Set.mem_iInter₂.mp hx W
                    (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hWeq, hWt⟩))
            exact (hℳ_max hsub (Set.subset_insert _ ℳ)) (Set.mem_insert _ ℳ)
          obtain ⟨x, hx1, hx2⟩ := hinter _ hfin_mem
          refine ⟨x, Set.mem_iInter₂.mpr fun Z hZs ↦ ?_⟩
          by_cases hZG : Z = G
          · exact hZG ▸ hx2
          · exact Set.mem_iInter₂.mp hx1 Z (Finset.mem_erase.mpr ⟨hZG, hZs⟩)
        · exact hℳ_fip s fun Z hZ ↦
            (Set.mem_insert_iff.mp (hs hZ)).resolve_left fun hZG ↦ hGs (hZG ▸ hZ)
    exact (hℳ_max hP' (Set.subset_insert G ℳ)) (Set.mem_insert G ℳ)
  have hℳ_superset : ∀ {A B : Set (∀ i, X i)}, A ∈ ℳ → IsClosed B → A ⊆ B → B ∈ ℳ := by
    intro A B hA hBcl hAB
    refine hℳ_insert B hBcl fun C hC ↦ ?_
    obtain ⟨x, hx⟩ := hℳ_fip ({A, C} : Finset _) (by
      intro Z hZ
      simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl <;> assumption)
    refine ⟨x, Set.mem_iInter₂.mp hx C (by simp), hAB (Set.mem_iInter₂.mp hx A (by simp))⟩
  have hℳ_union : ∀ {B₁ B₂ : Set (∀ i, X i)}, IsClosed B₁ → IsClosed B₂ →
      B₁ ∪ B₂ ∈ ℳ → B₁ ∈ ℳ ∨ B₂ ∈ ℳ := by
    intro B₁ B₂ hB₁ hB₂ hU
    by_contra hneither
    push Not at hneither
    obtain ⟨h1, h2⟩ := hneither
    have hex1 : ∃ A₁ ∈ ℳ, Disjoint A₁ B₁ := by
      by_contra hall; push Not at hall
      exact h1 (hℳ_insert B₁ hB₁ fun A hA ↦ Set.not_disjoint_iff_nonempty_inter.mp (hall A hA))
    have hex2 : ∃ A₂ ∈ ℳ, Disjoint A₂ B₂ := by
      by_contra hall; push Not at hall
      exact h2 (hℳ_insert B₂ hB₂ fun A hA ↦ Set.not_disjoint_iff_nonempty_inter.mp (hall A hA))
    obtain ⟨A₁, hA₁, hd₁⟩ := hex1
    obtain ⟨A₂, hA₂, hd₂⟩ := hex2
    obtain ⟨x, hx⟩ := hℳ_fip ({A₁, A₂, B₁ ∪ B₂} : Finset _) (by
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
  let ℳ_coord : ∀ i : ι, Set (Set (X i)) :=
    fun i ↦ {G : Set (X i) | IsClosed G ∧ (fun x : ∀ j, X j ↦ x i) ⁻¹' G ∈ ℳ}
  have hx_coord : ∀ i : ι, (⋂₀ (ℳ_coord i)).Nonempty := by
    intro i
    refine (isCCRealcompact_iff (X i)).mp (hX i) (ℳ_coord i) (fun _ hG ↦ hG.1) ?_ ?_
    · rw [isCStable_iff]
      intro g
      let πᵢ : C(∀ j, X j, X i) := ⟨fun x ↦ x i, continuous_apply i⟩
      obtain ⟨F, hFℳ, hbnd⟩ := hℳ_stable (g.comp πᵢ)
      let G : Set (X i) := closure ((fun x : ∀ j, X j ↦ x i) '' F)
      have hGcl : IsClosed G := isClosed_closure
      have hFsub : F ⊆ (fun x : ∀ j, X j ↦ x i) ⁻¹' G := fun x hxF ↦ subset_closure ⟨x, hxF, rfl⟩
      have hGℳ : G ∈ ℳ_coord i :=
        ⟨hGcl, hℳ_superset hFℳ (hGcl.preimage (continuous_apply i)) hFsub⟩
      refine ⟨G, hGℳ, ?_⟩
      have himg_sub : (fun y : X i ↦ (g y : ℝ)) '' G ⊆
          (fun x : ∀ j, X j ↦ ((g.comp πᵢ) x : ℝ)) '' F := by
        rintro _ ⟨y, hyG, rfl⟩
        have hy_cl : g y ∈ closure (g '' ((fun x : ∀ j, X j ↦ x i) '' F)) :=
          image_closure_subset_closure_image g.continuous ⟨y, hyG, rfl⟩
        rw [(isClosed_discrete _).closure_eq] at hy_cl
        obtain ⟨_, ⟨x, hxF, rfl⟩, hgy⟩ := hy_cl
        exact ⟨x, hxF, congrArg Int.cast hgy⟩
      exact hbnd.subset himg_sub
    · rw [hasFiniteInterProp_iff]
      intro s hs
      classical
      let s' : Finset (Set (∀ j, X j)) := s.image fun G ↦ (fun x ↦ x i) ⁻¹' G
      obtain ⟨x, hx⟩ := hℳ_fip s' (by
        intro Z hZ
        rw [Finset.mem_coe, Finset.mem_image] at hZ
        obtain ⟨G, hGs, rfl⟩ := hZ
        exact (hs hGs).2)
      refine ⟨x i, Set.mem_iInter₂.mpr fun G hGs ↦ ?_⟩
      exact Set.mem_iInter₂.mp hx ((fun z ↦ z i) ⁻¹' G) (Finset.mem_image_of_mem _ hGs)
  choose x hx using hx_coord
  refine ⟨x, Set.mem_sInter.mpr fun F hF ↦ ?_⟩
  have hFℳ : F ∈ ℳ := hℱℳ hF
  by_contra hxF
  have hopen : IsOpen Fᶜ := (hℳ_cl F hFℳ).isOpen_compl
  rw [isOpen_pi_iff] at hopen
  obtain ⟨I, u, hu, hsub⟩ := hopen x hxF
  have hF_cov : F ⊆ ⋃ i ∈ I, (fun z : ∀ j, X j ↦ z i) ⁻¹' (u i)ᶜ := by
    intro z hzF
    by_contra hnot_cov
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, not_exists, not_not] at hnot_cov
    exact hsub hnot_cov hzF
  have hunion_mem : (⋃ i ∈ I, (fun z : ∀ j, X j ↦ z i) ⁻¹' (u i)ᶜ) ∈ ℳ :=
    hℳ_superset hFℳ (I.finite_toSet.isClosed_biUnion fun i hi ↦
      (hu i hi).1.isClosed_compl.preimage (continuous_apply i)) hF_cov
  have hex_i : ∃ i ∈ I, (fun z : ∀ j, X j ↦ z i) ⁻¹' (u i)ᶜ ∈ ℳ := by
    clear hF_cov hsub
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hunion_mem
      obtain ⟨z, hz⟩ := hℳ_fip {∅} (by simp [Finset.coe_singleton, hunion_mem])
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_empty_iff_false] at hz
    | @insert i I' hi ih =>
      rw [Finset.set_biUnion_insert] at hunion_mem
      have hcl1 : IsClosed ((fun z : ∀ j, X j ↦ z i) ⁻¹' (u i)ᶜ) :=
        (hu i (Finset.mem_insert_self i I')).1.isClosed_compl.preimage (continuous_apply i)
      have hcl2 : IsClosed (⋃ j ∈ I', (fun z : ∀ k, X k ↦ z j) ⁻¹' (u j)ᶜ) :=
        I'.finite_toSet.isClosed_biUnion fun j hj ↦
          (hu j (Finset.mem_insert_of_mem hj)).1.isClosed_compl.preimage (continuous_apply j)
      rcases hℳ_union hcl1 hcl2 hunion_mem with h1 | h2
      · exact ⟨i, Finset.mem_insert_self i I', h1⟩
      · obtain ⟨j, hj, hmem⟩ := ih (fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)) h2
        exact ⟨j, Finset.mem_insert_of_mem hj, hmem⟩
  obtain ⟨i, hiI, hmem_i⟩ := hex_i
  have hmem_coord : (u i)ᶜ ∈ ℳ_coord i :=
    ⟨(hu i hiI).1.isClosed_compl, hmem_i⟩
  exact Set.mem_sInter.mp (hx i) (u i)ᶜ hmem_coord (hu i hiI).2

/-- **Theorem 2.4 (5)**: If $X = E \cup F$ where $E$ is compact and $F$ is
$\mathbb{Z}$-embedded and $c_c$-realcompact, then $X$ is $c_c$-realcompact. -/
theorem theorem_2_4_5 {X : Type*} [TopologicalSpace X] {E F : Set X}
    (hcov : E ∪ F = Set.univ) (hE : IsCompact E)
    (hFz : IsZEmbedded X F) (hFcc : IsCCRealcompact F) :
    IsCCRealcompact X := by
  rw [isCCRealcompact_iff] at hFcc ⊢
  rw [isZEmbedded_iff] at hFz
  intro 𝒢 h𝒢_cl h𝒢_stable h𝒢_fip
  rw [isCStable_iff] at h𝒢_stable
  rw [hasFiniteInterProp_iff] at h𝒢_fip
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hE_disj : E ∩ ⋂₀ 𝒢 = ∅ := by rw [hemp, Set.inter_empty]
  have hE_cov : E ⊆ ⋃ G ∈ 𝒢, Gᶜ := by
    intro x hxE
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hnot
    have : x ∈ E ∩ ⋂₀ 𝒢 := ⟨hxE, Set.mem_sInter.mpr hnot⟩
    rw [hE_disj] at this
    exact this
  obtain ⟨s₀, hs₀, hfs₀, hEs₀⟩ := hE.elim_finite_subcover_image
    (fun G hG ↦ (h𝒢_cl G hG).isOpen_compl) hE_cov
  let G₀ : Set X := ⋂ G ∈ s₀, G
  have hG₀_cl : IsClosed G₀ := isClosed_biInter fun G hG ↦ h𝒢_cl G (hs₀ hG)
  have hG₀_sub_F : G₀ ⊆ F := by
    intro x hxG₀
    have hx_not_E : x ∉ E := by
      intro hxE
      obtain ⟨G, hGs₀, hxGc⟩ := Set.mem_iUnion₂.mp (hEs₀ hxE)
      exact hxGc (Set.mem_iInter₂.mp hxG₀ G hGs₀)
    have hx_univ : x ∈ E ∪ F := hcov ▸ Set.mem_univ x
    exact hx_univ.resolve_left hx_not_E
  let ℋ : Set (Set F) := {H : Set F | ∃ G ∈ 𝒢, ((↑) : F → X) ⁻¹' (G ∩ G₀) = H}
  have hℋ_cl : ∀ H ∈ ℋ, IsClosed H := by
    rintro _ ⟨G, hG, rfl⟩
    exact ((h𝒢_cl G hG).inter hG₀_cl).preimage continuous_subtype_val
  have hℋ_stable : IsCStable F ℋ := by
    rw [isCStable_iff]
    intro h
    obtain ⟨g, hg⟩ := hFz h
    obtain ⟨G, hG, hbnd⟩ := h𝒢_stable g
    refine ⟨((↑) : F → X) ⁻¹' (G ∩ G₀), ⟨G, hG, rfl⟩, hbnd.subset ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(y : X), hy.1, by simp [hg y]⟩
  have hℋ_fip : HasFiniteInterProp F ℋ := by
    rw [hasFiniteInterProp_iff]
    intro t ht
    classical
    choose G hG hGeq using fun H (hH : H ∈ t) ↦ ht hH
    obtain ⟨x, hx⟩ := h𝒢_fip (hfs₀.toFinset ∪ t.attach.image fun H : {H : Set ↑F // H ∈ t} ↦
      G H.1 H.2) (by
      rw [Finset.coe_union, Finset.coe_image]
      refine Set.union_subset ?_ ?_
      · simpa only [Finite.coe_toFinset] using hs₀
      · rintro _ ⟨H, _, rfl⟩
        exact hG H.1 H.2)
    have hxG₀ : x ∈ G₀ := Set.mem_iInter₂.mpr fun K hKs₀ ↦
      Set.mem_iInter₂.mp hx K (Finset.mem_union_left _ (hfs₀.mem_toFinset.mpr hKs₀))
    have hxF : x ∈ F := hG₀_sub_F hxG₀
    refine ⟨⟨x, hxF⟩, Set.mem_iInter₂.mpr fun H hHt ↦ ?_⟩
    rw [← hGeq H hHt]
    refine ⟨?_, hxG₀⟩
    exact Set.mem_iInter₂.mp hx (G H hHt)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach t ⟨H, hHt⟩)))
  obtain ⟨y, hy⟩ := hFcc ℋ hℋ_cl hℋ_stable hℋ_fip
  have hy_all : (y : X) ∈ ⋂₀ 𝒢 := by
    rw [Set.mem_sInter]
    intro G hG
    have hmem := Set.mem_sInter.mp hy (((↑) : F → X) ⁻¹' (G ∩ G₀)) ⟨G, hG, rfl⟩
    exact hmem.1
  rw [hemp] at hy_all
  exact hy_all

/-- **Theorem 2.4 (6)**: A $\mathbb{Z}$-embedded $c_c$-realcompact subset of a Hausdorff space
is closed. -/
theorem theorem_2_4_6 {X : Type*} [TopologicalSpace X] [T2Space X] {F : Set X}
    (hFz : IsZEmbedded X F) (hFcc : IsCCRealcompact F) :
    IsClosed F := by
  rw [isCCRealcompact_iff] at hFcc
  rw [isZEmbedded_iff] at hFz
  rw [← closure_subset_iff_isClosed]
  intro x hx_cl
  let 𝒢 : Set (Set F) :=
    {H : Set F | ∃ V : Set X, IsClosed V ∧ V ∈ 𝓝 x ∧ ((↑) : F → X) ⁻¹' V = H}
  have h𝒢_cl : ∀ H ∈ 𝒢, IsClosed H := by
    rintro _ ⟨V, hVcl, _, rfl⟩
    exact hVcl.preimage continuous_subtype_val
  have h𝒢_stable : IsCStable F 𝒢 := by
    rw [isCStable_iff]
    intro h
    obtain ⟨g, hg⟩ := hFz h
    let V : Set X := g ⁻¹' {g x}
    have hVcl : IsClosed V := (isClosed_discrete {g x}).preimage g.continuous
    have hVop : IsOpen V := (isOpen_discrete {g x}).preimage g.continuous
    have hVnhds : V ∈ 𝓝 x := hVop.mem_nhds rfl
    refine ⟨((↑) : F → X) ⁻¹' V, ⟨V, hVcl, hVnhds, rfl⟩, ?_⟩
    refine (Set.finite_singleton ((g x : ℝ))).isBounded.subset ?_
    rintro _ ⟨y, hyV, rfl⟩
    have hgy : g (y : X) = g x := hyV
    simp only [Set.mem_singleton_iff, Int.cast_inj]
    rw [← hg y, hgy]
  have h𝒢_fip : HasFiniteInterProp F 𝒢 := by
    rw [hasFiniteInterProp_iff]
    intro s hs
    classical
    choose V _ hVnhds hVeq using fun H (hH : H ∈ s) ↦ hs hH
    have hinter_nhds : (⋂ H ∈ s.attach, V H.1 H.2) ∈ 𝓝 x :=
      (Filter.biInter_finset_mem s.attach).mpr fun H _ ↦ hVnhds H.1 H.2
    obtain ⟨z, hz_inter, hzF⟩ := mem_closure_iff_nhds.mp hx_cl _ hinter_nhds
    refine ⟨⟨z, hzF⟩, Set.mem_iInter₂.mpr fun H hHs ↦ ?_⟩
    rw [← hVeq H hHs]
    exact Set.mem_iInter₂.mp hz_inter ⟨H, hHs⟩ (Finset.mem_attach s ⟨H, hHs⟩)
  obtain ⟨y, hy⟩ := hFcc 𝒢 h𝒢_cl h𝒢_stable h𝒢_fip
  have hy_eq : (y : X) = x := by
    by_contra hne
    obtain ⟨U_y, U_x, hUy_op, hUx_op, hyUy, hxUx, hdisj⟩ := t2_separation hne
    let V : Set X := U_yᶜ
    have hVcl : IsClosed V := hUy_op.isClosed_compl
    have hVnhds : V ∈ 𝓝 x :=
      Filter.mem_of_superset (hUx_op.mem_nhds hxUx) hdisj.subset_compl_left
    have hmem := Set.mem_sInter.mp hy (((↑) : F → X) ⁻¹' V) ⟨V, hVcl, hVnhds, rfl⟩
    exact hmem hyUy
  exact hy_eq ▸ y.2

/-- **Theorem 2.4** (combined statement): summary of permanence properties (1)--(6) of
$c_c$-realcompact spaces. -/
theorem theorem_2_4 :
    (∀ (X : Type*) [TopologicalSpace X] [CompactSpace X], IsCCRealcompact X) ∧
    (∀ (X : Type*) [TopologicalSpace X], IsPseudocompact X → IsCCRealcompact X → CompactSpace X) ∧
    (∀ (X : Type*) [TopologicalSpace X], IsCCRealcompact X →
      ∀ Y : Set X, IsClosed Y → IsCCRealcompact Y) ∧
    (∀ (ι : Type*) (X : ι → Type*) [∀ i, TopologicalSpace (X i)],
      (∀ i, IsCCRealcompact (X i)) → IsCCRealcompact (∀ i, X i)) ∧
    (∀ (X : Type*) [TopologicalSpace X] (E F : Set X),
      E ∪ F = Set.univ → IsCompact E → IsZEmbedded X F → IsCCRealcompact F → IsCCRealcompact X) ∧
    (∀ (X : Type*) [TopologicalSpace X] [T2Space X] (F : Set X),
      IsZEmbedded X F → IsCCRealcompact F → IsClosed F) :=
  ⟨fun X _ _ ↦ theorem_2_4_1 X,
   fun X _ hps hcc ↦ theorem_2_4_2 X hps hcc,
   fun _ _ hX _ hY ↦ theorem_2_4_3 hX hY,
   fun _ _ _ hX ↦ theorem_2_4_4 hX,
   fun _ _ _ _ hcov hE hFz hFcc ↦ theorem_2_4_5 hcov hE hFz hFcc,
   fun _ _ _ _ hFz hFcc ↦ theorem_2_4_6 hFz hFcc⟩

end Theorem24

end Papers.arxiv_2007_05210
