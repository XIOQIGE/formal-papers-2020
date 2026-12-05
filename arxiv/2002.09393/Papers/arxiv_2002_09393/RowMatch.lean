module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.VectorSequences
import Mathlib.Data.Nat.Nth

/-!
# Soundness and Completeness of Position-Set Row Matching (`RowMatchSem`)

This module bridges the abstract asymptotic covering engine in `VectorSequences` with the
position-set predicate `RowMatchSem` on `(ω, <)`, proving both soundness
(`exists_frame_match_of_rowMatchSem`) and completeness on linearly padded constant-width frames
(`rowMatchSem_of_padded_frames`).

## Main results

* `Papers.arxiv_2002_09393.exists_frame_match_of_rowMatchSem`: soundness of `RowMatchSem`.
* `Papers.arxiv_2002_09393.rowMatchSem_of_padded_frames`: completeness of `RowMatchSem`.
-/

public section

namespace Papers.arxiv_2002_09393

private theorem orderEmbOfFin_cast {S : Finset ℕ} {m n : ℕ}
    (hm : S.card = m) (hn : S.card = n) (hmn : m = n) (i : Fin m) :
    S.orderEmbOfFin hm i = S.orderEmbOfFin hn (i.cast hmn) := by
  subst hmn; rfl

private theorem nthElem_frame_inj {F : Set ℕ} (hF : F.Infinite) {r₁ r₂ z : ℕ}
    (h1 : nthElem F r₁ ≤ z) (h2 : z < nthElem F (r₁ + 1))
    (h3 : nthElem F r₂ ≤ z) (h4 : z < nthElem F (r₂ + 1)) : r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : nthElem F (r₁ + 1) ≤ nthElem F r₂ := (strictMono_nthElem hF).monotone (by omega)
    omega
  · have : nthElem F (r₂ + 1) ≤ nthElem F r₁ := (strictMono_nthElem hF).monotone (by omega)
    omega

/-- **Soundness of `RowMatchSem`**: if `F` is infinite, `CU` and `CD` have nonempty bounded slices
in every frame, `lblU`/`lblD` assign labels uniquely on `CU`/`CD`, and `RowMatchSem` holds, then
some consecutive frame `(f₁, f₂)` of `F` has equal-length slices satisfying `Q` pointwise and `P`
on every adjacent `2 × 2` window. -/
theorem exists_frame_match_of_rowMatchSem {Γ : Type} [Nonempty Γ]
    {F CU CD MU MD EU ED : Set ℕ} {lblU lblD : Γ → Set ℕ}
    {Q : Γ → Γ → Prop} {P : Γ → Γ → Γ → Γ → Prop}
    (hF : F.Infinite) (hMU : MU.Infinite) (hMD : MD.Infinite)
    (hCUMU : CU ⊆ MU) (hCDMD : CD ⊆ MD)
    (hBndU : ¬ HasUnbCountBetween CU F) (hBndD : ¬ HasUnbCountBetween CD F)
    (hNeU : ∀ f₁ f₂, ConsecIn F f₁ f₂ → ∃ x ∈ CU, f₁ ≤ x ∧ x < f₂)
    (hNeD : ∀ f₁ f₂, ConsecIn F f₁ f₂ → ∃ y ∈ CD, f₁ ≤ y ∧ y < f₂)
    (hLblU : ∀ x ∈ CU, ∃ a, x ∈ lblU a)
    (hLblD : ∀ y ∈ CD, ∃ b, y ∈ lblD b)
    (hUniqU : ∀ x ∈ CU, ∀ a b, x ∈ lblU a → x ∈ lblU b → a = b)
    (hUniqD : ∀ y ∈ CD, ∀ a b, y ∈ lblD a → y ∈ lblD b → a = b)
    (hMatch : RowMatchSem F CU CD MU MD EU ED lblU lblD Q P) :
    ∃ f₁ f₂, ConsecIn F f₁ f₂ ∧
      ∃ hcard : (sliceFinset CU f₁ f₂).card = (sliceFinset CD f₁ f₂).card,
        (∀ j : Fin (sliceFinset CU f₁ f₂).card,
          ∃ a b,
            ((sliceFinset CU f₁ f₂).orderEmbOfFin rfl j) ∈ lblU a ∧
            ((sliceFinset CD f₁ f₂).orderEmbOfFin hcard.symm j) ∈ lblD b ∧ Q a b) ∧
        (∀ j : ℕ, (hj : j + 1 < (sliceFinset CU f₁ f₂).card) →
          ∃ a₁ a₂ b₁ b₂,
            ((sliceFinset CU f₁ f₂).orderEmbOfFin rfl ⟨j, by omega⟩) ∈ lblU a₁ ∧
            ((sliceFinset CU f₁ f₂).orderEmbOfFin rfl ⟨j + 1, hj⟩) ∈ lblU a₂ ∧
            ((sliceFinset CD f₁ f₂).orderEmbOfFin hcard.symm ⟨j, by omega⟩) ∈ lblD b₁ ∧
            ((sliceFinset CD f₁ f₂).orderEmbOfFin hcard.symm ⟨j + 1, hj⟩) ∈ lblD b₂ ∧
            P a₁ a₂ b₁ b₂) := by
  classical
  rw [rowMatchSem_iff] at hMatch
  obtain ⟨MU_bd, hMU_bd⟩ := card_sliceFinset_bounded_of_not_unb hF hBndU
  obtain ⟨MD_bd, hMD_bd⟩ := card_sliceFinset_bounded_of_not_unb hF hBndD
  let M := max MU_bd MD_bd
  let f := nthElem F
  have hf_con : ∀ r, ConsecIn F (f r) (f (r + 1)) := fun r ↦
    (consecIn_iff_nthElem hF _ _).2 ⟨r, rfl, rfl⟩
  let SU : ℕ → Finset ℕ := fun r ↦ sliceFinset CU (f r) (f (r + 1))
  let SD : ℕ → Finset ℕ := fun r ↦ sliceFinset CD (f r) (f (r + 1))
  let LU : ℕ → ℕ := fun r ↦ (SU r).card
  let LD : ℕ → ℕ := fun r ↦ (SD r).card
  have hLU : ∀ r ∈ (Set.univ : Set ℕ), 1 ≤ LU r ∧ LU r ≤ M := fun r _ ↦ by
    obtain ⟨x, hxCU, h1, h2⟩ := hNeU (f r) (f (r + 1)) (hf_con r)
    have hpos : 0 < (SU r).card := Finset.card_pos.2 ⟨x, mem_sliceFinset_iff.2 ⟨h1, h2, hxCU⟩⟩
    exact ⟨hpos, le_trans (hMU_bd _ _ (hf_con r)) (le_max_left _ _)⟩
  have hLD : ∀ r ∈ (Set.univ : Set ℕ), 1 ≤ LD r ∧ LD r ≤ M := fun r _ ↦ by
    obtain ⟨y, hyCD, h1, h2⟩ := hNeD (f r) (f (r + 1)) (hf_con r)
    have hpos : 0 < (SD r).card := Finset.card_pos.2 ⟨y, mem_sliceFinset_iff.2 ⟨h1, h2, hyCD⟩⟩
    exact ⟨hpos, le_trans (hMD_bd _ _ (hf_con r)) (le_max_right _ _)⟩
  let posU : ℕ → ℕ → ℕ := fun r j ↦
    if hj : j < (SU r).card then (SU r).orderEmbOfFin rfl ⟨j, hj⟩ else 0
  let posD : ℕ → ℕ → ℕ := fun r j ↦
    if hj : j < (SD r).card then (SD r).orderEmbOfFin rfl ⟨j, hj⟩ else 0
  have hposU_eq : ∀ r j (hj : j < (SU r).card),
      posU r j = (SU r).orderEmbOfFin rfl ⟨j, hj⟩ := fun r j hj ↦ by
    dsimp only [posU]; simp only [hj, ↓reduceDIte]
  have hposD_eq : ∀ r j (hj : j < (SD r).card),
      posD r j = (SD r).orderEmbOfFin rfl ⟨j, hj⟩ := fun r j hj ↦ by
    dsimp only [posD]; simp only [hj, ↓reduceDIte]
  let lblFun : (Γ → Set ℕ) → ℕ → Γ := fun lbl x ↦
    if h : ∃ a, x ∈ lbl a then Classical.choose h else Classical.arbitrary Γ
  let U : ℕ → ℕ → Γ := fun r j ↦ lblFun lblU (posU r j)
  let D : ℕ → ℕ → Γ := fun r j ↦ lblFun lblD (posD r j)
  let gapU : ℕ → ℕ := fun x ↦
    ((Finset.Ioo x (nextInInf hMU x)).filter
      (fun z ↦ @decide (z ∈ EU) (Classical.propDecidable _))).card
  let gapD : ℕ → ℕ := fun y ↦
    ((Finset.Ioo y (nextInInf hMD y)).filter
      (fun z ↦ @decide (z ∈ ED) (Classical.propDecidable _))).card
  let eU : ℕ → ℕ → ℕ := fun r j ↦ gapU (posU r j)
  let eD : ℕ → ℕ → ℕ := fun r j ↦ gapD (posD r j)
  -- Helper: correspondence between a selector function `s : ℕ → ℕ` and selector set `S ⊆ C`
  have hsel_mk : ∀ (C : Set ℕ) (S_fn : ℕ → Finset ℕ)
      (hS_eq : ∀ r, S_fn r = sliceFinset C (f r) (f (r + 1)))
      (s : ℕ → ℕ) (hs : ∀ r, s r < (S_fn r).card),
      IsSelectorInFrames F C
        {z | ∃ r, z = (S_fn r).orderEmbOfFin rfl ⟨s r, hs r⟩} := by
    intro C S_fn hS_eq s hs
    rw [isSelectorInFrames_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro z ⟨r, rfl⟩
      have hmem : ((S_fn r).orderEmbOfFin rfl ⟨s r, hs r⟩ : ℕ) ∈
          sliceFinset C (f r) (f (r + 1)) :=
        hS_eq r ▸ (S_fn r).orderEmbOfFin_mem rfl ⟨s r, hs r⟩
      exact (mem_sliceFinset_iff.1 hmem).2.2
    · rintro z ⟨r, rfl⟩
      have hmem : ((S_fn r).orderEmbOfFin rfl ⟨s r, hs r⟩ : ℕ) ∈
          sliceFinset C (f r) (f (r + 1)) :=
        hS_eq r ▸ (S_fn r).orderEmbOfFin_mem rfl ⟨s r, hs r⟩
      have hm := mem_sliceFinset_iff.1 hmem
      exact ⟨f r, f (r + 1), hf_con r, hm.1, hm.2.1⟩
    · intro f₁ f₂ hcon
      obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF f₁ f₂).1 hcon
      let z₀ := (S_fn r).orderEmbOfFin rfl ⟨s r, hs r⟩
      have hz₀ := mem_sliceFinset_iff.1
        (show (z₀ : ℕ) ∈ sliceFinset C (f r) (f (r + 1)) from
          hS_eq r ▸ (S_fn r).orderEmbOfFin_mem rfl ⟨s r, hs r⟩)
      refine ⟨z₀, ⟨hz₀.1, hz₀.2.1, r, rfl⟩, ?_⟩
      rintro z ⟨h1, h2, r', rfl⟩
      have hz' := mem_sliceFinset_iff.1
        (show ((S_fn r').orderEmbOfFin rfl ⟨s r', hs r'⟩ : ℕ) ∈
            sliceFinset C (f r') (f (r' + 1)) from
          hS_eq r' ▸ (S_fn r').orderEmbOfFin_mem rfl ⟨s r', hs r'⟩)
      have hrr' : r' = r := nthElem_frame_inj hF hz'.1 hz'.2.1 h1 h2
      rcases hrr' with rfl; rfl
  -- Helper: UnbOn bridge for restrictToFrames
  have hunb_bridge : ∀ (E M_set : Set ℕ) (hM_inf : M_set.Infinite)
      (S_set : Set ℕ) (hSM : S_set ⊆ M_set)
      (K₁ K₂ : Set ℕ) (val : ℕ → ℕ)
      (hS_char : ∀ z, z ∈ restrictToFrames F (f '' K₁) S_set ↔ ∃ r ∈ K₂, z = val r),
      HasUnbCountBetween (afterInSet E M_set (restrictToFrames F (f '' K₁) S_set)) M_set ↔
        UnbOn K₂ (fun r ↦ ((Finset.Ioo (val r) (nextInInf hM_inf (val r))).filter
          (fun z ↦ @decide (z ∈ E) (Classical.propDecidable _))).card) := by
    intro E M_set hM_inf S_set hSM K₁ K₂ val hS_char
    rw [hasUnbCountBetween_afterInSet_iff hM_inf (fun z hz ↦ hSM (mem_restrictToFrames_iff.1 hz).1),
      unbOn_iff]
    constructor
    · intro h m
      obtain ⟨x, hx, y, hxy, hcard⟩ := h m
      obtain ⟨r, hrK', rfl⟩ := (hS_char x).1 hx
      rw [nextInInf_eq_of_consecIn hM_inf hxy] at hcard
      exact ⟨r, hrK', hcard⟩
    · intro h m
      obtain ⟨r, hrK', hcard⟩ := h m
      have hmem : val r ∈ restrictToFrames F (f '' K₁) S_set := (hS_char (val r)).2 ⟨r, hrK', rfl⟩
      have hMmem : val r ∈ M_set := hSM (mem_restrictToFrames_iff.1 hmem).1
      exact ⟨val r, hmem, nextInInf hM_inf (val r), consecIn_nextInInf hM_inf hMmem, hcard⟩
  -- Helper: AsympEqSetSem ↔ AsympEqOn for selectors
  have hasymp_bridge : ∀ (K_idx : Set ℕ) (S₁ S₂ : Set ℕ) (hS₁ : S₁ ⊆ MU) (hS₂ : S₂ ⊆ MD)
      (v₁ v₂ : ℕ → ℕ)
      (h1 : ∀ K' ⊆ Set.univ, ∀ z, z ∈ restrictToFrames F (f '' K') S₁ ↔ ∃ r ∈ K' ∩ K_idx, z = v₁ r)
      (h2 : ∀ K' ⊆ Set.univ, ∀ z, z ∈ restrictToFrames F (f '' K') S₂ ↔ ∃ r ∈ K' ∩ K_idx, z = v₂ r),
      AsympEqSetSem F MU EU S₁ MD ED S₂ ↔
        AsympEqOn K_idx (fun r ↦ gapU (v₁ r)) (fun r ↦ gapD (v₂ r)) := by
    intro K_idx S₁ S₂ hS₁ hS₂ v₁ v₂ h1 h2
    have hbij : ∀ F' ⊆ F, ∃ K' : Set ℕ, F' = f '' K' ∧ (F'.Infinite ↔ K'.Infinite) := by
      intro F' hF'
      have hF'eq : F' = f '' (f ⁻¹' F') := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · intro hx
          obtain ⟨r, rfl⟩ := exists_nthElem_eq hF (hF' hx)
          exact ⟨r, hx, rfl⟩
        · rintro ⟨r, hr, rfl⟩; exact hr
      refine ⟨f ⁻¹' F', hF'eq, ?_⟩
      constructor
      · intro hinf
        exact hinf.preimage (fun x hx ↦ exists_nthElem_eq hF (hF' hx))
      · intro hinf
        rw [hF'eq]
        exact hinf.image (strictMono_nthElem hF).injective.injOn
    rw [asympEqSetSem_iff, asympEqOn_iff, asympDomOn_iff, asympDomOn_iff]
    constructor
    · intro hsem
      refine ⟨fun K' hK' hK'inf hu₁ ↦ ?_, fun K' hK' hK'inf hu₂ ↦ ?_⟩
      · have hF'sub : f '' K' ⊆ F := by rintro _ ⟨r, _, rfl⟩; exact nthElem_mem hF r
        have hF'inf : (f '' K').Infinite := hK'inf.image (strictMono_nthElem hF).injective.injOn
        have hiff := hsem (f '' K') hF'sub hF'inf
        have hK'inter : K' ∩ K_idx = K' := Set.inter_eq_left.2 hK'
        have h1' := by simpa [hK'inter] using h1 K' (Set.subset_univ _)
        have h2' := by simpa [hK'inter] using h2 K' (Set.subset_univ _)
        rw [hunb_bridge EU MU hMU S₁ hS₁ K' K' v₁ h1',
            hunb_bridge ED MD hMD S₂ hS₂ K' K' v₂ h2'] at hiff
        exact hiff.1 hu₁
      · have hF'sub : f '' K' ⊆ F := by rintro _ ⟨r, _, rfl⟩; exact nthElem_mem hF r
        have hF'inf : (f '' K').Infinite := hK'inf.image (strictMono_nthElem hF).injective.injOn
        have hiff := hsem (f '' K') hF'sub hF'inf
        have hK'inter : K' ∩ K_idx = K' := Set.inter_eq_left.2 hK'
        have h1' := by simpa [hK'inter] using h1 K' (Set.subset_univ _)
        have h2' := by simpa [hK'inter] using h2 K' (Set.subset_univ _)
        rw [hunb_bridge EU MU hMU S₁ hS₁ K' K' v₁ h1',
            hunb_bridge ED MD hMD S₂ hS₂ K' K' v₂ h2'] at hiff
        exact hiff.2 hu₂
    · intro heq F' hF' _
      obtain ⟨K', rfl, _⟩ := hbij F' hF'
      rw [hunb_bridge EU MU hMU S₁ hS₁ K' (K' ∩ K_idx) v₁ (fun z ↦ h1 K' (Set.subset_univ _) z),
          hunb_bridge ED MD hMD S₂ hS₂ K' (K' ∩ K_idx) v₂ (fun z ↦ h2 K' (Set.subset_univ _) z)]
      constructor
      · intro hu₁
        exact heq.1 (K' ∩ K_idx) Set.inter_subset_right (infinite_of_unbOn hu₁) hu₁
      · intro hu₂
        exact heq.2 (K' ∩ K_idx) Set.inter_subset_right (infinite_of_unbOn hu₂) hu₂
  -- Actually, notice `hMatch.1` gives IsAsympIndepOn Set.univ LD eD directly!
  have hIndep : IsAsympIndepOn Set.univ LD eD := by
    rw [isAsympIndepOn_iff]
    intro c₁ c₂ hc heq
    rw [asympEqOn_iff, asympDomOn_iff, asympDomOn_iff] at heq
    have hc1 : ∀ r, c₁ r < (SD r).card := fun r ↦ (hc r trivial).1
    have hc2 : ∀ r, c₂ r < (SD r).card := fun r ↦ (hc r trivial).2.1
    let S₁ : Set ℕ := {z | ∃ r, z = (SD r).orderEmbOfFin rfl ⟨c₁ r, hc1 r⟩}
    let S₂ : Set ℕ := {z | ∃ r, z = (SD r).orderEmbOfFin rfl ⟨c₂ r, hc2 r⟩}
    have hS₁ := hsel_mk CD SD (fun _ ↦ rfl) c₁ hc1
    have hS₂ := hsel_mk CD SD (fun _ ↦ rfl) c₂ hc2
    have hdisj : ∀ z, ¬ (z ∈ S₁ ∧ z ∈ S₂) := by
      rintro z ⟨⟨r₁, rfl⟩, ⟨r₂, h2⟩⟩
      have hm1 := mem_sliceFinset_iff.1 ((SD r₁).orderEmbOfFin_mem rfl ⟨c₁ r₁, hc1 r₁⟩)
      have hm2 := mem_sliceFinset_iff.1 ((SD r₂).orderEmbOfFin_mem rfl ⟨c₂ r₂, hc2 r₂⟩)
      rw [← h2] at hm2
      have hrr : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : f (r₁ + 1) ≤ f r₂ := (strictMono_nthElem hF).monotone (by omega)
          omega
        · have : f (r₂ + 1) ≤ f r₁ := (strictMono_nthElem hF).monotone (by omega)
          omega
      subst hrr
      have hinj := ((SD r₁).orderEmbOfFin rfl).injective h2
      have hce : c₁ r₁ = c₂ r₁ := congrArg Fin.val hinj
      exact (hc r₁ trivial).2.2 hce
    refine hMatch.1 S₁ S₂ hS₁ hS₂ hdisj ?_
    rw [asympEqSetSem_iff]
    intro F' hF' hF'inf
    let K' := f ⁻¹' F'
    have hF'eq : F' = f '' K' := by
      ext x; simp only [K', Set.mem_image, Set.mem_preimage]
      constructor
      · intro hx; obtain ⟨r, rfl⟩ := exists_nthElem_eq hF (hF' hx)
        exact ⟨r, hx, rfl⟩
      · rintro ⟨r, hr, rfl⟩; exact hr
    have hK'inf : K'.Infinite :=
      hF'inf.preimage (fun x hx ↦ exists_nthElem_eq hF (hF' hx))
    have hchar : ∀ (c : ℕ → ℕ) (hc' : ∀ r, c r < (SD r).card) (z : ℕ),
        z ∈ restrictToFrames F (f '' K') {z | ∃ r, z = (SD r).orderEmbOfFin rfl ⟨c r, hc' r⟩} ↔
          ∃ r ∈ K', z = posD r (c r) := by
      intro c hc' z
      simp only [mem_restrictToFrames_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨r, rfl⟩, f₁, f₂, hcon, ⟨r', hr', rfl⟩, h1, h2⟩
        obtain ⟨r'', hr1, hr2⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have hr'eq : r' = r'' := (strictMono_nthElem hF).injective hr1
        subst hr'eq hr2
        have hmem := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem rfl ⟨c r, hc' r⟩)
        have hrr' : r = r' := nthElem_frame_inj hF hmem.1 hmem.2.1 h1 h2
        rcases hrr' with rfl
        exact ⟨r, hr', (hposD_eq r (c r) (hc' r)).symm⟩
      · rintro ⟨r, hrK', rfl⟩
        have hmem := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem rfl ⟨c r, hc' r⟩)
        rw [hposD_eq r (c r) (hc' r)]
        exact ⟨⟨r, rfl⟩, f r, f (r + 1), hf_con r, ⟨r, hrK', rfl⟩, hmem.1, hmem.2.1⟩
    rw [hF'eq]
    rw [hunb_bridge ED MD hMD S₁ (((isSelectorInFrames_iff F CD S₁).1 hS₁).1.trans hCDMD)
          K' K' (fun r ↦ posD r (c₁ r)) (hchar c₁ hc1),
        hunb_bridge ED MD hMD S₂ (((isSelectorInFrames_iff F CD S₂).1 hS₂).1.trans hCDMD)
          K' K' (fun r ↦ posD r (c₂ r)) (hchar c₂ hc2)]
    exact ⟨fun h ↦ heq.1 K' (Set.subset_univ _) hK'inf h,
           fun h ↦ heq.2 K' (Set.subset_univ _) hK'inf h⟩
  have hCov : EnhancedCoversOn Set.univ LU LD U D eU eD Q P := by
    rw [enhancedCoversOn_iff]
    intro s hs
    have hs' : ∀ r, s r < (SU r).card := fun r ↦ hs r trivial
    let S : Set ℕ := {z | ∃ r, z = (SU r).orderEmbOfFin rfl ⟨s r, hs' r⟩}
    have hS := hsel_mk CU SU (fun _ ↦ rfl) s hs'
    obtain ⟨S', hS', hAsymp, hPoint, hNext⟩ := hMatch.2 S hS
    rw [isSelectorInFrames_iff] at hS hS'
    have hex_idx : ∀ r : ℕ, ∃ j : Fin (SD r).card,
        ((SD r).orderEmbOfFin rfl j : ℕ) ∈ S' := by
      intro r
      obtain ⟨y, ⟨h1, h2, hyS'⟩, _⟩ := hS'.2.2 (f r) (f (r + 1)) (hf_con r)
      have hySD : y ∈ SD r := mem_sliceFinset_iff.2 ⟨h1, h2, hS'.1 hyS'⟩
      have hrange := (SD r).range_orderEmbOfFin rfl
      have : y ∈ Set.range ((SD r).orderEmbOfFin rfl) := by rw [hrange]; exact hySD
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, hyS'⟩
    choose sFin hsFin using hex_idx
    let s' : ℕ → ℕ := fun r ↦ (sFin r).1
    have hs'_lt : ∀ r ∈ (Set.univ : Set ℕ), s' r < LD r := fun r _ ↦ (sFin r).2
    have hS'_eq : ∀ r y, f r ≤ y → y < f (r + 1) → y ∈ S' → y = posD r (s' r) := by
      intro r y h1 h2 hyS'
      obtain ⟨y₀, _, huniq⟩ := hS'.2.2 (f r) (f (r + 1)) (hf_con r)
      have hy1 := huniq y ⟨h1, h2, hyS'⟩
      have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem rfl (sFin r))
      have hy2 := huniq ((SD r).orderEmbOfFin rfl (sFin r)) ⟨hm.1, hm.2.1, hsFin r⟩
      rw [hy1, ← hy2, hposD_eq r (s' r) (sFin r).2]
    have hS_char : ∀ K' ⊆ Set.univ, ∀ z,
        z ∈ restrictToFrames F (f '' K') S ↔ ∃ r ∈ K' ∩ Set.univ, z = posU r (s r) := by
      intro K' _ z
      simp only [mem_restrictToFrames_iff, Set.mem_inter_iff, Set.mem_univ, and_true,
        Set.mem_image]
      constructor
      · rintro ⟨⟨r, rfl⟩, f₁, f₂, hcon, ⟨r', hr', rfl⟩, h1, h2⟩
        obtain ⟨r'', hr1, hr2⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have : r' = r'' := (strictMono_nthElem hF).injective hr1
        subst this hr2
        have hmem := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨s r, hs' r⟩)
        have hrr' : r = r' := nthElem_frame_inj hF hmem.1 hmem.2.1 h1 h2
        rcases hrr' with rfl
        exact ⟨r, hr', (hposU_eq r (s r) (hs' r)).symm⟩
      · rintro ⟨r, hrK', rfl⟩
        have hmem := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨s r, hs' r⟩)
        rw [hposU_eq r (s r) (hs' r)]
        exact ⟨⟨r, rfl⟩, f r, f (r + 1), hf_con r, ⟨r, hrK', rfl⟩, hmem.1, hmem.2.1⟩
    have hS'_char : ∀ K' ⊆ Set.univ, ∀ z,
        z ∈ restrictToFrames F (f '' K') S' ↔ ∃ r ∈ K' ∩ Set.univ, z = posD r (s' r) := by
      intro K' _ z
      simp only [mem_restrictToFrames_iff, Set.mem_inter_iff, Set.mem_univ, and_true,
        Set.mem_image]
      constructor
      · rintro ⟨hzS', f₁, f₂, hcon, ⟨r, hrK', rfl⟩, h1, h2⟩
        obtain ⟨r', hr1, hr2⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have : r = r' := (strictMono_nthElem hF).injective hr1
        subst this hr2
        exact ⟨r, hrK', hS'_eq r z h1 h2 hzS'⟩
      · rintro ⟨r, hrK', rfl⟩
        have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem rfl (sFin r))
        rw [hposD_eq r (s' r) (sFin r).2]
        exact ⟨hsFin r, f r, f (r + 1), hf_con r, ⟨r, hrK', rfl⟩, hm.1, hm.2.1⟩
    have hAsymp1 : AsympEqOn Set.univ (fun r ↦ eU r (s r)) (fun r ↦ eD r (s' r)) :=
      (hasymp_bridge Set.univ S S' (hS.1.trans hCUMU) (hS'.1.trans hCDMD)
        (fun r ↦ posU r (s r)) (fun r ↦ posD r (s' r)) hS_char hS'_char).1 hAsymp
    have hposU_mem : ∀ r, posU r (s r) ∈ S ∧ f r ≤ posU r (s r) ∧ posU r (s r) < f (r + 1) := by
      intro r
      have hm := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨s r, hs' r⟩)
      rw [hposU_eq r (s r) (hs' r)]
      exact ⟨⟨r, rfl⟩, hm.1, hm.2.1⟩
    have hposD_mem : ∀ r, posD r (s' r) ∈ S' ∧ f r ≤ posD r (s' r) ∧ posD r (s' r) < f (r + 1) := by
      intro r
      have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem rfl (sFin r))
      rw [hposD_eq r (s' r) (sFin r).2]
      exact ⟨hsFin r, hm.1, hm.2.1⟩
    have hQ_hold : ∀ r ∈ (Set.univ : Set ℕ), Q (U r (s r)) (D r (s' r)) := by
      intro r _
      obtain ⟨hxS, hx1, hx2⟩ := hposU_mem r
      obtain ⟨hyS', hy1, hy2⟩ := hposD_mem r
      obtain ⟨⟨a, b, ha, hb, hQab⟩, _, _⟩ := hPoint (f r) (f (r + 1)) (hf_con r)
        (posU r (s r)) hxS hx1 hx2 (posD r (s' r)) hyS' hy1 hy2
      have hUeq : U r (s r) = a := by
        dsimp only [U, lblFun]
        have hex : ∃ c, posU r (s r) ∈ lblU c := ⟨a, ha⟩
        simp only [hex, ↓reduceDIte]
        exact hUniqU _ (hS.1 hxS) _ a (Classical.choose_spec hex) ha
      have hDeq : D r (s' r) = b := by
        dsimp only [D, lblFun]
        have hex : ∃ c, posD r (s' r) ∈ lblD c := ⟨b, hb⟩
        simp only [hex, ↓reduceDIte]
        exact hUniqD _ (hS'.1 hyS') _ b (Classical.choose_spec hex) hb
      rwa [hUeq, hDeq]
    have hEnd_hold : ∀ r ∈ (Set.univ : Set ℕ),
        (s r = 0 ↔ s' r = 0) ∧ (s r + 1 = LU r ↔ s' r + 1 = LD r) := by
      intro r _
      obtain ⟨hxS, hx1, hx2⟩ := hposU_mem r
      obtain ⟨hyS', hy1, hy2⟩ := hposD_mem r
      obtain ⟨_, hFirst, hLast⟩ := hPoint (f r) (f (r + 1)) (hf_con r)
        (posU r (s r)) hxS hx1 hx2 (posD r (s' r)) hyS' hy1 hy2
      have hFirst_iff : ∀ (C : Set ℕ) (j : Fin (sliceFinset C (f r) (f (r + 1))).card),
          IsFirstInFrame F C ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin rfl j) ↔ j.1 = 0 := by
        intro C j
        let Sf := sliceFinset C (f r) (f (r + 1))
        have hm := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem rfl j)
        rw [isFirstInFrame_iff]
        constructor
        · rintro ⟨f₁, f₂, hcon, h1, h2, _, hmin⟩
          obtain ⟨r', rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
          have hrr' : r' = r := nthElem_frame_inj hF h1 h2 hm.1 hm.2.1
          rcases hrr'.symm with rfl
          have h0pos : 0 < Sf.card := Nat.zero_lt_of_lt j.2
          have hm0 := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem rfl ⟨0, h0pos⟩)
          have hle := hmin _ hm0.2.2 hm0.1
          have hj0 : j.1 ≤ 0 := (Sf.orderEmbOfFin rfl).le_iff_le.1 hle
          omega
        · intro hj0
          refine ⟨f r, f (r + 1), hf_con r, hm.1, hm.2.1, hm.2.2, fun z hzC hz1 ↦ ?_⟩
          by_cases hz2 : z < f (r + 1)
          · have hzSf : z ∈ Sf := mem_sliceFinset_iff.2 ⟨hz1, hz2, hzC⟩
            have hrange := Sf.range_orderEmbOfFin rfl
            obtain ⟨k, rfl⟩ := show z ∈ Set.range (Sf.orderEmbOfFin rfl) by rw [hrange]; exact hzSf
            exact (Sf.orderEmbOfFin rfl).monotone (show j ≤ k by change j.1 ≤ k.1; omega)
          · exact le_of_lt (lt_of_lt_of_le hm.2.1 (not_lt.1 hz2))
      have hLast_iff : ∀ (C : Set ℕ) (j : Fin (sliceFinset C (f r) (f (r + 1))).card),
          IsLastInFrame F C ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin rfl j) ↔
            j.1 + 1 = (sliceFinset C (f r) (f (r + 1))).card := by
        intro C j
        let Sf := sliceFinset C (f r) (f (r + 1))
        have hm := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem rfl j)
        rw [isLastInFrame_iff]
        constructor
        · rintro ⟨f₁, f₂, hcon, h1, h2, _, hmax⟩
          obtain ⟨r', rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
          have hrr' : r' = r := nthElem_frame_inj hF h1 h2 hm.1 hm.2.1
          rcases hrr'.symm with rfl
          have hj_lt : j.1 < Sf.card := j.2
          have hlast_pos : Sf.card - 1 < Sf.card := by omega
          have hmL := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem rfl ⟨Sf.card - 1, hlast_pos⟩)
          have hle := hmax _ hmL.2.2 hmL.2.1
          have hjL : Sf.card - 1 ≤ j.1 := (Sf.orderEmbOfFin rfl).le_iff_le.1 hle
          change j.1 + 1 = Sf.card; omega
        · intro hjL
          refine ⟨f r, f (r + 1), hf_con r, hm.1, hm.2.1, hm.2.2, fun z hzC hz2 ↦ ?_⟩
          by_cases hz1 : f r ≤ z
          · have hzSf : z ∈ Sf := mem_sliceFinset_iff.2 ⟨hz1, hz2, hzC⟩
            have hrange := Sf.range_orderEmbOfFin rfl
            obtain ⟨k, rfl⟩ := show z ∈ Set.range (Sf.orderEmbOfFin rfl) by rw [hrange]; exact hzSf
            have hk_lt : k.1 < Sf.card := k.2
            have hjL' : j.1 + 1 = Sf.card := hjL
            exact (Sf.orderEmbOfFin rfl).monotone (show k ≤ j by change k.1 ≤ j.1; omega)
          · exact le_trans (le_of_lt (not_le.1 hz1)) hm.1
      rw [hposU_eq r (s r) (hs' r), hposD_eq r (s' r) (sFin r).2] at hFirst hLast
      exact ⟨(hFirst_iff CU ⟨s r, hs' r⟩).symm.trans (hFirst.trans (hFirst_iff CD (sFin r))),
        (hLast_iff CU ⟨s r, hs' r⟩).symm.trans (hLast.trans (hLast_iff CD (sFin r)))⟩
    let S_next : Set ℕ := {z | ∃ x ∈ S, NextInFrame F CU x z}
    let S'_next : Set ℕ := {z | ∃ y ∈ S', NextInFrame F CD y z}
    obtain ⟨hNextAsymp, hNextP⟩ := hNext S_next S'_next (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
    have hNext_subU : S_next ⊆ MU := by
      rintro z ⟨x, _, hnx⟩
      obtain ⟨f₁, f₂, _, _, _, hcon⟩ := (nextInFrame_iff F CU x z).1 hnx
      exact hCUMU ((consecIn_iff CU x z).1 hcon).2.1
    have hNext_subD : S'_next ⊆ MD := by
      rintro z ⟨y, _, hny⟩
      obtain ⟨f₁, f₂, _, _, _, hcon⟩ := (nextInFrame_iff F CD y z).1 hny
      exact hCDMD ((consecIn_iff CD y z).1 hcon).2.1
    have hNext_char : ∀ (C : Set ℕ)
        (S_base : Set ℕ) (idx : ℕ → ℕ)
        (hidx : ∀ r, idx r < (sliceFinset C (f r) (f (r + 1))).card)
        (hS_in_frame : ∀ r x, f r ≤ x → x < f (r + 1) →
          (x ∈ S_base ↔
            x = (sliceFinset C (f r) (f (r + 1))).orderEmbOfFin rfl ⟨idx r, hidx r⟩))
        (hS_frame_only : ∀ x ∈ S_base, ∃ r, f r ≤ x ∧ x < f (r + 1))
        (K' : Set ℕ) (z : ℕ),
        z ∈ restrictToFrames F (f '' K') {z | ∃ x ∈ S_base, NextInFrame F C x z} ↔
          ∃ r ∈ K' ∩ {r | idx r + 1 < (sliceFinset C (f r) (f (r + 1))).card},
            z = if h : idx r + 1 < (sliceFinset C (f r) (f (r + 1))).card then
                (sliceFinset C (f r) (f (r + 1))).orderEmbOfFin rfl ⟨idx r + 1, h⟩ else 0 := by
      intro C S_base idx hidx hS_in_frame hS_frame_only K' z
      let Sf : ℕ → Finset ℕ := fun r ↦ sliceFinset C (f r) (f (r + 1))
      simp only [mem_restrictToFrames_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨x, hxS, hnx⟩, g₁, g₂, hcon', ⟨r, hrK', rfl⟩, hz1', hz2'⟩
        obtain ⟨f₁, f₂, hcon, hx1, hz2, hcxz⟩ := (nextInFrame_iff F C x z).1 hnx
        obtain ⟨r₁, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        obtain ⟨r₂, hr21, hr22⟩ := (consecIn_iff_nthElem hF _ _).1 hcon'
        have : r = r₂ := (strictMono_nthElem hF).injective hr21
        subst this hr22
        have hxz := ((consecIn_iff C x z).1 hcxz)
        have hrr : r₁ = r := nthElem_frame_inj hF (le_trans hx1 (le_of_lt hxz.2.2.1)) hz2 hz1' hz2'
        rcases hrr.symm with rfl
        have hx_eq := (hS_in_frame r x hx1 (lt_trans hxz.2.2.1 hz2)).1 hxS
        have hzSf : z ∈ Sf r :=
          mem_sliceFinset_iff.2 ⟨le_trans hx1 (le_of_lt hxz.2.2.1), hz2, hxz.2.1⟩
        have hrange := (Sf r).range_orderEmbOfFin rfl
        obtain ⟨k, rfl⟩ := show z ∈ Set.range ((Sf r).orderEmbOfFin rfl) by rw [hrange]; exact hzSf
        have hk_gt : idx r < k.1 := by
          rw [hx_eq] at hxz
          exact ((Sf r).orderEmbOfFin rfl).strictMono.lt_iff_lt.1 hxz.2.2.1
        have hk_eq : k.1 = idx r + 1 := by
          by_contra hne
          have hlt1 : idx r + 1 < (Sf r).card := by have := k.2; omega
          have hmid := mem_sliceFinset_iff.1 ((Sf r).orderEmbOfFin_mem rfl ⟨idx r + 1, hlt1⟩)
          have hlt_a : x < (Sf r).orderEmbOfFin rfl ⟨idx r + 1, hlt1⟩ := by
            rw [hx_eq]
            exact ((Sf r).orderEmbOfFin rfl).strictMono (show (⟨idx r, hidx r⟩ : Fin (Sf r).card) <
              ⟨idx r + 1, hlt1⟩ from Nat.lt_succ_self _)
          have hlt_b : (Sf r).orderEmbOfFin rfl ⟨idx r + 1, hlt1⟩ < (Sf r).orderEmbOfFin rfl k :=
            ((Sf r).orderEmbOfFin rfl).strictMono
              (show (⟨idx r + 1, hlt1⟩ : Fin (Sf r).card) < k from
                by change idx r + 1 < k.1; omega)
          exact hxz.2.2.2 _ hlt_a hlt_b hmid.2.2
        have hlt1 : idx r + 1 < (sliceFinset C (f r) (f (r + 1))).card := by
          have hklt : k.1 < (sliceFinset C (f r) (f (r + 1))).card := k.2
          omega
        refine ⟨r, ⟨hrK', hlt1⟩, ?_⟩
        simp only [hlt1, ↓reduceDIte]
        congr 1; exact Fin.ext hk_eq
      · rintro ⟨r, ⟨hrK', hlt1⟩, rfl⟩
        simp only [hlt1, ↓reduceDIte]
        let x := (Sf r).orderEmbOfFin rfl ⟨idx r, hidx r⟩
        let z' := (Sf r).orderEmbOfFin rfl ⟨idx r + 1, hlt1⟩
        have hmx := mem_sliceFinset_iff.1 ((Sf r).orderEmbOfFin_mem rfl ⟨idx r, hidx r⟩)
        have hmz := mem_sliceFinset_iff.1 ((Sf r).orderEmbOfFin_mem rfl ⟨idx r + 1, hlt1⟩)
        have hxS : x ∈ S_base := (hS_in_frame r x hmx.1 hmx.2.1).2 rfl
        have hcxz : ConsecIn C x z' := consecIn_orderEmbOfFin hlt1
        refine ⟨⟨x, hxS,
            (nextInFrame_iff F C x z').2 ⟨f r, f (r + 1), hf_con r, hmx.1, hmz.2.1, hcxz⟩⟩,
          f r, f (r + 1), hf_con r, ⟨r, hrK', rfl⟩, hmz.1, hmz.2.1⟩
    have hKnext_eq : {r | s r + 1 < LU r} = {r | s' r + 1 < LD r} := by
      ext r
      have h1 := (hEnd_hold r trivial).2
      have hs1 : s r < LU r := hs' r
      have hs2 : s' r < LD r := hs'_lt r trivial
      simp only [Set.mem_ofPred_eq]
      omega
    have hAsymp2 : AsympEqOn {r ∈ (Set.univ : Set ℕ) | s r + 1 < LU r}
        (fun r ↦ eU r (s r + 1)) (fun r ↦ eD r (s' r + 1)) := by
      have hset : {r ∈ (Set.univ : Set ℕ) | s r + 1 < LU r} = {r | s r + 1 < LU r} := by
        ext r; simp
      rw [hset]
      refine (hasymp_bridge {r | s r + 1 < LU r} S_next S'_next hNext_subU hNext_subD
        (fun r ↦ posU r (s r + 1)) (fun r ↦ posD r (s' r + 1)) ?_ ?_).1 hNextAsymp
      · intro K' _ z
        exact hNext_char CU S s hs'
          (fun r x h1 h2 ↦ ⟨fun ⟨r', hr'⟩ ↦ by
            have hm := mem_sliceFinset_iff.1 ((SU r').orderEmbOfFin_mem rfl ⟨s r', hs' r'⟩)
            rw [← hr'] at hm
            have hrr' : r' = r := nthElem_frame_inj hF hm.1 hm.2.1 h1 h2
            rcases hrr'.symm with rfl; exact hr', fun hx ↦ ⟨r, hx⟩⟩)
          (fun x ⟨r, hr⟩ ↦ by
            have hm := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨s r, hs' r⟩)
            exact ⟨r, hr ▸ hm.1, hr ▸ hm.2.1⟩) K' z
      · intro K' _ z
        rw [hKnext_eq]
        exact hNext_char CD S' s' (fun r ↦ (sFin r).2)
          (fun r y h1 h2 ↦ ⟨fun hy ↦ by
            have heq := hS'_eq r y h1 h2 hy
            rwa [hposD_eq r (s' r) (sFin r).2] at heq,
            fun hy ↦ by rw [hy]; exact hsFin r⟩)
          (fun y hy ↦ by
            obtain ⟨f₁, f₂, hcon, h1, h2⟩ := hS'.2.1 y hy
            obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
            exact ⟨r, h1, h2⟩) K' z
    have hP_hold : ∀ r ∈ (Set.univ : Set ℕ), s r + 1 < LU r →
        P (U r (s r)) (U r (s r + 1)) (D r (s' r)) (D r (s' r + 1)) := by
      intro r _ hltU
      have hltD : s' r + 1 < LD r := by
        have : r ∈ {r | s r + 1 < LU r} := hltU
        rw [hKnext_eq] at this; exact this
      obtain ⟨hxS, hx1, hx2⟩ := hposU_mem r
      obtain ⟨hyS', hy1, hy2⟩ := hposD_mem r
      have hnxU : NextInFrame F CU (posU r (s r)) (posU r (s r + 1)) := by
        rw [nextInFrame_iff, hposU_eq r (s r) (hs' r), hposU_eq r (s r + 1) hltU]
        have h1 := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨s r, hs' r⟩)
        have h2 := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨s r + 1, hltU⟩)
        exact ⟨f r, f (r + 1), hf_con r, h1.1, h2.2.1, consecIn_orderEmbOfFin hltU⟩
      have hnxD : NextInFrame F CD (posD r (s' r)) (posD r (s' r + 1)) := by
        rw [nextInFrame_iff, hposD_eq r (s' r) (sFin r).2, hposD_eq r (s' r + 1) hltD]
        have h1 := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem rfl ⟨s' r, (sFin r).2⟩)
        have h2 := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem rfl ⟨s' r + 1, hltD⟩)
        exact ⟨f r, f (r + 1), hf_con r, h1.1, h2.2.1, consecIn_orderEmbOfFin hltD⟩
      have hx'S : posU r (s r + 1) ∈ S_next := ⟨posU r (s r), hxS, hnxU⟩
      have hy'S : posD r (s' r + 1) ∈ S'_next := ⟨posD r (s' r), hyS', hnxD⟩
      obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, hPab⟩ :=
        hNextP (f r) (f (r + 1)) (hf_con r) _ hxS hx1 hx2 _ hx'S hnxU _ hyS' hy1 hy2 _ hy'S hnxD
      have hCU1 : posU r (s r) ∈ CU := hS.1 hxS
      have hCU2 : posU r (s r + 1) ∈ CU := by
        obtain ⟨_, _, _, _, _, hcon⟩ := (nextInFrame_iff F CU _ _).1 hnxU
        exact ((consecIn_iff CU _ _).1 hcon).2.1
      have hCD1 : posD r (s' r) ∈ CD := hS'.1 hyS'
      have hCD2 : posD r (s' r + 1) ∈ CD := by
        obtain ⟨_, _, _, _, _, hcon⟩ := (nextInFrame_iff F CD _ _).1 hnxD
        exact ((consecIn_iff CD _ _).1 hcon).2.1
      have hU1 : U r (s r) = a₁ := by
        dsimp only [U, lblFun]
        have hex : ∃ c, posU r (s r) ∈ lblU c := ⟨a₁, ha₁⟩
        simp only [hex, ↓reduceDIte]
        exact hUniqU _ hCU1 _ a₁ (Classical.choose_spec hex) ha₁
      have hU2 : U r (s r + 1) = a₂ := by
        dsimp only [U, lblFun]
        have hex : ∃ c, posU r (s r + 1) ∈ lblU c := ⟨a₂, ha₂⟩
        simp only [hex, ↓reduceDIte]
        exact hUniqU _ hCU2 _ a₂ (Classical.choose_spec hex) ha₂
      have hD1 : D r (s' r) = b₁ := by
        dsimp only [D, lblFun]
        have hex : ∃ c, posD r (s' r) ∈ lblD c := ⟨b₁, hb₁⟩
        simp only [hex, ↓reduceDIte]
        exact hUniqD _ hCD1 _ b₁ (Classical.choose_spec hex) hb₁
      have hD2 : D r (s' r + 1) = b₂ := by
        dsimp only [D, lblFun]
        have hex : ∃ c, posD r (s' r + 1) ∈ lblD c := ⟨b₂, hb₂⟩
        simp only [hex, ↓reduceDIte]
        exact hUniqD _ hCD2 _ b₂ (Classical.choose_spec hex) hb₂
      rwa [hU1, hU2, hD1, hD2]
    exact ⟨s', hs'_lt, hAsymp1, hQ_hold, hEnd_hold, hAsymp2, hP_hold⟩
  obtain ⟨r, _, hLU_eq_LD, hQr, hPr⟩ :=
    exists_good_of_enhancedCoversOn Set.infinite_univ hLU hLD hIndep hCov
  have hcard_eq : (SU r).card = (SD r).card := hLU_eq_LD
  refine ⟨f r, f (r + 1), hf_con r, hcard_eq, ?_, ?_⟩
  · intro j
    have hq := hQr j.1 j.2
    have hUpos : posU r j.1 = (SU r).orderEmbOfFin rfl j := hposU_eq r j.1 j.2
    have hDpos : posD r j.1 = (SD r).orderEmbOfFin hcard_eq.symm j := by
      have hjD : j.1 < (SD r).card := hcard_eq ▸ j.2
      rw [hposD_eq r j.1 hjD]
      exact orderEmbOfFin_cast (S := SD r) rfl hcard_eq.symm hcard_eq.symm ⟨j.1, hjD⟩
    have hxCU : (SU r).orderEmbOfFin rfl j ∈ CU :=
      (mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl j)).2.2
    have hyCD : (SD r).orderEmbOfFin hcard_eq.symm j ∈ CD :=
      (mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem hcard_eq.symm j)).2.2
    have hEU : ∃ a, posU r j.1 ∈ lblU a := hUpos ▸ hLblU _ hxCU
    have hED : ∃ b, posD r j.1 ∈ lblD b := hDpos ▸ hLblD _ hyCD
    refine ⟨Classical.choose hEU, Classical.choose hED,
      hUpos ▸ Classical.choose_spec hEU, hDpos ▸ Classical.choose_spec hED, ?_⟩
    simpa [U, D, lblFun, hEU, hED] using hq
  · intro j hj
    have hp := hPr j hj
    have hjU1 : j < (SU r).card := Nat.lt_of_succ_lt hj
    have hjU2 : j + 1 < (SU r).card := hj
    have hU1 : posU r j = (SU r).orderEmbOfFin rfl ⟨j, hjU1⟩ := hposU_eq r j hjU1
    have hU2 : posU r (j + 1) = (SU r).orderEmbOfFin rfl ⟨j + 1, hjU2⟩ := hposU_eq r (j + 1) hjU2
    have hD1 : posD r j = (SD r).orderEmbOfFin hcard_eq.symm ⟨j, hjU1⟩ := by
      have hjD : j < (SD r).card := hcard_eq ▸ hjU1
      rw [hposD_eq r j hjD]
      exact orderEmbOfFin_cast (S := SD r) rfl hcard_eq.symm hcard_eq.symm ⟨j, hjD⟩
    have hD2 : posD r (j + 1) = (SD r).orderEmbOfFin hcard_eq.symm ⟨j + 1, hjU2⟩ := by
      have hjD : j + 1 < (SD r).card := hcard_eq ▸ hjU2
      rw [hposD_eq r (j + 1) hjD]
      exact orderEmbOfFin_cast (S := SD r) rfl hcard_eq.symm hcard_eq.symm ⟨j + 1, hjD⟩
    have hEU1 : ∃ a, posU r j ∈ lblU a :=
      hU1 ▸ hLblU _ (mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨j, by omega⟩)).2.2
    have hEU2 : ∃ a, posU r (j + 1) ∈ lblU a :=
      hU2 ▸ hLblU _ (mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem rfl ⟨j + 1, hj⟩)).2.2
    have hED1 : ∃ b, posD r j ∈ lblD b :=
      hD1 ▸ hLblD _
        (mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem hcard_eq.symm ⟨j, by omega⟩)).2.2
    have hED2 : ∃ b, posD r (j + 1) ∈ lblD b :=
      hD2 ▸ hLblD _ (mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem hcard_eq.symm ⟨j + 1, hj⟩)).2.2
    refine ⟨Classical.choose hEU1, Classical.choose hEU2, Classical.choose hED1,
      Classical.choose hED2,
      hU1 ▸ Classical.choose_spec hEU1, hU2 ▸ Classical.choose_spec hEU2,
      hD1 ▸ Classical.choose_spec hED1, hD2 ▸ Classical.choose_spec hED2, ?_⟩
    simpa [U, D, lblFun, hEU1, hEU2, hED1, hED2] using hp

/-- **Completeness of `RowMatchSem`**: if every consecutive `F`-frame has constant slice length
`d ≥ 1` for both `CU` and `CD`, satisfies `Q` pointwise and `P` on every `2 × 2` window, and leaves
at least `r` empty positions inside the `MU`-gap (resp. `MD`-gap) after every cell of frame `r`,
then there exist block sets `EU` and `ED` witnessing `RowMatchSem`. -/
theorem rowMatchSem_of_padded_frames {Γ : Type}
    {F CU CD MU MD : Set ℕ} {lblU lblD : Γ → Set ℕ}
    {Q : Γ → Γ → Prop} {P : Γ → Γ → Γ → Γ → Prop} {d : ℕ}
    (hd : 1 ≤ d)
    (hF : F.Infinite) (hMU : MU.Infinite) (hMD : MD.Infinite)
    (hCUMU : CU ⊆ MU) (hCDMD : CD ⊆ MD)
    (hCardU : ∀ r, (sliceFinset CU (nthElem F r) (nthElem F (r + 1))).card = d)
    (hCardD : ∀ r, (sliceFinset CD (nthElem F r) (nthElem F (r + 1))).card = d)
    (hQ : ∀ r (j : Fin d), ∃ a b,
      ((sliceFinset CU (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardU r) j : ℕ) ∈ lblU a ∧
      ((sliceFinset CD (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardD r) j : ℕ) ∈ lblD b ∧
      Q a b)
    (hP : ∀ r (j : ℕ) (hj : j + 1 < d), ∃ a₁ a₂ b₁ b₂,
      ((sliceFinset CU (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardU r)
        ⟨j, by omega⟩ : ℕ) ∈ lblU a₁ ∧
      ((sliceFinset CU (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardU r)
        ⟨j + 1, hj⟩ : ℕ) ∈ lblU a₂ ∧
      ((sliceFinset CD (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardD r)
        ⟨j, by omega⟩ : ℕ) ∈ lblD b₁ ∧
      ((sliceFinset CD (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardD r)
        ⟨j + 1, hj⟩ : ℕ) ∈ lblD b₂ ∧
      P a₁ a₂ b₁ b₂)
    (hPadU : ∀ r (j : Fin d) y,
      ConsecIn MU
        ((sliceFinset CU (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardU r) j) y →
      ((sliceFinset CU (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardU r) j : ℕ) + r < y)
    (hPadD : ∀ r (j : Fin d) y,
      ConsecIn MD
        ((sliceFinset CD (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardD r) j) y →
      ((sliceFinset CD (nthElem F r) (nthElem F (r + 1))).orderEmbOfFin (hCardD r) j : ℕ) + r < y) :
    ∃ EU ED : Set ℕ, RowMatchSem F CU CD MU MD EU ED lblU lblD Q P := by
  classical
  obtain ⟨T, hTsurj, hTbnd⟩ := exists_surj_bounded d
  let f := nthElem F
  have hf_con : ∀ r, ConsecIn F (f r) (f (r + 1)) := fun r ↦
    (consecIn_iff_nthElem hF _ _).2 ⟨r, rfl, rfl⟩
  let SU : ℕ → Finset ℕ := fun r ↦ sliceFinset CU (f r) (f (r + 1))
  let SD : ℕ → Finset ℕ := fun r ↦ sliceFinset CD (f r) (f (r + 1))
  let embU : ∀ r, Fin d ↪o ℕ := fun r ↦ (SU r).orderEmbOfFin (hCardU r)
  let embD : ∀ r, Fin d ↪o ℕ := fun r ↦ (SD r).orderEmbOfFin (hCardD r)
  let EU : Set ℕ := {z | ∃ (r : ℕ) (j : Fin d), embU r j < z ∧ z ≤ embU r j + T r j}
  let ED : Set ℕ := {z | ∃ (r : ℕ) (j : Fin d), embD r j < z ∧ z ≤ embD r j + T r j}
  -- Gap count helper for any slice family padded by `T`
  have hgap_eq : ∀ (C M_set : Set ℕ) (hM_inf : M_set.Infinite) (hCM : C ⊆ M_set)
      (hCard : ∀ r, (sliceFinset C (f r) (f (r + 1))).card = d)
      (hPad : ∀ r (j : Fin d) y,
        ConsecIn M_set ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hCard r) j) y →
        ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hCard r) j : ℕ) + r < y)
      (r : ℕ) (j : Fin d) (y : ℕ)
      (hcon : ConsecIn M_set ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hCard r) j) y),
      ((Finset.Ioo ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hCard r) j) y).filter
        (fun z ↦ @decide (z ∈ {z | ∃ (r' : ℕ) (j' : Fin d),
          ((sliceFinset C (f r') (f (r' + 1))).orderEmbOfFin (hCard r') j' : ℕ) < z ∧
          z ≤ ((sliceFinset C (f r') (f (r' + 1))).orderEmbOfFin (hCard r') j' : ℕ) + T r' j'})
          (Classical.propDecidable _))).card = T r j := by
    intro C M_set hM_inf hCM hCard hPad r j y hcon
    let emb : ∀ r', Fin d ↪o ℕ := fun r' ↦
      (sliceFinset C (f r') (f (r' + 1))).orderEmbOfFin (hCard r')
    have hfilter_eq :
        (Finset.Ioo (emb r j) y).filter
          (fun z ↦ @decide (z ∈ {z | ∃ (r' : ℕ) (j' : Fin d),
            emb r' j' < z ∧ z ≤ emb r' j' + T r' j'}) (Classical.propDecidable _)) =
        Finset.Ioc (emb r j) (emb r j + T r j) := by
      have hcon' := (consecIn_iff M_set _ _).1 hcon
      have hpad_r : emb r j + r < y := hPad r j y hcon
      have hTrj : T r j ≤ r := hTbnd r j
      ext z
      simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq, Set.mem_ofPred_eq,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hz1, hz2⟩, r', j', h1', h2'⟩
        have hmem' : emb r' j' ∈ M_set :=
          hCM (mem_sliceFinset_iff.1
            ((sliceFinset C (f r') (f (r' + 1))).orderEmbOfFin_mem (hCard r') j')).2.2
        have heq_pos : emb r' j' = emb r j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hcon_r' := consecIn_nextInInf hM_inf hmem'
            have hnext_le : nextInInf hM_inf (emb r' j') ≤ emb r j := by
              by_contra hgt'
              exact ((consecIn_iff M_set _ _).1 hcon_r').2.2.2 (emb r j) hlt (by omega) hcon'.1
            have hpad_r' : emb r' j' + r' < nextInInf hM_inf (emb r' j') :=
              hPad r' j' (nextInInf hM_inf (emb r' j')) hcon_r'
            have hTr' : T r' j' ≤ r' := hTbnd r' j'
            omega
          · have hlt_y : emb r' j' < y := lt_trans h1' hz2
            exact hcon'.2.2.2 (emb r' j') hgt hlt_y hmem'
        have hm1 : f r ≤ emb r j ∧ emb r j < f (r + 1) ∧ emb r j ∈ C :=
          mem_sliceFinset_iff.1 ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin_mem (hCard r) j)
        have hm2 : f r' ≤ emb r' j' ∧ emb r' j' < f (r' + 1) ∧ emb r' j' ∈ C :=
          mem_sliceFinset_iff.1
            ((sliceFinset C (f r') (f (r' + 1))).orderEmbOfFin_mem (hCard r') j')
        rw [heq_pos] at hm2
        have hrr' : r' = r := nthElem_frame_inj hF hm2.1 hm2.2.1 hm1.1 hm1.2.1
        rcases hrr'.symm with rfl
        have hjj' : j' = j := (emb r).injective heq_pos
        rcases hjj'.symm with rfl
        exact ⟨h1', h2'⟩
      · rintro ⟨hz1, hz2⟩
        exact ⟨⟨hz1, by omega⟩, r, j, hz1, hz2⟩
    rw [hfilter_eq, Nat.card_Ioc]
    omega
  refine ⟨EU, ED, (rowMatchSem_iff _ _ _ _ _ _ _ _ _ _ _).2 ⟨?_, ?_⟩⟩
  · -- Part 1: Asymptotic independence of `ED` on `CD`
    intro S₁ S₂ hS₁ hS₂ hdisj hAsymp
    rw [asympEqSetSem_iff] at hAsymp
    have hex_idx : ∀ (S : Set ℕ), IsSelectorInFrames F CD S →
        ∃ c : ℕ → Fin d, ∀ r, (embD r (c r) : ℕ) ∈ S ∧
          ∀ y, f r ≤ y → y < f (r + 1) → y ∈ S → y = embD r (c r) := by
      intro S hS
      rw [isSelectorInFrames_iff] at hS
      have h0 : ∀ r, ∃ j : Fin d, (embD r j : ℕ) ∈ S ∧
          ∀ y, f r ≤ y → y < f (r + 1) → y ∈ S → y = embD r j := by
        intro r
        obtain ⟨y₀, ⟨hy1, hy2, hyS⟩, huniq⟩ := hS.2.2 (f r) (f (r + 1)) (hf_con r)
        have hySD : y₀ ∈ SD r := mem_sliceFinset_iff.2 ⟨hy1, hy2, hS.1 hyS⟩
        have hrange := (SD r).range_orderEmbOfFin (hCardD r)
        obtain ⟨j, rfl⟩ := show y₀ ∈ Set.range (embD r) by rw [hrange]; exact hySD
        exact ⟨j, hyS, fun y h1 h2 hy ↦ huniq y ⟨h1, h2, hy⟩⟩
      choose c hc1 hc2 using h0
      exact ⟨c, fun r ↦ ⟨hc1 r, hc2 r⟩⟩
    obtain ⟨c₁, hc₁⟩ := hex_idx S₁ hS₁
    obtain ⟨c₂, hc₂⟩ := hex_idx S₂ hS₂
    have hc_ne : ∀ r, (c₁ r).1 ≠ (c₂ r).1 := fun r heq ↦ by
      have hfin : c₁ r = c₂ r := Fin.ext heq
      exact hdisj (embD r (c₁ r)) ⟨(hc₁ r).1, hfin ▸ (hc₂ r).1⟩
    have hIndep : IsAsympIndepOn Set.univ (fun _ ↦ d)
        (fun r j ↦ if hj : j < d then T r ⟨j, hj⟩ else 0) :=
      isAsympIndepOn_of_surj (fun _ _ ↦ rfl) fun v ↦ by
        obtain ⟨r, hr⟩ := hTsurj v
        exact ⟨r, trivial, fun j ↦ by simp [j.2, hr]⟩
    rw [isAsympIndepOn_iff] at hIndep
    refine hIndep (fun r ↦ (c₁ r).1) (fun r ↦ (c₂ r).1)
      (fun r _ ↦ ⟨(c₁ r).2, (c₂ r).2, hc_ne r⟩) ?_
    have hunb_D : ∀ (S : Set ℕ) (hS : IsSelectorInFrames F CD S) (c : ℕ → Fin d)
        (hc : ∀ r, (embD r (c r) : ℕ) ∈ S ∧
          ∀ y, f r ≤ y → y < f (r + 1) → y ∈ S → y = embD r (c r))
        (K' : Set ℕ),
        HasUnbCountBetween (afterInSet ED MD (restrictToFrames F (f '' K') S)) MD ↔
          UnbOn K' (fun r ↦ T r (c r)) := by
      intro S hS c hc K'
      rw [hasUnbCountBetween_afterInSet_iff hMD
        (fun z hz ↦ hCDMD (((isSelectorInFrames_iff F CD S).1 hS).1
          (mem_restrictToFrames_iff.1 hz).1)),
        unbOn_iff]
      constructor
      · intro h m
        obtain ⟨x, hx, y, hxy, hcard⟩ := h m
        obtain ⟨hxS, f₁, f₂, hcon, ⟨r, hrK', rfl⟩, h1, h2⟩ := mem_restrictToFrames_iff.1 hx
        obtain ⟨r', hr1, hr2⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have : r = r' := (strictMono_nthElem hF).injective hr1
        subst this hr2
        have hx_eq : x = embD r (c r) := (hc r).2 x h1 h2 hxS
        subst hx_eq
        rw [hgap_eq CD MD hMD hCDMD hCardD hPadD r (c r) y hxy] at hcard
        exact ⟨r, hrK', hcard⟩
      · intro h m
        obtain ⟨r, hrK', hcard⟩ := h m
        have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem (hCardD r) (c r))
        have hmem : embD r (c r) ∈ restrictToFrames F (f '' K') S :=
          mem_restrictToFrames_iff.2
            ⟨(hc r).1, f r, f (r + 1), hf_con r, ⟨r, hrK', rfl⟩, hm.1, hm.2.1⟩
        have hcon := consecIn_nextInInf hMD (hCDMD hm.2.2)
        refine ⟨embD r (c r), hmem, nextInInf hMD (embD r (c r)), hcon, ?_⟩
        rw [hgap_eq CD MD hMD hCDMD hCardD hPadD r (c r) _ hcon]
        exact hcard
    have heq₁ : (fun r ↦ if hj : (c₁ r).1 < d then T r ⟨(c₁ r).1, hj⟩ else 0) =
        fun r ↦ T r (c₁ r) := funext fun r ↦ by simp only [(c₁ r).2, ↓reduceDIte]
    have heq₂ : (fun r ↦ if hj : (c₂ r).1 < d then T r ⟨(c₂ r).1, hj⟩ else 0) =
        fun r ↦ T r (c₂ r) := funext fun r ↦ by simp only [(c₂ r).2, ↓reduceDIte]
    rw [heq₁, heq₂, asympEqOn_iff, asympDomOn_iff, asympDomOn_iff]
    refine ⟨fun K' _ hK'inf hu₁ ↦ ?_, fun K' _ hK'inf hu₂ ↦ ?_⟩
    · have hF'sub : f '' K' ⊆ F := by rintro _ ⟨r, _, rfl⟩; exact nthElem_mem hF r
      have hF'inf : (f '' K').Infinite := hK'inf.image (strictMono_nthElem hF).injective.injOn
      have hiff := hAsymp (f '' K') hF'sub hF'inf
      rw [hunb_D S₁ hS₁ c₁ hc₁ K', hunb_D S₂ hS₂ c₂ hc₂ K'] at hiff
      exact hiff.1 hu₁
    · have hF'sub : f '' K' ⊆ F := by rintro _ ⟨r, _, rfl⟩; exact nthElem_mem hF r
      have hF'inf : (f '' K').Infinite := hK'inf.image (strictMono_nthElem hF).injective.injOn
      have hiff := hAsymp (f '' K') hF'sub hF'inf
      rw [hunb_D S₁ hS₁ c₁ hc₁ K', hunb_D S₂ hS₂ c₂ hc₂ K'] at hiff
      exact hiff.2 hu₂
  · -- Part 2: Covering via identical column index `j` in every frame
    intro S hS
    rw [isSelectorInFrames_iff] at hS
    have hex_idx : ∀ r, ∃ j : Fin d, (embU r j : ℕ) ∈ S ∧
        ∀ x, f r ≤ x → x < f (r + 1) → x ∈ S → x = embU r j := by
      intro r
      obtain ⟨x₀, ⟨hx1, hx2, hxS⟩, huniq⟩ := hS.2.2 (f r) (f (r + 1)) (hf_con r)
      have hxSU : x₀ ∈ SU r := mem_sliceFinset_iff.2 ⟨hx1, hx2, hS.1 hxS⟩
      have hrange := (SU r).range_orderEmbOfFin (hCardU r)
      obtain ⟨j, rfl⟩ := show x₀ ∈ Set.range (embU r) by rw [hrange]; exact hxSU
      exact ⟨j, hxS, fun x h1 h2 hx ↦ huniq x ⟨h1, h2, hx⟩⟩
    choose c hc1 hc2 using hex_idx
    let S' : Set ℕ := {z | ∃ r, z = embD r (c r)}
    have hS'_sel : IsSelectorInFrames F CD S' := by
      rw [isSelectorInFrames_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro z ⟨r, rfl⟩
        exact (mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem (hCardD r) (c r))).2.2
      · rintro z ⟨r, rfl⟩
        have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem (hCardD r) (c r))
        exact ⟨f r, f (r + 1), hf_con r, hm.1, hm.2.1⟩
      · intro f₁ f₂ hcon
        obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem (hCardD r) (c r))
        refine ⟨embD r (c r), ⟨hm.1, hm.2.1, r, rfl⟩, ?_⟩
        rintro z ⟨h1, h2, r', rfl⟩
        have hm' := mem_sliceFinset_iff.1 ((SD r').orderEmbOfFin_mem (hCardD r') (c r'))
        have hrr' : r' = r := nthElem_frame_inj hF hm'.1 hm'.2.1 h1 h2
        rcases hrr' with rfl; rfl
    have hS'_eq : ∀ r y, f r ≤ y → y < f (r + 1) → y ∈ S' → y = embD r (c r) := by
      intro r y h1 h2 ⟨r', hr'⟩
      have hm' := mem_sliceFinset_iff.1 ((SD r').orderEmbOfFin_mem (hCardD r') (c r'))
      rw [← hr'] at hm'
      have hrr' : r' = r := nthElem_frame_inj hF hm'.1 hm'.2.1 h1 h2
      rcases hrr' with rfl; exact hr'
    have hAsymp_pair : ∀ (K_dom : Set ℕ) (idx : ℕ → Fin d) (S_u S_d : Set ℕ)
        (hSuM : S_u ⊆ MU) (hSdM : S_d ⊆ MD)
        (hU_char : ∀ F' ⊆ F, ∀ z, z ∈ restrictToFrames F F' S_u ↔
          ∃ r, f r ∈ F' ∧ r ∈ K_dom ∧ z = embU r (idx r))
        (hD_char : ∀ F' ⊆ F, ∀ z, z ∈ restrictToFrames F F' S_d ↔
          ∃ r, f r ∈ F' ∧ r ∈ K_dom ∧ z = embD r (idx r)),
        AsympEqSetSem F MU EU S_u MD ED S_d := by
      intro K_dom idx S_u S_d hSuM hSdM hU_char hD_char
      rw [asympEqSetSem_iff]
      intro F' hF' _
      rw [hasUnbCountBetween_afterInSet_iff hMU (fun z hz ↦ hSuM (mem_restrictToFrames_iff.1 hz).1),
          hasUnbCountBetween_afterInSet_iff hMD (fun z hz ↦ hSdM (mem_restrictToFrames_iff.1 hz).1)]
      constructor
      · intro h m
        obtain ⟨x, hx, y, hxy, hcard⟩ := h m
        obtain ⟨r, hrF', hrK, rfl⟩ := (hU_char F' hF' x).1 hx
        rw [hgap_eq CU MU hMU hCUMU hCardU hPadU r (idx r) y hxy] at hcard
        have hmD := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem (hCardD r) (idx r))
        have hconD := consecIn_nextInInf hMD (hCDMD hmD.2.2)
        refine ⟨embD r (idx r), (hD_char F' hF' _).2 ⟨r, hrF', hrK, rfl⟩,
          nextInInf hMD (embD r (idx r)), hconD, ?_⟩
        rw [hgap_eq CD MD hMD hCDMD hCardD hPadD r (idx r) _ hconD]
        exact hcard
      · intro h m
        obtain ⟨x, hx, y, hxy, hcard⟩ := h m
        obtain ⟨r, hrF', hrK, rfl⟩ := (hD_char F' hF' x).1 hx
        rw [hgap_eq CD MD hMD hCDMD hCardD hPadD r (idx r) y hxy] at hcard
        have hmU := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem (hCardU r) (idx r))
        have hconU := consecIn_nextInInf hMU (hCUMU hmU.2.2)
        refine ⟨embU r (idx r), (hU_char F' hF' _).2 ⟨r, hrF', hrK, rfl⟩,
          nextInInf hMU (embU r (idx r)), hconU, ?_⟩
        rw [hgap_eq CU MU hMU hCUMU hCardU hPadU r (idx r) _ hconU]
        exact hcard
    have hFirst_iff : ∀ (C : Set ℕ) (hC : ∀ r, (sliceFinset C (f r) (f (r + 1))).card = d)
        (r : ℕ) (j : Fin d),
        IsFirstInFrame F C ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hC r) j) ↔
          j.1 = 0 := by
      intro C hC r j
      let Sf := sliceFinset C (f r) (f (r + 1))
      have hm := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem (hC r) j)
      rw [isFirstInFrame_iff]
      constructor
      · rintro ⟨f₁, f₂, hcon, h1, h2, _, hmin⟩
        obtain ⟨r', rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have hrr' : r' = r := nthElem_frame_inj hF h1 h2 hm.1 hm.2.1
        rcases hrr'.symm with rfl
        have hm0 := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem (hC r) ⟨0, by omega⟩)
        have hle := hmin _ hm0.2.2 hm0.1
        have hj0 : j.1 ≤ 0 := (Sf.orderEmbOfFin (hC r)).le_iff_le.1 hle
        omega
      · intro hj0
        refine ⟨f r, f (r + 1), hf_con r, hm.1, hm.2.1, hm.2.2, fun z hzC hz1 ↦ ?_⟩
        by_cases hz2 : z < f (r + 1)
        · have hzSf : z ∈ Sf := mem_sliceFinset_iff.2 ⟨hz1, hz2, hzC⟩
          have hrange := Sf.range_orderEmbOfFin (hC r)
          obtain ⟨k, rfl⟩ := show z ∈ Set.range (Sf.orderEmbOfFin (hC r)) by rw [hrange]; exact hzSf
          exact (Sf.orderEmbOfFin (hC r)).monotone (show j ≤ k by change j.1 ≤ k.1; omega)
        · exact le_of_lt (lt_of_lt_of_le hm.2.1 (not_lt.1 hz2))
    have hLast_iff : ∀ (C : Set ℕ) (hC : ∀ r, (sliceFinset C (f r) (f (r + 1))).card = d)
        (r : ℕ) (j : Fin d),
        IsLastInFrame F C ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hC r) j) ↔
          j.1 + 1 = d := by
      intro C hC r j
      let Sf := sliceFinset C (f r) (f (r + 1))
      have hm := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem (hC r) j)
      rw [isLastInFrame_iff]
      constructor
      · rintro ⟨f₁, f₂, hcon, h1, h2, _, hmax⟩
        obtain ⟨r', rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have hrr' : r' = r := nthElem_frame_inj hF h1 h2 hm.1 hm.2.1
        rcases hrr'.symm with rfl
        have hmL := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem (hC r) ⟨d - 1, by omega⟩)
        have hle := hmax _ hmL.2.2 hmL.2.1
        have hjL : d - 1 ≤ j.1 := (Sf.orderEmbOfFin (hC r)).le_iff_le.1 hle
        have := j.2; omega
      · intro hjL
        refine ⟨f r, f (r + 1), hf_con r, hm.1, hm.2.1, hm.2.2, fun z hzC hz2 ↦ ?_⟩
        by_cases hz1 : f r ≤ z
        · have hzSf : z ∈ Sf := mem_sliceFinset_iff.2 ⟨hz1, hz2, hzC⟩
          have hrange := Sf.range_orderEmbOfFin (hC r)
          obtain ⟨k, rfl⟩ := show z ∈ Set.range (Sf.orderEmbOfFin (hC r)) by rw [hrange]; exact hzSf
          exact (Sf.orderEmbOfFin (hC r)).monotone
            (show k ≤ j by have := k.2; change k.1 ≤ j.1; omega)
        · exact le_trans (le_of_lt (not_le.1 hz1)) hm.1
    refine ⟨S', hS'_sel, ?_, ?_, ?_⟩
    · refine hAsymp_pair Set.univ c S S' (hS.1.trans hCUMU)
        (((isSelectorInFrames_iff F CD S').1 hS'_sel).1.trans hCDMD) ?_ ?_
      · intro F' _ z
        simp only [mem_restrictToFrames_iff, Set.mem_univ, true_and]
        constructor
        · rintro ⟨hzS, f₁, f₂, hcon, hf₁, h1, h2⟩
          obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
          exact ⟨r, hf₁, hc2 r z h1 h2 hzS⟩
        · rintro ⟨r, hrF', rfl⟩
          have hm := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem (hCardU r) (c r))
          exact ⟨hc1 r, f r, f (r + 1), hf_con r, hrF', hm.1, hm.2.1⟩
      · intro F' _ z
        simp only [mem_restrictToFrames_iff, Set.mem_univ, true_and]
        constructor
        · rintro ⟨hzS', f₁, f₂, hcon, hf₁, h1, h2⟩
          obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
          exact ⟨r, hf₁, hS'_eq r z h1 h2 hzS'⟩
        · rintro ⟨r, hrF', rfl⟩
          have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem (hCardD r) (c r))
          exact ⟨⟨r, rfl⟩, f r, f (r + 1), hf_con r, hrF', hm.1, hm.2.1⟩
    · intro f₁ f₂ hcon x hxS hx1 hx2 y hyS' hy1 hy2
      obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
      have hx_eq := hc2 r x hx1 hx2 hxS
      have hy_eq := hS'_eq r y hy1 hy2 hyS'
      subst hx_eq hy_eq
      exact ⟨hQ r (c r),
        (hFirst_iff CU hCardU r (c r)).trans (hFirst_iff CD hCardD r (c r)).symm,
        (hLast_iff CU hCardU r (c r)).trans (hLast_iff CD hCardD r (c r)).symm⟩
    · intro S_next S'_next hSn hSn'
      have hNext_unique : ∀ (C : Set ℕ) (hC : ∀ r, (sliceFinset C (f r) (f (r + 1))).card = d)
          (r : ℕ) (j : Fin d) (z : ℕ),
          NextInFrame F C ((sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hC r) j) z ↔
            ∃ hj : j.1 + 1 < d,
              z = (sliceFinset C (f r) (f (r + 1))).orderEmbOfFin (hC r) ⟨j.1 + 1, hj⟩ := by
        intro C hC r j z
        let Sf := sliceFinset C (f r) (f (r + 1))
        have hm := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem (hC r) j)
        rw [nextInFrame_iff]
        constructor
        · rintro ⟨f₁, f₂, hcon, h1, h2, hcxz⟩
          obtain ⟨r', rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
          have hcxz' := (consecIn_iff C _ _).1 hcxz
          have hrr' : r' = r := nthElem_frame_inj hF h1 (lt_trans hcxz'.2.2.1 h2) hm.1 hm.2.1
          rcases hrr'.symm with rfl
          have hzSf : z ∈ Sf :=
            mem_sliceFinset_iff.2 ⟨le_trans hm.1 (le_of_lt hcxz'.2.2.1), h2, hcxz'.2.1⟩
          have hrange := Sf.range_orderEmbOfFin (hC r)
          obtain ⟨k, rfl⟩ := show z ∈ Set.range (Sf.orderEmbOfFin (hC r)) by rw [hrange]; exact hzSf
          have hk_gt : j.1 < k.1 := (Sf.orderEmbOfFin (hC r)).strictMono.lt_iff_lt.1 hcxz'.2.2.1
          have hk_eq : k.1 = j.1 + 1 := by
            by_contra hne
            have hlt1 : j.1 + 1 < d := by have := k.2; omega
            have hmid := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem (hC r) ⟨j.1 + 1, hlt1⟩)
            have ha := (Sf.orderEmbOfFin (hC r)).strictMono
              (show j < ⟨j.1 + 1, hlt1⟩ from Nat.lt_succ_self j.1)
            have hb := (Sf.orderEmbOfFin (hC r)).strictMono
              (show (⟨j.1 + 1, hlt1⟩ : Fin d) < k from by change j.1 + 1 < k.1; omega)
            exact hcxz'.2.2.2 _ ha hb hmid.2.2
          have hlt1 : j.1 + 1 < d := by have := k.2; omega
          exact ⟨hlt1, by congr 1; exact Fin.ext hk_eq⟩
        · rintro ⟨hlt1, rfl⟩
          have hm2 := mem_sliceFinset_iff.1 (Sf.orderEmbOfFin_mem (hC r) ⟨j.1 + 1, hlt1⟩)
          have hcon_c : ConsecIn C (Sf.orderEmbOfFin (hC r) j)
              (Sf.orderEmbOfFin (hC r) ⟨j.1 + 1, hlt1⟩) := by
            have h := consecIn_orderEmbOfFin (C := C) (f₁ := f r) (f₂ := f (r + 1)) (j := j.1)
              (hC r ▸ hlt1)
            have heq1 : Sf.orderEmbOfFin (hC r) j = Sf.orderEmbOfFin rfl ⟨j.1, hC r ▸ j.2⟩ :=
              orderEmbOfFin_cast (S := Sf) (hC r) rfl (hC r).symm j
            have heq2 : Sf.orderEmbOfFin (hC r) ⟨j.1 + 1, hlt1⟩ =
                Sf.orderEmbOfFin rfl ⟨j.1 + 1, hC r ▸ hlt1⟩ :=
              orderEmbOfFin_cast (S := Sf) (hC r) rfl (hC r).symm ⟨j.1 + 1, hlt1⟩
            rwa [heq1, heq2]
          exact ⟨f r, f (r + 1), hf_con r, hm.1, hm2.2.1, hcon_c⟩
      have hSn_sub : S_next ⊆ MU := by
        intro z hz
        obtain ⟨x, _, hnx⟩ := (hSn z).1 hz
        obtain ⟨_, _, _, _, _, hcon⟩ := (nextInFrame_iff F CU x z).1 hnx
        exact hCUMU ((consecIn_iff CU x z).1 hcon).2.1
      have hSn'_sub : S'_next ⊆ MD := by
        intro z hz
        obtain ⟨y, _, hny⟩ := (hSn' z).1 hz
        obtain ⟨_, _, _, _, _, hcon⟩ := (nextInFrame_iff F CD y z).1 hny
        exact hCDMD ((consecIn_iff CD y z).1 hcon).2.1
      let cNext : ℕ → Fin d := fun r ↦
        if h : (c r).1 + 1 < d then ⟨(c r).1 + 1, h⟩ else ⟨0, by omega⟩
      refine ⟨hAsymp_pair {r | (c r).1 + 1 < d} cNext S_next S'_next hSn_sub hSn'_sub ?_ ?_, ?_⟩
      · intro F' _ z
        simp only [mem_restrictToFrames_iff, hSn, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨x, hxS, hnx⟩, f₁, f₂, hcon, hf₁, hz1, hz2⟩
          obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
          obtain ⟨g₁, g₂, hcon', hx1, hzg2, hcxz⟩ := (nextInFrame_iff F CU x z).1 hnx
          obtain ⟨r', rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon'
          have hcxz' := (consecIn_iff CU x z).1 hcxz
          have hrr' : r' = r :=
            nthElem_frame_inj hF (le_trans hx1 (le_of_lt hcxz'.2.2.1)) hzg2 hz1 hz2
          rcases hrr'.symm with rfl
          have hx_eq := hc2 r x hx1 (lt_trans hcxz'.2.2.1 hzg2) hxS
          rw [hx_eq] at hnx
          obtain ⟨hlt1, hzeq⟩ := (hNext_unique CU hCardU r (c r) z).1 hnx
          exact ⟨r, hf₁, hlt1, by simpa [cNext, hlt1] using hzeq⟩
        · rintro ⟨r, hrF', hlt1, rfl⟩
          simp only [cNext, hlt1, ↓reduceDIte]
          have hm := mem_sliceFinset_iff.1 ((SU r).orderEmbOfFin_mem (hCardU r) ⟨(c r).1 + 1, hlt1⟩)
          have hnx := (hNext_unique CU hCardU r (c r) _).2 ⟨hlt1, rfl⟩
          exact ⟨⟨embU r (c r), hc1 r, hnx⟩, f r, f (r + 1), hf_con r, hrF', hm.1, hm.2.1⟩
      · intro F' _ z
        simp only [mem_restrictToFrames_iff, hSn', Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨y, hyS', hny⟩, f₁, f₂, hcon, hf₁, hz1, hz2⟩
          obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
          obtain ⟨g₁, g₂, hcon', hy1, hzg2, hcyz⟩ := (nextInFrame_iff F CD y z).1 hny
          obtain ⟨r', rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon'
          have hcyz' := (consecIn_iff CD y z).1 hcyz
          have hrr' : r' = r :=
            nthElem_frame_inj hF (le_trans hy1 (le_of_lt hcyz'.2.2.1)) hzg2 hz1 hz2
          rcases hrr'.symm with rfl
          have hy_eq := hS'_eq r y hy1 (lt_trans hcyz'.2.2.1 hzg2) hyS'
          rw [hy_eq] at hny
          obtain ⟨hlt1, hzeq⟩ := (hNext_unique CD hCardD r (c r) z).1 hny
          exact ⟨r, hf₁, hlt1, by simpa [cNext, hlt1] using hzeq⟩
        · rintro ⟨r, hrF', hlt1, rfl⟩
          simp only [cNext, hlt1, ↓reduceDIte]
          have hm := mem_sliceFinset_iff.1 ((SD r).orderEmbOfFin_mem (hCardD r) ⟨(c r).1 + 1, hlt1⟩)
          have hny := (hNext_unique CD hCardD r (c r) _).2 ⟨hlt1, rfl⟩
          exact ⟨⟨embD r (c r), ⟨r, rfl⟩, hny⟩, f r, f (r + 1), hf_con r, hrF', hm.1, hm.2.1⟩
      · intro f₁ f₂ hcon x hxS hx1 hx2 x' _ hnx y hyS' hy1 hy2 y' _ hny
        obtain ⟨r, rfl, rfl⟩ := (consecIn_iff_nthElem hF _ _).1 hcon
        have hx_eq := hc2 r x hx1 hx2 hxS
        have hy_eq := hS'_eq r y hy1 hy2 hyS'
        subst hx_eq hy_eq
        obtain ⟨hlt1, hx'eq⟩ := (hNext_unique CU hCardU r (c r) x').1 hnx
        obtain ⟨_, hy'eq⟩ := (hNext_unique CD hCardD r (c r) y').1 hny
        subst hx'eq hy'eq
        exact hP r (c r).1 hlt1

end Papers.arxiv_2002_09393
