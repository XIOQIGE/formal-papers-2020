module

public import Papers.arxiv_2011_14191.LimitSetNilpotency
public import Papers.arxiv_2011_14191.NoetherianMarkov

import Papers.arxiv_2011_14191.GardenOfEden

/-!
# Pre-Injectivity Characterization of Limit Sets over Virtually Polycyclic Groups

Cross-section integration establishing Corollary 1.7 of
Ceccherini-Silberstein, Coornaert, and Phung (`arXiv:2011.14191`): over a virtually polycyclic
group `G` and finite-dimensional discrete alphabet `A`, for any linear CA `τ : L → L` on a
strongly irreducible linear subshift `L ⊆ A^G`, the limit set `Ω(τ)` is the largest strongly
irreducible `τ`-invariant linear subshift `Λ ≤ L` on which `τ` is pre-injective.

## Main declarations

* `Papers.arxiv_2011_14191.linearSubshiftRestrictEndo`: restriction of a linear CA `τ : L → L`
  to a `τ`-invariant linear subshift `Λ ≤ L`, together with `_def`, `_apply`, and
  `isLinearCAOn_linearSubshiftRestrictEndo`.
* `Papers.arxiv_2011_14191.limitSetLinearSubshift_isGreatest_stronglyIrreducible_preInjective`:
  Corollary 1.7, showing `Ω(τ)` is strongly irreducible,
  `τ`-invariant, pre-injective under `τ`, and contains every strongly irreducible `τ`-invariant
  linear subshift `Λ ≤ L` on which `τ` is pre-injective.
* `Papers.arxiv_2011_14191.nonvacuity_pre_injective_limit_set_dihedral_zero`: non-vacuity check
  witnessing the hypotheses and nontrivial strict limit set `⊥ < Ω(τ) < ⊤` on `DihedralGroup 0`.

## Source correspondence

* Ceccherini-Silberstein, Coornaert, Phung, *On linear shifts of finite type and their
  endomorphisms*, `arXiv:2011.14191`: Section 1 & Section 5 (Corollary 1.7).
-/

namespace Papers.arxiv_2011_14191

@[expose] public section

section PreInjectiveCharacterization

variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]

/-- Restriction of `τ : L → L` to a subshift `Λ ≤ L` that is forward-invariant under `τ`. -/
def linearSubshiftRestrictEndo {L Λ : LinearSubshift K G A} (τ : L → L) (hΛL : Λ ≤ L)
    (hΛinv : ∀ x : Λ, (τ ⟨x.1, hΛL x.2⟩ : G → A) ∈ Λ) (x : Λ) : Λ :=
  ⟨(τ ⟨x.1, hΛL x.2⟩).1, hΛinv x⟩

theorem linearSubshiftRestrictEndo_def {L Λ : LinearSubshift K G A} (τ : L → L) (hΛL : Λ ≤ L)
    (hΛinv : ∀ x : Λ, (τ ⟨x.1, hΛL x.2⟩ : G → A) ∈ Λ) (x : Λ) :
    linearSubshiftRestrictEndo τ hΛL hΛinv x = ⟨(τ ⟨x.1, hΛL x.2⟩).1, hΛinv x⟩ :=
  rfl

@[simp, grind =] theorem coe_linearSubshiftRestrictEndo {L Λ : LinearSubshift K G A} (τ : L → L)
    (hΛL : Λ ≤ L) (hΛinv : ∀ x : Λ, (τ ⟨x.1, hΛL x.2⟩ : G → A) ∈ Λ) (x : Λ) :
    (linearSubshiftRestrictEndo τ hΛL hΛinv x : G → A) = (τ ⟨x.1, hΛL x.2⟩).1 :=
  rfl

/-- Restricting a linear CA `τ : L → L` to a forward-invariant linear subshift `Λ ≤ L` yields a
linear CA `Λ → Λ`. -/
theorem isLinearCAOn_linearSubshiftRestrictEndo {L Λ : LinearSubshift K G A} {τ : L → L}
    (hτ : IsLinearCAOn L L τ) (hΛL : Λ ≤ L)
    (hΛinv : ∀ x : Λ, (τ ⟨x.1, hΛL x.2⟩ : G → A) ∈ Λ) :
    IsLinearCAOn Λ Λ (linearSubshiftRestrictEndo τ hΛL hΛinv) := by
  rcases hτ with ⟨τ', hτ', heq⟩
  exact ⟨τ', hτ', fun x ↦ heq ⟨x.1, hΛL x.2⟩⟩

private lemma limitSetLinearSubshift_inv [FiniteDimensional K A] [DiscreteTopology A]
    {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ)
    (x : limitSetLinearSubshift L τ hτ) :
    (τ ⟨x.1, limitSetLinearSubshift_le L τ hτ x.2⟩ : G → A) ∈ limitSetLinearSubshift L τ hτ := by
  rcases (mem_limitSetLinearSubshift L τ hτ).mp x.2 with ⟨y, hy, hyx⟩
  have heq : (⟨x.1, limitSetLinearSubshift_le L τ hτ x.2⟩ : L) = y := Subtype.ext hyx.symm
  exact (mem_limitSetLinearSubshift L τ hτ).mpr ⟨τ y, Dynamics.mapsTo_limitSet τ hy, by rw [heq]⟩

private lemma iterate_coe_linearSubshiftRestrictEndo {L Λ : LinearSubshift K G A} {τ : L → L}
    (hΛL : Λ ≤ L) (hΛinv : ∀ x : Λ, (τ ⟨x.1, hΛL x.2⟩ : G → A) ∈ Λ) :
    ∀ (n : ℕ) (x : Λ),
      ((linearSubshiftRestrictEndo τ hΛL hΛinv)^[n] x : G → A) = (τ^[n] ⟨x.1, hΛL x.2⟩).1
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_linearSubshiftRestrictEndo]
    exact congrArg (fun z : L ↦ (τ z : G → A))
      (Subtype.ext (iterate_coe_linearSubshiftRestrictEndo hΛL hΛinv n x))

/-- **Pre-injectivity characterization of the limit set** (Corollary 1.7):
over a virtually polycyclic group `G` and finite-dimensional discrete alphabet `A`, for any linear
CA `τ : L → L` on a strongly irreducible linear subshift `L ⊆ A^G`, the limit set `Ω(τ)` is
contained in `L`, strongly irreducible, `τ`-invariant with pre-injective restriction `τ|_{Ω(τ)}`,
and contains every strongly irreducible `τ`-invariant linear subshift `Λ ≤ L` on which `τ` is
pre-injective. -/
theorem limitSetLinearSubshift_isGreatest_stronglyIrreducible_preInjective
    [Group.IsVirtuallyPolycyclic G] [FiniteDimensional K A] [DiscreteUniformity A]
    (L : LinearSubshift K G A) (hirred : IsStronglyIrreducible (L : Set (G → A)))
    {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    limitSetLinearSubshift L τ hτ ≤ L ∧
      IsStronglyIrreducible (limitSetLinearSubshift L τ hτ : Set (G → A)) ∧
      (∃ hΩinv : ∀ x : limitSetLinearSubshift L τ hτ,
          (τ ⟨x.1, limitSetLinearSubshift_le L τ hτ x.2⟩ : G → A) ∈ limitSetLinearSubshift L τ hτ,
        IsPreInjectiveOn (limitSetLinearSubshift L τ hτ) (limitSetLinearSubshift L τ hτ)
          (linearSubshiftRestrictEndo τ (limitSetLinearSubshift_le L τ hτ) hΩinv)) ∧
      ∀ (Λ : LinearSubshift K G A) (hΛL : Λ ≤ L)
        (hΛinv : ∀ x : Λ, (τ ⟨x.1, hΛL x.2⟩ : G → A) ∈ Λ),
        IsStronglyIrreducible (Λ : Set (G → A)) →
        IsPreInjectiveOn Λ Λ (linearSubshiftRestrictEndo τ hΛL hΛinv) →
        Λ ≤ limitSetLinearSubshift L τ hτ := by
  have hFoelner : TauCeti.HasFoelnerSets G := TauCeti.HasFoelnerSets.of_isVirtuallyPolycyclic
  have hLMT : IsLinearMarkovType K G := isLinearMarkovType_of_isVirtuallyPolycyclic K G
  have _ : Group.FG G := hLMT.fg
  let Ω := limitSetLinearSubshift L τ hτ
  have hΩL : Ω ≤ L := limitSetLinearSubshift_le L τ hτ
  have hΩSFT : IsSFT (Ω : Set (G → A)) := hLMT.isSFT Ω
  have hstab : Dynamics.IsStable τ := isStable_of_isSFT_limitSet_of_fg L hτ hΩSFT
  obtain ⟨n₀, _, hrange⟩ := hstab.range_eq_limitSet
  rcases hτ.iterate n₀ with ⟨τn, hτn, heq_n⟩
  have himg_eq : (Ω : Set (G → A)) = τn '' (L : Set (G → A)) := by
    ext z
    simp only [Ω, coe_limitSetLinearSubshift, ← hrange, Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.1, x.2, (heq_n x).symm⟩
    · rintro ⟨x, hxL, rfl⟩
      exact ⟨τ^[n₀] ⟨x, hxL⟩, ⟨⟨x, hxL⟩, rfl⟩, heq_n ⟨x, hxL⟩⟩
  have hΩirred : IsStronglyIrreducible (Ω : Set (G → A)) := by
    rw [himg_eq]
    exact hirred.image_of_isCellularAutomaton hτn.isCellularAutomaton
  have hΩinv : ∀ x : Ω, (τ ⟨x.1, hΩL x.2⟩ : G → A) ∈ Ω :=
    fun x ↦ limitSetLinearSubshift_inv hτ x
  let τΩ : Ω → Ω := linearSubshiftRestrictEndo τ hΩL hΩinv
  have hτΩ : IsLinearCAOn Ω Ω τΩ := isLinearCAOn_linearSubshiftRestrictEndo hτ hΩL hΩinv
  have hΩsurj : Function.Surjective τΩ := fun y ↦ by
    rcases (mem_limitSetLinearSubshift L τ hτ).mp y.2 with ⟨z, hzLim, hzy⟩
    have hzImg : z ∈ τ '' Dynamics.limitSet τ := by
      rwa [image_limitSet_eq_of_isLinearCAOn hτ]
    rcases hzImg with ⟨w, hwLim, hwz⟩
    refine ⟨⟨w.1, (mem_limitSetLinearSubshift L τ hτ).mpr ⟨w, hwLim, rfl⟩⟩, Subtype.ext ?_⟩
    change (τ ⟨w.1, _⟩).1 = y.1
    rw [show (⟨w.1, hΩL ((mem_limitSetLinearSubshift L τ hτ).mpr ⟨w, hwLim, rfl⟩)⟩ : L) = w from
      Subtype.ext rfl, hwz, hzy]
  have hΩpre : IsPreInjectiveOn Ω Ω τΩ :=
    isPreInjectiveOn_of_surjective_of_hasFoelnerSets hFoelner hτΩ hΩsurj
  refine ⟨hΩL, hΩirred, ⟨hΩinv, hΩpre⟩, fun Λ hΛL hΛinv hΛirred hΛpre ↦ ?_⟩
  let τΛ : Λ → Λ := linearSubshiftRestrictEndo τ hΛL hΛinv
  have hτΛ : IsLinearCAOn Λ Λ τΛ := isLinearCAOn_linearSubshiftRestrictEndo hτ hΛL hΛinv
  have hΛSFT : IsSFT (Λ : Set (G → A)) := hLMT.isSFT Λ
  have hΛclosed : IsClosed (Subtype.val '' Set.range τΛ) := by
    rcases hτΛ with ⟨τ', hτ', heq'⟩
    have himg : Subtype.val '' Set.range τΛ = τ' '' (Λ : Set (G → A)) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x.1, x.2, (heq' x).symm⟩
      · rintro ⟨x, hxΛ, rfl⟩
        exact ⟨τΛ ⟨x, hxΛ⟩, ⟨⟨x, hxΛ⟩, rfl⟩, heq' ⟨x, hxΛ⟩⟩
    rw [himg]
    exact isClosed_image_of_isLinearCA Λ hτ'
  have hΛsurj : Function.Surjective τΛ :=
    surjective_of_isPreInjectiveOn_of_isClosed_range_of_hasFoelnerSets
      hFoelner hΛSFT hΛirred hτΛ hΛclosed hΛpre
  intro x hxΛ
  refine (mem_limitSetLinearSubshift L τ hτ).mpr ⟨⟨x, hΛL hxΛ⟩, ?_, rfl⟩
  rw [Dynamics.mem_limitSet_iff]
  intro n
  obtain ⟨y, hy⟩ := (hΛsurj.iterate n) ⟨x, hxΛ⟩
  refine ⟨⟨y.1, hΛL y.2⟩, Subtype.ext ?_⟩
  have hval := congrArg (Subtype.val : Λ → G → A) hy
  rwa [iterate_coe_linearSubshiftRestrictEndo hΛL hΛinv n y] at hval

end PreInjectiveCharacterization

section SanityCheck

private lemma isStronglyIrreducible_top {K G A : Type*} [Field K] [Group G]
    [AddCommGroup A] [Module K A] [UniformSpace A] :
    IsStronglyIrreducible ((⊤ : LinearSubshift K G A) : Set (G → A)) := by
  classical
  refine ⟨({1} : Finset G), fun x y _ _ E F hdisj ↦ ?_⟩
  refine ⟨fun g ↦ if g ∈ E then x g else y g, LinearSubshift.mem_top _,
    fun e he ↦ by simp [he], fun f hf ↦ ?_⟩
  have hfE : f ∉ E := fun hfE ↦ Set.disjoint_left.mp hdisj hfE
    ⟨f, hf, 1, Finset.mem_singleton_self 1, mul_one f⟩
  simp [hfE]

/-- Joint non-vacuity check on `DihedralGroup 0` and `Fin 2 → ℚ` for
`limitSetLinearSubshift_isGreatest_stronglyIrreducible_preInjective`: for the first-coordinate
projection linear CA `τ((x₀, x₁)) = (x₀, 0)` on `⊤`, all hypotheses hold and `⊥ < Ω(τ) < ⊤`. -/
theorem nonvacuity_pre_injective_limit_set_dihedral_zero :
    let _ : UniformSpace (Fin 2 → ℚ) := ⊥
    have _ : DiscreteUniformity (Fin 2 → ℚ) := ⟨rfl⟩
    let τ : ↥(⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) →
        ↥(⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) :=
      fun x ↦ ⟨fun g i ↦ if i = 0 then x.1 g 0 else 0, LinearSubshift.mem_top _⟩
    ∃ hτ : IsLinearCAOn (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ))
        (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) τ,
      Group.IsVirtuallyPolycyclic (DihedralGroup 0) ∧
      IsStronglyIrreducible ((⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) :
        Set (DihedralGroup 0 → Fin 2 → ℚ)) ∧
      ⊥ < limitSetLinearSubshift (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) τ hτ ∧
      limitSetLinearSubshift (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) τ hτ < ⊤ := by
  classical
  let _ : UniformSpace (Fin 2 → ℚ) := ⊥
  have _ : DiscreteUniformity (Fin 2 → ℚ) := ⟨rfl⟩
  let τ' : (DihedralGroup 0 → Fin 2 → ℚ) → (DihedralGroup 0 → Fin 2 → ℚ) :=
    fun x g i ↦ if i = 0 then x g 0 else 0
  let μ : (↥(({1} : Finset (DihedralGroup 0)) : Set (DihedralGroup 0)) → Fin 2 → ℚ) →ₗ[ℚ]
      (Fin 2 → ℚ) :=
    { toFun := fun p i ↦ if i = 0 then p ⟨1, Finset.mem_singleton_self 1⟩ 0 else 0
      map_add' := fun p q ↦ funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c p ↦ funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi] }
  let τ : ↥(⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) →
      ↥(⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) :=
    fun x ↦ ⟨τ' x.1, LinearSubshift.mem_top _⟩
  have hτ : IsLinearCAOn (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ))
      (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) τ :=
    ⟨τ', ⟨({1} : Finset (DihedralGroup 0)), μ, fun x g ↦ by simp [τ', μ]⟩, fun _ ↦ rfl⟩
  refine ⟨hτ, inferInstance, isStronglyIrreducible_top, ?_, ?_⟩
  · rw [lt_iff_le_not_ge]
    refine ⟨bot_le, fun hle ↦ ?_⟩
    let x₁ : DihedralGroup 0 → Fin 2 → ℚ := fun _ i ↦ if i = 0 then 1 else 0
    have hx₁_mem : x₁ ∈ limitSetLinearSubshift
        (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) τ hτ := by
      refine (mem_limitSetLinearSubshift _ τ hτ).mpr
        ⟨⟨x₁, LinearSubshift.mem_top _⟩, Dynamics.mem_limitSet_iff.mpr fun n ↦
          ⟨⟨x₁, LinearSubshift.mem_top _⟩, ?_⟩, rfl⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        apply Subtype.ext; ext g i; by_cases hi : i = 0 <;> simp [τ, τ', x₁, hi]
    have h0 := LinearSubshift.mem_bot.mp (hle hx₁_mem)
    exact one_ne_zero (congr_fun (congr_fun h0 1) 0)
  · rw [lt_iff_le_not_ge]
    refine ⟨le_top, fun hle ↦ ?_⟩
    let x₂ : DihedralGroup 0 → Fin 2 → ℚ := fun _ i ↦ if i = 1 then 1 else 0
    have hx₂_mem : x₂ ∈ limitSetLinearSubshift
        (⊤ : LinearSubshift ℚ (DihedralGroup 0) (Fin 2 → ℚ)) τ hτ :=
      hle (LinearSubshift.mem_top x₂)
    rcases (mem_limitSetLinearSubshift _ τ hτ).mp hx₂_mem with ⟨y, hy, hyx⟩
    rcases Dynamics.mem_limitSet_iff.mp hy 1 with ⟨z, hz⟩
    have h1 := congr_fun (congr_fun (hyx ▸ congr_arg Subtype.val hz) 1) 1
    simp [τ, τ', x₂] at h1

end SanityCheck

end

end Papers.arxiv_2011_14191
