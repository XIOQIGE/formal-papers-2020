module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Faridian, "A Note on Projective
   Modules", arXiv:2011.08086 (v1), https://arxiv.org/abs/2011.08086v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Support.Basic
public import Papers.arxiv_2011_08086.Preliminaries

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Characterization of Indecomposable Projective Modules and Bijection with Simple Modules

Formalization of Sections 1 and 3 of Hossein Faridian, *A Note on Projective Modules*
(`main.tex`, `arXiv:2011.08086v1`), grounded in canonical carriers
from `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Indecomposable projective modules over left perfect rings**: `lemma_3_1` (`List.TFAE`
   equating indecomposability, being the projective cover of every proper quotient, and
   hollowness / sum-irreducibility for nontrivial projective modules), `corollary_3_2`
   (hollowness of nontrivial `M` iff indecomposability of `P_R(M)`), and `corollary_3_3`
   (indecomposable projectives are precisely projective covers of simple modules).
2. **Commutative left perfect rings and localizations**: `lemma_3_4_i`, `lemma_3_4_ii`,
   `lemma_3_4_iii`, and `lemma_3_4` proving `Spec(R) = Max(R)` via DCC on principal ideals,
   `Supp_R(R_m) = {m}` via `J_u(R)` and T-nilpotence of `Ring.jacobson R`, and
   indecomposability of `R_m`.
3. **Main structural characterizations**: `theorem_3_5` and `theorem_1_1` (noncommutative 4-way
   `List.TFAE` without ambient projectivity hypothesis) and `theorem_3_5_comm` and
   `theorem_1_1_comm` (commutative 5-way `List.TFAE` including `P ≃ₗ[R] Localization.AtPrime m`).
4. **Lifting along projective covers and the canonical bijection**: `lemma_3_7_i`, `lemma_3_7_ii`,
   `lemma_3_7_iii` (lifting and epimorphic/isomorphic permanence for `projCoverMap`),
   `theorem_3_8_iff_linearEquiv` (`P_R(R/m) ≃ₗ[R] P_R(R/n) ↔ R/m ≃ₗ[R] R/n`),
   `theorem_3_8_comm` (`P_R(R/m) ≃ₗ[R] P_R(R/n) ↔ m = n` in the commutative case), and
   `theorem_3_8_bijection` / `theorem_1_2` (explicit `Equiv` between isomorphism classes of
   indecomposable projective left `R`-modules and simple left `R`-modules).

## Main declarations

- `Papers.arxiv_2011_08086.lemma_3_1`, `Papers.arxiv_2011_08086.corollary_3_2`,
  `Papers.arxiv_2011_08086.corollary_3_3`
- `Papers.arxiv_2011_08086.lemma_3_4_i`, `Papers.arxiv_2011_08086.lemma_3_4_spec_eq_max`,
  `Papers.arxiv_2011_08086.lemma_3_4_ii`, `Papers.arxiv_2011_08086.lemma_3_4_iii`,
  `Papers.arxiv_2011_08086.lemma_3_4`
- `Papers.arxiv_2011_08086.theorem_3_5`, `Papers.arxiv_2011_08086.theorem_1_1`,
  `Papers.arxiv_2011_08086.theorem_3_5_comm`, `Papers.arxiv_2011_08086.theorem_1_1_comm`
- `Papers.arxiv_2011_08086.lemma_3_7_i`, `Papers.arxiv_2011_08086.lemma_3_7_ii`,
  `Papers.arxiv_2011_08086.lemma_3_7_iii`, `Papers.arxiv_2011_08086.lemma_3_7`
- `Papers.arxiv_2011_08086.theorem_3_8_iff_linearEquiv`,
  `Papers.arxiv_2011_08086.theorem_3_8_comm`,
  `Papers.arxiv_2011_08086.IndecProjCarrier`, `Papers.arxiv_2011_08086.SimpleCarrier`,
  `Papers.arxiv_2011_08086.indecProjSetoid`, `Papers.arxiv_2011_08086.simpleSetoid`,
  `Papers.arxiv_2011_08086.IndecProjIsoClass`, `Papers.arxiv_2011_08086.SimpleIsoClass`,
  `Papers.arxiv_2011_08086.indecProjEquivSimple`,
  `Papers.arxiv_2011_08086.theorem_3_8_bijection`, `Papers.arxiv_2011_08086.theorem_1_2`

## Source correspondence

Informal source `main.tex` (`arXiv:2011.08086v1`), Sections 1 and 3:
- Theorem 1.1 (lines 190–202): `theorem_1_1`, `theorem_1_1_comm`.
- Theorem 1.2 (lines 186–188, 204–206): `theorem_1_2`, `indecProjEquivSimple`.
- Lemma 3.1 (lines 309–378): `lemma_3_1`.
- Corollary 3.2 (lines 380–395): `corollary_3_2`.
- Corollary 3.3 (lines 397–407): `corollary_3_3`.
- Lemma 3.4 (lines 409–436): `lemma_3_4_i`, `lemma_3_4_spec_eq_max`, `lemma_3_4_ii`,
  `lemma_3_4_iii`, `lemma_3_4`.
- Theorem 3.5 (lines 438–479): `theorem_3_5`, `theorem_3_5_comm`.
- Lemma 3.7 (lines 498–558): `lemma_3_7_i`, `lemma_3_7_ii`, `lemma_3_7_iii`, `lemma_3_7`.
- Theorem 3.8 (lines 562–604): `theorem_3_8_iff_linearEquiv`, `theorem_3_8_comm`,
  `indecProjEquivSimple`, `theorem_3_8_bijection`.

## Formalization notes

- **Corollary 3.2**: `corollary_3_2` includes the hypothesis `[Nontrivial M]`, since the zero module
  is vacuously sum-irreducible under Definition 2.4(ii) while its projective cover $0$ is not
  indecomposable under Definition 2.4(i).
- **Theorem 3.8**: In `main.tex` (`arXiv:2011.08086v1`), Theorem 3.8 (lines 562–565), the first
  sentence states $P_R(R/\mathfrak{m}) \cong P_R(R/\mathfrak{n}) \iff \mathfrak{m} = \mathfrak{n}$
  for maximal left ideals of an arbitrary left perfect ring $R$ (whose proof treats left
  multiplication $x \mapsto ax$ as left $R$-linear). Over general noncommutative left perfect rings,
  the sharp condition is $R/\mathfrak{m} \cong R/\mathfrak{n}$ (`theorem_3_8_iff_linearEquiv`),
  while $\mathfrak{m} = \mathfrak{n}$ holds verbatim when $R$ is commutative (`theorem_3_8_comm`).
  The second sentence of Theorem 3.8 (the bijection between isomorphism classes of indecomposable
  projective left $R$-modules and simple left $R$-modules) holds unconditionally for all left
  perfect rings (`indecProjEquivSimple`, `theorem_3_8_bijection`, `theorem_1_2`). A concrete
  counterexample over $M_2(\mathbb{Q})$ is proved in `Papers.arxiv_2011_08086.ErrataCounterexample`;
  see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08086

open PaperLib

/-! ### 1. Indecomposable projective modules over left perfect rings -/

section Helpers

universe u

private lemma map_symm_map_linearEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) (K : Submodule R N) :
    Submodule.map e.toLinearMap (Submodule.map e.symm.toLinearMap K) = K := by
  ext x
  simp only [Submodule.mem_map]
  refine ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ ↦ ?_, fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  have hzx : z = x := by
    rw [← hyx, ← hzy]
    exact (e.apply_symm_apply z).symm
  rwa [← hzx]

private lemma isIndecomposableModule_of_linearEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N)
    (hM : TauCeti.IsIndecomposableModule R M) :
    TauCeti.IsIndecomposableModule R N := by
  rw [isIndecomposableModule_def_paper] at hM ⊢
  refine ⟨e.toEquiv.nontrivial_congr.mp hM.1, fun K₁ K₂ hK ↦ ?_⟩
  have hcompl : IsCompl (Submodule.comap e.toLinearMap K₁) (Submodule.comap e.toLinearMap K₂) := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · have hex : e x ∈ K₁ ⊓ K₂ := ⟨hx₁, hx₂⟩
      rw [hK.disjoint.eq_bot, Submodule.mem_bot] at hex
      exact e.injective (hex.trans (map_zero e).symm)
    · have hex : e x ∈ K₁ ⊔ K₂ := hK.codisjoint.eq_top ▸ Submodule.mem_top
      obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp hex
      have hx_eq : x = e.symm y₁ + e.symm y₂ := by
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hy]
      rw [hx_eq]
      exact Submodule.add_mem_sup
        (by simpa [Submodule.mem_comap] using hy₁)
        (by simpa [Submodule.mem_comap] using hy₂)
  rcases hM.2 _ _ hcompl with h1 | h2
  · left
    have h1' := congrArg (Submodule.map e.toLinearMap) h1
    simpa [Submodule.map_comap_eq_of_surjective e.surjective] using h1'
  · right
    have h2' := congrArg (Submodule.map e.toLinearMap) h2
    simpa [Submodule.map_comap_eq_of_surjective e.surjective] using h2'

private lemma isCoatom_unique_of_isHollow {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hM : Module.IsHollow R M) {K₁ K₂ : Submodule R M}
    (hK₁ : IsCoatom K₁) (hK₂ : IsCoatom K₂) : K₁ = K₂ := by
  by_contra hne
  have hnotle : ¬ K₂ ≤ K₁ := fun hle ↦
    hK₁.1 (hK₂.2 K₁ (lt_of_le_of_ne hle (Ne.symm hne)))
  have hlt : K₁ < K₁ ⊔ K₂ := lt_of_le_of_ne le_sup_left fun heq ↦
    hnotle (heq ▸ le_sup_right)
  have hsup : K₁ ⊔ K₂ = ⊤ := hK₁.2 (K₁ ⊔ K₂) hlt
  rcases (isSumIrreducible_def_paper.mp hM) K₁ K₂ hsup with rfl | rfl
  · exact hK₁.1 rfl
  · exact hK₂.1 rfl

private lemma isCoatom_ker_of_surjective_of_isSimpleModule {R P S : Type*} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    {f : P →ₗ[R] S} (hf : Function.Surjective f) :
    IsCoatom (LinearMap.ker f) := by
  have heq : (P ⧸ LinearMap.ker f) ≃ₗ[R] S := f.quotKerEquivOfSurjective hf
  have hsimp : IsSimpleModule R (P ⧸ LinearMap.ker f) := IsSimpleModule.congr heq
  exact isSimpleModule_iff_isCoatom.mp hsimp

/-- Every simple left `R`-module is hollow (sum-irreducible). -/
theorem isHollow_of_isSimpleModule {R S : Type*} [Ring R] [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] : Module.IsHollow R S := by
  rw [isSumIrreducible_def_paper]
  intro N₁ N₂ hN
  rcases eq_bot_or_eq_top N₁ with rfl | rfl
  · exact Or.inr (by simpa using hN)
  · exact Or.inl rfl

private lemma exists_maximal_ideal_quot_linearEquiv_of_isSimpleModule {R : Type u} [Ring R]
    (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ (m : Ideal R), m.IsMaximal ∧ Nonempty ((R ⧸ m) ≃ₗ[R] S) := by
  have hnt : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S x
  have hrange_ne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    have hxmem : x ∈ LinearMap.range φ := ⟨1, by simp [φ]⟩
    rw [hbot, Submodule.mem_bot] at hxmem
    exact hx hxmem
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    exact (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left hrange_ne
  let m : Ideal R := LinearMap.ker φ
  have hm : m.IsMaximal := Ideal.isMaximal_def.mpr
    (isCoatom_ker_of_surjective_of_isSimpleModule hsurj)
  exact ⟨m, hm, ⟨φ.quotKerEquivOfSurjective hsurj⟩⟩

end Helpers

section Section3Main

universe u v w

/-- For a nontrivial projective module `P` over a left perfect ring `R`, the following are
equivalent:
1. `P` is indecomposable;
2. for every proper submodule `N` of `P`, `P` is `R`-linearly isomorphic to `P_R(P / N)` over
   `P / N`;
3. `P` is hollow (sum-irreducible). -/
theorem lemma_3_1 {R P : Type u} [Ring R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] [Module.Projective R P] [Nontrivial P] :
    List.TFAE [
      TauCeti.IsIndecomposableModule R P,
      ∀ (N : Submodule R P), N ≠ ⊤ →
        ∃ e : P ≃ₗ[R] projCoverObj R (P ⧸ N),
          projCoverMap R (P ⧸ N) ∘ₗ e.toLinearMap = N.mkQ,
      Module.IsHollow R P] := by
  tfae_have 1 → 2 := fun hind N hN ↦ by
    have hcov := (lemma_2_3 (R := R) (M := P ⧸ N) (P := projCoverObj R (P ⧸ N))).mp
      isProjectiveCover_projCoverMap
    obtain ⟨_, hrel, hmin⟩ := isClassCover_def_paper.mp hcov
    obtain ⟨f, hf⟩ := hrel ‹Module.Projective R P› N.mkQ
    obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ
      (projCoverMap R (P ⧸ N)) (Submodule.mkQ_surjective N)
    have hcomp : projCoverMap R (P ⧸ N) ∘ₗ (f ∘ₗ g) = projCoverMap R (P ⧸ N) := by
      rw [← LinearMap.comp_assoc, hf, hg]
    obtain ⟨e_fg, he_fg⟩ := hmin (f ∘ₗ g) hcomp
    let s : projCoverObj R (P ⧸ N) →ₗ[R] P := g ∘ₗ e_fg.symm.toLinearMap
    have hfs : f ∘ₗ s = LinearMap.id := by
      ext y
      have h1 : (f ∘ₗ g) (e_fg.symm y) = e_fg (e_fg.symm y) :=
        DFunLike.congr_fun he_fg.symm (e_fg.symm y)
      simpa [s] using h1
    have hcompl : IsCompl (LinearMap.ker f) (LinearMap.range s) := by
      refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxk, y, hy⟩ ↦ ?_),
        codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
      · have hy0 : y = 0 := by
          have := DFunLike.congr_fun hfs y
          simpa [hy, LinearMap.mem_ker.mp hxk] using this.symm
        rw [Submodule.mem_bot, ← hy, hy0, map_zero]
      · have hker : x - s (f x) ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub,
            show f (s (f x)) = (f ∘ₗ s) (f x) from rfl, hfs, LinearMap.id_apply, sub_self]
        have heq : x = (x - s (f x)) + s (f x) := (sub_add_cancel x (s (f x))).symm
        rw [heq]
        exact Submodule.add_mem_sup hker (LinearMap.mem_range_self s (f x))
    rcases (isIndecomposableModule_def_paper.mp hind).2 _ _ hcompl with hker_bot | hrange_bot
    · have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker_bot
      have hsurj : Function.Surjective f := fun y ↦ ⟨s y, by
        simpa using DFunLike.congr_fun hfs y⟩
      exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
    · exfalso
      have hnt_quot : Nontrivial (P ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
      have hnt_cov : Nontrivial (projCoverObj R (P ⧸ N)) := nontrivial_projCoverObj
      obtain ⟨y, hy⟩ := exists_ne (0 : projCoverObj R (P ⧸ N))
      have hsy : s y ∈ LinearMap.range s := LinearMap.mem_range_self s y
      rw [hrange_bot, Submodule.mem_bot] at hsy
      have hy0 : y = 0 := by
        have := DFunLike.congr_fun hfs y
        simpa [hsy] using this.symm
      exact hy hy0
  tfae_have 2 → 3 := fun h2 ↦ by
    rw [isSumIrreducible_def_paper]
    intro N₁ N₂ hsup
    by_cases hN₁ : N₁ = ⊤
    · exact Or.inl hN₁
    · right
      obtain ⟨e, he⟩ := h2 N₁ hN₁
      have hker_eq : LinearMap.ker (projCoverMap R (P ⧸ N₁)) =
          Submodule.map e.toLinearMap N₁ := by
        ext z
        simp only [LinearMap.mem_ker, Submodule.mem_map]
        refine ⟨fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩, fun ⟨x, hx, hxz⟩ ↦ ?_⟩
        · have hmk : N₁.mkQ (e.symm z) = 0 := by
            rw [← he]
            simpa using hz
          exact (Submodule.Quotient.mk_eq_zero N₁).mp hmk
        · rw [← hxz]
          have hmk : N₁.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N₁).mpr hx
          rw [← he] at hmk
          simpa using hmk
      have hsup' : LinearMap.ker (projCoverMap R (P ⧸ N₁)) ⊔
          Submodule.map e.toLinearMap N₂ = ⊤ := by
        rw [hker_eq, ← Submodule.map_sup, hsup, Submodule.map_top, LinearEquiv.range]
      have hmap₂ : Submodule.map e.toLinearMap N₂ = ⊤ :=
        (isSuperfluous_iff_add_eq_top.mp isSuperfluous_ker_projCoverMap) _ hsup'
      have hmap₂' := congrArg (Submodule.map e.symm.toLinearMap) hmap₂
      have hleft : Submodule.map e.symm.toLinearMap (Submodule.map e.toLinearMap N₂) = N₂ :=
        map_symm_map_linearEquiv e.symm N₂
      rw [hleft, Submodule.map_top, LinearEquiv.range] at hmap₂'
      exact hmap₂'
  tfae_have 3 → 1 := fun hhol ↦ by
    rw [isIndecomposableModule_def_paper]
    refine ⟨inferInstance, fun N₁ N₂ hcompl ↦ ?_⟩
    rcases (isSumIrreducible_def_paper.mp hhol) N₁ N₂ hcompl.codisjoint.eq_top with h1 | h2
    · right
      calc N₂ = N₂ ⊓ ⊤ := (inf_top_eq N₂).symm
        _ = N₂ ⊓ N₁ := congrArg (N₂ ⊓ ·) h1.symm
        _ = ⊥ := hcompl.disjoint.symm.eq_bot
    · left
      calc N₁ = N₁ ⊓ ⊤ := (inf_top_eq N₁).symm
        _ = N₁ ⊓ N₂ := congrArg (N₁ ⊓ ·) h2.symm
        _ = ⊥ := hcompl.disjoint.eq_bot
  tfae_finish

/-- Over a left perfect ring `R`, a nontrivial left `R`-module `M` is hollow (sum-irreducible)
if and only if its projective cover `projCoverObj R M` is indecomposable. -/
theorem corollary_3_2 {R M : Type u} [Ring R] [Ring.IsLeftPerfect R]
    [AddCommGroup M] [Module R M] [Nontrivial M] :
    Module.IsHollow R M ↔ TauCeti.IsIndecomposableModule R (projCoverObj R M) := by
  have hnt : Nontrivial (projCoverObj R M) := nontrivial_projCoverObj
  let π := projCoverMap R M
  have h31 := (lemma_3_1 (R := R) (P := projCoverObj R M)).out 3 1
  rw [← h31]
  rw [isSumIrreducible_def_paper, isSumIrreducible_def_paper]
  refine ⟨fun hM P₁ P₂ hP ↦ ?_, fun hP N₁ N₂ hN ↦ ?_⟩
  · have hmap : Submodule.map π P₁ ⊔ Submodule.map π P₂ = ⊤ := by
      rw [← Submodule.map_sup, hP, Submodule.map_top, LinearMap.range_eq_top.mpr
        projCoverMap_surjective]
    rcases hM _ _ hmap with h1 | h2
    · left
      have hsup₁ : LinearMap.ker π ⊔ P₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        have hx : π x ∈ Submodule.map π P₁ := h1 ▸ Submodule.mem_top
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
        have hker : x - y ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
        rw [show x = (x - y) + y from (sub_add_cancel x y).symm]
        exact Submodule.add_mem_sup hker hy
      exact (isSuperfluous_iff_add_eq_top.mp isSuperfluous_ker_projCoverMap) P₁ hsup₁
    · right
      have hsup₂ : LinearMap.ker π ⊔ P₂ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        have hx : π x ∈ Submodule.map π P₂ := h2 ▸ Submodule.mem_top
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
        have hker : x - y ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
        rw [show x = (x - y) + y from (sub_add_cancel x y).symm]
        exact Submodule.add_mem_sup hker hy
      exact (isSuperfluous_iff_add_eq_top.mp isSuperfluous_ker_projCoverMap) P₂ hsup₂
  · have hcomap : Submodule.comap π N₁ ⊔ Submodule.comap π N₂ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : π x ∈ N₁ ⊔ N₂ := hN ▸ Submodule.mem_top
      obtain ⟨n₁, hn₁, n₂, hn₂, hn₁₂⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₁, hy₁⟩ := projCoverMap_surjective (R := R) (M := M) n₁
      obtain ⟨y₂, hy₂⟩ := projCoverMap_surjective (R := R) (M := M) n₂
      have hy₁' : y₁ + (x - (y₁ + y₂)) ∈ Submodule.comap π N₁ := by
        rw [Submodule.mem_comap, map_add, map_sub, map_add, hy₁, hy₂, hn₁₂, sub_self, add_zero]
        exact hn₁
      have hy₂' : y₂ ∈ Submodule.comap π N₂ := by
        rw [Submodule.mem_comap, hy₂]
        exact hn₂
      rw [show x = (y₁ + (x - (y₁ + y₂))) + y₂ by abel]
      exact Submodule.add_mem_sup hy₁' hy₂'
    rcases hP _ _ hcomap with h1 | h2
    · left
      have h1' := congrArg (Submodule.map π) h1
      rw [Submodule.map_comap_eq_of_surjective projCoverMap_surjective, Submodule.map_top,
        LinearMap.range_eq_top.mpr projCoverMap_surjective] at h1'
      exact h1'
    · right
      have h2' := congrArg (Submodule.map π) h2
      rw [Submodule.map_comap_eq_of_surjective projCoverMap_surjective, Submodule.map_top,
        LinearMap.range_eq_top.mpr projCoverMap_surjective] at h2'
      exact h2'

/-- Over a left perfect ring `R`, a nontrivial projective left `R`-module `P` is indecomposable
if and only if `P ≃ₗ[R] projCoverObj R S` for some simple left `R`-module `S`. -/
theorem corollary_3_3 {R P : Type u} [Ring R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] [Module.Projective R P] [Nontrivial P] :
    TauCeti.IsIndecomposableModule R P ↔
      ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module R S),
        IsSimpleModule R S ∧ Nonempty (P ≃ₗ[R] projCoverObj R S) := by
  refine ⟨fun hind ↦ ?_, fun ⟨S, _, _, hS, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Ring.IsLeftPerfect.exists_coatom_of_projective (R := R) P
    have h12 := (lemma_3_1 (R := R) (P := P)).out 1 2
    obtain ⟨e, _⟩ := h12.mp hind N hN.1
    have hsimp : IsSimpleModule R (P ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
    exact ⟨P ⧸ N, inferInstance, inferInstance, hsimp, ⟨e⟩⟩
  · have hntS : Nontrivial S := IsSimpleModule.nontrivial R S
    have hind_cov : TauCeti.IsIndecomposableModule R (projCoverObj R S) :=
      (corollary_3_2 (R := R) (M := S)).mp isHollow_of_isSimpleModule
    exact isIndecomposableModule_of_linearEquiv e.symm hind_cov

/-! ### 2. Commutative left perfect rings and localization at maximal ideals -/

/-- Every prime ideal of a commutative left perfect ring is maximal. -/
theorem lemma_3_4_i {R : Type u} [CommRing R] [Ring.IsLeftPerfect R]
    (p : Ideal R) (hp : p.IsPrime) : p.IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient p]
  have hdom : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  refine @IsField.mk (R ⧸ p) _ (exists_pair_ne (R ⧸ p)) mul_comm fun {x} hx ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∉ p := fun hap ↦ hx ((Ideal.Quotient.eq_zero_iff_mem).mpr hap)
  obtain ⟨N, r, hr⟩ := Ring.IsLeftPerfect.hasDCCPrincipalRightIdeals (fun n ↦ a ^ (n + 1))
    fun n ↦ ⟨a, by rw [pow_succ]⟩
  have hprod0 : (1 - r * a) * a ^ (N + 1) = 0 := by
    calc (1 - r * a) * a ^ (N + 1) = a ^ (N + 1) - a ^ (N + 1 + 1) * r := by
          rw [pow_succ]; ring
      _ = 0 := sub_eq_zero.mpr hr
  have hmemp : (1 - r * a) * a ^ (N + 1) ∈ p := by
    rw [hprod0]
    exact p.zero_mem
  have hpow_notMem : a ^ (N + 1) ∉ p := Submonoid.pow_mem p.primeCompl ha (N + 1)
  have h1ra : 1 - r * a ∈ p := (hp.mem_or_mem hmemp).resolve_right hpow_notMem
  refine ⟨Ideal.Quotient.mk p r, ?_⟩
  rw [← map_mul, mul_comm a r]
  refine sub_eq_zero.mp ?_
  rw [← map_one (Ideal.Quotient.mk p), ← map_sub]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by simpa using p.neg_mem h1ra)

/-- Over a commutative left perfect ring `R`, the set of prime ideals coincides with the set of
maximal ideals. -/
theorem lemma_3_4_spec_eq_max {R : Type u} [CommRing R] [Ring.IsLeftPerfect R] :
    {p : Ideal R | p.IsPrime} = {m : Ideal R | m.IsMaximal} := by
  ext p
  exact ⟨lemma_3_4_i p, fun hm ↦ Ideal.IsMaximal.isPrime hm⟩

/-- For every maximal ideal `m` of a commutative left perfect ring `R`, the module support
`Module.support R (Localization.AtPrime m)` equals `{⟨m, m.isPrime⟩}`. -/
theorem lemma_3_4_ii {R : Type u} [CommRing R] [Ring.IsLeftPerfect R]
    (m : Ideal R) [m.IsMaximal] :
    Module.support R (Localization.AtPrime m) = {⟨m, Ideal.IsMaximal.isPrime ‹m.IsMaximal›⟩} := by
  have _ : m.IsPrime := Ideal.IsMaximal.isPrime ‹m.IsMaximal›
  ext p
  rw [Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have _ : p.asIdeal.IsPrime := p.isPrime
    have hn_max : p.asIdeal.IsMaximal := lemma_3_4_i p.asIdeal p.isPrime
    by_contra hne
    have hmn : m ≠ p.asIdeal := fun h ↦ hne (PrimeSpectrum.ext h.symm)
    have hexists_away : ∀ (u : Ideal R), u.IsMaximal →
        ∃ x ∈ ⨅ (v : Ideal R) (_ : v.IsMaximal) (_ : v ≠ u), v, x ∉ u := by
      intro u hu
      let J := Ring.jacobson R
      let π : R →+* (R ⧸ J) := Ideal.Quotient.mk J
      have _ : IsSemisimpleRing (R ⧸ J) :=
        Ring.IsLeftPerfect.isSemisimpleRing_quotient_jacobson
      have hJu : J ≤ u :=
        (Ring.jacobson_eq_sInf_isMaximal (R := R)).le.trans (sInf_le hu)
      let ubar : Ideal (R ⧸ J) := u.map π
      obtain ⟨Kbar, hcompl⟩ := ComplementedLattice.exists_isCompl ubar
      let I : Ideal R := Kbar.comap π
      have hsup_top : u ⊔ I = ⊤ := eq_top_iff.mpr fun r _ ↦ by
        have hr : π r ∈ ubar ⊔ Kbar := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
        obtain ⟨ybar, hybar, zbar, hzbar, hyz⟩ := Submodule.mem_sup.mp hr
        obtain ⟨y, hyu, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp
          hybar
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zbar
        have hzI : z ∈ I := hzbar
        have hdiff : r - (y + z) ∈ J := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change π (r - (y + z)) = 0
          rw [map_sub, map_add, hyz, sub_self]
        rw [show r = (y + (r - (y + z))) + z by abel]
        exact Submodule.add_mem_sup (u.add_mem hyu (hJu hdiff)) hzI
      have hinf_le : u ⊓ I ≤ J := fun r ⟨hru, hrI⟩ ↦ by
        have hmem : π r ∈ ubar ⊓ Kbar := ⟨Ideal.mem_map_of_mem π hru, hrI⟩
        rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
        exact (Ideal.Quotient.eq_zero_iff_mem).mp hmem
      have hI_le : I ≤ ⨅ (v : Ideal R) (_ : v.IsMaximal) (_ : v ≠ u), v := by
        refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hvu ↦ ?_
        have hmul_le : u * I ≤ v := (Ideal.mul_le_inf.trans hinf_le).trans
          ((Ring.jacobson_eq_sInf_isMaximal (R := R)).le.trans (sInf_le hv))
        rcases hv.isPrime.mul_le.mp hmul_le with huv | hIv
        · exact absurd (hu.eq_of_le hv.ne_top huv) hvu.symm
        · exact hIv
      have hnot_le : ¬ I ≤ u := fun hIu ↦ hu.ne_top (eq_top_iff.mpr (hsup_top ▸ sup_le le_rfl hIu))
      obtain ⟨x, hxI, hxu⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      exact ⟨x, hI_le hxI, hxu⟩
    obtain ⟨a₁, ha₁_mem, ha₁_notMem⟩ := hexists_away m ‹m.IsMaximal›
    obtain ⟨b₁, hb₁_mem, hb₁_notMem⟩ := hexists_away p.asIdeal hn_max
    let a : ℕ → R := fun i ↦ a₁ ^ (i + 1)
    let b : ℕ → R := fun i ↦ b₁ ^ (i + 1)
    let c : ℕ → R := fun i ↦ a i * b i
    have hc_jac : ∀ i : ℕ, c i ∈ Ring.jacobson R := fun i ↦ by
      rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
      intro v hv
      by_cases hvm : v = m
      · subst hvm
        have hb₁_v : b₁ ∈ v :=
          Ideal.mem_iInf.mp (Ideal.mem_iInf.mp
            (Ideal.mem_iInf.mp hb₁_mem v) ‹v.IsMaximal›) hmn
        have hbi : b i ∈ v := by
          dsimp [b]
          rw [pow_succ]
          exact v.mul_mem_left (b₁ ^ i) hb₁_v
        exact v.mul_mem_left (a i) hbi
      · have ha₁_v : a₁ ∈ v :=
          Ideal.mem_iInf.mp (Ideal.mem_iInf.mp
            (Ideal.mem_iInf.mp ha₁_mem v) hv) hvm
        have hai : a i ∈ v := by
          dsimp [a]
          rw [pow_succ]
          exact v.mul_mem_left (a₁ ^ i) ha₁_v
        exact v.mul_mem_right (b i) hai
    obtain ⟨N, hN⟩ := Ring.IsLeftPerfect.isLeftTNilpotent_jacobson c hc_jac
    let A : R := ∏ i ∈ Finset.range N, a i
    let B : R := ∏ i ∈ Finset.range N, b i
    have hAB : A * B = 0 := by
      have hprod (k : ℕ) :
          Ideal.leftSeqProd c k = (∏ i ∈ Finset.range k, a i) * (∏ i ∈ Finset.range k, b i) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Ideal.leftSeqProd_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
          dsimp [c]
          ring
      rw [← hprod N, hN]
    have hA_notMem : A ∉ m := Submonoid.prod_mem m.primeCompl fun i _ ↦
      Submonoid.pow_mem m.primeCompl ha₁_notMem (i + 1)
    have hB_notMem : B ∉ p.asIdeal := Submonoid.prod_mem p.asIdeal.primeCompl fun i _ ↦
      Submonoid.pow_mem p.asIdeal.primeCompl hb₁_notMem (i + 1)
    obtain ⟨x, hx⟩ := Module.mem_support_iff'.mp hp
    refine hx B hB_notMem ?_
    obtain ⟨u, hu⟩ :=
      IsLocalization.map_units (Localization.AtPrime m) (⟨A, hA_notMem⟩ : m.primeCompl)
    have hzero : A • (B • x) = 0 := by
      rw [← mul_smul, hAB, zero_smul]
    calc B • x = (1 : Localization.AtPrime m) * (B • x) := (one_mul _).symm
      _ = ((↑u⁻¹ : Localization.AtPrime m) * (u : Localization.AtPrime m)) * (B • x) := by
          rw [u.inv_mul]
      _ = (↑u⁻¹ : Localization.AtPrime m) *
            (algebraMap R (Localization.AtPrime m) A * (B • x)) := by
          rw [mul_assoc, hu]
      _ = (↑u⁻¹ : Localization.AtPrime m) * (A • (B • x)) := by
          rw [← Algebra.smul_def]
      _ = 0 := by rw [hzero, mul_zero]
  · rintro rfl
    rw [Module.mem_support_iff']
    refine ⟨(1 : Localization.AtPrime m), fun r hr hrx ↦ ?_⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime m) (⟨r, hr⟩ : m.primeCompl)
    have h1 : (1 : Localization.AtPrime m) = 0 := by
      calc (1 : Localization.AtPrime m) = (↑u⁻¹ : Localization.AtPrime m) * (u : _) :=
            u.inv_mul.symm
        _ = (↑u⁻¹ : Localization.AtPrime m) * (r • (1 : Localization.AtPrime m)) := by
            rw [hu, Algebra.smul_def, mul_one]
        _ = 0 := by rw [hrx, mul_zero]
    exact one_ne_zero h1

/-- For every maximal ideal `m` of a commutative ring `R`, the localization
`Localization.AtPrime m` is an indecomposable `R`-module. -/
theorem lemma_3_4_iii {R : Type u} [CommRing R] (m : Ideal R) [m.IsMaximal] :
    TauCeti.IsIndecomposableModule R (Localization.AtPrime m) := by
  have _ : m.IsPrime := Ideal.IsMaximal.isPrime ‹m.IsMaximal›
  let Rₘ := Localization.AtPrime m
  have hnt : Nontrivial Rₘ := inferInstance
  rw [isIndecomposableModule_def_paper]
  refine ⟨hnt, fun N₁ N₂ hcompl ↦ ?_⟩
  have hclosed : ∀ (N K : Submodule R Rₘ), IsCompl N K →
      ∀ (z : Rₘ) (x : Rₘ), x ∈ N → z • x ∈ N := by
    intro N K hNK z x hxN
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj m.primeCompl z
    have hdecomp : z • x ∈ N ⊔ K := hNK.codisjoint.eq_top ▸ Submodule.mem_top
    obtain ⟨n, hn, k, hk, hnk⟩ := Submodule.mem_sup.mp hdecomp
    have hsk : (s : R) • k = 0 := by
      have hsz : (s : R) • (z • x) = r • x := by
        calc (s : R) • (z • x) = (algebraMap R Rₘ s * z) * x := by
              rw [Algebra.smul_def, smul_eq_mul, mul_assoc]
          _ = (z * algebraMap R Rₘ s) * x := by rw [mul_comm (algebraMap R Rₘ s) z]
          _ = algebraMap R Rₘ r * x := by rw [hz]
          _ = r • x := (Algebra.smul_def r x).symm
      have hdiff : (s : R) • k = r • x - (s : R) • n := by
        rw [← hsz, ← hnk, smul_add, add_sub_cancel_left]
      have hmem : (s : R) • k ∈ N ⊓ K :=
        ⟨hdiff ▸ N.sub_mem (N.smul_mem r hxN) (N.smul_mem s hn), K.smul_mem s hk⟩
      rwa [hNK.disjoint.eq_bot, Submodule.mem_bot] at hmem
    obtain ⟨u, hu⟩ := IsLocalization.map_units Rₘ s
    have hk0 : k = 0 := by
      calc k = (↑u⁻¹ : Rₘ) * ((u : Rₘ) * k) := by rw [← mul_assoc, u.inv_mul, one_mul]
        _ = (↑u⁻¹ : Rₘ) * ((s : R) • k) := by rw [hu, Algebra.smul_def]
        _ = 0 := by rw [hsk, mul_zero]
    rw [← hnk, hk0, add_zero]
    exact hn
  let N₁' : Ideal Rₘ :=
    { carrier := N₁
      add_mem' := N₁.add_mem'
      zero_mem' := N₁.zero_mem'
      smul_mem' := fun z {x} hx ↦ hclosed N₁ N₂ hcompl z x hx }
  let N₂' : Ideal Rₘ :=
    { carrier := N₂
      add_mem' := N₂.add_mem'
      zero_mem' := N₂.zero_mem'
      smul_mem' := fun z {x} hx ↦ hclosed N₂ N₁ hcompl.symm z x hx }
  have h1 : (1 : Rₘ) ∈ N₁' ⊔ N₂' := by
    have h1' : (1 : Rₘ) ∈ N₁ ⊔ N₂ := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h1'
    have hmem : x + y ∈ N₁' ⊔ N₂' :=
      Submodule.add_mem_sup (show x ∈ N₁' from hx) (show y ∈ N₂' from hy)
    rwa [hxy] at hmem
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ := Submodule.mem_sup.mp h1
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one he₁₂ with hu₁ | hu₂
  · right
    have htop₁ : N₁' = ⊤ := (Ideal.eq_top_iff_one N₁').mpr <| by
      simpa using N₁'.smul_mem (↑hu₁.unit⁻¹ : Rₘ) he₁
    refine eq_bot_iff.mpr fun x hx₂ ↦ ?_
    have hx₁ : x ∈ N₁ := by
      change x ∈ N₁'
      rw [htop₁]
      exact Submodule.mem_top
    have hmem : x ∈ N₁ ⊓ N₂ := ⟨hx₁, hx₂⟩
    rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
  · left
    have htop₂ : N₂' = ⊤ := (Ideal.eq_top_iff_one N₂').mpr <| by
      simpa using N₂'.smul_mem (↑hu₂.unit⁻¹ : Rₘ) he₂
    refine eq_bot_iff.mpr fun x hx₁ ↦ ?_
    have hx₂ : x ∈ N₂ := by
      change x ∈ N₂'
      rw [htop₂]
      exact Submodule.mem_top
    have hmem : x ∈ N₁ ⊓ N₂ := ⟨hx₁, hx₂⟩
    rwa [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem

/-- Over a commutative left perfect ring `R`, every prime ideal is maximal,
`Supp_R(R_m) = {m}` for every maximal ideal `m`, and `R_m` is an indecomposable `R`-module. -/
theorem lemma_3_4 {R : Type u} [CommRing R] [Ring.IsLeftPerfect R] :
    (∀ p : Ideal R, p.IsPrime → p.IsMaximal) ∧
      (∀ (m : Ideal R) [m.IsMaximal],
        Module.support R (Localization.AtPrime m) = {⟨m, Ideal.IsMaximal.isPrime ‹m.IsMaximal›⟩}) ∧
      (∀ (m : Ideal R) [m.IsMaximal],
        TauCeti.IsIndecomposableModule R (Localization.AtPrime m)) :=
  ⟨lemma_3_4_i, fun m _ ↦ lemma_3_4_ii m, fun m _ ↦ lemma_3_4_iii m⟩

/-! ### 3. Main characterizations of indecomposable projective modules -/

/-- For a nontrivial left module `P` over a left perfect ring `R` (without assuming `P`
projective a priori), the following four assertions are equivalent:
1. `P` is an indecomposable projective `R`-module;
2. `P` is a hollow (sum-irreducible) projective `R`-module;
3. `P` is `R`-linearly isomorphic over `P / N` to `projCoverObj R (P ⧸ N)` for every proper
   submodule `N` of `P`;
4. `P ≃ₗ[R] projCoverObj R (R ⧸ m)` for some maximal left ideal `m` of `R`. -/
theorem theorem_3_5 {R P : Type u} [Ring R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] [Nontrivial P] :
    List.TFAE [
      TauCeti.IsIndecomposableModule R P ∧ Module.Projective R P,
      Module.IsHollow R P ∧ Module.Projective R P,
      ∀ (N : Submodule R P), N ≠ ⊤ →
        ∃ e : P ≃ₗ[R] projCoverObj R (P ⧸ N),
          projCoverMap R (P ⧸ N) ∘ₗ e.toLinearMap = N.mkQ,
      ∃ (m : Ideal R), m.IsMaximal ∧ Nonempty (P ≃ₗ[R] projCoverObj R (R ⧸ m))] := by
  tfae_have 1 → 2 := fun ⟨hind, hproj⟩ ↦
    ⟨((lemma_3_1 (R := R) (P := P)).out 1 3).mp hind, hproj⟩
  tfae_have 2 → 3 := fun ⟨hhol, hproj⟩ ↦
    ((lemma_3_1 (R := R) (P := P)).out 3 2).mp hhol
  tfae_have 3 → 1 := fun h3 ↦ by
    obtain ⟨e, _⟩ := h3 ⊥ bot_ne_top
    have hproj : Module.Projective R P := Module.Projective.of_equiv e.symm
    exact ⟨((lemma_3_1 (R := R) (P := P)).out 2 1).mp h3, hproj⟩
  tfae_have 1 → 4 := fun ⟨hind, hproj⟩ ↦ by
    obtain ⟨S, _, _, hS, ⟨e₁⟩⟩ := (corollary_3_3 (R := R) (P := P)).mp hind
    obtain ⟨m, hm, ⟨e₂⟩⟩ := exists_maximal_ideal_quot_linearEquiv_of_isSimpleModule (R := R) S
    have hcov : TauCeti.IsProjectiveCover (e₂.symm.toLinearMap ∘ₗ projCoverMap R S) :=
      isProjectiveCover_projCoverMap.comp e₂.symm.surjective
        (by rw [e₂.symm.ker]; exact TauCeti.isSuperfluous_bot)
    obtain ⟨e₃, _⟩ := exists_linearEquiv_projCoverObj_of_isProjectiveCover hcov
    exact ⟨m, hm, ⟨e₁.trans e₃⟩⟩
  tfae_have 4 → 1 := fun ⟨m, hm, ⟨e⟩⟩ ↦ by
    have hsimp : IsSimpleModule R (R ⧸ m) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨m, hm, ⟨LinearEquiv.refl R (R ⧸ m)⟩⟩
    have hnt_quot : Nontrivial (R ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
    have hnt_cov : Nontrivial (projCoverObj R (R ⧸ m)) := nontrivial_projCoverObj
    have hind_cov : TauCeti.IsIndecomposableModule R (projCoverObj R (R ⧸ m)) :=
      (corollary_3_3 (R := R) (P := projCoverObj R (R ⧸ m))).mpr
        ⟨R ⧸ m, inferInstance, inferInstance, hsimp, ⟨LinearEquiv.refl R _⟩⟩
    exact ⟨isIndecomposableModule_of_linearEquiv e.symm hind_cov,
      Module.Projective.of_equiv e.symm⟩
  tfae_finish

private lemma forall_quot_isProjectiveCover_iff {R P : Type u} [Ring R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] :
    (∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Nontrivial Q] (q : P →ₗ[R] Q),
      Function.Surjective q → TauCeti.IsProjectiveCover q) ↔
      ∀ (N : Submodule R P), N ≠ ⊤ →
        ∃ e : P ≃ₗ[R] projCoverObj R (P ⧸ N),
          projCoverMap R (P ⧸ N) ∘ₗ e.toLinearMap = N.mkQ := by
  refine ⟨fun h N hN ↦ ?_, fun h Q _ _ _ q hq ↦ ?_⟩
  · have _ : Nontrivial (P ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr hN
    exact (isProjectiveCover_iff_exists_linearEquiv_projCoverMap N.mkQ).mp
      (h (P ⧸ N) N.mkQ (Submodule.mkQ_surjective N))
  · let eQuot : (P ⧸ LinearMap.ker q) ≃ₗ[R] Q := q.quotKerEquivOfSurjective hq
    have hnt_quot : Nontrivial (P ⧸ LinearMap.ker q) :=
      eQuot.symm.toEquiv.nontrivial_congr.mp ‹Nontrivial Q›
    have hker_ne : LinearMap.ker q ≠ ⊤ :=
      Submodule.Quotient.nontrivial_iff.mp hnt_quot
    have hmkQ : TauCeti.IsProjectiveCover (LinearMap.ker q).mkQ :=
      (isProjectiveCover_iff_exists_linearEquiv_projCoverMap _).mpr (h _ hker_ne)
    exact hmkQ.of_semilinearEquiv (LinearEquiv.refl R P) eQuot fun _ ↦ rfl

private lemma exists_maximal_isProjectiveCover_iff {R P : Type u} [Ring R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] :
    (∃ (m : Ideal R), m.IsMaximal ∧ ∃ π : P →ₗ[R] R ⧸ m, TauCeti.IsProjectiveCover π) ↔
      ∃ (m : Ideal R), m.IsMaximal ∧ Nonempty (P ≃ₗ[R] projCoverObj R (R ⧸ m)) := by
  refine ⟨fun ⟨m, hm, π, hπ⟩ ↦ ?_, fun ⟨m, hm, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨e, _⟩ := exists_linearEquiv_projCoverObj_of_isProjectiveCover hπ
    exact ⟨m, hm, ⟨e⟩⟩
  · refine ⟨m, hm, projCoverMap R (R ⧸ m) ∘ₗ e.toLinearMap, ?_⟩
    exact (isProjectiveCover_iff_exists_linearEquiv_projCoverMap _).mpr ⟨e, rfl⟩

/-- Four-way characterization of indecomposable projective left modules over a left perfect ring
`R`: indecomposability with projectivity, hollowness with projectivity, serving as a projective
cover via every surjective map onto a nontrivial module, and admitting a projective-cover
epimorphism onto `R ⧸ m` for some maximal left ideal `m` of `R`. -/
theorem theorem_1_1 {R P : Type u} [Ring R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] [Nontrivial P] :
    List.TFAE [
      TauCeti.IsIndecomposableModule R P ∧ Module.Projective R P,
      Module.IsHollow R P ∧ Module.Projective R P,
      ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Nontrivial Q] (q : P →ₗ[R] Q),
        Function.Surjective q → TauCeti.IsProjectiveCover q,
      ∃ (m : Ideal R), m.IsMaximal ∧ ∃ π : P →ₗ[R] R ⧸ m, TauCeti.IsProjectiveCover π] := by
  tfae_have 1 ↔ 2 := (theorem_3_5 (R := R) (P := P)).out 1 2
  tfae_have 1 ↔ 3 :=
    ((theorem_3_5 (R := R) (P := P)).out 1 3).trans forall_quot_isProjectiveCover_iff.symm
  tfae_have 1 ↔ 4 :=
    ((theorem_3_5 (R := R) (P := P)).out 1 4).trans exists_maximal_isProjectiveCover_iff.symm
  tfae_finish

/-- Over a commutative left perfect ring `R`, the four conditions of `theorem_3_5` are further
equivalent to `P ≃ₗ[R] Localization.AtPrime m` for some maximal ideal `m` of `R`. -/
theorem theorem_3_5_comm {R P : Type u} [CommRing R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] [Nontrivial P] :
    List.TFAE [
      TauCeti.IsIndecomposableModule R P ∧ Module.Projective R P,
      Module.IsHollow R P ∧ Module.Projective R P,
      ∀ (N : Submodule R P), N ≠ ⊤ →
        ∃ e : P ≃ₗ[R] projCoverObj R (P ⧸ N),
          projCoverMap R (P ⧸ N) ∘ₗ e.toLinearMap = N.mkQ,
      ∃ (m : Ideal R), m.IsMaximal ∧ Nonempty (P ≃ₗ[R] projCoverObj R (R ⧸ m)),
      ∃ (m : Ideal R) (hm : m.IsMaximal),
        Nonempty (P ≃ₗ[R] @Localization.AtPrime R _ m (Ideal.IsMaximal.isPrime hm))] := by
  tfae_have 1 ↔ 2 := (theorem_3_5 (R := R) (P := P)).out 1 2
  tfae_have 1 ↔ 3 := (theorem_3_5 (R := R) (P := P)).out 1 3
  tfae_have 1 ↔ 4 := (theorem_3_5 (R := R) (P := P)).out 1 4
  tfae_have 4 → 5 := fun ⟨m, hm, ⟨eP⟩⟩ ↦ by
    have _ : m.IsPrime := Ideal.IsMaximal.isPrime hm
    let Rₘ := Localization.AtPrime m
    have hind_m : TauCeti.IsIndecomposableModule R Rₘ := lemma_3_4_iii m
    have hnt_m : Nontrivial Rₘ := (isIndecomposableModule_def_paper.mp hind_m).1
    have hflat_m : Module.IsFlat R Rₘ :=
      Module.isFlat_iff_flat.mpr (IsLocalization.flat Rₘ m.primeCompl)
    have hproj_m : Module.Projective R Rₘ := Ring.IsLeftPerfect.projective_of_isFlat hflat_m
    have hpair : TauCeti.IsIndecomposableModule R Rₘ ∧ Module.Projective R Rₘ :=
      ⟨hind_m, hproj_m⟩
    obtain ⟨n, hn, ⟨eₘ⟩⟩ := ((theorem_3_5 (R := R) (P := Rₘ)).out 1 4).mp hpair
    have hnm : n = m := by
      by_contra hne
      have hnotle : ¬ n ≤ m := fun hle ↦ hne (hn.eq_of_le hm.ne_top hle)
      obtain ⟨a, han, ham⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
      obtain ⟨u, hu⟩ := IsLocalization.map_units Rₘ (⟨a, ham⟩ : m.primeCompl)
      have hsurj_Rm : Function.Surjective (fun x : Rₘ ↦ a • x) := fun y ↦
        ⟨(↑u⁻¹ : Rₘ) * y, by
          calc a • ((↑u⁻¹ : Rₘ) * y) = (u : Rₘ) * ((↑u⁻¹ : Rₘ) * y) := by
                rw [hu, Algebra.smul_def]
            _ = y := by rw [← mul_assoc, u.mul_inv, one_mul]⟩
      have hsurj_cov : Function.Surjective
          (fun z : projCoverObj R (R ⧸ n) ↦ a • z) := fun w ↦ by
        obtain ⟨x, hx⟩ := hsurj_Rm (eₘ.symm w)
        have hx' : a • x = eₘ.symm w := hx
        refine ⟨eₘ x, ?_⟩
        dsimp only
        rw [← map_smul, hx', eₘ.apply_symm_apply]
      have hsurj_quot : Function.Surjective (fun q : R ⧸ n ↦ a • q) := fun q ↦ by
        obtain ⟨w, rfl⟩ := projCoverMap_surjective (R := R) (M := R ⧸ n) q
        obtain ⟨z, hz⟩ := hsurj_cov w
        refine ⟨projCoverMap R (R ⧸ n) z, ?_⟩
        dsimp only
        rw [← map_smul, show a • z = (fun y ↦ a • y) z from rfl, hz]
      obtain ⟨q, hq⟩ := hsurj_quot (1 : R ⧸ n)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hzero : a • Ideal.Quotient.mk n r = 0 := by
        change Ideal.Quotient.mk n a * Ideal.Quotient.mk n r = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact n.mul_mem_right r han
      dsimp only at hq
      rw [hzero] at hq
      exact zero_ne_one hq
    subst hnm
    exact ⟨n, hn, ⟨eP.trans eₘ.symm⟩⟩
  tfae_have 5 → 1 := fun ⟨m, hm, ⟨e⟩⟩ ↦ by
    have _ : m.IsPrime := Ideal.IsMaximal.isPrime hm
    have hind_m : TauCeti.IsIndecomposableModule R (Localization.AtPrime m) := lemma_3_4_iii m
    have hflat_m : Module.IsFlat R (Localization.AtPrime m) :=
      Module.isFlat_iff_flat.mpr (IsLocalization.flat (Localization.AtPrime m) m.primeCompl)
    have hproj_m : Module.Projective R (Localization.AtPrime m) :=
      Ring.IsLeftPerfect.projective_of_isFlat hflat_m
    exact ⟨isIndecomposableModule_of_linearEquiv e.symm hind_m,
      Module.Projective.of_equiv e.symm⟩
  tfae_finish

/-- Five-way characterization of indecomposable projective modules over a commutative left
perfect ring `R`, adding `R`-linear isomorphism with `Localization.AtPrime m` to the four
assertions of `theorem_1_1`. -/
theorem theorem_1_1_comm {R P : Type u} [CommRing R] [Ring.IsLeftPerfect R]
    [AddCommGroup P] [Module R P] [Nontrivial P] :
    List.TFAE [
      TauCeti.IsIndecomposableModule R P ∧ Module.Projective R P,
      Module.IsHollow R P ∧ Module.Projective R P,
      ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Nontrivial Q] (q : P →ₗ[R] Q),
        Function.Surjective q → TauCeti.IsProjectiveCover q,
      ∃ (m : Ideal R), m.IsMaximal ∧ ∃ π : P →ₗ[R] R ⧸ m, TauCeti.IsProjectiveCover π,
      ∃ (m : Ideal R) (hm : m.IsMaximal),
        Nonempty (P ≃ₗ[R] @Localization.AtPrime R _ m (Ideal.IsMaximal.isPrime hm))] := by
  tfae_have 1 ↔ 2 := (theorem_3_5_comm (R := R) (P := P)).out 1 2
  tfae_have 1 ↔ 3 :=
    ((theorem_3_5_comm (R := R) (P := P)).out 1 3).trans forall_quot_isProjectiveCover_iff.symm
  tfae_have 1 ↔ 4 :=
    ((theorem_3_5_comm (R := R) (P := P)).out 1 4).trans exists_maximal_isProjectiveCover_iff.symm
  tfae_have 1 ↔ 5 := (theorem_3_5_comm (R := R) (P := P)).out 1 5
  tfae_finish

/-! ### 4. Functorial lifting of projective covers and bijection with simple modules -/

/-- Every `R`-linear map `f : M →ₗ[R] N` between modules over a left perfect ring `R` lifts to an
`R`-linear map `ftilde : projCoverObj R M →ₗ[R] projCoverObj R N` satisfying
`projCoverMap R N ∘ₗ ftilde = f ∘ₗ projCoverMap R M`. -/
theorem lemma_3_7_i {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    ∃ ftilde : projCoverObj R M →ₗ[R] projCoverObj R N,
      projCoverMap R N ∘ₗ ftilde = f ∘ₗ projCoverMap R M :=
  isProjectiveCover_projCoverMap.exists_lift isProjectiveCover_projCoverMap f

/-- Any `R`-linear lift `g : projCoverObj R M →ₗ[R] projCoverObj R N` of a surjective map
`f : M →ₗ[R] N` is surjective. -/
theorem lemma_3_7_ii {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Surjective f)
    {g : projCoverObj R M →ₗ[R] projCoverObj R N}
    (hg : projCoverMap R N ∘ₗ g = f ∘ₗ projCoverMap R M) :
    Function.Surjective g :=
  isProjectiveCover_projCoverMap.surjective_of_comp_eq isProjectiveCover_projCoverMap hf hg

/-- Any `R`-linear lift `g : projCoverObj R M →ₗ[R] projCoverObj R N` of a bijective map
`f : M →ₗ[R] N` is bijective. -/
theorem lemma_3_7_iii {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Bijective f)
    {g : projCoverObj R M →ₗ[R] projCoverObj R N}
    (hg : projCoverMap R N ∘ₗ g = f ∘ₗ projCoverMap R M) :
    Function.Bijective g :=
  isProjectiveCover_projCoverMap.bijective_of_comp_eq_of_bijective
    isProjectiveCover_projCoverMap hf hg

/-- Combined lifting and permanence properties of chosen projective covers along an `R`-linear map
`f : M →ₗ[R] N` over a left perfect ring `R`: existence of a lift, surjectivity of any lift when
`f` is surjective, and bijectivity of any lift when `f` is bijective. -/
theorem lemma_3_7 {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    (∃ ftilde : projCoverObj R M →ₗ[R] projCoverObj R N,
      projCoverMap R N ∘ₗ ftilde = f ∘ₗ projCoverMap R M) ∧
    (Function.Surjective f → ∀ g : projCoverObj R M →ₗ[R] projCoverObj R N,
      projCoverMap R N ∘ₗ g = f ∘ₗ projCoverMap R M → Function.Surjective g) ∧
    (Function.Bijective f → ∀ g : projCoverObj R M →ₗ[R] projCoverObj R N,
      projCoverMap R N ∘ₗ g = f ∘ₗ projCoverMap R M → Function.Bijective g) :=
  ⟨lemma_3_7_i f, fun hf _ hg ↦ lemma_3_7_ii hf hg, fun hf _ hg ↦ lemma_3_7_iii hf hg⟩

private lemma nonempty_linearEquiv_projCoverObj_iff_of_isSimpleModule {R : Type u} [Ring R]
    [Ring.IsLeftPerfect R] (S₁ S₂ : Type u) [AddCommGroup S₁] [Module R S₁]
    [IsSimpleModule R S₁] [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₂] :
    Nonempty (projCoverObj R S₁ ≃ₗ[R] projCoverObj R S₂) ↔ Nonempty (S₁ ≃ₗ[R] S₂) := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hnt₁ : Nontrivial S₁ := IsSimpleModule.nontrivial R S₁
    have hhol_cov : Module.IsHollow R (projCoverObj R S₁) := by
      have hnt_cov : Nontrivial (projCoverObj R S₁) := nontrivial_projCoverObj
      have hind_cov : TauCeti.IsIndecomposableModule R (projCoverObj R S₁) :=
        (corollary_3_2 (R := R) (M := S₁)).mp isHollow_of_isSimpleModule
      exact ((lemma_3_1 (R := R) (P := projCoverObj R S₁)).out 1 3).mp hind_cov
    let ψ : projCoverObj R S₁ →ₗ[R] S₂ := projCoverMap R S₂ ∘ₗ φ.toLinearMap
    have hψ_surj : Function.Surjective ψ :=
      projCoverMap_surjective.comp φ.surjective
    have hk₁ : IsCoatom (LinearMap.ker (projCoverMap R S₁)) :=
      isCoatom_ker_of_surjective_of_isSimpleModule projCoverMap_surjective
    have hk₂ : IsCoatom (LinearMap.ker ψ) :=
      isCoatom_ker_of_surjective_of_isSimpleModule hψ_surj
    have hker_eq : LinearMap.ker (projCoverMap R S₁) = LinearMap.ker ψ :=
      isCoatom_unique_of_isHollow hhol_cov hk₁ hk₂
    have e₁ : (projCoverObj R S₁ ⧸ LinearMap.ker (projCoverMap R S₁)) ≃ₗ[R] S₁ :=
      (projCoverMap R S₁).quotKerEquivOfSurjective projCoverMap_surjective
    have e₂ : (projCoverObj R S₁ ⧸ LinearMap.ker ψ) ≃ₗ[R] S₂ :=
      ψ.quotKerEquivOfSurjective hψ_surj
    exact ⟨e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hker_eq).trans e₂)⟩
  · obtain ⟨g, hg⟩ := lemma_3_7_i e.toLinearMap
    exact ⟨LinearEquiv.ofBijective g (lemma_3_7_iii e.bijective hg)⟩

/-- For maximal left ideals `m, n` of an arbitrary left perfect ring `R`,
`projCoverObj R (R ⧸ m) ≃ₗ[R] projCoverObj R (R ⧸ n)` holds if and only if
`(R ⧸ m) ≃ₗ[R] (R ⧸ n)`. -/
theorem theorem_3_8_iff_linearEquiv {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    (m n : Ideal R) [m.IsMaximal] [n.IsMaximal] :
    Nonempty (projCoverObj R (R ⧸ m) ≃ₗ[R] projCoverObj R (R ⧸ n)) ↔
      Nonempty ((R ⧸ m) ≃ₗ[R] (R ⧸ n)) := by
  have hm : IsSimpleModule R (R ⧸ m) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨m, ‹m.IsMaximal›, ⟨LinearEquiv.refl R (R ⧸ m)⟩⟩
  have hn : IsSimpleModule R (R ⧸ n) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨n, ‹n.IsMaximal›, ⟨LinearEquiv.refl R (R ⧸ n)⟩⟩
  exact nonempty_linearEquiv_projCoverObj_iff_of_isSimpleModule (R ⧸ m) (R ⧸ n)

/-- For maximal ideals `m, n` of a commutative left perfect ring `R`,
`projCoverObj R (R ⧸ m) ≃ₗ[R] projCoverObj R (R ⧸ n)` holds if and only if `m = n`. -/
theorem theorem_3_8_comm {R : Type u} [CommRing R] [Ring.IsLeftPerfect R]
    (m n : Ideal R) [m.IsMaximal] [n.IsMaximal] :
    Nonempty (projCoverObj R (R ⧸ m) ≃ₗ[R] projCoverObj R (R ⧸ n)) ↔ m = n := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hmn ↦ by subst hmn; exact ⟨LinearEquiv.refl R _⟩⟩
  by_contra hne
  have hnotle : ¬ m ≤ n := fun hle ↦ hne (‹m.IsMaximal›.eq_of_le ‹n.IsMaximal›.ne_top hle)
  obtain ⟨a, ham, han⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  have hspan_top : Ideal.span {a} ⊔ n = ⊤ := by
    by_contra hne_top
    have heq : n = Ideal.span {a} ⊔ n :=
      Ideal.IsMaximal.eq_of_le ‹n.IsMaximal› hne_top le_sup_right
    exact han (heq ▸ Submodule.mem_sup_left (Ideal.mem_span_singleton_self a))
  have h1mem : (1 : R) ∈ Ideal.span {a} ⊔ n := hspan_top ▸ Submodule.mem_top
  obtain ⟨u, hu, y, hyn, huy⟩ := Submodule.mem_sup.mp h1mem
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu
  let mulA_n : (R ⧸ n) →ₗ[R] (R ⧸ n) := a • LinearMap.id
  have hbij_n : Function.Bijective mulA_n := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ⟨r • q, ?_⟩⟩
    · have hrq : r • (a • q₁) = r • (a • q₂) := congrArg (r • ·) hq
      have hact (z : R ⧸ n) : r • (a • z) = z := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← mul_smul]
        change Ideal.Quotient.mk n (r * a) * Ideal.Quotient.mk n x = Ideal.Quotient.mk n x
        rw [← map_mul, Ideal.Quotient.eq]
        have hdiff : r * a * x - x = -(y * x) := by
          calc r * a * x - x = (r * a + y - 1) * x - y * x := by ring
            _ = -(y * x) := by rw [huy, sub_self, zero_mul, zero_sub]
        rw [hdiff]
        exact n.neg_mem (n.mul_mem_right x hyn)
      rwa [hact q₁, hact q₂] at hrq
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      dsimp [mulA_n]
      rw [← mul_smul, mul_comm a r]
      change Ideal.Quotient.mk n (r * a) * Ideal.Quotient.mk n x = Ideal.Quotient.mk n x
      rw [← map_mul, Ideal.Quotient.eq]
      have hdiff : r * a * x - x = -(y * x) := by
        calc r * a * x - x = (r * a + y - 1) * x - y * x := by ring
          _ = -(y * x) := by rw [huy, sub_self, zero_mul, zero_sub]
      rw [hdiff]
      exact n.neg_mem (n.mul_mem_right x hyn)
  let mulA_Pn : projCoverObj R (R ⧸ n) →ₗ[R] projCoverObj R (R ⧸ n) := a • LinearMap.id
  have hcomm_n : projCoverMap R (R ⧸ n) ∘ₗ mulA_Pn = mulA_n ∘ₗ projCoverMap R (R ⧸ n) := by
    ext z
    simp [mulA_Pn, mulA_n]
  have hbij_Pn : Function.Bijective mulA_Pn := lemma_3_7_iii hbij_n hcomm_n
  have hsurj_Pm : Function.Surjective
      (fun z : projCoverObj R (R ⧸ m) ↦ a • z) := fun w ↦ by
    obtain ⟨x, hx⟩ := hbij_Pn.2 (φ w)
    refine ⟨φ.symm x, ?_⟩
    dsimp only
    rw [← map_smul, show a • x = mulA_Pn x from rfl, hx, φ.symm_apply_apply]
  have hsurj_m : Function.Surjective (fun q : R ⧸ m ↦ a • q) := fun q ↦ by
    obtain ⟨w, rfl⟩ := projCoverMap_surjective (R := R) (M := R ⧸ m) q
    obtain ⟨z, hz⟩ := hsurj_Pm w
    refine ⟨projCoverMap R (R ⧸ m) z, ?_⟩
    dsimp only
    rw [← map_smul, show a • z = (fun y ↦ a • y) z from rfl, hz]
  obtain ⟨q, hq⟩ := hsurj_m (1 : R ⧸ m)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hzero : a • Ideal.Quotient.mk m x = 0 := by
    change Ideal.Quotient.mk m a * Ideal.Quotient.mk m x = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact m.mul_mem_right x ham
  dsimp only at hq
  rw [hzero] at hq
  exact zero_ne_one hq

/-- Bundled indecomposable projective left `R`-module in `Type u`. -/
structure IndecProjCarrier (R : Type u) [Ring R] : Type (u + 1) where
  /-- Underlying carrier type of the indecomposable projective module. -/
  carrier : Type u
  /-- Additive abelian group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- Left `R`-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- Projectivity witness over `R`. -/
  projective : Module.Projective R carrier
  /-- Indecomposability witness over `R`. -/
  indecomposable : TauCeti.IsIndecomposableModule R carrier

attribute [scoped instance] IndecProjCarrier.addCommGroup IndecProjCarrier.module

/-- Bundled simple left `R`-module in `Type u`. -/
structure SimpleCarrier (R : Type u) [Ring R] : Type (u + 1) where
  /-- Underlying carrier type of the simple module. -/
  carrier : Type u
  /-- Additive abelian group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- Left `R`-module structure on `carrier`. -/
  [module : Module R carrier]
  /-- Simplicity witness over `R`. -/
  simple : IsSimpleModule R carrier

attribute [scoped instance] SimpleCarrier.addCommGroup SimpleCarrier.module

/-- `R`-linear isomorphism setoid on `IndecProjCarrier R`. -/
def indecProjSetoid (R : Type u) [Ring R] : Setoid (IndecProjCarrier R) where
  r P₁ P₂ := Nonempty (P₁.carrier ≃ₗ[R] P₂.carrier)
  iseqv :=
    { refl := fun P ↦ ⟨LinearEquiv.refl R P.carrier⟩
      symm := fun h ↦ h.map LinearEquiv.symm
      trans := fun ⟨e₁₂⟩ ⟨e₂₃⟩ ↦ ⟨e₁₂.trans e₂₃⟩ }

/-- `R`-linear isomorphism setoid on `SimpleCarrier R`. -/
def simpleSetoid (R : Type u) [Ring R] : Setoid (SimpleCarrier R) where
  r S₁ S₂ := Nonempty (S₁.carrier ≃ₗ[R] S₂.carrier)
  iseqv :=
    { refl := fun S ↦ ⟨LinearEquiv.refl R S.carrier⟩
      symm := fun h ↦ h.map LinearEquiv.symm
      trans := fun ⟨e₁₂⟩ ⟨e₂₃⟩ ↦ ⟨e₁₂.trans e₂₃⟩ }

/-- Isomorphism classes of indecomposable projective left `R`-modules in `Type u`. -/
def IndecProjIsoClass (R : Type u) [Ring R] : Type (u + 1) :=
  Quotient (indecProjSetoid R)

/-- Isomorphism classes of simple left `R`-modules in `Type u`. -/
def SimpleIsoClass (R : Type u) [Ring R] : Type (u + 1) :=
  Quotient (simpleSetoid R)

/-- Chosen maximal submodule of an indecomposable projective carrier `P`. -/
noncomputable def IndecProjCarrier.maxSubmodule {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    (P : IndecProjCarrier R) : Submodule R P.carrier :=
  have _ : Module.Projective R P.carrier := P.projective
  have _ : Nontrivial P.carrier := (isIndecomposableModule_def_paper.mp P.indecomposable).1
  (Ring.IsLeftPerfect.exists_coatom_of_projective (R := R) P.carrier).choose

/-- Maximality (`IsCoatom`) of the chosen maximal submodule `P.maxSubmodule`. -/
theorem IndecProjCarrier.isCoatom_maxSubmodule {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    (P : IndecProjCarrier R) : IsCoatom P.maxSubmodule :=
  have _ : Module.Projective R P.carrier := P.projective
  have _ : Nontrivial P.carrier := (isIndecomposableModule_def_paper.mp P.indecomposable).1
  (Ring.IsLeftPerfect.exists_coatom_of_projective (R := R) P.carrier).choose_spec

/-- Send an indecomposable projective carrier `P` to the simple quotient `P ⧸ m` for its chosen
maximal submodule `m`. -/
noncomputable def indecProjToSimpleCarrier {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    (P : IndecProjCarrier R) : SimpleCarrier R where
  carrier := P.carrier ⧸ P.maxSubmodule
  simple := isSimpleModule_iff_isCoatom.mpr P.isCoatom_maxSubmodule

/-- Send a simple carrier `S` to its projective cover `projCoverObj R S`. -/
noncomputable def simpleToIndecProjCarrier {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    (S : SimpleCarrier R) : IndecProjCarrier R where
  carrier := projCoverObj R S.carrier
  projective := instProjectiveProjCoverObj
  indecomposable :=
    have _ : IsSimpleModule R S.carrier := S.simple
    have _ : Nontrivial S.carrier := IsSimpleModule.nontrivial R S.carrier
    (corollary_3_2 (R := R) (M := S.carrier)).mp isHollow_of_isSimpleModule

/-- Canonical bijection (`Equiv`) between the isomorphism classes of indecomposable projective
left `R`-modules and the isomorphism classes of simple left `R`-modules over a left perfect ring
`R`, sending `[P]` to `[P ⧸ m]` for a maximal submodule `m` of `P` and `[S]` to
`[projCoverObj R S]`. -/
noncomputable def indecProjEquivSimple {R : Type u} [Ring R] [Ring.IsLeftPerfect R] :
    IndecProjIsoClass R ≃ SimpleIsoClass R where
  toFun := Quotient.lift (fun P ↦ Quotient.mk (simpleSetoid R) (indecProjToSimpleCarrier P))
    fun P₁ P₂ ⟨e⟩ ↦ Quotient.sound <| by
      have _ : Module.Projective R P₁.carrier := P₁.projective
      have _ : Nontrivial P₁.carrier := (isIndecomposableModule_def_paper.mp P₁.indecomposable).1
      have _ : Module.Projective R P₂.carrier := P₂.projective
      have _ : Nontrivial P₂.carrier := (isIndecomposableModule_def_paper.mp P₂.indecomposable).1
      have hhol₂ : Module.IsHollow R P₂.carrier :=
        ((lemma_3_1 (R := R) (P := P₂.carrier)).out 1 3).mp P₂.indecomposable
      have hm₁_map : IsCoatom (Submodule.map e.toLinearMap P₁.maxSubmodule) := by
        have _ : IsSimpleModule R (P₁.carrier ⧸ P₁.maxSubmodule) :=
          isSimpleModule_iff_isCoatom.mpr P₁.isCoatom_maxSubmodule
        have hsimp : IsSimpleModule R (P₂.carrier ⧸ Submodule.map e.toLinearMap P₁.maxSubmodule) :=
          IsSimpleModule.congr ((Submodule.Quotient.equiv P₁.maxSubmodule
            (Submodule.map e.toLinearMap P₁.maxSubmodule) e rfl).symm)
        exact isSimpleModule_iff_isCoatom.mp hsimp
      have hm_eq : Submodule.map e.toLinearMap P₁.maxSubmodule = P₂.maxSubmodule :=
        isCoatom_unique_of_isHollow hhol₂ hm₁_map P₂.isCoatom_maxSubmodule
      exact ⟨Submodule.Quotient.equiv P₁.maxSubmodule P₂.maxSubmodule e hm_eq⟩
  invFun := Quotient.lift (fun S ↦ Quotient.mk (indecProjSetoid R) (simpleToIndecProjCarrier S))
    fun S₁ S₂ h₁₂ ↦ Quotient.sound <| by
      have _ : IsSimpleModule R S₁.carrier := S₁.simple
      have _ : IsSimpleModule R S₂.carrier := S₂.simple
      exact (nonempty_linearEquiv_projCoverObj_iff_of_isSimpleModule
        S₁.carrier S₂.carrier).mpr h₁₂
  left_inv := Quotient.ind fun P ↦ Quotient.sound <| by
    have _ : Module.Projective R P.carrier := P.projective
    have _ : Nontrivial P.carrier := (isIndecomposableModule_def_paper.mp P.indecomposable).1
    have h12 := (lemma_3_1 (R := R) (P := P.carrier)).out 1 2
    obtain ⟨e, _⟩ := h12.mp P.indecomposable P.maxSubmodule P.isCoatom_maxSubmodule.1
    exact ⟨e.symm⟩
  right_inv := Quotient.ind fun S ↦ Quotient.sound <| by
    have _ : IsSimpleModule R S.carrier := S.simple
    have _ : Nontrivial S.carrier := IsSimpleModule.nontrivial R S.carrier
    have _ : Nontrivial (projCoverObj R S.carrier) := nontrivial_projCoverObj
    let Q := simpleToIndecProjCarrier S
    have hhol : Module.IsHollow R (projCoverObj R S.carrier) :=
      ((lemma_3_1 (R := R) (P := projCoverObj R S.carrier)).out 1 3).mp Q.indecomposable
    have hker : IsCoatom (LinearMap.ker (projCoverMap R S.carrier)) :=
      isCoatom_ker_of_surjective_of_isSimpleModule projCoverMap_surjective
    have hm_eq : Q.maxSubmodule = LinearMap.ker (projCoverMap R S.carrier) :=
      isCoatom_unique_of_isHollow hhol Q.isCoatom_maxSubmodule hker
    have equot : (projCoverObj R S.carrier ⧸ LinearMap.ker (projCoverMap R S.carrier)) ≃ₗ[R]
        S.carrier :=
      (projCoverMap R S.carrier).quotKerEquivOfSurjective projCoverMap_surjective
    change Nonempty ((Q.carrier ⧸ Q.maxSubmodule) ≃ₗ[R] S.carrier)
    dsimp only [Q, simpleToIndecProjCarrier] at hm_eq ⊢
    exact ⟨(Submodule.quotEquivOfEq _ _ hm_eq).trans equot⟩

/-- Over a left perfect ring `R`, there exists a canonical bijection between `IndecProjIsoClass R`
and `SimpleIsoClass R` sending the class of each indecomposable projective left `R`-module `P` to
that of its simple maximal quotient `P ⧸ P.maxSubmodule` and sending the class of each simple left
`R`-module `S` to that of its projective cover `projCoverObj R S`. -/
theorem theorem_3_8_bijection {R : Type u} [Ring R] [Ring.IsLeftPerfect R] :
    ∃ e : IndecProjIsoClass R ≃ SimpleIsoClass R,
      (∀ P : IndecProjCarrier R,
        e (Quotient.mk (indecProjSetoid R) P) =
          Quotient.mk (simpleSetoid R) (indecProjToSimpleCarrier P)) ∧
      (∀ S : SimpleCarrier R,
        e.symm (Quotient.mk (simpleSetoid R) S) =
          Quotient.mk (indecProjSetoid R) (simpleToIndecProjCarrier S)) :=
  ⟨indecProjEquivSimple, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Over a left perfect ring `R`, isomorphism classes of indecomposable projective left
`R`-modules correspond bijectively to isomorphism classes of simple left `R`-modules: every
simple left `R`-module is a quotient of an indecomposable projective left `R`-module unique up to
`R`-linear isomorphism, and every indecomposable projective left `R`-module has a unique maximal
submodule whose quotient is simple. -/
theorem theorem_1_2 {R : Type u} [Ring R] [Ring.IsLeftPerfect R] :
    Nonempty (IndecProjIsoClass R ≃ SimpleIsoClass R) ∧
      (∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
        (∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
          Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ∧
            ∃ q : P →ₗ[R] S, Function.Surjective q) ∧
        (∀ (P₁ P₂ : Type u) [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
          [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂],
          TauCeti.IsIndecomposableModule R P₁ → TauCeti.IsIndecomposableModule R P₂ →
          (∃ q₁ : P₁ →ₗ[R] S, Function.Surjective q₁) →
          (∃ q₂ : P₂ →ₗ[R] S, Function.Surjective q₂) →
          Nonempty (P₁ ≃ₗ[R] P₂))) ∧
      (∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
        TauCeti.IsIndecomposableModule R P →
        (∃ N : Submodule R P, IsCoatom N ∧ IsSimpleModule R (P ⧸ N)) ∧
        (∀ N₁ N₂ : Submodule R P, IsCoatom N₁ → IsCoatom N₂ →
          N₁ = N₂ ∧ Nonempty ((P ⧸ N₁) ≃ₗ[R] (P ⧸ N₂)))) := by
  refine ⟨⟨indecProjEquivSimple⟩, fun S _ _ _ ↦ ⟨?_, ?_⟩, fun P _ _ _ hP ↦ ⟨?_, ?_⟩⟩
  · have _ : Nontrivial S := IsSimpleModule.nontrivial R S
    exact ⟨projCoverObj R S, inferInstance, inferInstance, instProjectiveProjCoverObj,
      (corollary_3_2 (R := R) (M := S)).mp isHollow_of_isSimpleModule,
      projCoverMap R S, projCoverMap_surjective⟩
  · intro P₁ P₂ _ _ _ _ _ _ hP₁ hP₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    have _ : Nontrivial P₁ := (isIndecomposableModule_def_paper.mp hP₁).1
    have _ : Nontrivial P₂ := (isIndecomposableModule_def_paper.mp hP₂).1
    have hk₁ : IsCoatom (LinearMap.ker q₁) := isCoatom_ker_of_surjective_of_isSimpleModule hq₁
    have hk₂ : IsCoatom (LinearMap.ker q₂) := isCoatom_ker_of_surjective_of_isSimpleModule hq₂
    have _ : IsSimpleModule R (P₁ ⧸ LinearMap.ker q₁) := isSimpleModule_iff_isCoatom.mpr hk₁
    have _ : IsSimpleModule R (P₂ ⧸ LinearMap.ker q₂) := isSimpleModule_iff_isCoatom.mpr hk₂
    have h12₁ := (lemma_3_1 (R := R) (P := P₁)).out 1 2
    have h12₂ := (lemma_3_1 (R := R) (P := P₂)).out 1 2
    obtain ⟨e₁, _⟩ := h12₁.mp hP₁ (LinearMap.ker q₁) hk₁.1
    obtain ⟨e₂, _⟩ := h12₂.mp hP₂ (LinearMap.ker q₂) hk₂.1
    have eqS : Nonempty ((P₁ ⧸ LinearMap.ker q₁) ≃ₗ[R] (P₂ ⧸ LinearMap.ker q₂)) :=
      ⟨(q₁.quotKerEquivOfSurjective hq₁).trans (q₂.quotKerEquivOfSurjective hq₂).symm⟩
    obtain ⟨eCov⟩ := (nonempty_linearEquiv_projCoverObj_iff_of_isSimpleModule
      (P₁ ⧸ LinearMap.ker q₁) (P₂ ⧸ LinearMap.ker q₂)).mpr eqS
    exact ⟨e₁.trans (eCov.trans e₂.symm)⟩
  · have _ : Nontrivial P := (isIndecomposableModule_def_paper.mp hP).1
    obtain ⟨N, hN⟩ := Ring.IsLeftPerfect.exists_coatom_of_projective (R := R) P
    exact ⟨N, hN, isSimpleModule_iff_isCoatom.mpr hN⟩
  · intro N₁ N₂ hN₁ hN₂
    have _ : Nontrivial P := (isIndecomposableModule_def_paper.mp hP).1
    have hhol : Module.IsHollow R P := ((lemma_3_1 (R := R) (P := P)).out 1 3).mp hP
    have hN : N₁ = N₂ := isCoatom_unique_of_isHollow hhol hN₁ hN₂
    exact ⟨hN, ⟨Submodule.quotEquivOfEq N₁ N₂ hN⟩⟩

end Section3Main

end Papers.arxiv_2011_08086
