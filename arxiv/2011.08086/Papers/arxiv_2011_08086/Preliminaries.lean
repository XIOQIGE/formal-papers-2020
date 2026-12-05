module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Faridian, "A Note on Projective
   Modules", arXiv:2011.08086 (v1), https://arxiv.org/abs/2011.08086v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Module.ClassCover
public import PaperLib.Algebra.Module.LeftPerfect
public import PaperLib.RingTheory.Artinian.Semiartinian.Basic

/-!
# Preliminaries on Projective Covers, Class Covers, and Perfect Rings

Formalization of Section 2 of Hossein Faridian, *A Note on Projective Modules*
(`main.tex`, `arXiv:2011.08086v1`), grounded directly in canonical
types from `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Superfluous submodules, projective covers, and left perfect rings**: restatements of
   `TauCeti.IsSuperfluous`, `TauCeti.IsProjectiveCover`, and `Ring.IsLeftPerfect` matching the
   source conventions.
2. **Enochs–Jenda class covers and projective-cover characterization**: `LinearMap.IsCover`, its
   unpacked lifting-and-automorphism characterization `isClassCover_def_paper`, and
   `lemma_2_3` identifying projective covers with covers for the class of projective modules.
3. **Indecomposable and hollow (sum-irreducible) modules, and Bass's Theorem P**: characterizations
   of `TauCeti.IsIndecomposableModule` and `Module.IsHollow`, left T-nilpotence
   (`Ideal.IsLeftTNilpotent`), and `lemma_2_5`.
4. **Canonical chosen projective cover $P_R(M)$ and $\pi_M : P_R(M) \to M$**: for any left
   perfect ring `R : Type u` and left `R`-module `M : Type v`, `projCoverObj R M` and
   `projCoverMap R M` package a canonical projective cover together with its `AddCommGroup`,
   `Module`, and `Module.Projective` instances, surjectivity, superfluous kernel, nontriviality,
   and uniqueness up to `R`-linear equivalence.

## Main declarations

- `Papers.arxiv_2011_08086.isSuperfluous_iff_add_eq_top`,
  `Papers.arxiv_2011_08086.isProjectiveCover_def_paper`,
  `Papers.arxiv_2011_08086.isLeftPerfect_def_paper`
- `Papers.arxiv_2011_08086.isClassCover_def_paper`,
  `Papers.arxiv_2011_08086.lemma_2_3`
- `Papers.arxiv_2011_08086.isIndecomposableModule_def_paper`,
  `Papers.arxiv_2011_08086.isSumIrreducible_def_paper`,
  `Papers.arxiv_2011_08086.hasDCCPrincipalRightIdeals_iff_stabilizes`,
  `Papers.arxiv_2011_08086.isLeftTNilpotent_iff_paper`,
  `Papers.arxiv_2011_08086.lemma_2_5`
- `Papers.arxiv_2011_08086.projCoverObj`,
  `Papers.arxiv_2011_08086.instAddCommGroupProjCoverObj`,
  `Papers.arxiv_2011_08086.instModuleProjCoverObj`,
  `Papers.arxiv_2011_08086.instProjectiveProjCoverObj`,
  `Papers.arxiv_2011_08086.projCoverMap`,
  `Papers.arxiv_2011_08086.isProjectiveCover_projCoverMap`,
  `Papers.arxiv_2011_08086.projCoverMap_surjective`,
  `Papers.arxiv_2011_08086.isSuperfluous_ker_projCoverMap`,
  `Papers.arxiv_2011_08086.nontrivial_projCoverObj`,
  `Papers.arxiv_2011_08086.exists_linearEquiv_of_isProjectiveCover`,
  `Papers.arxiv_2011_08086.exists_linearEquiv_projCoverObj_of_isProjectiveCover`,
  `Papers.arxiv_2011_08086.isProjectiveCover_iff_exists_linearEquiv_projCoverMap`

## Source correspondence

Informal source `main.tex` (`arXiv:2011.08086v1`), Section 2
(lines 208–304):
- Definition 2.1 (lines 212–221): `isSuperfluous_iff_add_eq_top`,
  `isProjectiveCover_def_paper`, `isLeftPerfect_def_paper`.
- Definition 2.2 (lines 225–250): `LinearMap.IsCover`, `isClassCover_def_paper`.
- Lemma 2.3 (lines 254–265): `lemma_2_3`.
- Chosen projective cover $P_R(M)$ and $\pi_M$ (lines 267–279):
  `exists_linearEquiv_of_isProjectiveCover`, `projCoverObj`, `instAddCommGroupProjCoverObj`,
  `instModuleProjCoverObj`, `instProjectiveProjCoverObj`, `projCoverMap`,
  `isProjectiveCover_projCoverMap`, `projCoverMap_surjective`,
  `isSuperfluous_ker_projCoverMap`, `nontrivial_projCoverObj`,
  `exists_linearEquiv_projCoverObj_of_isProjectiveCover`,
  `isProjectiveCover_iff_exists_linearEquiv_projCoverMap`.
- Definition 2.4 (lines 280–288): `isIndecomposableModule_def_paper`,
  `isSumIrreducible_def_paper` (on `Module.IsHollow`).
- Lemma 2.5 and left $T$-nilpotence recall (lines 292–303):
  `hasDCCPrincipalRightIdeals_iff_stabilizes`, `isLeftTNilpotent_iff_paper`, `lemma_2_5`.
-/

@[expose] public section

namespace Papers.arxiv_2011_08086

open PaperLib

/-! ### 1. Superfluous submodules, projective covers, and left perfect rings -/

section SuperfluousAndCover

variable {R : Type*} {M : Type*} {P : Type*}

/-- A submodule `N` of a left module `M` over a semiring `R` is superfluous if and only if
`N ⊔ L = ⊤` implies `L = ⊤` for every submodule `L` of `M`. -/
theorem isSuperfluous_iff_add_eq_top [Semiring R] [AddCommMonoid M] [Module R M]
    {N : Submodule R M} :
    TauCeti.IsSuperfluous N ↔ ∀ L : Submodule R M, N ⊔ L = ⊤ → L = ⊤ :=
  TauCeti.isSuperfluous_iff

/-- A linear map `π : P →ₗ[R] M` between left modules over a semiring `R` is a projective cover
if and only if `P` is projective, `π` is surjective, and `LinearMap.ker π` is superfluous. -/
theorem isProjectiveCover_def_paper [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid P] [Module R P] {π : P →ₗ[R] M} :
    TauCeti.IsProjectiveCover π ↔
      Module.Projective R P ∧ Function.Surjective π ∧ TauCeti.IsSuperfluous (LinearMap.ker π) :=
  ⟨fun h ↦ ⟨h.projective, h.surjective, h.isSuperfluous_ker⟩,
    fun ⟨hp, hs, hk⟩ ↦ ⟨hp, hs, hk⟩⟩

end SuperfluousAndCover

section LeftPerfectDef

universe u

/-- A ring `R` is left perfect if and only if every left `R`-module in the universe of `R` admits
a projective cover in that universe. -/
theorem isLeftPerfect_def_paper {R : Type u} [Ring R] :
    Ring.IsLeftPerfect R ↔ ∀ (M : Type u) [AddCommGroup M] [Module R M],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (π : P →ₗ[R] M),
        TauCeti.IsProjectiveCover π :=
  Ring.isLeftPerfect_iff

end LeftPerfectDef

/-! ### 2. Enochs–Jenda class covers and projective-cover characterization -/

section ClassCover

universe u

/-- For left modules `A, M` over a ring `R` in the same universe as `R` and a class `𝒜` of
left `R`-modules, an `R`-linear map `φ : A →ₗ[R] M` is an `𝒜`-cover if and only if `𝒜 A` holds,
every `R`-linear map from any `B` in `𝒜` into `M` factors through `φ`, and every `R`-linear
endomorphism of `A` commuting with `φ` is an `R`-linear automorphism. -/
theorem isClassCover_def_paper {R M A : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] {𝒜 : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {φ : A →ₗ[R] M} :
    φ.IsCover 𝒜 ↔
      𝒜 A ∧
        (∀ ⦃B : Type u⦄ [AddCommGroup B] [Module R B], 𝒜 B →
          ∀ ψ : B →ₗ[R] M, ∃ f : B →ₗ[R] A, φ ∘ₗ f = ψ) ∧
        (∀ f : A →ₗ[R] A, φ ∘ₗ f = φ → ∃ e : A ≃ₗ[R] A, e.toLinearMap = f) := by
  rw [LinearMap.isCover_iff, LinearMap.isPrecover_iff, LinearMap.hasClassRelProjectivity_iff,
    LinearMap.isRightMinimal_iff]
  refine ⟨fun ⟨⟨hA, hrel⟩, hmin⟩ ↦ ⟨hA, fun B _ _ hB ψ ↦ ?_, fun f hf ↦ ?_⟩,
    fun ⟨hA, hrel, hmin⟩ ↦ ⟨⟨hA, fun B _ _ hB ↦ ?_⟩, fun f hf ↦ ?_⟩⟩
  · exact (LinearMap.isRelProjective_iff φ B).mp (hrel hB) ψ
  · exact ⟨LinearEquiv.ofBijective f (hmin f hf), rfl⟩
  · exact (LinearMap.isRelProjective_iff φ B).mpr (hrel hB)
  · obtain ⟨e, rfl⟩ := hmin f hf
    exact e.bijective

/-- For left modules `M, P` over a ring `R` in the same universe as `R` with `P` projective, an
`R`-linear map `π : P →ₗ[R] M` is a projective cover if and only if it is a cover with respect to
the class of projective left `R`-modules. -/
theorem lemma_2_3 {R M P : Type u} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [Module.Projective R P] {π : P →ₗ[R] M} :
    TauCeti.IsProjectiveCover π ↔ π.IsCover (fun C _ _ ↦ Module.Projective R C) :=
  TauCeti.isProjectiveCover_iff_isCover

end ClassCover

/-! ### 3. Indecomposable modules, hollow (sum-irreducible) modules, and Bass's Theorem P -/

section IndecomposableAndHollow

variable {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Over a semiring `R`, a left `R`-module `M` is indecomposable if and only if `M` is nontrivial
and every complementary pair of submodules `N₁, N₂` has `N₁ = ⊥` or `N₂ = ⊥`. -/
theorem isIndecomposableModule_def_paper :
    TauCeti.IsIndecomposableModule R M ↔
      Nontrivial M ∧ ∀ N₁ N₂ : Submodule R M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥ :=
  TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl

/-- Over a semiring `R`, a left `R`-module `M` is hollow (sum-irreducible) if and only if
`N₁ ⊔ N₂ = ⊤` implies `N₁ = ⊤` or `N₂ = ⊤` for all submodules `N₁, N₂` of `M`. -/
theorem isSumIrreducible_def_paper :
    Module.IsHollow R M ↔ ∀ N₁ N₂ : Submodule R M, N₁ ⊔ N₂ = ⊤ → N₁ = ⊤ ∨ N₂ = ⊤ :=
  Module.isHollow_iff

end IndecomposableAndHollow

section BassTheoremP

universe u

private lemma span_op_le_span_op_iff {R : Type*} [Ring R] {a b : R} :
    Ideal.span ({MulOpposite.op b} : Set Rᵐᵒᵖ) ≤
      Ideal.span ({MulOpposite.op a} : Set Rᵐᵒᵖ) ↔ ∃ c : R, b = a * c := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨MulOpposite.unop r, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨MulOpposite.op c, ?_⟩⟩
  · have hmul : MulOpposite.op (a * MulOpposite.unop r) = MulOpposite.op b := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
      exact hr
    exact (congrArg MulOpposite.unop hmul).symm
  · change MulOpposite.op c * MulOpposite.op a = MulOpposite.op b
    rw [← MulOpposite.op_mul, hc]

/-- `Ring.HasDCCPrincipalRightIdeals R` holds if and only if every antitone chain
`I : ℕ → Ideal Rᵐᵒᵖ` of principal right ideals of `R` stabilizes (`∃ N, ∀ m ≥ N, I m = I N`). -/
theorem hasDCCPrincipalRightIdeals_iff_stabilizes {R : Type u} [Ring R] :
    Ring.HasDCCPrincipalRightIdeals R ↔
      ∀ (I : ℕ → Ideal Rᵐᵒᵖ), Antitone I →
        (∀ n, ∃ a : R, I n = Ideal.span {MulOpposite.op a}) →
        ∃ N : ℕ, ∀ m ≥ N, I m = I N := by
  rw [Ring.hasDCCPrincipalRightIdeals_iff]
  refine ⟨fun hdcc I hant hprin ↦ ?_, fun hstab a ha ↦ ?_⟩
  · classical
    by_contra hnostab
    push Not at hnostab
    choose a ha using hprin
    choose step hstep_ge hstep_ne using hnostab
    let idx : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ m ↦ step m) k
    have hidx_le (k : ℕ) : idx k ≤ idx (k + 1) := hstep_ge (idx k)
    have hdesc (k : ℕ) : ∃ c : R, a (idx (k + 1)) = a (idx k) * c := by
      have hle : I (idx (k + 1)) ≤ I (idx k) := hant (hidx_le k)
      rw [ha (idx (k + 1)), ha (idx k)] at hle
      exact span_op_le_span_op_iff.mp hle
    obtain ⟨K, d, hd⟩ := hdcc (fun k ↦ a (idx k)) hdesc
    have hle_rev : I (idx K) ≤ I (idx (K + 1)) := by
      rw [ha (idx K), ha (idx (K + 1))]
      exact span_op_le_span_op_iff.mpr ⟨d, hd⟩
    exact hstep_ne (idx K) (le_antisymm (hant (hidx_le K)) hle_rev)
  · let I : ℕ → Ideal Rᵐᵒᵖ := fun n ↦ Ideal.span {MulOpposite.op (a n)}
    have hant : Antitone I := antitone_nat_of_succ_le fun n ↦
      span_op_le_span_op_iff.mpr (ha n)
    obtain ⟨N, hN⟩ := hstab I hant (fun n ↦ ⟨a n, rfl⟩)
    have heq : I (N + 1) = I N := hN (N + 1) (Nat.le_succ N)
    exact ⟨N, span_op_le_span_op_iff.mp heq.symm.le⟩

/-- A left ideal `I` of a ring `R` is left $T$-nilpotent if and only if every sequence
`a : ℕ → R` in `I` has a positive prefix length `n ≥ 1` with `Ideal.leftSeqProd a n = 0`. -/
theorem isLeftTNilpotent_iff_paper {R : Type*} [Ring R] {I : Ideal R} :
    I.IsLeftTNilpotent ↔
      ∀ a : ℕ → R, (∀ i, a i ∈ I) → ∃ n ≥ 1, Ideal.leftSeqProd a n = 0 := by
  rw [Ideal.isLeftTNilpotent_iff]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h a ha
    rcases n with _ | n
    · refine ⟨1, le_rfl, ?_⟩
      rw [Ideal.leftSeqProd_succ, Ideal.leftSeqProd_zero, one_mul]
      have h10 : (1 : R) = 0 := by simpa using hn
      calc a 0 = 1 * a 0 := (one_mul _).symm
        _ = 0 * a 0 := by rw [h10]
        _ = 0 := zero_mul _
    · exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hn⟩
  · obtain ⟨n, _, hn⟩ := h a ha
    exact ⟨n, hn⟩

/-- Four-way characterization of left perfect rings (`List.TFAE`): left perfectness, DCC on
principal right ideals, projectivity of all flat left modules in the universe of `R`, and
semisimplicity of `R ⧸ Ring.jacobson R` together with left T-nilpotence of `Ring.jacobson R`. -/
theorem lemma_2_5 (R : Type u) [Ring R] :
    List.TFAE [
      Ring.IsLeftPerfect R,
      Ring.HasDCCPrincipalRightIdeals R,
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsFlat R M → Module.Projective R M,
      IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (Ring.jacobson R).IsLeftTNilpotent] :=
  Ring.isLeftPerfect_ring_tfae R

end BassTheoremP

/-! ### 4. Canonical chosen projective cover $P_R(M)$ and $\pi_M : P_R(M) \to M$ -/

section ChosenProjectiveCover

universe u v

/-- Any two projective covers `π : P →ₗ[R] M` and `π' : P' →ₗ[R] M` are isomorphic over `M` via
an `R`-linear equivalence `e : P' ≃ₗ[R] P` satisfying `π ∘ₗ e.toLinearMap = π'`. -/
theorem exists_linearEquiv_of_isProjectiveCover {R : Type*} {M : Type*} {P : Type*} {P' : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [AddCommGroup P'] [Module R P'] {π : P →ₗ[R] M} {π' : P' →ₗ[R] M}
    (hπ : TauCeti.IsProjectiveCover π) (hπ' : TauCeti.IsProjectiveCover π') :
    ∃ e : P' ≃ₗ[R] P, π ∘ₗ e.toLinearMap = π' :=
  hπ'.exists_linearEquiv hπ

/-- Chosen projective-cover module `P_R(M)` of a left module `M` over a left perfect ring `R`. -/
noncomputable def projCoverObj (R : Type u) [Ring R] [Ring.IsLeftPerfect R]
    (M : Type v) [AddCommGroup M] [Module R M] : Type (max u v) :=
  (Ring.IsLeftPerfect.exists_isProjectiveCover_univ (R := R) M).choose

/-- Canonical `AddCommGroup` structure on the chosen projective cover `projCoverObj R M`. -/
noncomputable instance instAddCommGroupProjCoverObj {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    {M : Type v} [AddCommGroup M] [Module R M] :
    AddCommGroup (projCoverObj R M) :=
  (Ring.IsLeftPerfect.exists_isProjectiveCover_univ (R := R) M).choose_spec.choose

/-- Canonical `R`-module structure on the chosen projective cover `projCoverObj R M`. -/
noncomputable instance instModuleProjCoverObj {R : Type u} [Ring R] [Ring.IsLeftPerfect R]
    {M : Type v} [AddCommGroup M] [Module R M] :
    Module R (projCoverObj R M) :=
  (Ring.IsLeftPerfect.exists_isProjectiveCover_univ (R := R) M).choose_spec.choose_spec.choose

/-- Chosen projective-cover epimorphism `π_M : projCoverObj R M →ₗ[R] M` over a left perfect
ring `R`. -/
noncomputable def projCoverMap (R : Type u) [Ring R] [Ring.IsLeftPerfect R]
    (M : Type v) [AddCommGroup M] [Module R M] : projCoverObj R M →ₗ[R] M :=
  (Ring.IsLeftPerfect.exists_isProjectiveCover_univ
    (R := R) M).choose_spec.choose_spec.choose_spec.choose

variable {R : Type u} [Ring R] [Ring.IsLeftPerfect R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The canonical map `projCoverMap R M : projCoverObj R M →ₗ[R] M` is a projective cover of
`M`. -/
theorem isProjectiveCover_projCoverMap : TauCeti.IsProjectiveCover (projCoverMap R M) :=
  (Ring.IsLeftPerfect.exists_isProjectiveCover_univ
    (R := R) M).choose_spec.choose_spec.choose_spec.choose_spec

/-- Canonical `Module.Projective` instance on the chosen projective cover
`projCoverObj R M`. -/
noncomputable instance instProjectiveProjCoverObj :
    Module.Projective R (projCoverObj R M) :=
  isProjectiveCover_projCoverMap.projective

/-- The canonical projective cover map `projCoverMap R M` is surjective. -/
theorem projCoverMap_surjective : Function.Surjective (projCoverMap R M) :=
  isProjectiveCover_projCoverMap.surjective

/-- The kernel of the canonical projective cover map `projCoverMap R M` is superfluous in
`projCoverObj R M`. -/
theorem isSuperfluous_ker_projCoverMap :
    TauCeti.IsSuperfluous (LinearMap.ker (projCoverMap R M)) :=
  isProjectiveCover_projCoverMap.isSuperfluous_ker

/-- The chosen projective cover `projCoverObj R M` of a nontrivial module `M` is nontrivial. -/
theorem nontrivial_projCoverObj [Nontrivial M] : Nontrivial (projCoverObj R M) :=
  (projCoverMap_surjective (R := R) (M := M)).nontrivial

/-- Any projective cover `π : P →ₗ[R] M` is isomorphic over `M` to the canonical projective cover
`projCoverMap R M : projCoverObj R M →ₗ[R] M`. -/
theorem exists_linearEquiv_projCoverObj_of_isProjectiveCover {P : Type*} [AddCommGroup P]
    [Module R P] {π : P →ₗ[R] M} (hπ : TauCeti.IsProjectiveCover π) :
    ∃ e : P ≃ₗ[R] projCoverObj R M, projCoverMap R M ∘ₗ e.toLinearMap = π :=
  hπ.exists_linearEquiv isProjectiveCover_projCoverMap

/-- An `R`-linear map `π : P →ₗ[R] M` is a projective cover of `M` if and only if it is
intertwined with the canonical projective cover `projCoverMap R M` by an `R`-linear equivalence
`P ≃ₗ[R] projCoverObj R M`. -/
theorem isProjectiveCover_iff_exists_linearEquiv_projCoverMap {P : Type*} [AddCommGroup P]
    [Module R P] (π : P →ₗ[R] M) :
    TauCeti.IsProjectiveCover π ↔
      ∃ e : P ≃ₗ[R] projCoverObj R M, projCoverMap R M ∘ₗ e.toLinearMap = π := by
  refine ⟨exists_linearEquiv_projCoverObj_of_isProjectiveCover, fun ⟨e, he⟩ ↦ ?_⟩
  rw [← he]
  exact isProjectiveCover_projCoverMap.of_semilinearEquiv e.symm (LinearEquiv.refl R M)
    (fun p ↦ by simp)

end ChosenProjectiveCover

end Papers.arxiv_2011_08086
