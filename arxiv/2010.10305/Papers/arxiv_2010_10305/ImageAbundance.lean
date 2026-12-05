module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Abundance of Matrices
   In Gaussian Integers", arXiv:2010.10305 (v1), https://arxiv.org/abs/2010.10305v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2010_10305.Defs

import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2010_10305.StoneCechKernel

/-!
# Abundance of Matrix Images Inside the Image Subgroup of Gaussian Integers

This module formalizes the largeness of `I ∩ C^u` inside the Gaussian integer image subgroup
`I = {A z : z ∈ ℤ[i]^v} ∩ ℤ[i]^u` of a matrix `A` over `ℚ[i]` under standard Lean axioms for
Aninda Chakraborty's *"Abundance of Matrices In Gaussian Integers"* (`arXiv:2010.10305v1`).

## Main declarations

1. **Image subgroup and cube trace carriers**: `gaussianImageSubgroup A` as an additive subgroup
   of `Fin u → GaussianInt` closed under `GaussianInt`-scalar multiplication
   (`smul_mem_gaussianImageSubgroup`), and `imageCubeSubset A C` representing `I ∩ C^u` in `I`.
2. **Dual largeness preservation inside `I`**: unconditional preservation of `IP*`
   (`imageCubeSubset_isIPStar`) and `Δ*` (`imageCubeSubset_isSemigroupDeltaStar`, proved via
   infinite Ramsey's theorem), additive syndeticity and piecewise syndeticity of nonzero
   coordinate projections (`isAddSyndeticSet_coord_image_of_exists_ne_zero`,
   `isAddPiecewiseSyndeticSet_coord_image_of_exists_ne_zero`), sharp coordinate-nonvanishing
   preservation of `PS*` and `central*` (`imageCubeSubset_isPSStar`,
   `imageCubeSubset_isCentralStar`, and single-vector corollaries), and the `1 × 1` zero-matrix
   counterexample (`errata_theorem_1_5_psStar_centralStar_zero_matrix`).
3. **Primal largeness preservation when `(1, …, 1) ∈ I`**: preservation of additive thickness
   (`imageCubeSubset_isAddThickSet`), additive piecewise syndeticity
   (`imageCubeSubset_isAddPiecewiseSyndeticSet`), and additive centrality
   (`imageCubeSubset_isAddCentralSet`) via diagonal homomorphism lifting to `K(βI)`.
4. **Non-degenerate intended-domain witnesses**: concrete instantiations on the `3 × 2` arithmetic
   progression matrix over `ℚ[i]` with proper large subsets `C ≠ Set.univ`.

## Source correspondence

- `main.tex` (`arXiv:2010.10305v1`):
  - Theorem 2.6 (, `main.tex:341-378`):
    `gaussianImageSubgroup`, `smul_mem_gaussianImageSubgroup`, `imageCubeSubset`,
    `imageCubeSubset_isIPStar`, `imageCubeSubset_isSemigroupDeltaStar`,
    `isAddSyndeticSet_coord_image_of_exists_ne_zero`,
    `isAddPiecewiseSyndeticSet_coord_image_of_exists_ne_zero`,
    `imageCubeSubset_isPSStar`, `imageCubeSubset_isCentralStar`,
    `imageCubeSubset_isPSStar_of_exists_forall_ne_zero`,
    `imageCubeSubset_isCentralStar_of_exists_forall_ne_zero` (a);
    `imageCubeSubset_isAddThickSet`, `imageCubeSubset_isAddPiecewiseSyndeticSet`,
    `imageCubeSubset_isAddCentralSet` (b).

## Formalization Notes

- In Theorem 2.6(a) (`(a)`, `main.tex:346-350, 362-366`), the statement assumes
  only $I \neq \emptyset$ for `PS*` and `central*`, arguing that for each coordinate $i$,
  $\pi_i[I]$ is piecewise syndetic in $\mathbb{Z}[i]$ because $z \in \pi_i[I]$ implies
  $z \mathbb{Z}[i] \subseteq \pi_i[I]$. Because $0 \in \mathbb{Z}[i]$, $\vec{0} \in I$ always
  holds (so $I \neq \emptyset$ is automatic even when $A = 0$), while $0 \cdot \mathbb{Z}[i] =
  \{0\}$ is not piecewise syndetic in $\mathbb{Z}[i]$. For $u = v = 1$, $A = (0)$, and
  $C = \mathbb{Z}[i] \setminus \{0\}$, $I = \{0\} \neq \emptyset$ and $C$ is both `PS*` and
  `central*` in $\mathbb{Z}[i]$, yet $I \cap C^1 = \emptyset$ is neither `PS*` nor `central*` in
  $I$ (`errata_theorem_1_5_psStar_centralStar_zero_matrix`). The sharp hypothesis under which each
  projection $\pi_i[I]$ is syndetic (hence piecewise syndetic) in $\mathbb{Z}[i]$ is
  $\forall i,\, \exists y \in I,\, y_i \neq 0$ (`imageCubeSubset_isPSStar`,
  `imageCubeSubset_isCentralStar`).
-/

public section

namespace Papers.arxiv_2010_10305

open Filter Set Topology Matrix
open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Gaussian Integer Image Subgroup and Cube Subset Carriers -/

/-- The additive subgroup `I = {A z : z ∈ ℤ[i]^v} ∩ ℤ[i]^u` of Gaussian integer vectors attained
by `mulVecGaussian A` for a matrix `A` over `FractionRing GaussianInt`. -/
def gaussianImageSubgroup {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) :
    AddSubgroup (Fin u → GaussianInt) where
  carrier := {y : Fin u → GaussianInt | ∃ z : Fin v → GaussianInt,
    mulVecGaussian A z = fun i ↦ algebraMap GaussianInt (FractionRing GaussianInt) (y i)}
  add_mem' := by
    rintro y₁ y₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    refine ⟨z₁ + z₂, ?_⟩
    rw [mulVecGaussian_add, hz₁, hz₂]; ext i; simp [map_add]
  zero_mem' := ⟨0, by ext i; simp⟩
  neg_mem' := by
    rintro y ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [mulVecGaussian_neg, hz]; ext i; simp [map_neg]

/-- Carrier equation for `gaussianImageSubgroup`. -/
theorem gaussianImageSubgroup_def {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) :
    (gaussianImageSubgroup A : Set (Fin u → GaussianInt)) =
      {y : Fin u → GaussianInt | ∃ z : Fin v → GaussianInt,
        mulVecGaussian A z =
          fun i ↦ algebraMap GaussianInt (FractionRing GaussianInt) (y i)} := by rfl

/-- Membership equivalence for `gaussianImageSubgroup`. -/
@[simp, grind =] theorem mem_gaussianImageSubgroup_iff {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {y : Fin u → GaussianInt} :
    y ∈ gaussianImageSubgroup A ↔
      ∃ z : Fin v → GaussianInt, mulVecGaussian A z =
        fun i ↦ algebraMap GaussianInt (FractionRing GaussianInt) (y i) := by rfl

/-- `gaussianImageSubgroup A` is closed under coordinatewise multiplication by any
`c : GaussianInt`. -/
theorem smul_mem_gaussianImageSubgroup {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {y : Fin u → GaussianInt}
    (hy : y ∈ gaussianImageSubgroup A) (c : GaussianInt) :
    (fun i ↦ c * y i) ∈ gaussianImageSubgroup A := by
  obtain ⟨z, hz⟩ := hy
  refine ⟨fun j ↦ c * z j, ?_⟩
  rw [mulVecGaussian_smul]
  ext i
  rw [congrFun hz i, map_mul]

/-- The subset `I ∩ C^u` viewed inside the additive group `gaussianImageSubgroup A`. -/
def imageCubeSubset {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (C : Set GaussianInt) :
    Set (gaussianImageSubgroup A) :=
  {y | ∀ i : Fin u, y.1 i ∈ C}

/-- Definitional formula for `imageCubeSubset`. -/
theorem imageCubeSubset_def {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (C : Set GaussianInt) :
    imageCubeSubset A C = {y : gaussianImageSubgroup A | ∀ i : Fin u, y.1 i ∈ C} := by rfl

/-- Membership equivalence for `imageCubeSubset`. -/
@[simp, grind =] theorem mem_imageCubeSubset_iff {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {C : Set GaussianInt}
    {y : gaussianImageSubgroup A} :
    y ∈ imageCubeSubset A C ↔ ∀ i : Fin u, y.1 i ∈ C := by rfl

/-! ### 2. Dual Largeness Inside `gaussianImageSubgroup` (`IP*`, `Δ*`, `PS*`, `central*`) -/

private local instance instT2SpaceMultiplicativeUltrafilter {X : Type*} [TopologicalSpace X]
    [T2Space X] : T2Space (Multiplicative X) :=
  (Homeomorph.ofAdd (X := X)).symm.isEmbedding.t2Space

private lemma continuous_ultrafilterMap {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
    simpa [Set.preimage] using ultrafilter_isOpen_basic (f ⁻¹' s)

private lemma ultrafilterMap_add {S T : Type*} [Add S] [Add T] (f : S →ₙ+ T)
    (p q : Ultrafilter S) : (p + q).map f = p.map f + q.map f := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p + q), f x ∈ A) ↔ (∀ᶠ y in ↑(p.map f + q.map f), y ∈ A)
  simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map, map_add]

private lemma mem_addMinimalIdeal_iff_ofAdd {S : Type*} [Add S] {x : S} :
    x ∈ AddSemigroup.minimalIdeal S ↔
      Multiplicative.ofAdd x ∈ Semigroup.minimalIdeal (Multiplicative S) := by
  rw [← AddSemigroup.preimage_minimalIdeal_multiplicative]; rfl

private lemma imageCubeSubset_mem_ultrafilter {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {C : Set GaussianInt}
    {p : Ultrafilter (gaussianImageSubgroup A)}
    (hcoord : ∀ i : Fin u, C ∈ p.map (fun y : gaussianImageSubgroup A ↦ y.1 i)) :
    imageCubeSubset A C ∈ p :=
  Filter.mem_of_superset
    ((Filter.biInter_finset_mem Finset.univ).mpr fun i _ ↦ Ultrafilter.mem_map.mp (hcoord i))
    fun _ hy i ↦ Set.mem_iInter₂.mp hy i (Finset.mem_univ i)

/-- If `C` is `IP*` in `GaussianInt`, then `imageCubeSubset A C` is `IP*` in
`gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isIPStar {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) {C : Set GaussianInt}
    (hC : C.IsIPStar) : (imageCubeSubset A C).IsIPStar := by
  rw [isIPStar_iff_forall_idempotent] at hC ⊢
  intro p hp
  refine imageCubeSubset_mem_ultrafilter fun i ↦ hC (p.map fun y ↦ y.1 i) ?_
  let π_i : gaussianImageSubgroup A →ₙ+ GaussianInt := ⟨fun y ↦ y.1 i, fun _ _ ↦ rfl⟩
  change p.map π_i + p.map π_i = p.map π_i
  rw [← ultrafilterMap_add π_i p p, hp]

private lemma exists_strictMono_mem_of_infinite {Y : Set ℕ} (hY : Y.Infinite) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n : ℕ, ψ n ∈ Y := by
  classical
  let step : {m : ℕ // m ∈ Y} → {m : ℕ // m ∈ Y} := fun x ↦
    ⟨Classical.choose (hY.exists_gt x.1), (Classical.choose_spec (hY.exists_gt x.1)).1⟩
  have hlt : ∀ x : {m : ℕ // m ∈ Y}, x.1 < (step x).1 :=
    fun x ↦ (Classical.choose_spec (hY.exists_gt x.1)).2
  let y₀ : {m : ℕ // m ∈ Y} := ⟨Classical.choose hY.nonempty, Classical.choose_spec hY.nonempty⟩
  let seq : ℕ → {m : ℕ // m ∈ Y} := fun n ↦ step^[n] y₀
  refine ⟨fun n ↦ (seq n).1, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ (seq n).2⟩
  simpa only [seq, Function.iterate_succ_apply'] using hlt (seq n)

private lemma exists_strictMono_sub_coord_mem {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {C : Set GaussianInt}
    (hC : IsSemigroupDeltaStar C) (y : ℕ → gaussianImageSubgroup A) :
    ∀ k ≤ u, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : Fin u, i.1 < k → ∀ a b : ℕ, a < b → (y (φ b) - y (φ a)).1 i ∈ C := by
  classical
  intro k
  induction k with
  | zero =>
    exact fun _ ↦ ⟨id, strictMono_id, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin u := ⟨k, hk⟩
    let col : {e : Finset ℕ // e.card = 2} → Fin 2 := fun e ↦
      have hne : e.1.Nonempty := Finset.card_pos.mp (by rw [e.2]; omega)
      if (y (φ (e.1.max' hne)) - y (φ (e.1.min' hne))).1 i₀ ∈ C then 0 else 1
    obtain ⟨Y, j, hY_inf, hY_mono⟩ := Finset.exists_infinite_isUniformMono_univ 2 col
    have hY_unif := Finset.forall_subset_isUniformMono_iff.mp hY_mono
    obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_mem_of_infinite hY_inf
    have hpair_col : ∀ a b : ℕ, a < b →
        (if (y (φ (ψ b)) - y (φ (ψ a))).1 i₀ ∈ C then (0 : Fin 2) else 1) = j := by
      intro a b hab
      have hlt : ψ a < ψ b := hψ_mono hab
      let S : Finset ℕ := {ψ a, ψ b}
      have hcard : S.card = 2 := Finset.card_pair (ne_of_lt hlt)
      have hsub : (S : Set ℕ) ⊆ Y := by
        intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> exact hψ_mem _
      have hne : S.Nonempty := ⟨ψ a, by simp [S]⟩
      have hmin : S.min' hne = ψ a := le_antisymm (Finset.min'_le S (ψ a) (by simp [S]))
        (Finset.le_min' S hne _ fun x hx ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> omega)
      have hmax : S.max' hne = ψ b := le_antisymm
        (Finset.max'_le S hne _ fun x hx ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> omega)
        (Finset.le_max' S (ψ b) (by simp [S]))
      have hcol := hY_unif S hcard (Finset.mem_kSubsets.mpr ⟨hsub, hcard⟩)
      simpa only [col, hmin, hmax] using hcol
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exfalso
        have hdelta_compl : IsSemigroupDeltaSet Cᶜ := by
          rw [isSemigroupDeltaSet_iff_sub_mem]
          refine ⟨fun n ↦ (y (φ (ψ n))).1 i₀, fun a b hab ↦ ?_⟩
          have hc := hpair_col a b hab
          change (y (φ (ψ b)) - y (φ (ψ a))).1 i₀ ∉ C
          intro hmem
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot] at hc
          exact absurd hc (by decide)
        obtain ⟨w, hwC, hwCc⟩ := isSemigroupDeltaStar_iff.mp hC hdelta_compl
        exact hwCc hwC
    refine ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, fun i hi a b hab ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_k | heq_k
    · exact hφ_mem i hlt_k (ψ a) (ψ b) (hψ_mono hab)
    · have hi_eq : i = i₀ := Fin.ext heq_k
      rw [hi_eq]
      have hc := hpair_col a b hab
      rw [hj0] at hc
      by_contra hnot
      dsimp only [Function.comp_apply] at hnot
      rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot] at hc
      exact absurd hc (by decide)

/-- If `C` is `Δ*` in `GaussianInt`, then `imageCubeSubset A C` is `Δ*` in
`gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isSemigroupDeltaStar {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) {C : Set GaussianInt}
    (hC : IsSemigroupDeltaStar C) : IsSemigroupDeltaStar (imageCubeSubset A C) := by
  rw [isSemigroupDeltaStar_iff]
  intro B hB
  obtain ⟨y, hy⟩ := isSemigroupDeltaSet_iff_sub_mem.mp hB
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_sub_coord_mem hC y u le_rfl
  exact ⟨y (φ 1) - y (φ 0), fun i ↦ hφ_mem i i.2 0 1 Nat.zero_lt_one,
    hy (φ 0) (φ 1) (hφ_mono Nat.zero_lt_one)⟩

/-- If `gaussianImageSubgroup A` contains an element with nonzero `i`-th coordinate, then the
`i`-th coordinate projection of `gaussianImageSubgroup A` is additively syndetic in
`GaussianInt`. -/
theorem isAddSyndeticSet_coord_image_of_exists_ne_zero {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {i : Fin u}
    (hy : ∃ y ∈ gaussianImageSubgroup A, y i ≠ 0) :
    ((fun y : gaussianImageSubgroup A ↦ y.1 i) '' Set.univ).IsAddSyndeticSet := by
  classical
  obtain ⟨y₀, hy₀I, hy₀_ne⟩ := hy
  let r : GaussianInt := y₀ i
  let Q := GaussianInt ⧸ Ideal.span ({r} : Set GaussianInt)
  let _ : Finite Q := finite_quotient_span_singleton r hy₀_ne
  let _ : Fintype Q := Fintype.ofFinite Q
  choose rep hrep using Ideal.Quotient.mk_surjective (I := Ideal.span ({r} : Set GaussianInt))
  rw [Set.isAddSyndeticSet_iff]
  refine ⟨Finset.univ.image (fun q : Q ↦ -rep q), fun s ↦ ?_⟩
  let q : Q := Ideal.Quotient.mk (Ideal.span ({r} : Set GaussianInt)) s
  refine ⟨-rep q, Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
  have hzero : Ideal.Quotient.mk (Ideal.span ({r} : Set GaussianInt)) (-rep q + s) = 0 := by
    rw [map_add, map_neg, hrep q, neg_add_cancel]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  refine ⟨⟨fun j ↦ w * y₀ j, smul_mem_gaussianImageSubgroup hy₀I w⟩, Set.mem_univ _, ?_⟩
  change w * r = -rep q + s
  rw [mul_comm, ← hw]

/-- If `gaussianImageSubgroup A` contains an element with nonzero `i`-th coordinate, then its
`i`-th coordinate projection is additively piecewise syndetic in `GaussianInt`. -/
theorem isAddPiecewiseSyndeticSet_coord_image_of_exists_ne_zero {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {i : Fin u}
    (hy : ∃ y ∈ gaussianImageSubgroup A, y i ≠ 0) :
    ((fun y : gaussianImageSubgroup A ↦ y.1 i) '' Set.univ).IsAddPiecewiseSyndeticSet :=
  (isAddSyndeticSet_coord_image_of_exists_ne_zero hy).isAddPiecewiseSyndeticSet

private lemma map_coord_mem_minimalIdeal {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} {i : Fin u}
    (hy : ∃ y ∈ gaussianImageSubgroup A, y i ≠ 0)
    {p : Ultrafilter (gaussianImageSubgroup A)}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter (gaussianImageSubgroup A))) :
    p.map (fun y : gaussianImageSubgroup A ↦ y.1 i) ∈
      AddSemigroup.minimalIdeal (Ultrafilter GaussianInt) := by
  let π_i : gaussianImageSubgroup A →ₙ+ GaussianInt := ⟨fun y ↦ y.1 i, fun _ _ ↦ rfl⟩
  let ψ : Multiplicative (Ultrafilter (gaussianImageSubgroup A)) →ₙ*
      Multiplicative (Ultrafilter GaussianInt) :=
    ⟨fun r ↦ Multiplicative.ofAdd (r.toAdd.map π_i),
      fun r₁ r₂ ↦ congrArg Multiplicative.ofAdd (ultrafilterMap_add π_i r₁.toAdd r₂.toAdd)⟩
  have hcont_π : Continuous (Ultrafilter.map π_i) := continuous_ultrafilterMap π_i
  have hcont_ψ : Continuous ψ :=
    Homeomorph.ofAdd.continuous.comp (hcont_π.comp Homeomorph.ofAdd.symm.continuous)
  have hT_cl : IsClosed (ψ.srange : Set (Multiplicative (Ultrafilter GaussianInt))) :=
    (isCompact_range hcont_ψ).isClosed
  have _ : CompactSpace ψ.srange := isCompact_iff_compactSpace.mp hT_cl.isCompact
  obtain ⟨q₀, hq₀K, hq₀R⟩ := Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp
    (isAddPiecewiseSyndeticSet_coord_image_of_exists_ne_zero hy)
  have hcl_sub : closure (pure '' ((fun y : gaussianImageSubgroup A ↦ y.1 i) '' Set.univ)) ⊆
      Set.range (Ultrafilter.map π_i) := by
    refine (isCompact_range hcont_π).isClosed.closure_subset_iff.mpr ?_
    rintro _ ⟨z, ⟨y, _, rfl⟩, rfl⟩
    exact ⟨pure y, Ultrafilter.map_pure π_i y⟩
  obtain ⟨r₀, hr₀⟩ := hcl_sub (mem_closure_pure_image_iff.mpr hq₀R)
  have hq₀M_K : Multiplicative.ofAdd q₀ ∈
      Semigroup.minimalIdeal (Multiplicative (Ultrafilter GaussianInt)) :=
    mem_addMinimalIdeal_iff_ofAdd.mp hq₀K
  have hT_ne : ((ψ.srange : Set (Multiplicative (Ultrafilter GaussianInt))) ∩
      Semigroup.minimalIdeal (Multiplicative (Ultrafilter GaussianInt))).Nonempty :=
    ⟨Multiplicative.ofAdd q₀,
      ⟨Multiplicative.ofAdd r₀, congrArg Multiplicative.ofAdd hr₀⟩, hq₀M_K⟩
  have hpM_K : Multiplicative.ofAdd p ∈
      Semigroup.minimalIdeal (Multiplicative (Ultrafilter (gaussianImageSubgroup A))) :=
    mem_addMinimalIdeal_iff_ofAdd.mp hp
  have himg := image_minimalIdeal_eq_of_surjective ψ.srangeRestrict ψ.srangeRestrict_surjective
  have hψp_T : ψ.srangeRestrict (Multiplicative.ofAdd p) ∈ Semigroup.minimalIdeal ψ.srange :=
    himg ▸ ⟨Multiplicative.ofAdd p, hpM_K, rfl⟩
  have hψp_K := (mem_minimalIdeal_subsemigroup_iff hT_cl hT_ne
    (ψ.srangeRestrict (Multiplicative.ofAdd p)).2).mp hψp_T
  exact mem_addMinimalIdeal_iff_ofAdd.mpr hψp_K

/-- If every coordinate projection of `gaussianImageSubgroup A` contains a nonzero element and `C`
is `PS*` in `GaussianInt`, then `imageCubeSubset A C` is `PS*` in `gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isPSStar {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (h_proj : ∀ i : Fin u, ∃ y ∈ gaussianImageSubgroup A, y i ≠ 0)
    {C : Set GaussianInt} (hC : IsPSStar C) :
    IsPSStar (imageCubeSubset A C) := by
  rw [isPSStar_iff_forall_mem_minimalIdeal] at hC ⊢
  exact fun _ hp ↦ imageCubeSubset_mem_ultrafilter fun i ↦
    hC _ (map_coord_mem_minimalIdeal (h_proj i) hp)

/-- If every coordinate projection of `gaussianImageSubgroup A` contains a nonzero element and `C`
is `central*` in `GaussianInt`, then `imageCubeSubset A C` is `central*` in
`gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isCentralStar {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (h_proj : ∀ i : Fin u, ∃ y ∈ gaussianImageSubgroup A, y i ≠ 0)
    {C : Set GaussianInt} (hC : IsCentralStar C) :
    IsCentralStar (imageCubeSubset A C) := by
  rw [isCentralStar_iff_forall_minimalIdempotent] at hC ⊢
  intro p hp
  have hp_pair : p ∈ AddSemigroup.minimalIdeal (Ultrafilter (gaussianImageSubgroup A)) ∧
      p + p = p := by
    rw [← AddSemigroup.isMinimalIdempotentElem_multiplicative_iff,
      Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal] at hp
    exact ⟨mem_addMinimalIdeal_iff_ofAdd.mpr hp.1, Multiplicative.ofAdd.injective hp.2.eq⟩
  refine imageCubeSubset_mem_ultrafilter fun i ↦ hC (p.map fun y ↦ y.1 i) ?_
  rw [← AddSemigroup.isMinimalIdempotentElem_multiplicative_iff,
    Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal]
  refine ⟨mem_addMinimalIdeal_iff_ofAdd.mp (map_coord_mem_minimalIdeal (h_proj i) hp_pair.1), ?_⟩
  let π_i : gaussianImageSubgroup A →ₙ+ GaussianInt := ⟨fun y ↦ y.1 i, fun _ _ ↦ rfl⟩
  rw [IsIdempotentElem, ← ofAdd_add]
  exact congrArg Multiplicative.ofAdd (by
    change p.map π_i + p.map π_i = p.map π_i
    rw [← ultrafilterMap_add π_i p p, hp_pair.2])

/-- Single-vector corollary: if `gaussianImageSubgroup A` contains a vector with all coordinates
nonzero and `C` is `PS*` in `GaussianInt`, then `imageCubeSubset A C` is `PS*` in
`gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isPSStar_of_exists_forall_ne_zero {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hy : ∃ y ∈ gaussianImageSubgroup A, ∀ i : Fin u, y i ≠ 0)
    {C : Set GaussianInt} (hC : IsPSStar C) :
    IsPSStar (imageCubeSubset A C) :=
  let ⟨y, hyI, hy_ne⟩ := hy
  imageCubeSubset_isPSStar (fun i ↦ ⟨y, hyI, hy_ne i⟩) hC

/-- Single-vector corollary: if `gaussianImageSubgroup A` contains a vector with all coordinates
nonzero and `C` is `central*` in `GaussianInt`, then `imageCubeSubset A C` is `central*` in
`gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isCentralStar_of_exists_forall_ne_zero {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hy : ∃ y ∈ gaussianImageSubgroup A, ∀ i : Fin u, y i ≠ 0)
    {C : Set GaussianInt} (hC : IsCentralStar C) :
    IsCentralStar (imageCubeSubset A C) :=
  let ⟨y, hyI, hy_ne⟩ := hy
  imageCubeSubset_isCentralStar (fun i ↦ ⟨y, hyI, hy_ne i⟩) hC

/-- Counterexample showing that `I ≠ ∅` alone is insufficient for `PS*` and `central*`
preservation: for the `1 × 1` zero matrix `A = 0` and `C = {z : GaussianInt | z ≠ 0}`, `I` is
nonempty and `C` is both `PS*` and `central*` in `GaussianInt`, yet `imageCubeSubset 0 C = ∅` is
neither `PS*` nor `central*` in `gaussianImageSubgroup 0`. -/
theorem errata_theorem_1_5_psStar_centralStar_zero_matrix :
    ((gaussianImageSubgroup
      (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt)) :
        Set (Fin 1 → GaussianInt)).Nonempty) ∧
    IsPSStar {z : GaussianInt | z ≠ 0} ∧
    IsCentralStar {z : GaussianInt | z ≠ 0} ∧
    imageCubeSubset (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt))
      {z : GaussianInt | z ≠ 0} = ∅ ∧
    ¬ IsPSStar (imageCubeSubset
      (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt))
      {z : GaussianInt | z ≠ 0}) ∧
    ¬ IsCentralStar (imageCubeSubset
      (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt))
      {z : GaussianInt | z ≠ 0}) := by
  have hempty : imageCubeSubset (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt))
      {z : GaussianInt | z ≠ 0} = ∅ := by
    ext y
    simp only [mem_imageCubeSubset_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, Classical.not_not]
    obtain ⟨z, hz⟩ := y.2
    have hz0 := congrFun hz 0
    simp only [mulVecGaussian_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hz0
    rw [eq_comm, ← map_zero (algebraMap GaussianInt (FractionRing GaussianInt))] at hz0
    exact ⟨0, IsFractionRing.injective GaussianInt (FractionRing GaussianInt) hz0⟩
  have hnot_cent : ¬ IsCentralStar (imageCubeSubset
      (0 : Matrix (Fin 1) (Fin 1) (FractionRing GaussianInt))
      {z : GaussianInt | z ≠ 0}) := by
    rw [hempty]; intro h
    obtain ⟨_, hx, _⟩ := isCentralStar_iff.mp h Set.isAddCentralSet_univ
    exact hx
  exact ⟨⟨0, (gaussianImageSubgroup _).zero_mem⟩, compl_singleton_zero_isPSStar,
    compl_singleton_zero_isCentralStar, hempty,
    fun hps ↦ hnot_cent (isCentralStar_of_isPSStar hps), hnot_cent⟩

/-! ### 3. Primal Largeness Inside `gaussianImageSubgroup` (`thick`, `PS`, `central`) -/

private def diagImageAddHom {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (h_one : (fun _ : Fin u ↦ (1 : GaussianInt)) ∈ gaussianImageSubgroup A) :
    GaussianInt →ₙ+ gaussianImageSubgroup A where
  toFun a := ⟨fun _ ↦ a, by simpa only [mul_one] using smul_mem_gaussianImageSubgroup h_one a⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)

private lemma exists_ultrafilter_map_diagImageAddHom {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (h_one : (fun _ : Fin u ↦ (1 : GaussianInt)) ∈ gaussianImageSubgroup A)
    (p : Ultrafilter GaussianInt) :
    ∃ r : Ultrafilter (gaussianImageSubgroup A),
      ∀ i : Fin u, r.map (fun s : gaussianImageSubgroup A ↦ s.1 i) = p :=
  ⟨p.map (diagImageAddHom h_one), fun _ ↦ by
    rw [Ultrafilter.map_map]; exact Ultrafilter.map_id' p⟩

/-- If `(1, …, 1) ∈ gaussianImageSubgroup A` and `C` is additively thick in `GaussianInt`, then
`imageCubeSubset A C` is additively thick in `gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isAddThickSet {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (h_one : (fun _ : Fin u ↦ (1 : GaussianInt)) ∈ gaussianImageSubgroup A)
    {C : Set GaussianInt} (hC : C.IsAddThickSet) :
    (imageCubeSubset A C).IsAddThickSet := by
  classical
  rw [Set.isAddThickSet_iff] at hC ⊢
  intro F
  obtain ⟨x, hx⟩ := hC
    (Finset.univ.biUnion fun i : Fin u ↦ F.image fun y : gaussianImageSubgroup A ↦ y.1 i)
  exact ⟨diagImageAddHom h_one x, fun y hy i ↦ hx (y.1 i)
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hy⟩)⟩

/-- If `(1, …, 1) ∈ gaussianImageSubgroup A` and `C` is additively piecewise syndetic in
`GaussianInt`, then `imageCubeSubset A C` is additively piecewise syndetic in
`gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isAddPiecewiseSyndeticSet {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (h_one : (fun _ : Fin u ↦ (1 : GaussianInt)) ∈ gaussianImageSubgroup A)
    {C : Set GaussianInt} (hC : C.IsAddPiecewiseSyndeticSet) :
    (imageCubeSubset A C).IsAddPiecewiseSyndeticSet := by
  obtain ⟨p, hpK, hCp⟩ := Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hC
  let ι : gaussianImageSubgroup A →ₙ+ (Fin u → GaussianInt) := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  obtain ⟨q, hqK, hqp⟩ := exists_minimalIdeal_lift_pi ι (fun _ ↦ hpK)
    (exists_ultrafilter_map_diagImageAddHom h_one p)
  exact Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr
    ⟨q, hqK, imageCubeSubset_mem_ultrafilter fun i ↦ (hqp i).symm ▸ hCp⟩

/-- If `(1, …, 1) ∈ gaussianImageSubgroup A` and `C` is additively central in `GaussianInt`, then
`imageCubeSubset A C` is additively central in `gaussianImageSubgroup A`. -/
theorem imageCubeSubset_isAddCentralSet {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (h_one : (fun _ : Fin u ↦ (1 : GaussianInt)) ∈ gaussianImageSubgroup A)
    {C : Set GaussianInt} (hC : C.IsAddCentralSet) :
    (imageCubeSubset A C).IsAddCentralSet := by
  obtain ⟨p, hpK, hp_idem, hCp⟩ :=
    Set.isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hC
  let ι : gaussianImageSubgroup A →ₙ+ (Fin u → GaussianInt) := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  obtain ⟨q, hq_min, hqp⟩ := exists_minimalIdempotent_lift_pi ι (fun _ ↦ hpK) (fun _ ↦ hp_idem)
    (exists_ultrafilter_map_diagImageAddHom h_one p)
  exact isAddCentralSet_iff_exists_minimalIdempotent.mpr
    ⟨q, hq_min, imageCubeSubset_mem_ultrafilter fun i ↦ (hqp i).symm ▸ hCp⟩

/-! ### 4. Intended-Domain Non-Vacuity Witnesses on the `3 × 2` Arithmetic Progression Matrix -/

private def arithProgGaussianMatrix : Matrix (Fin 3) (Fin 2) (FractionRing GaussianInt) :=
  Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
    if j = 0 then (1 : FractionRing GaussianInt)
    else ((i : ℕ) : FractionRing GaussianInt)

private lemma ones_mem_gaussianImageSubgroup_arithProg :
    (fun _ : Fin 3 ↦ (1 : GaussianInt)) ∈ gaussianImageSubgroup arithProgGaussianMatrix := by
  refine ⟨![1, 0], ?_⟩
  ext i; rw [mulVecGaussian_apply, Fin.sum_univ_two]; simp [arithProgGaussianMatrix]

private lemma gaussianImageSubgroup_arithProg_ne_univ :
    (gaussianImageSubgroup arithProgGaussianMatrix : Set (Fin 3 → GaussianInt)) ≠ Set.univ := by
  intro huniv
  let v : Fin 3 → GaussianInt := fun i ↦ if i = 1 then 1 else 0
  have hmem : v ∈ gaussianImageSubgroup arithProgGaussianMatrix := by
    change v ∈ (gaussianImageSubgroup arithProgGaussianMatrix : Set (Fin 3 → GaussianInt))
    rw [huniv]; exact Set.mem_univ _
  obtain ⟨z, hz⟩ := hmem
  have h0 := congrFun hz 0; have h1 := congrFun hz 1; have h2 := congrFun hz 2
  simp only [mulVecGaussian_apply, Fin.sum_univ_two, arithProgGaussianMatrix, Matrix.of_apply,
    ↓reduceIte, one_mul, v] at h0 h1 h2
  rw [ite_eq_right_iff.mpr fun h10 ↦ absurd h10 (by decide)] at h0 h1 h2
  rw [ite_eq_right_iff.mpr fun h01 ↦ absurd h01 (by decide)] at h0
  rw [ite_eq_right_iff.mpr fun h21 ↦ absurd h21 (by decide)] at h2
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at h0
  simp only [Fin.val_one, Nat.cast_one, one_mul] at h1
  simp only [Fin.val_two, Nat.cast_ofNat] at h2
  have hz0 : z 0 = 0 := IsFractionRing.injective GaussianInt (FractionRing GaussianInt) h0
  have hz1 : z 1 = 1 := IsFractionRing.injective GaussianInt (FractionRing GaussianInt)
    (by rw [hz0, map_zero, zero_add] at h1; exact h1)
  rw [hz0, hz1, map_zero, map_one, zero_add, mul_one,
    show (2 : FractionRing GaussianInt) =
      algebraMap GaussianInt (FractionRing GaussianInt) 2 by simp only [map_ofNat],
    ← map_zero (algebraMap GaussianInt (FractionRing GaussianInt))] at h2
  exact absurd (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) h2) (by decide)

private lemma not_two_dvd_one_gaussianInt : ¬ ((2 : GaussianInt) ∣ 1) := by
  rintro ⟨w, hw⟩
  have hnorm := congrArg Zsqrtd.norm hw
  simp only [Zsqrtd.norm_one, Zsqrtd.norm_mul] at hnorm
  have h2 : (2 : GaussianInt).norm = 4 := by decide
  rw [h2] at hnorm; omega

private lemma two_dvd_isSemigroupDeltaStar :
    IsSemigroupDeltaStar {z : GaussianInt | (2 : GaussianInt) ∣ z} := by
  rw [isSemigroupDeltaStar_iff]
  intro B hB
  obtain ⟨x, hx⟩ := isSemigroupDeltaSet_iff_sub_mem.mp hB
  let Q := GaussianInt ⧸ Ideal.span ({(2 : GaussianInt)} : Set GaussianInt)
  let _ : Finite Q := finite_quotient_span_singleton 2 (by decide)
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ Ideal.Quotient.mk (Ideal.span ({(2 : GaussianInt)} : Set GaussianInt)) (x k))
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hsub : Ideal.Quotient.mk (Ideal.span ({(2 : GaussianInt)} : Set GaussianInt))
        (x n - x m) = 0 := by rw [map_sub, heq, sub_self]
    exact ⟨x n - x m, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub),
      hx m n hlt⟩
  · have hsub : Ideal.Quotient.mk (Ideal.span ({(2 : GaussianInt)} : Set GaussianInt))
        (x m - x n) = 0 := by rw [map_sub, heq, sub_self]
    exact ⟨x m - x n, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub),
      hx n m hgt⟩

private lemma two_dvd_isAddCentralSet :
    ({z : GaussianInt | (2 : GaussianInt) ∣ z}).IsAddCentralSet := by
  obtain ⟨e, he⟩ :=
    AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter GaussianInt)
  exact isAddCentralSet_iff_exists_minimalIdempotent.mpr
    ⟨e, he, dvd_mem_of_isIdempotentElem (by decide : (2 : GaussianInt) ≠ 0) he.add_self⟩

private lemma not_two_dvd_isAddThickSet :
    ¬ ({z : GaussianInt | (2 : GaussianInt) ∣ z}).IsAddThickSet := by
  rw [Set.isAddThickSet_iff]; intro h
  obtain ⟨x, hx⟩ := h {0, 1}
  have hdvd : (2 : GaussianInt) ∣ (1 + x) - (0 + x) := dvd_sub (hx 1 (by simp)) (hx 0 (by simp))
  rw [zero_add, add_sub_cancel_right] at hdvd
  exact not_two_dvd_one_gaussianInt hdvd

private lemma compl_singleton_zero_isAddThickSet :
    ({z : GaussianInt | z ≠ 0}).IsAddThickSet := by
  classical
  rw [Set.isAddThickSet_iff]; intro F
  let M : ℤ := ↑(F.sup fun w : GaussianInt ↦ w.re.natAbs) + 1
  refine ⟨⟨M, 0⟩, fun w hw hzero ↦ ?_⟩
  have hle : w.re.natAbs ≤ F.sup (fun u : GaussianInt ↦ u.re.natAbs) :=
    Finset.le_sup (f := fun u : GaussianInt ↦ u.re.natAbs) hw
  have hre : w.re + M = 0 := congrArg Zsqrtd.re hzero
  have habs : -↑w.re.natAbs ≤ w.re := neg_le_of_abs_le (le_of_eq (Int.abs_eq_natAbs w.re))
  dsimp only [M] at hre; omega

private lemma arithProg_proper_sets :
    ({z : GaussianInt | z ≠ 0} : Set GaussianInt) ≠ Set.univ ∧
    ({z : GaussianInt | (2 : GaussianInt) ∣ z} : Set GaussianInt) ≠ Set.univ ∧
    imageCubeSubset arithProgGaussianMatrix {z : GaussianInt | z ≠ 0} ≠ Set.univ ∧
    imageCubeSubset arithProgGaussianMatrix
      {z : GaussianInt | (2 : GaussianInt) ∣ z} ≠ Set.univ :=
  ⟨fun h ↦ Set.eq_univ_iff_forall.mp h 0 rfl,
    fun h ↦ not_two_dvd_one_gaussianInt (Set.eq_univ_iff_forall.mp h 1),
    fun h ↦ Set.eq_univ_iff_forall.mp h 0 0 rfl,
    fun h ↦ not_two_dvd_one_gaussianInt
      (Set.eq_univ_iff_forall.mp h ⟨fun _ ↦ 1, ones_mem_gaussianImageSubgroup_arithProg⟩ 0)⟩

/-- Concrete non-degenerate intended-domain witness for dual largeness preservation (`IP*`, `Δ*`,
`PS*`, `central*`) on the `3 × 2` arithmetic progression matrix over `FractionRing GaussianInt`,
with proper image subgroup and proper non-`univ` large sets in `GaussianInt`. -/
theorem imageCubeSubset_arithProg_dual_witness :
    let A := Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if j = 0 then (1 : FractionRing GaussianInt)
      else ((i : ℕ) : FractionRing GaussianInt)
    let C₁ : Set GaussianInt := {z : GaussianInt | z ≠ 0}
    let C₂ : Set GaussianInt := {z : GaussianInt | (2 : GaussianInt) ∣ z}
    (gaussianImageSubgroup A : Set (Fin 3 → GaussianInt)) ≠ Set.univ ∧
    C₁ ≠ Set.univ ∧ C₂ ≠ Set.univ ∧
    imageCubeSubset A C₁ ≠ Set.univ ∧ imageCubeSubset A C₂ ≠ Set.univ ∧
    (imageCubeSubset A C₂).IsIPStar ∧
    IsSemigroupDeltaStar (imageCubeSubset A C₂) ∧
    IsPSStar (imageCubeSubset A C₁) ∧
    IsCentralStar (imageCubeSubset A C₁) := by
  dsimp only
  obtain ⟨hC₁, hC₂, hcube₁, hcube₂⟩ := arithProg_proper_sets
  have hex_ne : ∃ y ∈ gaussianImageSubgroup arithProgGaussianMatrix, ∀ i : Fin 3, y i ≠ 0 :=
    ⟨fun _ ↦ 1, ones_mem_gaussianImageSubgroup_arithProg, fun _ ↦ one_ne_zero⟩
  exact ⟨gaussianImageSubgroup_arithProg_ne_univ, hC₁, hC₂, hcube₁, hcube₂,
    imageCubeSubset_isIPStar arithProgGaussianMatrix
      (isIPStar_of_isSemigroupDeltaStar two_dvd_isSemigroupDeltaStar),
    imageCubeSubset_isSemigroupDeltaStar arithProgGaussianMatrix two_dvd_isSemigroupDeltaStar,
    imageCubeSubset_isPSStar_of_exists_forall_ne_zero hex_ne compl_singleton_zero_isPSStar,
    imageCubeSubset_isCentralStar_of_exists_forall_ne_zero hex_ne
      compl_singleton_zero_isCentralStar⟩

/-- Concrete non-degenerate intended-domain witness for primal largeness preservation (`thick`,
`piecewise syndetic`, `central`) on the `3 × 2` arithmetic progression matrix over
`FractionRing GaussianInt`, witnessing thickness on `{z | z ≠ 0} ≠ Set.univ` and both piecewise
syndeticity and centrality on the proper non-thick subset `{z | 2 ∣ z}`. -/
theorem imageCubeSubset_arithProg_primal_witness :
    let A := Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if j = 0 then (1 : FractionRing GaussianInt)
      else ((i : ℕ) : FractionRing GaussianInt)
    let C₁ : Set GaussianInt := {z : GaussianInt | z ≠ 0}
    let C₂ : Set GaussianInt := {z : GaussianInt | (2 : GaussianInt) ∣ z}
    (fun _ : Fin 3 ↦ (1 : GaussianInt)) ∈ gaussianImageSubgroup A ∧
    C₁ ≠ Set.univ ∧ C₂ ≠ Set.univ ∧ ¬ C₂.IsAddThickSet ∧
    imageCubeSubset A C₁ ≠ Set.univ ∧ imageCubeSubset A C₂ ≠ Set.univ ∧
    (imageCubeSubset A C₁).IsAddThickSet ∧
    (imageCubeSubset A C₂).IsAddPiecewiseSyndeticSet ∧
    (imageCubeSubset A C₂).IsAddCentralSet := by
  dsimp only
  obtain ⟨hC₁, hC₂, hcube₁, hcube₂⟩ := arithProg_proper_sets
  have hone := ones_mem_gaussianImageSubgroup_arithProg
  exact ⟨hone, hC₁, hC₂, not_two_dvd_isAddThickSet, hcube₁, hcube₂,
    imageCubeSubset_isAddThickSet hone compl_singleton_zero_isAddThickSet,
    imageCubeSubset_isAddPiecewiseSyndeticSet hone
      two_dvd_isAddCentralSet.isAddPiecewiseSyndeticSet,
    imageCubeSubset_isAddCentralSet hone two_dvd_isAddCentralSet⟩

end Papers.arxiv_2010_10305
