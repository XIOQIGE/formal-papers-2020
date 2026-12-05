module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Maximal Lie subalgebras
   of locally nilpotent derivations", arXiv:2002.02745v1, https://arxiv.org/abs/2002.02745, DOI:
   https://doi.org/10.1070/SM9360. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02745.KernelTranscendence
public import Papers.arxiv_2002_02745.TriangularLie

import Papers.arxiv_2002_02745.Counterexample
import Papers.arxiv_2002_02745.FiniteSubsets
import Papers.arxiv_2002_02745.PolynomialRealization

/-!
# Maximal Lie Subalgebras of Locally Nilpotent Derivations and Freudenburg's First Conjecture

Culminating structure and classification theorems for Lie subalgebras of locally nilpotent
derivations on characteristic-zero integral domains of finite transcendence degree and multivariate
polynomial rings, following Sections 1, 5, and 6 of A. Skutin, *Maximal Lie subalgebras of locally
nilpotent derivations* (`arXiv:2002.02745v1`):

1. **Set-level local nilpotency and solvability of LND Lie subalgebras**: every Lie subalgebra
   $\mathcal{A} \subseteq \mathrm{LND}(B)$ on a characteristic-zero integral domain $B$ with
   $\mathrm{tr.deg}_K(B) < \infty$ forms a locally nilpotent set of derivations of $B$ and is a
   solvable Lie algebra.
2. **Polynomial realization and triangularization under trivial joint kernel**: if
   $\mathcal{A} \subseteq \mathrm{LND}(B)$ satisfies $\ker \mathcal{A} = K$, then
   $B = K[x_1, \dots, x_n]$ for algebraically independent generators on which $\mathcal{A}$ acts
   triangularly, inducing an isomorphism $K[X_0, \dots, X_{n-1}] \simeq_K B$ carrying $\mathcal{A}$
   into the triangular Lie subalgebra $\mathfrak{T}_n$.
3. **Classification of maximal LND Lie subalgebras up to conjugacy**: a maximal Lie subalgebra
   $\mathcal{A}$ of $\mathrm{LND}(K[X_0, \dots, X_{n-1}])$ is algebraically conjugate to
   $\mathfrak{T}_n$ if and only if $\ker \mathcal{A} = K$.
4. **Proof of Freudenburg's First Conjecture**: the triangular Lie subalgebra
   $\mathfrak{T}_n = K\partial_{X_0} \oplus \dots \oplus K[X_0, \dots, X_{n-2}]\partial_{X_{n-1}}$
   is maximal under inclusion among Lie subalgebras of $\mathrm{LND}(K[X_0, \dots, X_{n-1}])$.
5. **Non-degenerate three-variable witnesses on $\mathbb{Q}[X_0, X_1, X_2]$**: explicit non-abelian
   coordinate-swapped conjugate of $\mathfrak{T}_3$ with trivial joint kernel distinct from
   $\mathfrak{T}_3$, paired with a maximal LND Lie subalgebra extending the Weitzenböck
   kernel-multiple subalgebra whose joint kernel is nontrivial and which is not conjugate to
   $\mathfrak{T}_3$.

## Main declarations

- **Set-level local nilpotency and solvability of LND Lie subalgebras**:
  `LieSubalgebra.isLocallyNilpotentSet_of_isLND`, `LieSubalgebra.isSolvable_of_isLND`.
- **Polynomial realization and triangularization of LND Lie subalgebras**:
  `LieSubalgebra.exists_polynomial_generators_of_isLND`,
  `LieSubalgebra.exists_algEquiv_mvPolynomial_triangular_of_isLND`,
  `LieSubalgebra.exists_polynomial_generators_toNat_trdeg_of_isLND`,
  `LieSubalgebra.exists_algEquiv_mvPolynomial_toNat_trdeg_triangular_of_isLND`.
- **Joint-kernel conjugacy invariance and maximal LND conjugacy criterion**:
  `Derivation.setKerSubalgebra_triangularLieSubalgebra`,
  `Derivation.mem_setKerSubalgebra_map_conjLieEquiv_iff`,
  `Derivation.setKerSubalgebra_map_conjLieEquiv_eq_bot_iff`,
  `LieSubalgebra.AreAlgConj.setKerSubalgebra_eq_bot_iff`,
  `LieSubalgebra.areAlgConj_triangularLieSubalgebra_of_ker_eq_bot`,
  `LieSubalgebra.areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot`.
- **Freudenburg's First Conjecture and maximality of $\mathfrak{T}_n$**:
  `Derivation.FreudenburgConjecture1`, `Derivation.freudenburgConjecture1_def`,
  `Derivation.freudenburgConjecture1_iff`, `Derivation.maximal_isLND_triangularLieSubalgebra`,
  `Derivation.freudenburgConjecture1`.
- **Intended-domain dichotomy witnesses in three variables**:
  `Derivation.swappedTriangularThreeRat`, `Derivation.swappedTriangularThreeRat_def`,
  `Derivation.mem_swappedTriangularThreeRat_iff`,
  `Derivation.areAlgConj_swappedTriangularThreeRat`,
  `Derivation.maximal_isLND_swappedTriangularThreeRat`,
  `Derivation.setKerSubalgebra_swappedTriangularThreeRat`,
  `Derivation.swappedTriangularThreeRat_ne_triangular`,
  `Derivation.not_isLieAbelian_swappedTriangularThreeRat`,
  `Derivation.swappedTriangularThreeRat_maximal_ker_bot_ne_conj_not_abelian`,
  `LieSubalgebra.exists_maximal_isLND_ker_ne_bot_and_not_areAlgConj_three`,
  `LieSubalgebra.exists_maximal_isLND_ker_ne_bot_and_not_areAlgConj_three_rat`.

## Source correspondence

- `main.tex`, lines 66–69, 98–102 (Freudenburg's First Conjecture on
  maximality of $\mathfrak{T}$ in $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$):
  `Derivation.FreudenburgConjecture1`, `Derivation.freudenburgConjecture1_def`,
  `Derivation.freudenburgConjecture1_iff`.
- `main.tex`, lines 76–80, 112–116 (conjugacy of maximal Lie
  subalgebras $\mathcal{A} \subseteq \mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$ to $\mathfrak{T}$
  under and characterized by $\ker \mathcal{A} = \mathbb{K}$):
  `Derivation.setKerSubalgebra_triangularLieSubalgebra`,
  `LieSubalgebra.AreAlgConj.setKerSubalgebra_eq_bot_iff`,
  `LieSubalgebra.areAlgConj_triangularLieSubalgebra_of_ker_eq_bot`,
  `LieSubalgebra.areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot`.
- `main.tex`, lines 292–296 (polynomial realization $B =
  \mathbb{K}[x_1, \dots, x_n]$ and triangular inclusion $\mathcal{A} \subseteq \mathfrak{T}$ for
  $\mathcal{A} \subseteq \mathrm{LND}(B)$ with $\ker \mathcal{A} = \mathbb{K}$):
  `LieSubalgebra.exists_polynomial_generators_of_isLND`,
  `LieSubalgebra.exists_algEquiv_mvPolynomial_triangular_of_isLND`,
  `LieSubalgebra.exists_polynomial_generators_toNat_trdeg_of_isLND`,
  `LieSubalgebra.exists_algEquiv_mvPolynomial_toNat_trdeg_triangular_of_isLND`.
- `main.tex`, lines 300–308 (every Lie subalgebra
  $\mathcal{A} \subseteq \mathrm{LND}(B)$ forms a locally nilpotent set of derivations of $B$, with
  resulting Lie solvability):
  `LieSubalgebra.isLocallyNilpotentSet_of_isLND`, `LieSubalgebra.isSolvable_of_isLND`.
- `main.tex`, lines 332–341 (maximality of the triangular Lie
  subalgebra $\mathfrak{T}$ in $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$):
  `Derivation.maximal_isLND_triangularLieSubalgebra`, `Derivation.freudenburgConjecture1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_02745

open scoped _root_.Papers.arxiv_2002_02745.Subalgebra _root_.Papers.arxiv_2002_02745.Derivation

/-! ### 1. Local nilpotency as an operator set and solvability of LND Lie subalgebras -/

namespace LieSubalgebra

open _root_.LieSubalgebra

section LocallyNilpotentSetOfIsLND

private theorem coe_seqProd_ad_subalgebra {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (𝒜 : LieSubalgebra R L) (x : ℕ → 𝒜) (k : ℕ) (v : 𝒜) :
    (Module.End.seqProd (fun i ↦ LieAlgebra.ad R 𝒜 (x i)) k v).1 =
      Module.End.seqProd (fun i ↦ LieAlgebra.ad R L (x i).1) k v.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Module.End.seqProd_apply_succ, Module.End.seqProd_apply_succ,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ih]

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]

/-- Over a characteristic-zero field `K`, every Lie subalgebra `𝒜` of locally nilpotent
`K`-derivations on an integral domain `B` of finite transcendence degree over `K` forms a locally
nilpotent set of derivations of `B`. -/
theorem isLocallyNilpotentSet_of_isLND
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {𝒜 : LieSubalgebra K (Derivation K B B)} (h𝒜 : IsLND 𝒜) :
    Derivation.IsLocallyNilpotentSet (𝒜 : Set (Derivation K B B)) := by
  let P : Set (Set (Derivation K B B)) :=
    {S | S ⊆ (𝒜 : Set (Derivation K B B)) ∧ Derivation.IsLocallyNilpotentSet S}
  have hP_empty : (∅ : Set (Derivation K B B)) ∈ P :=
    ⟨Set.empty_subset _, Derivation.isLocallyNilpotentSet_empty⟩
  obtain ⟨S, -, hS_max⟩ := zorn_subset_nonempty P
    (fun c hcs hc _ ↦
      ⟨⋃₀ c,
        ⟨Set.sUnion_subset fun s hs ↦ (hcs hs).1,
          Derivation.isLocallyNilpotentSet_sUnion_of_isChain hB hc fun s hs ↦ (hcs hs).2⟩,
        fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
    ∅ hP_empty
  have hS_sub : S ⊆ (𝒜 : Set (Derivation K B B)) := hS_max.prop.1
  have hS_ln : Derivation.IsLocallyNilpotentSet S := hS_max.prop.2
  let W : Submodule K (Derivation K B B) := Submodule.span K S
  have hW_mem_P : (W : Set (Derivation K B B)) ∈ P :=
    ⟨Submodule.span_le.mpr hS_sub, Derivation.isLocallyNilpotentSet_span_iff.mpr hS_ln⟩
  have hS_span : S = (W : Set (Derivation K B B)) :=
    hS_max.eq_of_le hW_mem_P Submodule.subset_span
  have hS_neg : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    rw [hS_span] at hx ⊢
    exact W.neg_mem hx
  suffices hS_eq : S = (𝒜 : Set (Derivation K B B)) from hS_eq ▸ hS_ln
  by_contra hS_ne
  let U : Submodule K 𝒜 := W.comap 𝒜.toSubmodule.subtype
  have hmem_U : ∀ x : 𝒜, x ∈ U ↔ x.1 ∈ S := fun x ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype, ← SetLike.mem_coe, ← hS_span]
  have hU_ne : U ≠ ⊤ := fun htop ↦ hS_ne <|
    Set.Subset.antisymm hS_sub fun D hD ↦ (hmem_U ⟨D, hD⟩).mp (htop ▸ Submodule.mem_top)
  let T_𝒜 : Set (Module.End K 𝒜) :=
    (fun x : 𝒜 ↦ LieAlgebra.ad K 𝒜 x) '' {x : 𝒜 | x.1 ∈ S}
  have hT_𝒜_ln : Module.End.IsLocallyNilpotentSet T_𝒜 := by
    rw [Module.End.isLocallyNilpotentSet_iff]
    intro A hA v
    let x : ℕ → 𝒜 := fun i ↦ (hA i).choose
    have hx_S : ∀ i : ℕ, (x i).1 ∈ S := fun i ↦ (hA i).choose_spec.1
    have hx_eq : ∀ i : ℕ, LieAlgebra.ad K 𝒜 (x i) = A i := fun i ↦ (hA i).choose_spec.2
    have hfun : A = fun i ↦ LieAlgebra.ad K 𝒜 (x i) := funext fun i ↦ (hx_eq i).symm
    obtain ⟨k, hk_pos, hk0⟩ :=
      (Module.End.isLocallyNilpotentSet_iff _).mp (Derivation.isLocallyNilpotentSet_ad hB hS_ln)
        (fun i ↦ LieAlgebra.ad K (Derivation K B B) (x i).1)
        (fun i ↦ ⟨(x i).1, hx_S i, rfl⟩) v.1
    refine ⟨k, hk_pos, Subtype.ext ?_⟩
    rw [hfun, coe_seqProd_ad_subalgebra 𝒜 x k v, hk0, ZeroMemClass.coe_zero]
  obtain ⟨d, hd_notMem_U, hd_maps⟩ := hT_𝒜_ln.exists_notMem_and_mapsTo hU_ne
  have hd_notMem_S : d.1 ∉ S := fun hdS ↦ hd_notMem_U ((hmem_U d).mpr hdS)
  have hlie_mem : ∀ E ∈ S, ⁅d.1, E⁆ ∈ S := by
    intro E hES
    have hEd_U : LieAlgebra.ad K 𝒜 ⟨E, hS_sub hES⟩ d ∈ U :=
      hd_maps _ ⟨⟨E, hS_sub hES⟩, hES, rfl⟩
    have hEd_S : ⁅E, d.1⁆ ∈ S := (hmem_U _).mp hEd_U
    rw [← lie_skew d.1 E]
    exact hS_neg _ hEd_S
  have hd_ln : d.1.IsLocallyNilpotent := (isLND_iff 𝒜).mp h𝒜 d.1 d.2
  have hins_P : insert d.1 S ∈ P :=
    ⟨Set.insert_subset d.2 hS_sub, hS_ln.insert_of_lie_mem hd_ln hlie_mem⟩
  exact hd_notMem_S (hS_max.2 hins_P (Set.subset_insert d.1 S) (Set.mem_insert d.1 S))

/-- Over a characteristic-zero field `K`, every Lie subalgebra `𝒜` of locally nilpotent
`K`-derivations on an integral domain `B` of finite transcendence degree over `K` is solvable. -/
theorem isSolvable_of_isLND
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {𝒜 : LieSubalgebra K (Derivation K B B)} (h𝒜 : IsLND 𝒜) :
    LieAlgebra.IsSolvable 𝒜 := by
  have hsolv : LieAlgebra.IsSolvable
      (LieSubalgebra.lieSpan K (Derivation K B B) (𝒜 : Set (Derivation K B B))) :=
    Derivation.isSolvable_lieSpan hB (isLocallyNilpotentSet_of_isLND hB h𝒜)
  have hspan_eq :
      LieSubalgebra.lieSpan K (Derivation K B B) (𝒜 : Set (Derivation K B B)) = 𝒜 :=
    le_antisymm (LieSubalgebra.lieSpan_le.mpr Set.Subset.rfl) LieSubalgebra.subset_lieSpan
  rwa [hspan_eq] at hsolv

end LocallyNilpotentSetOfIsLND

/-! ### 2. Polynomial realization and triangularization of LND Lie subalgebras -/

section PolynomialRealizationOfIsLND

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]

/-- Over a characteristic-zero field `K`, if `B` is an integral domain of finite transcendence
degree over `K` and `𝒜` is a Lie subalgebra of locally nilpotent `K`-derivations of `B` with
trivial joint kernel (`Derivation.setKerSubalgebra (𝒜 : Set _) = ⊥`), then `B` is generated as a
`K`-algebra by an algebraically independent tuple `x : Fin n → B` on which `𝒜` acts
triangularly. -/
theorem exists_polynomial_generators_of_isLND
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {𝒜 : LieSubalgebra K (Derivation K B B)} (h𝒜 : IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    ∃ (n : ℕ) (x : Fin n → B),
      AlgebraicIndependent K x ∧
      Algebra.adjoin K (Set.range x) = ⊤ ∧
      ∀ D ∈ 𝒜, ∀ i : Fin n, D (x i) ∈ Algebra.adjoin K (x '' {j : Fin n | j < i}) :=
  Derivation.exists_polynomial_generators_of_isLocallyNilpotentSet hB
    (isLocallyNilpotentSet_of_isLND hB h𝒜) hker

/-- Bundled `AlgEquiv` form of `LieSubalgebra.exists_polynomial_generators_of_isLND`: if `B` is a
characteristic-zero integral domain of finite transcendence degree over `K` and `𝒜` is an LND Lie
subalgebra of `Derivation K B B` with trivial joint kernel, then there exist `n : ℕ` and a
`K`-algebra isomorphism `φ : MvPolynomial (Fin n) K ≃ₐ[K] B` conjugating `𝒜` into
`Derivation.triangularLieSubalgebra K (Fin n)`. -/
theorem exists_algEquiv_mvPolynomial_triangular_of_isLND
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {𝒜 : LieSubalgebra K (Derivation K B B)} (h𝒜 : IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    ∃ (n : ℕ) (φ : MvPolynomial (Fin n) K ≃ₐ[K] B),
      𝒜.map (Derivation.conjLieEquiv φ.symm).toLieHom ≤
        Derivation.triangularLieSubalgebra K (Fin n) := by
  obtain ⟨n, φ, hφ⟩ :=
    Derivation.exists_algEquiv_mvPolynomial_triangular_of_isLocallyNilpotentSet hB
      (isLocallyNilpotentSet_of_isLND hB h𝒜) hker
  refine ⟨n, φ, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  exact hφ D hD

/-- Exact-dimension generator-tuple form of `LieSubalgebra.exists_polynomial_generators_of_isLND`,
indexed by `Fin (Algebra.trdeg K B).toNat`. -/
theorem exists_polynomial_generators_toNat_trdeg_of_isLND
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {𝒜 : LieSubalgebra K (Derivation K B B)} (h𝒜 : IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    ∃ x : Fin (Algebra.trdeg K B).toNat → B,
      AlgebraicIndependent K x ∧
      Algebra.adjoin K (Set.range x) = ⊤ ∧
      ∀ D ∈ 𝒜, ∀ i : Fin (Algebra.trdeg K B).toNat,
        D (x i) ∈ Algebra.adjoin K (x '' {j : Fin (Algebra.trdeg K B).toNat | j < i}) :=
  Derivation.exists_polynomial_generators_toNat_trdeg hB
    (isLocallyNilpotentSet_of_isLND hB h𝒜) hker

/-- Exact-dimension `AlgEquiv` form of
`LieSubalgebra.exists_algEquiv_mvPolynomial_triangular_of_isLND`, indexed by
`Fin (Algebra.trdeg K B).toNat`. -/
theorem exists_algEquiv_mvPolynomial_toNat_trdeg_triangular_of_isLND
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {𝒜 : LieSubalgebra K (Derivation K B B)} (h𝒜 : IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    ∃ φ : MvPolynomial (Fin (Algebra.trdeg K B).toNat) K ≃ₐ[K] B,
      𝒜.map (Derivation.conjLieEquiv φ.symm).toLieHom ≤
        Derivation.triangularLieSubalgebra K (Fin (Algebra.trdeg K B).toNat) := by
  obtain ⟨φ, hφ⟩ :=
    Derivation.exists_algEquiv_mvPolynomial_toNat_trdeg_triangular hB
      (isLocallyNilpotentSet_of_isLND hB h𝒜) hker
  refine ⟨φ, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  exact hφ D hD

end PolynomialRealizationOfIsLND

end LieSubalgebra

/-! ### 3. Joint-kernel conjugacy invariance and characterization of maximal LND subalgebras -/

namespace Derivation

open _root_.Derivation

section SetKerConj

/-- Over a characteristic-zero field `K`, the joint kernel subalgebra of
`Derivation.triangularLieSubalgebra K (Fin n)` equals `⊥`. -/
@[simp]
theorem setKerSubalgebra_triangularLieSubalgebra (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    setKerSubalgebra
        (triangularLieSubalgebra K (Fin n) :
          Set (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) =
      ⊥ := by
  ext p
  rw [mem_setKerSubalgebra_iff]
  exact forall_mem_triangularLieSubalgebra_apply_eq_zero_iff p

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Membership in `Derivation.setKerSubalgebra` after mapping a Lie subalgebra `ℬ` along
`Derivation.conjLieEquiv e` corresponds to membership of `e.symm b` in
`Derivation.setKerSubalgebra (ℬ : Set _)`. -/
theorem mem_setKerSubalgebra_map_conjLieEquiv_iff (e : A ≃ₐ[R] B)
    (ℬ : LieSubalgebra R (Derivation R A A)) (b : B) :
    b ∈ setKerSubalgebra (ℬ.map (conjLieEquiv e).toLieHom : Set (Derivation R B B)) ↔
      e.symm b ∈ setKerSubalgebra (ℬ : Set (Derivation R A A)) := by
  rw [mem_setKerSubalgebra_iff, mem_setKerSubalgebra_iff]
  refine ⟨fun h D hD ↦ ?_, fun h D' hD' ↦ ?_⟩
  · have hmem : (conjLieEquiv e).toLieHom D ∈ ℬ.map (conjLieEquiv e).toLieHom := by
      rw [LieSubalgebra.mem_map]
      exact ⟨D, hD, rfl⟩
    have h0 := h _ hmem
    rw [LieEquiv.coe_toLieHom, conjLieEquiv_apply, conjAlgEquivOfEquiv_apply] at h0
    exact e.injective (h0.trans (map_zero e).symm)
  · rw [SetLike.mem_coe, LieSubalgebra.mem_map] at hD'
    rcases hD' with ⟨D, hD, rfl⟩
    rw [LieEquiv.coe_toLieHom, conjLieEquiv_apply, conjAlgEquivOfEquiv_apply, h D hD, map_zero]

/-- Mapping a Lie subalgebra `ℬ` along `Derivation.conjLieEquiv e` preserves triviality of
`Derivation.setKerSubalgebra`. -/
theorem setKerSubalgebra_map_conjLieEquiv_eq_bot_iff (e : A ≃ₐ[R] B)
    (ℬ : LieSubalgebra R (Derivation R A A)) :
    setKerSubalgebra (ℬ.map (conjLieEquiv e).toLieHom : Set (Derivation R B B)) = ⊥ ↔
      setKerSubalgebra (ℬ : Set (Derivation R A A)) = ⊥ := by
  rw [setKerSubalgebra_eq_bot_iff, setKerSubalgebra_eq_bot_iff]
  refine ⟨fun h a ha ↦ ?_, fun h b hb ↦ ?_⟩
  · have hea :
        e a ∈ setKerSubalgebra (ℬ.map (conjLieEquiv e).toLieHom : Set (Derivation R B B)) := by
      rw [mem_setKerSubalgebra_map_conjLieEquiv_iff, e.symm_apply_apply]
      exact mem_setKerSubalgebra_iff.mpr ha
    obtain ⟨r, hr⟩ := h (e a) (mem_setKerSubalgebra_iff.mp hea)
    refine ⟨r, e.injective ?_⟩
    rw [e.commutes, hr]
  · have hsymm : e.symm b ∈ setKerSubalgebra (ℬ : Set (Derivation R A A)) :=
      (mem_setKerSubalgebra_map_conjLieEquiv_iff e ℬ b).mp (mem_setKerSubalgebra_iff.mpr hb)
    obtain ⟨r, hr⟩ := h (e.symm b) (mem_setKerSubalgebra_iff.mp hsymm)
    refine ⟨r, ?_⟩
    rw [← e.commutes r, hr, e.apply_symm_apply]

end SetKerConj

end Derivation

namespace LieSubalgebra

open _root_.LieSubalgebra

/-- Algebraic conjugacy between Lie subalgebras of derivations preserves triviality of the joint
kernel subalgebra `Derivation.setKerSubalgebra`. -/
theorem AreAlgConj.setKerSubalgebra_eq_bot_iff {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] {𝒜 ℬ : LieSubalgebra R (Derivation R B B)} (h : AreAlgConj 𝒜 ℬ) :
    Derivation.setKerSubalgebra (𝒜 : Set (Derivation R B B)) = ⊥ ↔
      Derivation.setKerSubalgebra (ℬ : Set (Derivation R B B)) = ⊥ := by
  obtain ⟨σ, rfl⟩ := (areAlgConj_iff 𝒜 ℬ).mp h
  exact Derivation.setKerSubalgebra_map_conjLieEquiv_eq_bot_iff σ ℬ

section MaximalConjugacy

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Over a characteristic-zero field `K`, any maximal Lie subalgebra `𝒜` of locally nilpotent
`K`-derivations of `K[X_0, ..., X_{n-1}]` whose joint kernel subalgebra equals `⊥` is
algebraically conjugate to `Derivation.triangularLieSubalgebra K (Fin n)`. -/
theorem areAlgConj_triangularLieSubalgebra_of_ker_eq_bot
    {𝒜 : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))}
    (hmax : Maximal LieSubalgebra.IsLND 𝒜)
    (hker : Derivation.setKerSubalgebra
      (𝒜 : Set (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = ⊥) :
    AreAlgConj 𝒜 (Derivation.triangularLieSubalgebra K (Fin n)) := by
  have htr : Algebra.trdeg K (MvPolynomial (Fin n) K) = n :=
    Derivation.trdeg_eq_of_algEquiv_mvPolynomial
      (AlgEquiv.refl : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
  have hB : Algebra.trdeg K (MvPolynomial (Fin n) K) < Cardinal.aleph0 := by
    rw [htr]
    exact Cardinal.natCast_lt_aleph0
  obtain ⟨m, φ, hle⟩ := exists_algEquiv_mvPolynomial_triangular_of_isLND hB hmax.prop hker
  have hm : n = m := by
    have hm1 := Derivation.toNat_trdeg_eq_of_algEquiv_mvPolynomial φ
    rw [htr, Cardinal.toNat_natCast] at hm1
    exact hm1
  subst hm
  have hconj_map : AreAlgConj (𝒜.map (Derivation.conjLieEquiv φ.symm).toLieHom) 𝒜 :=
    (areAlgConj_iff _ _).mpr ⟨φ.symm, rfl⟩
  have hmax_map : Maximal LieSubalgebra.IsLND
      (𝒜.map (Derivation.conjLieEquiv φ.symm).toLieHom) :=
    hconj_map.maximal_isLND_iff.mpr hmax
  have heq : 𝒜.map (Derivation.conjLieEquiv φ.symm).toLieHom =
      Derivation.triangularLieSubalgebra K (Fin n) :=
    hmax_map.eq_of_le (isLND_triangularLieSubalgebra K (Fin n)) hle
  exact (heq ▸ hconj_map).symm

/-- Over a characteristic-zero field `K`, a maximal Lie subalgebra `𝒜` of locally nilpotent
`K`-derivations of `K[X_0, ..., X_{n-1}]` is algebraically conjugate to
`Derivation.triangularLieSubalgebra K (Fin n)` if and only if its joint kernel subalgebra equals
`⊥`. -/
theorem areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot
    {𝒜 : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))}
    (hmax : Maximal LieSubalgebra.IsLND 𝒜) :
    AreAlgConj 𝒜 (Derivation.triangularLieSubalgebra K (Fin n)) ↔
      Derivation.setKerSubalgebra
        (𝒜 : Set (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = ⊥ :=
  ⟨fun hconj ↦ hconj.setKerSubalgebra_eq_bot_iff.mpr
    (Derivation.setKerSubalgebra_triangularLieSubalgebra K n),
    areAlgConj_triangularLieSubalgebra_of_ker_eq_bot hmax⟩

end MaximalConjugacy

end LieSubalgebra

/-! ### 4. Freudenburg's First Conjecture and maximality of the triangular Lie subalgebra -/

namespace Derivation

open _root_.Derivation

section FreudenburgConjecture1

/-- Freudenburg's first conjecture in `n` variables over a commutative ring `K`: the triangular
Lie subalgebra `Derivation.triangularLieSubalgebra K (Fin n)` is maximal under inclusion among Lie
subalgebras of locally nilpotent `K`-derivations of `K[X_0, ..., X_{n-1}]`. -/
def FreudenburgConjecture1 (K : Type*) [CommRing K] (n : ℕ) : Prop :=
  Maximal LieSubalgebra.IsLND (triangularLieSubalgebra K (Fin n))

/-- Definitional unfolding of `Derivation.FreudenburgConjecture1`. -/
theorem freudenburgConjecture1_def (K : Type*) [CommRing K] (n : ℕ) :
    FreudenburgConjecture1 K n =
      Maximal LieSubalgebra.IsLND (triangularLieSubalgebra K (Fin n)) := by
  rfl

@[grind =]
theorem freudenburgConjecture1_iff (K : Type*) [CommRing K] (n : ℕ) :
    FreudenburgConjecture1 K n ↔
      Maximal LieSubalgebra.IsLND (triangularLieSubalgebra K (Fin n)) := by
  rfl

/-- Over any characteristic-zero field `K` and any `n : ℕ`, the triangular Lie subalgebra
`Derivation.triangularLieSubalgebra K (Fin n)` is maximal under inclusion among Lie subalgebras of
locally nilpotent `K`-derivations of `K[X_0, ..., X_{n-1}]`. -/
theorem maximal_isLND_triangularLieSubalgebra (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Maximal LieSubalgebra.IsLND (triangularLieSubalgebra K (Fin n)) := by
  obtain ⟨𝒜, hle, h𝒜_max⟩ :=
    LieSubalgebra.exists_le_maximal_isLND (LieSubalgebra.isLND_triangularLieSubalgebra K (Fin n))
  have hker : setKerSubalgebra
      (𝒜 : Set (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rw [← setKerSubalgebra_triangularLieSubalgebra K n]
    exact setKerSubalgebra_antitone hle
  exact (LieSubalgebra.areAlgConj_triangularLieSubalgebra_of_ker_eq_bot
    h𝒜_max hker).maximal_isLND_iff.mp h𝒜_max

/-- Over any characteristic-zero field `K` and any `n : ℕ`, Freudenburg's first conjecture holds:
`Derivation.triangularLieSubalgebra K (Fin n)` is a maximal Lie subalgebra of locally nilpotent
derivations of `K[X_0, ..., X_{n-1}]`. -/
theorem freudenburgConjecture1 (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    FreudenburgConjecture1 K n := by
  rw [freudenburgConjecture1_iff]
  exact maximal_isLND_triangularLieSubalgebra K n

end FreudenburgConjecture1

/-! ### 5. Non-degenerate three-variable witnesses and conjugacy dichotomy -/

section DichotomyWitnesses

/-- The Lie subalgebra of `Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)`
obtained by conjugating `Derivation.triangularLieSubalgebra ℚ (Fin 3)` via the coordinate swap
`MvPolynomial.swapAut 0 2`. -/
noncomputable def swappedTriangularThreeRat :
    LieSubalgebra ℚ (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)) :=
  (triangularLieSubalgebra ℚ (Fin 3)).map
    (conjLieEquiv (MvPolynomial.swapAut (0 : Fin 3) 2)).toLieHom

/-- Definitional unfolding of `Derivation.swappedTriangularThreeRat`. -/
theorem swappedTriangularThreeRat_def :
    swappedTriangularThreeRat =
      (triangularLieSubalgebra ℚ (Fin 3)).map
        (conjLieEquiv (MvPolynomial.swapAut (0 : Fin 3) 2)).toLieHom := by
  rfl

@[simp, grind =]
theorem mem_swappedTriangularThreeRat_iff
    (D : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)) :
    D ∈ swappedTriangularThreeRat ↔
      (conjAlgEquivOfEquiv (MvPolynomial.swapAut (0 : Fin 3) 2) D).IsTriangular := by
  let τ := MvPolynomial.swapAut (R := ℚ) (0 : Fin 3) 2
  have hτ_inv : ∀ p : MvPolynomial (Fin 3) ℚ, τ (τ p) = p := fun p ↦ by
    have h := τ.symm_apply_apply p
    rwa [MvPolynomial.swapAut_symm] at h
  rw [swappedTriangularThreeRat_def, LieSubalgebra.mem_map]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨E, hE, rfl⟩
    have hinv : conjAlgEquivOfEquiv τ ((conjLieEquiv τ).toLieHom E) = E := by
      refine Derivation.ext fun p ↦ ?_
      change τ (τ (E (τ.symm (τ.symm p)))) = E p
      rw [MvPolynomial.swapAut_symm, hτ_inv, hτ_inv]
    rw [hinv]
    exact mem_triangularLieSubalgebra_iff.mp hE
  · refine ⟨conjAlgEquivOfEquiv τ D, mem_triangularLieSubalgebra_iff.mpr h, ?_⟩
    refine Derivation.ext fun p ↦ ?_
    change τ (τ (D (τ.symm (τ.symm p)))) = D p
    rw [MvPolynomial.swapAut_symm, hτ_inv, hτ_inv]

/-- `Derivation.swappedTriangularThreeRat` is algebraically conjugate to
`Derivation.triangularLieSubalgebra ℚ (Fin 3)`. -/
theorem areAlgConj_swappedTriangularThreeRat :
    LieSubalgebra.AreAlgConj swappedTriangularThreeRat (triangularLieSubalgebra ℚ (Fin 3)) := by
  rw [LieSubalgebra.areAlgConj_iff]
  exact ⟨MvPolynomial.swapAut (0 : Fin 3) 2, swappedTriangularThreeRat_def⟩

/-- `Derivation.swappedTriangularThreeRat` is a maximal Lie subalgebra of locally nilpotent
derivations on `ℚ[X_0, X_1, X_2]`. -/
theorem maximal_isLND_swappedTriangularThreeRat :
    Maximal LieSubalgebra.IsLND swappedTriangularThreeRat :=
  areAlgConj_swappedTriangularThreeRat.maximal_isLND_iff.mpr
    (maximal_isLND_triangularLieSubalgebra ℚ 3)

/-- The joint kernel subalgebra of `Derivation.swappedTriangularThreeRat` equals `⊥`. -/
@[simp]
theorem setKerSubalgebra_swappedTriangularThreeRat :
    setKerSubalgebra
        (swappedTriangularThreeRat :
          Set (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))) =
      ⊥ :=
  (LieSubalgebra.areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot
    maximal_isLND_swappedTriangularThreeRat).mp areAlgConj_swappedTriangularThreeRat

/-- `Derivation.swappedTriangularThreeRat` is distinct from
`Derivation.triangularLieSubalgebra ℚ (Fin 3)` (for instance, `X_2 • pderiv 0` lies in the former
and not the latter). -/
theorem swappedTriangularThreeRat_ne_triangular :
    swappedTriangularThreeRat ≠ triangularLieSubalgebra ℚ (Fin 3) := by
  intro heq
  let E₀ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 2
  have hE₀_tri : E₀ ∈ triangularLieSubalgebra ℚ (Fin 3) := by
    rw [mem_triangularLieSubalgebra_iff, isTriangular_iff]
    intro j
    by_cases hj : j = 2
    · subst hj
      rw [smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
      exact Algebra.subset_adjoin
        (Set.mem_image_of_mem MvPolynomial.X (by decide : (0 : Fin 3) < 2))
    · rw [smul_apply, MvPolynomial.pderiv_X_of_ne hj, smul_zero]
      exact Subalgebra.zero_mem _
  let E := (conjLieEquiv (MvPolynomial.swapAut (0 : Fin 3) 2)).toLieHom E₀
  have hE_mem : E ∈ swappedTriangularThreeRat := by
    rw [swappedTriangularThreeRat_def, LieSubalgebra.mem_map]
    exact ⟨E₀, hE₀_tri, rfl⟩
  have hE_tri : E.IsTriangular :=
    mem_triangularLieSubalgebra_iff.mp (heq ▸ hE_mem)
  have hEX0 : E (MvPolynomial.X 0) = MvPolynomial.X 2 := by
    dsimp only [E, E₀]
    rw [LieEquiv.coe_toLieHom, conjLieEquiv_apply, conjAlgEquivOfEquiv_apply,
      MvPolynomial.swapAut_symm, MvPolynomial.swapAut_X_left, smul_apply,
      MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, MvPolynomial.swapAut_X_left]
  have hX2_adjoin := (E.isTriangular_iff).mp hE_tri 0
  have hempty : ({j : Fin 3 | j < 0} : Set (Fin 3)) = ∅ := by
    ext j
    simp
  rw [hEX0, hempty, Set.image_empty, Algebra.adjoin_empty] at hX2_adjoin
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hX2_adjoin
  have h01 := congrArg
    (MvPolynomial.pderiv (2 : Fin 3) :
      Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)) hc
  rw [Derivation.map_algebraMap, MvPolynomial.pderiv_X_self] at h01
  exact zero_ne_one h01

/-- `Derivation.swappedTriangularThreeRat` is a non-abelian Lie algebra. -/
theorem not_isLieAbelian_swappedTriangularThreeRat :
    ¬ IsLieAbelian ↥swappedTriangularThreeRat := by
  intro hAb
  let τ := MvPolynomial.swapAut (R := ℚ) (0 : Fin 3) 2
  let ψ := conjLieEquiv τ
  let A₀ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    MvPolynomial.pderiv 0
  let B₀ : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) • MvPolynomial.pderiv 1
  have hA₀ : A₀ ∈ triangularLieSubalgebra ℚ (Fin 3) :=
    pderiv_mem_triangularLieSubalgebra 0
  have hB₀ : B₀ ∈ triangularLieSubalgebra ℚ (Fin 3) := by
    rw [mem_triangularLieSubalgebra_iff, isTriangular_iff]
    intro j
    by_cases hj : j = 1
    · subst hj
      rw [smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
      exact Algebra.subset_adjoin
        (Set.mem_image_of_mem MvPolynomial.X (by decide : (0 : Fin 3) < 1))
    · rw [smul_apply, MvPolynomial.pderiv_X_of_ne hj, smul_zero]
      exact Subalgebra.zero_mem _
  let u : ↥swappedTriangularThreeRat :=
    ⟨ψ A₀, by rw [swappedTriangularThreeRat_def, LieSubalgebra.mem_map]; exact ⟨A₀, hA₀, rfl⟩⟩
  let v : ↥swappedTriangularThreeRat :=
    ⟨ψ B₀, by rw [swappedTriangularThreeRat_def, LieSubalgebra.mem_map]; exact ⟨B₀, hB₀, rfl⟩⟩
  have huv0 : ⁅u, v⁆ = 0 := hAb.trivial u v
  have hψ_br : ψ ⁅A₀, B₀⁆ = 0 := by
    rw [ψ.map_lie]
    exact congrArg Subtype.val huv0
  have hbr0 : ⁅A₀, B₀⁆ = 0 := ψ.injective (hψ_br.trans (map_zero ψ).symm)
  have h10 := DFunLike.congr_fun hbr0 (MvPolynomial.X 1)
  have h01 : (1 : Fin 3) ≠ 0 := by decide
  rw [commutator_apply, zero_apply] at h10
  dsimp only [A₀, B₀] at h10
  rw [smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne h01, map_zero, sub_zero] at h10
  exact one_ne_zero h10

/-- Joint non-vacuity witness on `ℚ[X_0, X_1, X_2]`: `Derivation.swappedTriangularThreeRat` is a
maximal LND Lie subalgebra with trivial joint kernel, distinct from
`Derivation.triangularLieSubalgebra ℚ (Fin 3)`, algebraically conjugate to it, and non-abelian. -/
theorem swappedTriangularThreeRat_maximal_ker_bot_ne_conj_not_abelian :
    Maximal LieSubalgebra.IsLND swappedTriangularThreeRat ∧
      setKerSubalgebra
          (swappedTriangularThreeRat :
            Set (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))) =
        ⊥ ∧
      swappedTriangularThreeRat ≠ triangularLieSubalgebra ℚ (Fin 3) ∧
      LieSubalgebra.AreAlgConj swappedTriangularThreeRat (triangularLieSubalgebra ℚ (Fin 3)) ∧
      ¬ IsLieAbelian ↥swappedTriangularThreeRat :=
  ⟨maximal_isLND_swappedTriangularThreeRat,
    setKerSubalgebra_swappedTriangularThreeRat,
    swappedTriangularThreeRat_ne_triangular,
    areAlgConj_swappedTriangularThreeRat,
    not_isLieAbelian_swappedTriangularThreeRat⟩

end DichotomyWitnesses

end Derivation

namespace LieSubalgebra

open _root_.LieSubalgebra

/-- Over any characteristic-zero field `K`, there exists a maximal Lie subalgebra `ℳ` of locally
nilpotent `K`-derivations of `K[X_0, X_1, X_2]` whose joint kernel subalgebra is nontrivial
(`≠ ⊥`) and which is not algebraically conjugate to
`Derivation.triangularLieSubalgebra K (Fin 3)`. -/
theorem exists_maximal_isLND_ker_ne_bot_and_not_areAlgConj_three
    (K : Type*) [Field K] [CharZero K] :
    ∃ ℳ : LieSubalgebra K (Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)),
      Maximal LieSubalgebra.IsLND ℳ ∧
      Derivation.setKerSubalgebra
        (ℳ : Set (Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))) ≠ ⊥ ∧
      ¬ AreAlgConj ℳ (Derivation.triangularLieSubalgebra K (Fin 3)) := by
  let D := Derivation.weitzenboeckThree K
  have hD_ln : D.IsLocallyNilpotent := Derivation.isLocallyNilpotent_weitzenboeckDeriv K 0
  have hD_ne : D ≠ 0 := Derivation.weitzenboeckDeriv_ne_zero K 0
  obtain ⟨ℳ, hD_le, hℳ_max⟩ := exists_le_maximal_isLND (isLND_kerSmulLieSubalgebra hD_ln)
  have hnot_conj : ¬ AreAlgConj ℳ (Derivation.triangularLieSubalgebra K (Fin 3)) := by
    intro hconj
    obtain ⟨σ, hℳ_eq⟩ := (areAlgConj_iff _ _).mp hconj
    let D' := Derivation.conjAlgEquivOfEquiv σ.symm D
    have hle :
        Derivation.kerSmulLieSubalgebra D' ≤ Derivation.triangularLieSubalgebra K (Fin 3) := by
      intro E hE
      rw [← Derivation.map_conjLieEquiv_kerSmulLieSubalgebra σ.symm D, mem_map] at hE
      obtain ⟨F, hF, rfl⟩ := hE
      have hF_M : F ∈ ℳ := hD_le hF
      rw [hℳ_eq, mem_map] at hF_M
      obtain ⟨T, hT, rfl⟩ := hF_M
      have hinv : Derivation.conjLieEquiv σ.symm ((Derivation.conjLieEquiv σ).toLieHom T) = T := by
        refine Derivation.ext fun p ↦ ?_
        simp
      rwa [LieEquiv.coe_toLieHom, hinv]
    have hD'_ln : D'.IsLocallyNilpotent :=
      (Derivation.isLocallyNilpotent_conjAlgEquivOfEquiv_iff σ.symm D).mpr hD_ln
    have hD'_ne : D' ≠ 0 := by
      intro h0
      apply hD_ne
      refine Derivation.ext fun p ↦ ?_
      have hp := DFunLike.congr_fun h0 (σ.symm p)
      simp only [D', Derivation.conjAlgEquivOfEquiv_apply, AlgEquiv.symm_symm,
        AlgEquiv.apply_symm_apply, _root_.zero_apply] at hp
      exact σ.symm.injective (hp.trans (map_zero σ.symm).symm)
    have hker_eq := (Derivation.kerSubalgebra_eq_and_exists_smul_pderiv_last hD'_ln hD'_ne hle).1
    let z' := σ (MvPolynomial.X (Fin.last 2))
    let S : Subalgebra K (MvPolynomial (Fin 3) K) :=
      Algebra.adjoin K (insert z' (D.kerSubalgebra : Set (MvPolynomial (Fin 3) K)))
    have hgen : ∀ j : Fin 3, σ (MvPolynomial.X j) ∈ S := by
      intro j
      by_cases hj : j = Fin.last 2
      · subst hj
        exact Algebra.subset_adjoin (Set.mem_insert z' _)
      · have hj_lt : j < Fin.last 2 := Fin.lt_last_iff_ne_last.mpr hj
        have hXj_ker' : MvPolynomial.X j ∈ D'.kerSubalgebra := by
          rw [hker_eq]
          exact Algebra.subset_adjoin (Set.mem_image_of_mem MvPolynomial.X hj_lt)
        have hXj_ker : σ (MvPolynomial.X j) ∈ D.kerSubalgebra := by
          rw [Derivation.mem_kerSubalgebra_iff] at hXj_ker' ⊢
          simp only [D', Derivation.conjAlgEquivOfEquiv_apply, AlgEquiv.symm_symm] at hXj_ker'
          exact σ.symm.injective (hXj_ker'.trans (map_zero σ.symm).symm)
        exact Algebra.subset_adjoin (Set.mem_insert_of_mem z' hXj_ker)
    have hσ_mem : ∀ q : MvPolynomial (Fin 3) K, σ q ∈ S := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r =>
        rw [← MvPolynomial.algebraMap_eq, σ.commutes]
        exact Subalgebra.algebraMap_mem S r
      | add q₁ q₂ hq₁ hq₂ =>
        rw [map_add]
        exact Subalgebra.add_mem S hq₁ hq₂
      | mul_X q₁ j hq₁ =>
        rw [map_mul]
        exact Subalgebra.mul_mem S hq₁ (hgen j)
    have htop : S = ⊤ := eq_top_iff.mpr fun p _ ↦ by
      rw [← σ.apply_symm_apply p]
      exact hσ_mem (σ.symm p)
    exact Derivation.adjoin_kerSubalgebra_weitzenboeckThree_ne_top z' htop
  have hker_ne : Derivation.setKerSubalgebra
      (ℳ : Set (Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))) ≠ ⊥ :=
    fun hker ↦ hnot_conj
      ((areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot hℳ_max).mpr hker)
  exact ⟨ℳ, hℳ_max, hker_ne, hnot_conj⟩

/-- Concrete three-variable witness on `ℚ[X_0, X_1, X_2]` for the nontrivial-kernel, non-conjugate
branch of `LieSubalgebra.areAlgConj_triangularLieSubalgebra_iff_ker_eq_bot`. -/
theorem exists_maximal_isLND_ker_ne_bot_and_not_areAlgConj_three_rat :
    ∃ ℳ : LieSubalgebra ℚ (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
      Maximal LieSubalgebra.IsLND ℳ ∧
      Derivation.setKerSubalgebra
        (ℳ : Set (Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))) ≠ ⊥ ∧
      ¬ AreAlgConj ℳ (Derivation.triangularLieSubalgebra ℚ (Fin 3)) :=
  exists_maximal_isLND_ker_ne_bot_and_not_areAlgConj_three ℚ

end LieSubalgebra

end Papers.arxiv_2002_02745
