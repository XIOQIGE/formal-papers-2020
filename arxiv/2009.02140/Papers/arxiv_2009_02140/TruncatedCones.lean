module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Curran, Leo Goldmakher,
   "Khovanskii's theorem and effective results on sumset structure", arXiv:2009.02140
   (Discrete Analysis 2021:27, DOI 10.19086/da.28814), https://arxiv.org/abs/2009.02140.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetPolynomial
public import Papers.arxiv_2009_02140.LiftedCone

import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Cone Decompositions and Multi-Cone Intersections

This module formalizes the basis extraction for $(d + 2)$-element lattice-generating subsets of
$\mathbb{Z}^d$, the basis cone $\Gamma$, truncated cones $C_k$, shifted truncated cones $A_{j, h}$,
quotient order $N$, cone-intersection generator $\bm{w}$, phase-transition threshold $H$, lifted
infinite cones $\widetilde{\Gamma}$ and $\widetilde{A}_j$, and the multi-cone and pairwise
truncated-cone intersection formulas from Section 6 of Michael J. Curran and Leo Goldmakher,
*Khovanskii's Theorem and Effective Results on Sumset Structure* (`arXiv:2009.02140`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.one_le_of_card_eq_add_two`,
  `Papers.arxiv_2009_02140.exists_basis_decomp_of_card_eq_add_two`: positivity of $d$ and
  extraction of $A = \{0, \bm{v}_0, \bm{v}_1, \dots, \bm{v}_d\}$ with $\mathbb{R}$-linearly
  independent basis $B = (\bm{v}_1, \dots, \bm{v}_d)$.
- `Papers.arxiv_2009_02140.basisCone`, `Papers.arxiv_2009_02140.basisLattice`,
  `Papers.arxiv_2009_02140.truncatedCone`, `Papers.arxiv_2009_02140.shiftedTruncatedCone`,
  `Papers.arxiv_2009_02140.card_truncatedCone_of_nonneg`: cone $\Gamma$, lattice
  $\mathrm{span}_{\mathbb{Z}} B$, truncated cones $C_k$, shifted cones $A_{j, h}$, and
  $|C_k| = \binom{k + d}{d}$.
- `Papers.arxiv_2009_02140.quotientOrder`, `Papers.arxiv_2009_02140.relationCoeffs`,
  `Papers.arxiv_2009_02140.coneInterGen`, `Papers.arxiv_2009_02140.phaseTransitionH`,
  `Papers.arxiv_2009_02140.phaseTransitionH_eq_max`: order $N$ of $\bm{v}_0$ modulo
  $\mathrm{span}_{\mathbb{Z}} B$, generator $\bm{w}$ of $\Gamma \cap (N\bm{v}_0 + \Gamma)$, and
  disjointness threshold $H$.
- `Papers.arxiv_2009_02140.liftedBasisCone`, `Papers.arxiv_2009_02140.liftedShiftedCone`,
  `Papers.arxiv_2009_02140.inf'_shiftedTruncatedCone_eq_inter_min'_max'`,
  `Papers.arxiv_2009_02140.shiftedTruncatedCone_inter_add_mul`: lifted cones and explicit
  multi-cone and pairwise intersection formulas.

## Source correspondence

- Section 6 and Eq. (20): `one_le_of_card_eq_add_two`, `exists_basis_decomp_of_card_eq_add_two`,
  `basisCone`, `basisLattice`, `truncatedCone`, `truncatedCone_of_neg`,
  `card_truncatedCone_of_nonneg`, `shiftedTruncatedCone`,
  `nsmul_insert_zero_insert_eq_biUnion_shiftedTruncatedCone`, `quotientOrder`, `coneInterGen`,
  `basisCone_inter_vadd_eq`, `phaseTransitionH`.
- Eqs. (24)–(26): `liftedBasisCone`, `liftedShiftedCone`, `mem_liftedShiftedCone_height_iff`,
  `shiftedTruncatedCone_eq_fst_image_liftedShiftedCone`,
  `iInter_liftedShiftedCone_eq_inter_min'_max'`.
- Lemma 6.1: `inf'_shiftedTruncatedCone_eq_inter_min'_max'`.
- Lemma 6.2 and Eq. (27): `phaseTransitionH_eq_max`, `shiftedTruncatedCone_inter_add_mul`.
-/

public section

namespace Papers.arxiv_2009_02140

open scoped Finset Pointwise

/-! ### 1. Basis Extraction for $(d + 2)$-Element Lattice-Generating Subsets -/

/-- Any subset $A \subseteq \mathbb{Z}^d$ of cardinality $d + 2$ satisfies $1 \le d$. -/
theorem one_le_of_card_eq_add_two {d : ℕ} {A : Finset (Fin d → ℤ)} (hcard : #A = d + 2) :
    1 ≤ d := by
  by_contra hd; obtain rfl : d = 0 := by omega
  have hle := Finset.card_le_univ A; rw [Fintype.card_unique] at hle; omega

/-- Every $(d + 2)$-element subset $A \subseteq \mathbb{Z}^d$ containing $0$ and generating
$\mathbb{Z}^d$ decomposes as $A = \{0, \bm{v}_0, \bm{v}_1, \dots, \bm{v}_d\}$ with an
$\mathbb{R}$-linearly independent basis $B$ and $\bm{v}_0 \notin \mathrm{range}(B) \cup \{0\}$. -/
theorem exists_basis_decomp_of_card_eq_add_two {d : ℕ} {A : Finset (Fin d → ℤ)}
    (hcard : #A = d + 2) (h0 : (0 : Fin d → ℤ) ∈ A)
    (hspan : AddSubgroup.closure (A : Set (Fin d → ℤ)) = ⊤) :
    ∃ (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ),
      Function.Injective B ∧ LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)) ∧
      A = insert 0 (insert v₀ (Finset.univ.image B)) ∧
      (0 : Fin d → ℤ) ∉ insert v₀ (Finset.univ.image B) ∧ v₀ ∉ Finset.univ.image B := by
  classical
  let A' : Finset (Fin d → ℤ) := A.erase 0
  have hcardA' : #A' = d + 1 := by rw [Finset.card_erase_of_mem h0, hcard]; omega
  have hspanA' : AddSubgroup.closure (A' : Set (Fin d → ℤ)) = ⊤ := by
    rw [eq_top_iff, ← hspan, AddSubgroup.closure_le]; intro a ha
    by_cases ha0 : a = 0; · subst ha0; exact zero_mem _
    · exact AddSubgroup.subset_closure (Finset.mem_erase.mpr ⟨ha0, ha⟩)
  let S : Set (Fin d → ℝ) := LatticePolytope.intCast '' (A' : Set (Fin d → ℤ))
  have hspanS : Submodule.span ℝ S = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hint : ∀ z : Fin d → ℤ, LatticePolytope.intCast z ∈ Submodule.span ℝ S := fun z ↦ by
      refine AddSubgroup.closure_induction
        (fun a ha ↦ Submodule.subset_span (Set.mem_image_of_mem _ ha))
        (by rw [LatticePolytope.intCast_zero]; exact zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [LatticePolytope.intCast_add]; exact add_mem hx hy)
        (fun x _ hx ↦ ?_) (hspanA' ▸ trivial : z ∈ AddSubgroup.closure (A' : Set _))
      rw [show LatticePolytope.intCast (-x) = -LatticePolytope.intCast x by
        ext i; simp [LatticePolytope.intCast_apply]]; exact neg_mem hx
    rw [show v = ∑ i : Fin d, v i • LatticePolytope.intCast (Pi.single i (1 : ℤ)) by
      ext j; simp [LatticePolytope.intCast_apply, Pi.single_apply]]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ (v i) (hint (Pi.single i 1))
  obtain ⟨s, hsS, hspan_s, hlin_s⟩ := exists_linearIndependent ℝ S
  let bS : Module.Basis s ℝ (Fin d → ℝ) :=
    Module.Basis.mk hlin_s (by rw [Subtype.range_coe, hspan_s.trans hspanS])
  let Bset : Finset (Fin d → ℤ) := A'.filter fun v ↦ LatticePolytope.intCast v ∈ s
  have hsubB : Bset ⊆ A' := Finset.filter_subset _ A'
  let eBs : Bset ≃ s :=
    { toFun := fun v ↦ ⟨LatticePolytope.intCast v.1, (Finset.mem_filter.mp v.2).2⟩
      invFun := fun y ↦ ⟨(hsS y.2).choose, Finset.mem_filter.mpr
        ⟨(hsS y.2).choose_spec.1, (hsS y.2).choose_spec.2.symm ▸ y.2⟩⟩
      left_inv := fun v ↦ Subtype.ext <|
        LatticePolytope.intCast_injective (hsS (Finset.mem_filter.mp v.2).2).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (hsS y.2).choose_spec.2 }
  let _ : Fintype s := Fintype.ofEquiv Bset eBs
  have hcardB : #Bset = d := by
    have hfr := (Module.finrank_eq_card_basis bS).symm
    rw [Module.finrank_fin_fun] at hfr; rw [← Fintype.card_coe, Fintype.card_congr eBs, hfr]
  obtain ⟨v₀, hv₀_sdiff⟩ := Finset.card_eq_one.mp
    (show #(A' \ Bset) = 1 by rw [Finset.card_sdiff_of_subset hsubB, hcardA', hcardB]; omega)
  obtain ⟨hv₀A', hv₀B⟩ := Finset.mem_sdiff.mp (hv₀_sdiff ▸ Finset.mem_singleton_self v₀)
  let eFin : Fin d ≃ Bset :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe Bset).trans hcardB)).symm
  let B : Fin d → Fin d → ℤ := fun i ↦ (eFin i).1
  have himgB : Finset.univ.image B = Bset := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, B]
    exact ⟨by rintro ⟨i, rfl⟩; exact (eFin i).2, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by simp⟩⟩
  have hA'_eq : A' = insert v₀ Bset := by
    ext x; by_cases hxB : x ∈ Bset; · simp [hxB, hsubB hxB]
    · rw [show (x ∈ A') ↔ x ∈ A' \ Bset from ⟨fun hx ↦ Finset.mem_sdiff.mpr ⟨hx, hxB⟩,
        fun hx ↦ (Finset.mem_sdiff.mp hx).1⟩, hv₀_sdiff]; simp [hxB]
  refine ⟨v₀, B, fun i j hij ↦ eFin.injective (Subtype.ext hij),
    hlin_s.comp (eBs ∘ eFin) (eBs.injective.comp eFin.injective),
    by rw [himgB, ← hA'_eq]; exact (Finset.insert_erase h0).symm, ?_, himgB ▸ hv₀B⟩
  rw [himgB, Finset.mem_insert]; rintro (h0v | h0B)
  · exact (Finset.mem_erase.mp hv₀A').1 h0v.symm
  · exact (Finset.mem_erase.mp (hsubB h0B)).1 rfl

/-! ### 2. Basis Cones, Basis Lattices, and Truncated Cones -/

/-- The $\mathbb{N}$-cone $\Gamma = \mathrm{span}_{\mathbb{N}}\{\bm{v}_1, \dots, \bm{v}_d\}$. -/
def basisCone {d : ℕ} (B : Fin d → Fin d → ℤ) : AddSubmonoid (Fin d → ℤ) :=
  AddSubmonoid.closure (Set.range B)

/-- Definitional characterization of `basisCone`. -/
theorem basisCone_def {d : ℕ} (B : Fin d → Fin d → ℤ) :
    basisCone B = AddSubmonoid.closure (Set.range B) := by rfl

/-- Explicit $\mathbb{N}$-linear combination characterization of `basisCone B`. -/
theorem mem_basisCone_iff {d : ℕ} {B : Fin d → Fin d → ℤ} {x : Fin d → ℤ} :
    x ∈ basisCone B ↔ ∃ n : Fin d → ℕ, x = ∑ i, n i • B i := by
  refine ⟨fun hx ↦ AddSubmonoid.closure_induction ?_ ⟨0, by simp⟩ ?_ hx, fun ⟨n, hn⟩ ↦
    hn ▸ sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _⟩
  · rintro _ ⟨i, rfl⟩; refine ⟨Pi.single i 1, ?_⟩
    rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]; simp
  · rintro _ _ _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨n₁ + n₂, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib]⟩

/-- The sublattice $\mathrm{span}_{\mathbb{Z}}\{\bm{v}_1, \dots, \bm{v}_d\} \le \mathbb{Z}^d$. -/
def basisLattice {d : ℕ} (B : Fin d → Fin d → ℤ) : AddSubgroup (Fin d → ℤ) :=
  AddSubgroup.closure (Set.range B)

/-- Definitional characterization of `basisLattice`. -/
theorem basisLattice_def {d : ℕ} (B : Fin d → Fin d → ℤ) :
    basisLattice B = AddSubgroup.closure (Set.range B) := by rfl

/-- Explicit $\mathbb{Z}$-linear combination characterization of `basisLattice B`. -/
theorem mem_basisLattice_iff {d : ℕ} {B : Fin d → Fin d → ℤ} {x : Fin d → ℤ} :
    x ∈ basisLattice B ↔ ∃ c : Fin d → ℤ, x = ∑ i, c i • B i := by
  refine ⟨fun hx ↦ AddSubgroup.closure_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx, fun ⟨c, hc⟩ ↦
    hc ▸ sum_mem fun i _ ↦ zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _⟩
  · rintro _ ⟨i, rfl⟩; refine ⟨Pi.single i 1, ?_⟩
    rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]; simp
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]⟩
  · rintro _ _ ⟨c, rfl⟩
    exact ⟨-c, by simp only [Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib]⟩

/-- Every element of `basisCone B` belongs to `basisLattice B`. -/
theorem mem_basisLattice_of_mem_basisCone {d : ℕ} {B : Fin d → Fin d → ℤ} {x : Fin d → ℤ}
    (hx : x ∈ basisCone B) : x ∈ basisLattice B := by
  obtain ⟨n, rfl⟩ := mem_basisCone_iff.mp hx
  exact mem_basisLattice_iff.mpr ⟨fun i ↦ (n i : ℤ), by simp only [natCast_zsmul]⟩

/-- Integer coordinate uniqueness with respect to an $\mathbb{R}$-linearly independent tuple $B$. -/
theorem zsmul_basis_injective {d : ℕ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    Function.Injective (fun c : Fin d → ℤ ↦ ∑ i, c i • B i) := by
  intro c₁ c₂ heq
  have hR : ∑ i : Fin d, (c₁ i : ℝ) • LatticePolytope.intCast (B i) =
      ∑ i : Fin d, (c₂ i : ℝ) • LatticePolytope.intCast (B i) := by
    ext j; have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LatticePolytope.intCast_apply] at hj ⊢; exact_mod_cast hj
  have hfun := (Fintype.linearIndependent_iff.mp hB) (fun i ↦ (c₁ i : ℝ) - (c₂ i : ℝ))
    (by simp only [sub_smul, Finset.sum_sub_distrib, hR, sub_self])
  ext i; exact_mod_cast sub_eq_zero.mp (hfun i)

/-- The truncated cone $C_k = \{\sum_i n_i \bm{v}_i : n_i \in \mathbb{N},\, \sum_i n_i \le k\}$
for $k \ge 0$, and $\varnothing$ for $k < 0$. -/
def truncatedCone {d : ℕ} (B : Fin d → Fin d → ℤ) (k : ℤ) : Finset (Fin d → ℤ) :=
  if k < 0 then ∅
  else ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k.toNat + 1)).filter
    fun n ↦ ∑ i, n i ≤ k.toNat).image fun n ↦ ∑ i, n i • B i

/-- Definitional characterization of `truncatedCone`. -/
theorem truncatedCone_def {d : ℕ} (B : Fin d → Fin d → ℤ) (k : ℤ) :
    truncatedCone B k = if k < 0 then ∅
      else ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k.toNat + 1)).filter
        fun n ↦ ∑ i, n i ≤ k.toNat).image fun n ↦ ∑ i, n i • B i := by rfl

/-- Membership characterization of `truncatedCone B k` for all $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem mem_truncatedCone {d : ℕ} {B : Fin d → Fin d → ℤ} {k : ℤ}
    {x : Fin d → ℤ} :
    x ∈ truncatedCone B k ↔ ∃ n : Fin d → ℕ, ((∑ i, n i : ℕ) : ℤ) ≤ k ∧ x = ∑ i, n i • B i := by
  rw [truncatedCone_def]; split_ifs with hk
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨n, hn, _⟩; have := Nat.cast_nonneg (α := ℤ) (∑ i, n i); omega
  · have hk0 : 0 ≤ k := not_lt.mp hk
    simp only [Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, ⟨_, hsum⟩, rfl⟩
      have hc : ((∑ i, n i : ℕ) : ℤ) ≤ (k.toNat : ℤ) := by exact_mod_cast hsum
      exact ⟨n, by rwa [Int.toNat_of_nonneg hk0] at hc, rfl⟩
    · rintro ⟨n, hsum, rfl⟩
      have hsn : ∑ i, n i ≤ k.toNat := by
        have h1 : ((∑ i, n i : ℕ) : ℤ) ≤ (k.toNat : ℤ) := by rwa [Int.toNat_of_nonneg hk0]
        exact_mod_cast h1
      exact ⟨n, ⟨fun i ↦ Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsn),
        hsn⟩, rfl⟩

/-- `truncatedCone B k` is empty whenever $k < 0$. -/
@[simp] theorem truncatedCone_of_neg {d : ℕ} (B : Fin d → Fin d → ℤ) {k : ℤ} (hk : k < 0) :
    truncatedCone B k = ∅ := by simp [truncatedCone_def, hk]

/-- At height $0$, `truncatedCone B 0 = {0}`. -/
@[simp] theorem truncatedCone_zero {d : ℕ} (B : Fin d → Fin d → ℤ) :
    truncatedCone B 0 = {0} := by
  ext x; rw [mem_truncatedCone, Finset.mem_singleton]
  refine ⟨?_, fun hx ↦ ⟨0, by simp, by simp [hx]⟩⟩
  rintro ⟨n, hn, rfl⟩; have h0 : ∑ j, n j = 0 := by omega
  have hn0 : ∀ i, n i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h0.le)
  simp [hn0]

/-- Every element of `truncatedCone B k` lies in `basisCone B`. -/
theorem mem_basisCone_of_mem_truncatedCone {d : ℕ} {B : Fin d → Fin d → ℤ} {k : ℤ}
    {x : Fin d → ℤ} (hx : x ∈ truncatedCone B k) : x ∈ basisCone B := by
  obtain ⟨n, _, rfl⟩ := mem_truncatedCone.mp hx; exact mem_basisCone_iff.mpr ⟨n, rfl⟩

/-- Exact binomial cardinality $|C_k| = \binom{k + d}{d}$ for linearly independent $B$. -/
@[simp] theorem card_truncatedCone_of_nonneg {d : ℕ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (k : ℕ) :
    #(truncatedCone B (k : ℤ)) = (k + d).choose d := by
  let S : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter fun n ↦ ∑ i, n i ≤ k
  have htc : truncatedCone B (k : ℤ) = S.image (fun n ↦ ∑ i, n i • B i) := by
    simp [truncatedCone_def, S]
  have hinj : Function.Injective (fun n : Fin d → ℕ ↦ ∑ i, n i • B i) := fun n₁ n₂ heq ↦ by
    have hZ := @zsmul_basis_injective d B hB (fun i ↦ (n₁ i : ℤ)) (fun i ↦ (n₂ i : ℤ))
      (by simpa only [natCast_zsmul] using heq)
    ext i; exact_mod_cast congrFun hZ i
  rw [htc, Finset.card_image_of_injective _ hinj, ← Finset.card_weightSimplex d k]
  refine Finset.card_bij (fun n _ ↦ Fin.cons (k - ∑ i, n i) n)
    (fun n hn ↦ by
      have := (Finset.mem_filter.mp hn).2; rw [Finset.mem_weightSimplex, Fin.sum_cons]; omega)
    (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq i.succ) fun u hu ↦ ?_
  rw [Finset.mem_weightSimplex, Fin.sum_univ_succ] at hu
  have hsum : ∑ i : Fin d, u i.succ ≤ k := by omega
  refine ⟨Fin.tail u, ?_, funext fun j ↦ Fin.cases ?_ (fun _ ↦ by simp [Fin.tail]) j⟩
  · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.tail]
    exact ⟨fun i ↦ Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum), hsum⟩
  · simp only [Fin.cons_zero, Fin.tail]; omega

/-- Integer-height cardinality of `truncatedCone B k` for $0 \le k$. -/
theorem card_truncatedCone_of_int_nonneg {d : ℕ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) {k : ℤ} (hk : 0 ≤ k) :
    #(truncatedCone B k) = (k.toNat + d).choose d := by
  conv_lhs => rw [← Int.toNat_of_nonneg hk]
  exact card_truncatedCone_of_nonneg hB k.toNat

/-- The shifted truncated cone $A_{j, h} = j \bm{v}_0 + C_{h - j}$. -/
def shiftedTruncatedCone {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) (j h : ℕ) :
    Finset (Fin d → ℤ) :=
  (j • v₀) +ᵥ truncatedCone B ((h : ℤ) - (j : ℤ))

/-- Definitional characterization of `shiftedTruncatedCone`. -/
theorem shiftedTruncatedCone_def {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) (j h : ℕ) :
    shiftedTruncatedCone v₀ B j h = (j • v₀) +ᵥ truncatedCone B ((h : ℤ) - (j : ℤ)) := by rfl

/-- Membership characterization of `shiftedTruncatedCone`. -/
@[simp, grind =] theorem mem_shiftedTruncatedCone {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ} {j h : ℕ} {x : Fin d → ℤ} :
    x ∈ shiftedTruncatedCone v₀ B j h ↔ x - j • v₀ ∈ truncatedCone B ((h : ℤ) - (j : ℤ)) := by
  rw [shiftedTruncatedCone_def, Finset.mem_vadd_finset]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa [vadd_eq_add] using hy,
    fun hx ↦ ⟨x - j • v₀, hx, by simp [vadd_eq_add]⟩⟩

/-- When $h < j$, `shiftedTruncatedCone v₀ B j h` is empty. -/
@[simp] theorem shiftedTruncatedCone_of_lt {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ)
    {j h : ℕ} (hlt : h < j) : shiftedTruncatedCone v₀ B j h = ∅ := by
  rw [shiftedTruncatedCone_def, truncatedCone_of_neg B (by omega), Finset.vadd_finset_empty]

/-- At $j = 0$, `shiftedTruncatedCone v₀ B 0 h = truncatedCone B h`. -/
@[simp] theorem shiftedTruncatedCone_zero_left {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ)
    (h : ℕ) : shiftedTruncatedCone v₀ B 0 h = truncatedCone B (h : ℤ) := by
  ext x; rw [mem_shiftedTruncatedCone, zero_smul, sub_zero, Int.natCast_zero, sub_zero]

/-- Cardinality of `shiftedTruncatedCone v₀ B j h` equals `#(truncatedCone B (h - j))`. -/
@[simp] theorem card_shiftedTruncatedCone {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ)
    (j h : ℕ) :
    #(shiftedTruncatedCone v₀ B j h) = #(truncatedCone B ((h : ℤ) - (j : ℤ))) := by
  rw [shiftedTruncatedCone_def, Finset.vadd_finset_def]
  exact Finset.card_image_of_injective _ (add_right_injective _)

/-! ### 3. Quotient Order $N$, Cone-Intersection Generator $\bm{w}$, and Threshold $H$ -/

/-- The additive order $N$ of $\bm{v}_0$ in $\mathbb{Z}^d / \mathrm{span}_{\mathbb{Z}} B$. -/
noncomputable def quotientOrder {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) : ℕ :=
  addOrderOf (QuotientAddGroup.mk v₀ : (Fin d → ℤ) ⧸ basisLattice B)

/-- Definitional characterization of `quotientOrder`. -/
theorem quotientOrder_def {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) :
    quotientOrder v₀ B =
      addOrderOf (QuotientAddGroup.mk v₀ : (Fin d → ℤ) ⧸ basisLattice B) := by rfl

/-- $N \bm{v}_0$ belongs to `basisLattice B`. -/
theorem nsmul_quotientOrder_mem_basisLattice {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) :
    quotientOrder v₀ B • v₀ ∈ basisLattice B := by
  rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_nsmul]
  exact addOrderOf_nsmul_eq_zero _

/-- A natural multiple $k \bm{v}_0$ lies in `basisLattice B` iff `quotientOrder v₀ B ∣ k`. -/
theorem nsmul_mem_basisLattice_iff_dvd {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) (k : ℕ) :
    k • v₀ ∈ basisLattice B ↔ quotientOrder v₀ B ∣ k := by
  rw [quotientOrder_def, addOrderOf_dvd_iff_nsmul_eq_zero,
    ← QuotientAddGroup.mk'_apply, ← map_nsmul, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]

/-- When $B$ is $\mathbb{R}$-linearly independent, `0 < quotientOrder v₀ B`. -/
theorem quotientOrder_pos {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    0 < quotientOrder v₀ B := by
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of B
  let MR : Matrix (Fin d) (Fin d) ℝ := M.map (Int.castRingHom ℝ)
  have hrow : MR.row = fun i ↦ LatticePolytope.intCast (B i) := by
    ext i j; simp [MR, M, Matrix.row, LatticePolytope.intCast_apply]
  have hdetR : MR.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det MR).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp (hrow ▸ hB))).ne_zero
  have hdetZ : M.det ≠ 0 := fun h0 ↦ hdetR <| by
    have hmap : MR.det = (M.det : ℝ) := by
      simpa [MR] using (RingHom.map_det (Int.castRingHom ℝ) M).symm
    simp [hmap, h0]
  have hadj : Matrix.vecMul (Matrix.vecMul v₀ M.adjugate) M = M.det • v₀ := by
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hdet_mem : M.det • v₀ ∈ basisLattice B := by
    refine mem_basisLattice_iff.mpr ⟨Matrix.vecMul v₀ M.adjugate, ?_⟩
    rw [← hadj]; ext j; simp [M, Matrix.vecMul, dotProduct]
  have hnat_mem : M.det.natAbs • v₀ ∈ basisLattice B := by
    have hz : (M.det.natAbs : ℤ) • v₀ ∈ basisLattice B := by
      rcases Int.natAbs_eq M.det with hpos | hneg
      · exact hpos ▸ hdet_mem
      · have := neg_mem hdet_mem; rwa [hneg, neg_zsmul, neg_neg] at this
    simpa only [natCast_zsmul] using hz
  rw [quotientOrder_def, addOrderOf_pos_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hdetZ, ?_⟩
  rwa [← QuotientAddGroup.mk'_apply, ← map_nsmul, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]

/-- If `shiftedTruncatedCone v₀ B j₁ h` and `shiftedTruncatedCone v₀ B j₂ h` are not disjoint,
then $j_1 \equiv j_2 \pmod{N}$. -/
theorem modEq_quotientOrder_of_not_disjoint_shiftedTruncatedCone {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ} {j₁ j₂ h : ℕ}
    (hnd : ¬ Disjoint (shiftedTruncatedCone v₀ B j₁ h) (shiftedTruncatedCone v₀ B j₂ h)) :
    j₁ ≡ j₂ [MOD quotientOrder v₀ B] := by
  have haux : ∀ {a b : ℕ}, a ≤ b →
      ¬ Disjoint (shiftedTruncatedCone v₀ B a h) (shiftedTruncatedCone v₀ B b h) →
      a ≡ b [MOD quotientOrder v₀ B] := by
    intro a b hab hnd'
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hnd'
    have hsub := sub_mem (mem_basisLattice_of_mem_basisCone
      (mem_basisCone_of_mem_truncatedCone (mem_shiftedTruncatedCone.mp hx₁)))
      (mem_basisLattice_of_mem_basisCone
        (mem_basisCone_of_mem_truncatedCone (mem_shiftedTruncatedCone.mp hx₂)))
    have heq : (x - a • v₀) - (x - b • v₀) = (b - a) • v₀ := by
      have hadd : (b - a) • v₀ + a • v₀ = b • v₀ := by rw [← add_nsmul, Nat.sub_add_cancel hab]
      calc (x - a • v₀) - (x - b • v₀) = b • v₀ - a • v₀ := by abel
        _ = (b - a) • v₀ := (eq_sub_of_add_eq hadd).symm
    rw [heq] at hsub
    exact (Nat.modEq_iff_dvd' hab).mpr ((nsmul_mem_basisLattice_iff_dvd v₀ B _).mp hsub)
  rcases le_total j₁ j₂ with hle | hge
  · exact haux hle hnd
  · exact (haux hge fun hd ↦ hnd hd.symm).symm

/-- Integer coordinates $c$ satisfying $N \bm{v}_0 = \sum_{i=1}^d c_i \bm{v}_i$. -/
noncomputable def relationCoeffs {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) : Fin d → ℤ :=
  (mem_basisLattice_iff.mp (nsmul_quotientOrder_mem_basisLattice v₀ B)).choose

/-- Definitional characterization of `relationCoeffs`. -/
theorem relationCoeffs_def {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) :
    relationCoeffs v₀ B =
      (mem_basisLattice_iff.mp (nsmul_quotientOrder_mem_basisLattice v₀ B)).choose := by rfl

/-- Fundamental relation $N \bm{v}_0 = \sum_{i=1}^d c_i \bm{v}_i$. -/
theorem nsmul_quotientOrder_eq_sum_relationCoeffs {d : ℕ} (v₀ : Fin d → ℤ)
    (B : Fin d → Fin d → ℤ) :
    quotientOrder v₀ B • v₀ = ∑ i, relationCoeffs v₀ B i • B i :=
  (mem_basisLattice_iff.mp (nsmul_quotientOrder_mem_basisLattice v₀ B)).choose_spec

/-- Uniqueness of `relationCoeffs` when $B$ is $\mathbb{R}$-linearly independent. -/
theorem relationCoeffs_eq_of_sum_eq {d : ℕ} {v₀ : Fin d → ℤ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) {c : Fin d → ℤ}
    (hc : quotientOrder v₀ B • v₀ = ∑ i, c i • B i) : relationCoeffs v₀ B = c :=
  zsmul_basis_injective hB ((nsmul_quotientOrder_eq_sum_relationCoeffs v₀ B).symm.trans hc)

/-- The generator $\bm{w} = \sum_i \max(0, c_i) \bm{v}_i$ of $\Gamma \cap (N\bm{v}_0 + \Gamma)$. -/
noncomputable def coneInterGen {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) : Fin d → ℤ :=
  ∑ i, (max 0 (relationCoeffs v₀ B i)).toNat • B i

/-- Definitional characterization of `coneInterGen`. -/
theorem coneInterGen_def {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) :
    coneInterGen v₀ B = ∑ i, (max 0 (relationCoeffs v₀ B i)).toNat • B i := by rfl

/-- `coneInterGen v₀ B` lies in `basisCone B`. -/
theorem coneInterGen_mem_basisCone {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) :
    coneInterGen v₀ B ∈ basisCone B :=
  mem_basisCone_iff.mpr ⟨fun i ↦ (max 0 (relationCoeffs v₀ B i)).toNat, rfl⟩

private lemma inter_coords_iff {d : ℕ} {v₀ : Fin d → ℤ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (n m : Fin d → ℕ) :
    (∑ i, n i • B i = quotientOrder v₀ B • v₀ + ∑ i, m i • B i) ↔
      ∃ k : Fin d → ℕ, (∀ i, n i = (max 0 (relationCoeffs v₀ B i)).toNat + k i) ∧
        (∀ i, m i = (max 0 (-relationCoeffs v₀ B i)).toNat + k i) := by
  let c := relationCoeffs v₀ B
  have hsum_eq : quotientOrder v₀ B • v₀ + ∑ i, m i • B i = ∑ i, (c i + (m i : ℤ)) • B i := by
    rw [nsmul_quotientOrder_eq_sum_relationCoeffs v₀ B, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_zsmul, natCast_zsmul]
  rw [hsum_eq, show (∑ i, n i • B i) = ∑ i, (n i : ℤ) • B i by simp only [natCast_zsmul],
    (zsmul_basis_injective hB).eq_iff, funext_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ n i - (max 0 (c i)).toNat, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨k, hnk, hmk⟩ i ↦ ?_⟩
  · have hi := h i; dsimp only [c] at hi ⊢; omega
  · have hi := h i; dsimp only [c] at hi ⊢; omega
  · have hni := hnk i; have hmi := hmk i; dsimp only [c] at hni hmi ⊢; omega

/-- Explicit intersection identity $\Gamma \cap (N \bm{v}_0 + \Gamma) = \bm{w} + \Gamma$. -/
theorem basisCone_inter_vadd_eq {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    (basisCone B : Set (Fin d → ℤ)) ∩
        ((quotientOrder v₀ B • v₀) +ᵥ (basisCone B : Set (Fin d → ℤ))) =
      coneInterGen v₀ B +ᵥ (basisCone B : Set (Fin d → ℤ)) := by
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_vadd_set, vadd_eq_add,
    mem_basisCone_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨n, rfl⟩, _, ⟨m, rfl⟩, hnm⟩
    obtain ⟨k, hnk, _⟩ := (inter_coords_iff hB n m).mp hnm.symm
    refine ⟨∑ i, k i • B i, ⟨k, rfl⟩, ?_⟩
    rw [coneInterGen_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_nsmul, ← hnk i]
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    let n : Fin d → ℕ := fun i ↦ (max 0 (relationCoeffs v₀ B i)).toNat + k i
    let m : Fin d → ℕ := fun i ↦ (max 0 (-relationCoeffs v₀ B i)).toNat + k i
    have hnm := (inter_coords_iff hB n m).mpr ⟨k, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hwn : coneInterGen v₀ B + ∑ i, k i • B i = ∑ i, n i • B i := by
      rw [coneInterGen_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_nsmul ..).symm
    exact ⟨⟨n, hwn⟩, ∑ i, m i • B i, ⟨m, rfl⟩, hnm.symm.trans hwn.symm⟩

/-- Candidate thresholds $\ell$ below which all $A_{j, h}$ are pairwise disjoint. -/
def phaseTransitionSet {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) : Set ℕ :=
  {ℓ : ℕ | ∀ h < ℓ, ∀ j j' : ℕ, j ≠ j' →
    Disjoint (shiftedTruncatedCone v₀ B j h) (shiftedTruncatedCone v₀ B j' h)}

/-- Definitional characterization of `phaseTransitionSet`. -/
theorem phaseTransitionSet_def {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) :
    phaseTransitionSet v₀ B = {ℓ : ℕ | ∀ h < ℓ, ∀ j j' : ℕ, j ≠ j' →
      Disjoint (shiftedTruncatedCone v₀ B j h) (shiftedTruncatedCone v₀ B j' h)} := by rfl

/-- The phase-transition threshold $H = \sup(\mathrm{phaseTransitionSet}\, \bm{v}_0\, B)$. -/
noncomputable def phaseTransitionH {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) : ℕ :=
  sSup (phaseTransitionSet v₀ B)

/-- Definitional characterization of `phaseTransitionH`. -/
theorem phaseTransitionH_def {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) :
    phaseTransitionH v₀ B = sSup (phaseTransitionSet v₀ B) := by rfl

/-! ### 4. Lifted Cones and Multi-Cone / Pairwise-Cone Intersections -/

/-- The lifted cone $\widetilde{\Gamma} = \mathrm{span}_{\mathbb{N}}\{\widetilde{\bm{0}},
\widetilde{\bm{v}}_1, \dots, \widetilde{\bm{v}}_d\} \subseteq \mathbb{Z}^d \times \mathbb{Z}$. -/
def liftedBasisCone {d : ℕ} (B : Fin d → Fin d → ℤ) : AddSubmonoid ((Fin d → ℤ) × ℤ) :=
  AddSubmonoid.closure (insert (liftPoint 0) (Set.range fun i ↦ liftPoint (B i)))

/-- Definitional characterization of `liftedBasisCone`. -/
theorem liftedBasisCone_def {d : ℕ} (B : Fin d → Fin d → ℤ) :
    liftedBasisCone B =
      AddSubmonoid.closure (insert (liftPoint 0) (Set.range fun i ↦ liftPoint (B i))) := by rfl

/-- Explicit coordinate-and-height characterization of `liftedBasisCone B`. -/
theorem mem_liftedBasisCone_iff {d : ℕ} {B : Fin d → Fin d → ℤ} {p : (Fin d → ℤ) × ℤ} :
    p ∈ liftedBasisCone B ↔
      ∃ n : Fin d → ℕ, p.1 = ∑ i, n i • B i ∧ ((∑ i, n i : ℕ) : ℤ) ≤ p.2 := by
  constructor
  · intro hp; rw [liftedBasisCone_def] at hp
    induction hp using AddSubmonoid.closure_induction with
    | mem _ hmem =>
      rcases hmem with rfl | ⟨i, rfl⟩
      · exact ⟨0, by simp [liftPoint_def], by simp [liftPoint_def]⟩
      · refine ⟨Pi.single i 1, ?_, by simp [liftPoint_def]⟩
        rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]
        simp [liftPoint_def]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨n₁, hx1, hx2⟩; rcases ihy with ⟨n₂, hy1, hy2⟩
      refine ⟨n₁ + n₂, by rw [Prod.fst_add, hx1, hy1]; simp only [Pi.add_apply, add_nsmul,
        Finset.sum_add_distrib], ?_⟩
      rw [Prod.snd_add]; simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [Nat.cast_add]; omega
  · rintro ⟨n, hp1, hp2⟩
    let n₀ : ℕ := (p.2 - ((∑ i, n i : ℕ) : ℤ)).toNat
    have hp_eq : p = n₀ • liftPoint 0 + ∑ i, n i • liftPoint (B i) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add, Prod.smul_fst, liftPoint_fst, smul_zero, zero_add, Prod.fst_sum, hp1]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Prod.smul_fst, liftPoint_fst]
      · rw [Prod.snd_add, Prod.smul_snd, liftPoint_snd, Prod.snd_sum, nsmul_one,
          show (∑ i, (n i • liftPoint (B i)).2) = ((∑ i, n i : ℕ) : ℤ) by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Prod.smul_snd, liftPoint_snd, nsmul_one]]
        have := Int.toNat_of_nonneg (show 0 ≤ p.2 - ((∑ i, n i : ℕ) : ℤ) by omega)
        dsimp only [n₀]; omega
    rw [hp_eq]
    exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inl rfl)) _)
      (sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨i, rfl⟩)) _)

/-- The lifted translated cone $\widetilde{A}_j = j \widetilde{\bm{v}}_0 + \widetilde{\Gamma}$. -/
def liftedShiftedCone {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) (j : ℕ) :
    Set ((Fin d → ℤ) × ℤ) :=
  (j • liftPoint v₀) +ᵥ (liftedBasisCone B : Set ((Fin d → ℤ) × ℤ))

/-- Definitional characterization of `liftedShiftedCone`. -/
theorem liftedShiftedCone_def {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) (j : ℕ) :
    liftedShiftedCone v₀ B j =
      (j • liftPoint v₀) +ᵥ (liftedBasisCone B : Set ((Fin d → ℤ) × ℤ)) := by rfl

/-- Membership characterization of `liftedShiftedCone`. -/
@[simp, grind =] theorem mem_liftedShiftedCone_iff {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ} {j : ℕ} {p : (Fin d → ℤ) × ℤ} :
    p ∈ liftedShiftedCone v₀ B j ↔ p - j • liftPoint v₀ ∈ liftedBasisCone B := by
  rw [liftedShiftedCone_def, Set.mem_vadd_set]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa [vadd_eq_add] using hy,
    fun hp ↦ ⟨p - j • liftPoint v₀, hp, by simp [vadd_eq_add]⟩⟩

/-- Height-$h$ slice characterization: $(\bm{x}, h) \in \widetilde{A}_j \iff \bm{x} \in A_{j, h}$.
-/
theorem mem_liftedShiftedCone_height_iff {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ} {j h : ℕ} {x : Fin d → ℤ} :
    (x, (h : ℤ)) ∈ liftedShiftedCone v₀ B j ↔ x ∈ shiftedTruncatedCone v₀ B j h := by
  rw [mem_liftedShiftedCone_iff, mem_liftedBasisCone_iff, mem_shiftedTruncatedCone,
    mem_truncatedCone]
  exact ⟨fun ⟨n, h1, h2⟩ ↦ ⟨n, by simpa [liftPoint_def] using h2,
      by simpa [liftPoint_def] using h1⟩,
    fun ⟨n, h2, h1⟩ ↦ ⟨n, by simpa [liftPoint_def] using h1,
      by simpa [liftPoint_def] using h2⟩⟩

/-- Projection representation $A_{j, h} = \pi(\widetilde{A}_j \cap \mathcal{H}_h)$. -/
theorem shiftedTruncatedCone_eq_fst_image_liftedShiftedCone {d : ℕ} (v₀ : Fin d → ℤ)
    (B : Fin d → Fin d → ℤ) (j h : ℕ) :
    (shiftedTruncatedCone v₀ B j h : Set (Fin d → ℤ)) =
      Prod.fst '' {p ∈ liftedShiftedCone v₀ B j | pointHeight p = (h : ℤ)} := by
  ext x; simp only [Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq, pointHeight_apply]
  exact ⟨fun hx ↦ ⟨(x, (h : ℤ)), ⟨mem_liftedShiftedCone_height_iff.mpr hx, rfl⟩, rfl⟩,
    by rintro ⟨⟨y, k⟩, ⟨hy, rfl⟩, rfl⟩; exact mem_liftedShiftedCone_height_iff.mp hy⟩

/-- Starting-point decomposition $hA = \bigcup_{j = 0}^h A_{j, h}$ for
$A = \{0, \bm{v}_0, \bm{v}_1, \dots, \bm{v}_d\}$. -/
theorem nsmul_insert_zero_insert_eq_biUnion_shiftedTruncatedCone {d : ℕ} (v₀ : Fin d → ℤ)
    (B : Fin d → Fin d → ℤ) (h : ℕ) :
    h • (insert 0 (insert v₀ (Finset.univ.image B)) : Finset (Fin d → ℤ)) =
      (Finset.range (h + 1)).biUnion fun j ↦ shiftedTruncatedCone v₀ B j h := by
  let A : Finset (Fin d → ℤ) := insert 0 (insert v₀ (Finset.univ.image B))
  have hdecomp : ∀ p ∈ coneOver A, ∃ j : ℕ, p ∈ liftedShiftedCone v₀ B j := by
    intro p hp; rw [coneOver_def] at hp
    induction hp using AddSubmonoid.closure_induction with
    | mem _ hmem =>
      rcases hmem with ⟨a, ha, rfl⟩
      simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at ha
      rcases ha with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨0, by
          rw [mem_liftedShiftedCone_iff, zero_smul, sub_zero, liftedBasisCone_def]
          exact AddSubmonoid.subset_closure (Or.inl rfl)⟩
      · exact ⟨1, by
          rw [mem_liftedShiftedCone_iff, one_smul, sub_self]; exact zero_mem (liftedBasisCone B)⟩
      · exact ⟨0, by
          rw [mem_liftedShiftedCone_iff, zero_smul, sub_zero, liftedBasisCone_def]
          exact AddSubmonoid.subset_closure (Or.inr ⟨i, rfl⟩)⟩
    | zero =>
      exact ⟨0, by
        rw [mem_liftedShiftedCone_iff, zero_smul, sub_zero]; exact zero_mem (liftedBasisCone B)⟩
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨j₁, hj₁⟩; rcases ih₂ with ⟨j₂, hj₂⟩
      refine ⟨j₁ + j₂, mem_liftedShiftedCone_iff.mpr ?_⟩
      rw [show p₁ + p₂ - (j₁ + j₂) • liftPoint v₀ =
        (p₁ - j₁ • liftPoint v₀) + (p₂ - j₂ • liftPoint v₀) by rw [add_nsmul]; abel]
      exact add_mem (mem_liftedShiftedCone_iff.mp hj₁) (mem_liftedShiftedCone_iff.mp hj₂)
  have hsub : liftedBasisCone B ≤ coneOver A := by
    rw [liftedBasisCone_def, AddSubmonoid.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩) <;> exact liftPoint_mem_coneOver (by simp [A])
  ext x; rw [← mem_coneOver_iff_mem_nsmul, Finset.mem_biUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨j, _, hx⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hdecomp (x, (h : ℤ)) hx
    have hmem := mem_liftedShiftedCone_height_iff.mp hj
    obtain ⟨n, hn, _⟩ := mem_truncatedCone.mp (mem_shiftedTruncatedCone.mp hmem)
    have := Nat.cast_nonneg (α := ℤ) (∑ i, n i)
    exact ⟨j, Finset.mem_range.mpr (by omega), hmem⟩
  · have hj := mem_liftedShiftedCone_iff.mp (mem_liftedShiftedCone_height_iff.mpr hx)
    have hvA : v₀ ∈ A := by simp [A]
    simpa using add_mem (nsmul_mem (liftPoint_mem_coneOver hvA) j) (hsub hj)

/-- Lifted multi-cone intersection reduction: if all elements of a nonempty $I \subseteq \mathbb{N}$
are congruent modulo $N$, then
$\bigcap_{j \in I} \widetilde{A}_j = \widetilde{A}_{\min I} \cap \widetilde{A}_{\max I}$. -/
theorem iInter_liftedShiftedCone_eq_inter_min'_max' {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)))
    {I : Finset ℕ} (hI : I.Nonempty)
    (hmod : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≡ j₂ [MOD quotientOrder v₀ B]) :
    (⋂ j ∈ I, liftedShiftedCone v₀ B j) =
      liftedShiftedCone v₀ B (I.min' hI) ∩ liftedShiftedCone v₀ B (I.max' hI) := by
  let m := I.min' hI; let M := I.max' hI
  apply Set.Subset.antisymm
  · exact fun x hx ↦ ⟨Set.mem_iInter₂.mp hx m (Finset.min'_mem I hI),
      Set.mem_iInter₂.mp hx M (Finset.max'_mem I hI)⟩
  · rintro x ⟨hxm, hxM⟩; rw [Set.mem_iInter₂]; intro j hj
    have hmj : m ≤ j := Finset.min'_le I j hj
    have hjM : j ≤ M := Finset.le_max' I j hj
    by_cases hmM : m = M; · rwa [show j = m by omega]
    have hmM_pos : 0 < (M : ℤ) - (m : ℤ) := by
      have := lt_of_le_of_ne (hmj.trans hjM) hmM; omega
    let y : (Fin d → ℤ) × ℤ := x - m • liftPoint v₀
    let z : (Fin d → ℤ) × ℤ := x - M • liftPoint v₀
    obtain ⟨ny, hny1, hny2⟩ := mem_liftedBasisCone_iff.mp
      (mem_liftedShiftedCone_iff.mp hxm : y ∈ liftedBasisCone B)
    obtain ⟨nz, hnz1, hnz2⟩ := mem_liftedBasisCone_iff.mp
      (mem_liftedShiftedCone_iff.mp hxM : z ∈ liftedBasisCone B)
    obtain ⟨c, hc⟩ := mem_basisLattice_iff.mp <|
      (nsmul_mem_basisLattice_iff_dvd v₀ B (M - j)).mpr
        ((Nat.modEq_iff_dvd' hjM).mp (hmod j hj M (Finset.max'_mem I hI)))
    let q : (Fin d → ℤ) × ℤ := x - j • liftPoint v₀
    let coord : Fin d → ℤ := fun i ↦ c i + (nz i : ℤ)
    have hq1 : q.1 = ∑ i, coord i • B i := by
      have hrel : q.1 = (M - j) • v₀ + z.1 := by
        ext k; dsimp only [q, z]
        rw [Prod.fst_sub, Prod.smul_fst, liftPoint_fst, Prod.fst_sub, Prod.smul_fst, liftPoint_fst]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        rw [Nat.cast_sub hjM]; ring
      rw [hrel, hc, hnz1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [coord]; rw [add_zsmul, natCast_zsmul]
    have hbary : ((M - m : ℕ) : ℤ) • q = ((M - j : ℕ) : ℤ) • y + ((j - m : ℕ) : ℤ) • z := by
      refine Prod.ext (funext fun k ↦ ?_) ?_
      · dsimp only [q, y, z]
        simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_add, liftPoint_fst]
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
        simp only [smul_eq_mul, nsmul_eq_mul]
        rw [Nat.cast_sub (hmj.trans hjM), Nat.cast_sub hjM, Nat.cast_sub hmj]; ring
      · dsimp only [q, y, z]
        simp only [Prod.smul_snd, Prod.snd_sub, Prod.snd_add, liftPoint_snd]
        simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (hmj.trans hjM), Nat.cast_sub hjM, Nat.cast_sub hmj]; ring
    have hcoord_eq : ∀ i, ((M - m : ℕ) : ℤ) * coord i =
        (((M - j) * ny i + (j - m) * nz i : ℕ) : ℤ) := by
      have hsum : ∑ i, (((M - m : ℕ) : ℤ) * coord i) • B i =
          ∑ i, (((M - j) * ny i + (j - m) * nz i : ℕ) : ℤ) • B i := by
        have hf := congrArg Prod.fst hbary
        rw [Prod.smul_fst, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hq1, hny1, hnz1,
          Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib] at hf
        refine (Finset.sum_congr rfl fun i _ ↦ by rw [mul_zsmul]).trans
          (hf.trans ?_)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext k
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [zsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring
      exact fun i ↦ congrFun (zsmul_basis_injective hB hsum) i
    have hc0 : ∀ i, 0 ≤ coord i := fun i ↦ by
      have hnn := Nat.cast_nonneg (α := ℤ) ((M - j) * ny i + (j - m) * nz i)
      rw [← hcoord_eq i, Nat.cast_sub (hmj.trans hjM)] at hnn; nlinarith
    refine mem_liftedShiftedCone_iff.mpr (mem_liftedBasisCone_iff.mpr
      ⟨fun i ↦ (coord i).toNat, ?_, ?_⟩)
    · rw [hq1]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (hc0 i)]
    · have hsum_mul : ((M - m : ℕ) : ℤ) * ((∑ i, (coord i).toNat : ℕ) : ℤ) ≤
          ((M - m : ℕ) : ℤ) * q.2 := by
        have h1 : ((M - m : ℕ) : ℤ) * ((∑ i, (coord i).toNat : ℕ) : ℤ) =
            ((M - j : ℕ) : ℤ) * ((∑ i, ny i : ℕ) : ℤ) +
              ((j - m : ℕ) : ℤ) * ((∑ i, nz i : ℕ) : ℤ) := by
          simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Int.toNat_of_nonneg (hc0 i), hcoord_eq i]; push_cast; ring
        have hs := congrArg Prod.snd hbary
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hs
        nlinarith [mul_le_mul_of_nonneg_left hny2 (Nat.cast_nonneg (M - j)),
          mul_le_mul_of_nonneg_left hnz2 (Nat.cast_nonneg (j - m))]
      rw [Nat.cast_sub (hmj.trans hjM)] at hsum_mul; nlinarith

/-- Multi-cone intersection reduction: for any nonempty finite $I \subseteq \mathbb{N}$ whose
elements are mutually congruent modulo $N$,
$\bigcap_{j \in I} A_{j, h} = A_{\min I, h} \cap A_{\max I, h}$. -/
theorem inf'_shiftedTruncatedCone_eq_inter_min'_max' {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)))
    {I : Finset ℕ} (hI : I.Nonempty)
    (hmod : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≡ j₂ [MOD quotientOrder v₀ B]) (h : ℕ) :
    I.inf' hI (fun j ↦ shiftedTruncatedCone v₀ B j h) =
      shiftedTruncatedCone v₀ B (I.min' hI) h ∩ shiftedTruncatedCone v₀ B (I.max' hI) h := by
  ext x
  rw [Finset.mem_inf', Finset.mem_inter, ← mem_liftedShiftedCone_height_iff,
    ← mem_liftedShiftedCone_height_iff, ← Set.mem_inter_iff,
    ← iInter_liftedShiftedCone_eq_inter_min'_max' hB hI hmod, Set.mem_iInter₂]
  exact ⟨fun hx j hj ↦ mem_liftedShiftedCone_height_iff.mpr (hx j hj),
    fun hx j hj ↦ mem_liftedShiftedCone_height_iff.mp (hx j hj)⟩

private noncomputable def etaVal {d : ℕ} (v₀ : Fin d → ℤ) (B : Fin d → Fin d → ℤ) : ℕ :=
  max (∑ i, (max 0 (relationCoeffs v₀ B i)).toNat)
    (quotientOrder v₀ B + ∑ i, (max 0 (-relationCoeffs v₀ B i)).toNat)

private lemma liftedShiftedCone_zero_inter_quotientOrder {d : ℕ} (v₀ : Fin d → ℤ)
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    liftedShiftedCone v₀ B 0 ∩ liftedShiftedCone v₀ B (quotientOrder v₀ B) =
      (coneInterGen v₀ B, (etaVal v₀ B : ℤ)) +ᵥ
        (liftedBasisCone B : Set ((Fin d → ℤ) × ℤ)) := by
  let N := quotientOrder v₀ B; let c := relationCoeffs v₀ B
  ext p; simp only [Set.mem_inter_iff, mem_liftedShiftedCone_iff, zero_smul, sub_zero,
    Set.mem_vadd_set, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp0, hpN⟩
    obtain ⟨n, hpn1, hpn2⟩ := mem_liftedBasisCone_iff.mp hp0
    obtain ⟨m, hpm1, hpm2⟩ := mem_liftedBasisCone_iff.mp hpN
    have hnm : ∑ i, n i • B i = N • v₀ + ∑ i, m i • B i := by
      have h1 : p.1 - N • v₀ = ∑ i, m i • B i := by simpa [liftPoint_def] using hpm1
      rw [← hpn1, ← h1]; abel
    obtain ⟨k, hnk, hmk⟩ := (inter_coords_iff hB n m).mp hnm
    have hpm2' : ((∑ i, m i : ℕ) : ℤ) ≤ p.2 - (N : ℤ) := by simpa [liftPoint_def] using hpm2
    rw [show ∑ i, n i = (∑ i, (max 0 (c i)).toNat) + ∑ i, k i by
      simp only [c, hnk, Finset.sum_add_distrib], Nat.cast_add] at hpn2
    rw [show ∑ i, m i = (∑ i, (max 0 (-c i)).toNat) + ∑ i, k i by
      simp only [c, hmk, Finset.sum_add_distrib], Nat.cast_add] at hpm2'
    refine ⟨p - (coneInterGen v₀ B, (etaVal v₀ B : ℤ)), mem_liftedBasisCone_iff.mpr ⟨k, ?_, ?_⟩,
      by abel⟩
    · change p.1 - coneInterGen v₀ B = ∑ i, k i • B i
      rw [hpn1, coneInterGen_def, sub_eq_iff_eq_add', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_nsmul, ← hnk i]
    · rw [Prod.snd_sub]; dsimp only [etaVal, c, N] at hpn2 hpm2' ⊢
      rw [Nat.cast_max, Nat.cast_add]; omega
  · rintro ⟨q, hq, rfl⟩; obtain ⟨k, hq1, hq2⟩ := mem_liftedBasisCone_iff.mp hq
    let n : Fin d → ℕ := fun i ↦ (max 0 (c i)).toNat + k i
    let m : Fin d → ℕ := fun i ↦ (max 0 (-c i)).toNat + k i
    have hwn : coneInterGen v₀ B + q.1 = ∑ i, n i • B i := by
      rw [coneInterGen_def, hq1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_nsmul ..).symm
    have hnm := (inter_coords_iff hB n m).mpr ⟨k, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨mem_liftedBasisCone_iff.mpr ⟨n, hwn, ?_⟩, mem_liftedBasisCone_iff.mpr ⟨m, ?_, ?_⟩⟩
    · rw [Prod.snd_add, show ∑ i, n i = (∑ i, (max 0 (c i)).toNat) + ∑ i, k i by
        simp only [n, Finset.sum_add_distrib], Nat.cast_add]
      dsimp only [etaVal, c]; rw [Nat.cast_max]; omega
    · rw [show ((coneInterGen v₀ B, (etaVal v₀ B : ℤ)) + q - N • liftPoint v₀).1 =
        coneInterGen v₀ B + q.1 - N • v₀ by simp [liftPoint_def], hwn, hnm]; abel
    · rw [show ((coneInterGen v₀ B, (etaVal v₀ B : ℤ)) + q - N • liftPoint v₀).2 =
        (etaVal v₀ B : ℤ) + q.2 - (N : ℤ) by simp [liftPoint_def],
        show ∑ i, m i = (∑ i, (max 0 (-c i)).toNat) + ∑ i, k i by
          simp only [m, Finset.sum_add_distrib], Nat.cast_add]
      dsimp only [etaVal, c, N]; rw [Nat.cast_max, Nat.cast_add]; omega

private lemma liftedShiftedCone_zero_inter_mul_quotientOrder {d : ℕ} (v₀ : Fin d → ℤ)
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (a : ℕ) :
    liftedShiftedCone v₀ B 0 ∩ liftedShiftedCone v₀ B (a * quotientOrder v₀ B) =
      (a • (coneInterGen v₀ B, (etaVal v₀ B : ℤ))) +ᵥ
        (liftedBasisCone B : Set ((Fin d → ℤ) × ℤ)) := by
  let N := quotientOrder v₀ B
  let step : (Fin d → ℤ) × ℤ := (coneInterGen v₀ B, (etaVal v₀ B : ℤ))
  let L : Set ((Fin d → ℤ) × ℤ) := liftedBasisCone B
  have hiInter : ∀ m : ℕ,
      (⋂ k ∈ Finset.range (m + 1), liftedShiftedCone v₀ B (k * N)) = (m • step) +ᵥ L := fun m ↦ by
    induction m with
    | zero => ext p; simp [liftedShiftedCone_def, L]
    | succ m ih =>
      have hsplit : (⋂ k ∈ Finset.range (m + 2), liftedShiftedCone v₀ B (k * N)) =
          (⋂ k ∈ Finset.range (m + 1), liftedShiftedCone v₀ B (k * N)) ∩
            (⋂ k ∈ Finset.range (m + 1), liftedShiftedCone v₀ B ((k + 1) * N)) := by
        ext p; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
        refine ⟨fun hp ↦ ⟨fun k hk ↦ hp k (by omega), fun k hk ↦ hp (k + 1) (by omega)⟩,
          fun ⟨h1, h2⟩ k hk ↦ ?_⟩
        rcases k with _ | k; · exact h1 0 (by omega)
        · exact h2 k (by omega)
      have hshift : (⋂ k ∈ Finset.range (m + 1), liftedShiftedCone v₀ B ((k + 1) * N)) =
          (N • liftPoint v₀) +ᵥ
            (⋂ k ∈ Finset.range (m + 1), liftedShiftedCone v₀ B (k * N)) := by
        ext p; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_vadd_set, vadd_eq_add,
          mem_liftedShiftedCone_iff]
        refine ⟨fun hp ↦ ⟨p - N • liftPoint v₀, fun k hk ↦ ?_, by abel⟩,
          by rintro ⟨q, hq, rfl⟩ k hk
             convert hq k hk using 1; rw [add_mul, one_mul, add_nsmul]; abel⟩
        convert hp k hk using 1; rw [add_mul, one_mul, add_nsmul]; abel
      rw [hsplit, hshift, ih, vadd_vadd, add_comm (N • liftPoint v₀), ← vadd_vadd]
      have hinter_vadd : ((m • step) +ᵥ L) ∩ ((m • step) +ᵥ ((N • liftPoint v₀) +ᵥ L)) =
          (m • step) +ᵥ (L ∩ ((N • liftPoint v₀) +ᵥ L)) := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
        exact ⟨by rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, heq⟩⟩
                  exact ⟨x, ⟨hx, add_left_cancel heq ▸ hy⟩, rfl⟩,
          by rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩⟩
      have hbase := liftedShiftedCone_zero_inter_quotientOrder v₀ hB
      simp only [liftedShiftedCone_def, zero_smul, zero_vadd] at hbase
      rw [hinter_vadd, show L ∩ ((N • liftPoint v₀) +ᵥ L) = step +ᵥ L from hbase,
        vadd_vadd, succ_nsmul]
  let I : Finset ℕ := (Finset.range (a + 1)).image (· * N)
  have hIne : I.Nonempty := ⟨0 * N, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  have hmin : I.min' hIne = 0 := le_antisymm
    (Finset.min'_le I 0 (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos a),
      Nat.zero_mul N⟩)) (Nat.zero_le _)
  have hmax : I.max' hIne = a * N := le_antisymm
    (Finset.max'_le I hIne (a * N) fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      exact Nat.mul_le_mul_right N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (Finset.le_max' I (a * N) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  have hmod : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≡ j₂ [MOD N] := fun j₁ hj₁ j₂ hj₂ ↦ by
    rcases Finset.mem_image.mp hj₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨k₂, _, rfl⟩; simp [Nat.ModEq]
  have hlifted := iInter_liftedShiftedCone_eq_inter_min'_max' hB hIne hmod
  rw [hmin, hmax] at hlifted
  rw [← hlifted, show (⋂ j ∈ I, liftedShiftedCone v₀ B j) =
      ⋂ k ∈ Finset.range (a + 1), liftedShiftedCone v₀ B (k * N) by ext p; simp [I], hiInter a]

private lemma shiftedTruncatedCone_inter_add_mul_etaVal {d : ℕ} {v₀ : Fin d → ℤ}
    {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (a j h : ℕ) :
    shiftedTruncatedCone v₀ B j h ∩
        shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h =
      (j • v₀ + a • coneInterGen v₀ B) +ᵥ
        truncatedCone B ((h : ℤ) - (j : ℤ) - (a : ℤ) * (etaVal v₀ B : ℤ)) := by
  let N := quotientOrder v₀ B; ext x
  rw [Finset.mem_inter, ← mem_liftedShiftedCone_height_iff, ← mem_liftedShiftedCone_height_iff]
  have hshift : ((x, (h : ℤ)) ∈ liftedShiftedCone v₀ B j ∧
      (x, (h : ℤ)) ∈ liftedShiftedCone v₀ B (j + a * N)) ↔
      (x - j • v₀, (h : ℤ) - (j : ℤ)) ∈
        liftedShiftedCone v₀ B 0 ∩ liftedShiftedCone v₀ B (a * N) := by
    simp only [Set.mem_inter_iff, mem_liftedShiftedCone_iff, zero_smul, sub_zero]
    have h1 : (x - j • v₀, (h : ℤ) - (j : ℤ)) = (x, (h : ℤ)) - j • liftPoint v₀ := by
      ext <;> simp [liftPoint_def]
    have h2 : (x, (h : ℤ)) - (j + a * N) • liftPoint v₀ =
        (x - j • v₀, (h : ℤ) - (j : ℤ)) - (a * N) • liftPoint v₀ := by rw [h1, add_nsmul]; abel
    exact ⟨fun ⟨ha1, ha2⟩ ↦ ⟨by rwa [h1], by rwa [← h2]⟩,
      fun ⟨ha1, ha2⟩ ↦ ⟨by rwa [← h1], by rwa [h2]⟩⟩
  rw [hshift, liftedShiftedCone_zero_inter_mul_quotientOrder v₀ hB a, Set.mem_vadd_set]
  simp only [vadd_eq_add, Finset.mem_vadd_finset, mem_truncatedCone]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, heq⟩; obtain ⟨n, hq1, hq2⟩ := mem_liftedBasisCone_iff.mp hq
    have hx_eq : x - j • v₀ = a • coneInterGen v₀ B + q.1 := by
      simpa using (Prod.mk.inj heq).1.symm
    have hh_eq : (h : ℤ) - (j : ℤ) = (a : ℤ) * (etaVal v₀ B : ℤ) + q.2 := by
      simpa using (Prod.mk.inj heq).2.symm
    refine ⟨q.1, ⟨n, by omega, hq1⟩, ?_⟩
    calc j • v₀ + a • coneInterGen v₀ B + q.1
        = j • v₀ + (a • coneInterGen v₀ B + q.1) := by abel
      _ = x := by rw [← hx_eq]; abel
  · rintro ⟨y, ⟨n, hn_le, rfl⟩, rfl⟩
    refine ⟨(∑ i, n i • B i, (h : ℤ) - (j : ℤ) - (a : ℤ) * (etaVal v₀ B : ℤ)),
      mem_liftedBasisCone_iff.mpr ⟨n, rfl, hn_le⟩, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst]; abel
    · simp only [Prod.snd_add, Prod.smul_snd]; rw [nsmul_eq_mul]; ring

/-- Characterization of `phaseTransitionSet` as `Set.Iic η` for linearly independent $B$. -/
theorem phaseTransitionSet_eq_Iic {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    phaseTransitionSet v₀ B =
      Set.Iic (max (∑ i, (max 0 (relationCoeffs v₀ B i)).toNat)
        (quotientOrder v₀ B + ∑ i, (max 0 (-relationCoeffs v₀ B i)).toNat)) := by
  let N := quotientOrder v₀ B; have hNpos : 0 < N := quotientOrder_pos v₀ hB
  change phaseTransitionSet v₀ B = Set.Iic (etaVal v₀ B)
  ext ℓ; rw [phaseTransitionSet_def, Set.mem_ofPred_eq, Set.mem_Iic]
  refine ⟨?_, ?_⟩
  · intro hℓ; by_contra! hgt
    have hdisj := hℓ (etaVal v₀ B) hgt 0 N hNpos.ne
    have hinter := shiftedTruncatedCone_inter_add_mul_etaVal (v₀ := v₀) hB 1 0 (etaVal v₀ B)
    rw [zero_add, one_mul, zero_smul, one_smul, zero_add, Int.natCast_zero, sub_zero,
      Nat.cast_one, one_mul, sub_self, truncatedCone_zero] at hinter
    have hw_mem : coneInterGen v₀ B ∈
        shiftedTruncatedCone v₀ B 0 (etaVal v₀ B) ∩
          shiftedTruncatedCone v₀ B N (etaVal v₀ B) := by rw [hinter]; simp
    exact Finset.notMem_empty _ (Finset.disjoint_iff_inter_eq_empty.mp hdisj ▸ hw_mem)
  · intro hℓ h hh j j' hne
    have haux : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ →
        Disjoint (shiftedTruncatedCone v₀ B j₁ h) (shiftedTruncatedCone v₀ B j₂ h) := by
      intro j₁ j₂ hlt; by_contra hnd
      obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' hlt.le).mp
        (modEq_quotientOrder_of_not_disjoint_shiftedTruncatedCone hnd)
      have ha1 : 1 ≤ a := by rcases eq_or_ne a 0 with rfl | _ <;> [simp at ha; skip] <;> omega
      have hj₂ : j₂ = j₁ + a * N := by
        rw [Nat.sub_eq_iff_eq_add hlt.le] at ha; rw [ha, mul_comm, add_comm]
      rw [hj₂, Finset.not_disjoint_iff_nonempty_inter,
        shiftedTruncatedCone_inter_add_mul_etaVal (v₀ := v₀) hB a j₁ h] at hnd
      rcases hnd with ⟨_, hx⟩; rcases Finset.mem_vadd_finset.mp hx with ⟨_, hy, _⟩
      obtain ⟨n, hn, _⟩ := mem_truncatedCone.mp hy
      have := Nat.cast_nonneg (α := ℤ) (∑ i, n i)
      have haη : (etaVal v₀ B : ℤ) ≤ (a : ℤ) * (etaVal v₀ B : ℤ) := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ (a : ℤ) by omega)
          (Nat.cast_nonneg (etaVal v₀ B)); linarith
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt; · exact haux hlt
    · exact (haux hgt).symm

/-- `1` belongs to `phaseTransitionSet v₀ B` for $\mathbb{R}$-linearly independent $B$. -/
theorem one_mem_phaseTransitionSet {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    1 ∈ phaseTransitionSet v₀ B := by
  rw [phaseTransitionSet_eq_Iic v₀ hB, Set.mem_Iic]; have := quotientOrder_pos v₀ hB; omega

/-- `2` belongs to `phaseTransitionSet v₀ B` when $\bm{v}_0 \notin \mathrm{range}(B) \cup \{0\}$. -/
theorem two_mem_phaseTransitionSet {d : ℕ} {v₀ : Fin d → ℤ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i)))
    (hv₀ : v₀ ∉ Set.range B ∪ {0}) : 2 ∈ phaseTransitionSet v₀ B := by
  rw [phaseTransitionSet_eq_Iic v₀ hB, Set.mem_Iic]
  let N := quotientOrder v₀ B; let c := relationCoeffs v₀ B
  have hNpos : 0 < N := quotientOrder_pos v₀ hB
  by_cases hN2 : 2 ≤ N; · dsimp only [N] at hN2; omega
  have hN1 : N = 1 := by omega
  have hv_eq : v₀ = ∑ i, c i • B i := by
    simpa [N, hN1] using nsmul_quotientOrder_eq_sum_relationCoeffs v₀ B
  by_cases hneg : ∃ i, c i < 0
  · rcases hneg with ⟨i₀, hi₀⟩
    have h1 : 1 ≤ (max 0 (-c i₀)).toNat := by omega
    have hle := Finset.single_le_sum (f := fun i ↦ (max 0 (-c i)).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    dsimp only [N, c] at hNpos hle h1; omega
  · have hc0 : ∀ i, 0 ≤ c i := fun i ↦ not_lt.mp (fun h ↦ hneg ⟨i, h⟩)
    by_cases hsum2 : 2 ≤ ∑ i, (max 0 (c i)).toNat; · dsimp only [c] at hsum2; omega
    exfalso
    rcases (show ∑ i, (max 0 (c i)).toNat = 0 ∨ ∑ i, (max 0 (c i)).toNat = 1 by omega) with
      h0 | h1
    · have hci0 : ∀ i, c i = 0 := fun i ↦ by
        have := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans h0.le); have := hc0 i; omega
      exact hv₀ (Or.inr (by simp [hv_eq, hci0]))
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
        ∑ i, (max 0 (c i)).toNat ≠ 0)
      have hci0 : ∀ i, i ≠ i₀ → (max 0 (c i)).toNat = 0 := fun i hi ↦ by
        by_contra hnz
        have hp := Finset.sum_le_sum_of_subset (Finset.subset_univ ({i₀, i} : Finset _))
          (f := fun j ↦ (max 0 (c j)).toNat)
        rw [Finset.sum_pair hi.symm] at hp; omega
      have hi₀1 : c i₀ = 1 := by have := Fintype.sum_eq_single i₀ hci0; have := hc0 i₀; omega
      have hcz : ∀ i, i ≠ i₀ → c i = 0 := fun i hi ↦ by have := hci0 i hi; have := hc0 i; omega
      have hvB : v₀ = B i₀ := by
        rw [hv_eq, Fintype.sum_eq_single i₀ (fun i hi ↦ by simp [hcz i hi]), hi₀1, one_smul]
      exact hv₀ (Or.inl ⟨i₀, hvB.symm⟩)

/-- `phaseTransitionSet v₀ B` is bounded above for $\mathbb{R}$-linearly independent $B$. -/
theorem bddAbove_phaseTransitionSet {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    BddAbove (phaseTransitionSet v₀ B) := by
  rw [phaseTransitionSet_eq_Iic v₀ hB]; exact bddAbove_Iic

/-- Explicit formula $H = \max(\sum_i \max(0, c_i), N + \sum_i \max(0, -c_i))$. -/
theorem phaseTransitionH_eq_max {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    phaseTransitionH v₀ B =
      max (∑ i, (max 0 (relationCoeffs v₀ B i)).toNat)
        (quotientOrder v₀ B + ∑ i, (max 0 (-relationCoeffs v₀ B i)).toNat) := by
  rw [phaseTransitionH_def, phaseTransitionSet_eq_Iic v₀ hB, csSup_Iic]

/-- `phaseTransitionH v₀ B` is the greatest element of `phaseTransitionSet v₀ B`. -/
theorem isGreatest_phaseTransitionH {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    IsGreatest (phaseTransitionSet v₀ B) (phaseTransitionH v₀ B) := by
  rw [phaseTransitionSet_eq_Iic v₀ hB, phaseTransitionH_eq_max v₀ hB]; exact isGreatest_Iic

/-- `quotientOrder v₀ B ≤ phaseTransitionH v₀ B` for $\mathbb{R}$-linearly independent $B$. -/
theorem quotientOrder_le_phaseTransitionH {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    quotientOrder v₀ B ≤ phaseTransitionH v₀ B := by
  rw [phaseTransitionH_eq_max v₀ hB]; exact (Nat.le_add_right _ _).trans (le_max_right _ _)

/-- Positivity of `phaseTransitionH v₀ B` for $\mathbb{R}$-linearly independent $B$. -/
theorem phaseTransitionH_pos {d : ℕ} (v₀ : Fin d → ℤ) {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) :
    0 < phaseTransitionH v₀ B :=
  (quotientOrder_pos v₀ hB).trans_le (quotientOrder_le_phaseTransitionH v₀ hB)

/-- Pairwise truncated-cone intersection formula: for all $a, j, h \in \mathbb{N}$,
$A_{j, h} \cap A_{j + a N, h} = (j \bm{v}_0 + a \bm{w}) + C_{h - j - a H}$. -/
theorem shiftedTruncatedCone_inter_add_mul {d : ℕ} {v₀ : Fin d → ℤ} {B : Fin d → Fin d → ℤ}
    (hB : LinearIndependent ℝ (fun i ↦ LatticePolytope.intCast (B i))) (a j h : ℕ) :
    shiftedTruncatedCone v₀ B j h ∩
        shiftedTruncatedCone v₀ B (j + a * quotientOrder v₀ B) h =
      (j • v₀ + a • coneInterGen v₀ B) +ᵥ
        truncatedCone B ((h : ℤ) - (j : ℤ) - (a : ℤ) * (phaseTransitionH v₀ B : ℤ)) := by
  rw [phaseTransitionH_eq_max v₀ hB]
  exact shiftedTruncatedCone_inter_add_mul_etaVal hB a j h

end Papers.arxiv_2009_02140
