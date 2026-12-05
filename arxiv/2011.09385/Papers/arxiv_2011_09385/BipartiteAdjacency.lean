module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2011_09385.Defs

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.SimpleGraph.PendantPruning
import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Papers.arxiv_2011_09385.BlockDecomposition
import Papers.arxiv_2011_09385.Cycles
import Papers.arxiv_2011_09385.EigenvalueBounds
import Papers.arxiv_2011_09385.RegularIrreducible
import Papers.arxiv_2011_09385.SpectralRadiusBounds
import Papers.arxiv_2011_09385.Trees
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Section 5.1 Adjacency Bipartiteness Criterion and Spectral Radius Membership

Formalization of Theorem 5.8, the polynomial sign-symmetry infrastructure, the core reduction for
`B`, and real spectral radius membership in `spectrum ℂ` for both `B` and `K` (supporting
Theorem 5.9), for Cory Glover and Mark Kempton, *Spectral properties of the non-backtracking matrix
of a graph* (`arXiv:2011.09385v1`), placed strictly inside `namespace Papers.arxiv_2011_09385` under
standard Lean axioms.

## Main declarations

- **Polynomial and conjugation sign-symmetry**:
  `Papers.arxiv_2011_09385.rootMultiplicity_symm_of_conj_neg`.
- **Theorem 5.8**:
  `Papers.arxiv_2011_09385.isBipartite_iff_rootMultiplicity_adjMatrix_real`,
  `Papers.arxiv_2011_09385.adjEigenvalues_rev_eq_neg_of_isBipartite`,
  `Papers.arxiv_2011_09385.isBipartite_iff_forall_mem_spectrum_adjMatrix_real`,
  `Papers.arxiv_2011_09385.isBipartite_iff_rootMultiplicity_adjMatrix_complex`,
  `Papers.arxiv_2011_09385.isBipartite_iff_neg_adjSpectralRadius_mem_spectrum`.
- **Core reduction and real spectral radius membership**:
  `Papers.arxiv_2011_09385.exists_core_induce_charpoly`,
  `Papers.arxiv_2011_09385.realSpectralRadius_ge_one_of_two_le_degree`,
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_mem_spectrum_complex`,
  `Papers.arxiv_2011_09385.realSpectralRadius_iharaMatrix_mem_spectrum_complex`.

## Source correspondence

`arXiv:2011.09385v1` — `draft.tex:838-866, 932-943` (Section 5.1):
- Theorem 5.8 (`draft.tex:843-850`):
  `isBipartite_iff_rootMultiplicity_adjMatrix_real`,
  `adjEigenvalues_rev_eq_neg_of_isBipartite`,
  `isBipartite_iff_forall_mem_spectrum_adjMatrix_real`,
  `isBipartite_iff_rootMultiplicity_adjMatrix_complex`,
  `isBipartite_iff_neg_adjSpectralRadius_mem_spectrum`.
- Core reduction and Perron spectral radius membership (`draft.tex:932-943`):
  `exists_core_induce_charpoly`, `realSpectralRadius_ge_one_of_two_le_degree`,
  `realSpectralRadius_nonBacktrackingMatrix_mem_spectrum_complex`,
  `realSpectralRadius_iharaMatrix_mem_spectrum_complex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped Polynomial NNReal ENNReal

/-! ### 1. Polynomial Sign-Symmetry and Theorem 5.8 (`a-bipartite`) -/

section Theorem58

private lemma rootMultiplicity_comp_neg_X {𝔽 : Type*} [Field 𝔽] (p : 𝔽[X]) (μ : 𝔽) :
    (p.comp (-Polynomial.X)).rootMultiplicity μ = p.rootMultiplicity (-μ) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hinv : ∀ q : 𝔽[X], (q.comp (-Polynomial.X)).comp (-Polynomial.X) = q := fun q ↦ by
    simp [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp]
  have hcomp0 : p.comp (-Polynomial.X) ≠ 0 := fun h0 ↦ by
    have := congrArg (·.comp (-Polynomial.X)) h0
    rw [hinv p, Polynomial.zero_comp] at this
    exact hp0 this
  have hle : ∀ (q : 𝔽[X]) (a : 𝔽), q ≠ 0 → q.comp (-Polynomial.X) ≠ 0 →
      q.rootMultiplicity (-a) ≤ (q.comp (-Polynomial.X)).rootMultiplicity a := by
    intro q a hq0 hqc0
    rw [Polynomial.le_rootMultiplicity_iff hqc0]
    obtain ⟨r, hr⟩ := Polynomial.pow_rootMultiplicity_dvd q (-a)
    have hc : q.comp (-Polynomial.X) =
        ((-Polynomial.X - Polynomial.C (-a)) ^ q.rootMultiplicity (-a)) *
          r.comp (-Polynomial.X) := by
      conv_lhs => rw [hr]
      simp [Polynomial.mul_comp, Polynomial.pow_comp]
    have hfac : (-Polynomial.X - Polynomial.C (-a) : 𝔽[X]) ^ q.rootMultiplicity (-a) =
        (-1 : 𝔽[X]) ^ q.rootMultiplicity (-a) * (Polynomial.X - Polynomial.C a) ^
          q.rootMultiplicity (-a) := by
      rw [← mul_pow]; congr 1; simp [sub_eq_add_neg]; ring
    rw [hc, hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
  refine le_antisymm ?_ (hle p μ hp0 hcomp0)
  have hrev := hle (p.comp (-Polynomial.X)) (-μ) hcomp0 (by rw [hinv p]; exact hp0)
  rw [hinv p, neg_neg] at hrev
  exact hrev

private lemma charpoly_comp_neg_X_eq_of_conj_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝔽 : Type*} [Field 𝔽] (M U : Matrix ι ι 𝔽) (hUU : U * U = 1) (hconj : U * M * U = -M) :
    M.charpoly.comp (-Polynomial.X) = (-1 : 𝔽[X]) ^ Fintype.card ι * M.charpoly := by
  have hnegM : (-M).charpoly = M.charpoly := by
    rw [← hconj, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU,
      Matrix.mul_one]
  conv_rhs => rw [← hnegM]
  have h1 : M.charpoly.comp (-Polynomial.X) =
      ((M.map (Polynomial.C : 𝔽 →+* 𝔽[X])).charpoly).eval (-Polynomial.X) := by
    rw [Matrix.charpoly_map, Polynomial.eval_map, Polynomial.comp_eq_sum_left,
      Polynomial.eval₂_eq_sum]
  have h2 : (-M).charpoly =
      (((-M).map (Polynomial.C : 𝔽 →+* 𝔽[X])).charpoly).eval Polynomial.X := by
    rw [Matrix.charpoly_map, Polynomial.eval_map, Polynomial.eval₂_C_X]
  rw [h1, h2, Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat : Matrix.scalar ι (-Polynomial.X : 𝔽[X]) - M.map Polynomial.C =
      -(Matrix.scalar ι (Polynomial.X : 𝔽[X]) - (-M).map Polynomial.C) := by
    ext i j : 2
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar, sub_eq_add_neg, add_comm]
    · simp [Matrix.scalar, hij]
  rw [hmat, Matrix.det_neg]

/-- Conjugation by an involution `U * M * U = -M` with `U * U = 1` implies sign-symmetric root
multiplicities for `M.charpoly`. -/
theorem rootMultiplicity_symm_of_conj_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝔽 : Type*} [Field 𝔽] (M U : Matrix ι ι 𝔽) (hUU : U * U = 1) (hconj : U * M * U = -M)
    (μ : 𝔽) : M.charpoly.rootMultiplicity μ = M.charpoly.rootMultiplicity (-μ) := by
  rw [← rootMultiplicity_comp_neg_X, charpoly_comp_neg_X_eq_of_conj_neg M U hUU hconj]
  have hconst : ((-1 : 𝔽[X]) ^ Fintype.card ι) = Polynomial.C ((-1 : 𝔽) ^ Fintype.card ι) := by
    simp
  have hne : ((-1 : 𝔽[X]) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hr0 : ((-1 : 𝔽[X]) ^ Fintype.card ι).rootMultiplicity μ = 0 := by
    rw [hconst, Polynomial.rootMultiplicity_C]
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne (Matrix.charpoly_monic M).ne_zero),
    hr0, zero_add]

private lemma sum_map_neg_multiset (m : Multiset ℝ) :
    (m.map (fun x : ℝ ↦ -x)).sum = -m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]; ring

/-- **Theorem 5.8(i) (real multiplicity symmetry)**: a finite simple graph `G` is bipartite if
and only if every real scalar `lam` has the same multiplicity as `-lam` in
`(G.adjMatrix ℝ).charpoly`. -/
theorem isBipartite_iff_rootMultiplicity_adjMatrix_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ lam : ℝ, (G.adjMatrix ℝ).charpoly.rootMultiplicity lam =
        (G.adjMatrix ℝ).charpoly.rootMultiplicity (-lam) := by
  constructor
  · intro hbip lam
    obtain ⟨c⟩ := hbip
    let U : Matrix V V ℝ := Matrix.diagonal fun v ↦ if c v = 0 then (1 : ℝ) else -1
    have hUU : U * U = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext u v
      by_cases huv : u = v
      · subst huv; simp; split_ifs <;> norm_num
      · simp [huv]
    have hconj : U * G.adjMatrix ℝ * U = -G.adjMatrix ℝ := by
      ext u v
      simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, adjMatrix_apply]
      by_cases huv : G.Adj u v
      · have hne : c u ≠ c v := c.valid huv
        have hcu := (c u).isLt; have hcv := (c v).isLt
        simp only [huv, ↓reduceIte, mul_one]
        split_ifs <;> simp_all
        omega
      · simp [huv]
    exact rootMultiplicity_symm_of_conj_neg (G.adjMatrix ℝ) U hUU hconj lam
  · intro hmult
    by_contra hnotbip
    have hodd := SimpleGraph.odd_oddGirth hnotbip
    have hpos_cnt := SimpleGraph.cycleCount_oddGirth_pos hnotbip
    have h3 : 3 ≤ G.oddGirth := SimpleGraph.three_le_oddGirth hnotbip
    have hsum_pos : 0 < ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ G.oddGirth := by
      rw [SimpleGraph.sum_adjEigenvalues_pow_oddGirth hnotbip]
      positivity
    have hroots : ∀ a : ℝ, ((G.adjMatrix ℝ).charpoly.roots.map (-·)).count a =
        (G.adjMatrix ℝ).charpoly.roots.count a := fun a ↦ by
      have hneg_a : (-(-a) : ℝ) = a := neg_neg a
      calc ((G.adjMatrix ℝ).charpoly.roots.map (-·)).count a
          = ((G.adjMatrix ℝ).charpoly.roots.map (-·)).count (-(-a)) := by rw [hneg_a]
        _ = (G.adjMatrix ℝ).charpoly.roots.count (-a) :=
            Multiset.count_map_eq_count' (-·) _ neg_injective (-a)
        _ = (G.adjMatrix ℝ).charpoly.rootMultiplicity (-a) := Polynomial.count_roots _
        _ = (G.adjMatrix ℝ).charpoly.rootMultiplicity a := (hmult a).symm
        _ = (G.adjMatrix ℝ).charpoly.roots.count a := (Polynomial.count_roots _).symm
    have hmeq : (G.adjMatrix ℝ).charpoly.roots.map (-·) = (G.adjMatrix ℝ).charpoly.roots :=
      Multiset.ext.mpr hroots
    have hsum0 : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ G.oddGirth = 0 := by
      have hms : (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ G.oddGirth) =
          ((G.adjMatrix ℝ).charpoly.roots.map (· ^ G.oddGirth)).sum := by
        rw [G.roots_charpoly_adjMatrix_real, Multiset.map_map, Function.comp_def]
        simp [Finset.sum_eq_multiset_sum]
      have hneg : ((G.adjMatrix ℝ).charpoly.roots.map (· ^ G.oddGirth)).sum =
          -((G.adjMatrix ℝ).charpoly.roots.map (· ^ G.oddGirth)).sum := by
        conv_lhs => rw [← hmeq, Multiset.map_map]
        have hfun : ((· ^ G.oddGirth) ∘ (-· : ℝ → ℝ)) = fun x ↦ -(x ^ G.oddGirth) := by
          ext x; simp [hodd.neg_pow]
        rw [hfun, show (fun x : ℝ ↦ -(x ^ G.oddGirth)) = ((-·) ∘ (· ^ G.oddGirth)) from rfl,
          ← Multiset.map_map, sum_map_neg_multiset]
      linarith
    linarith

/-- **Theorem 5.8(i) (ordered eigenvalues)**: when `G` is bipartite, the real adjacency
eigenvalues satisfy `G.adjEigenvalues i.rev = -G.adjEigenvalues i`. -/
theorem adjEigenvalues_rev_eq_neg_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i.rev = -G.adjEigenvalues i := by
  have hmult := (isBipartite_iff_rootMultiplicity_adjMatrix_real G).mp hbip
  have hroots : (G.adjMatrix ℝ).charpoly.roots.map (-·) = (G.adjMatrix ℝ).charpoly.roots := by
    refine Multiset.ext.mpr fun a ↦ ?_
    have hneg_a : (-(-a) : ℝ) = a := neg_neg a
    calc ((G.adjMatrix ℝ).charpoly.roots.map (-·)).count a
        = ((G.adjMatrix ℝ).charpoly.roots.map (-·)).count (-(-a)) := by rw [hneg_a]
      _ = (G.adjMatrix ℝ).charpoly.roots.count (-a) :=
          Multiset.count_map_eq_count' (-·) _ neg_injective (-a)
      _ = (G.adjMatrix ℝ).charpoly.rootMultiplicity (-a) := Polynomial.count_roots _
      _ = (G.adjMatrix ℝ).charpoly.rootMultiplicity a := (hmult a).symm
      _ = (G.adjMatrix ℝ).charpoly.roots.count a := (Polynomial.count_roots _).symm
  let f₁ : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
  let f₂ : Fin (Fintype.card V) → ℝ := fun j ↦ -G.adjEigenvalues j.rev
  have hf₁_anti : Antitone f₁ := G.adjEigenvalues_antitone
  have hf₂_anti : Antitone f₂ := fun a b hab ↦ by
    refine neg_le_neg (G.adjEigenvalues_antitone ?_)
    exact Fin.rev_le_rev.mpr hab
  have hm₁ : (List.ofFn f₁ : Multiset ℝ) = (G.adjMatrix ℝ).charpoly.roots := by
    rw [G.roots_charpoly_adjMatrix_real, ← Fin.univ_val_map]
  have hm₂ : (List.ofFn f₂ : Multiset ℝ) = (G.adjMatrix ℝ).charpoly.roots := by
    have hrev_map :
        (Finset.univ.val.map (Fin.rev (n := Fintype.card V))) =
          (Finset.univ : Finset (Fin (Fintype.card V))).val := by
      have hfs := Finset.map_univ_equiv (Equiv.ofBijective (Fin.rev (n := Fintype.card V))
        ⟨Fin.rev_injective, Fin.rev_surjective⟩)
      exact congrArg Finset.val hfs
    rw [← hroots, G.roots_charpoly_adjMatrix_real]
    have hl : (List.ofFn f₂ : Multiset ℝ) = Finset.univ.val.map f₂ := by
      rw [← Fin.univ_val_map]
    rw [hl, show f₂ = ((-·) ∘ G.adjEigenvalues) ∘ Fin.rev from rfl, ← Multiset.map_map,
      hrev_map, Multiset.map_map]
  have hperm : (List.ofFn f₁).Perm (List.ofFn f₂) :=
    Multiset.coe_eq_coe.mp (hm₁.trans hm₂.symm)
  have hlist : List.ofFn f₁ = List.ofFn f₂ := List.Sublist.antisymm
    (List.sublist_of_subperm_of_sortedGE hperm.subperm
      hf₁_anti.sortedGE_ofFn hf₂_anti.sortedGE_ofFn)
    (List.sublist_of_subperm_of_sortedGE hperm.symm.subperm
      hf₂_anti.sortedGE_ofFn hf₁_anti.sortedGE_ofFn)
  have hfun := List.ofFn_inj.mp hlist
  have hi := congrFun hfun i.rev
  dsimp only [f₁, f₂] at hi
  rwa [Fin.rev_rev] at hi

private lemma charpoly_adjMatrix_complex_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i : ℂ)) := by
  have hmap : G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofRealHom := by
    ext u v; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  rw [hmap, Matrix.charpoly_map, G.charpoly_adjMatrix_real_eq_prod, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; simp

/-- **Theorem 5.8(i) (eigenvalue statement)**: `G` is bipartite iff for each eigenvalue
`lam ∈ spectrum ℝ (G.adjMatrix ℝ)`, `-lam ∈ spectrum ℝ (G.adjMatrix ℝ)` with equal multiplicity. -/
theorem isBipartite_iff_forall_mem_spectrum_adjMatrix_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ lam ∈ spectrum ℝ (G.adjMatrix ℝ),
        -lam ∈ spectrum ℝ (G.adjMatrix ℝ) ∧
          (G.adjMatrix ℝ).charpoly.rootMultiplicity lam =
            (G.adjMatrix ℝ).charpoly.rootMultiplicity (-lam) := by
  rw [isBipartite_iff_rootMultiplicity_adjMatrix_real]
  constructor
  · intro h lam hlam
    refine ⟨?_, h lam⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.rootMultiplicity_pos
      (Matrix.charpoly_monic _).ne_zero, ← h lam, Polynomial.rootMultiplicity_pos
      (Matrix.charpoly_monic _).ne_zero]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hlam
  · intro h lam
    by_cases hmem : lam ∈ spectrum ℝ (G.adjMatrix ℝ)
    · exact (h lam hmem).2
    · have h1 : (G.adjMatrix ℝ).charpoly.rootMultiplicity lam = 0 := by
        rw [Polynomial.rootMultiplicity_eq_zero]
        exact mt Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hmem
      have h2 : (G.adjMatrix ℝ).charpoly.rootMultiplicity (-lam) = 0 := by
        rw [Polynomial.rootMultiplicity_eq_zero]
        intro hroot
        have hmem_neg : -lam ∈ spectrum ℝ (G.adjMatrix ℝ) :=
          Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
        have hmem_pos := (h (-lam) hmem_neg).1
        rw [neg_neg] at hmem_pos
        exact hmem hmem_pos
      rw [h1, h2]

/-- **Theorem 5.8(i) (complex multiplicity symmetry)**: `G` is bipartite iff every complex scalar
`lam` has equal multiplicity to `-lam` in `(G.adjMatrix ℂ).charpoly`. -/
theorem isBipartite_iff_rootMultiplicity_adjMatrix_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ lam : ℂ, (G.adjMatrix ℂ).charpoly.rootMultiplicity lam =
        (G.adjMatrix ℂ).charpoly.rootMultiplicity (-lam) := by
  have hmap : G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofRealHom := by
    ext u v; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  have hmult_ofReal : ∀ r : ℝ,
      (G.adjMatrix ℂ).charpoly.rootMultiplicity (r : ℂ) =
        (G.adjMatrix ℝ).charpoly.rootMultiplicity r := fun r ↦ by
    rw [hmap, Matrix.charpoly_map]
    exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective r).symm
  rw [isBipartite_iff_rootMultiplicity_adjMatrix_real]
  constructor
  · intro h lam
    by_cases him : lam.im = 0
    · have hlam : lam = (lam.re : ℂ) := Complex.ext rfl him
      rw [hlam, ← Complex.ofReal_neg, hmult_ofReal, hmult_ofReal]
      exact h lam.re
    · have h0 : ∀ z : ℂ, z.im ≠ 0 → (G.adjMatrix ℂ).charpoly.rootMultiplicity z = 0 := by
        intro z hz
        refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ?_
        rw [Polynomial.IsRoot.def, charpoly_adjMatrix_complex_eq_prod, Polynomial.eval_prod,
          Finset.prod_eq_zero_iff] at hroot
        obtain ⟨i, _, hi⟩ := hroot
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
        exact hz (by rw [hi, Complex.ofReal_im])
      rw [h0 lam him, h0 (-lam) (by simpa using him)]
  · intro h r
    have hr := h (r : ℂ)
    rw [← Complex.ofReal_neg, hmult_ofReal r, hmult_ofReal (-r)] at hr
    exact hr

/-- **Theorem 5.8(ii) (`\label{a-bipartite}`)**: if `G` is connected, then `G` is bipartite if and
only if `-G.adjSpectralRadius` is an eigenvalue of `G.adjMatrix ℝ`. -/
theorem isBipartite_iff_neg_adjSpectralRadius_mem_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsBipartite ↔ -G.adjSpectralRadius ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro hbip
    have h0 : G.adjSpectralRadius ∈ spectrum ℝ (G.adjMatrix ℝ) := by
      rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact G.eval_charpoly_adjMatrix_adjEigenvalues ⟨0, Fintype.card_pos⟩
    exact ((isBipartite_iff_forall_mem_spectrum_adjMatrix_real G).mp hbip _ h0).1
  · intro hmem
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · have hbot : G = ⊥ := Subsingleton.elim G ⊥
      subst hbot; exact SimpleGraph.IsBipartite.bot V
    · obtain ⟨x, hx0, hAx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
      obtain ⟨w, hw_pos, _, hAw⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
      set ρ := G.adjSpectralRadius
      let absX : V → ℝ := fun v ↦ |x v|
      have hadj_mul : ∀ u : V, (G.adjMatrix ℝ *ᵥ x) u = ∑ v ∈ G.neighborFinset u, x v :=
        fun u ↦ by
          rw [Matrix.mulVec, dotProduct]
          simp only [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          congr 1; ext v; simp [G.mem_neighborFinset]
      have hadj_abs : ∀ u : V, (G.adjMatrix ℝ *ᵥ absX) u =
          ∑ v ∈ G.neighborFinset u, |x v| := fun u ↦ by
        rw [Matrix.mulVec, dotProduct]
        simp only [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        congr 1; ext v; simp [G.mem_neighborFinset]
      have hle_abs : ∀ u : V, ρ * absX u ≤ (G.adjMatrix ℝ *ᵥ absX) u := fun u ↦ by
        have hu : ρ * absX u = |(G.adjMatrix ℝ *ᵥ x) u| := by
          rw [hAx]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg,
            abs_of_nonneg G.adjSpectralRadius_nonneg, absX, ρ]
        rw [hu, hadj_mul, hadj_abs]
        exact Finset.abs_sum_le_sum_abs _ _
      have hdot_eq : dotProduct w (G.adjMatrix ℝ *ᵥ absX - ρ • absX) = 0 := by
        rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          G.transpose_adjMatrix, hAw, smul_dotProduct, dotProduct_smul, sub_self]
      have hterm0 : ∀ u ∈ (Finset.univ : Finset V),
          w u * ((G.adjMatrix ℝ *ᵥ absX) u - ρ * absX u) = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ ?_).mp hdot_eq
        exact mul_nonneg (hw_pos u).le (sub_nonneg.mpr (hle_abs u))
      have hA_abs : G.adjMatrix ℝ *ᵥ absX = ρ • absX := by
        ext u
        have h0 := (mul_eq_zero.mp (hterm0 u (Finset.mem_univ u))).resolve_left (hw_pos u).ne'
        exact sub_eq_zero.mp h0
      have habs_ne : absX ≠ 0 := fun h0 ↦ hx0 (funext fun u ↦ abs_eq_zero.mp (congrFun h0 u))
      have habs_pos : ∀ u : V, 0 < absX u :=
        hconn.pos_of_adjMatrix_mulVec_eq_smul (fun u ↦ abs_nonneg _) habs_ne hA_abs
      have hx_ne : ∀ u : V, x u ≠ 0 := fun u ↦ abs_pos.mp (habs_pos u)
      have hadj_opp : ∀ u v : V, G.Adj u v → (0 < x u ↔ x v < 0) := by
        intro u v huv
        have hsum_raw : ∑ y ∈ G.neighborFinset u, x y = -ρ * x u := by
          rw [← hadj_mul, hAx]; simp [ρ]
        have hsign : ∀ {a b : V}, G.Adj a b → 0 < x a → x b < 0 := by
          intro a b hab ha
          have hsum_a : ∑ y ∈ G.neighborFinset a, (|x y| + x y) = 0 := by
            have ha_abs : ∑ y ∈ G.neighborFinset a, |x y| = ρ * x a := by
              rw [← hadj_abs, hA_abs]; simp [absX, abs_of_pos ha]
            have ha_raw : ∑ y ∈ G.neighborFinset a, x y = -ρ * x a := by
              rw [← hadj_mul, hAx]; simp [ρ]
            rw [Finset.sum_add_distrib, ha_abs, ha_raw]; ring
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
            linarith [neg_abs_le (x y)]).mp hsum_a b ((G.mem_neighborFinset a b).mpr hab)
          have hle0 : x b ≤ 0 := by linarith [le_abs_self (x b)]
          exact lt_of_le_of_ne hle0 (hx_ne b)
        refine ⟨fun hu ↦ hsign huv hu, fun hv ↦ ?_⟩
        by_contra hnu
        have hu_neg : x u < 0 := lt_of_le_of_ne (not_lt.mp hnu) (hx_ne u)
        have hsum_u : ∑ y ∈ G.neighborFinset u, (|x y| - x y) = 0 := by
          have hu_abs : ∑ y ∈ G.neighborFinset u, |x y| = ρ * (-x u) := by
            rw [← hadj_abs, hA_abs]; simp [absX, abs_of_neg hu_neg]
          rw [Finset.sum_sub_distrib, hu_abs, hsum_raw]; ring
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
          linarith [le_abs_self (x y)]).mp hsum_u v ((G.mem_neighborFinset u v).mpr huv)
        have hv0 : 0 ≤ x v := by linarith [neg_abs_le (x v)]
        linarith
      refine ⟨SimpleGraph.Coloring.mk (fun u ↦ if 0 < x u then (0 : Fin 2) else 1) ?_⟩
      intro u v huv
      by_cases hu : 0 < x u
      · have hv : x v < 0 := (hadj_opp u v huv).mp hu
        simp [hu, not_lt.mpr hv.le]
      · have hv : 0 < x v := (hadj_opp v u huv.symm).mpr (lt_of_le_of_ne (not_lt.mp hu) (hx_ne u))
        simp [hu, hv]

end Theorem58

/-! ### 2. Core Reduction and Real Spectral Radius Membership -/

section CoreAndSpectralRadius

private lemma isBipartite_induce_ne_iff_of_degree_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 1) :
    G.IsBipartite ↔ (G.induce {x : V | x ≠ v}).IsBipartite := by
  classical
  constructor
  · rintro ⟨c⟩
    exact ⟨c.comp (SimpleGraph.Embedding.induce {x : V | x ≠ v}).toHom⟩
  · rintro ⟨c'⟩
    have hp : G.IsPendant v := hdeg
    obtain ⟨u, huv, _⟩ := hp.existsUnique_adj
    have hu_ne : u ≠ v := huv.ne'
    let col : V → Fin 2 := fun x ↦
      if hx : x = v then 1 - c' ⟨u, hu_ne⟩ else c' ⟨x, hx⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro a b hab
    by_cases ha : a = v
    · have hvb : G.Adj v b := ha ▸ hab
      have hmem : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hvb
      rw [hp.neighborFinset_eq_singleton huv, Finset.mem_singleton] at hmem
      have h1 : col a = 1 - c' ⟨u, hu_ne⟩ := by simp [col, ha]
      have h2 : col b = c' ⟨u, hu_ne⟩ := by simp [col, hmem, hu_ne]
      rw [h1, h2]
      exact (by decide : ∀ k : Fin 2, 1 - k ≠ k) (c' ⟨u, hu_ne⟩)
    · by_cases hb : b = v
      · have hva : G.Adj v a := (hb ▸ hab).symm
        have hmem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr hva
        rw [hp.neighborFinset_eq_singleton huv, Finset.mem_singleton] at hmem
        have h1 : col a = c' ⟨u, hu_ne⟩ := by simp [col, hmem, hu_ne]
        have h2 : col b = 1 - c' ⟨u, hu_ne⟩ := by simp [col, hb]
        rw [h1, h2]
        exact (by decide : ∀ k : Fin 2, k ≠ 1 - k) (c' ⟨u, hu_ne⟩)
      · have h1 : col a = c' ⟨a, ha⟩ := by simp [col, ha]
        have h2 : col b = c' ⟨b, hb⟩ := by simp [col, hb]
        rw [h1, h2]
        exact c'.valid (show (G.induce {x : V | x ≠ v}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

private lemma not_isAcyclic_induce_ne_of_deg_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnotacyc : ¬ G.IsAcyclic) {v : V}
    (hdeg : G.degree v = 1) : ¬ (G.induce {x : V | x ≠ v}).IsAcyclic := by
  rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnotacyc ⊢
  obtain ⟨u, c, hc⟩ := hnotacyc
  have hnot : v ∉ c.support := fun hmem ↦ by
    have h2 := SimpleGraph.two_le_degree_of_mem_cycle_support hc hmem; omega
  have hmem : ∀ z ∈ c.support, z ∈ ({x : V | x ≠ v} : Set V) := fun z hz heq ↦ hnot (heq ▸ hz)
  refine ⟨⟨u, hmem u c.start_mem_support⟩, c.induce {x : V | x ≠ v} hmem, ?_⟩
  exact SimpleGraph.Walk.IsCycle.of_map (by rw [Walk.map_induce]; exact hc)

private def induceFinsetEmbIso {V : Type*} (G : SimpleGraph V) {s : Set V} (S₁ : Finset s) :
    (G.induce (S₁.map ⟨Subtype.val, Subtype.val_injective⟩ : Set V)) ≃g
      ((G.induce s).induce (S₁ : Set s)) where
  toFun x := ⟨⟨x.1, by
    have hx := x.2
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, _, hy⟩ := hx; exact hy ▸ y.2⟩, by
    have hx := x.2
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : (⟨x.1, hyx ▸ y.2⟩ : s) = y := Subtype.ext hyx.symm
    exact this ▸ hy⟩
  invFun y := ⟨y.1.1, by
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
    exact ⟨y.1, y.2, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rfl

private lemma exists_core_induce_charpoly_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → ¬ G.IsAcyclic →
      ∃ (S : Finset V) (k : ℕ), S.Nonempty ∧ (G.induce (S : Set V)).Connected ∧
        ¬ (G.induce (S : Set V)).IsAcyclic ∧
        (∀ w : (S : Set V), 2 ≤ (G.induce (S : Set V)).degree w) ∧
        (G.IsBipartite ↔ (G.induce (S : Set V)).IsBipartite) ∧
        (nonBacktrackingMatrix G ℝ).charpoly =
          Polynomial.X ^ k * (nonBacktrackingMatrix (G.induce (S : Set V)) ℝ).charpoly ∧
        (nonBacktrackingMatrix G ℂ).charpoly =
          Polynomial.X ^ k * (nonBacktrackingMatrix (G.induce (S : Set V)) ℂ).charpoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hn hconn hnotacyc
    by_cases hall : ∀ v : V, 2 ≤ G.degree v
    · let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
        { toFun := Subtype.val, invFun := fun v ↦ ⟨v, by simp⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by rfl }
      refine ⟨Finset.univ, 0, Finset.univ_nonempty_iff.mpr hconn.nonempty,
        e.connected_iff.mpr hconn, fun hacyc ↦ hnotacyc (e.symm.isAcyclic_iff.mpr hacyc),
        fun w ↦ by rw [← e.degree_eq w]; exact hall w.1, ?_, ?_, ?_⟩
      · exact ⟨fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩⟩
      · rw [pow_zero, one_mul, ← Matrix.charpoly_reindex (isoDartEquiv e),
          reindex_nonBacktrackingMatrix ℝ e]
      · rw [pow_zero, one_mul, ← Matrix.charpoly_reindex (isoDartEquiv e),
          reindex_nonBacktrackingMatrix ℂ e]
    · push Not at hall; obtain ⟨v, hv⟩ := hall
      have h3 : 3 ≤ Fintype.card V := SimpleGraph.three_le_card_of_not_isAcyclic hnotacyc
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hmin1 : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
      have hv1 : 1 ≤ G.degree v := hmin1.trans (G.minDegree_le_degree v)
      have hdeg : G.degree v = 1 := by omega
      let s : Set V := {x : V | x ≠ v}; let G₁ := G.induce s
      have hs_eq : s = ({v}ᶜ : Set V) := rfl
      have hconn₁ : G₁.Connected := by
        dsimp only [G₁]; rw [hs_eq]; exact hconn.induce_compl_singleton_of_degree_eq_one hdeg
      have hnotacyc₁ : ¬ G₁.IsAcyclic := not_isAcyclic_induce_ne_of_deg_eq_one G hnotacyc hdeg
      have hcard₁ : Fintype.card s < n := by
        have e : s ≃ {x : V // x ≠ v} := Equiv.subtypeEquivRight fun _ ↦ Iff.of_eq Set.mem_ofPred_eq
        rw [Fintype.card_congr e, Fintype.card_subtype_compl,
          show Fintype.card {x : V // x = v} = 1 from Fintype.card_unique, hn]
        omega
      obtain ⟨S₁, k₁, hS₁_ne, hS₁_conn, hS₁_notacyc, hS₁_deg, hS₁_bip, hS₁_R, hS₁_C⟩ :=
        ih (Fintype.card s) hcard₁ G₁ rfl hconn₁ hnotacyc₁
      let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
      let eiso := induceFinsetEmbIso G S₁
      have hbip_iso : G₁.IsBipartite ↔ (G.induce (S : Set V)).IsBipartite :=
        hS₁_bip.trans ⟨fun ⟨c⟩ ↦ ⟨c.comp eiso.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp eiso.symm.toHom⟩⟩
      refine ⟨S, 2 + k₁, Finset.map_nonempty.mpr hS₁_ne, eiso.connected_iff.mpr hS₁_conn,
        fun hacyc ↦ hS₁_notacyc (eiso.isAcyclic_iff.mp hacyc),
        fun w ↦ by rw [← eiso.degree_eq w]; exact hS₁_deg (eiso w),
        (isBipartite_induce_ne_iff_of_degree_eq_one G hdeg).trans hbip_iso, ?_, ?_⟩
      · rw [charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne G hdeg ℝ, hS₁_R, ← mul_assoc,
          ← pow_add, ← Matrix.charpoly_reindex (isoDartEquiv eiso),
          reindex_nonBacktrackingMatrix ℝ eiso]
      · rw [charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne G hdeg ℂ, hS₁_C, ← mul_assoc,
          ← pow_add, ← Matrix.charpoly_reindex (isoDartEquiv eiso),
          reindex_nonBacktrackingMatrix ℂ eiso]

/-- Core extraction preserving connectedness, non-acyclicity, `2 ≤ degree`, bipartiteness, and
the characteristic polynomial and real spectral radius of `B`. -/
theorem exists_core_induce_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hnotacyc : ¬ G.IsAcyclic) :
    ∃ (S : Finset V) (k : ℕ), S.Nonempty ∧ (G.induce (S : Set V)).Connected ∧
      ¬ (G.induce (S : Set V)).IsAcyclic ∧
      (∀ w : (S : Set V), 2 ≤ (G.induce (S : Set V)).degree w) ∧
      (G.IsBipartite ↔ (G.induce (S : Set V)).IsBipartite) ∧
      (nonBacktrackingMatrix G ℝ).charpoly =
        Polynomial.X ^ k * (nonBacktrackingMatrix (G.induce (S : Set V)) ℝ).charpoly ∧
      (nonBacktrackingMatrix G ℂ).charpoly =
        Polynomial.X ^ k * (nonBacktrackingMatrix (G.induce (S : Set V)) ℂ).charpoly ∧
      (nonBacktrackingMatrix G ℝ).realSpectralRadius =
        (nonBacktrackingMatrix (G.induce (S : Set V)) ℝ).realSpectralRadius := by
  obtain ⟨S, k, h1, h2, h3, h4, h5, hR, hC⟩ :=
    exists_core_induce_charpoly_aux (Fintype.card V) G rfl hconn hnotacyc
  exact ⟨S, k, h1, h2, h3, h4, h5, hR, hC,
    realSpectralRadius_eq_of_charpoly_eq_X_pow_mul _ _ k hR⟩

/-- Every connected finite graph with minimum degree at least `2` has `1 ≤ ρ(B)`. -/
theorem realSpectralRadius_ge_one_of_two_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    1 ≤ (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h2 : 2 ≤ G.degree v₀ := hdeg v₀
  rw [← G.card_neighborFinset_eq_degree] at h2
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  have hne : v₀ ≠ w₀ := G.ne_of_adj ((G.mem_neighborFinset v₀ w₀).mp hw₀)
  have : Nontrivial V := ⟨⟨v₀, w₀, hne⟩⟩
  by_cases hreg2 : G.IsRegularOfDegree 2
  · rw [realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree G hconn hreg2]
    norm_num
  · have hmin : 2 ≤ G.minDegree := G.le_minDegree_of_forall_le_degree 2 hdeg
    exact (one_lt_realSpectralRadius_nonBacktrackingMatrix G hconn hreg2 hmin).le

/-- For any connected finite simple graph on a nontrivial vertex type `V`, the real spectral
radius `(nonBacktrackingMatrix G ℝ).realSpectralRadius` lies in
`spectrum ℂ (nonBacktrackingMatrix G ℂ)`. -/
theorem realSpectralRadius_nonBacktrackingMatrix_mem_spectrum_complex
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ∈
      spectrum ℂ (nonBacktrackingMatrix G ℂ) := by
  by_cases hacyc : G.IsAcyclic
  · have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial V›
    rw [realSpectralRadius_nonBacktrackingMatrix_of_isTree G ⟨hconn, hacyc⟩, Complex.ofReal_zero,
      spectrum_nonBacktrackingMatrix_of_isTree G ⟨hconn, hacyc⟩ ℂ]
    simp [h2]
  · obtain ⟨S, _, hS_ne, hS_conn, hS_notacyc, hS_deg, _, _, hC, hrad⟩ :=
      exists_core_induce_charpoly G hconn hacyc
    let G' := G.induce (S : Set V)
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    have hr1 : 1 ≤ (nonBacktrackingMatrix G' ℝ).realSpectralRadius :=
      realSpectralRadius_ge_one_of_two_le_degree G' hS_conn hS_deg
    have hr_mem : ((nonBacktrackingMatrix G' ℝ).realSpectralRadius : ℂ) ∈
        spectrum ℂ (nonBacktrackingMatrix G' ℂ) := by
      by_cases hreg2 : G'.IsRegularOfDegree 2
      · obtain ⟨n, hn, ⟨e⟩⟩ :=
          (isRegularOfDegree_two_iff_exists_iso_cycleGraph G' hS_conn).mp hreg2
        have hnt' : Nontrivial (S : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by
          rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]; omega)
        have h1 : (nonBacktrackingMatrix G' ℝ).realSpectralRadius = 1 := by
          rw [realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree
            G' hS_conn hreg2]
          norm_num
        rw [h1, Complex.ofReal_one, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
          ← Matrix.charpoly_reindex (isoDartEquiv e), reindex_nonBacktrackingMatrix ℂ e,
          charpoly_nonBacktrackingMatrix_cycleGraph ℂ hn]
        simp
      · have hirred := nonBacktrackingMatrix_isIrreducible G' hS_conn hreg2 hS_deg
        have hnt' : Nontrivial (S : Set V) := by
          have h3 := SimpleGraph.three_le_card_of_not_isAcyclic hS_notacyc
          exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have : Nonempty G'.Dart := nonempty_dart_of_connected hS_conn
        obtain ⟨r, u, _, _, hu_pos, _, hBu, _, _⟩ :=
          Matrix.exists_left_right_perron_eigenvectors hirred
        have hr_eq : (nonBacktrackingMatrix G' ℝ).realSpectralRadius = r :=
          Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
            (nonBacktrackingMatrix_nonneg G' ℝ) hu_pos hBu
        have hBuC : nonBacktrackingMatrix G' ℂ *ᵥ (fun d ↦ (u d : ℂ)) =
            (r : ℂ) • (fun d ↦ (u d : ℂ)) := by
          ext d
          have hd := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun hBu d)
          simpa [Matrix.mulVec, dotProduct, nonBacktrackingMatrix_apply,
            apply_ite Complex.ofReal] using hd
        have hu_ne : (fun d ↦ (u d : ℂ)) ≠ 0 := by
          obtain ⟨d₀⟩ := ‹Nonempty G'.Dart›
          intro h0
          have := Complex.ofReal_injective (by simpa using congrFun h0 d₀)
          exact (hu_pos d₀).ne' this
        rw [hr_eq]
        exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hu_ne, hBuC⟩
    rw [hrad]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hr_mem ⊢
    rw [hC, Polynomial.eval_mul, hr_mem, mul_zero]

/-- For any connected finite simple graph on a nonempty vertex type `V`, the real spectral
radius `(iharaMatrix G ℝ).realSpectralRadius` lies in `spectrum ℂ (iharaMatrix G ℂ)`. -/
theorem realSpectralRadius_iharaMatrix_mem_spectrum_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ((iharaMatrix G ℝ).realSpectralRadius : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) := by
  have : Nonempty V := hconn.nonempty
  by_cases hacyc : G.IsAcyclic
  · have hrad1 : (iharaMatrix G ℝ).realSpectralRadius = 1 := by
      have hof : ENNReal.ofReal (iharaMatrix G ℝ).realSpectralRadius = ENNReal.ofReal 1 := by
        rw [(iharaMatrix G ℝ).ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun μ hμ ↦ ?_
          have hμ' : μ ∈ spectrum ℂ (iharaMatrix G ℂ) := by simpa [map_iharaMatrix] using hμ
          have hchar : (iharaMatrix G ℂ).charpoly =
              ((Polynomial.X : ℂ[X]) ^ 2 - 1) * Polynomial.X ^ (2 * (Fintype.card V - 1)) := by
            have hid := pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix G ℂ
            have hcard : #G.edgeFinset + 1 = Fintype.card V :=
              (⟨hconn, hacyc⟩ : G.IsTree).card_edgeFinset
            have he_sub : Fintype.card V - 1 = #G.edgeFinset := by omega
            rw [charpoly_nonBacktrackingMatrix_of_isTree G ⟨hconn, hacyc⟩ ℂ, he_sub, ← hcard,
              pow_succ, mul_assoc] at hid
            rw [he_sub]
            exact (((Polynomial.monic_X_pow_sub_C (1 : ℂ) (by norm_num)).pow
              #G.edgeFinset).isRegular.left hid).symm
          rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar,
            Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, sub_eq_zero,
            sq_eq_one_iff] at hμ'
          rcases hμ' with (rfl | rfl) | hpow0
          · simp
          · simp
          · rcases eq_zero_or_neZero (2 * (Fintype.card V - 1)) with h0 | hne0
            · rw [h0, pow_zero] at hpow0; exact absurd hpow0 one_ne_zero
            · have h0 : μ = 0 := (pow_eq_zero_iff (NeZero.ne _)).mp hpow0
              subst h0; simp
        · have h1 : (1 : ℂ) ∈ spectrum ℂ ((iharaMatrix G ℝ).map Complex.ofRealHom) := by
            simpa [map_iharaMatrix] using one_mem_spectrum_iharaMatrix G ℂ
          rw [ENNReal.ofReal_one, show (1 : ℝ≥0∞) = (‖(1 : ℂ)‖₊ : ℝ≥0∞) by simp]
          exact le_iSup₂_of_le (1 : ℂ) h1 le_rfl
      exact (ENNReal.ofReal_eq_ofReal_iff (iharaMatrix G ℝ).realSpectralRadius_nonneg
        zero_le_one).mp hof
    rw [hrad1, Complex.ofReal_one]
    exact one_mem_spectrum_iharaMatrix G ℂ
  · have h3 : 3 ≤ Fintype.card V := SimpleGraph.three_le_card_of_not_isAcyclic hacyc
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hKeqB : (iharaMatrix G ℝ).realSpectralRadius =
        (nonBacktrackingMatrix G ℝ).realSpectralRadius :=
      realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix_of_not_isAcyclic G hconn hacyc
    have hmemB := realSpectralRadius_nonBacktrackingMatrix_mem_spectrum_complex G hconn
    have hr1 : 1 ≤ (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
      obtain ⟨S, _, _, hS_conn, _, hS_deg, _, _, _, hrad⟩ :=
        exists_core_induce_charpoly G hconn hacyc
      rw [hrad]
      exact realSpectralRadius_ge_one_of_two_le_degree _ hS_conn hS_deg
    rw [hKeqB]
    rcases eq_or_lt_of_le hr1 with h1 | hgt1
    · rw [← h1, Complex.ofReal_one]; exact one_mem_spectrum_iharaMatrix G ℂ
    · have hne1 : ((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ≠ 1 :=
        fun h ↦ hgt1.ne' (Complex.ofReal_injective (by simpa using h))
      have hne_neg1 : ((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ≠ -1 := fun h ↦ by
        have h' : (nonBacktrackingMatrix G ℝ).realSpectralRadius = -1 :=
          Complex.ofReal_injective (by simpa using h)
        linarith
      have hset := spectrum_nonBacktrackingMatrix_diff_pm_one G ℂ
      have hmem' : ((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ∈
          {μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) | μ ≠ 1 ∧ μ ≠ -1} :=
        ⟨hmemB, hne1, hne_neg1⟩
      rw [hset] at hmem'
      exact hmem'.1

end CoreAndSpectralRadius

end Papers.arxiv_2011_09385
