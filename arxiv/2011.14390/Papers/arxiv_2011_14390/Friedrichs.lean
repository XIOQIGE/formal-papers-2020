module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Goncharov, "Rota-Baxter operators on
   cocommutative Hopf algebras", arXiv:2011.14390, https://arxiv.org/abs/2011.14390, DOI:
   https://doi.org/10.1016/j.jalgebra.2021.04.024. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PostLie
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra

import PaperLib.Algebra.Bialgebra.PrimitiveEmbedding
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Friedrichs' Theorem on Universal Enveloping Algebras

This module establishes Friedrichs' theorem for universal enveloping algebras over fields of
characteristic zero, identifying the primitive elements of `UniversalEnvelopingAlgebra F L` with
`Set.range (UniversalEnvelopingAlgebra.ι F)` and inducing the Lie algebra equivalence
`L ≃ₗ⁅F⁆ Bialgebra.primitiveLieSubalgebra F (UniversalEnvelopingAlgebra F L)`, together with a
characteristic-2 sharpness counterexample over `ZMod 2`. All declarations are proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2011_14390.Friedrichs.isPrimitiveElem_ι`: every canonical Lie generator
  `UniversalEnvelopingAlgebra.ι R x` is primitive.
- `Papers.arxiv_2011_14390.Friedrichs.isPrimitiveElem_iff_mem_range_ι`: Friedrichs' theorem over
  a field `F` of characteristic zero.
- `Papers.arxiv_2011_14390.Friedrichs.bijective_primitiveLieHom`,
  `Papers.arxiv_2011_14390.Friedrichs.primitiveLieEquiv`,
  `Papers.arxiv_2011_14390.Friedrichs.primitiveLieEquiv_apply`,
  `Papers.arxiv_2011_14390.Friedrichs.ι_primitiveLieEquiv_symm`: the canonical Lie algebra
  isomorphism `L ≃ₗ⁅F⁆ Bialgebra.primitiveLieSubalgebra F (UniversalEnvelopingAlgebra F L)`.
- `Papers.arxiv_2011_14390.Friedrichs.exists_isPrimitiveElem_not_mem_range_ι_zmodTwo`:
  characteristic-2 sharpness counterexample showing `ι (ofAbelian 1) ^ 2` is primitive outside
  `Set.range (UniversalEnvelopingAlgebra.ι (ZMod 2))`.

## Source correspondence

- `main.tex` (`arXiv:2011.14390`), §3 (lines 366–383):
  identification of the primitive elements of $U(\mathfrak{g})$ with $\mathfrak{g}$ underlying
  restriction and correspondence of Rota–Baxter operators on universal enveloping algebras;
  formalized by `isPrimitiveElem_iff_mem_range_ι` and `primitiveLieEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390.Friedrichs

open scoped TensorProduct
open Coalgebra

section Primitive
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every canonical Lie generator `UniversalEnvelopingAlgebra.ι R x` in
`UniversalEnvelopingAlgebra R L` is primitive. -/
theorem isPrimitiveElem_ι (x : L) :
    Bialgebra.IsPrimitiveElem R (UniversalEnvelopingAlgebra.ι R x) := by
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul,
    TauCeti.UniversalEnvelopingAlgebra.comul_ι, add_comm]

end Primitive

section Friedrichs
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
local notation "U" => UniversalEnvelopingAlgebra F L

private lemma reducedIteratedComul_eq_zero_of_isPrimitiveElem {r : ℕ} (hr : 1 ≤ r)
    {u : U} (hu : Bialgebra.IsPrimitiveElem F u) :
    Bialgebra.reducedIteratedComul F U r u = 0 := by
  simpa using Bialgebra.reducedIteratedComul_listOfFn_prod_eq_zero (K := F) (H := U)
    (m := 1) (r := r) (u := fun _ ↦ u) (fun _ ↦ hu) (by omega)

private lemma exists_dual_coords_of_linearIndependent {ι : Type*} [DecidableEq ι]
    {v : ι → U} (hli : LinearIndependent F v) :
    ∃ ψ : ι → U →ₗ[F] F, ∀ i j : ι, ψ i (v j) = if j = i then 1 else 0 := by
  let b := Module.Basis.span hli
  have hex : ∀ i : ι, ∃ φ : U →ₗ[F] F, ∀ j : ι, φ (v j) = if j = i then 1 else 0 := fun i ↦ by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord i)
    refine ⟨φ, fun j ↦ ?_⟩
    have hval := LinearMap.congr_fun hφ ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hval
    rw [hval, ← Module.Basis.span_apply hli j]
    simp [b, Module.Basis.coord_apply, Finsupp.single_apply]
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

variable [CharZero F]

private lemma count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] (n : ℕ) (f : Fin n → α)
    (a : α) : (List.ofFn f).count a = (Finset.univ.filter (fun k : Fin n ↦ f k = a)).card := by
  rw [List.count_eq_length_filter]
  have hl : (List.ofFn f).filter (fun x ↦ x == a) =
      ((List.finRange n).filter (fun k ↦ f k == a)).map f := by
    rw [List.ofFn_eq_map, List.filter_map]; rfl
  rw [hl, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext k; simp

private lemma list_ofFn_getElem_perm {α : Type*} (l : List α) (σ : Equiv.Perm (Fin l.length)) :
    (List.ofFn (fun k : Fin l.length ↦ l[σ k])).Perm l := by
  classical
  rw [List.perm_iff_count]; intro a
  conv_rhs => rw [← List.ofFn_getElem (xs := l)]
  rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
  exact Finset.card_bij (fun k _ ↦ σ k)
    (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.1 hk).2⟩, by simp⟩)

private lemma symmListProd_sub_prod_mem_pbwFiltrationPrevious {ι : Type*} (b : Module.Basis ι F L)
    (l : List ι) :
    Bialgebra.symmListProd F (fun i ↦ UniversalEnvelopingAlgebra.ι F (b i)) l -
        ((l.map b).map ⇑(UniversalEnvelopingAlgebra.ι F)).prod ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious F L l.length := by
  let v : ι → U := fun i ↦ UniversalEnvelopingAlgebra.ι F (b i)
  have hfac : (l.length.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hdiff : ∀ σ : Equiv.Perm (Fin l.length),
      (List.ofFn (fun k : Fin l.length ↦ v l[σ k])).prod -
          ((l.map b).map ⇑(UniversalEnvelopingAlgebra.ι F)).prod ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious F L l.length := fun σ ↦ by
    have hmap : List.ofFn (fun k : Fin l.length ↦ v l[σ k]) =
        ((List.ofFn (fun k : Fin l.length ↦ l[σ k])).map b).map
          ⇑(UniversalEnvelopingAlgebra.ι F) := by rw [List.map_ofFn, List.map_ofFn]; rfl
    rw [hmap]
    simpa [List.length_map, List.length_ofFn] using
      TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_sub_prod_map_ι_mem_pbwFiltrationPrevious_of_perm
        F L ((list_ofFn_getElem_perm l σ).map b)
  have hsmul := Submodule.smul_mem _ (l.length.factorial : F)⁻¹
    (Submodule.sum_mem (TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious F L l.length)
      fun σ (_ : σ ∈ Finset.univ) ↦ hdiff σ)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul F, smul_sub, smul_smul, inv_mul_cancel₀ hfac,
    one_smul] at hsmul
  rwa [Bialgebra.symmListProd_def]

private lemma surjective_symmPrimMap_of_basis {ι : Type*} (b : Module.Basis ι F L) :
    Function.Surjective
      (Bialgebra.symmPrimMap (K := F) (fun i ↦ UniversalEnvelopingAlgebra.ι F (b i))) := by
  classical
  let v : ι → U := fun i ↦ UniversalEnvelopingAlgebra.ι F (b i)
  let R : Submodule F U := LinearMap.range (Bialgebra.symmPrimMap (K := F) v)
  have hpbw : ∀ k : ℕ, TauCeti.UniversalEnvelopingAlgebra.pbwFiltration F L k ≤ R := by
    intro k; induction k with
    | zero =>
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_zero]
      rintro _ hx; obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hx
      exact ⟨MvPolynomial.C c, Bialgebra.symmPrimMap_C v c⟩
    | succ k ih =>
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_def,
        ← TauCeti.Algebra.span_prod_map_eq_wordFiltration _ b b.span_eq (k + 1), Submodule.span_le]
      rintro _ ⟨ls, hls, rfl⟩
      have hprod : (ls.map fun i ↦ (UniversalEnvelopingAlgebra.ι F).toLinearMap (b i)).prod =
          ((ls.map b).map ⇑(UniversalEnvelopingAlgebra.ι F)).prod := by rw [List.map_map]; rfl
      rw [hprod]
      rcases hls.eq_or_lt with hlen | hlt
      · have hsym : Bialgebra.symmListProd F v ls ∈ R := by
          refine ⟨MvPolynomial.monomial (Multiset.toFinsupp (ls : Multiset ι)) 1, ?_⟩
          rw [Bialgebra.symmPrimMap_monomial, one_smul,
            show (Multiset.toFinsupp (ls : Multiset ι)).toMultiset = (ls : Multiset ι) from
              Multiset.toFinsupp.symm_apply_apply (ls : Multiset ι), Bialgebra.symmMultisetProd_coe]
        have hprev := symmListProd_sub_prod_mem_pbwFiltrationPrevious b ls
        rw [hlen, TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at hprev
        have hsub : Bialgebra.symmListProd F v ls - (Bialgebra.symmListProd F v ls -
            ((ls.map b).map ⇑(UniversalEnvelopingAlgebra.ι F)).prod) ∈ R :=
          R.sub_mem hsym (ih hprev)
        rwa [sub_sub_cancel] at hsub
      · exact ih (TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration F L
          (by simpa using Nat.lt_succ_iff.1 hlt))
  intro u; obtain ⟨k, hk⟩ := TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration F L u
  exact hpbw k hk

private lemma eq_of_forall_getElem_perm {ι : Type*} {r : ℕ} {d d₀ : ι →₀ ℕ} {l l₀ : List ι}
    (hl : (l : Multiset ι) = d.toMultiset) (hl₀ : (l₀ : Multiset ι) = d₀.toMultiset)
    (hlen : l.length = r + 1) (hlen₀ : l₀.length = r + 1) (ρ : Equiv.Perm (Fin (r + 1)))
    (hmatch : ∀ k : Fin (r + 1), l[Fin.cast hlen.symm (ρ k)] = l₀[Fin.cast hlen₀.symm k]) :
    d = d₀ := by
  classical
  ext i
  rw [← Finsupp.count_toMultiset d i, ← Finsupp.count_toMultiset d₀ i, ← hl, ← hl₀,
    Multiset.coe_count, Multiset.coe_count]
  conv_lhs => rw [← List.ofFn_getElem (xs := l)]
  conv_rhs => rw [← List.ofFn_getElem (xs := l₀)]
  rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
  refine Finset.card_bij (fun k _ ↦ Fin.cast hlen₀.symm (ρ.symm (Fin.cast hlen k)))
    (fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    (fun _ _ _ _ h ↦ Fin.cast_injective _ (ρ.symm.injective (Fin.cast_injective _ h)))
    (fun k hk ↦ ⟨Fin.cast hlen.symm (ρ (Fin.cast hlen₀ k)),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩)
  · have hm := hmatch (ρ.symm (Fin.cast hlen k))
    have hget : l[Fin.cast hlen.symm (ρ (ρ.symm (Fin.cast hlen k)))] = l[k] := by congr 1; simp
    exact hm.symm.trans (hget.trans (Finset.mem_filter.1 hk).2)
  · have hm := hmatch (Fin.cast hlen₀ k)
    have hget : l₀[Fin.cast hlen₀.symm (Fin.cast hlen₀ k)] = l₀[k] := by congr 1
    exact hm.trans (hget.trans (Finset.mem_filter.1 hk).2)

private lemma totalDegree_le_one_of_isPrimitiveElem_symmPrimMap {ι : Type*}
    {v : ι → U} (hv : ∀ i, Bialgebra.IsPrimitiveElem F (v i)) (hli : LinearIndependent F v)
    {p : MvPolynomial ι F} (hp : Bialgebra.IsPrimitiveElem F (Bialgebra.symmPrimMap (K := F) v p)) :
    p.totalDegree ≤ 1 := by
  classical
  by_contra hgt; push Not at hgt
  have hp0 : p ≠ 0 := by rintro rfl; simp at hgt
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℕ, p.totalDegree = r + 1 ∧ 1 ≤ r :=
    ⟨p.totalDegree - 1, by omega, by omega⟩
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.2 hp0) (fun d : ι →₀ ℕ ↦ d.sum fun _ e ↦ e)
  have hd₀_deg : (d₀.sum fun _ e ↦ e) = r + 1 := by rw [← hr, MvPolynomial.totalDegree, hd₀_max]
  obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep d₀.toMultiset
  change (l₀ : Multiset ι) = d₀.toMultiset at hl₀
  have hlen_of : ∀ {d : ι →₀ ℕ} {l : List ι}, (l : Multiset ι) = d.toMultiset →
      l.length = d.sum fun _ e ↦ e := fun hl ↦ by
    have h := congrArg Multiset.card hl
    rw [Multiset.coe_card, Finsupp.card_toMultiset] at h; exact h
  have hlen₀ : l₀.length = r + 1 := (hlen_of hl₀).trans hd₀_deg
  obtain ⟨ψ, hψ⟩ := exists_dual_coords_of_linearIndependent hli
  let b₀ : Fin (r + 1) → ι := fun k ↦ l₀[Fin.cast hlen₀.symm k]
  let φ : Fin (r + 1) → U →ₗ[F] F := fun k ↦ ψ (b₀ k)
  have hzero : Bialgebra.iteratedTensorFunctional F U r φ
      (Bialgebra.reducedIteratedComul F U r (Bialgebra.symmPrimMap (K := F) v p)) = 0 := by
    rw [reducedIteratedComul_eq_zero_of_isPrimitiveElem hr1 hp, map_zero]
  have heval : ∀ (a : Fin (r + 1) → ι),
      Bialgebra.iteratedTensorFunctional F U r φ
          (Bialgebra.pureIteratedTensor F U r (fun k ↦ v (a k))) =
        if ∀ k : Fin (r + 1), a k = b₀ k then (1 : F) else 0 := fun a ↦ by
    rw [Bialgebra.iteratedTensorFunctional_pureIteratedTensor]
    by_cases h : ∀ k : Fin (r + 1), a k = b₀ k
    · rw [ite_eq_left h]; exact Finset.prod_eq_one fun k _ ↦ by rw [hψ, ite_eq_left (h k)]
    · rw [ite_eq_right h]; push Not at h; rcases h with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hψ, ite_eq_right hk])
  have hmon_eval : ∀ (d : ι →₀ ℕ) (l : List ι) (hl : (l : Multiset ι) = d.toMultiset)
      (hlen : l.length = r + 1),
      Bialgebra.iteratedTensorFunctional F U r φ (Bialgebra.reducedIteratedComul F U r
          (Bialgebra.symmPrimMap (K := F) v (MvPolynomial.monomial d (p.coeff d)))) =
        p.coeff d * ∑ ρ : Equiv.Perm (Fin (r + 1)),
          if ∀ k : Fin (r + 1), l[Fin.cast hlen.symm (ρ k)] = b₀ k then (1 : F) else 0 := by
    intro d l hl hlen
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        p.coeff d • MvPolynomial.monomial d (1 : F) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul, map_smul, map_smul,
      Bialgebra.reducedIteratedComul_symmPrimMap_monomial_eq_sum_perm hv hl hlen, map_sum,
      smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ heval _
  rw [MvPolynomial.as_sum p, map_sum, map_sum, map_sum] at hzero
  have hterm_zero : ∀ d ∈ p.support, d ≠ d₀ →
      Bialgebra.iteratedTensorFunctional F U r φ (Bialgebra.reducedIteratedComul F U r
          (Bialgebra.symmPrimMap (K := F) v (MvPolynomial.monomial d (p.coeff d)))) = 0 := by
    intro d hd hne
    rcases lt_or_eq_of_le (hr ▸ MvPolynomial.le_totalDegree hd) with hlt | heq
    · rw [Bialgebra.reducedIteratedComul_symmPrimMap_monomial_eq_zero hv hlt, map_zero]
    · obtain ⟨l, hl⟩ := Quotient.exists_rep d.toMultiset
      change (l : Multiset ι) = d.toMultiset at hl
      have hlen : l.length = r + 1 := (hlen_of hl).trans heq
      rw [hmon_eval d l hl hlen, Finset.sum_eq_zero fun ρ _ ↦
        ite_eq_right fun hm ↦ hne (eq_of_forall_getElem_perm hl hl₀ hlen hlen₀ ρ hm), mul_zero]
  rw [Finset.sum_eq_single d₀ hterm_zero (fun hnot ↦ (hnot hd₀_mem).elim),
    hmon_eval d₀ l₀ hl₀ hlen₀, Finset.sum_boole] at hzero
  let S : Finset (Equiv.Perm (Fin (r + 1))) :=
    Finset.univ.filter fun ρ ↦ ∀ k : Fin (r + 1), l₀[Fin.cast hlen₀.symm (ρ k)] = b₀ k
  have hSpos : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ ↦ by simp [b₀]⟩⟩
  exact (MvPolynomial.mem_support_iff.1 hd₀_mem)
    ((mul_eq_zero.1 hzero).resolve_right (Nat.cast_ne_zero.2 hSpos.card_pos.ne'))

/-- **Friedrichs' Theorem**: Over a field `F` of characteristic zero, an element of
`UniversalEnvelopingAlgebra F L` is primitive if and only if it belongs to the canonical image
`Set.range (UniversalEnvelopingAlgebra.ι F)`. -/
theorem isPrimitiveElem_iff_mem_range_ι (u : U) :
    Bialgebra.IsPrimitiveElem F u ↔ u ∈ Set.range (UniversalEnvelopingAlgebra.ι F) := by
  classical
  refine ⟨fun hu ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ isPrimitiveElem_ι x⟩
  let b := Module.Free.chooseBasis F L
  let v := fun i ↦ UniversalEnvelopingAlgebra.ι F (b i)
  have hli : LinearIndependent F v :=
    TauCeti.UniversalEnvelopingAlgebra.linearIndependent_ι_basis F L b
  obtain ⟨p, rfl⟩ := surjective_symmPrimMap_of_basis b u
  have hdeg : p.totalDegree ≤ 1 :=
    totalDegree_le_one_of_isPrimitiveElem_symmPrimMap (fun i ↦ isPrimitiveElem_ι (b i)) hli hu
  have hsupp : ∀ d ∈ p.support, d = 0 ∨ ∃ i, d = Finsupp.single i 1 := fun d hd ↦ by
    have hle : (d.sum fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hd).trans hdeg
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by by_contra h; push Not at h; exact hd0 (Finsupp.ext h)
      refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji
        have h1 : d j ≤ d.sum fun _ e ↦ e := Finset.single_le_sum (f := fun k ↦ d k)
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
        rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]; by_contra hdj
        have h2 : d i + d j ≤ d.sum fun _ e ↦ e := Finset.add_le_sum (f := fun k ↦ d k)
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
          (Finsupp.mem_support_iff.2 hdj) (Ne.symm hji); omega
  let s1 : Finset (Module.Free.ChooseBasisIndex F L) := p.support.biUnion fun d ↦ d.support
  have hp_eq : p = MvPolynomial.C (p.coeff 0) +
      ∑ i ∈ s1, p.coeff (Finsupp.single i 1) • MvPolynomial.X i := by
    ext d
    have hadd : (MvPolynomial.C (p.coeff 0) +
        ∑ i ∈ s1, p.coeff (Finsupp.single i 1) • MvPolynomial.X i).coeff d =
        (MvPolynomial.C (p.coeff 0)).coeff d +
        (∑ i ∈ s1, p.coeff (Finsupp.single i 1) • MvPolynomial.X i).coeff d :=
      Finsupp.add_apply _ _ d
    rw [hadd, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [ite_eq_right (Ne.symm hd0), zero_add]
      by_cases hmem : d ∈ p.support
      · rcases hsupp d hmem with rfl | ⟨i, rfl⟩
        · exact (hd0 rfl).elim
        · have hi_s1 : i ∈ s1 := Finset.mem_biUnion.2
            ⟨Finsupp.single i 1, hmem, Finsupp.mem_support_iff.2 (by simp)⟩
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦ hji (by
              have hval := DFunLike.congr_fun h j
              rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at hval
              exact (one_ne_zero hval).elim)
            simp [hne]
          · intro hi; exact (hi hi_s1).elim
      · rw [MvPolynomial.mem_support_iff, not_not] at hmem; rw [hmem]; symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hdi : Finsupp.single i 1 = d
        · rw [hdi, hmem, zero_mul]
        · rw [ite_eq_right hdi, mul_zero]
  have hval : Bialgebra.symmPrimMap (K := F) v p = algebraMap F U (p.coeff 0) +
      UniversalEnvelopingAlgebra.ι F (∑ i ∈ s1, p.coeff (Finsupp.single i 1) • b i) := by
    conv_lhs => rw [hp_eq]
    rw [map_add, Bialgebra.symmPrimMap_C, map_sum, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, Bialgebra.symmPrimMap_X]
  have hc0 : p.coeff 0 = 0 := by
    have hε := hu.counit_eq_zero
    rw [hval, map_add, Bialgebra.counit_algebraMap,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι, add_zero] at hε
    exact hε
  rw [hval, hc0, map_zero, zero_add]; exact ⟨_, rfl⟩

/-- Bijectivity of the canonical Lie homomorphism from `L` into
`Bialgebra.primitiveLieSubalgebra F (UniversalEnvelopingAlgebra F L)` over a field `F` of
characteristic zero. -/
theorem bijective_primitiveLieHom :
    Function.Bijective
      ({ toFun := fun x : L ↦ (⟨UniversalEnvelopingAlgebra.ι F x, isPrimitiveElem_ι x⟩ :
            Bialgebra.primitiveLieSubalgebra F U)
         map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
         map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x)
         map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie _ x y) } :
        L →ₗ⁅F⁆ Bialgebra.primitiveLieSubalgebra F U) :=
  ⟨fun x y h ↦ TauCeti.UniversalEnvelopingAlgebra.ι_injective F L (congrArg Subtype.val h),
    fun ⟨u, hu⟩ ↦ by
      obtain ⟨x, hx⟩ := (isPrimitiveElem_iff_mem_range_ι u).1 hu; exact ⟨x, Subtype.ext hx⟩⟩

variable (F L) in
/-- **Friedrichs' Lie isomorphism**: over a field `F` of characteristic zero, the canonical Lie
embedding `UniversalEnvelopingAlgebra.ι F` induces a Lie algebra isomorphism between `L` and
`Bialgebra.primitiveLieSubalgebra F (UniversalEnvelopingAlgebra F L)`. -/
noncomputable def primitiveLieEquiv : L ≃ₗ⁅F⁆ Bialgebra.primitiveLieSubalgebra F U :=
  LieEquiv.ofBijective
    { toFun := fun x ↦ ⟨UniversalEnvelopingAlgebra.ι F x, isPrimitiveElem_ι x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x)
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie _ x y) }
    bijective_primitiveLieHom

/-- Coercing `primitiveLieEquiv F L x` to `UniversalEnvelopingAlgebra F L` yields
`UniversalEnvelopingAlgebra.ι F x`. -/
@[simp, grind =] theorem primitiveLieEquiv_apply (x : L) :
    (primitiveLieEquiv F L x : U) = UniversalEnvelopingAlgebra.ι F x := rfl

/-- Applying `UniversalEnvelopingAlgebra.ι F` to `(primitiveLieEquiv F L).symm u` recovers the
underlying primitive element `(u : UniversalEnvelopingAlgebra F L)`. -/
@[grind =] theorem ι_primitiveLieEquiv_symm (u : Bialgebra.primitiveLieSubalgebra F U) :
    UniversalEnvelopingAlgebra.ι F ((primitiveLieEquiv F L).symm u) = u := by
  simpa only [primitiveLieEquiv_apply] using
    congrArg Subtype.val ((primitiveLieEquiv F L).apply_symm_apply u)

end Friedrichs

section Sharpness

/-- **Characteristic-2 sharpness counterexample to Friedrichs' theorem**: over `ZMod 2`, the square
`ι (ofAbelian 1) ^ 2` in `UniversalEnvelopingAlgebra (ZMod 2) (AbelianLie (ZMod 2))` is primitive
yet does not lie in `Set.range (UniversalEnvelopingAlgebra.ι (ZMod 2))`. -/
theorem exists_isPrimitiveElem_not_mem_range_ι_zmodTwo :
    ∃ u : UniversalEnvelopingAlgebra (ZMod 2) (AbelianLie (ZMod 2)),
      Bialgebra.IsPrimitiveElem (ZMod 2) u ∧
        u ∉ Set.range (UniversalEnvelopingAlgebra.ι (ZMod 2)) := by
  let x : AbelianLie (ZMod 2) := AbelianLie.ofAbelian (1 : ZMod 2)
  let e : UniversalEnvelopingAlgebra (ZMod 2) (AbelianLie (ZMod 2)) :=
    UniversalEnvelopingAlgebra.ι (ZMod 2) x
  refine ⟨e ^ 2, ?_, ?_⟩
  · rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, sq, Bialgebra.comul_mul]
    have he : comul (R := ZMod 2) e = e ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] e :=
      TauCeti.UniversalEnvelopingAlgebra.comul_ι (ZMod 2) (AbelianLie (ZMod 2)) x
    rw [he, add_mul, mul_add, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h2 : e ⊗ₜ[ZMod 2] e + e ⊗ₜ[ZMod 2] e = 0 := by
      rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      have hchar : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hchar, zero_smul]
    have hrearr : ((e * e) ⊗ₜ[ZMod 2] 1 + e ⊗ₜ[ZMod 2] e) +
          (e ⊗ₜ[ZMod 2] e + 1 ⊗ₜ[ZMod 2] (e * e)) =
        (1 ⊗ₜ[ZMod 2] (e * e) + (e * e) ⊗ₜ[ZMod 2] 1) +
          (e ⊗ₜ[ZMod 2] e + e ⊗ₜ[ZMod 2] e) := by abel
    rw [hrearr, h2, add_zero]
  · rintro ⟨y, hy⟩
    let _ : LieRing (Polynomial (ZMod 2)) := LieRing.ofAssociativeRing
    let _ : LieAlgebra (ZMod 2) (Polynomial (ZMod 2)) := LieAlgebra.ofAssociativeAlgebra
    let φ : AbelianLie (ZMod 2) →ₗ⁅ZMod 2⁆ Polynomial (ZMod 2) :=
      { toFun := fun z ↦ Polynomial.C (AbelianLie.ofAbelian.symm z) * Polynomial.X
        map_add' := fun a b ↦ by
          change Polynomial.C (AbelianLie.ofAbelian.symm a + AbelianLie.ofAbelian.symm b) *
            Polynomial.X = _; rw [map_add, add_mul]
        map_smul' := fun r a ↦ by
          change Polynomial.C (r * AbelianLie.ofAbelian.symm a) * Polynomial.X =
            r • (Polynomial.C (AbelianLie.ofAbelian.symm a) * Polynomial.X)
          rw [map_mul, Algebra.smul_def, Polynomial.algebraMap_eq, mul_assoc]
        map_lie' := fun {a b} ↦ by
          rw [AbelianLie.lie_eq_zero, LieRing.of_associative_ring_bracket,
            mul_comm (Polynomial.C (AbelianLie.ofAbelian.symm b) * Polynomial.X), sub_self]
          change Polynomial.C (0 : ZMod 2) * Polynomial.X = 0; simp }
    have hlift := congrArg (UniversalEnvelopingAlgebra.lift (ZMod 2) φ) hy
    rw [map_pow, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply] at hlift
    simpa [φ, x, Polynomial.coeff_X_pow] using
      congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) hlift

end Sharpness

end Papers.arxiv_2011_14390.Friedrichs
