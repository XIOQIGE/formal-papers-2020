module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05572.PolySpace

/-!
# Unique Factorization Stratification of Monic Polynomials

This module formalizes Equation `(2.1)` (`eqn unique fac`) of Trevor Hyde, *Euler characteristic
of the space of real multivariate irreducible polynomials* (`arXiv:2011.05572v1`, `main.tex`),
decomposing `Poly d n K` into strata `ufdStratum d n K μ` indexed by partitions
`μ : Nat.Partition d` and proving the stratum homeomorphisms `ufdStratumHomeomorph`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2011_05572

/-- The unique factorization stratum `ufdStratum d n K μ ⊆ Poly d n K` associated to a partition
`μ : Nat.Partition d`, consisting of monic degree-`d` polynomials whose irreducible factors have
multiset of total degrees equal to `μ.parts`. -/
def ufdStratum (d n : ℕ) (K : Type*) [Field K] (μ : Nat.Partition d) : Set (PolyLe d n K) :=
  {p ∈ Poly d n K | factorDegrees p.rep.1 = μ.parts}

/-- Characterization of membership in `ufdStratum d n K μ`. -/
theorem mem_ufdStratum_iff {d n : ℕ} {K : Type*} [Field K] {μ : Nat.Partition d}
    {p : PolyLe d n K} :
    p ∈ ufdStratum d n K μ ↔ p ∈ Poly d n K ∧ factorDegrees p.rep.1 = μ.parts :=
  Iff.rfl

/-- Every polynomial in `ufdStratum d n K μ` lies in `Poly d n K`. -/
theorem ufdStratum_subset_poly {d n : ℕ} {K : Type*} [Field K] (μ : Nat.Partition d) :
    ufdStratum d n K μ ⊆ Poly d n K :=
  fun _ hp ↦ hp.1

/-- For the single-part partition `Nat.Partition.indiscrete d` (`1 ≤ d`), the corresponding UFD
stratum is `Irr d n K`. -/
theorem ufdStratum_indiscrete {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (K : Type*) [Field K] :
    ufdStratum d n K (Nat.Partition.indiscrete d) = Irr d n K := by
  ext p
  simp only [mem_ufdStratum_iff, mem_irr_iff, Nat.Partition.indiscrete_parts (by omega : d ≠ 0),
    mem_poly_iff]
  refine and_congr_right fun hdeg ↦ ?_
  have hp0 : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
  constructor
  · intro hmap
    have hcard : (UniqueFactorizationMonoid.factors p.rep.1).card = 1 := by
      simpa [factorDegrees_def] using congrArg Multiset.card hmap
    obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp hcard
    have hq_irr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (hq ▸ Multiset.mem_singleton_self q)
    have hassoc : Associated q p.rep.1 := by
      simpa [hq] using UniqueFactorizationMonoid.factors_prod hp0
    exact hassoc.irreducible_iff.mp hq_irr
  · intro hirr
    rw [factorDegrees_irreducible hirr, hdeg]

private theorem polyLeSymProd_rep_associated {k m n : ℕ} {K : Type*} [Field K]
    (s : Sym (PolyLe k n K) m) :
    Associated (polyLeSymProd s).rep.1 (s.1.map fun p : PolyLe k n K ↦ p.rep.1).prod := by
  let g : MvPolyLe (m * k) n K :=
    ⟨(s.1.map fun p : PolyLe k n K ↦ p.rep.1).prod, by
      rw [mem_mvPolyLe_iff]
      refine (totalDegree_multiset_prod_le _).trans ?_
      rw [Multiset.map_map]
      have hle : ((s.1.map (MvPolynomial.totalDegree ∘ fun p : PolyLe k n K ↦ p.rep.1)).sum) ≤
          (s.1.map fun _ : PolyLe k n K ↦ k).sum :=
        Multiset.sum_map_le_sum_map _ _ fun p _ ↦ p.rep.2
      simpa [s.2] using hle⟩
  have hg0 : ((s.1.map fun p : PolyLe k n K ↦ p.rep.1).prod) ≠ 0 :=
    multiset_prod_ne_zero_of_isDomain fun f hf ↦ by
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hf
      exact Subtype.coe_ne_coe.mpr (Projectivization.rep_ne_zero p)
  have hg : g ≠ 0 := Subtype.coe_ne_coe.mp hg0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K g hg
  have hrep : (polyLeSymProd s).rep = u • g := hu.symm
  have hval : (polyLeSymProd s).rep.1 = (u : K) • g.1 := congrArg Subtype.val hrep
  exact (associated_iff_exists_units_smul.mpr ⟨u, hval.symm⟩).symm

private theorem partitionPolyMul_rep_associated {d n : ℕ} {K : Type*} [Field K]
    {μ : Nat.Partition d} (tuple : PartitionPolySpace d n K μ) :
    Associated (partitionPolyMul tuple).rep.1
      (∏ j : Fin d, ((tuple j).1.map fun p : PolyLe (j.1 + 1) n K ↦ p.rep.1).prod) := by
  let g : MvPolyLe d n K :=
    ⟨∏ j : Fin d, (polyLeSymProd (tuple j)).rep.1, by
      rw [mem_mvPolyLe_iff]
      refine (totalDegree_finset_prod_of_isDomain (Finset.univ : Finset (Fin d)) fun j _ ↦
        Subtype.coe_ne_coe.mpr (polyLeSymProd (tuple j)).rep_ne_zero).le.trans ?_
      calc
        (∑ j : Fin d, (polyLeSymProd (tuple j)).rep.1.totalDegree)
          ≤ ∑ j : Fin d, μ.parts.count (j.1 + 1) * (j.1 + 1) :=
            Finset.sum_le_sum fun j _ ↦ (polyLeSymProd (tuple j)).rep.2
        _ = d := partition_sum_count_mul_succ μ⟩
  have hg0 : (∏ j : Fin d, (polyLeSymProd (tuple j)).rep.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Subtype.coe_ne_coe.mpr (polyLeSymProd (tuple j)).rep_ne_zero
  have hg : g ≠ 0 := Subtype.coe_ne_coe.mp hg0
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K g hg
  have hval : (partitionPolyMul tuple).rep.1 = (u : K) • g.1 :=
    congrArg Subtype.val hu.symm
  have hassoc1 : Associated (partitionPolyMul tuple).rep.1 g.1 :=
    (associated_iff_exists_units_smul.mpr ⟨u, hval.symm⟩).symm
  exact hassoc1.trans (Associated.prod (s := Finset.univ)
    (f := fun j : Fin d ↦ (polyLeSymProd (tuple j)).rep.1)
    (g := fun j : Fin d ↦ ((tuple j).1.map fun p : PolyLe (j.1 + 1) n K ↦ p.rep.1).prod)
    fun j _ ↦ polyLeSymProd_rep_associated (tuple j))

/-- Membership of `partitionPolyMul (partitionIrrToPoly tuple)` in `ufdStratum d n K μ`. -/
theorem partitionPolyMul_partitionIrrToPoly_mem_ufdStratum {d n : ℕ} {K : Type*} [Field K]
    {μ : Nat.Partition d} (tuple : PartitionIrrSpace d n K μ) :
    partitionPolyMul (partitionIrrToPoly tuple) ∈ ufdStratum d n K μ := by
  have hassoc := partitionPolyMul_rep_associated (partitionIrrToPoly tuple)
  let P : Fin d → MvPolynomial (Fin n) K := fun j ↦
    (((tuple j).1).map fun q : Irr (j.1 + 1) n K ↦ q.1.rep.1).prod
  have hP_eq : (∏ j : Fin d, ((partitionIrrToPoly tuple j).1.map
      fun p : PolyLe (j.1 + 1) n K ↦ p.rep.1).prod) = ∏ j : Fin d, P j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [P, Multiset.map_map]
  rw [hP_eq] at hassoc
  have hP0 : ∀ j ∈ (Finset.univ : Finset (Fin d)), P j ≠ 0 := by
    intro j _
    refine multiset_prod_ne_zero_of_isDomain fun f hf ↦ ?_
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Subtype.coe_ne_coe.mpr q.1.rep_ne_zero
  have hPdeg : ∀ j : Fin d, (P j).totalDegree = μ.parts.count (j.1 + 1) * (j.1 + 1) := by
    intro j
    rw [totalDegree_multiset_prod_of_isDomain]
    · rw [Multiset.map_map]
      have hmap : (((tuple j).1).map (MvPolynomial.totalDegree ∘
          fun q : Irr (j.1 + 1) n K ↦ q.1.rep.1)) =
          Multiset.replicate (μ.parts.count (j.1 + 1)) (j.1 + 1) :=
        Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map]; exact (tuple j).2, fun deg hdeg ↦ by
          obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hdeg
          exact q.2.1⟩
      rw [hmap, Multiset.sum_replicate, smul_eq_mul]
    · intro f hf
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf
      exact Subtype.coe_ne_coe.mpr q.1.rep_ne_zero
  have hdeg : (partitionPolyMul (partitionIrrToPoly tuple)).rep.1.totalDegree = d := by
    rw [totalDegree_eq_of_associated hassoc, totalDegree_finset_prod_of_isDomain _ hP0]
    simp_rw [hPdeg]
    exact partition_sum_count_mul_succ μ
  refine ⟨hdeg, ?_⟩
  rw [factorDegrees_eq_of_associated hassoc, factorDegrees_finset_prod _ hP0]
  have hfd_j : ∀ j : Fin d,
      factorDegrees (P j) = Multiset.replicate (μ.parts.count (j.1 + 1)) (j.1 + 1) := by
    intro j
    rw [factorDegrees_multiset_prod fun f hf ↦ by
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf
      exact Subtype.coe_ne_coe.mpr q.1.rep_ne_zero]
    rw [Multiset.map_map]
    have hsum_eq : ∀ s : Multiset (Irr (j.1 + 1) n K),
        (s.map (factorDegrees ∘ fun q : Irr (j.1 + 1) n K ↦ q.1.rep.1)).sum =
          Multiset.replicate s.card (j.1 + 1) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons q s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih]
        dsimp only [Function.comp_apply]
        rw [factorDegrees_irreducible q.2.2, q.2.1, Multiset.card_cons,
          Multiset.replicate_succ, Multiset.singleton_add]
    rw [hsum_eq, (tuple j).2]
  simp_rw [hfd_j]
  ext k
  rw [Multiset.count_sum']
  by_cases hk : ∃ j : Fin d, j.1 + 1 = k
  · obtain ⟨j₀, rfl⟩ := hk
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : j.1 + 1 ≠ j₀.1 + 1 := fun h ↦ hj (Fin.ext (by omega))
      rw [Multiset.count_replicate]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hj0
      exact absurd (Finset.mem_univ j₀) hj0
  · push Not at hk
    have hzero_count : μ.parts.count k = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      have hpos : 0 < k := μ.parts_pos hmem
      have hle : k ≤ d := μ.le_of_mem_parts hmem
      exact hk ⟨k - 1, by omega⟩ (by dsimp; omega)
    rw [hzero_count]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Multiset.count_replicate]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (hk j)

/-- **Equation (2.1)** (`eqn unique fac`): unique factorization in `K[x₁, ..., xₙ]` gives a
bijection `PartitionIrrSpace d n K ≃ Poly d n K` (explicitly
`Σ μ : Nat.Partition d, ∀ j : Fin d, Sym (Irr (j.1 + 1) n K) (μ.parts.count (j.1 + 1))`)
for every `1 ≤ d` and every field `K`. -/
noncomputable def ufdDecompositionEquiv (d n : ℕ) (_hd : 1 ≤ d) (K : Type*) [Field K] :
    (Σ μ : Nat.Partition d, PartitionIrrSpace d n K μ) ≃ Poly d n K where
  toFun x :=
    ⟨partitionPolyMul (partitionIrrToPoly x.2),
      (partitionPolyMul_partitionIrrToPoly_mem_ufdStratum x.2).1⟩
  invFun p := by
    classical
    let F : Multiset (MvPolynomial (Fin n) K) :=
      UniqueFactorizationMonoid.factors p.1.rep.1
    have hp0 : p.1.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.1.rep_ne_zero
    have hF_irr : ∀ g ∈ F, Irreducible g :=
      UniqueFactorizationMonoid.irreducible_of_factor
    have hF_pos : ∀ deg ∈ F.map MvPolynomial.totalDegree, deg ≠ 0 := by
      intro deg hdeg
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hdeg
      have h1 := one_le_totalDegree_of_not_isUnit
        (hF_irr g hg).ne_zero (hF_irr g hg).not_isUnit
      omega
    have hF_sum : (F.map MvPolynomial.totalDegree).sum = d := by
      have hassoc : Associated F.prod p.1.rep.1 :=
        UniqueFactorizationMonoid.factors_prod hp0
      rw [← totalDegree_multiset_prod_of_isDomain fun g hg ↦ (hF_irr g hg).ne_zero,
        totalDegree_eq_of_associated hassoc]
      exact p.2
    let μ : Nat.Partition d := Nat.Partition.ofSums d (F.map MvPolynomial.totalDegree) hF_sum
    have hμ_parts : μ.parts = F.map MvPolynomial.totalDegree := by
      simp only [μ, Nat.Partition.ofSums_parts]
      exact Multiset.filter_eq_self.mpr hF_pos
    exact ⟨μ, fun j : Fin d ↦
      ⟨(F.filter fun g ↦ g.totalDegree = j.1 + 1).attach.map fun ⟨g, hg⟩ ↦
        have hg_mem : g ∈ F := (Multiset.mem_filter.mp hg).1
        have hg_deg : g.totalDegree = j.1 + 1 := (Multiset.mem_filter.mp hg).2
        let f : MvPolyLe (j.1 + 1) n K := ⟨g, le_of_eq hg_deg⟩
        have hf0 : f ≠ 0 := fun h0 ↦
          (hF_irr g hg_mem).ne_zero (congrArg Subtype.val h0)
        ⟨Projectivization.mk K f hf0,
          (mk_mem_irr_iff hf0).mpr ⟨hg_deg, hF_irr g hg_mem⟩⟩, by
        rw [Multiset.card_map, Multiset.card_attach, hμ_parts, Multiset.count_map]
        congr 1
        refine Multiset.ext.mpr fun g ↦ ?_
        simp [eq_comm]⟩⟩
  left_inv := by
    rintro ⟨μ, tuple⟩
    dsimp only
    set p : PolyLe d n K := partitionPolyMul (partitionIrrToPoly tuple)
    have hp_strat : p ∈ ufdStratum d n K μ :=
      partitionPolyMul_partitionIrrToPoly_mem_ufdStratum tuple
    set F : Multiset (MvPolynomial (Fin n) K) :=
      UniqueFactorizationMonoid.factors p.rep.1
    have hF_map : F.map MvPolynomial.totalDegree = μ.parts := hp_strat.2
    set μ' : Nat.Partition d := Nat.Partition.ofSums d (F.map MvPolynomial.totalDegree)
      (by rw [hF_map, μ.parts_sum])
    have hμ_eq : μ' = μ := by
      ext1
      simp only [μ', Nat.Partition.ofSums_parts]
      rw [Multiset.filter_eq_self.mpr]
      · exact hF_map
      · intro deg hdeg
        rw [hF_map] at hdeg
        exact (μ.parts_pos hdeg).ne'
    have hsigma_eq : ∀ (x y : Σ ν : Nat.Partition d, PartitionIrrSpace d n K ν),
        x.1 = y.1 → (∀ j : Fin d, (x.2 j).1 = (y.2 j).1) → x = y := by
      rintro ⟨ν₁, s₁⟩ ⟨ν₂, s₂⟩ rfl h2
      congr 1
      funext j
      exact Subtype.ext (h2 j)
    refine hsigma_eq _ _ hμ_eq fun j ↦ ?_
    dsimp only
    have hassoc := partitionPolyMul_rep_associated (partitionIrrToPoly tuple)
    let P : Fin d → MvPolynomial (Fin n) K := fun i ↦
      (((tuple i).1).map fun q : Irr (i.1 + 1) n K ↦ q.1.rep.1).prod
    have hP_eq : (∏ i : Fin d, ((partitionIrrToPoly tuple i).1.map
        fun r : PolyLe (i.1 + 1) n K ↦ r.rep.1).prod) = ∏ i : Fin d, P i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [P, Multiset.map_map]
    rw [hP_eq] at hassoc
    have hP0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), P i ≠ 0 := by
      intro i _
      refine multiset_prod_ne_zero_of_isDomain fun f hf ↦ ?_
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf
      exact Subtype.coe_ne_coe.mpr q.1.rep_ne_zero
    have hrel_trans : ∀ {s t u : Multiset (MvPolynomial (Fin n) K)},
        Multiset.Rel Associated s t → Multiset.Rel Associated t u →
        Multiset.Rel Associated s u := by
      intro s t u h1 h2
      induction h1 generalizing u with
      | zero => exact h2
      | @cons a b s t hab _ ih =>
        obtain ⟨c, u', hbc, htu, rfl⟩ := Multiset.rel_cons_left.mp h2
        exact Multiset.Rel.cons (hab.trans hbc) (ih htu)
    have hrel_i : ∀ i : Fin d, Multiset.Rel Associated
        (UniqueFactorizationMonoid.factors (P i))
        (((tuple i).1).map fun q : Irr (i.1 + 1) n K ↦ q.1.rep.1) := by
      intro i
      dsimp only [P]
      induction (tuple i).1 using Multiset.induction_on with
      | empty => simp
      | cons q s ih =>
        have hq0 : q.1.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr q.1.rep_ne_zero
        have hs0 : (s.map fun r : Irr (i.1 + 1) n K ↦ r.1.rep.1).prod ≠ 0 :=
          multiset_prod_ne_zero_of_isDomain fun f hf ↦ by
            obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hf
            exact Subtype.coe_ne_coe.mpr r.1.rep_ne_zero
        simp only [Multiset.map_cons, Multiset.prod_cons]
        obtain ⟨g, hqg, hfac_q⟩ :=
          UniqueFactorizationMonoid.factors_eq_singleton_of_irreducible q.2.2
        refine hrel_trans (UniqueFactorizationMonoid.factors_mul hq0 hs0) ?_
        rw [hfac_q, Multiset.singleton_add]
        exact Multiset.Rel.cons hqg.symm ih
    have hF_rel : Multiset.Rel Associated F
        (∑ i : Fin d, (((tuple i).1).map fun q : Irr (i.1 + 1) n K ↦ q.1.rep.1)) := by
      have hfac_assoc : Multiset.Rel Associated F
          (UniqueFactorizationMonoid.factors (∏ i : Fin d, P i)) :=
        UniqueFactorizationMonoid.factors_rel_of_associated hassoc
      refine hrel_trans hfac_assoc ?_
      have hrel_prod : Multiset.Rel Associated
          (UniqueFactorizationMonoid.factors (∏ i : Fin d, P i))
          (∑ i : Fin d, UniqueFactorizationMonoid.factors (P i)) := by
        classical
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          refine hrel_trans
            (UniqueFactorizationMonoid.factors_mul (hP0 a (Finset.mem_univ a))
              (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP0 i (Finset.mem_univ i))) ?_
          exact Multiset.Rel.add (Multiset.rel_refl_of_refl_on fun _ _ ↦ Associated.refl _) ih
      have hrel_sum : Multiset.Rel Associated
          (∑ i : Fin d, UniqueFactorizationMonoid.factors (P i))
          (∑ i : Fin d, (((tuple i).1).map fun q : Irr (i.1 + 1) n K ↦ q.1.rep.1)) := by
        classical
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact Multiset.Rel.add (hrel_i a) ih
      exact hrel_trans hrel_prod hrel_sum
    have hrel_filter : ∀ {s t : Multiset (MvPolynomial (Fin n) K)},
        Multiset.Rel Associated s t →
        Multiset.Rel Associated (s.filter fun g ↦ g.totalDegree = j.1 + 1)
          (t.filter fun g ↦ g.totalDegree = j.1 + 1) := by
      intro s t hst
      induction hst with
      | zero => simp
      | @cons a b s t hab _ ih =>
        have hdeg_eq : a.totalDegree = b.totalDegree := totalDegree_eq_of_associated hab
        by_cases ha : a.totalDegree = j.1 + 1
        · have hb : b.totalDegree = j.1 + 1 := hdeg_eq ▸ ha
          simp only [Multiset.filter_cons, ha, hb, ↓reduceIte]
          exact Multiset.Rel.cons hab ih
        · have hb : b.totalDegree ≠ j.1 + 1 := hdeg_eq ▸ ha
          simp only [Multiset.filter_cons, ha, hb, ↓reduceIte, zero_add]
          exact ih
    have hfilt_rel : Multiset.Rel Associated
        (F.filter fun g ↦ g.totalDegree = j.1 + 1)
        (((tuple j).1).map fun q : Irr (j.1 + 1) n K ↦ q.1.rep.1) := by
      have hfilt1 := hrel_filter hF_rel
      have hfilter_sum : ∀ (s : Finset (Fin d))
          (f : Fin d → Multiset (MvPolynomial (Fin n) K)),
          (∑ i ∈ s, f i).filter (fun g ↦ g.totalDegree = j.1 + 1) =
            ∑ i ∈ s, (f i).filter (fun g ↦ g.totalDegree = j.1 + 1) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.filter_add, ih]
      have hfilt2_eq :
          (∑ i : Fin d, (((tuple i).1).map fun q : Irr (i.1 + 1) n K ↦ q.1.rep.1)).filter
            (fun g ↦ g.totalDegree = j.1 + 1) =
          ((tuple j).1).map fun q : Irr (j.1 + 1) n K ↦ q.1.rep.1 := by
        rw [hfilter_sum, Finset.sum_eq_single j]
        · refine Multiset.filter_eq_self.mpr fun g hg ↦ ?_
          obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hg
          exact q.2.1
        · intro i _ hij
          rw [Multiset.filter_eq_nil]
          intro g hg
          obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hg
          rw [q.2.1]
          intro h
          exact hij (Fin.ext (by omega))
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hfilt2 : Multiset.Rel Associated
          ((∑ i : Fin d, (((tuple i).1).map fun q : Irr (i.1 + 1) n K ↦ q.1.rep.1)).filter
            fun g ↦ g.totalDegree = j.1 + 1)
          (((tuple j).1).map fun q : Irr (j.1 + 1) n K ↦ q.1.rep.1) := by
        rw [hfilt2_eq]
        exact Multiset.rel_refl_of_refl_on fun _ _ ↦ Associated.refl _
      exact hrel_trans hfilt1 hfilt2
    rw [← Multiset.attach_map_val (F.filter fun g ↦ g.totalDegree = j.1 + 1),
      Multiset.rel_map_left, Multiset.rel_map_right] at hfilt_rel
    refine Multiset.rel_eq.mp ?_
    change Multiset.Rel Eq ((F.filter fun g ↦ g.totalDegree = j.1 + 1).attach.map _) (tuple j).1
    rw [Multiset.rel_map_left]
    refine hfilt_rel.mono fun ⟨g, hg⟩ _ q _ hgq ↦ ?_
    dsimp only at hgq
    ext1
    obtain ⟨u, hu⟩ := associated_iff_exists_units_smul.mp hgq
    conv_rhs => rw [← q.1.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨u⁻¹, Subtype.ext (by simp [← hu, smul_smul])⟩
  right_inv p := by
    classical
    apply Subtype.ext
    set F : Multiset (MvPolynomial (Fin n) K) :=
      UniqueFactorizationMonoid.factors p.1.rep.1
    have hp0 : p.1.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.1.rep_ne_zero
    have hF_irr : ∀ g ∈ F, Irreducible g :=
      UniqueFactorizationMonoid.irreducible_of_factor
    have hF_pos : ∀ deg ∈ F.map MvPolynomial.totalDegree, deg ≠ 0 := by
      intro deg hdeg
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hdeg
      have h1 := one_le_totalDegree_of_not_isUnit
        (hF_irr g hg).ne_zero (hF_irr g hg).not_isUnit
      omega
    have hF_sum : (F.map MvPolynomial.totalDegree).sum = d := by
      have hassoc : Associated F.prod p.1.rep.1 :=
        UniqueFactorizationMonoid.factors_prod hp0
      rw [← totalDegree_multiset_prod_of_isDomain fun g hg ↦ (hF_irr g hg).ne_zero,
        totalDegree_eq_of_associated hassoc]
      exact p.2
    let μ : Nat.Partition d := Nat.Partition.ofSums d (F.map MvPolynomial.totalDegree) hF_sum
    let tuple_p : PartitionIrrSpace d n K μ := fun j : Fin d ↦
      ⟨(F.filter fun g ↦ g.totalDegree = j.1 + 1).attach.map fun ⟨g, hg⟩ ↦
        ⟨Projectivization.mk K ⟨g, le_of_eq (Multiset.mem_filter.mp hg).2⟩
            (fun h0 ↦ (hF_irr g (Multiset.mem_filter.mp hg).1).ne_zero (congrArg Subtype.val h0)),
          (mk_mem_irr_iff _).mpr ⟨(Multiset.mem_filter.mp hg).2,
            hF_irr g (Multiset.mem_filter.mp hg).1⟩⟩, by
        rw [Multiset.card_map, Multiset.card_attach]
        simp only [μ, Nat.Partition.ofSums_parts]
        rw [Multiset.filter_eq_self.mpr hF_pos, Multiset.count_map]
        congr 1
        refine Multiset.ext.mpr fun g ↦ ?_
        simp [eq_comm]⟩
    have hassoc_lhs := partitionPolyMul_rep_associated (partitionIrrToPoly tuple_p)
    have hprod_j : ∀ j : Fin d,
        Associated
          (((partitionIrrToPoly tuple_p j).1.map fun r ↦ r.rep.1).prod)
          ((F.filter fun g ↦ g.totalDegree = j.1 + 1).prod) := by
      intro j
      rw [partitionIrrToPoly_apply]
      change Associated (((tuple_p j).1.map Subtype.val).map fun r ↦ r.rep.1).prod _
      rw [Multiset.map_map]
      dsimp only [tuple_p]
      rw [Multiset.map_map]
      have hprod_attach : ∀ (M : Multiset (MvPolynomial (Fin n) K))
          (φ : {g // g ∈ M} → MvPolynomial (Fin n) K),
          (∀ x : {g // g ∈ M}, Associated (φ x) x.1) →
          Associated (M.attach.map φ).prod M.prod := by
        intro M φ hφ
        conv_rhs => rw [← Multiset.attach_map_val M]
        generalize M.attach = S
        induction S using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
          exact (hφ x).mul_mul ih
      refine hprod_attach (F.filter fun g ↦ g.totalDegree = j.1 + 1) _ fun ⟨g, hg⟩ ↦ ?_
      dsimp only [Function.comp_apply]
      let v : MvPolyLe (j.1 + 1) n K := ⟨g, le_of_eq (Multiset.mem_filter.mp hg).2⟩
      have hv0 : v ≠ 0 := fun h0 ↦
        (hF_irr g (Multiset.mem_filter.mp hg).1).ne_zero (congrArg Subtype.val h0)
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v hv0
      have hval : (u : K) • g = (Projectivization.mk K v hv0).rep.1 :=
        congrArg Subtype.val hu
      exact (associated_iff_exists_units_smul.mpr ⟨u, hval⟩).symm
    have hprod_all :
        (∏ j : Fin d, (F.filter fun g ↦ g.totalDegree = j.1 + 1).prod) = F.prod := by
      rw [← Multiset.prod_sum]
      congr 1
      refine Multiset.ext.mpr fun g ↦ ?_
      rw [Multiset.count_sum']
      by_cases hg : g ∈ F
      · have hpos : 1 ≤ g.totalDegree :=
          one_le_totalDegree_of_not_isUnit (hF_irr g hg).ne_zero (hF_irr g hg).not_isUnit
        have hle : g.totalDegree ≤ d := by
          have hassoc : Associated F.prod p.1.rep.1 :=
            UniqueFactorizationMonoid.factors_prod hp0
          rw [← p.2, ← totalDegree_eq_of_associated hassoc,
            totalDegree_multiset_prod_of_isDomain fun f hf ↦ (hF_irr f hf).ne_zero]
          exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hg)
        let j₀ : Fin d := ⟨g.totalDegree - 1, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · have hdeg0 : g.totalDegree = j₀.1 + 1 := by dsimp [j₀]; omega
          simp [hdeg0]
        · intro j _ hij
          have hne : g.totalDegree ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (by dsimp [j₀]; omega))
          simp [hne]
        · intro hj0
          exact absurd (Finset.mem_univ j₀) hj0
      · have hc0 : F.count g = 0 := Multiset.count_eq_zero.mpr hg
        rw [hc0]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hg]
    have hassoc_total :
        Associated (partitionPolyMul (partitionIrrToPoly tuple_p)).rep.1 p.1.rep.1 := by
      refine hassoc_lhs.trans ((Associated.prod (s := Finset.univ)
        (f := fun j : Fin d ↦ (((partitionIrrToPoly tuple_p j).1.map fun r ↦ r.rep.1).prod))
        (g := fun j : Fin d ↦ (F.filter fun g ↦ g.totalDegree = j.1 + 1).prod)
        fun j _ ↦ hprod_j j).trans ?_)
      rw [hprod_all]
      exact UniqueFactorizationMonoid.factors_prod hp0
    obtain ⟨u, hu⟩ := associated_iff_exists_units_smul.mp hassoc_total
    change partitionPolyMul (partitionIrrToPoly tuple_p) = p.1
    conv_lhs => rw [← Projectivization.mk_rep (partitionPolyMul (partitionIrrToPoly tuple_p))]
    conv_rhs => rw [← p.1.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨u⁻¹, Subtype.ext (by simp [← hu, smul_smul])⟩

/-- Continuity of the UFD decomposition map `(Σ μ, PartitionIrrSpace d n K μ) → Poly d n K`. -/
theorem continuous_ufdDecompositionEquiv (d n : ℕ) (hd : 1 ≤ d) (K : Type*) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (ufdDecompositionEquiv d n hd K) := by
  rw [continuous_sigma_iff]
  intro μ
  dsimp only [ufdDecompositionEquiv]
  exact Continuous.subtype_mk
    ((continuous_partitionPolyMul d n K μ).comp (isEmbedding_partitionIrrToPoly μ).continuous) _

theorem preimage_partitionPolyMul_ufdStratum {d n : ℕ} {K : Type*} [Field K]
    (μ : Nat.Partition d) :
    (partitionPolyMul (d := d) (n := n) (K := K) (μ := μ)) ⁻¹' (ufdStratum d n K μ) =
      Set.range (partitionIrrToPoly (d := d) (n := n) (K := K) (μ := μ)) := by
  ext tuple
  constructor
  · intro hmem
    have hassoc := partitionPolyMul_rep_associated tuple
    let P : Fin d → MvPolynomial (Fin n) K := fun j ↦
      (((tuple j).1).map fun p : PolyLe (j.1 + 1) n K ↦ p.rep.1).prod
    have hP0 : ∀ j ∈ (Finset.univ : Finset (Fin d)), P j ≠ 0 := by
      intro j _
      refine multiset_prod_ne_zero_of_isDomain fun f hf ↦ ?_
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hf
      exact Subtype.coe_ne_coe.mpr p.rep_ne_zero
    have hPdeg_le : ∀ j : Fin d, (P j).totalDegree ≤ μ.parts.count (j.1 + 1) * (j.1 + 1) := by
      intro j
      have hcard_j : (tuple j).1.card = μ.parts.count (j.1 + 1) := (tuple j).2
      refine (totalDegree_multiset_prod_le _).trans ?_
      rw [Multiset.map_map]
      have hle : (((tuple j).1).map (MvPolynomial.totalDegree ∘
          fun p : PolyLe (j.1 + 1) n K ↦ p.rep.1)).sum ≤
          (((tuple j).1).map fun _ : PolyLe (j.1 + 1) n K ↦ j.1 + 1).sum :=
        Multiset.sum_map_le_sum_map _ _ fun p _ ↦ p.rep.2
      simpa [hcard_j] using hle
    have hsum_deg : (∑ j : Fin d, (P j).totalDegree) =
        ∑ j : Fin d, μ.parts.count (j.1 + 1) * (j.1 + 1) := by
      rw [← totalDegree_finset_prod_of_isDomain _ hP0, ← totalDegree_eq_of_associated hassoc,
        hmem.1, partition_sum_count_mul_succ μ]
    have hPdeg_eq : ∀ j : Fin d, (P j).totalDegree = μ.parts.count (j.1 + 1) * (j.1 + 1) := by
      intro j
      by_contra hne
      have hlt : (P j).totalDegree < μ.parts.count (j.1 + 1) * (j.1 + 1) :=
        lt_of_le_of_ne (hPdeg_le j) hne
      have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hPdeg_le i) ⟨j, Finset.mem_univ j, hlt⟩
      exact ne_of_lt hsum_lt hsum_deg
    have hp_deg : ∀ (j : Fin d), ∀ p ∈ (tuple j).1, p.rep.1.totalDegree = j.1 + 1 := by
      intro j p hp
      have hcard_j : (tuple j).1.card = μ.parts.count (j.1 + 1) := (tuple j).2
      by_contra hne
      have hlt : p.rep.1.totalDegree < j.1 + 1 := lt_of_le_of_ne p.rep.2 hne
      have hPj_eq : (P j).totalDegree =
          (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ q.rep.1.totalDegree).sum := by
        rw [totalDegree_multiset_prod_of_isDomain]
        · rw [Multiset.map_map]; rfl
        · intro f hf
          obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf
          exact Subtype.coe_ne_coe.mpr q.rep_ne_zero
      have hlt_sum : (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ q.rep.1.totalDegree).sum <
          (((tuple j).1).map fun _ : PolyLe (j.1 + 1) n K ↦ j.1 + 1).sum :=
        Multiset.sum_lt_sum (fun q _ ↦ q.rep.2) ⟨p, hp, hlt⟩
      simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul] at hlt_sum
      rw [hcard_j] at hlt_sum
      exact ne_of_lt hlt_sum ((hPdeg_eq j).symm.trans hPj_eq).symm
    have hp_card_ge : ∀ (j : Fin d), ∀ p ∈ (tuple j).1,
        1 ≤ (factorDegrees p.rep.1).card := by
      intro j p hp
      have hp0 : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
      have hnot_u : ¬ IsUnit p.rep.1 := fun hu ↦ by
        have h0 := totalDegree_eq_zero_of_isUnit hu
        have hdeg := hp_deg j p hp
        omega
      obtain ⟨q, hq⟩ := UniqueFactorizationMonoid.exists_mem_factors hp0 hnot_u
      rw [factorDegrees_def, Multiset.card_map]
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨q, hq⟩
    have hfd_j : ∀ j : Fin d,
        factorDegrees (P j) =
          (((tuple j).1).map fun p : PolyLe (j.1 + 1) n K ↦ factorDegrees p.rep.1).sum := by
      intro j
      rw [factorDegrees_multiset_prod fun f hf ↦ by
        obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hf
        exact Subtype.coe_ne_coe.mpr p.rep_ne_zero]
      rw [Multiset.map_map]
      rfl
    have hcard_total : (∑ j : Fin d,
        (((tuple j).1).map fun p : PolyLe (j.1 + 1) n K ↦ (factorDegrees p.rep.1).card).sum) =
        ∑ j : Fin d, μ.parts.count (j.1 + 1) := by
      have h1 : (factorDegrees (partitionPolyMul tuple).rep.1).card = μ.parts.card :=
        congrArg Multiset.card hmem.2
      rw [factorDegrees_eq_of_associated hassoc, factorDegrees_finset_prod _ hP0,
        Multiset.card_sum] at h1
      have hsum_eq : (∑ j : Fin d, (factorDegrees (P j)).card) =
          ∑ j : Fin d, (((tuple j).1).map
            fun p : PolyLe (j.1 + 1) n K ↦ (factorDegrees p.rep.1).card).sum := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hfd_j j]
        induction (tuple j).1 using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [hsum_eq] at h1
      exact h1.trans (partition_sum_count μ).symm
    have hcard_j : ∀ j : Fin d,
        (((tuple j).1).map fun p : PolyLe (j.1 + 1) n K ↦ (factorDegrees p.rep.1).card).sum =
          μ.parts.count (j.1 + 1) := by
      have hge_j : ∀ j : Fin d, μ.parts.count (j.1 + 1) ≤
          (((tuple j).1).map fun p : PolyLe (j.1 + 1) n K ↦ (factorDegrees p.rep.1).card).sum := by
        intro j
        have hcnt_j : (tuple j).1.card = μ.parts.count (j.1 + 1) := (tuple j).2
        have hle := Multiset.sum_map_le_sum_map (fun _ : PolyLe (j.1 + 1) n K ↦ 1)
          (fun p : PolyLe (j.1 + 1) n K ↦ (factorDegrees p.rep.1).card)
          (fun p hp ↦ hp_card_ge j p hp)
        simpa [hcnt_j] using hle
      intro j
      by_contra hne
      have hlt : μ.parts.count (j.1 + 1) <
          (((tuple j).1).map fun p : PolyLe (j.1 + 1) n K ↦ (factorDegrees p.rep.1).card).sum :=
        lt_of_le_of_ne (hge_j j) (Ne.symm hne)
      have hlt_sum := Finset.sum_lt_sum (fun i _ ↦ hge_j i) ⟨j, Finset.mem_univ j, hlt⟩
      exact ne_of_lt hlt_sum hcard_total.symm
    have hp_irr : ∀ (j : Fin d), ∀ p ∈ (tuple j).1, p ∈ Irr (j.1 + 1) n K := by
      intro j p hp
      have hcnt_j : (tuple j).1.card = μ.parts.count (j.1 + 1) := (tuple j).2
      refine ⟨hp_deg j p hp, ?_⟩
      have hp0 : p.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr p.rep_ne_zero
      have hcard1 : (UniqueFactorizationMonoid.factors p.rep.1).card = 1 := by
        by_contra hne1
        have hgt1 : 1 < (factorDegrees p.rep.1).card := by
          rw [factorDegrees_def, Multiset.card_map]
          exact lt_of_le_of_ne
            (by simpa [factorDegrees_def] using hp_card_ge j p hp) (Ne.symm hne1)
        have hlt_sum : (((tuple j).1).map fun _ : PolyLe (j.1 + 1) n K ↦ 1).sum <
            (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ (factorDegrees q.rep.1).card).sum :=
          Multiset.sum_lt_sum (fun q hq ↦ hp_card_ge j q hq) ⟨p, hp, hgt1⟩
        simp only [Multiset.sum_replicate, hcnt_j, smul_eq_mul, mul_one,
          Multiset.map_const'] at hlt_sum
        rw [hcard_j j] at hlt_sum
        exact lt_irrefl _ hlt_sum
      obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp hcard1
      have hq_irr : Irreducible q :=
        UniqueFactorizationMonoid.irreducible_of_factor q (hq ▸ Multiset.mem_singleton_self q)
      have hassoc_q : Associated q p.rep.1 := by
        simpa [hq] using UniqueFactorizationMonoid.factors_prod hp0
      exact hassoc_q.irreducible_iff.mp hq_irr
    refine ⟨fun j ↦ ⟨((tuple j).1).attach.map fun ⟨p, hp⟩ ↦ ⟨p, hp_irr j p hp⟩, by
      rw [Multiset.card_map, Multiset.card_attach]
      exact (tuple j).2⟩, ?_⟩
    ext1 j
    ext1
    exact (Multiset.map_map Subtype.val
      (fun x : {p // p ∈ (tuple j).1} ↦ (⟨x.1, hp_irr j x.1 x.2⟩ : Irr (j.1 + 1) n K))
      (tuple j).1.attach).trans (Multiset.attach_map_val _)
  · rintro ⟨s, rfl⟩
    exact partitionPolyMul_partitionIrrToPoly_mem_ufdStratum s

/-- Bijection between `PartitionIrrSpace d n K μ` and the UFD stratum `ufdStratum d n K μ` for
`1 ≤ d` and any field `K`. -/
noncomputable def ufdStratumEquiv (d n : ℕ) (hd : 1 ≤ d) (K : Type*) [Field K]
    (μ : Nat.Partition d) :
    PartitionIrrSpace d n K μ ≃ ufdStratum d n K μ :=
  Equiv.ofBijective
    (fun s ↦ ⟨partitionPolyMul (partitionIrrToPoly s),
      partitionPolyMul_partitionIrrToPoly_mem_ufdStratum s⟩)
    ⟨fun s₁ s₂ h ↦ by
      have heq : (ufdDecompositionEquiv d n hd K ⟨μ, s₁⟩ : PolyLe d n K) =
          ufdDecompositionEquiv d n hd K ⟨μ, s₂⟩ := by
        dsimp only [ufdDecompositionEquiv]
        exact congrArg (Subtype.val : ufdStratum d n K μ → PolyLe d n K) h
      have hsig : (⟨μ, s₁⟩ : Σ ν : Nat.Partition d, PartitionIrrSpace d n K ν) = ⟨μ, s₂⟩ :=
        (ufdDecompositionEquiv d n hd K).injective (Subtype.ext heq)
      exact eq_of_heq (Sigma.mk.inj hsig).2,
     fun ⟨p, hp⟩ ↦ by
      obtain ⟨⟨ν, s⟩, hps⟩ := (ufdDecompositionEquiv d n hd K).surjective ⟨p, hp.1⟩
      have hpeq : partitionPolyMul (partitionIrrToPoly s) = p := by
        have hval := congrArg (Subtype.val : Poly d n K → PolyLe d n K) hps
        dsimp only [ufdDecompositionEquiv] at hval
        exact hval
      have hν : ν = μ := by
        ext1
        have h1 := (partitionPolyMul_partitionIrrToPoly_mem_ufdStratum s).2
        rw [hpeq, hp.2] at h1
        exact h1.symm
      subst hν
      exact ⟨s, Subtype.ext hpeq⟩⟩

/-- If `f : X → Y` is a continuous closed map, `e : Z → X` is an embedding onto `f ⁻¹' B`,
and `z ↦ ⟨f (e z), _⟩ : Z → B` is bijective, then `Z ≃ₜ B` is a homeomorphism. -/
noncomputable def homeomorph_of_isClosedMap_preimage_bijective {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    {B : Set Y} {e : Z → X} (he : Topology.IsEmbedding e) (hpre : f ⁻¹' B = Set.range e)
    (hbij : Function.Bijective fun z : Z ↦ (⟨f (e z), by
      have hz : e z ∈ f ⁻¹' B := hpre ▸ Set.mem_range_self z
      exact hz⟩ : B)) :
    Z ≃ₜ B := by
  let g : Z → B := fun z ↦ ⟨f (e z), by
    have hz : e z ∈ f ⁻¹' B := hpre ▸ Set.mem_range_self z
    exact hz⟩
  have hg_cont : Continuous g := (hf_cont.comp he.continuous).subtype_mk _
  have hg_closed : IsClosedMap g := by
    intro C hC
    rw [he.isClosed_iff] at hC
    obtain ⟨K, hK, rfl⟩ := hC
    have himg : (Subtype.val : B → Y) '' (g '' (e ⁻¹' K)) = (f '' K) ∩ B := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, g]
      constructor
      · rintro ⟨_, ⟨z, hzK, rfl⟩, rfl⟩
        have hzB : f (e z) ∈ B := by
          have : e z ∈ f ⁻¹' B := hpre ▸ Set.mem_range_self z
          exact this
        exact ⟨⟨e z, hzK, rfl⟩, hzB⟩
      · rintro ⟨⟨x, hxK, rfl⟩, hxB⟩
        have hx_pre : x ∈ f ⁻¹' B := hxB
        rw [hpre] at hx_pre
        obtain ⟨z, rfl⟩ := hx_pre
        exact ⟨⟨f (e z), hxB⟩, ⟨z, hxK, rfl⟩, rfl⟩
    rw [isClosed_induced_iff]
    refine ⟨f '' K, hf_closed K hK, ?_⟩
    apply Subtype.val_injective.image_injective
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact himg.symm
  exact (Equiv.ofBijective g hbij).toHomeomorphOfContinuousClosed hg_cont hg_closed

/-- **Topological UFD stratum homeomorphism**: for `1 ≤ d`, a compact Hausdorff projective
polynomial space `PolyLe d n K`, and any partition `μ` of `d`, projective polynomial
multiplication induces a homeomorphism
`(∀ j : Fin d, Sym (Irr (j.1 + 1) n K) (μ.parts.count (j.1 + 1))) ≃ₜ ufdStratum d n K μ`. -/
noncomputable def ufdStratumHomeomorph (d n : ℕ) (hd : 1 ≤ d) (K : Type*) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [CompactSpace (ℙ K (FinMonomLe d n → K))] (μ : Nat.Partition d) :
    PartitionIrrSpace d n K μ ≃ₜ ufdStratum d n K μ := by
  have hcomp_j : ∀ j : Fin d, CompactSpace (PolyLe (j.1 + 1) n K) := fun j ↦
    compactSpace_polyLe_of_le (by omega : j.1 + 1 ≤ d) n K
  have hclosed : IsClosedMap (partitionPolyMul (d := d) (n := n) (K := K) (μ := μ)) :=
    (continuous_partitionPolyMul d n K μ).isClosedMap
  exact homeomorph_of_isClosedMap_preimage_bijective
    (continuous_partitionPolyMul d n K μ) hclosed
    (isEmbedding_partitionIrrToPoly μ) (preimage_partitionPolyMul_ufdStratum μ)
    (ufdStratumEquiv d n hd K μ).bijective

end Papers.arxiv_2011_05572
