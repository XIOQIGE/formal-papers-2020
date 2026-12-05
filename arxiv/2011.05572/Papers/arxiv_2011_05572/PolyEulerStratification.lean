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

public import PaperLib.AlgebraicTopology.Singular.CompactSupport.Macdonald
public import Papers.arxiv_2011_05572.PolyEuler
public import Papers.arxiv_2011_05572.PolyFactorFilter

/-!
# UFD Stratification Scissor Additivity for Compactly Supported Euler Characteristics

This module formalizes the unnumbered UFD partition Euler characteristic identity in the proof of
Theorem 3.4 (`main.tex`, line 405) of Trevor Hyde, *Euler characteristic of the space of real
multivariate irreducible polynomials* (`arXiv:2011.05572v1`), applying closed–open scissor
additivity to the irreducible-factor filtration `polyFactorFilter d n r K` and Macdonald's
symmetric-power formula to deduce
`χ_c(Poly_{d, n}(K)) = ∑_{μ ⊢ d} ∏_{j=1}^d Ring.multichoose (χ_c(Irr_{j, n}(K))) (m_j(μ))`
for `K ∈ {ℝ, ℂ}` and `1 ≤ d`.
-/

@[expose] public section

noncomputable section

open PaperLib
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2011_05572

private theorem isLocallyClosedSemialgebraic_of_unique {X : Type} [TopologicalSpace X]
    [Unique X] : TopCat.IsLocallyClosedSemialgebraic X := by
  let S : Set (Fin 0 → ℝ) := Set.univ
  have hSsa : TauCeti.IsSemialgebraic S := by
    have heq : S = {x : Fin 0 → ℝ | 0 ≤ MvPolynomial.eval x (MvPolynomial.C 0)} := by
      ext x; simp [S]
    rw [heq]
    exact TauCeti.isSemialgebraic_eval_nonneg _
  let e : X ≃ₜ ↥(S \ ∅) :=
    { toFun _ := ⟨fun i ↦ Fin.elim0 i, ⟨Set.mem_univ _, Set.notMem_empty _⟩⟩
      invFun _ := default
      left_inv x := Subsingleton.elim _ x
      right_inv y := Subtype.ext (funext fun i ↦ Fin.elim0 i)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact (TopCat.isLocallyClosedSemialgebraic_diff isCompact_univ hSsa (Set.empty_subset S)
    isClosed_empty TauCeti.isSemialgebraic_empty).of_homeomorph e.symm

private theorem compactSupportEulerChar_pi_fin {k : ℕ} {Y : Fin k → Type}
    [∀ j, TopologicalSpace (Y j)]
    (hY : ∀ j, TopCat.IsLocallyClosedSemialgebraic (Y j)) :
    TopCat.IsLocallyClosedSemialgebraic (∀ j, Y j) ∧
      TopCat.compactSupportEulerChar (∀ j, Y j) =
        ∏ j : Fin k, TopCat.compactSupportEulerChar (Y j) := by
  induction k with
  | zero =>
    let _ : Unique (∀ j : Fin 0, Y j) :=
      { default := fun j ↦ Fin.elim0 j
        uniq f := funext fun j ↦ Fin.elim0 j }
    exact ⟨isLocallyClosedSemialgebraic_of_unique,
      by simp [TopCat.compactSupportEulerChar_of_unique]⟩
  | succ k ih =>
    obtain ⟨h_tail_sa, h_tail_ec⟩ := ih fun i ↦ hY i.succ
    let eSucc : (∀ j : Fin (k + 1), Y j) ≃ₜ Y 0 × (∀ i : Fin k, Y i.succ) :=
      { toFun f := (f 0, fun i ↦ f i.succ)
        invFun p := Fin.cons p.1 p.2
        left_inv f := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        right_inv p := Prod.ext rfl (funext fun _ ↦ rfl)
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun j ↦
          Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j }
    have hprod_sa : TopCat.IsLocallyClosedSemialgebraic (Y 0 × (∀ i : Fin k, Y i.succ)) :=
      (hY 0).prod h_tail_sa
    refine ⟨eSucc.isLocallyClosedSemialgebraic_iff.mpr hprod_sa, ?_⟩
    rw [eSucc.compactSupportEulerChar_eq, (hY 0).compactSupportEulerChar_prod h_tail_sa,
      h_tail_ec, Fin.prod_univ_succ]

private def unionHomeomorphSumOfDisjointOpen {D : Type*} [TopologicalSpace D] {A B : Set D}
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint A B) :
    ↥(A ∪ B) ≃ₜ ↥A ⊕ ↥B := by
  classical
  exact
    { toFun x := if hx : x.1 ∈ A then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, Or.resolve_left x.2 hx⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun y ↦ ⟨y.1, Or.inr y.2⟩)
      left_inv x := by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (x | y)
        · simp [x.2]
        · have hnotA : y.1 ∉ A := Set.disjoint_right.mp hdisj y.2
          simp [hnotA]
      continuous_toFun := by
        let U₁ : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
        let U₂ : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
        have hU₁ : IsOpen U₁ := hA.preimage continuous_subtype_val
        have hU₂ : IsOpen U₂ := hB.preimage continuous_subtype_val
        have hcov : (Set.univ : Set ↥(A ∪ B)) ⊆ U₁ ∪ U₂ := fun x _ ↦ x.2
        let fn : ↥(A ∪ B) → ↥A ⊕ ↥B := fun x ↦
          if hx : x.1 ∈ A then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, Or.resolve_left x.2 hx⟩
        refine continuousOn_univ.mp
          (ContinuousOn.mono (ContinuousOn.union_of_isOpen (f := fn) ?_ ?_ hU₁ hU₂) hcov)
        · rw [continuousOn_iff_continuous_domRestrict]
          have hres : U₁.domRestrict fn = fun z : U₁ ↦ Sum.inl ⟨z.1.1, z.2⟩ := by
            ext z
            exact dite_eq_left z.2
          rw [hres]
          exact continuous_inl.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        · rw [continuousOn_iff_continuous_domRestrict]
          have hres : U₂.domRestrict fn = fun z : U₂ ↦ Sum.inr ⟨z.1.1, z.2⟩ := by
            ext z
            have hnotA : z.1.1 ∉ A := Set.disjoint_right.mp hdisj z.2
            simp only [Set.domRestrict_apply, fn, hnotA, ↓reduceDIte]
          rw [hres]
          exact continuous_inr.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := continuous_sum_dom.mpr
        ⟨continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩ }

private def subtypeImageHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {emb : X → Y} (hemb : Topology.IsEmbedding emb) (U : Set X) :
    ↥(emb '' U) ≃ₜ ↥U where
  toFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  invFun u := ⟨emb u.1, ⟨u.1, u.2, rfl⟩⟩
  left_inv y := Subtype.ext (Classical.choose_spec y.2).2
  right_inv u := Subtype.ext (hemb.injective (Classical.choose_spec (⟨u.1, u.2, rfl⟩ :
    emb u.1 ∈ emb '' U)).2)
  continuous_toFun := by
    refine Continuous.subtype_mk (hemb.isInducing.continuous_iff.mpr ?_) _
    convert continuous_subtype_val using 1
    ext y
    exact (Classical.choose_spec y.2).2
  continuous_invFun := (hemb.continuous.comp continuous_subtype_val).subtype_mk _

private theorem compactSupportEulerChar_biUnion_clopen {α D : Type} [TopologicalSpace D]
    (S : Finset α) (piece : α → Set D)
    (hclopen : ∀ a ∈ S, IsOpen (piece a) ∧ IsClosed (piece a))
    (hdisj : (S : Set α).PairwiseDisjoint piece)
    (hsa : ∀ a ∈ S, TopCat.IsLocallyClosedSemialgebraic ↥(piece a)) :
    TopCat.IsLocallyClosedSemialgebraic ↥(⋃ a ∈ S, piece a) ∧
      TopCat.compactSupportEulerChar ↥(⋃ a ∈ S, piece a) =
        ∑ a ∈ S, TopCat.compactSupportEulerChar ↥(piece a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : IsEmpty ↥(⋃ a ∈ (∅ : Finset α), piece a) :=
      ⟨fun x ↦ by have hx := x.2; simp at hx⟩
    let eEmpty : ↥(⋃ a ∈ (∅ : Finset α), piece a) ≃ₜ ↥((∅ : Set (Fin 0 → ℝ)) \ ∅) :=
      { toFun x := False.elim (hempty.false x)
        invFun y := False.elim y.2.1
        left_inv x := False.elim (hempty.false x)
        right_inv y := False.elim y.2.1
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact ⟨(TopCat.isLocallyClosedSemialgebraic_diff isCompact_empty
        TauCeti.isSemialgebraic_empty (Set.empty_subset _) isClosed_empty
        TauCeti.isSemialgebraic_empty).of_homeomorph eEmpty.symm,
      by simp [TopCat.compactSupportEulerChar_of_isEmpty]⟩
  | @insert a s ha ih =>
    have hclopen_s : ∀ b ∈ s, IsOpen (piece b) ∧ IsClosed (piece b) := fun b hb ↦
      hclopen b (Finset.mem_insert_of_mem hb)
    have hdisj_s : (s : Set α).PairwiseDisjoint piece :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hsa_s : ∀ b ∈ s, TopCat.IsLocallyClosedSemialgebraic ↥(piece b) := fun b hb ↦
      hsa b (Finset.mem_insert_of_mem hb)
    obtain ⟨hB_sa, hB_ec⟩ := ih hclopen_s hdisj_s hsa_s
    have hA_sa := hsa a (Finset.mem_insert_self a s)
    let A := piece a
    let B := ⋃ b ∈ s, piece b
    have hA_open : IsOpen A := (hclopen a (Finset.mem_insert_self a s)).1
    have hB_open : IsOpen B := isOpen_biUnion fun b hb ↦ (hclopen_s b hb).1
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_iUnion_right]
      intro b
      rw [Set.disjoint_iUnion_right]
      intro hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    have hunion_eq : (⋃ b ∈ insert a s, piece b) = A ∪ B := by
      ext x; simp [A, B]
    let e := (Homeomorph.setCongr hunion_eq).trans
      (unionHomeomorphSumOfDisjointOpen hA_open hB_open hAB_disj)
    refine ⟨e.isLocallyClosedSemialgebraic_iff.mpr (hA_sa.sum hB_sa), ?_⟩
    rw [e.compactSupportEulerChar_eq,
      TopCat.compactSupportEulerChar_sum_of_isLocallyClosedSemialgebraic hA_sa hB_sa,
      hB_ec, Finset.sum_insert ha]

private theorem mem_ufdStratum_of_mem_range_partitionPolyMul
    {d n : ℕ} {K : Type*} [Field K] {μ : Nat.Partition d} {p : PolyLe d n K}
    (hdeg : p ∈ Poly d n K) (hcard : (factorDegrees p.rep.1).card = μ.parts.card)
    (hrange : p ∈ Set.range (partitionPolyMul (d := d) (n := n) (K := K) (μ := μ))) :
    p ∈ ufdStratum d n K μ := by
  obtain ⟨tuple, rfl⟩ := hrange
  let P : Fin d → MvPolynomial (Fin n) K := fun j ↦
    (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ q.rep.1).prod
  have hP0 : ∀ j ∈ (Finset.univ : Finset (Fin d)), P j ≠ 0 := by
    intro j _
    refine multiset_prod_ne_zero_of_isDomain fun f hf ↦ ?_
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Subtype.coe_ne_coe.mpr q.rep_ne_zero
  have hassoc : Associated (partitionPolyMul tuple).rep.1 (∏ j : Fin d, P j) := by
    let g : MvPolyLe d n K :=
      ⟨∏ j : Fin d, (polyLeSymProd (tuple j)).rep.1, by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc (∑ j : Fin d, (polyLeSymProd (tuple j)).rep.1.totalDegree)
            ≤ ∑ j : Fin d, μ.parts.count (j.1 + 1) * (j.1 + 1) :=
              Finset.sum_le_sum fun j _ ↦ (polyLeSymProd (tuple j)).rep.2
          _ = d := partition_sum_count_mul_succ μ⟩
    have hg0 : g.1 ≠ 0 :=
      (Finset.prod_ne_zero_iff (s := Finset.univ)).mpr fun j _ ↦
        Subtype.coe_ne_coe.mpr (polyLeSymProd (tuple j)).rep_ne_zero
    have hg : g ≠ 0 := Subtype.coe_ne_coe.mp hg0
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K g hg
    have h1 : Associated (partitionPolyMul tuple).rep.1 g.1 :=
      (associated_iff_exists_units_smul.mpr ⟨u, (congrArg Subtype.val hu.symm).symm⟩).symm
    refine h1.trans (Associated.prod Finset.univ _ P fun j _ ↦ ?_)
    let gj : MvPolyLe (μ.parts.count (j.1 + 1) * (j.1 + 1)) n K :=
      ⟨P j, by
        refine (totalDegree_multiset_prod_le _).trans ?_
        rw [Multiset.map_map]
        have hle : ((tuple j).1.map (MvPolynomial.totalDegree ∘
            fun q : PolyLe (j.1 + 1) n K ↦ q.rep.1)).sum ≤
            ((tuple j).1.map fun _ : PolyLe (j.1 + 1) n K ↦ j.1 + 1).sum :=
          Multiset.sum_map_le_sum_map _ _ fun q _ ↦ q.rep.2
        simpa [(tuple j).2] using hle⟩
    have hgj : gj ≠ 0 := Subtype.coe_ne_coe.mp (hP0 j (Finset.mem_univ j))
    obtain ⟨uj, huj⟩ := Projectivization.exists_smul_eq_mk_rep K gj hgj
    exact (associated_iff_exists_units_smul.mpr ⟨uj, (congrArg Subtype.val huj.symm).symm⟩).symm
  have hPdeg_le : ∀ j : Fin d, (P j).totalDegree ≤ μ.parts.count (j.1 + 1) * (j.1 + 1) := by
    intro j
    refine (totalDegree_multiset_prod_le _).trans ?_
    rw [Multiset.map_map]
    have hle : ((tuple j).1.map (MvPolynomial.totalDegree ∘
        fun q : PolyLe (j.1 + 1) n K ↦ q.rep.1)).sum ≤
        ((tuple j).1.map fun _ : PolyLe (j.1 + 1) n K ↦ j.1 + 1).sum :=
      Multiset.sum_map_le_sum_map _ _ fun q _ ↦ q.rep.2
    simpa [(tuple j).2] using hle
  have hPdeg_sum : (∑ j : Fin d, (P j).totalDegree) =
      ∑ j : Fin d, μ.parts.count (j.1 + 1) * (j.1 + 1) := by
    rw [← totalDegree_finset_prod_of_isDomain Finset.univ hP0,
      ← totalDegree_eq_of_associated hassoc, hdeg, partition_sum_count_mul_succ μ]
  have hPdeg_eq : ∀ j : Fin d, (P j).totalDegree = μ.parts.count (j.1 + 1) * (j.1 + 1) := by
    intro j
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun i _ ↦ hPdeg_le i)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hPdeg_le j) hne⟩
    omega
  have hp_deg : ∀ (j : Fin d), ∀ q ∈ (tuple j).1, q.rep.1.totalDegree = j.1 + 1 := by
    intro j q hq
    by_contra hne
    have hlt : q.rep.1.totalDegree < j.1 + 1 := lt_of_le_of_ne q.rep.2 hne
    have hPj_eq : (P j).totalDegree =
        (((tuple j).1).map fun f : PolyLe (j.1 + 1) n K ↦ f.rep.1.totalDegree).sum := by
      rw [totalDegree_multiset_prod_of_isDomain, Multiset.map_map]
      · rfl
      · intro f hf
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hf
        exact Subtype.coe_ne_coe.mpr r.rep_ne_zero
    have hlt_sum : (((tuple j).1).map fun f : PolyLe (j.1 + 1) n K ↦ f.rep.1.totalDegree).sum <
        (((tuple j).1).map fun _ : PolyLe (j.1 + 1) n K ↦ j.1 + 1).sum :=
      Multiset.sum_lt_sum (fun f _ ↦ f.rep.2) ⟨q, hq, hlt⟩
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, (tuple j).2] at hlt_sum
    have hP_eq_j := hPdeg_eq j
    omega
  have hp_card_ge : ∀ (j : Fin d), ∀ q ∈ (tuple j).1, 1 ≤ (factorDegrees q.rep.1).card := by
    intro j q hq
    have hq0 : q.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr q.rep_ne_zero
    have hnot_u : ¬ IsUnit q.rep.1 := fun hu ↦ by
      have h0 := totalDegree_eq_zero_of_isUnit hu; have hdeg_q := hp_deg j q hq; omega
    obtain ⟨f, hf⟩ := UniqueFactorizationMonoid.exists_mem_factors hq0 hnot_u
    rw [factorDegrees_def, Multiset.card_map]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨f, hf⟩
  have hfd_j : ∀ j : Fin d,
      factorDegrees (P j) =
        (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ factorDegrees q.rep.1).sum := by
    intro j
    rw [factorDegrees_multiset_prod fun f hf ↦ by
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hf
      exact Subtype.coe_ne_coe.mpr q.rep_ne_zero, Multiset.map_map]
    rfl
  have hcard_total : (∑ j : Fin d,
      (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ (factorDegrees q.rep.1).card).sum) =
      ∑ j : Fin d, μ.parts.count (j.1 + 1) := by
    have h1 := hcard
    rw [factorDegrees_eq_of_associated hassoc, factorDegrees_finset_prod _ hP0,
      Multiset.card_sum] at h1
    have hsum_eq : (∑ j : Fin d, (factorDegrees (P j)).card) =
        ∑ j : Fin d, (((tuple j).1).map
          fun q : PolyLe (j.1 + 1) n K ↦ (factorDegrees q.rep.1).card).sum := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfd_j j]
      induction (tuple j).1 using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [hsum_eq] at h1
    exact h1.trans (partition_sum_count μ).symm
  have hge_j : ∀ j : Fin d, μ.parts.count (j.1 + 1) ≤
      (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ (factorDegrees q.rep.1).card).sum := by
    intro j
    have hle := Multiset.sum_map_le_sum_map (fun _ : PolyLe (j.1 + 1) n K ↦ 1)
      (fun q : PolyLe (j.1 + 1) n K ↦ (factorDegrees q.rep.1).card) (fun q hq ↦ hp_card_ge j q hq)
    simpa [(tuple j).2] using hle
  have hcard_j : ∀ j : Fin d,
      (((tuple j).1).map fun q : PolyLe (j.1 + 1) n K ↦ (factorDegrees q.rep.1).card).sum =
        μ.parts.count (j.1 + 1) := by
    intro j
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun i _ ↦ hge_j i)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hge_j j) (Ne.symm hne)⟩
    exact ne_of_lt hlt hcard_total.symm
  have hp_irr : ∀ (j : Fin d), ∀ q ∈ (tuple j).1, q ∈ Irr (j.1 + 1) n K := by
    intro j q hq
    refine ⟨hp_deg j q hq, ?_⟩
    have hq0 : q.rep.1 ≠ 0 := Subtype.coe_ne_coe.mpr q.rep_ne_zero
    have hcard1 : (UniqueFactorizationMonoid.factors q.rep.1).card = 1 := by
      by_contra hne1
      have hgt1 : 1 < (factorDegrees q.rep.1).card := by
        rw [factorDegrees_def, Multiset.card_map]
        exact lt_of_le_of_ne (by simpa [factorDegrees_def] using hp_card_ge j q hq) (Ne.symm hne1)
      have hlt_sum := Multiset.sum_lt_sum (fun f hf ↦ hp_card_ge j f hf) ⟨q, hq, hgt1⟩
      simp only [Multiset.sum_replicate, (tuple j).2, smul_eq_mul, mul_one,
        Multiset.map_const'] at hlt_sum
      rw [hcard_j j] at hlt_sum
      exact lt_irrefl _ hlt_sum
    obtain ⟨f, hf⟩ := Multiset.card_eq_one.mp hcard1
    have hf_irr : Irreducible f :=
      UniqueFactorizationMonoid.irreducible_of_factor f (hf ▸ Multiset.mem_singleton_self f)
    have hassoc_f : Associated f q.rep.1 := by
      simpa [hf] using UniqueFactorizationMonoid.factors_prod hq0
    exact hassoc_f.irreducible_iff.mp hf_irr
  let s : PartitionIrrSpace d n K μ := fun j ↦
    ⟨((tuple j).1).attach.map fun ⟨q, hq⟩ ↦ ⟨q, hp_irr j q hq⟩, by
      rw [Multiset.card_map, Multiset.card_attach]; exact (tuple j).2⟩
  have htuple_eq : partitionIrrToPoly s = tuple := by
    ext1 j; ext1
    exact (Multiset.map_map Subtype.val
      (fun x : {q // q ∈ (tuple j).1} ↦ (⟨x.1, hp_irr j x.1 x.2⟩ : Irr (j.1 + 1) n K))
      (tuple j).1.attach).trans (Multiset.attach_map_val _)
  rw [← htuple_eq]
  exact partitionPolyMul_partitionIrrToPoly_mem_ufdStratum s

private theorem compactSupportEulerChar_polyFactorFilter_sdiff
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (K : Type) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [CompactSpace (ℙ K (FinMonomLe d n → K))]
    (hIrr_loc : ∀ j : ℕ, TopCat.IsLocallyClosedSemialgebraic ↥(Irr j n K))
    (r : ℕ) :
    TopCat.compactSupportEulerChar
        ↥(polyFactorFilter d n r K \ polyFactorFilter d n (r + 1) K) =
      ∑ μ ∈ Finset.univ.filter (fun μ : Nat.Partition d ↦ μ.parts.card = r),
        ∏ j : Fin d, Ring.multichoose
          (TopCat.compactSupportEulerChar ↥(Irr (j.1 + 1) n K))
          (μ.parts.count (j.1 + 1)) := by
  classical
  let D := ↥(polyFactorFilter d n r K \ polyFactorFilter d n (r + 1) K)
  let S_r : Finset (Nat.Partition d) :=
    Finset.univ.filter (fun μ : Nat.Partition d ↦ μ.parts.card = r)
  let piece : Nat.Partition d → Set D :=
    fun μ ↦ {x : D | x.1 ∈ ufdStratum d n K μ}
  have hx_card : ∀ x : D, (factorDegrees x.1.rep.1).card = r := by
    intro x
    have hge : r ≤ (factorDegrees x.1.rep.1).card := x.2.1.2
    have hnot : ¬ (r + 1 ≤ (factorDegrees x.1.rep.1).card) := fun h ↦
      x.2.2 ⟨x.2.1.1, h⟩
    omega
  have hpiece_cl : ∀ μ ∈ S_r, IsClosed (piece μ) := by
    intro μ hμ
    have hμr : μ.parts.card = r := (Finset.mem_filter.mp hμ).2
    have heq : piece μ =
        (Subtype.val : D → PolyLe d n K) ⁻¹'
          Set.range (partitionPolyMul (d := d) (n := n) (K := K) (μ := μ)) := by
      ext x
      simp only [piece, Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun hrange ↦ ?_⟩
      · obtain ⟨s, hs⟩ := (ufdStratumEquiv d n hd K μ).surjective ⟨x.1, hx⟩
        exact ⟨partitionIrrToPoly s, congrArg Subtype.val hs⟩
      · exact mem_ufdStratum_of_mem_range_partitionPolyMul x.2.1.1
          ((hx_card x).trans hμr.symm) hrange
    rw [heq]
    have hcomp_j : ∀ j : Fin d, CompactSpace (PolyLe (j.1 + 1) n K) := fun j ↦
      compactSpace_polyLe_of_le (by omega : j.1 + 1 ≤ d) n K
    exact ((isCompact_range (continuous_partitionPolyMul d n K μ)).isClosed).preimage
      continuous_subtype_val
  have hdisj : (S_r : Set (Nat.Partition d)).PairwiseDisjoint piece := by
    intro μ₁ _ μ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext1
    exact hx₁.2.symm.trans hx₂.2
  have hcover : (⋃ μ ∈ S_r, piece μ) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, piece, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S_r,
      Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨⟨μ, s⟩, hps⟩ := (ufdDecompositionEquiv d n hd K).surjective ⟨x.1, x.2.1.1⟩
    have hpeq : partitionPolyMul (partitionIrrToPoly s) = x.1 :=
      congrArg Subtype.val hps
    have hstrat : x.1 ∈ ufdStratum d n K μ :=
      hpeq ▸ partitionPolyMul_partitionIrrToPoly_mem_ufdStratum s
    exact ⟨μ, by rw [← hstrat.2, hx_card x], hstrat⟩
  have hclopen : ∀ μ ∈ S_r, IsOpen (piece μ) ∧ IsClosed (piece μ) := by
    intro μ hμ
    refine ⟨?_, hpiece_cl μ hμ⟩
    have hcompl : (piece μ)ᶜ = ⋃ ν ∈ S_r.erase μ, piece ν := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase]
      refine ⟨fun hnot ↦ ?_, ?_⟩
      · have huniv : x ∈ ⋃ ν ∈ S_r, piece ν := hcover ▸ Set.mem_univ x
        simp only [Set.mem_iUnion] at huniv
        obtain ⟨ν, hν, hxν⟩ := huniv
        exact ⟨ν, ⟨fun h ↦ hnot (h ▸ hxν), hν⟩, hxν⟩
      · rintro ⟨ν, ⟨hne, hν⟩, hxν⟩ hxμ
        exact Set.disjoint_left.mp (hdisj hμ hν hne.symm) hxμ hxν
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_biUnion_finset fun ν hν ↦
      hpiece_cl ν (Finset.mem_of_mem_erase hν)
  have hpiece_homeo : ∀ μ ∈ S_r, ↥(piece μ) ≃ₜ PartitionIrrSpace d n K μ := by
    intro μ hμ
    have hμr : μ.parts.card = r := (Finset.mem_filter.mp hμ).2
    let eSub : ↥(piece μ) ≃ₜ ufdStratum d n K μ :=
      { toFun x := ⟨x.1.1, x.2⟩
        invFun y := ⟨⟨y.1, ⟨y.2.1, by rw [y.2.2, hμr]⟩, fun h ↦ by
          have := h.2; rw [y.2.2, hμr] at this; omega⟩, y.2⟩
        left_inv _ := Subtype.ext (Subtype.ext rfl)
        right_inv _ := Subtype.ext rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact eSub.trans (ufdStratumHomeomorph d n hd K μ).symm
  have hpiece_sa_ec : ∀ μ ∈ S_r,
      TopCat.IsLocallyClosedSemialgebraic ↥(piece μ) ∧
        TopCat.compactSupportEulerChar ↥(piece μ) =
          ∏ j : Fin d, Ring.multichoose
            (TopCat.compactSupportEulerChar ↥(Irr (j.1 + 1) n K))
            (μ.parts.count (j.1 + 1)) := by
    intro μ hμ
    obtain ⟨hpi_sa, hpi_ec⟩ := compactSupportEulerChar_pi_fin (fun j : Fin d ↦
      (hIrr_loc (j.1 + 1)).sym (μ.parts.count (j.1 + 1)))
    refine ⟨(hpiece_homeo μ hμ).isLocallyClosedSemialgebraic_iff.mpr hpi_sa, ?_⟩
    rw [(hpiece_homeo μ hμ).compactSupportEulerChar_eq, hpi_ec]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact TopCat.compactSupportEulerChar_sym (hIrr_loc (j.1 + 1)) (μ.parts.count (j.1 + 1))
  obtain ⟨_, hunion_ec⟩ := compactSupportEulerChar_biUnion_clopen S_r piece hclopen hdisj
    fun μ hμ ↦ (hpiece_sa_ec μ hμ).1
  rw [← (Homeomorph.Set.univ D).compactSupportEulerChar_eq,
    (Homeomorph.setCongr hcover.symm).compactSupportEulerChar_eq, hunion_ec]
  exact Finset.sum_congr rfl fun μ hμ ↦ (hpiece_sa_ec μ hμ).2

/-- **Theorem 3.4** (proof, UFD partition sum, `main.tex` line 405) for `K = ℝ`: for every
`1 ≤ d` and `n : ℕ`,
`χ_c(Poly_{d, n}(ℝ)) = ∑_{μ ⊢ d} ∏_{j=1}^d Ring.multichoose (χ_c(Irr_{j, n}(ℝ))) (m_j(μ))`. -/
theorem compactSupportEulerChar_poly_real_eq_partition_sum {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    TopCat.compactSupportEulerChar ↥(Poly d n ℝ) =
      ∑ μ : Nat.Partition d, ∏ j : Fin d,
        Ring.multichoose (TopCat.compactSupportEulerChar ↥(Irr (j.1 + 1) n ℝ))
          (μ.parts.count (j.1 + 1)) := by
  let emb := realProjectorEmbed d n
  have hemb := isClosedEmbedding_realProjectorEmbed d n
  let S := Set.range emb
  have hScomp : IsCompact S := isCompact_range_realProjectorEmbed d n
  have hSsa : TauCeti.IsSemialgebraic S := isSemialgebraic_range_realProjectorEmbed d n
  let F : ℕ → Set (PolyLe d n ℝ) := fun r ↦ polyFactorFilter d n r ℝ ∪ (Poly d n ℝ)ᶜ
  let T : ℕ → Set (Fin (realProjectorDim d n) → ℝ) := fun r ↦ emb '' F r
  have hT_sub : ∀ r, T r ⊆ S := fun r ↦ Set.image_subset_range emb (F r)
  have hT_closed : ∀ {r}, 1 ≤ r → IsClosed (T r) := fun {r} hr ↦
    hemb.isClosedMap (F r) (isClosed_polyFactorFilter_union_compl hd n hr ℝ)
  have hT_sa : ∀ {r}, 1 ≤ r → TauCeti.IsSemialgebraic (T r) := fun {r} hr ↦
    isSemialgebraic_realProjectorEmbed_polyFactorFilter_union_compl hd n hr
  have hT_anti : ∀ r, T (r + 1) ⊆ T r := by
    intro r
    refine Set.image_mono (Set.union_subset_union_left _ fun p hp ↦ ?_)
    exact ⟨hp.1, Nat.le_of_succ_le hp.2⟩
  have hdiff_r : ∀ r, ↥(T r \ T (r + 1)) ≃ₜ
      ↥(polyFactorFilter d n r ℝ \ polyFactorFilter d n (r + 1) ℝ) := by
    intro r
    have hset : T r \ T (r + 1) =
        emb '' (polyFactorFilter d n r ℝ \ polyFactorFilter d n (r + 1) ℝ) := by
      rw [← Set.image_sdiff hemb.injective]
      congr 1
      ext p
      simp only [F, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff]
      by_cases hp : p ∈ Poly d n ℝ <;> simp [hp]
    exact (Homeomorph.setCongr hset).trans (subtypeImageHomeomorph hemb.isEmbedding _)
  have hstep : ∀ r, 1 ≤ r →
      TopCat.compactSupportEulerChar ↥(S \ T (r + 1)) =
        TopCat.compactSupportEulerChar
            ↥(polyFactorFilter d n r ℝ \ polyFactorFilter d n (r + 1) ℝ) +
          TopCat.compactSupportEulerChar ↥(S \ T r) := by
    intro r hr
    rw [TopCat.compactSupportEulerChar_diff_eq_add hScomp hSsa (hT_anti r) (hT_sub r)
      (hT_closed hr) (hT_closed (by omega)) (hT_sa hr) (hT_sa (by omega)),
      (hdiff_r r).compactSupportEulerChar_eq]
  have htelescope : ∀ k : ℕ,
      TopCat.compactSupportEulerChar ↥(S \ T (1 + k)) =
        (∑ r ∈ Finset.Ico 1 (1 + k),
          TopCat.compactSupportEulerChar
            ↥(polyFactorFilter d n r ℝ \ polyFactorFilter d n (r + 1) ℝ)) +
          TopCat.compactSupportEulerChar ↥(S \ T 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, hstep (1 + k) (by omega), ih,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 1 + k)]
      ring
  have hT1_empty : IsEmpty ↥(S \ T 1) := by
    refine ⟨fun y ↦ y.2.2 ?_⟩
    obtain ⟨p, hp_eq⟩ := y.2.1
    refine ⟨p, ?_, hp_eq⟩
    simp [F, polyFactorFilter_one hd n ℝ]
  have hTd_homeo : ↥(S \ T (d + 1)) ≃ₜ ↥(Poly d n ℝ) := by
    have hset : S \ T (d + 1) = emb '' Poly d n ℝ := by
      ext x
      simp only [S, T, F, polyFactorFilter_succ_top, Set.empty_union, Set.mem_sdiff,
        Set.mem_range, Set.mem_image, Set.mem_compl_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨p, Classical.not_not.mp fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ hq (hemb.injective hqp ▸ hp)⟩
    exact (Homeomorph.setCongr hset).trans (subtypeImageHomeomorph hemb.isEmbedding _)
  have hsum_ico : TopCat.compactSupportEulerChar ↥(Poly d n ℝ) =
      ∑ r ∈ Finset.Ico 1 (d + 1),
        ∑ μ ∈ Finset.univ.filter (fun μ : Nat.Partition d ↦ μ.parts.card = r),
          ∏ j : Fin d, Ring.multichoose
            (TopCat.compactSupportEulerChar ↥(Irr (j.1 + 1) n ℝ))
            (μ.parts.count (j.1 + 1)) := by
    have ht := htelescope d
    rw [show 1 + d = d + 1 by omega, hTd_homeo.compactSupportEulerChar_eq,
      TopCat.compactSupportEulerChar_of_isEmpty ↥(S \ T 1), add_zero] at ht
    rw [ht]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact compactSupportEulerChar_polyFactorFilter_sdiff hd n ℝ
      (fun j ↦ isLocallyClosedSemialgebraic_irr_real j n) r
  rw [hsum_ico]
  refine Finset.sum_fiberwise_of_maps_to (g := fun μ : Nat.Partition d ↦ μ.parts.card) ?_ _
  intro μ _
  rw [Finset.mem_Ico]
  have hpos_card : 1 ≤ μ.parts.card := by
    by_contra h0
    have hemp : μ.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := μ.parts_sum
    rw [hemp, Multiset.sum_zero] at hsum
    omega
  have hle_card : μ.parts.card ≤ d := by
    calc μ.parts.card = (μ.parts.map fun _ ↦ 1).sum := by simp
      _ ≤ μ.parts.sum :=
          Multiset.sum_map_le_sum (f := fun _ : ℕ ↦ (1 : ℕ)) fun m hm ↦ μ.parts_pos hm
      _ = d := μ.parts_sum
  exact ⟨hpos_card, Nat.lt_succ_of_le hle_card⟩

/-- **Theorem 3.4** (proof, UFD partition sum, `main.tex` line 405) for `K = ℂ`: for every
`1 ≤ d` and `n : ℕ`,
`χ_c(Poly_{d, n}(ℂ)) = ∑_{μ ⊢ d} ∏_{j=1}^d Ring.multichoose (χ_c(Irr_{j, n}(ℂ))) (m_j(μ))`. -/
theorem compactSupportEulerChar_poly_complex_eq_partition_sum {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    TopCat.compactSupportEulerChar ↥(Poly d n ℂ) =
      ∑ μ : Nat.Partition d, ∏ j : Fin d,
        Ring.multichoose (TopCat.compactSupportEulerChar ↥(Irr (j.1 + 1) n ℂ))
          (μ.parts.count (j.1 + 1)) := by
  let emb := complexProjectorEmbed d n
  have hemb := isClosedEmbedding_complexProjectorEmbed d n
  let S := Set.range emb
  have hScomp : IsCompact S := isCompact_range_complexProjectorEmbed d n
  have hSsa : TauCeti.IsSemialgebraic S := isSemialgebraic_range_complexProjectorEmbed d n
  let F : ℕ → Set (PolyLe d n ℂ) := fun r ↦ polyFactorFilter d n r ℂ ∪ (Poly d n ℂ)ᶜ
  let T : ℕ → Set (Fin (complexProjectorDim d n) → ℝ) := fun r ↦ emb '' F r
  have hT_sub : ∀ r, T r ⊆ S := fun r ↦ Set.image_subset_range emb (F r)
  have hT_closed : ∀ {r}, 1 ≤ r → IsClosed (T r) := fun {r} hr ↦
    hemb.isClosedMap (F r) (isClosed_polyFactorFilter_union_compl hd n hr ℂ)
  have hT_sa : ∀ {r}, 1 ≤ r → TauCeti.IsSemialgebraic (T r) := fun {r} hr ↦
    isSemialgebraic_complexProjectorEmbed_polyFactorFilter_union_compl hd n hr
  have hT_anti : ∀ r, T (r + 1) ⊆ T r := by
    intro r
    refine Set.image_mono (Set.union_subset_union_left _ fun p hp ↦ ?_)
    exact ⟨hp.1, Nat.le_of_succ_le hp.2⟩
  have hdiff_r : ∀ r, ↥(T r \ T (r + 1)) ≃ₜ
      ↥(polyFactorFilter d n r ℂ \ polyFactorFilter d n (r + 1) ℂ) := by
    intro r
    have hset : T r \ T (r + 1) =
        emb '' (polyFactorFilter d n r ℂ \ polyFactorFilter d n (r + 1) ℂ) := by
      rw [← Set.image_sdiff hemb.injective]
      congr 1
      ext p
      simp only [F, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff]
      by_cases hp : p ∈ Poly d n ℂ <;> simp [hp]
    exact (Homeomorph.setCongr hset).trans (subtypeImageHomeomorph hemb.isEmbedding _)
  have hstep : ∀ r, 1 ≤ r →
      TopCat.compactSupportEulerChar ↥(S \ T (r + 1)) =
        TopCat.compactSupportEulerChar
            ↥(polyFactorFilter d n r ℂ \ polyFactorFilter d n (r + 1) ℂ) +
          TopCat.compactSupportEulerChar ↥(S \ T r) := by
    intro r hr
    rw [TopCat.compactSupportEulerChar_diff_eq_add hScomp hSsa (hT_anti r) (hT_sub r)
      (hT_closed hr) (hT_closed (by omega)) (hT_sa hr) (hT_sa (by omega)),
      (hdiff_r r).compactSupportEulerChar_eq]
  have htelescope : ∀ k : ℕ,
      TopCat.compactSupportEulerChar ↥(S \ T (1 + k)) =
        (∑ r ∈ Finset.Ico 1 (1 + k),
          TopCat.compactSupportEulerChar
            ↥(polyFactorFilter d n r ℂ \ polyFactorFilter d n (r + 1) ℂ)) +
          TopCat.compactSupportEulerChar ↥(S \ T 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, hstep (1 + k) (by omega), ih,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 1 + k)]
      ring
  have hT1_empty : IsEmpty ↥(S \ T 1) := by
    refine ⟨fun y ↦ y.2.2 ?_⟩
    obtain ⟨p, hp_eq⟩ := y.2.1
    refine ⟨p, ?_, hp_eq⟩
    simp [F, polyFactorFilter_one hd n ℂ]
  have hTd_homeo : ↥(S \ T (d + 1)) ≃ₜ ↥(Poly d n ℂ) := by
    have hset : S \ T (d + 1) = emb '' Poly d n ℂ := by
      ext x
      simp only [S, T, F, polyFactorFilter_succ_top, Set.empty_union, Set.mem_sdiff,
        Set.mem_range, Set.mem_image, Set.mem_compl_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p, rfl⟩, hnot⟩
        exact ⟨p, Classical.not_not.mp fun hp ↦ hnot ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ hq (hemb.injective hqp ▸ hp)⟩
    exact (Homeomorph.setCongr hset).trans (subtypeImageHomeomorph hemb.isEmbedding _)
  have hsum_ico : TopCat.compactSupportEulerChar ↥(Poly d n ℂ) =
      ∑ r ∈ Finset.Ico 1 (d + 1),
        ∑ μ ∈ Finset.univ.filter (fun μ : Nat.Partition d ↦ μ.parts.card = r),
          ∏ j : Fin d, Ring.multichoose
            (TopCat.compactSupportEulerChar ↥(Irr (j.1 + 1) n ℂ))
            (μ.parts.count (j.1 + 1)) := by
    have ht := htelescope d
    rw [show 1 + d = d + 1 by omega, hTd_homeo.compactSupportEulerChar_eq,
      TopCat.compactSupportEulerChar_of_isEmpty ↥(S \ T 1), add_zero] at ht
    rw [ht]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact compactSupportEulerChar_polyFactorFilter_sdiff hd n ℂ
      (fun j ↦ isLocallyClosedSemialgebraic_irr_complex j n) r
  rw [hsum_ico]
  refine Finset.sum_fiberwise_of_maps_to (g := fun μ : Nat.Partition d ↦ μ.parts.card) ?_ _
  intro μ _
  rw [Finset.mem_Ico]
  have hpos_card : 1 ≤ μ.parts.card := by
    by_contra h0
    have hemp : μ.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := μ.parts_sum
    rw [hemp, Multiset.sum_zero] at hsum
    omega
  have hle_card : μ.parts.card ≤ d := by
    calc μ.parts.card = (μ.parts.map fun _ ↦ 1).sum := by simp
      _ ≤ μ.parts.sum :=
          Multiset.sum_map_le_sum (f := fun _ : ℕ ↦ (1 : ℕ)) fun m hm ↦ μ.parts_pos hm
      _ = d := μ.parts_sum
  exact ⟨hpos_card, Nat.lt_succ_of_le hle_card⟩

end Papers.arxiv_2011_05572
