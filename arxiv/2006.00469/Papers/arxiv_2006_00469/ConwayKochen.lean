/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiv Akshar Yadavalli, Ravi Kunjwal,
   "Contextuality in entanglement-assisted one-shot classical communication", arXiv:2006.00469
   (v4), https://arxiv.org/abs/2006.00469, DOI: https://doi.org/10.22331/q-2022-10-13-839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_00469.Defs

/-!
# KS Basis Sets and the Conway–Kochen 31/55 Counterexample

Formalization of Section 7.3 and Appendix F of Yadavalli–Kunjwal,
*"Contextuality in entanglement-assisted one-shot classical communication"*
(`arXiv:2006.00469v4`, compiled source `ctxvsccarxivv6.tex`), under standard Lean axioms:
- General KS basis sets (`IsKSBasisSet`, `IsOrthogonalKSBasisSet`) and the inequality
  `α(G(N)) < q` for channels decomposing into a KS basis set (`indepNum_lt_card_of_isKSBasisSet`);
- Conway–Kochen 31-vector set (`ck31Vec`, `ck31CompleteBasis`, `ck31IncompleteBasis`,
  `ck31Hypergraph`, `ck31OrthogGraph`): pairwise non-collinear nonzero rays, exact orthogonality
  correspondence (`71` pairs, `0` extra orthogonalities), PVM realization of complete bases in
  `ℂ^3` (`ck31Proj`, `sum_ck31Proj_completeBasis`), 7-leaf KS-uncolourability
  (`ck31_ksUncolourable`), `α(G_31) = 11` (`ck31_indepNum_eq_11`), max disjoint bases `7`,
  and disjoint-basis analysis (`ctxvsccarxivv6.tex:849`) showing any disjoint collection of
  size `12` or `13` from `c17 ∪ i20`
  contains incomplete 2-vector bases while explicit size-12 and size-13 witnesses are
  KS-colourable and admit independent transversals upon completion in `CK55`;
- Completed 55-vector Conway–Kochen set (`ck55Vec`, `ck55Basis`, `ck55Hypergraph`,
  `ck55OrthogGraph`): 51-ray extra orthogonalities `{(2,40), (3,34), (7,32), (8,49)}` (1-indexed),
  exact `CK55` orthogonality correspondence (`123` pairs = `41` bases, `0` extra orthogonalities),
  3-dimensional rank-1 projector realization (`ck55Proj`, `ck55_admitsKSSet`), 7-leaf
  KS-uncolourability (`ck55_ksUncolourable`), `α(G_55) = 25` (`ck55_indepNum_eq_25`), max disjoint
  complete bases `13` (plus elementary `3 * q ≤ 55`), triangle classification, and the negative
  answer `not_every_ksSet_admits_ksBasisSet` to Section 7.3.
-/

public section

namespace Papers.arxiv_2006_00469

open Matrix Hypergraph
open scoped ComplexOrder

section KSBasisSets

variable {X Y ι : Type*}

/-- A KS basis set on a simple graph `G`: a family `bases : ι → Set X` of pairwise disjoint
nonempty cliques of `G` that admits no independent transversal in `G`.
Paper correspondence: Section 7.3, `ctxvsccarxivv6.tex:598-603`. -/
@[expose]
def IsKSBasisSet (G : SimpleGraph X) (bases : ι → Set X) : Prop :=
  (∀ m, (bases m).Nonempty ∧ G.IsClique (bases m)) ∧
  (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (bases m₁) (bases m₂)) ∧
  ¬ ∃ f : ι → X, (∀ m, f m ∈ bases m) ∧ G.IsIndepSet (Set.range f)

lemma isKSBasisSet_def (G : SimpleGraph X) (bases : ι → Set X) :
    IsKSBasisSet G bases =
      ((∀ m, (bases m).Nonempty ∧ G.IsClique (bases m)) ∧
        (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (bases m₁) (bases m₂)) ∧
        ¬ ∃ f : ι → X, (∀ m, f m ∈ bases m) ∧ G.IsIndepSet (Set.range f)) := rfl

/-- If `bases : ι → Set X` is a KS basis set on `G` covering `X`, then `α(G) < |ι|`.
Paper correspondence: Section 7.3, `ctxvsccarxivv6.tex:599`. -/
theorem indepNum_lt_card_of_isKSBasisSet [Finite X] [Fintype ι]
    {G : SimpleGraph X} {bases : ι → Set X}
    (hks : IsKSBasisSet G bases) (hcov : (⋃ m, bases m) = Set.univ) :
    G.indepNum < Fintype.card ι := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  by_contra! hle
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hdisj : ∀ m₁ m₂, m₁ ≠ m₂ →
      Disjoint (S.filter (· ∈ bases m₁)) (S.filter (· ∈ bases m₂)) :=
    fun m₁ m₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hks.2.1 m₁ m₂ hne)
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hpart : S.card = ∑ m : ι, (S.filter (· ∈ bases m)).card := by
    rw [← Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ hdisj m₁ m₂ hne)]
    congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    exact ⟨m, hx, hm⟩
  have hm_le : ∀ m : ι, (S.filter (· ∈ bases m)).card ≤ 1 := fun m ↦
    Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hne ↦
      hS.isIndepSet (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne
        ((hks.1 m).2 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne)
  have hm_eq_one : ∀ m : ι, (S.filter (· ∈ bases m)).card = 1 := fun m ↦ by_contra fun hne ↦ by
    have hlt := Finset.sum_lt_sum (fun m' _ ↦ hm_le m')
      ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hm_le m) hne⟩
    rw [← hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
    have := hS.card_eq; omega
  choose f hf using fun m ↦ Finset.card_pos.mp (by rw [hm_eq_one m]; decide)
  refine hks.2.2 ⟨f, fun m ↦ (Finset.mem_filter.mp (hf m)).2, ?_⟩
  rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ hne hadj
  exact hS.isIndepSet (Finset.mem_filter.mp (hf m₁)).1 (Finset.mem_filter.mp (hf m₂)).1 hne hadj

/-- Specialization of `indepNum_lt_card_of_isKSBasisSet` to a classical channel `N` whose
confusability graph admits a covering KS basis set of size `q`.
Paper correspondence: Section 7.3, `ctxvsccarxivv6.tex:599`. -/
theorem confusabilityGraph_indepNum_lt_of_isKSBasisSet [Finite X] [Fintype ι]
    {N : X → Y → ℝ} {bases : ι → Set X}
    (hks : IsKSBasisSet (confusabilityGraph N) bases) (hcov : (⋃ m, bases m) = Set.univ) :
    (confusabilityGraph N).indepNum < Fintype.card ι :=
  indepNum_lt_card_of_isKSBasisSet hks hcov

/-- Orthogonality graph on vectors `v : X → d → ℂ`: distinct vertices with
`∑ i, star (v x i) * v x' i = 0`. -/
@[expose]
def vectorOrthogGraph {d : Type*} [Fintype d] (v : X → d → ℂ) : SimpleGraph X where
  Adj x x' := x ≠ x' ∧ (∑ i : d, star (v x i) * v x' i) = 0
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have h0 := congrArg star h.2
    simpa [map_sum, star_mul', mul_comm] using h0⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Projective `d`-dimensional orthogonal KS basis set: a family of `q` pairwise disjoint
sets of nonzero vectors `v : X → d → ℂ` each forming a `d`-element complete orthogonal basis
in `ℂ^d` with no independent transversal in `vectorOrthogGraph v`.
Paper correspondence: Section 7.3, `ctxvsccarxivv6.tex:598-604`. -/
@[expose]
def IsOrthogonalKSBasisSet {d : Type*} [Fintype d]
    (v : X → d → ℂ) (bases : ι → Finset X) : Prop :=
  (∀ x, ∃ i, v x i ≠ 0) ∧
  (∀ m, (bases m).card = Fintype.card d ∧
    (∀ x ∈ bases m, ∀ x' ∈ bases m, x ≠ x' → (∑ i : d, star (v x i) * v x' i) = 0)) ∧
  (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (bases m₁) (bases m₂)) ∧
  ¬ ∃ f : ι → X, (∀ m, f m ∈ bases m) ∧
    (vectorOrthogGraph v).IsIndepSet (Set.range f)

lemma IsOrthogonalKSBasisSet.toIsKSBasisSet {d : Type*} [Fintype d] [Nonempty d]
    {v : X → d → ℂ} {bases : ι → Finset X}
    (h : IsOrthogonalKSBasisSet v bases) :
    IsKSBasisSet (vectorOrthogGraph v) (fun m ↦ (bases m : Set X)) := by
  refine ⟨fun m ↦ ⟨?_, ?_⟩, fun m₁ m₂ hne ↦ Finset.disjoint_coe.mpr (h.2.2.1 m₁ m₂ hne), h.2.2.2⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(h.2.1 m).1]; exact Fintype.card_pos)
    exact ⟨x, hx⟩
  · intro x hx x' hx' hne
    exact ⟨hne, (h.2.1 m).2 x hx x' hx' hne⟩

/-- Shared rank-1 projector `|v⟩⟨v| / ‖v‖^2` on `ℂ^3` for an integer ray `v : Fin 3 → ℤ`. -/
@[expose]
noncomputable def rayProj (v : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (((dotProduct v v : ℤ) : ℂ)⁻¹) • Matrix.of fun i j ↦ (v i : ℂ) * (v j : ℂ)

private lemma rayProj_apply (v : Fin 3 → ℤ) (i j : Fin 3) :
    rayProj v i j = (((dotProduct v v : ℤ) : ℂ)⁻¹) * ((v i : ℂ) * (v j : ℂ)) := rfl

private lemma rayProj_isHermitian (v : Fin 3 → ℤ) : (rayProj v).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, rayProj_apply, star_mul', star_intCast, Complex.star_def,
    map_inv₀, map_intCast]; ring

private lemma rayProj_posSemidef {v : Fin 3 → ℤ} (hv : 0 < dotProduct v v) :
    (rayProj v).PosSemidef := by
  let w : Matrix (Fin 3) Unit ℂ := Matrix.of fun i _ ↦ (v i : ℂ)
  have hnorm : (0 : ℝ) < ((dotProduct v v : ℤ) : ℝ) := by exact_mod_cast hv
  have hsmul : rayProj v = (((dotProduct v v : ℤ) : ℝ)⁻¹) • (w * wᴴ) := by
    ext i j; simp [rayProj_apply, Complex.real_smul, Matrix.mul_apply, w]
  rw [hsmul]; exact (posSemidef_self_mul_conjTranspose w).smul (by positivity)

private lemma rayProj_mul_apply (v w : Fin 3 → ℤ) (i j : Fin 3) :
    (rayProj v * rayProj w) i j =
      ((((dotProduct v v : ℤ) : ℂ)⁻¹) * (((dotProduct w w : ℤ) : ℂ)⁻¹)) *
        ((dotProduct v w : ℤ) : ℂ) * ((v i : ℂ) * (w j : ℂ)) := by
  rw [Matrix.mul_apply]; simp_rw [rayProj_apply]
  have hd : ((dotProduct v w : ℤ) : ℂ) = ∑ k : Fin 3, (v k : ℂ) * (w k : ℂ) := by simp [dotProduct]
  rw [hd, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma rayProj_mul_self {v : Fin 3 → ℤ} (hv : 0 < dotProduct v v) :
    rayProj v * rayProj v = rayProj v := by
  ext i j; rw [rayProj_mul_apply, rayProj_apply]
  field_simp [(by exact_mod_cast hv.ne' : ((dotProduct v v : ℤ) : ℂ) ≠ 0)]

private lemma rayProj_mul_eq_zero {v w : Fin 3 → ℤ} (hdot : dotProduct v w = 0) :
    rayProj v * rayProj w = 0 := by ext i j; simp [rayProj_mul_apply, hdot]

private lemma trace_rayProj {v : Fin 3 → ℤ} (hv : 0 < dotProduct v v) :
    (rayProj v).trace = 1 := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, rayProj_apply, ← Finset.mul_sum]
  have hd : ∑ i : Fin 3, (v i : ℂ) * (v i : ℂ) = ((dotProduct v v : ℤ) : ℂ) := by simp [dotProduct]
  rw [hd, inv_mul_cancel₀ (by exact_mod_cast hv.ne')]

private lemma rayProj_scale_apply {v : Fin 3 → ℤ} (hv : 0 < dotProduct v v)
    (hsc : (480 / dotProduct v v) * dotProduct v v = 480) (i j : Fin 3) :
    (480 : ℂ) * rayProj v i j = ((480 / dotProduct v v * v i * v j : ℤ) : ℂ) := by
  rw [rayProj_apply]
  have hs : ((480 / dotProduct v v : ℤ) : ℂ) * ((dotProduct v v : ℤ) : ℂ) = 480 := by
    exact_mod_cast hsc
  push_cast; rw [← hs]
  field_simp [(by exact_mod_cast hv.ne' : ((dotProduct v v : ℤ) : ℂ) ≠ 0)]

private lemma sum3_rayProj_eq_one {u v w : Fin 3 → ℤ}
    (hu : 0 < dotProduct u u) (hv : 0 < dotProduct v v) (hw : 0 < dotProduct w w)
    (hsu : (480 / dotProduct u u) * dotProduct u u = 480)
    (hsv : (480 / dotProduct v v) * dotProduct v v = 480)
    (hsw : (480 / dotProduct w w) * dotProduct w w = 480)
    (hsum : ∀ i j : Fin 3,
      (480 / dotProduct u u) * u i * u j + (480 / dotProduct v v) * v i * v j +
        (480 / dotProduct w w) * w i * w j = if i = j then 480 else 0) :
    rayProj u + rayProj v + rayProj w = 1 := by
  ext i j; apply mul_left_cancel₀ (show (480 : ℂ) ≠ 0 by norm_num)
  simp only [Matrix.add_apply, mul_add, rayProj_scale_apply hu hsu,
    rayProj_scale_apply hv hsv, rayProj_scale_apply hw hsw]
  have hcast : ((480 / dotProduct u u * u i * u j + 480 / dotProduct v v * v i * v j +
      480 / dotProduct w w * w i * w j : ℤ) : ℂ) = ((if i = j then (480 : ℤ) else 0 : ℤ) : ℂ) :=
    by exact_mod_cast hsum i j
  rw [← Int.cast_add, ← Int.cast_add, hcast]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma indepSet_le_of_cover {n : ℕ} (v : Fin n → Fin 3 → ℤ)
    (G : SimpleGraph (Fin n)) (hG : ∀ x y, G.Adj x y ↔ x ≠ y ∧ dotProduct (v x) (v y) = 0)
    {S : Finset (Fin n)} (hS : G.IsIndepSet (S : Set (Fin n)))
    (sin sout : List (Fin n)) (cov : List (List (Fin n))) (k : ℕ)
    (hlen : sin.length + cov.length = k)
    (hclq : cov.all (fun c ↦
      c.all fun x ↦ c.all fun y ↦ x == y || dotProduct (v x) (v y) == 0) = true)
    (hcov : (List.finRange n).all (fun x ↦
      sin.contains x || sout.contains x ||
      cov.any (fun c ↦ c.contains x) ||
      sin.any (fun s ↦ x != s && dotProduct (v x) (v s) == 0)) = true)
    (hin : ∀ x ∈ sin, x ∈ S) (hout : ∀ x ∈ sout, x ∉ S) : S.card ≤ k := by
  have hsub : S ⊆ sin.toFinset ∪ cov.toFinset.biUnion List.toFinset := fun x hx ↦ by
    have h1 := List.all_eq_true.mp hcov x (List.mem_finRange x)
    simp only [List.any_eq_true, List.contains_eq_mem, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, beq_iff_eq, or_assoc] at h1
    rcases h1 with hs | ho | ⟨c, hc, hxc⟩ | ⟨s, hs, hne, hdot⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hs)
    · exact absurd hx (hout x ho)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc, List.mem_toFinset.mpr hxc⟩)
    · exact absurd ((hG x s).mpr ⟨hne, hdot⟩) (hS hx (hin s hs) hne)
  have hc_le : ∀ c ∈ cov.toFinset, (S ∩ c.toFinset).card ≤ 1 := fun c hc ↦
    Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hne ↦ by
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hclq
        c (List.mem_toFinset.mp hc)) a (List.mem_toFinset.mp (Finset.mem_inter.mp ha).2))
        b (List.mem_toFinset.mp (Finset.mem_inter.mp hb).2)
      simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h1
      exact hS (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hne ((hG a b).mpr ⟨hne, h1⟩)
  calc S.card
      ≤ (S ∩ (sin.toFinset ∪ cov.toFinset.biUnion List.toFinset)).card :=
        Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr ⟨hx, hsub hx⟩
    _ ≤ sin.toFinset.card + (cov.toFinset.biUnion fun c ↦ S ∩ c.toFinset).card := by
        rw [Finset.inter_union_distrib_left, Finset.inter_biUnion]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
          (Finset.card_le_card Finset.inter_subset_right) _)
    _ ≤ sin.length + ∑ c ∈ cov.toFinset, (S ∩ c.toFinset).card :=
        Nat.add_le_add sin.toFinset_card_le Finset.card_biUnion_le
    _ ≤ sin.length + ∑ _c ∈ cov.toFinset, 1 := by gcongr with c hc; exact hc_le c hc
    _ ≤ sin.length + cov.length := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]; gcongr; exact cov.toFinset_card_le
    _ = k := hlen

end KSBasisSets

section ConwayKochen31

/-- The 31 integer vectors of the Conway–Kochen KS set in `ℤ^3` (`0`-indexed `0..30`).
Paper correspondence: Appendix F.1, Eqs. (89)–(92), `ctxvsccarxivv6.tex:858-869`. -/
@[expose]
def ck31Vec (x : Fin 31) : Fin 3 → ℤ :=
  match x.1 with
  | 0  => ![-1, 2, 1]   | 1  => ![-1, 2, 0]   | 2  => ![0, 2, 1]    | 3  => ![-1, 2, -1]
  | 4  => ![0, 2, 0]    | 5  => ![1, 2, 1]    | 6  => ![0, 2, -1]   | 7  => ![1, 2, 0]
  | 8  => ![1, 2, -1]   | 9  => ![0, 2, -2]   | 10 => ![2, 2, 0]    | 11 => ![2, 2, -2]
  | 12 => ![-1, 1, -2]  | 13 => ![0, 1, -2]   | 14 => ![-1, 0, -2]  | 15 => ![0, 0, -2]
  | 16 => ![-1, -1, -2] | 17 => ![0, -1, -2]  | 18 => ![0, -2, -2]  | 19 => ![2, 1, -1]
  | 20 => ![2, 1, 0]    | 21 => ![2, 0, -1]   | 22 => ![2, 0, 0]    | 23 => ![2, -1, -1]
  | 24 => ![2, -1, 0]   | 25 => ![2, -2, 0]   | 26 => ![2, 0, -2]   | 27 => ![2, -2, -2]
  | 28 => ![2, 2, 2]    | 29 => ![2, 0, 2]    | _  => ![2, -2, 2]

private def ck31CompTriple (i : Fin 17) : Fin 31 × Fin 31 × Fin 31 :=
  match i.1 with
  | 0  => (0, 11, 29)  | 1  => (1, 15, 20)  | 2  => (2, 13, 22)  | 3  => (3, 26, 28)
  | 4  => (4, 14, 21)  | 5  => (4, 15, 22)  | 6  => (4, 26, 29)  | 7  => (5, 26, 30)
  | 8  => (6, 17, 22)  | 9  => (7, 15, 24)  | 10 => (8, 27, 29)  | 11 => (9, 18, 22)
  | 12 => (9, 23, 28)  | 13 => (10, 12, 27) | 14 => (10, 15, 25) | 15 => (11, 16, 25)
  | _  => (18, 19, 30)

private def ck31IncPair (j : Fin 20) : Fin 31 × Fin 31 :=
  match j.1 with
  | 0  => (0, 13)  | 1  => (0, 20)  | 2  => (1, 19)  | 3  => (2, 12)  | 4  => (3, 17)
  | 5  => (3, 20)  | 6  => (5, 13)  | 7  => (5, 24)  | 8  => (6, 16)  | 9  => (7, 23)
  | 10 => (8, 17)  | 11 => (8, 24)  | 12 => (9, 27)  | 13 => (10, 30) | 14 => (11, 18)
  | 15 => (12, 21) | 16 => (14, 19) | 17 => (14, 23) | 18 => (16, 21) | _  => (25, 28)

/-- The 17 complete 3-vector orthogonal bases of the Conway–Kochen 31-vector set.
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:899-905`. -/
def ck31CompleteBasis (i : Fin 17) : Finset (Fin 31) :=
  {(ck31CompTriple i).1, (ck31CompTriple i).2.1, (ck31CompTriple i).2.2}

/-- The 20 incomplete 2-vector orthogonal bases of the Conway–Kochen 31-vector set.
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:907-913`. -/
def ck31IncompleteBasis (j : Fin 20) : Finset (Fin 31) :=
  {(ck31IncPair j).1, (ck31IncPair j).2}

/-- All 37 bases (`c17` followed by `i20`) of the Conway–Kochen 31-vector set. -/
def ck31AllBasis (b : Fin 37) : Finset (Fin 31) :=
  if h : b.1 < 17 then ck31CompleteBasis ⟨b.1, h⟩
  else ck31IncompleteBasis ⟨b.1 - 17, by omega⟩

private def ck31CompMem (i : Fin 17) (x : Fin 31) : Bool :=
  let t := ck31CompTriple i
  x == t.1 || x == t.2.1 || x == t.2.2

private def ck31IncMem (j : Fin 20) (x : Fin 31) : Bool :=
  let p := ck31IncPair j
  x == p.1 || x == p.2

private def ck31AllMem (b : Fin 37) (x : Fin 31) : Bool :=
  if h : b.1 < 17 then ck31CompMem ⟨b.1, h⟩ x
  else ck31IncMem ⟨b.1 - 17, by omega⟩ x

private lemma mem_ck31CompleteBasis_iff {i : Fin 17} {x : Fin 31} :
    x ∈ ck31CompleteBasis i ↔ ck31CompMem i x = true := by
  simp [ck31CompleteBasis, ck31CompMem, Bool.or_eq_true, or_assoc]

private lemma mem_ck31IncompleteBasis_iff {j : Fin 20} {x : Fin 31} :
    x ∈ ck31IncompleteBasis j ↔ ck31IncMem j x = true := by
  simp [ck31IncompleteBasis, ck31IncMem, Bool.or_eq_true]

private lemma mem_ck31AllBasis_iff {b : Fin 37} {x : Fin 31} :
    x ∈ ck31AllBasis b ↔ ck31AllMem b x = true := by
  dsimp [ck31AllBasis, ck31AllMem]
  split_ifs
  · exact mem_ck31CompleteBasis_iff
  · exact mem_ck31IncompleteBasis_iff

/-- Orthogonality graph `G_31` on the 31 Conway–Kochen vectors.
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:849,871-896`. -/
@[expose]
def ck31OrthogGraph : SimpleGraph (Fin 31) where
  Adj u v := u ≠ v ∧ dotProduct (ck31Vec u) (ck31Vec v) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dotProduct_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Hypergraph on `Fin 31` whose edges are the 17 complete bases `c17` and 20 incomplete
pairs `i20`. -/
@[expose]
def ck31Hypergraph : Hypergraph (Fin 31) where
  vertexSet := Set.univ
  edgeSet := Set.range (fun b : Fin 37 ↦ (ck31AllBasis b : Set (Fin 31)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Every CK31 vector is nonzero. -/
theorem ck31_vec_nonzero :
    ∀ u : Fin 31, 0 < dotProduct (ck31Vec u) (ck31Vec u) := by
  decide

/-- Distinct CK31 vectors are pairwise non-collinear (`u × v ≠ 0`). -/
theorem ck31_noncollinear :
    ∀ u v : Fin 31, u ≠ v →
      (ck31Vec u 1 * ck31Vec v 2 - ck31Vec u 2 * ck31Vec v 1 ≠ 0 ∨
       ck31Vec u 2 * ck31Vec v 0 - ck31Vec u 0 * ck31Vec v 2 ≠ 0 ∨
       ck31Vec u 0 * ck31Vec v 1 - ck31Vec u 1 * ck31Vec v 0 ≠ 0) := by
  decide

private lemma ck31_compTriple_distinct_orthog :
    ∀ i : Fin 17,
      let t := ck31CompTriple i
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      dotProduct (ck31Vec t.1) (ck31Vec t.2.1) = 0 ∧
      dotProduct (ck31Vec t.1) (ck31Vec t.2.2) = 0 ∧
      dotProduct (ck31Vec t.2.1) (ck31Vec t.2.2) = 0 := by
  decide

private lemma ck31_incPair_distinct_orthog :
    ∀ j : Fin 20,
      let p := ck31IncPair j
      p.1 ≠ p.2 ∧ dotProduct (ck31Vec p.1) (ck31Vec p.2) = 0 := by
  decide

private def ck31PairWitness (u v : Fin 31) : Fin 37 :=
  match min u.1 v.1 * 31 + max u.1 v.1 with
  | 11  => 0  | 13  => 17 | 20  => 18 | 29  => 0  | 46  => 1  | 50  => 19
  | 51  => 1  | 74  => 20 | 75  => 2  | 84  => 2  | 110 => 21 | 113 => 22
  | 119 => 3  | 121 => 3  | 138 => 4  | 139 => 5  | 145 => 4  | 146 => 5
  | 150 => 6  | 153 => 6  | 168 => 23 | 179 => 24 | 181 => 7  | 185 => 7
  | 202 => 25 | 203 => 8  | 208 => 8  | 232 => 9  | 240 => 26 | 241 => 9
  | 265 => 27 | 272 => 28 | 275 => 10 | 277 => 10 | 297 => 11 | 301 => 11
  | 302 => 12 | 306 => 29 | 307 => 12 | 322 => 13 | 325 => 14 | 335 => 14
  | 337 => 13 | 340 => 30 | 357 => 15 | 359 => 31 | 366 => 15 | 370 => 0
  | 393 => 32 | 399 => 13 | 425 => 2  | 453 => 33 | 455 => 4  | 457 => 34
  | 485 => 1  | 487 => 5  | 489 => 9  | 490 => 14 | 517 => 35 | 521 => 15
  | 549 => 8  | 577 => 16 | 580 => 11 | 588 => 16 | 619 => 16 | 741 => 12
  | 803 => 36 | 834 => 3  | 835 => 6  | 836 => 7  | 866 => 10 | _   => 0

private lemma ck31_orthog_lookup_sound :
    ∀ u v : Fin 31, u ≠ v → dotProduct (ck31Vec u) (ck31Vec v) = 0 →
      ck31AllMem (ck31PairWitness u v) u && ck31AllMem (ck31PairWitness u v) v = true := by
  decide

/-- Exact orthogonality correspondence in `CK31` (`71` orthogonal pairs = union of `c17` and
`i20`, `0` extra orthogonalities).
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:871-913`. -/
theorem ck31_orthog_iff (u v : Fin 31) :
    ck31OrthogGraph.Adj u v ↔
      u ≠ v ∧ (∃ b : Fin 37, u ∈ ck31AllBasis b ∧ v ∈ ck31AllBasis b) := by
  constructor
  · rintro ⟨hne, hdot⟩
    refine ⟨hne, ck31PairWitness u v, ?_⟩
    have hmem := Bool.and_eq_true_iff.mp (ck31_orthog_lookup_sound u v hne hdot)
    exact ⟨mem_ck31AllBasis_iff.mpr hmem.1, mem_ck31AllBasis_iff.mpr hmem.2⟩
  · rintro ⟨hne, b, hu, hv⟩
    refine ⟨hne, ?_⟩
    rw [mem_ck31AllBasis_iff] at hu hv
    dsimp [ck31AllMem] at hu hv
    split_ifs at hu hv with hb
    · have h := ck31_compTriple_distinct_orthog ⟨b.1, hb⟩
      simp only [ck31CompMem, Bool.or_eq_true, beq_iff_eq, or_assoc] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact h.2.2.2.1 | exact h.2.2.2.2.1 |
          exact h.2.2.2.2.2 | (rw [dotProduct_comm]; exact h.2.2.2.1) |
          (rw [dotProduct_comm]; exact h.2.2.2.2.1) | (rw [dotProduct_comm]; exact h.2.2.2.2.2)
    · have h := ck31_incPair_distinct_orthog ⟨b.1 - 17, by omega⟩
      dsimp only [ck31IncMem] at hu hv
      simp only [Bool.or_eq_true, beq_iff_eq] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact h.2
      · rw [dotProduct_comm]; exact h.2
      · exact absurd rfl hne

/-- Total number of orthogonal ray pairs in `CK31` is `71`. -/
theorem ck31_71_orthog_pairs :
    (Finset.univ.filter fun p : Fin 31 × Fin 31 ↦
      p.1 < p.2 ∧ dotProduct (ck31Vec p.1) (ck31Vec p.2) = 0).card = 71 := by
  decide

private lemma ck31Scale_mul_norm :
    ∀ x : Fin 31,
      (480 / dotProduct (ck31Vec x) (ck31Vec x)) * dotProduct (ck31Vec x) (ck31Vec x) = 480 := by
  decide

private lemma ck31CompProjSum_int :
    ∀ i : Fin 17, ∀ a b : Fin 3,
      (let t := ck31CompTriple i
       (480 / dotProduct (ck31Vec t.1) (ck31Vec t.1)) * ck31Vec t.1 a * ck31Vec t.1 b +
       (480 / dotProduct (ck31Vec t.2.1) (ck31Vec t.2.1)) * ck31Vec t.2.1 a * ck31Vec t.2.1 b +
       (480 / dotProduct (ck31Vec t.2.2) (ck31Vec t.2.2)) * ck31Vec t.2.2 a * ck31Vec t.2.2 b) =
        if a = b then 480 else 0 := by
  decide

/-- Rational rank-1 projector `|v_x⟩⟨v_x| / ‖v_x‖^2` on `ℂ^3` for each CK31 ray `x`. -/
@[expose]
noncomputable def ck31Proj (x : Fin 31) : Matrix (Fin 3) (Fin 3) ℂ :=
  rayProj (ck31Vec x)

theorem ck31Proj_posSemidef (x : Fin 31) : (ck31Proj x).PosSemidef :=
  rayProj_posSemidef (ck31_vec_nonzero x)

theorem ck31Proj_mul_self (x : Fin 31) : ck31Proj x * ck31Proj x = ck31Proj x :=
  rayProj_mul_self (ck31_vec_nonzero x)

theorem ck31Proj_mul_eq_zero_of_orthog {x x' : Fin 31}
    (hdot : dotProduct (ck31Vec x) (ck31Vec x') = 0) :
    ck31Proj x * ck31Proj x' = 0 :=
  rayProj_mul_eq_zero hdot

/-- Every complete 3-vector basis in `CK31` sums to `1` in `ℂ^3`. -/
theorem sum_ck31Proj_completeBasis (i : Fin 17) :
    ∑ x ∈ ck31CompleteBasis i, ck31Proj x = 1 := by
  have hd := ck31_compTriple_distinct_orthog i
  dsimp only [ck31CompleteBasis]
  rw [Finset.sum_insert (by simp [hd.1, hd.2.1]),
    Finset.sum_insert (by simp [hd.2.2.1]), Finset.sum_singleton, ← add_assoc]
  exact sum3_rayProj_eq_one (ck31_vec_nonzero _) (ck31_vec_nonzero _) (ck31_vec_nonzero _)
    (ck31Scale_mul_norm _) (ck31Scale_mul_norm _) (ck31Scale_mul_norm _)
    (fun a b ↦ ck31CompProjSum_int i a b)

private abbrev TriSum (a b c : Bool) : Prop :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) = 1

private lemma triF {a b c : Bool} (h : TriSum a b c) (ha : a = true) : b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> simp_all [TriSum]
private lemma triM {a b c : Bool} (h : TriSum a b c) (hb : b = true) : a = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> simp_all [TriSum]
private lemma triL {a b c : Bool} (h : TriSum a b c) (hc : c = true) : a = false ∧ b = false := by
  cases a <;> cases b <;> cases c <;> simp_all [TriSum]
private lemma tri1F {a b c : Bool} (h : TriSum a b c) (hb : b = false) (hc : c = false) :
    a = true := by cases a <;> cases b <;> cases c <;> simp_all [TriSum]
private lemma tri1M {a b c : Bool} (h : TriSum a b c) (ha : a = false) (hc : c = false) :
    b = true := by cases a <;> cases b <;> cases c <;> simp_all [TriSum]
private lemma tri1L {a b c : Bool} (h : TriSum a b c) (ha : a = false) (hb : b = false) :
    c = true := by cases a <;> cases b <;> cases c <;> simp_all [TriSum]
private lemma tri000 {a b c : Bool} (h : TriSum a b c) (ha : a = false) (hb : b = false)
    (hc : c = false) : False := by cases a <;> cases b <;> cases c <;> simp_all [TriSum]
private lemma pair0R {a b : Bool} (h : ¬(a = true ∧ b = true)) (ha : a = true) :
    b = false := by cases b <;> simp_all
private lemma pair0L {a b : Bool} (h : ¬(a = true ∧ b = true)) (hb : b = true) :
    a = false := by cases a <;> simp_all

/-- Depth-3, 7-leaf KS-uncolourability proof under true `ℝ^3` KS rules (`c17 == 1`, `i20 ≤ 1`).
Shared by both `ck31_ksUncolourable` and `ck55_ksUncolourable`.
Paper correspondence: Appendix F.1–F.2, `ctxvsccarxivv6.tex:849-850`. -/
private theorem ck31_trueKS_impossible (f : Fin 31 → Bool)
    (hc : ∀ i : Fin 17,
      let t := ck31CompTriple i
      (if f t.1 then 1 else 0) + (if f t.2.1 then 1 else 0) + (if f t.2.2 then 1 else 0) = 1)
    (hi : ∀ j : Fin 20,
      let p := ck31IncPair j
      ¬(f p.1 = true ∧ f p.2 = true)) : False := by
  cases h15 : f 15
  · cases h9 : f 9
    · cases h4 : f 4
      · have h22 := tri1L (hc 5) h4 h15
        have ⟨h6, h17⟩ := triL (hc 8) h22
        have h18 := (triL (hc 11) h22).2; have ⟨h2, h13⟩ := triL (hc 2) h22
        cases h10 : f 10
        · have h25 := tri1L (hc 14) h10 h15; have ⟨h11, h16⟩ := triL (hc 15) h25
          have h28 := pair0R (hi 19) h25; have h23 := tri1M (hc 12) h9 h28
          have h7 := pair0L (hi 9) h23; have h14 := pair0L (hi 17) h23
          have h21 := tri1L (hc 4) h4 h14; have h24 := tri1L (hc 9) h7 h15
          have h5 := pair0L (hi 7) h24; have h8 := pair0L (hi 11) h24
          have h12 := pair0L (hi 15) h21; have h27 := tri1L (hc 13) h10 h12
          have h29 := (triM (hc 10) h27).2; have h0 := tri1F (hc 0) h11 h29
          have h26 := tri1M (hc 6) h4 h29; have h30 := (triM (hc 7) h26).2
          have h19 := tri1M (hc 16) h18 h30; have h20 := pair0R (hi 1) h0
          have h1 := pair0L (hi 2) h19; exact tri000 (hc 1) h1 h15 h20
        · have ⟨h12, h27⟩ := triF (hc 13) h10; have h25 := (triF (hc 14) h10).2
          have h30 := pair0R (hi 13) h10; have h19 := tri1M (hc 16) h18 h30
          have h1 := pair0L (hi 2) h19; have h14 := pair0L (hi 16) h19
          have h20 := tri1L (hc 1) h1 h15; have h21 := tri1L (hc 4) h4 h14
          have h0 := pair0L (hi 1) h20; have h3 := pair0L (hi 5) h20
          have h16 := pair0L (hi 18) h21; have h11 := tri1F (hc 15) h16 h25
          have h29 := (triM (hc 0) h11).2; have h26 := tri1M (hc 6) h4 h29
          have h5 := (triM (hc 7) h26).1; have h8 := tri1F (hc 10) h27 h29
          have h24 := pair0R (hi 11) h8; have h28 := (triM (hc 3) h26).2
          have h7 := tri1F (hc 9) h15 h24; have h23 := tri1M (hc 12) h9 h28
          exact hi 9 ⟨h7, h23⟩
      · have ⟨h14, h21⟩ := triF (hc 4) h4; have h22 := (triF (hc 5) h4).2
        have ⟨h26, h29⟩ := triF (hc 6) h4; have h18 := tri1M (hc 11) h9 h22
        have ⟨h19, h30⟩ := triF (hc 16) h18; have h11 := pair0L (hi 14) h18
        have h0 := tri1F (hc 0) h11 h29; have h5 := tri1F (hc 7) h26 h30
        have h13 := pair0R (hi 0) h0; have h20 := pair0R (hi 1) h0
        have h24 := pair0R (hi 7) h5; have h1 := tri1F (hc 1) h15 h20
        have h2 := tri1F (hc 2) h13 h22; have h7 := tri1F (hc 9) h15 h24
        have h12 := pair0R (hi 3) h2; have h23 := pair0R (hi 9) h7
        have h28 := tri1L (hc 12) h9 h23; have h25 := pair0L (hi 19) h28
        have h3 := (triL (hc 3) h28).1; have h10 := tri1F (hc 14) h15 h25
        have h16 := tri1M (hc 15) h11 h25; have h6 := pair0L (hi 8) h16
        have h17 := tri1M (hc 8) h6 h22; have h27 := (triF (hc 13) h10).2
        have h8 := pair0L (hi 10) h17; exact tri000 (hc 10) h8 h27 h29
    · have ⟨h18, h22⟩ := triF (hc 11) h9; have ⟨h23, h28⟩ := triF (hc 12) h9
      have h27 := pair0R (hi 12) h9; have h4 := tri1F (hc 5) h15 h22
      have ⟨h26, h29⟩ := triF (hc 6) h4; have h8 := tri1F (hc 10) h27 h29
      have h17 := pair0R (hi 10) h8; have h24 := pair0R (hi 11) h8
      have h3 := tri1F (hc 3) h26 h28; have ⟨h14, h21⟩ := triF (hc 4) h4
      have h6 := tri1F (hc 8) h17 h22; have h7 := tri1F (hc 9) h15 h24
      have h20 := pair0R (hi 5) h3; have h16 := pair0R (hi 8) h6
      have h1 := tri1F (hc 1) h15 h20; have h19 := pair0R (hi 2) h1
      have h30 := tri1L (hc 16) h18 h19; have h10 := pair0L (hi 13) h30
      have h5 := (triL (hc 7) h30).1; have h12 := tri1M (hc 13) h10 h27
      have h25 := tri1L (hc 14) h10 h15; have h11 := (triL (hc 15) h25).1
      have h2 := pair0L (hi 3) h12; have h0 := tri1F (hc 0) h11 h29
      have h13 := tri1M (hc 2) h2 h22; exact hi 0 ⟨h0, h13⟩
  · have ⟨h1, h20⟩ := triM (hc 1) h15; have ⟨h4, h22⟩ := triM (hc 5) h15
    have ⟨h7, h24⟩ := triM (hc 9) h15; have ⟨h10, h25⟩ := triM (hc 14) h15
    cases h9 : f 9
    · have h18 := tri1M (hc 11) h9 h22; have ⟨h19, h30⟩ := triF (hc 16) h18
      have h11 := pair0L (hi 14) h18; have h16 := tri1M (hc 15) h11 h25
      have h6 := pair0L (hi 8) h16; have h21 := pair0R (hi 18) h16
      have h14 := tri1M (hc 4) h4 h21; have h17 := tri1M (hc 8) h6 h22
      have h3 := pair0L (hi 4) h17; have h8 := pair0L (hi 10) h17
      have h23 := pair0R (hi 17) h14; have h28 := tri1L (hc 12) h9 h23
      have h26 := (triL (hc 3) h28).2; have h29 := tri1L (hc 6) h4 h26
      have h5 := tri1F (hc 7) h26 h30; have h27 := (triL (hc 10) h29).2
      have h12 := tri1M (hc 13) h10 h27; have h2 := pair0L (hi 3) h12
      have h13 := pair0R (hi 6) h5; have h0 := (triL (hc 0) h29).1
      exact tri000 (hc 2) h2 h13 h22
    · have h18 := (triF (hc 11) h9).1; have ⟨h23, h28⟩ := triF (hc 12) h9
      have h27 := pair0R (hi 12) h9; have h12 := tri1M (hc 13) h10 h27
      have h2 := pair0L (hi 3) h12; have h21 := pair0R (hi 15) h12
      have h13 := tri1M (hc 2) h2 h22; have h14 := tri1M (hc 4) h4 h21
      have h0 := pair0L (hi 0) h13; have h5 := pair0L (hi 6) h13
      have h19 := pair0R (hi 16) h14; have h30 := tri1L (hc 16) h18 h19
      have h26 := (triL (hc 7) h30).2; have h3 := tri1F (hc 3) h26 h28
      have h29 := tri1L (hc 6) h4 h26; have h8 := (triL (hc 10) h29).1
      have h17 := pair0R (hi 4) h3; have h11 := (triL (hc 0) h29).2
      have h6 := tri1F (hc 8) h17 h22; have h16 := tri1M (hc 15) h11 h25
      exact hi 8 ⟨h6, h16⟩

/-- Conway–Kochen 31-vector set is KS-uncolourable under true `ℝ^3` rules (`c17 == 1`, `i20 ≤ 1`).
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:849`. -/
theorem ck31_ksUncolourable :
    ¬ ∃ f : Fin 31 → Bool,
      (∀ i : Fin 17,
        (∑ x ∈ ck31CompleteBasis i, if f x then (1 : ℕ) else 0) = 1) ∧
      (∀ j : Fin 20,
        (∑ x ∈ ck31IncompleteBasis j, if f x then (1 : ℕ) else 0) ≤ 1) := by
  rintro ⟨f, hc, hi⟩
  refine ck31_trueKS_impossible f (fun i ↦ ?_) (fun j ↦ ?_)
  · have h := hc i; have hd := ck31_compTriple_distinct_orthog i
    dsimp only [ck31CompleteBasis] at h
    rw [Finset.sum_insert (by simp [hd.1, hd.2.1]), Finset.sum_insert (by simp [hd.2.2.1]),
      Finset.sum_singleton] at h
    omega
  · dsimp only; have h := hi j; have hd := ck31_incPair_distinct_orthog j
    dsimp only [ck31IncompleteBasis] at h; rw [Finset.sum_pair hd.1] at h
    rintro ⟨h1, h2⟩; simp only [h1, h2, ↓reduceIte] at h; omega

private lemma ck31_mis11_indep :
    let I : Finset (Fin 31) := {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19}
    I.card = 11 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dotProduct (ck31Vec x) (ck31Vec y) ≠ 0 := by
  decide

private def ck31CliqueCover (leaf : Fin 4) : List (List (Fin 31)) :=
  match leaf.1 with
  | 0 => [[1, 19], [2, 12], [3, 26], [4, 14, 21], [5, 30], [6, 16], [7, 15, 24], [8, 17],
          [10, 25]]
  | 1 => [[1, 19], [2, 13], [3, 20], [4, 14, 21], [5, 26, 30], [6, 17], [7, 15, 24], [8, 29],
          [10, 12], [11, 16, 25]]
  | 2 => [[0, 11, 29], [1, 20], [2, 13, 22], [3, 26, 28], [4, 14, 21], [5, 24], [6, 16], [7, 23],
          [8, 17], [18, 19]]
  | _ => [[0, 13], [1, 15, 20], [2, 12], [3, 26, 28], [4, 14, 21], [5, 24], [6, 17, 22], [7, 23],
          [8, 27, 29], [11, 16, 25], [18, 19, 30]]

private def ck31LeafSin (leaf : Fin 4) : List (Fin 31) :=
  match leaf.1 with
  | 0 => [9, 0] | 1 => [9] | 2 => [10] | _ => []

private def ck31LeafSout (leaf : Fin 4) : List (Fin 31) :=
  match leaf.1 with
  | 0 => [] | 1 => [0] | 2 => [9] | _ => [9, 10]

private lemma ck31_leaf_valid :
    ∀ leaf : Fin 4,
      (ck31LeafSin leaf).length + (ck31CliqueCover leaf).length = 11 ∧
      (ck31CliqueCover leaf).all (fun c ↦
        c.all fun u ↦ c.all fun v ↦ u == v || dotProduct (ck31Vec u) (ck31Vec v) == 0) = true ∧
      (List.finRange 31).all (fun x ↦
        (ck31LeafSin leaf).contains x || (ck31LeafSout leaf).contains x ||
        (ck31CliqueCover leaf).any (fun c ↦ c.contains x) ||
        (ck31LeafSin leaf).any (fun s ↦
          x != s && dotProduct (ck31Vec x) (ck31Vec s) == 0)) = true := by
  decide

/-- Independence number of the CK31 orthogonality graph is `α(G_31) = 11`.
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:849`. -/
theorem ck31_indepNum_eq_11 : ck31OrthogGraph.indepNum = 11 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := ck31OrthogGraph.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hle := fun leaf hin hout ↦ indepSet_le_of_cover ck31Vec ck31OrthogGraph
      (fun _ _ ↦ Iff.rfl) hS.isIndepSet (ck31LeafSin leaf) (ck31LeafSout leaf)
      (ck31CliqueCover leaf) 11 (ck31_leaf_valid leaf).1 (ck31_leaf_valid leaf).2.1
      (ck31_leaf_valid leaf).2.2 hin hout
    by_cases h9 : (9 : Fin 31) ∈ S
    · by_cases h0 : (0 : Fin 31) ∈ S
      · refine hle 0 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [show ck31LeafSin 0 = [9, 0] from rfl] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [show ck31LeafSout 0 = [] from rfl] at hx; simp at hx
      · refine hle 1 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [show ck31LeafSin 1 = [9] from rfl, List.mem_singleton] at hx; subst hx; exact h9
        · rw [show ck31LeafSout 1 = [0] from rfl, List.mem_singleton] at hx; subst hx; exact h0
    · by_cases h10 : (10 : Fin 31) ∈ S
      · refine hle 2 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [show ck31LeafSin 2 = [10] from rfl, List.mem_singleton] at hx; subst hx; exact h10
        · rw [show ck31LeafSout 2 = [9] from rfl, List.mem_singleton] at hx; subst hx; exact h9
      · refine hle 3 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [show ck31LeafSin 3 = [] from rfl] at hx; simp at hx
        · rw [show ck31LeafSout 3 = [9, 10] from rfl] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
  · let I : Finset (Fin 31) := {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19}
    have his : ck31OrthogGraph.IsIndepSet (I : Set (Fin 31)) := fun x hx y hy hne hadj ↦
      ck31_mis11_indep.2 x hx y hy hne hadj.2
    rw [← ck31_mis11_indep.1]
    exact SimpleGraph.IsIndepSet.card_le_indepNum his

private lemma ck31_disjoint7_witness :
    let W : Finset (Fin 17) := {1, 2, 6, 12, 13, 15, 16}
    W.card = 7 ∧
      ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (ck31CompleteBasis i) (ck31CompleteBasis j) := by
  decide

private lemma ck31_hit7_complete :
    let H : Finset (Fin 31) := {4, 11, 15, 22, 27, 28, 30}
    H.card = 7 ∧ ∀ i : Fin 17, ∃ x ∈ H, x ∈ ck31CompleteBasis i := by
  decide

/-- Maximum number of pairwise disjoint complete 3-vector bases in `c17` of `CK31` is `7`.
Paper correspondence: Section 7.3 & Appendix F.1, `ctxvsccarxivv6.tex:605,849`. -/
theorem ck31_max_disjoint_complete_bases_eq_7 :
    (∃ D : Finset (Fin 17), D.card = 7 ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (ck31CompleteBasis i) (ck31CompleteBasis j)) ∧
    (∀ D : Finset (Fin 17),
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (ck31CompleteBasis i) (ck31CompleteBasis j)) →
      D.card ≤ 7) := by
  refine ⟨⟨{1, 2, 6, 12, 13, 15, 16}, ck31_disjoint7_witness⟩, fun D hdisj ↦ ?_⟩
  let H : Finset (Fin 31) := {4, 11, 15, 22, 27, 28, 30}
  choose f hfH hfb using ck31_hit7_complete.2
  have hinj : Set.InjOn f (D : Set (Fin 17)) := fun i hi j hj heq ↦ by_contra fun hne ↦
    (Finset.disjoint_left.mp (hdisj i hi j hj hne) (hfb i)) (heq ▸ hfb j)
  calc D.card = (D.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ H.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hfH i)
    _ = 7 := ck31_hit7_complete.1

private def ck31Weight31 (x : Fin 31) : ℕ :=
  match x.1 with
  | 0  => 1 | 3  => 1 | 4  => 3 | 5  => 1 | 8  => 1 | 9  => 1 | 10 => 1 | 11 => 2
  | 12 => 3 | 13 => 2 | 15 => 1 | 16 => 3 | 17 => 2 | 18 => 1 | 19 => 3 | 20 => 2
  | 22 => 1 | 23 => 3 | 24 => 2 | 25 => 1 | 27 => 2 | 28 => 2 | 30 => 2 | _  => 0

private lemma ck31Weight31_cert :
    (∑ x : Fin 31, ck31Weight31 x) = 41 ∧
    (∀ b : Fin 37, 3 ≤ ∑ x ∈ ck31AllBasis b, ck31Weight31 x) := by
  decide

/-- Analysis of CK31 disjoint basis sets among `c17 ∪ i20`:
(1) No pairwise disjoint collection from `c17 ∪ i20` has size `≥ 14` (`max = 13`);
(2) Any disjoint collection `D ⊆ c17 ∪ i20` of size `≥ 12` (hence `12` or `13`) MUST contain
    incomplete 2-vector bases (since `c17` admits at most `7` disjoint complete bases).
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:849`. -/
theorem ck31_erratum_L824_analysis :
    (∀ D : Finset (Fin 37),
      (∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint (ck31AllBasis a) (ck31AllBasis b)) →
      D.card ≤ 13) ∧
    (∀ D : Finset (Fin 37),
      (∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint (ck31AllBasis a) (ck31AllBasis b)) →
      12 ≤ D.card → ∃ b ∈ D, 17 ≤ b.1) := by
  constructor
  · intro D hdisj
    have hsum_le : 3 * D.card ≤ ∑ b ∈ D, ∑ x ∈ ck31AllBasis b, ck31Weight31 x := by
      calc 3 * D.card = ∑ _b ∈ D, 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun b _ ↦ ck31Weight31_cert.2 b
    have hbi_le :
        ∑ b ∈ D, ∑ x ∈ ck31AllBasis b, ck31Weight31 x ≤ ∑ x : Fin 31, ck31Weight31 x := by
      rw [← Finset.sum_biUnion (fun a ha b hb hne ↦ hdisj a ha b hb hne)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    have h41 : 3 * D.card ≤ 41 := hsum_le.trans (hbi_le.trans_eq ck31Weight31_cert.1)
    omega
  · intro D hdisj h12
    by_contra! hall
    let D17 : Finset (Fin 17) := Finset.univ.filter fun i ↦ (⟨i.1, by omega⟩ : Fin 37) ∈ D
    have hD17_disj : ∀ i ∈ D17, ∀ j ∈ D17, i ≠ j →
        Disjoint (ck31CompleteBasis i) (ck31CompleteBasis j) := fun i hi j hj hne ↦ by
      have hij : (⟨i.1, by omega⟩ : Fin 37) ≠ ⟨j.1, by omega⟩ :=
        fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h))
      simpa [ck31AllBasis, i.isLt, j.isLt] using
        hdisj _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2 hij
    have hle7 := ck31_max_disjoint_complete_bases_eq_7.2 D17 hD17_disj
    have hD_sub : D ⊆ D17.image (fun i : Fin 17 ↦ (⟨i.1, by omega⟩ : Fin 37)) := fun b hb ↦
      Finset.mem_image.mpr ⟨⟨b.1, hall b hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩, by ext; rfl⟩
    have hcard : D.card ≤ D17.card :=
      (Finset.card_le_card hD_sub).trans Finset.card_image_le
    omega

private lemma ck31_sample_witness :
    let D12 : Finset (Fin 37) := {0, 1, 2, 3, 24, 25, 26, 27, 29, 30, 32, 33}
    let C12 : Finset (Fin 31) := {0, 1, 2, 3, 5, 6, 7, 8, 9, 10}
    let D13 : Finset (Fin 37) := {6, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 36}
    let C13 : Finset (Fin 31) := {0, 1, 2, 3, 4, 5, 6, 18, 23, 25, 27}
    (D12.card = 12 ∧
      (∀ a ∈ D12, ∀ b ∈ D12, a ≠ b → Disjoint (ck31AllBasis a) (ck31AllBasis b)) ∧
      (∀ i : Fin 17, ck31CompleteBasis i ⊆ D12.biUnion ck31AllBasis →
        (ck31CompleteBasis i ∩ C12).card = 1) ∧
      (∀ j : Fin 20, ck31IncompleteBasis j ⊆ D12.biUnion ck31AllBasis →
        (ck31IncompleteBasis j ∩ C12).card ≤ 1)) ∧
    (D13.card = 13 ∧
      (∀ a ∈ D13, ∀ b ∈ D13, a ≠ b → Disjoint (ck31AllBasis a) (ck31AllBasis b)) ∧
      (∀ i : Fin 17, ck31CompleteBasis i ⊆ D13.biUnion ck31AllBasis →
        (ck31CompleteBasis i ∩ C13).card = 1) ∧
      (∀ j : Fin 20, ck31IncompleteBasis j ⊆ D13.biUnion ck31AllBasis →
        (ck31IncompleteBasis j ∩ C13).card ≤ 1)) := by
  decide

/-- Explicit sample size-12 and size-13 disjoint collections in `CK31` (`c17 ∪ i20`) whose
induced subhypergraphs on `U = ⋃ D` are KS-colourable under `c17 == 1, i20 ≤ 1`.
Paper correspondence: Appendix F.1, `ctxvsccarxivv6.tex:849`. -/
theorem ck31_sample12_13_ksColourable :
    (∃ D12 : Finset (Fin 37), D12.card = 12 ∧
      (∀ a ∈ D12, ∀ b ∈ D12, a ≠ b → Disjoint (ck31AllBasis a) (ck31AllBasis b)) ∧
      ∃ C : Finset (Fin 31),
        (∀ i : Fin 17, ck31CompleteBasis i ⊆ D12.biUnion ck31AllBasis →
          (ck31CompleteBasis i ∩ C).card = 1) ∧
        (∀ j : Fin 20, ck31IncompleteBasis j ⊆ D12.biUnion ck31AllBasis →
          (ck31IncompleteBasis j ∩ C).card ≤ 1)) ∧
    (∃ D13 : Finset (Fin 37), D13.card = 13 ∧
      (∀ a ∈ D13, ∀ b ∈ D13, a ≠ b → Disjoint (ck31AllBasis a) (ck31AllBasis b)) ∧
      ∃ C : Finset (Fin 31),
        (∀ i : Fin 17, ck31CompleteBasis i ⊆ D13.biUnion ck31AllBasis →
          (ck31CompleteBasis i ∩ C).card = 1) ∧
        (∀ j : Fin 20, ck31IncompleteBasis j ⊆ D13.biUnion ck31AllBasis →
          (ck31IncompleteBasis j ∩ C).card ≤ 1)) :=
  ⟨⟨_, ck31_sample_witness.1.1, ck31_sample_witness.1.2.1, _, ck31_sample_witness.1.2.2⟩,
    ⟨_, ck31_sample_witness.2.1, ck31_sample_witness.2.2.1, _, ck31_sample_witness.2.2.2⟩⟩

end ConwayKochen31

section ConwayKochen55

/-- The 55 integer vectors of the completed Conway–Kochen KS set in `ℤ^3` (`0`-indexed `0..54`):
`0..30` = `CK31`, `31..50` = the `20` completing vectors, `51..54` = the final `4` vectors.
Paper correspondence: Appendix F.2, Eqs. (93), (96), `ctxvsccarxivv6.tex:918-926,942-945`. -/
@[expose]
def ck55Vec (x : Fin 55) : Fin 3 → ℤ :=
  if h : x.1 < 31 then ck31Vec ⟨x.1, h⟩
  else match x.1 with
  | 31 => ![4, -4, -8]   | 32 => ![-5, -1, 2]   | 33 => ![-4, -4, 8]   | 34 => ![-1, -2, -5]
  | 35 => ![5, 2, -1]    | 36 => ![-1, -5, -2]  | 37 => ![1, -5, 2]    | 38 => ![-1, -2, 5]
  | 39 => ![-8, -4, -4]  | 40 => ![5, -1, -2]   | 41 => ![-5, 2, -1]   | 42 => ![2, 5, -1]
  | 43 => ![-2, 1, -5]   | 44 => ![1, -2, -5]   | 45 => ![-2, -1, -5]  | 46 => ![-5, -2, -1]
  | 47 => ![-5, 2, 1]    | 48 => ![8, -4, 4]    | 49 => ![-1, 2, -5]   | 50 => ![-2, 5, 1]
  | 51 => ![20, 4, 8]    | 52 => ![-20, 4, -8]  | 53 => ![8, 4, -20]   | _  => ![8, -4, -20]

private def ck55BasisTriple (b : Fin 41) : Fin 55 × Fin 55 × Fin 55 :=
  if h : b.1 < 17 then
    let t := ck31CompTriple ⟨b.1, h⟩
    (⟨t.1.1, by omega⟩, ⟨t.2.1.1, by omega⟩, ⟨t.2.2.1, by omega⟩)
  else match b.1 with
  | 17 => (0, 13, 46)  | 18 => (0, 20, 49)  | 19 => (1, 19, 45)  | 20 => (2, 12, 32)
  | 21 => (3, 17, 35)  | 22 => (3, 20, 44)  | 23 => (5, 13, 47)  | 24 => (5, 24, 38)
  | 25 => (6, 16, 40)  | 26 => (7, 23, 43)  | 27 => (8, 17, 41)  | 28 => (8, 24, 34)
  | 29 => (9, 27, 39)  | 30 => (10, 30, 31) | 31 => (11, 18, 48) | 32 => (12, 21, 36)
  | 33 => (14, 19, 50) | 34 => (14, 23, 42) | 35 => (16, 21, 37) | 36 => (25, 28, 33)
  | 37 => (1, 39, 53)  | 38 => (2, 33, 52)  | 39 => (6, 31, 51)  | _  => (7, 48, 54)

/-- The 41 complete 3-vector orthogonal bases of the completed `CK55` set (`17` original +
`20` `nc20` + `4` `c4`; note `ctxvsccarxivv6.tex:928` has a minor typo writing "17" before
listing all 20 `nc20` bases, matching line 937's "37 complete bases").
Paper correspondence: Appendix F.2, Eqs. (94), (97),
`ctxvsccarxivv6.tex:899-905,928-935,946-949`. -/
def ck55Basis (b : Fin 41) : Finset (Fin 55) :=
  let t := ck55BasisTriple b
  {t.1, t.2.1, t.2.2}

private def ck55BasisMem (b : Fin 41) (x : Fin 55) : Bool :=
  let t := ck55BasisTriple b
  x == t.1 || x == t.2.1 || x == t.2.2

private lemma mem_ck55Basis_iff {b : Fin 41} {x : Fin 55} :
    x ∈ ck55Basis b ↔ ck55BasisMem b x = true := by
  simp [ck55Basis, ck55BasisMem, Bool.or_eq_true, or_assoc]

/-- Orthogonality graph `G_55` on the 55 completed Conway–Kochen vectors.
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:849-850`. -/
@[expose]
def ck55OrthogGraph : SimpleGraph (Fin 55) where
  Adj u v := u ≠ v ∧ dotProduct (ck55Vec u) (ck55Vec v) = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dotProduct_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Hypergraph `H_55` on `Fin 55` with the 41 complete 3-vector orthogonal bases as hyperedges.
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:849-850`. -/
@[expose]
def ck55Hypergraph : Hypergraph (Fin 55) where
  vertexSet := Set.univ
  edgeSet := Set.range (fun b : Fin 41 ↦ (ck55Basis b : Set (Fin 55)))
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Every CK55 vector is nonzero. -/
theorem ck55_vec_nonzero :
    ∀ u : Fin 55, 0 < dotProduct (ck55Vec u) (ck55Vec u) := by
  decide

/-- Distinct CK55 vectors are pairwise non-collinear (`u × v ≠ 0`). -/
theorem ck55_noncollinear :
    ∀ u v : Fin 55, u ≠ v →
      (ck55Vec u 1 * ck55Vec v 2 - ck55Vec u 2 * ck55Vec v 1 ≠ 0 ∨
       ck55Vec u 2 * ck55Vec v 0 - ck55Vec u 0 * ck55Vec v 2 ≠ 0 ∨
       ck55Vec u 0 * ck55Vec v 1 - ck55Vec u 1 * ck55Vec v 0 ≠ 0) := by
  decide

private lemma ck55_basisTriple_distinct_orthog :
    ∀ b : Fin 41,
      let t := ck55BasisTriple b
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      dotProduct (ck55Vec t.1) (ck55Vec t.2.1) = 0 ∧
      dotProduct (ck55Vec t.1) (ck55Vec t.2.2) = 0 ∧
      dotProduct (ck55Vec t.2.1) (ck55Vec t.2.2) = 0 := by
  decide

private def ck55PairWitness (u v : Fin 55) : Fin 41 :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if h : a < 31 ∧ b < 31 then
    let w := ck31PairWitness ⟨a, h.1⟩ ⟨b, h.2⟩
    ⟨w.1, by omega⟩
  else match a * 55 + b with
  | 46   => 17 | 761  => 17 | 49   => 18 | 1149 => 18 | 100  => 19 | 1090 => 19
  | 142  => 20 | 692  => 20 | 200  => 21 | 970  => 21 | 209  => 22 | 1144 => 22
  | 322  => 23 | 762  => 23 | 313  => 24 | 1358 => 24 | 370  => 25 | 920  => 25
  | 428  => 26 | 1308 => 26 | 481  => 27 | 976  => 27 | 474  => 28 | 1354 => 28
  | 534  => 29 | 1524 => 29 | 581  => 30 | 1681 => 30 | 653  => 31 | 1038 => 31
  | 696  => 32 | 1191 => 32 | 820  => 33 | 1095 => 33 | 812  => 34 | 1307 => 34
  | 917  => 35 | 1192 => 35 | 1408 => 36 | 1573 => 36
  | 94   => 37 | 108  => 37 | 2198 => 37
  | 143  => 38 | 162  => 38 | 1867 => 38
  | 361  => 39 | 381  => 39 | 1756 => 39
  | 433  => 40 | 439  => 40 | 2694 => 40
  | _    => 0

private lemma ck55_orthog_lookup_sound :
    ∀ u v : Fin 55, u ≠ v → dotProduct (ck55Vec u) (ck55Vec v) = 0 →
      ck55BasisMem (ck55PairWitness u v) u && ck55BasisMem (ck55PairWitness u v) v = true := by
  decide

/-- Exact orthogonality correspondence in `CK55` (`123` pairs = union of `41` complete bases,
`0` extra orthogonalities).
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:950`. -/
theorem ck55_orthog_iff (u v : Fin 55) :
    ck55OrthogGraph.Adj u v ↔
      u ≠ v ∧ (∃ b : Fin 41, u ∈ ck55Basis b ∧ v ∈ ck55Basis b) := by
  constructor
  · rintro ⟨hne, hdot⟩
    refine ⟨hne, ck55PairWitness u v, ?_⟩
    have hmem := Bool.and_eq_true_iff.mp (ck55_orthog_lookup_sound u v hne hdot)
    exact ⟨mem_ck55Basis_iff.mpr hmem.1, mem_ck55Basis_iff.mpr hmem.2⟩
  · rintro ⟨hne, b, hu, hv⟩
    refine ⟨hne, ?_⟩
    rw [mem_ck55Basis_iff] at hu hv
    have h := ck55_basisTriple_distinct_orthog b
    simp only [ck55BasisMem, Bool.or_eq_true, beq_iff_eq, or_assoc] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact h.2.2.2.1 | exact h.2.2.2.2.1 |
        exact h.2.2.2.2.2 | (rw [dotProduct_comm]; exact h.2.2.2.1) |
        (rw [dotProduct_comm]; exact h.2.2.2.2.1) | (rw [dotProduct_comm]; exact h.2.2.2.2.2)

private lemma ck55_123_orthog_pairs_sum :
    (∑ u : Fin 55, (Finset.univ.filter fun v : Fin 55 ↦
      u < v ∧ dotProduct (ck55Vec u) (ck55Vec v) = 0).card) = 123 := by
  decide

/-- Total number of orthogonal ray pairs in `CK55` is `123` (`41` bases × `3` pairs). -/
theorem ck55_123_orthog_pairs :
    (Finset.univ.filter fun p : Fin 55 × Fin 55 ↦
      p.1 < p.2 ∧ dotProduct (ck55Vec p.1) (ck55Vec p.2) = 0).card = 123 := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simpa only [Finset.card_filter] using ck55_123_orthog_pairs_sum

private lemma ck51_extra_orthog_check :
    ∀ u v : Fin 51, u.1 < v.1 →
      dotProduct (ck55Vec ⟨u.1, by omega⟩) (ck55Vec ⟨v.1, by omega⟩) = 0 →
      (ck55PairWitness ⟨u.1, by omega⟩ ⟨v.1, by omega⟩).1 < 37 ∨
      (u.1 = 1 ∧ v.1 = 39) ∨ (u.1 = 2 ∧ v.1 = 33) ∨
      (u.1 = 6 ∧ v.1 = 31) ∨ (u.1 = 7 ∧ v.1 = 48) := by
  decide

/-- The 4 extra orthogonal pairs in the intermediate 51-ray set outside `c17 ∪ nc20` are
precisely `{(1,39), (2,33), (6,31), (7,48)}` (0-indexed; `(2,40), (3,34), (7,32), (8,49)`
1-indexed).
Paper correspondence: Appendix F.2, Eq. (95), `ctxvsccarxivv6.tex:937-940`. -/
theorem ck51_extra_orthog_eq :
    ∀ u v : Fin 51, u.1 < v.1 →
      dotProduct (ck55Vec ⟨u.1, by omega⟩) (ck55Vec ⟨v.1, by omega⟩) = 0 →
      (∃ b : Fin 37, ⟨u.1, by omega⟩ ∈ ck55Basis ⟨b.1, by omega⟩ ∧
        ⟨v.1, by omega⟩ ∈ ck55Basis ⟨b.1, by omega⟩) ∨
      (u.1 = 1 ∧ v.1 = 39) ∨ (u.1 = 2 ∧ v.1 = 33) ∨
      (u.1 = 6 ∧ v.1 = 31) ∨ (u.1 = 7 ∧ v.1 = 48) := by
  intro u v huv hdot
  have hne : (⟨u.1, by omega⟩ : Fin 55) ≠ ⟨v.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rcases ck51_extra_orthog_check u v huv hdot with hlt | h
  · have hmem := Bool.and_eq_true_iff.mp
      (ck55_orthog_lookup_sound ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ hne hdot)
    exact Or.inl ⟨⟨(ck55PairWitness ⟨u.1, by omega⟩ ⟨v.1, by omega⟩).1, hlt⟩,
      mem_ck55Basis_iff.mpr hmem.1, mem_ck55Basis_iff.mpr hmem.2⟩
  · exact Or.inr h

private lemma ck55Scale_mul_norm :
    ∀ x : Fin 55,
      (480 / dotProduct (ck55Vec x) (ck55Vec x)) * dotProduct (ck55Vec x) (ck55Vec x) = 480 := by
  decide

private lemma ck55BasisProjSum_int :
    ∀ b : Fin 41, ∀ i j : Fin 3,
      (let t := ck55BasisTriple b
       (480 / dotProduct (ck55Vec t.1) (ck55Vec t.1)) * ck55Vec t.1 i * ck55Vec t.1 j +
       (480 / dotProduct (ck55Vec t.2.1) (ck55Vec t.2.1)) * ck55Vec t.2.1 i * ck55Vec t.2.1 j +
       (480 / dotProduct (ck55Vec t.2.2) (ck55Vec t.2.2)) * ck55Vec t.2.2 i * ck55Vec t.2.2 j) =
        if i = j then 480 else 0 := by
  decide

/-- Rational rank-1 projector `|v_x⟩⟨v_x| / ‖v_x‖^2` on `ℂ^3` for each CK55 ray `x`. -/
@[expose]
noncomputable def ck55Proj (x : Fin 55) : Matrix (Fin 3) (Fin 3) ℂ :=
  rayProj (ck55Vec x)

theorem ck55Proj_isHermitian (x : Fin 55) : (ck55Proj x).IsHermitian :=
  rayProj_isHermitian (ck55Vec x)

theorem ck55Proj_posSemidef (x : Fin 55) : (ck55Proj x).PosSemidef :=
  rayProj_posSemidef (ck55_vec_nonzero x)

theorem ck55Proj_mul_self (x : Fin 55) : ck55Proj x * ck55Proj x = ck55Proj x :=
  rayProj_mul_self (ck55_vec_nonzero x)

theorem ck55Proj_mul_eq_zero_of_orthog {x x' : Fin 55}
    (hdot : dotProduct (ck55Vec x) (ck55Vec x') = 0) :
    ck55Proj x * ck55Proj x' = 0 :=
  rayProj_mul_eq_zero hdot

@[simp]
theorem trace_ck55Proj (x : Fin 55) : (ck55Proj x).trace = 1 :=
  trace_rayProj (ck55_vec_nonzero x)

/-- Every complete 3-vector basis in `CK55` sums to `1` in `ℂ^3`. -/
theorem sum_ck55Proj_basis (b : Fin 41) : ∑ x ∈ ck55Basis b, ck55Proj x = 1 := by
  have hd := ck55_basisTriple_distinct_orthog b
  dsimp only [ck55Basis]
  rw [Finset.sum_insert (by simp [hd.1, hd.2.1]),
    Finset.sum_insert (by simp [hd.2.2.1]), Finset.sum_singleton, ← add_assoc]
  exact sum3_rayProj_eq_one (ck55_vec_nonzero _) (ck55_vec_nonzero _) (ck55_vec_nonzero _)
    (ck55Scale_mul_norm _) (ck55Scale_mul_norm _) (ck55Scale_mul_norm _)
    (fun i j ↦ ck55BasisProjSum_int b i j)

/-- Completed `CK55` admits a faithful 3-dimensional KS set realization (`ck55Proj`).
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:950`. -/
theorem ck55_admitsKSSet : AdmitsKSSet ck55Hypergraph (Fin 3) := by
  refine ⟨ck55Proj, fun x ↦ ⟨ck55Proj_posSemidef x, ck55Proj_mul_self x⟩, ?_, ?_⟩
  · rintro x x' hne ⟨_, ⟨b, rfl⟩, hx, hx'⟩
    exact ck55Proj_mul_eq_zero_of_orthog ((ck55_orthog_iff x x').mpr ⟨hne, b, hx, hx'⟩).2
  · rintro _ ⟨b, rfl⟩
    exact ⟨ck55Basis b, rfl, sum_ck55Proj_basis b⟩

private lemma ck55_c17_mem (i : Fin 17) :
    let t := ck31CompTriple i
    ck55Basis ⟨i.1, by omega⟩ =
      {⟨t.1.1, by omega⟩, ⟨t.2.1.1, by omega⟩, ⟨t.2.2.1, by omega⟩} := by
  simp [ck55Basis, ck55BasisTriple, i.isLt]

private lemma ck55_incPair_mem_nc20 :
    ∀ j : Fin 20,
      let p := ck31IncPair j
      (⟨p.1.1, by omega⟩ ∈ ck55Basis ⟨17 + j.1, by omega⟩) ∧
      (⟨p.2.1, by omega⟩ ∈ ck55Basis ⟨17 + j.1, by omega⟩) ∧
      (⟨p.1.1, by omega⟩ : Fin 55) ≠ ⟨p.2.1, by omega⟩ := by
  decide

private lemma tri_bool_sum_eq_one_of_unique {α : Type*} {P : α → Bool} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huniq : ∃! x : α, (x = a ∨ x = b ∨ x = c) ∧ P x = true) :
    (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) = 1 := by
  rcases huniq with ⟨x, ⟨hx, hPx⟩, hxt⟩
  have hfeq : ∀ y, (y = a ∨ y = b ∨ y = c) → P y = true → y = x := fun y hy hPy ↦ hxt y ⟨hy, hPy⟩
  cases ha : P a <;> cases hb : P b <;> cases hc : P c
  · exfalso; rcases hx with rfl | rfl | rfl <;> simp_all
  · rfl
  · rfl
  · exact absurd ((hfeq _ (Or.inr (Or.inl rfl)) hb).trans (hfeq _ (Or.inr (Or.inr rfl)) hc).symm)
      hbc
  · rfl
  · exact absurd ((hfeq _ (Or.inl rfl) ha).trans (hfeq _ (Or.inr (Or.inr rfl)) hc).symm) hac
  · exact absurd ((hfeq _ (Or.inl rfl) ha).trans (hfeq _ (Or.inr (Or.inl rfl)) hb).symm) hab
  · exact absurd ((hfeq _ (Or.inl rfl) ha).trans (hfeq _ (Or.inr (Or.inl rfl)) hb).symm) hab

/-- Completed `CK55` hypergraph is KS-uncolourable (proved via the same 7-leaf tree).
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:849-850`. -/
theorem ck55_ksUncolourable : ¬ IsKSColourable ck55Hypergraph := by
  rintro ⟨f, hf⟩
  let g : Fin 31 → Bool := fun x ↦ f ⟨x.1, by omega⟩
  refine ck31_trueKS_impossible g (fun i ↦ ?_) (fun j ↦ ?_)
  · dsimp only
    have huniq := hf (ck55Basis ⟨i.1, by omega⟩ : Set (Fin 55)) ⟨⟨i.1, by omega⟩, rfl⟩
    have hd := ck31_compTriple_distinct_orthog i
    have h1 : (⟨(ck31CompTriple i).1.1, by omega⟩ : Fin 55) ≠
        ⟨(ck31CompTriple i).2.1.1, by omega⟩ := fun h ↦ hd.1 (Fin.ext (by simpa using h))
    have h2 : (⟨(ck31CompTriple i).1.1, by omega⟩ : Fin 55) ≠
        ⟨(ck31CompTriple i).2.2.1, by omega⟩ := fun h ↦ hd.2.1 (Fin.ext (by simpa using h))
    have h3 : (⟨(ck31CompTriple i).2.1.1, by omega⟩ : Fin 55) ≠
        ⟨(ck31CompTriple i).2.2.1, by omega⟩ := fun h ↦ hd.2.2.1 (Fin.ext (by simpa using h))
    rw [ck55_c17_mem i] at huniq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at huniq
    exact @tri_bool_sum_eq_one_of_unique (Fin 55) f _ _ _ h1 h2 h3 huniq
  · dsimp only
    obtain ⟨x, _, hxt⟩ :=
      hf (ck55Basis ⟨17 + j.1, by omega⟩ : Set (Fin 55)) ⟨⟨17 + j.1, by omega⟩, rfl⟩
    have hm := ck55_incPair_mem_nc20 j
    rintro ⟨h1, h2⟩
    exact hm.2.2 ((hxt _ ⟨hm.1, by simpa [g] using h1⟩).trans
      (hxt _ ⟨hm.2.1, by simpa [g] using h2⟩).symm)

private lemma ck55_mis25_indep :
    let I : Finset (Fin 55) := {11, 15, 27, 28, 30, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43,
      44, 45, 46, 47, 49, 50, 51, 52, 53, 54}
    I.card = 25 ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dotProduct (ck55Vec x) (ck55Vec y) ≠ 0 := by
  decide

private def ck55CliqueCover (leaf : Fin 3) : List (List (Fin 55)) :=
  match leaf.1 with
  | 0 => [[0, 13, 46], [49], [2, 12, 32], [33, 52], [3, 17, 35], [44], [5, 47], [26, 30], [38],
          [6, 16, 40], [31, 51], [8, 41], [27, 29], [34], [9, 23, 28], [11, 18, 48], [21, 36],
          [14, 19, 50], [42], [37], [45], [43], [39, 53], [54]]
  | 1 => [[0, 20, 49], [46], [1, 19, 45], [39, 53], [3, 44], [26, 28], [35], [5, 24, 38], [47],
          [7, 23, 43], [48, 54], [8, 34], [27, 29], [41], [10, 30, 31], [11, 16, 25],
          [12, 21, 36], [32], [14, 50], [42], [37], [40], [51], [33, 52]]
  | _ => [[0, 13, 46], [20, 49], [1, 19, 45], [39, 53], [2, 12, 32], [33, 52], [3, 17, 35],
          [44], [4, 26, 29], [5, 47], [24, 38], [6, 16, 40], [31, 51], [7, 23, 43], [48, 54],
          [8, 41], [34], [9, 28], [10, 27], [11, 25], [21, 36], [14, 50], [42], [37], [18, 30]]

private def ck55LeafSin (leaf : Fin 3) : List (Fin 55) :=
  match leaf.1 with
  | 0 => [15] | 1 => [22] | _ => []

private def ck55LeafSout (leaf : Fin 3) : List (Fin 55) :=
  match leaf.1 with
  | 0 => [] | 1 => [15] | _ => [15, 22]

private lemma ck55_leaf_valid :
    ∀ leaf : Fin 3,
      (ck55LeafSin leaf).length + (ck55CliqueCover leaf).length = 25 ∧
      (ck55CliqueCover leaf).all (fun c ↦
        c.all fun u ↦ c.all fun v ↦ u == v || dotProduct (ck55Vec u) (ck55Vec v) == 0) = true ∧
      (List.finRange 55).all (fun x ↦
        (ck55LeafSin leaf).contains x || (ck55LeafSout leaf).contains x ||
        (ck55CliqueCover leaf).any (fun c ↦ c.contains x) ||
        (ck55LeafSin leaf).any (fun s ↦
          x != s && dotProduct (ck55Vec x) (ck55Vec s) == 0)) = true := by
  decide

/-- Independence number of the completed CK55 orthogonality graph is `α(G_55) = 25`.
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:850`. -/
theorem ck55_indepNum_eq_25 : ck55OrthogGraph.indepNum = 25 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := ck55OrthogGraph.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hle := fun leaf hin hout ↦ indepSet_le_of_cover ck55Vec ck55OrthogGraph
      (fun _ _ ↦ Iff.rfl) hS.isIndepSet (ck55LeafSin leaf) (ck55LeafSout leaf)
      (ck55CliqueCover leaf) 25 (ck55_leaf_valid leaf).1 (ck55_leaf_valid leaf).2.1
      (ck55_leaf_valid leaf).2.2 hin hout
    by_cases h15 : (15 : Fin 55) ∈ S
    · refine hle 0 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [show ck55LeafSin 0 = [15] from rfl, List.mem_singleton] at hx; subst hx; exact h15
      · rw [show ck55LeafSout 0 = [] from rfl] at hx; simp at hx
    · by_cases h22 : (22 : Fin 55) ∈ S
      · refine hle 1 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [show ck55LeafSin 1 = [22] from rfl, List.mem_singleton] at hx; subst hx; exact h22
        · rw [show ck55LeafSout 1 = [15] from rfl, List.mem_singleton] at hx; subst hx; exact h15
      · refine hle 2 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [show ck55LeafSin 2 = [] from rfl] at hx; simp at hx
        · rw [show ck55LeafSout 2 = [15, 22] from rfl] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption
  · let I : Finset (Fin 55) := {11, 15, 27, 28, 30, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43,
      44, 45, 46, 47, 49, 50, 51, 52, 53, 54}
    have his : ck55OrthogGraph.IsIndepSet (I : Set (Fin 55)) := fun x hx y hy hne hadj ↦
      ck55_mis25_indep.2 x hx y hy hne hadj.2
    rw [← ck55_mis25_indep.1]
    exact SimpleGraph.IsIndepSet.card_le_indepNum his

/-- Elementary pigeonhole bound: any pairwise disjoint collection `D` of 3-element subsets of
`Fin 55` satisfies `3 * D.card ≤ 55`, hence `D.card ≤ 18 < 25 = α(G_55)`.
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:850`. -/
theorem ck55_elementary_disjoint_bases_le_18 {ι : Type*} [Fintype ι]
    (bases : ι → Finset (Fin 55))
    (hcard : ∀ m, (bases m).card = 3)
    (hdisj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (bases m₁) (bases m₂)) :
    Fintype.card ι ≤ 18 ∧ Fintype.card ι < ck55OrthogGraph.indepNum := by
  have hsum : 3 * Fintype.card ι ≤ 55 := by
    calc 3 * Fintype.card ι = ∑ _m : ι, 3 := by simp [mul_comm]
      _ = ∑ m : ι, (bases m).card := Finset.sum_congr rfl fun m _ ↦ (hcard m).symm
      _ = (Finset.univ.biUnion bases).card :=
          (Finset.card_biUnion fun a _ b _ hab ↦ hdisj a b hab).symm
      _ ≤ 55 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  exact ⟨by omega, ck55_indepNum_eq_25 ▸ by omega⟩

private lemma ck55_disjoint13_witness :
    let W : Finset (Fin 41) := {0, 3, 5, 13, 16, 23, 27, 34, 35, 37, 38, 39, 40}
    W.card = 13 ∧
      ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Disjoint (ck55Basis a) (ck55Basis b) := by
  decide

private def ck55DualW (leaf : Fin 4) (x : Fin 55) : ℕ :=
  match leaf.1, x.1 with
  | 0, 2  | 0, 6  | 0, 9  | 0, 11 | 0, 12 | 0, 16 | 0, 18 | 0, 21 | 0, 26 | 0, 27
  | 0, 28 | 0, 29 | 0, 30 | 0, 31 | 0, 33 => 1
  | 0, 7  | 0, 13 | 0, 14 | 0, 17 | 0, 24 => 2
  | 1, 0  | 1, 2  | 1, 3  | 1, 5  | 1, 6  | 1, 8  | 1, 10 | 1, 12 | 1, 13 | 1, 16
  | 1, 17 | 1, 20 | 1, 21 | 1, 24 | 1, 25 | 1, 26 | 1, 29 | 1, 31 | 1, 33 => 1
  | 1, 1  | 1, 7  | 1, 14 => 2
  | 2, 2  | 2, 6  | 2, 10 | 2, 12 | 2, 16 | 2, 21 | 2, 25 | 2, 31 | 2, 33 => 1
  | 2, 13 | 2, 17 | 2, 19 | 2, 20 | 2, 23 | 2, 24 | 2, 39 | 2, 48 => 2
  | 3, 1  | 3, 4  | 3, 7  | 3, 10 | 3, 11 | 3, 13 | 3, 14 | 3, 17 | 3, 20 | 3, 22
  | 3, 24 | 3, 25 | 3, 27 | 3, 28 | 3, 30 => 1
  | 3, 2  | 3, 6  | 3, 12 | 3, 15 | 3, 16 | 3, 21 | 3, 31 | 3, 33 => 2
  | 3, 0  | 3, 3  | 3, 5  | 3, 8  | 3, 19 | 3, 23 | 3, 39 | 3, 48 => 3
  | _, _ => 0

private def ck55DualSin (leaf : Fin 4) : List (Fin 41) :=
  match leaf.1 with
  | 0 => [1] | 1 => [11] | 2 => [6] | _ => []

private def ck55DualSout (leaf : Fin 4) : List (Fin 41) :=
  match leaf.1 with
  | 0 => [] | 1 => [1] | 2 => [1, 11] | _ => [1, 11, 6]

private def ck55DualMult (leaf : Fin 4) : ℕ :=
  if leaf.1 = 3 then 4 else 2

private def ck55DualSum (leaf : Fin 4) : ℕ :=
  if leaf.1 = 3 then 55 else 25

private lemma ck55Dual_pos_and_bd :
    ∀ leaf : Fin 4, 0 < ck55DualMult leaf ∧
      (ck55DualSin leaf).length + ck55DualSum leaf / ck55DualMult leaf ≤ 13 := by
  decide

private lemma ck55_dual_leaf_valid :
    ∀ leaf : Fin 4,
      (∑ x : Fin 55, ck55DualW leaf x) = ck55DualSum leaf ∧
      (List.finRange 41).all (fun b ↦
        (ck55DualSin leaf).contains b || (ck55DualSout leaf).contains b ||
        (ck55DualSin leaf).any (fun s ↦
          (List.finRange 55).any fun x ↦ ck55BasisMem b x && ck55BasisMem s x) ||
        decide (ck55DualMult leaf ≤
          let t := ck55BasisTriple b
          ck55DualW leaf t.1 + ck55DualW leaf t.2.1 + ck55DualW leaf t.2.2)) = true := by
  decide

private lemma ck55_disjoint_bases_le_of_leaf {D : Finset (Fin 41)}
    (hdisj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint (ck55Basis a) (ck55Basis b))
    (leaf : Fin 4) (hin : ∀ s ∈ ck55DualSin leaf, s ∈ D)
    (hout : ∀ s ∈ ck55DualSout leaf, s ∉ D) : D.card ≤ 13 := by
  have hv := ck55_dual_leaf_valid leaf
  let R := D \ (ck55DualSin leaf).toFinset
  have hcov : ∀ b ∈ R, ck55DualMult leaf ≤ ∑ x ∈ ck55Basis b, ck55DualW leaf x := by
    intro b hb
    have hbD := (Finset.mem_sdiff.mp hb).1
    have hnsin : b ∉ ck55DualSin leaf := by simpa using (Finset.mem_sdiff.mp hb).2
    have hall := List.all_eq_true.mp hv.2 b (List.mem_finRange b)
    simp only [List.any_eq_true, List.contains_eq_mem, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_finRange, true_and] at hall
    rcases hall with ((hb1 | hb2) | ⟨s, hs, x, hxb, hxs⟩) | hle
    · exact absurd hb1 hnsin
    · exact absurd hbD (hout b hb2)
    · exact absurd (mem_ck55Basis_iff.mpr hxs) (Finset.disjoint_left.mp
        (hdisj b hbD s (hin s hs) fun h ↦ hnsin (h ▸ hs)) (mem_ck55Basis_iff.mpr hxb))
    · have hd := ck55_basisTriple_distinct_orthog b
      dsimp only [ck55Basis]
      rw [Finset.sum_insert (by simp [hd.1, hd.2.1]),
        Finset.sum_insert (by simp [hd.2.2.1]), Finset.sum_singleton, ← add_assoc]
      exact hle
  have hmul : ck55DualMult leaf * R.card ≤ ck55DualSum leaf := by
    calc ck55DualMult leaf * R.card
        = ∑ _b ∈ R, ck55DualMult leaf := by simp [mul_comm]
      _ ≤ ∑ b ∈ R, ∑ x ∈ ck55Basis b, ck55DualW leaf x := Finset.sum_le_sum hcov
      _ = ∑ x ∈ R.biUnion ck55Basis, ck55DualW leaf x := by
          rw [Finset.sum_biUnion]
          intro a ha b hb hab
          exact hdisj a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hab
      _ ≤ ∑ x : Fin 55, ck55DualW leaf x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ck55DualSum leaf := hv.1
  have hD_le : D.card ≤ (ck55DualSin leaf).length + R.card := by
    have hsub : D ⊆ (ck55DualSin leaf).toFinset ∪ R := fun b hb ↦ by
      by_cases hs : b ∈ (ck55DualSin leaf).toFinset
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hs⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := (ck55DualSin leaf).toFinset_card_le
    omega
  have ⟨hmult_pos, hleaf_bd⟩ := ck55Dual_pos_and_bd leaf
  have hR_le : R.card ≤ ck55DualSum leaf / ck55DualMult leaf :=
    (Nat.le_div_iff_mul_le hmult_pos).mpr (Nat.mul_comm _ _ ▸ hmul)
  omega

/-- Maximum number of pairwise disjoint complete 3-vector bases in `CK55` (`41` bases) is `13`.
Paper correspondence: Section 7.3 & Appendix F.2, `ctxvsccarxivv6.tex:850`. -/
theorem ck55_max_disjoint_complete_bases_eq_13 :
    (∃ D : Finset (Fin 41), D.card = 13 ∧
      ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint (ck55Basis a) (ck55Basis b)) ∧
    (∀ D : Finset (Fin 41),
      (∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint (ck55Basis a) (ck55Basis b)) →
      D.card ≤ 13) := by
  refine ⟨⟨{0, 3, 5, 13, 16, 23, 27, 34, 35, 37, 38, 39, 40}, ck55_disjoint13_witness⟩,
    fun D hdisj ↦ ?_⟩
  by_cases h1 : (1 : Fin 41) ∈ D
  · refine ck55_disjoint_bases_le_of_leaf hdisj 0 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [show ck55DualSin 0 = [1] from rfl, List.mem_singleton] at hs; subst hs; exact h1
    · rw [show ck55DualSout 0 = [] from rfl] at hs; simp at hs
  · by_cases h11 : (11 : Fin 41) ∈ D
    · refine ck55_disjoint_bases_le_of_leaf hdisj 1 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [show ck55DualSin 1 = [11] from rfl, List.mem_singleton] at hs; subst hs; exact h11
      · rw [show ck55DualSout 1 = [1] from rfl, List.mem_singleton] at hs; subst hs; exact h1
    · by_cases h6 : (6 : Fin 41) ∈ D
      · refine ck55_disjoint_bases_le_of_leaf hdisj 2 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [show ck55DualSin 2 = [6] from rfl, List.mem_singleton] at hs; subst hs; exact h6
        · rw [show ck55DualSout 2 = [1, 11] from rfl] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> assumption
      · refine ck55_disjoint_bases_le_of_leaf hdisj 3 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [show ck55DualSin 3 = [] from rfl] at hs; simp at hs
        · rw [show ck55DualSout 3 = [1, 11, 6] from rfl] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> assumption

private def ck55Trans12 (b : Fin 41) : Fin 55 :=
  match b.1 with
  | 0  => 0  | 1  => 1  | 2  => 2  | 3  => 3  | 24 => 5  | 25 => 6
  | 26 => 7  | 27 => 8  | 29 => 9  | 30 => 10 | 32 => 21 | _  => 50

private def ck55Trans13 (b : Fin 41) : Fin 55 :=
  match b.1 with
  | 6  => 4  | 17 => 0  | 19 => 1  | 20 => 2  | 22 => 3  | 24 => 5
  | 25 => 40 | 26 => 7  | 27 => 41 | 29 => 27 | 30 => 31 | 31 => 18 | _  => 25

private lemma ck55_trans_witness :
    let D12 : Finset (Fin 41) := {0, 1, 2, 3, 24, 25, 26, 27, 29, 30, 32, 33}
    let D13 : Finset (Fin 41) := {6, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 36}
    (D12.card = 12 ∧ (∀ b ∈ D12, ck55Trans12 b ∈ ck55Basis b) ∧
      ∀ a ∈ D12, ∀ b ∈ D12, a ≠ b → dotProduct (ck55Vec (ck55Trans12 a))
        (ck55Vec (ck55Trans12 b)) ≠ 0) ∧
    (D13.card = 13 ∧ (∀ b ∈ D13, ck55Trans13 b ∈ ck55Basis b) ∧
      ∀ a ∈ D13, ∀ b ∈ D13, a ≠ b → dotProduct (ck55Vec (ck55Trans13 a))
        (ck55Vec (ck55Trans13 b)) ≠ 0) := by
  decide

/-- When the sample size-12 and size-13 disjoint collections from `CK31` are completed to
complete 3-vector bases in `CK55`, both admit independent transversals in `G_55`.
Paper correspondence: Appendix F.1–F.2, `ctxvsccarxivv6.tex:849-850`. -/
theorem ck31_sample12_13_indepTransversal_in_ck55 :
    (∃ (D12 : Finset (Fin 41)) (T : Fin 41 → Fin 55), D12.card = 12 ∧
      (∀ b ∈ D12, T b ∈ ck55Basis b) ∧
      ck55OrthogGraph.IsIndepSet (T '' (D12 : Set (Fin 41)))) ∧
    (∃ (D13 : Finset (Fin 41)) (T : Fin 41 → Fin 55), D13.card = 13 ∧
      (∀ b ∈ D13, T b ∈ ck55Basis b) ∧
      ck55OrthogGraph.IsIndepSet (T '' (D13 : Set (Fin 41)))) :=
  ⟨⟨{0, 1, 2, 3, 24, 25, 26, 27, 29, 30, 32, 33}, ck55Trans12, ck55_trans_witness.1.1,
      ck55_trans_witness.1.2.1, fun _ hx _ hy hne hadj ↦ by
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact ck55_trans_witness.1.2.2 a ha b hb (fun h ↦ hne (congrArg _ h)) hadj.2⟩,
    ⟨{6, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 36}, ck55Trans13, ck55_trans_witness.2.1,
      ck55_trans_witness.2.2.1, fun _ hx _ hy hne hadj ↦ by
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact ck55_trans_witness.2.2.2 a ha b hb (fun h ↦ hne (congrArg _ h)) hadj.2⟩⟩

private lemma ck55_basis_unique_common_orthog :
    ∀ b : Fin 41, ∀ w : Fin 55, ck55BasisMem b w = false →
      let t := ck55BasisTriple b
      ¬(dotProduct (ck55Vec t.1) (ck55Vec w) = 0 ∧ dotProduct (ck55Vec t.2.1) (ck55Vec w) = 0) ∧
      ¬(dotProduct (ck55Vec t.1) (ck55Vec w) = 0 ∧ dotProduct (ck55Vec t.2.2) (ck55Vec w) = 0) ∧
      ¬(dotProduct (ck55Vec t.2.1) (ck55Vec w) = 0 ∧
        dotProduct (ck55Vec t.2.2) (ck55Vec w) = 0) := by
  decide

private lemma ck55_basis_card_eq_three :
    ∀ b : Fin 41, (ck55Basis b).card = 3 := by
  intro b
  have hd := ck55_basisTriple_distinct_orthog b
  dsimp only [ck55Basis]
  rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1]),
    Finset.card_insert_of_notMem (by simp [hd.2.2.1]), Finset.card_singleton]

private lemma ck55_no_third_orthog_mem {b : Fin 41} {u v w : Fin 55} (huv : u ≠ v)
    (hu : u ∈ ck55Basis b) (hv : v ∈ ck55Basis b) (hw : w ∉ ck55Basis b)
    (hdu : dotProduct (ck55Vec u) (ck55Vec w) = 0)
    (hdv : dotProduct (ck55Vec v) (ck55Vec w) = 0) : False := by
  have hnw : ck55BasisMem b w = false :=
    Bool.eq_false_iff.mpr fun hm ↦ hw (mem_ck55Basis_iff.mpr hm)
  have huniq := ck55_basis_unique_common_orthog b w hnw
  rw [mem_ck55Basis_iff] at hu hv
  dsimp only [ck55BasisMem] at hu hv
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact huv rfl | exact huniq.1 ⟨hdu, hdv⟩ | exact huniq.1 ⟨hdv, hdu⟩ |
      exact huniq.2.1 ⟨hdu, hdv⟩ | exact huniq.2.1 ⟨hdv, hdu⟩ |
      exact huniq.2.2 ⟨hdu, hdv⟩ | exact huniq.2.2 ⟨hdv, hdu⟩

/-- Every triangle (3-clique) in `ck55OrthogGraph` is one of the 41 `ck55Basis` triples.
Paper correspondence: Appendix F.2, `ctxvsccarxivv6.tex:950`. -/
theorem ck55_every_triangle_is_basis {S : Finset (Fin 55)}
    (hcard : S.card = 3) (hclq : ck55OrthogGraph.IsClique (S : Set (Fin 55))) :
    ∃ b : Fin 41, S = ck55Basis b := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
  have huS : u ∈ ({u, v, w} : Finset (Fin 55)) := by simp
  have hvS : v ∈ ({u, v, w} : Finset (Fin 55)) := by simp
  obtain ⟨_, b, hub, hvb⟩ := (ck55_orthog_iff u v).mp (hclq huS hvS huv)
  refine ⟨b, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hub
    · exact hvb
    · exact by_contra fun hnw ↦ ck55_no_third_orthog_mem huv hub hvb hnw
        (hclq huS (by simp) huw).2 (hclq hvS (by simp) hvw).2
  · rw [ck55_basis_card_eq_three, Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]

/-- `ck55OrthogGraph` contains no clique of size `≥ 4`. -/
theorem ck55_no_four_clique {S : Finset (Fin 55)}
    (hclq : ck55OrthogGraph.IsClique (S : Set (Fin 55))) : S.card ≤ 3 := by
  by_contra! hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
  obtain ⟨u, T', huT', rfl, hT_eq⟩ := Finset.card_eq_succ.mp hTcard
  obtain ⟨v, w, z, hvw, hvz, hwz, hT'_eq⟩ := Finset.card_eq_three.mp hT_eq
  rw [hT'_eq] at hTS huT'
  have huv : u ≠ v := fun h ↦ huT' (h ▸ by simp)
  have huw : u ≠ w := fun h ↦ huT' (h ▸ by simp)
  have huz : u ≠ z := fun h ↦ huT' (h ▸ by simp)
  have hclq3 : ck55OrthogGraph.IsClique (({u, v, w} : Finset (Fin 55)) : Set (Fin 55)) :=
    fun a ha b hb hab ↦ hclq
      (hTS (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto))
      (hTS (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hb ⊢; tauto))
      hab
  have h3card : ({u, v, w} : Finset (Fin 55)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  obtain ⟨b, hb⟩ := ck55_every_triangle_is_basis h3card hclq3
  refine ck55_no_third_orthog_mem huv (hb ▸ (by simp : u ∈ ({u, v, w} : Finset (Fin 55))))
    (hb ▸ (by simp : v ∈ ({u, v, w} : Finset (Fin 55)))) ?_
    (hclq (hTS (by simp)) (hTS (by simp)) huz).2
    (hclq (hTS (by simp)) (hTS (by simp)) hvz).2
  rw [← hb]
  simp [huz.symm, hvz.symm, hwz.symm]

/-- Negative answer to Section 7.3 (`ctxvsccarxivv6.tex:603-605`): `CK55` is a genuine 3-dimensional
KS set (`AdmitsKSSet ck55Hypergraph (Fin 3)`, `¬ IsKSColourable ck55Hypergraph`,
`α(G_55) = 25`), yet ANY pairwise disjoint family of complete orthogonal 3-vector bases
in `CK55` has cardinality at most `13 < 25 = α(G_55)`.
Paper correspondence: Section 7.3 & Appendix F.2, `ctxvsccarxivv6.tex:603-605,850`. -/
theorem not_every_ksSet_admits_ksBasisSet :
    AdmitsKSSet ck55Hypergraph (Fin 3) ∧
    ¬ IsKSColourable ck55Hypergraph ∧
    ck55OrthogGraph.indepNum = 25 ∧
    (∀ {ι : Type*} [Fintype ι] (bases : ι → Finset (Fin 55)),
      (∀ m, (bases m).card = 3 ∧ ck55OrthogGraph.IsClique (bases m : Set (Fin 55))) →
      (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (bases m₁) (bases m₂)) →
      Fintype.card ι ≤ 13 ∧ Fintype.card ι < ck55OrthogGraph.indepNum) ∧
    ¬ ∃ (q : ℕ) (bases : Fin q → Finset (Fin 55)),
      IsOrthogonalKSBasisSet (fun x i ↦ (ck55Vec x i : ℂ)) bases ∧
      ck55OrthogGraph.indepNum < q := by
  refine ⟨ck55_admitsKSSet, ck55_ksUncolourable, ck55_indepNum_eq_25, ?_, ?_⟩
  · intro ι _ bases hclq hdisj
    choose idx hidx using fun m : ι ↦ ck55_every_triangle_is_basis (hclq m).1 (hclq m).2
    have hinj : Function.Injective idx := fun m₁ m₂ heq ↦ by_contra fun hne ↦ by
      have hd := hdisj m₁ m₂ hne
      rw [hidx m₁, hidx m₂, heq, Finset.disjoint_self_iff_empty] at hd
      have hc := (hclq m₂).1; rw [hidx m₂, hd, Finset.card_empty] at hc; omega
    have hle13 := ck55_max_disjoint_complete_bases_eq_13.2 (Finset.univ.image idx)
      fun a ha b hb hab ↦
      by obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp ha
         obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hb
         rw [← hidx m₁, ← hidx m₂]; exact hdisj m₁ m₂ fun h ↦ hab (congrArg idx h)
    have hcard : Fintype.card ι = (Finset.univ.image idx).card := by
      rw [← Finset.card_univ]; exact (Finset.card_image_of_injective Finset.univ hinj).symm
    rw [hcard]; exact ⟨hle13, ck55_indepNum_eq_25 ▸ by omega⟩
  · rintro ⟨q, bases, hks, hlt⟩
    have hle := (ck55_elementary_disjoint_bases_le_18 bases
      (fun m ↦ by simpa using (hks.2.1 m).1) hks.2.2.1).2
    simp only [Fintype.card_fin] at hle; omega

end ConwayKochen55

end Papers.arxiv_2006_00469
