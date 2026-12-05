module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2012_03933.LineSystems
public import Papers.arxiv_2012_03933.StarDecompositions
public import Papers.arxiv_2012_03933.StronglyRegularModels

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Papers.arxiv_2012_03933.GeneralizedQuadrangles
import Papers.arxiv_2012_03933.ProjectiveLines
import Papers.arxiv_2012_03933.SchlafliUniqueness
import Papers.arxiv_2012_03933.StronglyRegularUniqueness

/-!
# Weak Generalized Quadrangle Classification of Star-Decompositions

Formalizes the graph core of Theorem 2.2 of Benjamin Nasmith's *An Exceptional Combinatorial
Sequence and Standard Model Particles* (`arXiv:2012.03933`, Section 2): `higman_bound_of_gq2t`
(`t ≤ 4`), `krein_divisibility_of_gq2t` (`(t + 2) ∣ 6 * t * (t + 1)`),
`classify_nonOrthGraph_decompA` (exact 5-family classification of
`nonOrthGraph (starDecompA L a b c)`), and `maximal_isIndepSet_decompA_gq` (maximal independent
sets and generalized quadrangles).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph BlockIncidence
open scoped LinearAlgebra.Projectivization InnerProductSpace Matrix

/-! ### 1. Higman's Inequality and Multiplicity Divisibility for `GQ(2, t)` -/

section HigmanAndKrein

private lemma exists_non_adj_of_isSRGWith {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {n k ℓ μ : ℕ} (hH : H.IsSRGWith n k ℓ μ) (hkn : k + 1 < n) :
    ∃ x y : V, x ≠ y ∧ ¬ H.Adj x y := by
  by_contra hno; push Not at hno
  have htop : H = ⊤ := by ext u v; exact ⟨fun ha ↦ ha.ne, hno u v⟩
  subst htop; obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by rw [hH.card]; omega : 0 < Fintype.card V)
  have hreg := hH.regular v; have htd : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by simp
  rw [htd, hH.card] at hreg; omega

/-- Higman's inequality for generalized quadrangles `GQ(2, t)`: any strongly regular graph with
parameters `(3 * (2 * t + 1), 2 * (t + 1), 1, t + 1)` (`1 ≤ t`) satisfies `t ≤ 4`. -/
theorem higman_bound_of_gq2t {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hH : H.IsSRGWith (3 * (2 * t + 1)) (2 * (t + 1)) 1 (t + 1)) : t ≤ 4 := by
  classical
  obtain ⟨x, y, hxy, hna⟩ := exists_non_adj_of_isSRGWith hH (by omega)
  let S := Finset.univ.filter fun u : V ↦ H.Adj x u ∧ H.Adj y u
  let W := Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ ¬ H.Adj x z ∧ ¬ H.Adj y z
  let c : V → ℕ := fun z ↦ (S.filter fun u ↦ H.Adj z u).card
  have hS_card : S.card = t + 1 := by
    rw [show S = (H.commonNeighbors x y).toFinset by ext; simp [S, H.mem_commonNeighbors],
      Set.toFinset_card]; exact hH.of_not_adj hxy hna
  have hW_card : W.card = 3 * t - 2 := by
    have hsub : H.neighborFinset x ∪ H.neighborFinset y ⊆ Finset.univ \ {x, y} := by
      simp only [Finset.subset_iff, Finset.mem_union, mem_neighborFinset, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
      rintro z (hx | hy)
      exacts [⟨hx.ne.symm, fun e ↦ hna (e ▸ hx)⟩, ⟨fun e ↦ hna (e ▸ hy.symm), hy.ne.symm⟩]
    rw [show W = (Finset.univ \ {x, y}) \ (H.neighborFinset x ∪ H.neighborFinset y) by
        ext z; simp [W, mem_neighborFinset, not_or, and_assoc],
      Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hH.card, Finset.card_pair hxy,
      hH.card_neighborFinset_union_of_not_adj hxy hna]; omega
  have hsum1 : ∑ z ∈ W, c z = 2 * (t + 1) * (t - 1) := by
    have hswap : ∑ z ∈ W, c z = ∑ u ∈ S, (W.filter fun z ↦ H.Adj u z).card := by
      simp only [c, Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [H.adj_comm]
    have hdeg_u (u) (hu : u ∈ S) : (W.filter fun z ↦ H.Adj u z).card = 2 * (t - 1) := by
      obtain ⟨_, hxu, hyu⟩ := Finset.mem_filter.mp hu
      obtain ⟨v₁, hv₁⟩ := Fintype.card_eq_one_iff.mp (hH.of_adj x u hxu)
      obtain ⟨v₂, hv₂⟩ := Fintype.card_eq_one_iff.mp (hH.of_adj y u hyu)
      have hc₁ := H.mem_commonNeighbors.mp v₁.2; have hc₂ := H.mem_commonNeighbors.mp v₂.2
      have hv₁₂ : v₁.1 ≠ v₂.1 := fun h ↦ by
        obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp (hH.of_adj u v₁.1 hc₁.2)
        exact hxy (congrArg Subtype.val ((hw ⟨x, by simpa using ⟨hxu.symm, hc₁.1.symm⟩⟩).trans
           (hw ⟨y, by simpa using ⟨hyu.symm, (h ▸ hc₂.1).symm⟩⟩).symm))
      have hfil : W.filter (fun z ↦ H.Adj u z) = H.neighborFinset u \ {x, y, v₁.1, v₂.1} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Finset.mem_sdiff,
          mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun ⟨⟨zx, zy, nzx, nzy⟩, huz⟩ ↦ ⟨huz, zx, zy, fun h ↦ nzx (h ▸ hc₁.1),
            fun h ↦ nzy (h ▸ hc₂.1)⟩, fun ⟨huz, zx, zy, zv₁, zv₂⟩ ↦ ⟨⟨zx, zy,
          fun hxz ↦ zv₁ (congrArg Subtype.val (hv₁ ⟨z, by simpa using ⟨hxz, huz⟩⟩)),
          fun hyz ↦ zv₂ (congrArg Subtype.val (hv₂ ⟨z, by simpa using ⟨hyz, huz⟩⟩))⟩, huz⟩⟩
      have hsub4 : ({x, y, v₁.1, v₂.1} : Finset V) ⊆ H.neighborFinset u := by
        simp [Finset.insert_subset_iff, hxu.symm, hyu.symm, hc₁.2, hc₂.2]
      have hcard4 : ({x, y, v₁.1, v₂.1} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hv₁₂] <;>
          simp [hxy, hc₁.1.ne, show x ≠ v₂.1 from fun h ↦ hna (h ▸ hc₂.1.symm),
            show y ≠ v₁.1 from fun h ↦ hna (h ▸ hc₁.1), hc₂.1.ne]
      rw [hfil, Finset.card_sdiff_of_subset hsub4, card_neighborFinset_eq_degree,
        hH.regular u, hcard4]; omega
    rw [hswap, Finset.sum_congr rfl hdeg_u, Finset.sum_const, smul_eq_mul, hS_card]; ring
  have hsum2 : ∑ z ∈ W, c z * (c z - 1) = (t + 1) * t * (t - 1) := by
    have hF (z : V) : (S.filter fun u ↦ H.Adj z u).offDiag =
        S.offDiag.filter fun p ↦ H.Adj z p.1 ∧ H.Adj z p.2 := by
      ext ⟨u₁, u₂⟩; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
    have hcz (z : V) : c z * (c z - 1) =
        (S.offDiag.filter fun p ↦ H.Adj z p.1 ∧ H.Adj z p.2).card := by
      dsimp only [c]; rw [← hF z, Finset.offDiag_card, Nat.mul_sub_one]
    rw [Finset.sum_congr rfl fun z _ ↦ hcz z]
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hpair : ∀ p ∈ S.offDiag,
        (∑ z ∈ W, if H.Adj z p.1 ∧ H.Adj z p.2 then 1 else 0) = t - 1 := fun ⟨u₁, u₂⟩ hp ↦ by
      obtain ⟨hu₁S, hu₂S, hu₁₂⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨_, hxu₁, hyu₁⟩ := Finset.mem_filter.mp hu₁S
      obtain ⟨_, hxu₂, hyu₂⟩ := Finset.mem_filter.mp hu₂S
      have hnu₁₂ : ¬ H.Adj u₁ u₂ := fun hadj ↦ by
        have h2 : 2 ≤ Fintype.card (H.commonNeighbors u₁ u₂) := by
          rw [← Set.toFinset_card]; exact Finset.one_lt_card.mpr
            ⟨x, by simpa using ⟨hxu₁.symm, hxu₂.symm⟩, y, by simpa using ⟨hyu₁.symm, hyu₂.symm⟩,
             hxy⟩
        have := hH.of_adj u₁ u₂ hadj; omega
      have huniq_n {a z : V} (ha1 : H.Adj a u₁) (ha2 : H.Adj a u₂) (hz1 : H.Adj z u₁)
          (hz2 : H.Adj z u₂) : ¬ H.Adj a z := fun haz ↦ by
        obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp (hH.of_adj a z haz)
        exact hu₁₂ (congrArg Subtype.val ((hw ⟨u₁, by simpa using ⟨ha1, hz1⟩⟩).trans
          (hw ⟨u₂, by simpa using ⟨ha2, hz2⟩⟩).symm))
      have hfil : W.filter (fun z ↦ H.Adj z u₁ ∧ H.Adj z u₂) =
          (H.commonNeighbors u₁ u₂).toFinset \ {x, y} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, Set.mem_toFinset,
          H.mem_commonNeighbors, Finset.mem_insert, Finset.mem_singleton, not_or, W,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨zx, zy, _⟩, h1, h2⟩ ↦ ⟨⟨h1.symm, h2.symm⟩, zx, zy⟩,
          fun ⟨⟨h1, h2⟩, zx, zy⟩ ↦ ⟨⟨zx, zy, huniq_n hxu₁ hxu₂ h1.symm h2.symm,
            huniq_n hyu₁ hyu₂ h1.symm h2.symm⟩, h1.symm, h2.symm⟩⟩
      have hsub2 : ({x, y} : Finset V) ⊆ (H.commonNeighbors u₁ u₂).toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_toFinset,
          H.mem_commonNeighbors] at hz ⊢
        rcases hz with rfl | rfl
        · exact ⟨hxu₁.symm, hxu₂.symm⟩
        · exact ⟨hyu₁.symm, hyu₂.symm⟩
      rw [← Finset.card_filter, hfil, Finset.card_sdiff_of_subset hsub2, Set.toFinset_card,
        hH.of_not_adj hu₁₂ hnu₁₂, Finset.card_pair hxy]; omega
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, Finset.offDiag_card, hS_card,
      ← Nat.mul_sub_one, Nat.add_sub_cancel]
  have hsum_sq : ∑ z ∈ W, c z ^ 2 = (t + 1) * (t - 1) * (t + 2) := by
    have hnat : ∀ z ∈ W, c z ^ 2 = c z * (c z - 1) + c z := fun z _ ↦ by
      cases c z with | zero => rfl | succ k => change (k + 1) ^ 2 = (k + 1) * k + (k + 1); ring
    rw [Finset.sum_congr rfl hnat, Finset.sum_add_distrib, hsum2, hsum1]; ring
  have hcs : (∑ z ∈ W, (c z : ℤ)) ^ 2 ≤ (W.card : ℤ) * ∑ z ∈ W, (c z : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hz1 := congrArg (Nat.cast (R := ℤ)) hsum1; push_cast [ht] at hz1
  have hz2 := congrArg (Nat.cast (R := ℤ)) hsum_sq; push_cast [ht] at hz2
  have hzW := congrArg (Nat.cast (R := ℤ)) hW_card; have h2 : 2 ≤ 3 * t := by omega
  push_cast [h2] at hzW; rw [hz1, hz2, hzW] at hcs
  by_cases ht1 : t ≤ 1
  · omega
  · have hm1 : (0 : ℤ) < (t : ℤ) - 1 := by omega
    have hpos : 0 < ((t : ℤ) + 1) * ((t : ℤ) - 1) * (t : ℤ) := by positivity
    nlinarith

/-- Multiplicity divisibility for `GQ(2, t)`: the multiplicity of eigenvalue `1` in the
collinearity graph `srg(3 * (2 * t + 1), 2 * (t + 1), 1, t + 1)` (`1 ≤ t`) yields
`(t + 2) ∣ 6 * t * (t + 1)` (excluding `t = 3`). -/
theorem krein_divisibility_of_gq2t {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hH : H.IsSRGWith (3 * (2 * t + 1)) (2 * (t + 1)) 1 (t + 1)) :
    (t + 2) ∣ 6 * t * (t + 1) := by
  classical
  let B := H.adjMatrix ℝ; let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hBJ : B * J = (2 * (t : ℝ) + 2) • J := by
    ext a b; simp only [B, J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_one, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
    rw [show (Finset.univ.filter fun x ↦ H.Adj a x) = H.neighborFinset a by ext; simp,
      card_neighborFinset_eq_degree, hH.regular a]; push_cast; ring
  have hJB : J * B = (2 * (t : ℝ) + 2) • J := by
    have hJt : J.transpose = J := by ext; rfl
    have h1 := congrArg Matrix.transpose hBJ
    rwa [Matrix.transpose_mul, H.transpose_adjMatrix, hJt, Matrix.transpose_smul, hJt] at h1
  have hJJ : J * J = (3 * (2 * (t : ℝ) + 1)) • J := by
    ext a b; simp [J, Matrix.mul_apply, hH.card]
  have hB2 : B * B = ((t : ℝ) + 1) • J + ((t : ℝ) + 1) • (1 : Matrix V V ℝ) - (t : ℝ) • B := by
    have hBc : Hᶜ.adjMatrix ℝ = J - 1 - B := by
      ext a b; simp only [B, J, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
        SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]; split_ifs <;> simp_all
    have hm := hH.matrix_eq (α := ℝ); rw [sq, hBc] at hm; rw [hm]; ext a b
    simp only [B, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
    simp only [nsmul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, H.loopless.irrefl, mul_one, mul_zero, sub_zero,
        sub_self, add_zero]; push_cast; ring
    · simp only [hab, ↓reduceIte, mul_zero, add_zero, zero_add, sub_zero]; push_cast
      split_ifs <;> ring
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  have ht21 : 2 * (t : ℝ) + 1 ≠ 0 := by positivity
  let M : Matrix V V ℝ := B + ((t : ℝ) + 1) • 1 - (((t : ℝ) + 1) / (2 * (t : ℝ) + 1)) • J
  let P : Matrix V V ℝ := ((t : ℝ) + 2)⁻¹ • M
  have hM2 : M * M = ((t : ℝ) + 2) • M := by
    dsimp [M]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hB2, hBJ, hJB, hJJ]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp; ring
  have hP2 : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, hM2, smul_smul, inv_mul_cancel₀ ht2, mul_one]
  have hPtr : ((t : ℝ) + 2) * P.trace = 6 * (t : ℝ) * ((t : ℝ) + 1) := by
    have hMtr : M.trace = 6 * (t : ℝ) * ((t : ℝ) + 1) := by
      have hBtr : B.trace = 0 := by simp [B, Matrix.trace, Matrix.diag, SimpleGraph.adjMatrix_apply]
      have h1tr : (1 : Matrix V V ℝ).trace = 3 * (2 * (t : ℝ) + 1) := by
        simp [Matrix.trace, Matrix.diag, hH.card]
      have hJtr : J.trace = 3 * (2 * (t : ℝ) + 1) := by simp [J, Matrix.trace, Matrix.diag, hH.card]
      dsimp [M]; rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, hBtr, h1tr, hJtr]; field_simp; ring
    simp only [P, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht2, one_mul, hMtr]
  let f : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.toLin' P
  have htr_rank : P.trace = (Module.finrank ℝ (LinearMap.range f) : ℝ) := by
    rw [← Matrix.trace_toLin'_eq P]
    exact (LinearMap.isProj_range_iff_isIdempotentElem f |>.mpr
      (by change f ∘ₗ f = f; rw [← Matrix.toLin'_mul, hP2])).trace
  rw [htr_rank] at hPtr
  exact ⟨Module.finrank ℝ (LinearMap.range f),
    (Nat.cast_injective (R := ℝ) (by push_cast; linarith)).symm⟩

end HigmanAndKrein

/-! ### 2. Classification of `nonOrthGraph (starDecompA L a b c)` -/

section DecompAClassification

private lemma eq_triple_of_card3 {α : Type*} [DecidableEq α] {s : Finset α} {x y z : α}
    (hs : s.card = 3) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : s = {x, y, z} :=
  (Finset.eq_of_subset_of_card_le (fun _ hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption)
    (by rw [hs, Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩])).symm

private lemma sum_triple {E : Type*} [AddCommMonoid E] {α : Type*} [DecidableEq α]
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (f : α → E) :
    ∑ v ∈ ({x, y, z} : Finset α), f v = f x + f y + f z := by
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton, ← add_assoc]

private lemma compl_adj_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Finset (ℙ ℝ E)) (x y : A) :
    (nonOrthGraph A)ᶜ.Adj x y ↔ x ≠ y ∧ LineOrthogonal x.1 y.1 := by
  rw [SimpleGraph.compl_adj, nonOrthGraph_adj]; tauto

private lemma not_adj_of_compl_adj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset (ℙ ℝ E)} {x y : A} (h : (nonOrthGraph A)ᶜ.Adj x y) :
    ¬ (nonOrthGraph A).Adj x y := ((SimpleGraph.compl_adj _ _ _).mp h).2

private lemma existsUnique_triad_of_compl_adj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L)
    {x y : starDecompA L a b c} (hne : x ≠ y)
    (hna : ¬ (nonOrthGraph (starDecompA L a b c)).Adj x y) :
    ∃! T : {T : Finset (starDecompA L a b c) //
      (nonOrthGraph (starDecompA L a b c))ᶜ.IsNClique 3 T}, x ∈ T.1 ∧ y ∈ T.1 := by
  classical
  let A := starDecompA L a b c; let G := nonOrthGraph A
  have horth := ((compl_adj_iff A x y).mp ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hna⟩)).2
  obtain ⟨z₁, ⟨hzA, hTz⟩, huniq⟩ := existsUnique_triad_of_orthogonal hL hS hsub x.2 y.2 horth
  let z : A := ⟨z₁, hzA⟩
  have hne_z (u : A) (hu : u.1 = x.1 ∨ u.1 = y.1) : u ≠ z := fun h ↦ by
    have h1 := ((isTriad_def _).mp hTz).1
    have h2 : ({x.1, y.1, z₁} : Finset _) = {x.1, y.1} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton,
        show z₁ = u.1 from congrArg Subtype.val h.symm]
      rcases hu with h' | h' <;> rw [h'] <;> tauto
    rw [h2] at h1; have := Finset.card_le_two (a := x.1) (b := y.1); omega
  have hxz := hne_z x (Or.inl rfl); have hyz := hne_z y (Or.inr rfl)
  have h3o := ((isTriad_def _).mp hTz).2
  have h3 : Gᶜ.IsNClique 3 {x, y, z} := SimpleGraph.is3Clique_triple_iff.mpr
    ⟨(compl_adj_iff A x y).mpr ⟨hne, horth⟩,
     (compl_adj_iff A x z).mpr ⟨hxz, h3o x.1 (by simp) z₁ (by simp) (Subtype.coe_ne_coe.mpr hxz)⟩,
     (compl_adj_iff A y z).mpr ⟨hyz, h3o y.1 (by simp) z₁ (by simp) (Subtype.coe_ne_coe.mpr hyz)⟩⟩
  refine ⟨⟨{x, y, z}, h3⟩, ⟨by simp, by simp⟩, fun T ⟨hxT, hyT⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨w, ⟨hwT, hwx, hwy⟩, _⟩ := existsUnique_third T.2.card_eq hxT hyT hne
  have hT_tri : IsTriad {x.1, y.1, w.1} := (isTriad_iff _).mpr
    ⟨_, _, _, Subtype.coe_ne_coe.mpr hne, Subtype.coe_ne_coe.mpr hwx.symm,
      Subtype.coe_ne_coe.mpr hwy.symm, rfl, horth,
      ((compl_adj_iff A x w).mp (T.2.isClique hxT hwT hwx.symm)).2,
      ((compl_adj_iff A y w).mp (T.2.isClique hyT hwT hwy.symm)).2⟩
  exact eq_triple_of_card3 T.2.card_eq hxT hyT
    ((Subtype.ext (huniq w.1 ⟨w.2, hT_tri⟩) : w = z) ▸ hwT) hne hxz hyz

private lemma weak_gq_of_triad_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L)
    {T : Finset (starDecompA L a b c)}
    (hT : (nonOrthGraph (starDecompA L a b c))ᶜ.IsNClique 3 T)
    {p : starDecompA L a b c} (hp : p ∉ T) :
    ∃! q ∈ T, ¬ (nonOrthGraph (starDecompA L a b c)).Adj p q := by
  classical
  let A := starDecompA L a b c
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have hT_tri : IsTriad {x.1, y.1, z.1} := (isTriad_iff _).mpr
    ⟨_, _, _, Subtype.coe_ne_coe.mpr hxy, Subtype.coe_ne_coe.mpr hxz, Subtype.coe_ne_coe.mpr hyz,
      rfl, ((compl_adj_iff A x y).mp (hT.isClique (by simp) (by simp) hxy)).2,
      ((compl_adj_iff A x z).mp (hT.isClique (by simp) (by simp) hxz)).2,
      ((compl_adj_iff A y z).mp (hT.isClique (by simp) (by simp) hyz)).2⟩
  have hT_sub : {x.1, y.1, z.1} ⊆ A := fun _ hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact Subtype.coe_prop _
  have hp_not : p.1 ∈ A \ {x.1, y.1, z.1} := Finset.mem_sdiff.mpr ⟨p.2, by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp ⊢
    exact ⟨Subtype.coe_ne_coe.mpr hp.1, Subtype.coe_ne_coe.mpr hp.2.1,
      Subtype.coe_ne_coe.mpr hp.2.2⟩⟩
  obtain ⟨q₁, ⟨hq₁T, hpq₁⟩, huniq⟩ := weak_gq_of_triads hL hS hsub hT_tri hT_sub hp_not
  refine ⟨⟨q₁, hT_sub hq₁T⟩, ⟨?_, fun hadj ↦ ((nonOrthGraph_adj A _ _).mp hadj).2 hpq₁⟩,
    fun w ⟨hwT, hnw⟩ ↦ Subtype.ext (huniq w.1 ⟨?_, ?_⟩)⟩
  · have hq₁' : q₁ = x.1 ∨ q₁ = y.1 ∨ q₁ = z.1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hq₁T
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hq₁' with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hwT
    rcases hwT with rfl | rfl | rfl <;> simp
  · exact ((compl_adj_iff A p w).mp ((SimpleGraph.compl_adj _ _ _).mpr
      ⟨fun h ↦ hp (h ▸ hwT), hnw⟩)).2

private def TriadGeom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Finset (ℙ ℝ E)) (u : A → E) : Prop :=
  (∀ x, ⟪u x, u x⟫_ℝ = 1) ∧
  (∀ x y, x ≠ y → (¬ (nonOrthGraph A).Adj x y → ⟪u x, u y⟫_ℝ = 0) ∧
    ((nonOrthGraph A).Adj x y → ⟪u x, u y⟫_ℝ = 1 / 2)) ∧
  (∀ x y, ⟪u x, u y⟫_ℝ = 1 → x = y) ∧
  (∀ T₁ T₂ : Finset A, (nonOrthGraph A)ᶜ.IsNClique 3 T₁ →
    (nonOrthGraph A)ᶜ.IsNClique 3 T₂ → ∑ v ∈ T₁, u v = ∑ v ∈ T₂, u v) ∧
  (∀ T : Finset A, (nonOrthGraph A)ᶜ.IsNClique 3 T → ∀ p : A, ⟪u p, ∑ v ∈ T, u v⟫_ℝ = 1)

private lemma triad_geom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    ∃ u : starDecompA L a b c → E, TriadGeom (starDecompA L a b c) u := by
  classical
  let A := starDecompA L a b c; let G := nonOrthGraph A
  obtain ⟨u, hu, hnonneg⟩ := nonneg_inner_rep_of_decompA hL.isLineSystem hS hsub
  have hu_self (x) : ⟪u x, u x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_mul_norm, (hu x).1, mul_one]
  have hu_pair (x y) (hxy : x ≠ y) :
      (¬ G.Adj x y → ⟪u x, u y⟫_ℝ = 0) ∧ (G.Adj x y → ⟪u x, u y⟫_ℝ = 1 / 2) := by
    obtain ⟨nx, hx0, hmkx⟩ := hu x; obtain ⟨ny, hy0, hmky⟩ := hu y
    refine ⟨fun hna ↦ ?_, fun ha ↦ ?_⟩
    · rw [← lineOrthogonal_mk _ _ hx0 hy0, hmkx, hmky]
      exact ((compl_adj_iff A x y).mp ((SimpleGraph.compl_adj _ _ _).mpr ⟨hxy, hna⟩)).2
    · have hcos := (hL.isLineSystem.cosine_eq_zero_or_half (mem_starDecompA.mp x.2).1
        (mem_starDecompA.mp y.2).1 (fun h ↦ hxy (Subtype.ext h))).resolve_left
        ((nonOrthGraph_adj A x y).mp ha).2
      rw [← hmkx, ← hmky, lineCosine_eq_abs_inner_of_unit nx ny,
        abs_of_nonneg (hnonneg x y)] at hcos; exact hcos
  have hu_eq (x y) (h1 : ⟪u x, u y⟫_ℝ = 1) : x = y := by_contra fun hne ↦ by
    by_cases ha : G.Adj x y <;> [have := (hu_pair x y hne).2 ha;
      have := (hu_pair x y hne).1 ha] <;> linarith
  have hinner_T (T : Finset A) (hT : Gᶜ.IsNClique 3 T) (p : A) :
      ⟪u p, ∑ v ∈ T, u v⟫_ℝ = 1 := by
    rw [inner_sum]
    by_cases hpT : p ∈ T
    · rw [← Finset.add_sum_erase T (fun v ↦ ⟪u p, u v⟫_ℝ) hpT, hu_self p]
      have h0 : ∑ v ∈ T.erase p, ⟪u p, u v⟫_ℝ = 0 := Finset.sum_eq_zero fun v hv ↦ by
        obtain ⟨hvp, hvT⟩ := Finset.mem_erase.mp hv
        exact (hu_pair p v hvp.symm).1 (not_adj_of_compl_adj (hT.isClique hpT hvT hvp.symm))
      linarith
    · obtain ⟨q, ⟨hqT, hnapq⟩, huniq⟩ := weak_gq_of_triad_subtype hL hS hsub hT hpT
      rw [← Finset.add_sum_erase T (fun v ↦ ⟪u p, u v⟫_ℝ) hqT,
        (hu_pair p q (fun h ↦ hpT (h ▸ hqT))).1 hnapq]
      have hhalf : ∑ v ∈ T.erase q, ⟪u p, u v⟫_ℝ = ∑ _v ∈ T.erase q, ((1 : ℝ) / 2) :=
        Finset.sum_congr rfl fun v hv ↦ by
          obtain ⟨hvq, hvT⟩ := Finset.mem_erase.mp hv
          exact (hu_pair p v (fun h ↦ hpT (h ▸ hvT))).2
            (by_contra fun hna ↦ hvq (huniq v ⟨hvT, hna⟩))
      rw [hhalf, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hqT, hT.card_eq]
      norm_num
  refine ⟨u, hu_self, hu_pair, hu_eq, fun T₁ T₂ hT₁ hT₂ ↦ ?_, hinner_T⟩
  have hcross3 (S₁ S₂ : Finset A) (h₁ : Gᶜ.IsNClique 3 S₁) (h₂ : Gᶜ.IsNClique 3 S₂) :
      ⟪∑ v ∈ S₁, u v, ∑ w ∈ S₂, u w⟫_ℝ = 3 := by
    rw [sum_inner, Finset.sum_congr rfl fun v _ ↦ hinner_T S₂ h₂ v, Finset.sum_const,
      nsmul_eq_mul, h₁.card_eq]; norm_num
  have hsq0 : ‖∑ v ∈ T₁, u v - ∑ w ∈ T₂, u w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, sq, ← real_inner_self_eq_norm_mul_norm, sq,
      ← real_inner_self_eq_norm_mul_norm, hcross3 T₁ T₁ hT₁ hT₁, hcross3 T₂ T₂ hT₂ hT₂,
      hcross3 T₁ T₂ hT₁ hT₂]; norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

private lemma isolated_of_empty_piece {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L)
    {u : starDecompA L a b c → E} (hu : TriadGeom (starDecompA L a b c) u)
    {T : Finset (starDecompA L a b c)}
    (hT : (nonOrthGraph (starDecompA L a b c))ᶜ.IsNClique 3 T)
    {z : starDecompA L a b c} (hzT : z ∈ T)
    (hPz : ∀ p, p ∉ T → (nonOrthGraph (starDecompA L a b c)).Adj p z) :
    ∃ x₀ y₀ : starDecompA L a b c, y₀ ≠ x₀ ∧
      ∀ w : starDecompA L a b c, ¬ (nonOrthGraph (starDecompA L a b c)).Adj x₀ w := by
  classical
  obtain ⟨hu_self, hu_pair, _, hsum_eq, hinner_T⟩ := hu
  let A := starDecompA L a b c; let G := nonOrthGraph A
  obtain ⟨x, y, hxy, hT_er⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hzT, hT.card_eq])
  have hx_m := Finset.mem_erase.mp (hT_er ▸ Finset.mem_insert_self _ _)
  have hy_m := Finset.mem_erase.mp (hT_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hTeq : T = {x, y, z} := eq_triple_of_card3 hT.card_eq hx_m.2 hy_m.2 hzT hxy hx_m.1 hy_m.1
  have htriad_third {s₁ s₂ : A} (hne : s₁ ≠ s₂) (hna : ¬ G.Adj s₁ s₂) :
      ∃ s₃ : A, s₃ ≠ s₁ ∧ s₃ ≠ s₂ ∧ ¬ G.Adj s₁ s₃ ∧ ¬ G.Adj s₂ s₃ ∧
        u s₁ + u s₂ + u s₃ = ∑ w ∈ T, u w := by
    obtain ⟨T', ⟨hs₁, hs₂⟩, _⟩ := existsUnique_triad_of_compl_adj hL hS hsub hne hna
    obtain ⟨s₃, ⟨hs₃, hs₃₁, hs₃₂⟩, _⟩ := existsUnique_third T'.2.card_eq hs₁ hs₂ hne
    have hT'eq := eq_triple_of_card3 T'.2.card_eq hs₁ hs₂ hs₃ hne hs₃₁.symm hs₃₂.symm
    exact ⟨s₃, hs₃₁, hs₃₂, not_adj_of_compl_adj (T'.2.isClique hs₁ hs₃ hs₃₁.symm),
      not_adj_of_compl_adj (T'.2.isClique hs₂ hs₃ hs₃₂.symm),
      by rw [← sum_triple hne hs₃₁.symm hs₃₂.symm, ← hT'eq]; exact hsum_eq T'.1 T T'.2 hT⟩
  have htwo : (∀ p, p ∉ T → G.Adj p x) ∨ (∀ p, p ∉ T → G.Adj p y) := by
    by_contra hno; push Not at hno; obtain ⟨⟨p, hpT, hnapx⟩, ⟨q, hqT, hnaqy⟩⟩ := hno
    have hpx : p ≠ x := fun h ↦ hpT (h ▸ hx_m.2)
    have hqy : q ≠ y := fun h ↦ hqT (h ▸ hy_m.2); have hqz : q ≠ z := fun h ↦ hqT (h ▸ hzT)
    obtain ⟨p', hp'x, _, hnxp', hnpp', hsum1⟩ := htriad_third hpx.symm (fun h ↦ hnapx h.symm)
    have hp'T : p' ∉ T := fun h ↦ hp'x ((weak_gq_of_triad_subtype hL hS hsub hT hpT).unique
      ⟨h, hnpp'⟩ ⟨hx_m.2, hnapx⟩)
    have hqp : q ≠ p := fun h ↦ hxy.symm
      ((weak_gq_of_triad_subtype hL hS hsub hT hqT).unique ⟨hy_m.2, hnaqy⟩ ⟨hx_m.2, h ▸ hnapx⟩)
    have hqp' : q ≠ p' := fun h ↦ hxy.symm ((weak_gq_of_triad_subtype hL hS hsub hT hqT).unique
      ⟨hy_m.2, hnaqy⟩ ⟨hx_m.2, fun h' ↦ hnxp' (h ▸ h'.symm)⟩)
    have hinner_half : ⟪u q, u p⟫_ℝ + ⟪u q, u p'⟫_ℝ = 1 / 2 := by
      rw [hTeq, sum_triple hxy hx_m.1 hy_m.1, add_assoc, add_assoc] at hsum1
      rw [← inner_add_right, add_left_cancel hsum1, inner_add_right, (hu_pair q y hqy).1 hnaqy,
        (hu_pair q z hqz).2 (hPz q hqT)]; ring
    have hstep (p₀ : A) (hqp₀ : q ≠ p₀) (hna₀ : ¬ G.Adj q p₀) (hp₀T : p₀ ∉ T)
        (hp₀x : ¬ G.Adj p₀ x) : False := by
      obtain ⟨r, hrq, hrp₀, hnaqr, hnapr, hsumr⟩ := htriad_third hqp₀ hna₀
      have hp₀z : p₀ ≠ z := fun h ↦ hp₀T (h ▸ hzT)
      have hrz_in : ⟪u z, u r⟫_ℝ = 0 := by
        have h1 := hinner_T T hT z; rw [← hsumr, inner_add_right, inner_add_right,
          (hu_pair z q hqz.symm).2 (hPz q hqT).symm,
          (hu_pair z p₀ hp₀z.symm).2 (hPz p₀ hp₀T).symm] at h1; linarith
      have hrz : r ≠ z := fun h ↦ by rw [h, hu_self] at hrz_in; norm_num at hrz_in
      have hnarz : ¬ G.Adj r z := fun h ↦ by have := (hu_pair z r hrz.symm).2 h.symm; linarith
      have hrx : r ≠ x := fun h ↦ hxy.symm ((weak_gq_of_triad_subtype hL hS hsub hT hqT).unique
        ⟨hy_m.2, hnaqy⟩ ⟨hx_m.2, h ▸ hnaqr⟩)
      have hry : r ≠ y := fun h ↦ hxy ((weak_gq_of_triad_subtype hL hS hsub hT hp₀T).unique
        ⟨hx_m.2, hp₀x⟩ ⟨hy_m.2, h ▸ hnapr⟩)
      exact hnarz (hPz r (by simp [hTeq, hrx, hry, hrz]))
    by_cases h1 : G.Adj q p
    · rw [(hu_pair q p hqp).2 h1] at hinner_half
      exact hstep p' hqp' (fun h ↦ by have := (hu_pair q p' hqp').2 h; linarith) hp'T
        (fun h ↦ hnxp' h.symm)
    · exact hstep p hqp h1 hpT hnapx
  have hiso_of {u₀ w₁ w₂ : A} (hu₀ : u₀ ∈ T) (hw₁ : w₁ ∈ T) (hw₂ : w₂ ∈ T) (h01 : u₀ ≠ w₁)
      (h02 : u₀ ≠ w₂) (h12 : w₁ ≠ w₂) (hPw₁ : ∀ p ∉ T, G.Adj p w₁) (hPw₂ : ∀ p ∉ T, G.Adj p w₂)
      (w : A) : ¬ G.Adj u₀ w := by
    by_cases hwu : w = u₀; · subst hwu; exact G.loopless.irrefl _
    by_cases hww₁ : w = w₁; · subst hww₁; exact not_adj_of_compl_adj (hT.isClique hu₀ hw₁ h01)
    by_cases hww₂ : w = w₂; · subst hww₂; exact not_adj_of_compl_adj (hT.isClique hu₀ hw₂ h02)
    have hT_eq' := eq_triple_of_card3 hT.card_eq hu₀ hw₁ hw₂ h01 h02 h12
    have hw_not : w ∉ T := by simp [hT_eq', hwu, hww₁, hww₂]
    obtain ⟨q, ⟨hqT, hnaq⟩, _⟩ := weak_gq_of_triad_subtype hL hS hsub hT hw_not
    rw [hT_eq'] at hqT; simp only [Finset.mem_insert, Finset.mem_singleton] at hqT
    rcases hqT with rfl | rfl | rfl
    exacts [fun hadj ↦ hnaq hadj.symm, absurd (hPw₁ w hw_not) hnaq, absurd (hPw₂ w hw_not) hnaq]
  rcases htwo with hPx | hPy
  exacts [⟨y, x, hxy, hiso_of hy_m.2 hx_m.2 hzT hxy.symm hy_m.1 hx_m.1 hPx hPz⟩,
    ⟨x, y, hxy.symm, hiso_of hx_m.2 hy_m.2 hzT hxy hx_m.1 hy_m.1 hPy hPz⟩]

private lemma iso_cocktailPartyPlusIso_of_isolated {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L)
    {u : starDecompA L a b c → E} (hu : TriadGeom (starDecompA L a b c) u)
    (x₀ y₀ : starDecompA L a b c) (hy₀x₀ : y₀ ≠ x₀)
    (hiso : ∀ w : starDecompA L a b c, ¬ (nonOrthGraph (starDecompA L a b c)).Adj x₀ w) :
    ∃ m ≥ 1, Nonempty (nonOrthGraph (starDecompA L a b c) ≃g cocktailPartyPlusIso m) := by
  classical
  obtain ⟨_, hu_pair, hu_eq, _, hinner_T⟩ := hu
  let A := starDecompA L a b c; let G := nonOrthGraph A; let B := {w : A // w ≠ x₀}
  have hpartner (w : B) : ∃! w' : B, w' ≠ w ∧ ¬ G.Adj w.1 w'.1 := by
    obtain ⟨T, ⟨hxT, hwT⟩, hTu⟩ := existsUnique_triad_of_compl_adj hL hS hsub w.2.symm (hiso w.1)
    obtain ⟨p, ⟨hpT, hpx, hpw⟩, _⟩ := existsUnique_third T.2.card_eq hxT hwT w.2.symm
    refine ⟨⟨p, hpx⟩, ⟨fun h ↦ hpw (congrArg Subtype.val h),
      not_adj_of_compl_adj (T.2.isClique hwT hpT hpw.symm)⟩, fun q ⟨hqw, hna⟩ ↦ ?_⟩
    have hwq_ne : w.1 ≠ q.1 := fun h ↦ hqw (Subtype.ext h.symm)
    obtain ⟨T', ⟨hwT', hqT'⟩, _⟩ := existsUnique_triad_of_compl_adj hL hS hsub hwq_ne hna
    obtain ⟨r, ⟨hrT', hrw, hrq⟩, _⟩ := existsUnique_third T'.2.card_eq hwT' hqT' hwq_ne
    have hrx_in : ⟪u x₀, u r⟫_ℝ = 1 := by
      have h1 := hinner_T T'.1 T'.2 x₀
      rw [eq_triple_of_card3 T'.2.card_eq hwT' hqT' hrT' hwq_ne hrw.symm hrq.symm,
        sum_triple hwq_ne hrw.symm hrq.symm, inner_add_right, inner_add_right,
        (hu_pair x₀ w.1 w.2.symm).1 (hiso w.1), (hu_pair x₀ q.1 q.2.symm).1 (hiso q.1)] at h1
      linarith
    have hT'T : T' = T := hTu T' ⟨(hu_eq x₀ r hrx_in).symm ▸ hrT', hwT'⟩
    exact Subtype.ext ((existsUnique_third T.2.card_eq hxT hwT w.2.symm).unique
      ⟨hT'T ▸ hqT', q.2, fun h ↦ hqw (Subtype.ext h)⟩ ⟨hpT, hpx, hpw⟩)
  let σ : B → B := fun w ↦ (hpartner w).choose
  have hσ_spec (w : B) : σ w ≠ w ∧ ¬ G.Adj w.1 (σ w).1 := (hpartner w).choose_spec.1
  have hσ_uniq {w₁ w₂ : B} (hne : w₂ ≠ w₁) (hna : ¬ G.Adj w₁.1 w₂.1) : w₂ = σ w₁ :=
    (hpartner w₁).choose_spec.2 w₂ ⟨hne, hna⟩
  have hσ_inv (w : B) : σ (σ w) = w :=
    (hσ_uniq (hσ_spec w).1.symm (fun h ↦ (hσ_spec w).2 h.symm)).symm
  let eB := Fintype.equivFin B
  let R : Finset B := Finset.univ.filter fun w ↦ eB w < eB (σ w)
  have hR_pair (w : B) : w ∈ R ∨ σ w ∈ R := by
    rcases lt_trichotomy (eB w) (eB (σ w)) with hlt | heq | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · exact absurd (eB.injective heq).symm (hσ_spec w).1
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hσ_inv]; exact hgt⟩)
  have hR_not : ∀ w ∈ R, σ w ∉ R := fun w hw hσw ↦ by
    have h1 := (Finset.mem_filter.mp hw).2; have h2 := (Finset.mem_filter.mp hσw).2
    rw [hσ_inv] at h2; exact lt_asymm h1 h2
  have hm : 1 ≤ R.card := Finset.card_pos.mpr
    ((hR_pair ⟨y₀, hy₀x₀⟩).elim (fun h ↦ ⟨⟨y₀, hy₀x₀⟩, h⟩) (fun h ↦ ⟨σ ⟨y₀, hy₀x₀⟩, h⟩))
  let m := R.card; let eR : R ≃ Fin m := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let ψ : Fin m × Bool → B := fun p ↦ if p.2 then σ (eR.symm p.1).1 else (eR.symm p.1).1
  have hψ_inj : Function.Injective ψ := fun ⟨i, b₁⟩ ⟨j, b₂⟩ hab ↦ by
    dsimp [ψ] at hab; cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hab
    · exact Prod.ext (eR.symm.injective (Subtype.ext hab)) rfl
    · exact absurd (hab ▸ (eR.symm i).2 : σ (eR.symm j).1 ∈ R) (hR_not _ (eR.symm j).2)
    · exact absurd (hab.symm ▸ (eR.symm j).2 : σ (eR.symm i).1 ∈ R) (hR_not _ (eR.symm i).2)
    · have := congrArg σ hab; rw [hσ_inv, hσ_inv] at this
      exact Prod.ext (eR.symm.injective (Subtype.ext this)) rfl
  have hψ_surj : Function.Surjective ψ := fun w ↦ by
    by_cases hw : w ∈ R
    · exact ⟨(eR ⟨w, hw⟩, false), by dsimp [ψ]; simp⟩
    · exact ⟨(eR ⟨σ w, (hR_pair w).resolve_left hw⟩, true), by dsimp [ψ]; simp [hσ_inv]⟩
  let eProd := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let eAll : (Fin m × Bool) ⊕ Unit ≃ A :=
    { toFun := Sum.elim (fun p ↦ (eProd p).1) (fun _ ↦ x₀)
      invFun := fun w ↦ if h : w = x₀ then Sum.inr () else Sum.inl (eProd.symm ⟨w, h⟩)
      left_inv := fun q ↦ by
        rcases q with q | ⟨⟩
        · dsimp only [Sum.elim_inl]
          split_ifs with h
          · exact absurd h (eProd q).2
          · exact congrArg Sum.inl (by simp)
        · simp
      right_inv := fun w ↦ by by_cases h : w = x₀ <;> simp [h] }
  have hσ_flip (i : Fin m) (b : Bool) : σ (eProd (i, b)) = eProd (i, !b) := by
    change σ (ψ (i, b)) = ψ (i, !b); cases b with | false => rfl | true => exact hσ_inv _
  refine ⟨m, hm, ⟨({ toEquiv := eAll, map_rel_iff' := fun {p q} ↦ ?_ } :
    cocktailPartyPlusIso m ≃g G).symm⟩⟩
  rcases p with ⟨i, b₁⟩ | ⟨⟩ <;> rcases q with ⟨j, b₂⟩ | ⟨⟩
  · change G.Adj (eProd (i, b₁)).1 (eProd (j, b₂)).1 ↔ _
    rw [cocktailPartyPlusIso_adj_inl_inl]
    refine ⟨fun hadj hij ↦ ?_, fun hij ↦ by_contra fun hna ↦ ?_⟩
    · subst hij; by_cases hb : b₁ = b₂
      · subst hb; exact G.loopless.irrefl _ hadj
      · have hb' : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp at hb ⊢
        subst hb'; rw [← hσ_flip i b₁] at hadj; exact (hσ_spec (eProd (i, b₁))).2 hadj
    · have hσe := hσ_uniq (fun h ↦ hij (congrArg Prod.fst (eProd.injective h)).symm) hna
      rw [hσ_flip i b₁] at hσe; exact hij (congrArg Prod.fst (eProd.injective hσe)).symm
  · exact iff_of_false (fun h ↦ hiso _ h.symm) (not_cocktailPartyPlusIso_adj_inr_right _ _ _)
  · exact iff_of_false (hiso _) (not_cocktailPartyPlusIso_adj_inr_left _ _ _)
  · exact iff_of_false (G.loopless.irrefl x₀) (not_cocktailPartyPlusIso_adj_inr_left _ _ _)

/-- Pairwise mutual exclusivity of the five graph families for any finite simple graph `G`. -/
theorem graph_five_families_exclusive {V : Type*} [Fintype V] (G : SimpleGraph V) :
    let P : Fin 5 → Prop := ![
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))),
      ∃ m ≥ 1, Nonempty (G ≃g cocktailPartyPlusIso m),
      Nonempty (G ≃g grid3x3Graph),
      Nonempty (G ≃g srg15Graph),
      Nonempty (G ≃g schlafliGraphᶜ)]
    ∀ i j : Fin 5, P i → P j → i = j := by
  classical
  intro P i j hi hj
  wlog hij : i < j
  · rcases lt_trichotomy i j with h | rfl | h
    exacts [absurd h hij, rfl, (this G j i hj hi h).symm]
  have htop : P 0 → ∀ u v : V, u ≠ v → G.Adj u v := fun ⟨e⟩ u v huv ↦
    e.map_rel_iff.mp ((SimpleGraph.top_adj (e u) (e v)).mpr (e.injective.ne huv))
  have hiso_v : P 1 → ∃ u : V, (∀ v : V, ¬ G.Adj u v) ∧ ∃ v : V, v ≠ u := by
    rintro ⟨m, hm, ⟨e⟩⟩
    refine ⟨e.symm (Sum.inr ()), fun v hadj ↦ ?_,
      e.symm (Sum.inl (⟨0, hm⟩, false)), e.symm.injective.ne (by simp)⟩
    have hadj' := e.map_rel_iff.mpr hadj; rw [e.apply_symm_apply] at hadj'
    exact not_cocktailPartyPlusIso_adj_inr_left m () (e v) hadj'
  have hsrg_props : ∀ {W : Type} [Fintype W] {H : SimpleGraph W} {n k ℓ μ : ℕ},
      [DecidableRel H.Adj] → H.IsSRGWith n k ℓ μ → 1 ≤ k → k + 1 < n → Nonempty (G ≃g H) →
      Fintype.card V = n ∧ (∀ u : V, ∃ v : V, G.Adj u v) ∧ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    intro W _ H n k ℓ μ _ hH hk hkn ⟨e⟩
    have hdeg (u : V) : ∃ v : V, G.Adj u v := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        rw [card_neighborFinset_eq_degree, hH.regular (e u)]; omega :
        0 < (H.neighborFinset (e u)).card)
      exact ⟨e.symm w, e.map_rel_iff.mp (by simpa using (mem_neighborFinset H (e u) w).mp hw)⟩
    obtain ⟨w₁, w₂, hw, hna⟩ := exists_non_adj_of_isSRGWith hH hkn
    exact ⟨(Fintype.card_congr e.toEquiv).trans hH.card, hdeg, e.symm w₁, e.symm w₂,
      e.symm.injective.ne hw, fun h ↦ hna (by simpa using e.symm.map_rel_iff.mp h)⟩
  have h2 := hsrg_props isSRGWith_grid3x3Graph (by decide) (by decide)
  have h3 := hsrg_props isSRGWith_srg15Graph (by decide) (by decide)
  have h4 := hsrg_props isSRGWith_schlafliGraph_compl (by decide) (by decide)
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd hij (by decide) | (exfalso; dsimp only [P] at hi hj)
  · obtain ⟨u, hu, v, hvu⟩ := hiso_v hj; exact hu v (htop hi u v hvu.symm)
  · obtain ⟨_, _, u, v, huv, hna⟩ := h2 hj; exact hna (htop hi u v huv)
  · obtain ⟨_, _, u, v, huv, hna⟩ := h3 hj; exact hna (htop hi u v huv)
  · obtain ⟨_, _, u, v, huv, hna⟩ := h4 hj; exact hna (htop hi u v huv)
  · obtain ⟨u, hu, _⟩ := hiso_v hi; obtain ⟨v, hv⟩ := (h2 hj).2.1 u; exact hu v hv
  · obtain ⟨u, hu, _⟩ := hiso_v hi; obtain ⟨v, hv⟩ := (h3 hj).2.1 u; exact hu v hv
  · obtain ⟨u, hu, _⟩ := hiso_v hi; obtain ⟨v, hv⟩ := (h4 hj).2.1 u; exact hu v hv
  · have := (h2 hi).1; have := (h3 hj).1; omega
  · have := (h2 hi).1; have := (h4 hj).1; omega
  · have := (h3 hi).1; have := (h4 hj).1; omega

/-- Complete classification of `nonOrthGraph (starDecompA L a b c)`: for any finite star-closed
line system `L` containing `{a, b, c}`, `nonOrthGraph (starDecompA L a b c)` is isomorphic to
**exactly one** of `⊤ : SimpleGraph (Fin A.card)` (`K_{n-2}`), `cocktailPartyPlusIso m` (`m ≥ 1`),
`grid3x3Graph`, `srg15Graph`, or `schlafliGraphᶜ`. -/
theorem classify_nonOrthGraph_decompA {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    let A := starDecompA L a b c
    let G := nonOrthGraph A
    (Nonempty (G ≃g (⊤ : SimpleGraph (Fin A.card))) ∨
      (∃ m ≥ 1, Nonempty (G ≃g cocktailPartyPlusIso m)) ∨
      Nonempty (G ≃g grid3x3Graph) ∨
      Nonempty (G ≃g srg15Graph) ∨
      Nonempty (G ≃g schlafliGraphᶜ)) ∧
    (∀ i j : Fin 5,
      let P : Fin 5 → Prop := ![
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin A.card))),
        ∃ m ≥ 1, Nonempty (G ≃g cocktailPartyPlusIso m),
        Nonempty (G ≃g grid3x3Graph),
        Nonempty (G ≃g srg15Graph),
        Nonempty (G ≃g schlafliGraphᶜ)]
      P i → P j → i = j) := by
  classical
  intro A G
  refine ⟨?_, ?_⟩
  · by_cases htop : ∀ x y : A, x ≠ y → G.Adj x y
    · left; let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
      let e : G ≃g (⊤ : SimpleGraph (Fin A.card)) :=
        { toEquiv := eA
          map_rel_iff' := by
            intro x y; rw [SimpleGraph.top_adj]
            exact ⟨fun h ↦ htop x y (fun hxy ↦ h (congrArg eA hxy)),
              fun h ↦ eA.injective.ne (G.ne_of_adj h)⟩ }
      exact ⟨e⟩
    push Not at htop; obtain ⟨x₀, y₀, hx₀y₀, hna₀⟩ := htop
    obtain ⟨u, hu⟩ := triad_geom hL hS hsub
    by_cases hAll : ∀ T : Finset A, Gᶜ.IsNClique 3 T → ∀ v ∈ T, ∃ p : A, p ∉ T ∧ ¬ G.Adj p v
    · right; right
      let blocks : {T : Finset A // Gᶜ.IsNClique 3 T} → Finset A := Subtype.val
      have hconn : G.Connected := by
        have : Nonempty A := ⟨x₀⟩
        refine ⟨fun u₁ v₁ ↦ ?_⟩
        by_cases huv : u₁ = v₁; · subst huv; exact Reachable.refl u₁
        by_cases hadj : G.Adj u₁ v₁; · exact hadj.reachable
        obtain ⟨T, ⟨huT, hvT⟩, _⟩ := existsUnique_triad_of_compl_adj hL hS hsub huv hadj
        obtain ⟨w, ⟨hwT, hwu, hwv⟩, _⟩ := existsUnique_third T.2.card_eq huT hvT huv
        obtain ⟨p, hpT, hnapw⟩ := hAll T.1 T.2 w hwT
        have hpu : G.Adj p u₁ := by_contra fun h ↦ hwu.symm
          ((weak_gq_of_triad_subtype hL hS hsub T.2 hpT).unique ⟨huT, h⟩ ⟨hwT, hnapw⟩)
        have hpv : G.Adj p v₁ := by_contra fun h ↦ hwv.symm
          ((weak_gq_of_triad_subtype hL hS hsub T.2 hpT).unique ⟨hvT, h⟩ ⟨hwT, hnapw⟩)
        exact hpu.symm.reachable.trans hpv.reachable
      have hpen_adj : ∀ u₁ v₁ : A, G.Adj u₁ v₁ →
          (pointPencil blocks u₁).card = (pointPencil blocks v₁).card := by
        have hle (u₁ v₁ : A) (huv : G.Adj u₁ v₁) :
            (pointPencil blocks u₁).card ≤ (pointPencil blocks v₁).card := by
          have hstep : ∀ T ∈ pointPencil blocks u₁, ∃ T' ∈ pointPencil blocks v₁,
              ∃ w ∈ T.1, w ∈ T'.1 ∧ ¬ G.Adj v₁ w ∧ ¬ G.Adj u₁ w := fun T hT ↦ by
            have huT : u₁ ∈ T.1 := (mem_pointPencil blocks).mp hT
            have hvT : v₁ ∉ T.1 := fun hv ↦ not_adj_of_compl_adj (T.2.isClique huT hv huv.ne) huv
            obtain ⟨w, ⟨hwT, hnavw⟩, _⟩ := weak_gq_of_triad_subtype hL hS hsub T.2 hvT
            have hvw : v₁ ≠ w := fun h ↦ hvT (h ▸ hwT)
            have hwu : u₁ ≠ w := fun h ↦ hnavw (by subst h; exact huv.symm)
            obtain ⟨T', ⟨hvT', hwT'⟩, _⟩ := existsUnique_triad_of_compl_adj hL hS hsub hvw hnavw
            exact ⟨T', (mem_pointPencil blocks).mpr hvT', w, hwT, hwT', hnavw,
              not_adj_of_compl_adj (T.2.isClique huT hwT hwu)⟩
          rw [← Fintype.card_coe (pointPencil blocks u₁),
            ← Fintype.card_coe (pointPencil blocks v₁)]
          refine Fintype.card_le_of_injective (fun T : pointPencil blocks u₁ ↦
            ⟨(hstep T.1 T.2).choose, (hstep T.1 T.2).choose_spec.1⟩) fun T₁ T₂ heq ↦
              Subtype.ext ?_
          have heq' : (hstep T₁.1 T₁.2).choose = (hstep T₂.1 T₂.2).choose :=
            congrArg Subtype.val heq
          obtain ⟨hv1, w₁, hw1T, hw1', _, hnau1⟩ := (hstep T₁.1 T₁.2).choose_spec
          obtain ⟨_, w₂, hw2T, hw2', _, hnau2⟩ := (hstep T₂.1 T₂.2).choose_spec
          set T' := (hstep T₁.1 T₁.2).choose
          have hu_not : u₁ ∉ T'.1 := fun hu' ↦ not_adj_of_compl_adj
            (T'.2.isClique hu' ((mem_pointPencil blocks).mp hv1) huv.ne) huv
          have hw12 : w₁ = w₂ := (weak_gq_of_triad_subtype hL hS hsub T'.2 hu_not).unique
            ⟨hw1', hnau1⟩ ⟨heq' ▸ hw2', hnau2⟩
          exact (existsUnique_triad_of_compl_adj hL hS hsub
            (fun h : u₁ = w₁ ↦ hu_not (h ▸ hw1')) hnau1).unique
            ⟨(mem_pointPencil blocks).mp T₁.2, hw1T⟩
            ⟨(mem_pointPencil blocks).mp T₂.2, hw12 ▸ hw2T⟩
        exact fun u₁ v₁ huv ↦ le_antisymm (hle u₁ v₁ huv) (hle v₁ u₁ huv.symm)
      have hpen_reach : ∀ {u₁ v₁ : A}, G.Walk u₁ v₁ →
          (pointPencil blocks u₁).card = (pointPencil blocks v₁).card := by
        intro u₁ v₁ wk; induction wk with | nil => rfl | cons hab _ ih => rw [hpen_adj _ _ hab, ih]
      have hpen_const (v₁ : A) : (pointPencil blocks v₁).card = (pointPencil blocks x₀).card := by
        obtain ⟨wk⟩ := hconn.preconnected v₁ x₀; exact hpen_reach wk
      obtain ⟨T₀, ⟨hx₀T₀, _⟩, _⟩ := existsUnique_triad_of_compl_adj hL hS hsub hx₀y₀ hna₀
      obtain ⟨p₀, hp₀T₀, hnapx₀⟩ := hAll T₀.1 T₀.2 x₀ hx₀T₀
      obtain ⟨T₁, ⟨hx₀T₁, hp₀T₁⟩, _⟩ := existsUnique_triad_of_compl_adj hL hS hsub
        (fun h ↦ hp₀T₀ (by subst h; exact hx₀T₀)) (fun h ↦ hnapx₀ h.symm)
      have hcard2 : 2 ≤ (pointPencil blocks x₀).card := Finset.one_lt_card.mpr
        ⟨T₀, (mem_pointPencil blocks).mpr hx₀T₀, T₁, (mem_pointPencil blocks).mpr hx₀T₁,
          fun h ↦ hp₀T₀ (h ▸ hp₀T₁)⟩
      let t := (pointPencil blocks x₀).card - 1; have ht : 1 ≤ t := by omega
      have hQ : IsGeneralizedQuadrangle blocks 2 t := by
        refine ⟨⟨T₀, Finset.mem_univ _⟩, fun T ↦ T.2.card_eq, fun v ↦ by rw [hpen_const v]; omega,
          fun T₁ T₂ hne x hx y hy ↦ by_contra fun hxy ↦
            hne ((existsUnique_triad_of_compl_adj hL hS hsub hxy
              (not_adj_of_compl_adj (T₁.2.isClique hx.1 hy.1 hxy))).unique
              ⟨hx.1, hy.1⟩ ⟨hx.2, hy.2⟩), fun p T hp ↦ ?_⟩
        have hcol_iff (q : A) (hq : q ∈ T.1) : Collinear blocks p q ↔ ¬ G.Adj p q := by
          have hpq : p ≠ q := fun h ↦ hp (h ▸ hq)
          refine ⟨fun ⟨T', hpT', hqT'⟩ ↦ not_adj_of_compl_adj (T'.2.isClique hpT' hqT' hpq),
            fun hna ↦ ?_⟩
          obtain ⟨T', hT', _⟩ := existsUnique_triad_of_compl_adj hL hS hsub hpq hna
          exact ⟨T', hT'.1, hT'.2⟩
        obtain ⟨q, ⟨hqT, hna⟩, huniq⟩ := weak_gq_of_triad_subtype hL hS hsub T.2 hp
        exact ⟨q, ⟨hqT, (hcol_iff q hqT).mpr hna⟩,
          fun w ⟨hwT, hcol⟩ ↦ huniq w ⟨hwT, (hcol_iff w hwT).mp hcol⟩⟩
      have hcol_eq : collinearityGraph blocks = Gᶜ := by
        ext u₁ v₁; rw [collinearityGraph_adj, SimpleGraph.compl_adj]
        refine and_congr_right fun huv ↦ ⟨fun ⟨T, huT, hvT⟩ ↦
          not_adj_of_compl_adj (T.2.isClique huT hvT huv), fun hna ↦ ?_⟩
        obtain ⟨T, hT, _⟩ := existsUnique_triad_of_compl_adj hL hS hsub huv hna
        exact ⟨T, hT.1, hT.2⟩
      have hH : Gᶜ.IsSRGWith (3 * (2 * t + 1)) (2 * (t + 1)) 1 (t + 1) :=
        (SimpleGraph.Iso.isSRGWith_iff ⟨Equiv.refl A, by simp [hcol_eq]⟩).mpr
          (isSRGWith_collinearityGraph blocks 2 t)
      have ht4 := higman_bound_of_gq2t ht hH; have hdvd := krein_divisibility_of_gq2t ht hH
      have hGc_to_G : ∀ {n k ℓ μ}, Gᶜ.IsSRGWith n k ℓ μ →
          G.IsSRGWith n (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) := fun h ↦
        (SimpleGraph.Iso.isSRGWith_iff (φ := (⟨Equiv.refl A, by simp⟩ : Gᶜᶜ ≃g G))).mp h.compl
      rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with ht1 | ht2 | ht3 | ht4'
      · left; rw [ht1] at hH; exact srg_9_4_1_2_unique (by simpa using hGc_to_G hH)
      · right; left; rw [ht2] at hH; exact srg_15_8_4_4_unique (by simpa using hGc_to_G hH)
      · exfalso; rw [ht3] at hdvd; norm_num at hdvd
      · right; right; rw [ht4'] at hH; exact srg_27_16_10_8_unique (by simpa using hGc_to_G hH)
    · right; left; push Not at hAll
      obtain ⟨T, hT, v, hvT, hPv⟩ := hAll
      obtain ⟨u₀, w₀, hw₀u₀, hiso⟩ := isolated_of_empty_piece hL hS hsub hu hT hvT hPv
      exact iso_cocktailPartyPlusIso_of_isolated hL hS hsub hu u₀ w₀ hw₀u₀ hiso
  · have h := graph_five_families_exclusive G; rw [Fintype.card_coe] at h; exact h

end DecompAClassification

/-! ### 3. Maximal Independent Sets and Generalized Quadrangles Corollary -/

section MaximalIndependentSets

private lemma maximal_isIndepSet_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : Maximal G.IsIndepSet S ↔ Maximal H.IsIndepSet (e '' S) := by
  have hind (T : Set V) : G.IsIndepSet T ↔ H.IsIndepSet (e '' T) :=
    ⟨fun hT a ⟨x, hx, hx'⟩ b ⟨y, hy, hy'⟩ hxy hadj ↦ by
        subst hx' hy'
        exact hT hx hy (fun h ↦ hxy (congrArg e h)) (e.map_rel_iff.mp hadj),
     fun hT x hx y hy hxy hadj ↦ hT (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy)
       (e.injective.ne hxy) (e.map_rel_iff.mpr hadj)⟩
  rw [SimpleGraph.isMaximalIndepSet_iff, SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨(hind S).mp hS, fun T hT hsub ↦ ?_⟩,
    fun ⟨hS, hmax⟩ ↦ ⟨(hind S).mpr hS, fun T hT hsub ↦ ?_⟩⟩
  · have hT' : G.IsIndepSet (e.symm '' T) := (hind _).mpr (by
      rwa [Set.image_image, show (fun x : W ↦ e (e.symm x)) '' T = T by ext y; simp])
    have heq := hmax _ hT' (fun x hx ↦ ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩)
    exact fun y hy ↦ ⟨e.symm y, heq ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  · have heq := hmax _ ((hind T).mp hT) (Set.image_mono hsub)
    exact fun x hx ↦ let ⟨y, hyS, hyx⟩ := heq ⟨x, hx, rfl⟩; (e.injective hyx) ▸ hyS

/-- For `Nonempty V`, the maximal independent sets of any graph isomorphic to
`⊤ : SimpleGraph (Fin (Fintype.card V))` are precisely the singletons `{x}`. -/
theorem maximal_isIndepSet_of_iso_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : Nonempty V) (e : G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) (S : Set V) :
    Maximal G.IsIndepSet S ↔ ∃ x : V, S = {x} := by
  rw [maximal_isIndepSet_iso_iff e S, maximal_isIndepSet_completeGraph_iff
    (Fintype.card_pos_iff.mpr hne)]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, ?_⟩, fun ⟨x, hx⟩ ↦ hx ▸ ⟨e x, Set.image_singleton⟩⟩
  ext x; rw [e.injective.mem_set_image.symm, hy, Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h ▸ (e.symm_apply_apply x).symm, fun h ↦ h ▸ e.apply_symm_apply y⟩

private def triadModel (m : ℕ) (i : Fin m) : Finset ((Fin m × Bool) ⊕ Unit) :=
  {Sum.inl (i, false), Sum.inl (i, true), Sum.inr ()}

private lemma mem_triadModel {m : ℕ} (i : Fin m) (u : (Fin m × Bool) ⊕ Unit) :
    u ∈ triadModel m i ↔ u = Sum.inl (i, false) ∨ u = Sum.inl (i, true) ∨ u = Sum.inr () := by
  dsimp [triadModel]; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma cocktailPartyPlusIso_triads (m : ℕ) :
    (∀ i : Fin m, (cocktailPartyPlusIso m)ᶜ.IsNClique 3 (triadModel m i)) ∧
    (∀ T : Finset ((Fin m × Bool) ⊕ Unit),
      (cocktailPartyPlusIso m)ᶜ.IsNClique 3 T → ∃! i : Fin m, T = triadModel m i) := by
  have hcard (i) : (triadModel m i).card = 3 := by
    dsimp [triadModel]; exact Finset.card_eq_three.mpr ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  refine ⟨fun i ↦ ⟨fun u hu v hv huv ↦ (SimpleGraph.compl_adj _ _ _).mpr ⟨huv, ?_⟩, hcard i⟩,
    fun T hT ↦ ?_⟩
  · rw [Finset.mem_coe, mem_triadModel] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp
  · have hne1 : ¬ T ⊆ ({Sum.inr ()} : Finset _) := fun h ↦ by
      have := (Finset.card_le_card h).trans (Finset.card_singleton _).le
      rw [hT.card_eq] at this; omega
    obtain ⟨u, huT, hu_not⟩ := Finset.not_subset.mp hne1
    rcases u with ⟨i, b⟩ | ⟨⟩
    · refine ⟨i, Finset.eq_of_subset_of_card_le (fun w hw ↦ (mem_triadModel i w).mpr ?_)
        (by rw [hT.card_eq, hcard i]), fun j hj ↦ ?_⟩
      · rcases w with ⟨k, c⟩ | ⟨⟩
        · have hki : k = i := by_contra fun hne ↦
            ((SimpleGraph.compl_adj _ _ _).mp (hT.isClique hw huT (by simp [hne]))).2
              ((cocktailPartyPlusIso_adj_inl_inl m (k, c) (i, b)).mpr hne)
          subst hki; cases c <;> simp
        · simp
      · rcases (mem_triadModel j (Sum.inl (i, b))).mp (hj ▸ huT) with h | h | h
        exacts [(Prod.mk.inj (Sum.inl.inj h)).1.symm, (Prod.mk.inj (Sum.inl.inj h)).1.symm,
          by simp at h]
    · exact absurd (Finset.mem_singleton.mpr rfl) hu_not

/-- Maximal independent sets and weak generalized quadrangle incidence structure for any graph
isomorphic to `cocktailPartyPlusIso m` (`1 ≤ m`). -/
theorem maximal_isIndepSet_of_iso_cocktailPartyPlusIso {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) (hiso : Nonempty (G ≃g cocktailPartyPlusIso m))
    [Fintype {T : Finset V // Gᶜ.IsNClique 3 T}] :
    let blocks : {T : Finset V // Gᶜ.IsNClique 3 T} → Finset V := Subtype.val
    Fintype.card V = 2 * m + 1 ∧
    Fintype.card {T : Finset V // Gᶜ.IsNClique 3 T} = m ∧
    (∀ S : Set V, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set V)) ∧
    (Finset.univ : Finset {T : Finset V // Gᶜ.IsNClique 3 T}).Nonempty ∧
    (∀ T, (blocks T).card = 3) ∧
    (∀ ⦃T₁ T₂⦄, T₁ ≠ T₂ → ((blocks T₁ : Set V) ∩ blocks T₂).Subsingleton) ∧
    (∀ x T, x ∉ blocks T → ∃! y, y ∈ blocks T ∧ Collinear blocks x y) ∧
    collinearityGraph blocks = Gᶜ ∧
    (m = 1 → IsGeneralizedQuadrangle blocks 2 0) := by
  classical
  intro blocks
  obtain ⟨e⟩ := hiso; obtain ⟨htm_clique, htm_uniq⟩ := cocktailPartyPlusIso_triads m
  let ec := srgCompl_iso e
  have hcardV : Fintype.card V = 2 * m + 1 := by rw [Fintype.card_congr e.toEquiv]; simp; ring
  let triadV : Fin m → Finset V := fun i ↦ (triadModel m i).map e.symm.toEquiv.toEmbedding
  have hmem_triadV (x i) : x ∈ triadV i ↔ e x ∈ triadModel m i := by
    simp only [triadV, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, e.apply_symm_apply]; exact hy,
      fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
  have htv_clique (i) : Gᶜ.IsNClique 3 (triadV i) :=
    ⟨fun u hu v hv huv ↦ (SimpleGraph.compl_adj G u v).mpr ⟨huv, fun hadj ↦
      ((SimpleGraph.compl_adj _ _ _).mp ((htm_clique i).isClique
        ((hmem_triadV u i).mp hu) ((hmem_triadV v i).mp hv) (e.injective.ne huv))).2
        (e.map_rel_iff.mpr hadj)⟩,
      by rw [Finset.card_map, (htm_clique i).card_eq]⟩
  have htv_uniq (T : {T : Finset V // Gᶜ.IsNClique 3 T}) : ∃! i : Fin m, T.1 = triadV i := by
    let T' := T.1.map e.toEquiv.toEmbedding
    have hT' : (cocktailPartyPlusIso m)ᶜ.IsNClique 3 T' :=
      ⟨fun u hu v hv huv ↦ by
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
        have hne' : u' ≠ v' := fun h ↦ huv (congrArg e h)
        exact (SimpleGraph.compl_adj _ _ _).mpr ⟨huv, fun hadj ↦
          ((SimpleGraph.compl_adj G u' v').mp (T.2.isClique hu' hv' hne')).2
            (e.map_rel_iff.mp hadj)⟩,
        by rw [Finset.card_map, T.2.card_eq]⟩
    obtain ⟨i, hi, huniq⟩ := htm_uniq T' hT'
    refine ⟨i, ?_, fun j hj ↦ huniq j ?_⟩
    · ext x; rw [hmem_triadV, ← hi, Finset.mem_map]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hae⟩ ↦ (e.injective hae) ▸ ha⟩
    · ext y; simp only [T', Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ by rw [← hy]; exact (hmem_triadV x j).mp (hj ▸ hx),
        fun hy ↦ ⟨e.symm y, hj ▸ (hmem_triadV (e.symm y) j).mpr (by simpa using hy),
          e.apply_symm_apply y⟩⟩
  let eTri : Fin m ≃ {T : Finset V // Gᶜ.IsNClique 3 T} :=
    { toFun := fun i ↦ ⟨triadV i, htv_clique i⟩, invFun := fun T ↦ (htv_uniq T).choose
      left_inv := fun i ↦ ((htv_uniq ⟨triadV i, htv_clique i⟩).choose_spec.2 i rfl).symm
      right_inv := fun T ↦ Subtype.ext ((htv_uniq T).choose_spec.1.symm) }
  have hcardT : Fintype.card {T : Finset V // Gᶜ.IsNClique 3 T} = m :=
    (Fintype.card_congr eTri.symm).trans (Fintype.card_fin m)
  have hmax : ∀ S : Set V, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set V) := fun S ↦ by
    rw [maximal_isIndepSet_iso_iff e S, maximal_isIndepSet_cocktailPartyPlusIso_iff hm]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨eTri i, ?_⟩, fun ⟨T, hST⟩ ↦ ?_⟩
    · ext x; rw [e.injective.mem_set_image.symm, hi]
      change _ ↔ x ∈ triadV i; rw [hmem_triadV, mem_triadModel]
      simp [Set.mem_insert_iff, Set.mem_singleton_iff]
    · obtain ⟨i, hi⟩ := (htv_uniq T).exists; refine ⟨i, ?_⟩
      ext y; simp only [hST, blocks, hi, Set.mem_image, Finset.mem_coe, hmem_triadV,
        mem_triadModel, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx,
        fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩
  let x₀ : V := e.symm (Sum.inr ())
  have hx₀_mem (T') : x₀ ∈ blocks T' := by
    obtain ⟨i, hi⟩ := (htv_uniq T').exists
    change x₀ ∈ T'.1; rw [hi, hmem_triadV, mem_triadModel]; simp [x₀]
  have hline_of {x i b} (h : e x = Sum.inl (i, b)) : x ∈ blocks (eTri i) := by
    change x ∈ triadV i; rw [hmem_triadV, h, mem_triadModel]; cases b <;> simp
  have hcol_eq : collinearityGraph blocks = Gᶜ := by
    ext x y; rw [collinearityGraph_adj, SimpleGraph.compl_adj]
    refine and_congr_right fun hxy ↦ ⟨fun ⟨T, hxT, hyT⟩ ↦
      ((SimpleGraph.compl_adj _ _ _).mp (T.2.isClique hxT hyT hxy)).2, fun hna ↦ ?_⟩
    have hna' : ¬ (cocktailPartyPlusIso m).Adj (e x) (e y) :=
      fun h ↦ hna ((e.map_rel_iff (a := x) (b := y)).mp h)
    rcases hx : e x with ⟨i, b₁⟩ | ⟨⟩ <;> rcases hy : e y with ⟨j, b₂⟩ | ⟨⟩
    · have hij : i = j := by_contra fun hne ↦ hna' (by
        rw [hx, hy, cocktailPartyPlusIso_adj_inl_inl]; exact hne)
      subst hij; exact ⟨eTri i, hline_of hx, hline_of hy⟩
    · exact ⟨eTri i, hline_of hx,
        (e.injective (hy.trans (e.apply_symm_apply (Sum.inr ())).symm)) ▸ hx₀_mem (eTri i)⟩
    · exact ⟨eTri j,
        (e.injective (hx.trans (e.apply_symm_apply (Sum.inr ())).symm)) ▸ hx₀_mem (eTri j),
        hline_of hy⟩
    · exact absurd (e.injective (hx.trans hy.symm)) hxy
  have hinter : ∀ ⦃T₁ T₂ : {T : Finset V // Gᶜ.IsNClique 3 T}⦄, T₁ ≠ T₂ →
      ((blocks T₁ : Set V) ∩ blocks T₂).Subsingleton := fun T₁ T₂ hne x hx y hy ↦ by
    obtain ⟨i₁, hi₁⟩ := (htv_uniq T₁).exists; obtain ⟨i₂, hi₂⟩ := (htv_uniq T₂).exists
    have h12 : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext (hi₁.trans (h ▸ hi₂.symm)))
    have hpt (z) (hz : z ∈ blocks T₁ ∧ z ∈ blocks T₂) : e z = Sum.inr () := by
      have hm₁ := (mem_triadModel i₁ (e z)).mp ((hmem_triadV z i₁).mp (hi₁ ▸ hz.1))
      have hm₂ := (mem_triadModel i₂ (e z)).mp ((hmem_triadV z i₂).mp (hi₂ ▸ hz.2))
      rcases hm₁ with h | h | h
      · rcases hm₂ with h' | h' | h'
        · exact absurd (congrArg Prod.fst (Sum.inl.inj (h.symm.trans h'))) h12
        · exact absurd (congrArg Prod.fst (Sum.inl.inj (h.symm.trans h'))) h12
        · exact h'
      · rcases hm₂ with h' | h' | h'
        · exact absurd (congrArg Prod.fst (Sum.inl.inj (h.symm.trans h'))) h12
        · exact absurd (congrArg Prod.fst (Sum.inl.inj (h.symm.trans h'))) h12
        · exact h'
      · exact h
    exact e.injective ((hpt x hx).trans (hpt y hy).symm)
  have hex_col (x T) (hxT : x ∉ blocks T) : ∃! y, y ∈ blocks T ∧ Collinear blocks x y := by
    rcases hx : e x with ⟨i, b⟩ | ⟨⟩
    · exact ⟨x₀, ⟨hx₀_mem T, eTri i, hline_of hx, hx₀_mem (eTri i)⟩,
        fun y ⟨hyT, T'', hxT'', hyT''⟩ ↦
          hinter (fun h ↦ hxT (by subst h; exact hxT'')) ⟨hyT'', hyT⟩ ⟨hx₀_mem T'', hx₀_mem T⟩⟩
    · exact absurd ((e.injective (hx.trans (e.apply_symm_apply (Sum.inr ())).symm)) ▸ hx₀_mem T)
        hxT
  refine ⟨hcardV, hcardT, hmax, ⟨eTri ⟨0, hm⟩, Finset.mem_univ _⟩, fun T ↦ T.2.card_eq,
    hinter, hex_col, hcol_eq, fun hm1 ↦ ⟨⟨eTri ⟨0, hm⟩, Finset.mem_univ _⟩,
      fun T ↦ T.2.card_eq, fun x ↦ ?_, hinter, hex_col⟩⟩
  have hsub1 : (pointPencil blocks x).card ≤ 1 := by
    rw [← hcardT.trans hm1]; exact Finset.card_le_univ _
  have hpos1 : 1 ≤ (pointPencil blocks x).card := by
    rcases hx : e x with ⟨i, b⟩ | ⟨⟩
    · exact Finset.card_pos.mpr ⟨eTri i, (mem_pointPencil blocks).mpr (hline_of hx)⟩
    · exact Finset.card_pos.mpr ⟨eTri ⟨0, hm⟩, (mem_pointPencil blocks).mpr
        ((e.injective (hx.trans (e.apply_symm_apply (Sum.inr ())).symm)) ▸ hx₀_mem _)⟩
  omega

/-- For any finite simple graph `G` whose complement is
`srg(3 * (2 * t + 1), 2 * (t + 1), 1, t + 1)`, the `3`-cliques of `Gᶜ` form a generalized
quadrangle `GQ(2, t)` with `(t + 1) * (2 * t + 1)` lines, collinearity graph `Gᶜ`, and maximal
independent sets of `G` precisely those lines. -/
theorem isGeneralizedQuadrangle_triads_of_compl_isSRGWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} [DecidableRel G.Adj]
    (hGc : Gᶜ.IsSRGWith (3 * (2 * t + 1)) (2 * (t + 1)) 1 (t + 1)) :
    let blocks : {T : Finset V // Gᶜ.IsNClique 3 T} → Finset V := Subtype.val
    IsGeneralizedQuadrangle blocks 2 t ∧ collinearityGraph blocks = Gᶜ ∧
      Fintype.card {T : Finset V // Gᶜ.IsNClique 3 T} = (t + 1) * (2 * t + 1) ∧
      ∀ S : Set V, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set V) := by
  intro blocks
  obtain ⟨hQ, hcol, hcardL⟩ := isGeneralizedQuadrangle_triangles_of_isSRGWith (t := t) hGc
  refine ⟨hQ, hcol, hcardL, fun S ↦ ?_⟩
  rw [show Maximal G.IsIndepSet S ↔ Maximal (collinearityGraph blocks)ᶜ.IsIndepSet S by
    rw [hcol, compl_compl]]
  exact maximal_isIndepSet_collinearityGraph_compl_iff (blocks := blocks) (s := 2) (t := t) S

/-- Maximal independent sets and generalized quadrangle corollary for
`nonOrthGraph (starDecompA L a b c)` across all five cases of `classify_nonOrthGraph_decompA`. -/
theorem maximal_isIndepSet_decompA_gq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c : ℙ ℝ E}
    (hL : IsStarClosed L) (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ L) :
    let A := starDecompA L a b c
    let G := nonOrthGraph A
    (Nonempty (G ≃g (⊤ : SimpleGraph (Fin A.card))) ∧
      (A.Nonempty → ∀ S : Set A, Maximal G.IsIndepSet S ↔ ∃ x : A, S = {x})) ∨
    (∃ m ≥ 1, Nonempty (G ≃g cocktailPartyPlusIso m) ∧ A.card = 2 * m + 1 ∧
      ∀ [Fintype {T : Finset A // Gᶜ.IsNClique 3 T}],
        let blocks : {T : Finset A // Gᶜ.IsNClique 3 T} → Finset A := Subtype.val
        Fintype.card {T : Finset A // Gᶜ.IsNClique 3 T} = m ∧
        (∀ S : Set A, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set A)) ∧
        (Finset.univ : Finset {T : Finset A // Gᶜ.IsNClique 3 T}).Nonempty ∧
        (∀ T, (blocks T).card = 3) ∧
        (∀ ⦃T₁ T₂⦄, T₁ ≠ T₂ → ((blocks T₁ : Set A) ∩ blocks T₂).Subsingleton) ∧
        (∀ x T, x ∉ blocks T → ∃! y, y ∈ blocks T ∧ Collinear blocks x y) ∧
        collinearityGraph blocks = Gᶜ ∧
        (m = 1 → IsGeneralizedQuadrangle blocks 2 0)) ∨
    (Nonempty (G ≃g grid3x3Graph) ∧ A.card = 9 ∧
      ∀ [Fintype {T : Finset A // Gᶜ.IsNClique 3 T}],
        let blocks : {T : Finset A // Gᶜ.IsNClique 3 T} → Finset A := Subtype.val
        IsGeneralizedQuadrangle blocks 2 1 ∧ collinearityGraph blocks = Gᶜ ∧
        Fintype.card {T : Finset A // Gᶜ.IsNClique 3 T} = 6 ∧
        ∀ S : Set A, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set A)) ∨
    (Nonempty (G ≃g srg15Graph) ∧ A.card = 15 ∧
      ∀ [Fintype {T : Finset A // Gᶜ.IsNClique 3 T}],
        let blocks : {T : Finset A // Gᶜ.IsNClique 3 T} → Finset A := Subtype.val
        IsGeneralizedQuadrangle blocks 2 2 ∧ collinearityGraph blocks = Gᶜ ∧
        Fintype.card {T : Finset A // Gᶜ.IsNClique 3 T} = 15 ∧
        ∀ S : Set A, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set A)) ∨
    (Nonempty (G ≃g schlafliGraphᶜ) ∧ A.card = 27 ∧
      ∀ [Fintype {T : Finset A // Gᶜ.IsNClique 3 T}],
        let blocks : {T : Finset A // Gᶜ.IsNClique 3 T} → Finset A := Subtype.val
        IsGeneralizedQuadrangle blocks 2 4 ∧ collinearityGraph blocks = Gᶜ ∧
        Fintype.card {T : Finset A // Gᶜ.IsNClique 3 T} = 45 ∧
        ∀ S : Set A, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set A)) := by
  classical
  intro A G
  have hcompl_srg : ∀ {n k ℓ μ : ℕ}, G.IsSRGWith n k ℓ μ →
      Gᶜ.IsSRGWith n (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) := fun h ↦
    (SimpleGraph.Iso.isSRGWith_iff (φ := (⟨Equiv.refl A, by simp⟩ : Gᶜ ≃g Gᶜ))).mp h.compl
  have htri : ∀ {t : ℕ},
      Gᶜ.IsSRGWith (3 * (2 * t + 1)) (2 * (t + 1)) 1 (t + 1) →
      ∀ [Fintype {T : Finset A // Gᶜ.IsNClique 3 T}],
        let blocks : {T : Finset A // Gᶜ.IsNClique 3 T} → Finset A := Subtype.val
        IsGeneralizedQuadrangle blocks 2 t ∧ collinearityGraph blocks = Gᶜ ∧
        Fintype.card {T : Finset A // Gᶜ.IsNClique 3 T} = (t + 1) * (2 * t + 1) ∧
        ∀ S : Set A, Maximal G.IsIndepSet S ↔ ∃ T, S = (blocks T : Set A) := fun hGc inst ↦ by
    have h := isGeneralizedQuadrangle_triads_of_compl_isSRGWith hGc
    rw [Subsingleton.elim inst _]; exact h
  rcases (classify_nonOrthGraph_decompA hL hS hsub).1 with h1 | ⟨m, hm, h2⟩ | h3 | h4 | h5
  · left; obtain ⟨e⟩ := h1
    exact ⟨⟨e⟩, fun ⟨x₀, hx₀⟩ S ↦ maximal_isIndepSet_of_iso_top ⟨⟨x₀, hx₀⟩⟩
      (e.trans ⟨finCongr (Fintype.card_coe A).symm, by simp⟩) S⟩
  · right; left; obtain ⟨e⟩ := h2
    refine ⟨m, hm, ⟨e⟩, by rw [← Fintype.card_coe A, Fintype.card_congr e.toEquiv]; simp; ring,
      ?_⟩
    intro inst; convert (maximal_isIndepSet_of_iso_cocktailPartyPlusIso hm ⟨e⟩).2
  · right; right; left; obtain ⟨e⟩ := h3
    refine ⟨⟨e⟩, by rw [← Fintype.card_coe A, Fintype.card_congr e.toEquiv]; decide, ?_⟩
    intro inst
    simpa using htri (t := 1) (hcompl_srg (e.isSRGWith_iff.mpr isSRGWith_grid3x3Graph))
  · right; right; right; left; obtain ⟨e⟩ := h4
    refine ⟨⟨e⟩, by rw [← Fintype.card_coe A, Fintype.card_congr e.toEquiv]; decide, ?_⟩
    intro inst
    simpa using htri (t := 2) (hcompl_srg (e.isSRGWith_iff.mpr isSRGWith_srg15Graph))
  · right; right; right; right; obtain ⟨e⟩ := h5
    refine ⟨⟨e⟩, by rw [← Fintype.card_coe A, Fintype.card_congr e.toEquiv]; decide, ?_⟩
    intro inst
    simpa using htri (t := 4) (hcompl_srg (e.isSRGWith_iff.mpr isSRGWith_schlafliGraph_compl))

end MaximalIndependentSets

end Papers.arxiv_2012_03933
