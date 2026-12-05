module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.Defs
public import PaperLib.Analysis.RuijsenaarsMacdonald.RuijsenaarsCommutativity

/-!
# Pairwise Commutativity of Ruijsenaars Operators and Commutativity of $\mathcal{R}$

This module establishes equation (1.5) of Noumi and Sano (`arXiv:2012.03135`), citing Ruijsenaars
(1987): for any entire Hirota function $[z]$ (`Complex.IsHirotaEntire`), the Ruijsenaars
difference operators $D_r^x$ and $D_s^x$ commute for all $r, s \in \mathbb{N}$, and consequently
the generated subalgebra $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$ (`ruijsenaarsSubalgebra`) is
commutative.

## Main declarations

* `Papers.arxiv_2012_03135.ruijsenaarsOp_mul_comm`: $D_r D_s = D_s D_r$ for all
  $r, s \in \mathbb{N}$ (equation (1.5)).
* `Papers.arxiv_2012_03135.ruijsenaarsSubalgebra_mul_comm`: any two elements of
  $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$ commute.
* `Papers.arxiv_2012_03135.ruijsenaarsSubalgebraCommRing`: `CommRing` structure on
  `ruijsenaarsSubalgebra f n δ κ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`):
* Lines 120--132 (Section 1, equation (1.5)): pairwise commutativity $D_r D_s = D_s D_r$ and
  commutativity of the algebra $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03135

open Finset RuijsenaarsMacdonald
open scoped BigOperators

/-! ### 1. Product expansion of $D_r D_s$ grouped by $(I \cap J, I \cup J)$ -/

private lemma indicatorVec_add_eq_inter_union {n : ℕ} (I J : Finset (Fin n)) :
    indicatorVec I + indicatorVec J = indicatorVec (I ∩ J) + indicatorVec (I ∪ J) := by
  ext i
  simp only [Pi.add_apply, indicatorVec_apply, Finset.mem_inter, Finset.mem_union]
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [hI, hJ]

private noncomputable def interUnionBase (f : ℂ → ℂ) {n : ℕ} (δ κ : ℂ) (K U : Finset (Fin n))
    (x : Complex.RegularShiftLocus f n δ) : ℂ :=
  (∏ a ∈ K, ∏ b ∈ Finset.univ \ U,
    (f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) *
      (f (x.1 a - x.1 b + δ + κ) / f (x.1 a - x.1 b + δ))) *
  (∏ a ∈ K, ∏ b ∈ U \ K, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) *
  (∏ a ∈ U \ K, ∏ b ∈ Finset.univ \ U, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b))

private lemma ruijsenaarsCoeff_mul_shift {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (I J : Finset (Fin n)) (x : Complex.RegularShiftLocus f n δ) :
    ruijsenaarsCoeff f δ κ I x * ruijsenaarsCoeff f δ κ J (shiftPoint x (indicatorVec I)) =
      interUnionBase f δ κ (I ∩ J) (I ∪ J) x *
        (∏ a ∈ I \ (I ∩ J), ∏ b ∈ (I ∪ J) \ I,
          (f (x.1 a - x.1 b + κ) * f (x.1 a - x.1 b + δ - κ)) /
            (f (x.1 a - x.1 b) * f (x.1 a - x.1 b + δ))) := by
  classical
  set K := I ∩ J
  set U := I ∪ J
  set W := Finset.univ \ U
  set A := I \ K
  set B := U \ I
  have hI_split : I = K ∪ A := by
    ext z; simp only [K, A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hI_disj : Disjoint K A :=
    Finset.disjoint_left.mpr fun z hzK hzA ↦ (Finset.mem_sdiff.mp hzA).2 hzK
  have hIc_split : Finset.univ \ I = W ∪ B := by
    ext z; simp only [W, U, B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union]; tauto
  have hIc_disj : Disjoint W B :=
    Finset.disjoint_left.mpr fun z hzW hzB ↦ (Finset.mem_sdiff.mp hzW).2 (Finset.mem_sdiff.mp hzB).1
  have hJ_split : J = K ∪ B := by
    ext z; simp only [K, B, U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hJ_disj : Disjoint K B :=
    Finset.disjoint_left.mpr fun z hzK hzB ↦ (Finset.mem_sdiff.mp hzB).2 (Finset.mem_inter.mp hzK).1
  have hJc_split : Finset.univ \ J = W ∪ A := by
    ext z; simp only [W, U, A, K, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      Finset.mem_inter]; tauto
  have hJc_disj : Disjoint W A :=
    Finset.disjoint_left.mpr fun z hzW hzA ↦ (Finset.mem_sdiff.mp hzW).2
      (Finset.mem_union_left _ (Finset.mem_sdiff.mp hzA).1)
  have hUK_split : U \ K = A ∪ B := by
    ext z; simp only [U, K, A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_left.mpr fun z hzA hzB ↦ (Finset.mem_sdiff.mp hzB).2 (Finset.mem_sdiff.mp hzA).1
  rw [ruijsenaarsCoeff_apply, ruijsenaarsCoeff_apply]
  have h1 :
      (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) =
        (∏ i ∈ K, ∏ j ∈ W, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
        (∏ i ∈ K, ∏ j ∈ B, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
        (∏ i ∈ A, ∏ j ∈ W, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
        (∏ i ∈ A, ∏ j ∈ B, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) := by
    conv_lhs => rw [hIc_split, hI_split]
    rw [Finset.prod_union hI_disj]
    simp_rw [Finset.prod_union hIc_disj, Finset.prod_mul_distrib]
    rw [← mul_assoc]
  let y := shiftPoint x (indicatorVec I)
  have hy_mem : ∀ z ∈ I, y.1 z = x.1 z + δ := fun z hz ↦ by
    simp [y, indicatorVec_apply, hz]
  have hy_notMem : ∀ z ∉ I, y.1 z = x.1 z := fun z hz ↦ by
    simp [y, indicatorVec_apply, hz]
  have h2 :
      (∏ i ∈ J, ∏ j ∈ Finset.univ \ J, f (y.1 i - y.1 j + κ) / f (y.1 i - y.1 j)) =
        (∏ i ∈ K, ∏ j ∈ W, f (x.1 i - x.1 j + δ + κ) / f (x.1 i - x.1 j + δ)) *
        (∏ i ∈ K, ∏ j ∈ A, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
        (∏ i ∈ B, ∏ j ∈ W, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
        (∏ i ∈ B, ∏ j ∈ A, f (x.1 i - x.1 j - δ + κ) / f (x.1 i - x.1 j - δ)) := by
    conv_lhs => rw [hJc_split, hJ_split]
    rw [Finset.prod_union hJ_disj]
    simp_rw [Finset.prod_union hJc_disj, Finset.prod_mul_distrib]
    have hKW :
        (∏ i ∈ K, ∏ j ∈ W, f (y.1 i - y.1 j + κ) / f (y.1 i - y.1 j)) =
          ∏ i ∈ K, ∏ j ∈ W, f (x.1 i - x.1 j + δ + κ) / f (x.1 i - x.1 j + δ) :=
      Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [hy_mem i (Finset.mem_inter.mp hi).1,
          hy_notMem j (fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_left _ h))]
        congr 2 <;> ring
    have hKA :
        (∏ i ∈ K, ∏ j ∈ A, f (y.1 i - y.1 j + κ) / f (y.1 i - y.1 j)) =
          ∏ i ∈ K, ∏ j ∈ A, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j) :=
      Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [hy_mem i (Finset.mem_inter.mp hi).1, hy_mem j (Finset.mem_sdiff.mp hj).1]
        congr 2 <;> ring
    have hBW :
        (∏ i ∈ B, ∏ j ∈ W, f (y.1 i - y.1 j + κ) / f (y.1 i - y.1 j)) =
          ∏ i ∈ B, ∏ j ∈ W, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j) :=
      Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [hy_notMem i (Finset.mem_sdiff.mp hi).2,
          hy_notMem j (fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_left _ h))]
    have hBA :
        (∏ i ∈ B, ∏ j ∈ A, f (y.1 i - y.1 j + κ) / f (y.1 i - y.1 j)) =
          ∏ i ∈ B, ∏ j ∈ A, f (x.1 i - x.1 j - δ + κ) / f (x.1 i - x.1 j - δ) :=
      Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [hy_notMem i (Finset.mem_sdiff.mp hi).2, hy_mem j (Finset.mem_sdiff.mp hj).1]
        congr 2 <;> ring
    rw [hKW, hKA, hBW, hBA, ← mul_assoc]
  have hBA_swap :
      (∏ b ∈ B, ∏ a ∈ A, f (x.1 b - x.1 a - δ + κ) / f (x.1 b - x.1 a - δ)) =
        ∏ a ∈ A, ∏ b ∈ B, f (x.1 a - x.1 b + δ - κ) / f (x.1 a - x.1 b + δ) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_
    rw [show x.1 b - x.1 a - δ + κ = -(x.1 a - x.1 b + δ - κ) by ring,
      show x.1 b - x.1 a - δ = -(x.1 a - x.1 b + δ) by ring,
      hf.map_neg, hf.map_neg, neg_div_neg_eq]
  change (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
      (∏ i ∈ J, ∏ j ∈ Finset.univ \ J, f (y.1 i - y.1 j + κ) / f (y.1 i - y.1 j)) = _
  rw [h1, h2, hBA_swap]
  have hKW_mul :
      (∏ a ∈ K, ∏ b ∈ W, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) *
        (∏ a ∈ K, ∏ b ∈ W, f (x.1 a - x.1 b + δ + κ) / f (x.1 a - x.1 b + δ)) =
      ∏ a ∈ K, ∏ b ∈ W,
        (f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) *
          (f (x.1 a - x.1 b + δ + κ) / f (x.1 a - x.1 b + δ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm
  have hK_UK :
      (∏ a ∈ K, ∏ b ∈ A, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) *
        (∏ a ∈ K, ∏ b ∈ B, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) =
      ∏ a ∈ K, ∏ b ∈ U \ K, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b) := by
    rw [hUK_split, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_union hAB_disj).symm
  have hUK_W :
      (∏ a ∈ A, ∏ b ∈ W, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) *
        (∏ a ∈ B, ∏ b ∈ W, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) =
      ∏ a ∈ U \ K, ∏ b ∈ W, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b) := by
    rw [hUK_split, Finset.prod_union hAB_disj]
  have hAB_mul :
      (∏ a ∈ A, ∏ b ∈ B, f (x.1 a - x.1 b + κ) / f (x.1 a - x.1 b)) *
        (∏ a ∈ A, ∏ b ∈ B, f (x.1 a - x.1 b + δ - κ) / f (x.1 a - x.1 b + δ)) =
      ∏ a ∈ A, ∏ b ∈ B,
        (f (x.1 a - x.1 b + κ) * f (x.1 a - x.1 b + δ - κ)) /
          (f (x.1 a - x.1 b) * f (x.1 a - x.1 b + δ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ ↦ div_mul_div_comm _ _ _ _
  dsimp only [interUnionBase]
  calc
    _ = ((∏ i ∈ K, ∏ j ∈ W, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
          (∏ i ∈ K, ∏ j ∈ W, f (x.1 i - x.1 j + δ + κ) / f (x.1 i - x.1 j + δ))) *
        ((∏ i ∈ K, ∏ j ∈ A, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
          (∏ i ∈ K, ∏ j ∈ B, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j))) *
        ((∏ i ∈ A, ∏ j ∈ W, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
          (∏ i ∈ B, ∏ j ∈ W, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j))) *
        ((∏ i ∈ A, ∏ j ∈ B, f (x.1 i - x.1 j + κ) / f (x.1 i - x.1 j)) *
          (∏ a ∈ A, ∏ b ∈ B, f (x.1 a - x.1 b + δ - κ) / f (x.1 a - x.1 b + δ))) := by ring
    _ = _ := by rw [hKW_mul, hK_UK, hUK_W, hAB_mul]

private lemma sum_subset_cross_eq_ruijsenaarsCommSum {f : ℂ → ℂ} {n : ℕ}
    (M : Finset (Fin n)) (p : ℕ) (x : Fin n → ℂ) (κ δ : ℂ) :
    (∑ A ∈ M.powersetCard p,
      ∏ a ∈ A, ∏ b ∈ M \ A,
        (f (x a - x b + κ) * f (x a - x b + δ - κ)) /
          (f (x a - x b) * f (x a - x b + δ))) =
      ruijsenaarsCommSum f p (fun i : Fin M.card ↦ x (M.equivFin.symm i)) κ δ := by
  classical
  let e : M ≃ Fin M.card := M.equivFin
  let emb : Fin M.card ↪ Fin n :=
    ⟨fun i ↦ (e.symm i).1, fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext h)⟩
  have hemb_e : ∀ z (hzM : z ∈ M), emb (e ⟨z, hzM⟩) = z := fun z hzM ↦ by
    change (e.symm (e ⟨z, hzM⟩)).1 = z
    rw [Equiv.symm_apply_apply]
  rw [ruijsenaarsCommSum_def]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map emb) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨fun z hz ↦ ?_, by rw [Finset.card_map, hS.2]⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    exact (e.symm i).2
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective emb h
  · intro A hA
    have hsub := (Finset.mem_powersetCard.mp hA).1
    let S : Finset (Fin M.card) := Finset.univ.filter fun i ↦ emb i ∈ A
    have hmap : S.map emb = A := by
      ext z
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hz ↦ ⟨e ⟨z, hsub hz⟩, ?_, ?_⟩⟩
      · rwa [hemb_e]
      · exact hemb_e z (hsub hz)
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
    rw [← Finset.card_map emb, hmap, (Finset.mem_powersetCard.mp hA).2]
  · intro S _
    have hmem_map : ∀ i : Fin M.card, emb i ∈ S.map emb ↔ i ∈ S := fun i ↦ Finset.mem_map' emb
    refine Finset.prod_bij (fun i _ ↦ emb i)
      (fun i hi ↦ (hmem_map i).mpr hi)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun a ha ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
        exact ⟨i, hi, rfl⟩)
      (fun i _ ↦ ?_)
    refine Finset.prod_bij (fun j _ ↦ emb j)
      (fun j hj ↦ Finset.mem_sdiff.mpr
        ⟨(e.symm j).2, fun hA ↦ (Finset.mem_sdiff.mp hj).2 ((hmem_map j).mp hA)⟩)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun b hb ↦ by
        rcases Finset.mem_sdiff.mp hb with ⟨hbM, hbnot⟩
        refine ⟨e ⟨b, hbM⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS ↦ hbnot ?_⟩, ?_⟩
        · exact Finset.mem_map.mpr ⟨e ⟨b, hbM⟩, hS, hemb_e b hbM⟩
        · exact hemb_e b hbM)
      (fun _ _ ↦ rfl)

private lemma sum_inter_union_fiber_eq_swap {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (K U : Finset (Fin n)) (r s : ℕ)
    (x : Complex.RegularShiftLocus f n δ) :
    (∑ IJ ∈ (U.powersetCard r ×ˢ U.powersetCard s).filter
        (fun IJ ↦ IJ.1 ∩ IJ.2 = K ∧ IJ.1 ∪ IJ.2 = U),
      ruijsenaarsCoeff f δ κ IJ.1 x *
        ruijsenaarsCoeff f δ κ IJ.2 (shiftPoint x (indicatorVec IJ.1))) =
    (∑ JI ∈ (U.powersetCard s ×ˢ U.powersetCard r).filter
        (fun JI ↦ JI.1 ∩ JI.2 = K ∧ JI.1 ∪ JI.2 = U),
      ruijsenaarsCoeff f δ κ JI.1 x *
        ruijsenaarsCoeff f δ κ JI.2 (shiftPoint x (indicatorVec JI.1))) := by
  classical
  let F₁ := (U.powersetCard r ×ˢ U.powersetCard s).filter
    (fun IJ ↦ IJ.1 ∩ IJ.2 = K ∧ IJ.1 ∪ IJ.2 = U)
  let F₂ := (U.powersetCard s ×ˢ U.powersetCard r).filter
    (fun JI ↦ JI.1 ∩ JI.2 = K ∧ JI.1 ∪ JI.2 = U)
  change (∑ IJ ∈ F₁, _) = ∑ JI ∈ F₂, _
  by_cases hvalid : K ⊆ U ∧ K.card ≤ r ∧ K.card ≤ s ∧ r ≤ U.card ∧ K.card + U.card = r + s
  · rcases hvalid with ⟨hKU, hKr, hKs, hrU, hcard⟩
    let M := U \ K
    let p := r - K.card
    have hM_card : M.card = p + (s - K.card) := by
      have hc := Finset.card_sdiff_of_subset hKU
      dsimp only [M, p]; omega
    have hF₁_bij :
        (∑ IJ ∈ F₁,
          ruijsenaarsCoeff f δ κ IJ.1 x *
            ruijsenaarsCoeff f δ κ IJ.2 (shiftPoint x (indicatorVec IJ.1))) =
        interUnionBase f δ κ K U x *
          ruijsenaarsCommSum f p (fun i : Fin M.card ↦ x.1 (M.equivFin.symm i)) κ δ := by
      rw [← sum_subset_cross_eq_ruijsenaarsCommSum M p x.1 κ δ, Finset.mul_sum]
      refine Finset.sum_bij (fun IJ _ ↦ IJ.1 \ K) ?_ ?_ ?_ ?_
      · intro IJ hIJ
        simp only [F₁, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hIJ
        rcases hIJ with ⟨⟨⟨hI_sub, hI_card⟩, _⟩, hIK, _⟩
        have hKI : K ⊆ IJ.1 := hIK ▸ Finset.inter_subset_left
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hI_sub le_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hKI, hI_card]
      · intro IJ₁ h₁ IJ₂ h₂ hA
        simp only [F₁, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at h₁ h₂
        have hKI₁ : K ⊆ IJ₁.1 := h₁.2.1 ▸ Finset.inter_subset_left
        have hKI₂ : K ⊆ IJ₂.1 := h₂.2.1 ▸ Finset.inter_subset_left
        have hI_eq : IJ₁.1 = IJ₂.1 := by
          rw [← Finset.union_sdiff_of_subset hKI₁, ← Finset.union_sdiff_of_subset hKI₂, hA]
        have hJ_eq : IJ₁.2 = IJ₂.2 := by
          have h1 : IJ₁.2 = K ∪ (U \ IJ₁.1) := by
            rw [← h₁.2.1, ← h₁.2.2]; ext z; simp only [Finset.mem_union, Finset.mem_inter,
              Finset.mem_sdiff]; tauto
          have h2 : IJ₂.2 = K ∪ (U \ IJ₂.1) := by
            rw [← h₂.2.1, ← h₂.2.2]; ext z; simp only [Finset.mem_union, Finset.mem_inter,
              Finset.mem_sdiff]; tauto
          rw [h1, h2, hI_eq]
        exact Prod.ext hI_eq hJ_eq
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        rcases hA with ⟨hAM, hA_card⟩
        let I := K ∪ A
        let J := K ∪ (M \ A)
        have hKA_disj : Disjoint K A :=
          Finset.disjoint_left.mpr fun z hzK hzA ↦ (Finset.mem_sdiff.mp (hAM hzA)).2 hzK
        have hIJ_inter : I ∩ J = K := by
          ext z
          simp only [I, J, M, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun h ↦ ?_, fun hzK ↦ ⟨Or.inl hzK, Or.inl hzK⟩⟩
          rcases h with ⟨hzK | hzA, hzK' | hzB⟩
          · exact hzK
          · exact hzK
          · exact hzK'
          · exact (hzB.2 hzA).elim
        have hIJ_union : I ∪ J = U := by
          ext z
          simp only [I, J, M, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun h ↦ ?_, fun hzU ↦ ?_⟩
          · rcases h with (hzK | hzA') | (hzK | hzB)
            · exact hKU hzK
            · exact (Finset.mem_sdiff.mp (hAM hzA')).1
            · exact hKU hzK
            · exact hzB.1.1
          · by_cases hzK : z ∈ K
            · exact Or.inl (Or.inl hzK)
            · by_cases hzA' : z ∈ A
              · exact Or.inl (Or.inr hzA')
              · exact Or.inr (Or.inr ⟨⟨hzU, hzK⟩, hzA'⟩)
        have hI_sub : I ⊆ U := hIJ_union ▸ Finset.subset_union_left
        have hJ_sub : J ⊆ U := hIJ_union ▸ Finset.subset_union_right
        have hI_card : I.card = r := by
          rw [Finset.card_union_of_disjoint hKA_disj, hA_card]
          dsimp only [p]; omega
        have hJ_card : J.card = s := by
          have hiu := Finset.card_union_add_card_inter I J
          rw [hIJ_union, hIJ_inter, hI_card] at hiu
          omega
        refine ⟨(I, J), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hI_sub, hI_card⟩,
           Finset.mem_powersetCard.mpr ⟨hJ_sub, hJ_card⟩⟩, hIJ_inter, hIJ_union⟩, ?_⟩
        ext z
        simp only [I, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
          fun hzA' ↦ ⟨Or.inr hzA', (Finset.mem_sdiff.mp (hAM hzA')).2⟩⟩
      · intro IJ hIJ
        have hmem := Finset.mem_filter.mp hIJ
        rw [ruijsenaarsCoeff_mul_shift hf δ κ IJ.1 IJ.2 x, hmem.2.1, hmem.2.2]
        congr 1
        have hset : U \ IJ.1 = M \ (IJ.1 \ K) := by
          ext z
          simp only [M, Finset.mem_sdiff]
          refine ⟨fun ⟨hzU, hzI⟩ ↦ ⟨⟨hzU, fun hzK ↦ hzI ?_⟩, fun ⟨hzI', _⟩ ↦ hzI hzI'⟩,
            fun ⟨⟨hzU, hzK⟩, hznot⟩ ↦ ⟨hzU, fun hzI ↦ hznot ⟨hzI, hzK⟩⟩⟩
          rw [← hmem.2.1] at hzK
          exact (Finset.mem_inter.mp hzK).1
        exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr hset fun _ _ ↦ rfl
    have hF₂_bij :
        (∑ JI ∈ F₂,
          ruijsenaarsCoeff f δ κ JI.1 x *
            ruijsenaarsCoeff f δ κ JI.2 (shiftPoint x (indicatorVec JI.1))) =
        interUnionBase f δ κ K U x *
          ruijsenaarsCommSum f p (fun i : Fin M.card ↦ x.1 (M.equivFin.symm i)) (-κ) (-δ) := by
      rw [← sum_subset_cross_eq_ruijsenaarsCommSum M p x.1 (-κ) (-δ), Finset.mul_sum]
      refine Finset.sum_bij (fun JI _ ↦ M \ (JI.1 \ K)) ?_ ?_ ?_ ?_
      · intro JI hJI
        simp only [F₂, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hJI
        rcases hJI with ⟨⟨⟨hJ_sub, hJ_card⟩, _⟩, hJK, _⟩
        have hKJ : K ⊆ JI.1 := hJK ▸ Finset.inter_subset_left
        have hJK_sub : JI.1 \ K ⊆ M := Finset.sdiff_subset_sdiff hJ_sub le_rfl
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.card_sdiff_of_subset hJK_sub, Finset.card_sdiff_of_subset hKJ, hJ_card,
          hM_card]
        omega
      · intro JI₁ h₁ JI₂ h₂ hA
        simp only [F₂, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at h₁ h₂
        have hKJ₁ : K ⊆ JI₁.1 := h₁.2.1 ▸ Finset.inter_subset_left
        have hKJ₂ : K ⊆ JI₂.1 := h₂.2.1 ▸ Finset.inter_subset_left
        have hsub₁ : JI₁.1 \ K ⊆ M := Finset.sdiff_subset_sdiff h₁.1.1.1 le_rfl
        have hsub₂ : JI₂.1 \ K ⊆ M := Finset.sdiff_subset_sdiff h₂.1.1.1 le_rfl
        have hB_eq : JI₁.1 \ K = JI₂.1 \ K := by
          rw [← Finset.sdiff_sdiff_eq_self hsub₁, ← Finset.sdiff_sdiff_eq_self hsub₂, hA]
        have hJ_eq : JI₁.1 = JI₂.1 := by
          rw [← Finset.union_sdiff_of_subset hKJ₁, ← Finset.union_sdiff_of_subset hKJ₂, hB_eq]
        have hI_eq : JI₁.2 = JI₂.2 := by
          have e1 : JI₁.2 = K ∪ (U \ JI₁.1) := by
            rw [← h₁.2.1, ← h₁.2.2]; ext z; simp only [Finset.mem_union, Finset.mem_inter,
              Finset.mem_sdiff]; tauto
          have e2 : JI₂.2 = K ∪ (U \ JI₂.1) := by
            rw [← h₂.2.1, ← h₂.2.2]; ext z; simp only [Finset.mem_union, Finset.mem_inter,
              Finset.mem_sdiff]; tauto
          rw [e1, e2, hJ_eq]
        exact Prod.ext hJ_eq hI_eq
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        rcases hA with ⟨hAM, hA_card⟩
        let B := M \ A
        let J := K ∪ B
        let I := K ∪ A
        have hJI_inter : J ∩ I = K := by
          ext z
          simp only [I, J, B, M, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun h ↦ ?_, fun hzK ↦ ⟨Or.inl hzK, Or.inl hzK⟩⟩
          rcases h with ⟨hzK | hzB, hzK' | hzA⟩
          · exact hzK
          · exact hzK
          · exact hzK'
          · exact (hzB.2 hzA).elim
        have hJI_union : J ∪ I = U := by
          ext z
          simp only [I, J, B, M, Finset.mem_union, Finset.mem_sdiff]
          refine ⟨fun h ↦ ?_, fun hzU ↦ ?_⟩
          · rcases h with (hzK | hzB') | (hzK | hzA')
            · exact hKU hzK
            · exact hzB'.1.1
            · exact hKU hzK
            · exact (Finset.mem_sdiff.mp (hAM hzA')).1
          · by_cases hzK : z ∈ K
            · exact Or.inl (Or.inl hzK)
            · by_cases hzA' : z ∈ A
              · exact Or.inr (Or.inr hzA')
              · exact Or.inl (Or.inr ⟨⟨hzU, hzK⟩, hzA'⟩)
        have hJ_sub : J ⊆ U := hJI_union ▸ Finset.subset_union_left
        have hI_sub : I ⊆ U := hJI_union ▸ Finset.subset_union_right
        have hI_card : I.card = r := by
          have hKA_disj : Disjoint K A :=
            Finset.disjoint_left.mpr fun z hzK hzA' ↦ (Finset.mem_sdiff.mp (hAM hzA')).2 hzK
          rw [Finset.card_union_of_disjoint hKA_disj, hA_card]
          dsimp only [p]; omega
        have hJ_card : J.card = s := by
          have hiu := Finset.card_union_add_card_inter J I
          rw [hJI_union, hJI_inter, hI_card] at hiu
          omega
        refine ⟨(J, I), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hJ_sub, hJ_card⟩,
           Finset.mem_powersetCard.mpr ⟨hI_sub, hI_card⟩⟩, hJI_inter, hJI_union⟩, ?_⟩
        have hJK : J \ K = B := by
          ext z
          simp only [J, B, M, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hzB' ↦ ⟨Or.inr hzB', hzB'.1.2⟩⟩
        rw [hJK, Finset.sdiff_sdiff_eq_self hAM]
      · intro JI hJI
        have hmem := Finset.mem_filter.mp hJI
        rw [ruijsenaarsCoeff_mul_shift hf δ κ JI.1 JI.2 x, hmem.2.1, hmem.2.2]
        congr 1
        let A := M \ (JI.1 \ K)
        let B := JI.1 \ K
        have hU_J : U \ JI.1 = A := by
          ext z
          simp only [A, M, Finset.mem_sdiff]
          refine ⟨fun ⟨hzU, hzJ⟩ ↦ ⟨⟨hzU, fun hzK ↦ hzJ ?_⟩, fun h ↦ hzJ h.1⟩,
            fun ⟨⟨hzU, hzK⟩, hznot⟩ ↦ ⟨hzU, fun hzJ ↦ hznot ⟨hzJ, hzK⟩⟩⟩
          rw [← hmem.2.1] at hzK
          exact (Finset.mem_inter.mp hzK).1
        have hM_A : M \ A = B := by
          have hsubB : B ⊆ M := by
            intro z hzB
            simp only [B, M, Finset.mem_sdiff] at hzB ⊢
            have hJ_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem.1).1).1
            exact ⟨hJ_sub hzB.1, hzB.2⟩
          exact Finset.sdiff_sdiff_eq_self hsubB
        rw [hU_J, Finset.prod_comm]
        change (∏ a ∈ A, ∏ b ∈ B, _) = ∏ a ∈ A, ∏ b ∈ M \ A, _
        rw [hM_A]
        refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_
        have e1 : x.1 b - x.1 a + κ = -(x.1 a - x.1 b + -κ) := by ring
        have e2 : x.1 b - x.1 a + δ - κ = -(x.1 a - x.1 b + -δ - -κ) := by ring
        have e3 : x.1 b - x.1 a + δ = -(x.1 a - x.1 b + -δ) := by ring
        have e4 : x.1 b - x.1 a = -(x.1 a - x.1 b) := by ring
        rw [e1, e2, e3, e4, hf.map_neg, hf.map_neg, hf.map_neg, hf.map_neg, neg_mul_neg,
          neg_mul_neg]
    rw [hF₁_bij, hF₂_bij]
    congr 1
    let xm : Fin M.card → ℂ := fun i ↦ x.1 (M.equivFin.symm i)
    have hne_idx : ∀ i j : Fin M.card, i ≠ j → (M.equivFin.symm i).1 ≠ (M.equivFin.symm j).1 :=
      fun i j hij hval ↦ hij (M.equivFin.symm.injective (Subtype.ext hval))
    exact ruijsenaarsCommSum_eq_neg hf p xm κ δ
      (fun i j hij ↦ by simpa [xm] using x.2 _ _ (hne_idx i j hij) 0)
      (fun i j hij ↦ by simpa [xm] using x.2 _ _ (hne_idx i j hij) 1)
      (fun i j hij ↦ by simpa [xm, sub_eq_add_neg] using x.2 _ _ (hne_idx i j hij) (-1))
  · have hF₁_empty : F₁ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun IJ hIJ ↦ hvalid ?_
      simp only [F₁, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hIJ
      have hKU : K ⊆ U := by
        rw [← hIJ.2.1, ← hIJ.2.2]
        exact Finset.inter_subset_left.trans Finset.subset_union_left
      have hKr : K.card ≤ r := by
        rw [← hIJ.1.1.2, ← hIJ.2.1]
        exact Finset.card_le_card Finset.inter_subset_left
      have hKs : K.card ≤ s := by
        rw [← hIJ.1.2.2, ← hIJ.2.1]
        exact Finset.card_le_card Finset.inter_subset_right
      have hrU : r ≤ U.card := by
        rw [← hIJ.1.1.2]
        exact Finset.card_le_card hIJ.1.1.1
      have hiu := Finset.card_union_add_card_inter IJ.1 IJ.2
      rw [hIJ.2.2, hIJ.2.1, hIJ.1.1.2, hIJ.1.2.2] at hiu
      exact ⟨hKU, hKr, hKs, hrU, by omega⟩
    have hF₂_empty : F₂ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun JI hJI ↦ hvalid ?_
      simp only [F₂, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hJI
      have hKU : K ⊆ U := by
        rw [← hJI.2.1, ← hJI.2.2]
        exact Finset.inter_subset_left.trans Finset.subset_union_left
      have hKr : K.card ≤ r := by
        rw [← hJI.1.2.2, ← hJI.2.1]
        exact Finset.card_le_card Finset.inter_subset_right
      have hKs : K.card ≤ s := by
        rw [← hJI.1.1.2, ← hJI.2.1]
        exact Finset.card_le_card Finset.inter_subset_left
      have hrU : r ≤ U.card := by
        rw [← hJI.1.2.2]
        exact Finset.card_le_card hJI.1.2.1
      have hiu := Finset.card_union_add_card_inter JI.1 JI.2
      rw [hJI.2.2, hJI.2.1, hJI.1.1.2, hJI.1.2.2] at hiu
      exact ⟨hKU, hKr, hKs, hrU, by omega⟩
    simp [hF₁_empty, hF₂_empty]

/-! ### 2. Main commutativity theorems -/

/-- **Pairwise commutativity of Ruijsenaars difference operators** (Ruijsenaars 1987, equation
(1.6) of Noumi--Sano `arXiv:2012.03135`): for any entire Hirota function `f` and any
$r, s \in \mathbb{N}$, $D_r^x D_s^x = D_s^x D_r^x$. -/
theorem ruijsenaarsOp_mul_comm {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (r s : ℕ) :
    ruijsenaarsOp f n δ κ r * ruijsenaarsOp f n δ κ s =
      ruijsenaarsOp f n δ κ s * ruijsenaarsOp f n δ κ r := by
  classical
  have hexpand : ∀ a b : ℕ,
      ruijsenaarsOp f n δ κ a * ruijsenaarsOp f n δ κ b =
        ∑ KU ∈ (Finset.univ : Finset (Fin n)).powerset ×ˢ (Finset.univ : Finset (Fin n)).powerset,
          ShiftDiffOp.single (indicatorVec KU.1 + indicatorVec KU.2)
            (fun x ↦ ∑ IJ ∈ (KU.2.powersetCard a ×ˢ KU.2.powersetCard b).filter
                (fun IJ ↦ IJ.1 ∩ IJ.2 = KU.1 ∧ IJ.1 ∪ IJ.2 = KU.2),
              ruijsenaarsCoeff f δ κ IJ.1 x *
                ruijsenaarsCoeff f δ κ IJ.2 (shiftPoint x (indicatorVec IJ.1))) := by
    intro a b
    rw [ruijsenaarsOp_def, ruijsenaarsOp_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    have hterm : ∀ IJ : Finset (Fin n) × Finset (Fin n),
        (ShiftDiffOp.single (indicatorVec IJ.1) (ruijsenaarsCoeff f δ κ IJ.1) : DiffOp f n δ) *
          ShiftDiffOp.single (indicatorVec IJ.2) (ruijsenaarsCoeff f δ κ IJ.2) =
        ShiftDiffOp.single (indicatorVec (IJ.1 ∩ IJ.2) + indicatorVec (IJ.1 ∪ IJ.2))
          (fun x ↦ ruijsenaarsCoeff f δ κ IJ.1 x *
            ruijsenaarsCoeff f δ κ IJ.2 (shiftPoint x (indicatorVec IJ.1))) := fun IJ ↦ by
      rw [ShiftDiffOp.single_mul_single (k := ℂ) (act := Complex.shiftAct f n δ),
        indicatorVec_add_eq_inter_union]
      congr 1; ext x; simp [shiftPoint_def]
    simp_rw [hterm]
    let Dom := (Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard b
    let Cod := (Finset.univ : Finset (Fin n)).powerset ×ˢ
      (Finset.univ : Finset (Fin n)).powerset
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun IJ : Finset (Fin n) × Finset (Fin n) ↦ (IJ.1 ∩ IJ.2, IJ.1 ∪ IJ.2))
      (t := Cod) (fun _ _ ↦ Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
         Finset.mem_powerset.mpr (Finset.subset_univ _)⟩)]
    refine Finset.sum_congr rfl fun KU _ ↦ ?_
    have hdom_eq :
        Dom.filter (fun IJ ↦ (IJ.1 ∩ IJ.2, IJ.1 ∪ IJ.2) = KU) =
          (KU.2.powersetCard a ×ˢ KU.2.powersetCard b).filter
            (fun IJ ↦ IJ.1 ∩ IJ.2 = KU.1 ∧ IJ.1 ∪ IJ.2 = KU.2) := by
      ext IJ
      simp only [Dom, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, Prod.ext_iff]
      refine ⟨fun ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, h1, h2⟩ ↦
        ⟨⟨⟨h2 ▸ Finset.subset_union_left, ha⟩, ⟨h2 ▸ Finset.subset_union_right, hb⟩⟩, h1, h2⟩,
        fun ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, h1, h2⟩ ↦
        ⟨⟨⟨Finset.subset_univ _, ha⟩, ⟨Finset.subset_univ _, hb⟩⟩, h1, h2⟩⟩
    rw [hdom_eq]
    have hsum_single : ∀ (S : Finset (Finset (Fin n) × Finset (Fin n)))
        (m : Fin n → ℕ)
        (g : Finset (Fin n) × Finset (Fin n) → Complex.RegularShiftLocus f n δ → ℂ),
        (∑ IJ ∈ S, (ShiftDiffOp.single m (g IJ) : DiffOp f n δ)) =
          ShiftDiffOp.single m (fun x ↦ ∑ IJ ∈ S, g IJ x) := by
      intro S m g
      induction S using Finset.cons_induction with
      | empty =>
        change (0 : DiffOp f n δ) = ShiftDiffOp.single m (0 : Complex.RegularShiftLocus f n δ → ℂ)
        rw [ShiftDiffOp.single_zero]
      | cons IJ S hnot ih =>
        rw [Finset.sum_cons, ih, ← ShiftDiffOp.single_add]
        congr 1; ext x; exact (Finset.sum_cons (f := fun ij ↦ g ij x) hnot).symm
    have hcongr :
        (∑ IJ ∈ (KU.2.powersetCard a ×ˢ KU.2.powersetCard b).filter
            (fun IJ ↦ IJ.1 ∩ IJ.2 = KU.1 ∧ IJ.1 ∪ IJ.2 = KU.2),
          (ShiftDiffOp.single (indicatorVec (IJ.1 ∩ IJ.2) + indicatorVec (IJ.1 ∪ IJ.2))
            (fun x ↦ ruijsenaarsCoeff f δ κ IJ.1 x *
              ruijsenaarsCoeff f δ κ IJ.2 (shiftPoint x (indicatorVec IJ.1))) : DiffOp f n δ)) =
        ∑ IJ ∈ (KU.2.powersetCard a ×ˢ KU.2.powersetCard b).filter
            (fun IJ ↦ IJ.1 ∩ IJ.2 = KU.1 ∧ IJ.1 ∪ IJ.2 = KU.2),
          ShiftDiffOp.single (indicatorVec KU.1 + indicatorVec KU.2)
            (fun x ↦ ruijsenaarsCoeff f δ κ IJ.1 x *
              ruijsenaarsCoeff f δ κ IJ.2 (shiftPoint x (indicatorVec IJ.1))) :=
      Finset.sum_congr rfl fun IJ hIJ ↦ by
        rcases (Finset.mem_filter.mp hIJ).2 with ⟨h1, h2⟩
        rw [h1, h2]
    rw [hcongr]
    exact hsum_single _ _ _
  rw [hexpand r s, hexpand s r]
  refine Finset.sum_congr rfl fun KU _ ↦ ?_
  congr 1; ext x
  exact sum_inter_union_fiber_eq_swap hf δ κ KU.1 KU.2 r s x

/-- **Commutativity of the Ruijsenaars algebra $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$**
(Section 1, lines 128--131): any two operators $A, B \in \mathcal{R}$ commute. -/
theorem ruijsenaarsSubalgebra_mul_comm {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {A B : DiffOp f n δ}
    (hA : A ∈ ruijsenaarsSubalgebra f n δ κ)
    (hB : B ∈ ruijsenaarsSubalgebra f n δ κ) :
    A * B = B * A := by
  rw [ruijsenaarsSubalgebra_def] at hA hB
  let S := Set.range fun r : Fin n ↦ ruijsenaarsOp f n δ κ (r.1 + 1)
  have hgen_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
    exact ruijsenaarsOp_mul_comm hf δ κ (r.1 + 1) (s.1 + 1)
  have hcentral_gen : ∀ x ∈ S, ∀ b ∈ Algebra.adjoin ℂ S, x * b = b * x := by
    intro x hx b hb
    induction hb using Algebra.adjoin_induction with
    | mem y hy => exact hgen_comm x hx y hy
    | algebraMap c => exact (Algebra.commutes c x).symm
    | add y z _ _ hy hz => rw [mul_add, add_mul, hy, hz]
    | mul y z _ _ hy hz => rw [← mul_assoc, hy, mul_assoc, hz, ← mul_assoc]
  induction hA using Algebra.adjoin_induction with
  | mem x hx => exact hcentral_gen x hx B hB
  | algebraMap c => exact Algebra.commutes c B
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- Commutative ring structure on the subalgebra $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$
of Ruijsenaars operators. -/
@[instance_reducible]
noncomputable def ruijsenaarsSubalgebraCommRing {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) : CommRing (ruijsenaarsSubalgebra f n δ κ) :=
  { (inferInstance : Ring (ruijsenaarsSubalgebra f n δ κ)) with
    mul_comm := fun a b ↦ Subtype.ext (ruijsenaarsSubalgebra_mul_comm hf δ κ a.2 b.2) }

end Papers.arxiv_2012_03135
