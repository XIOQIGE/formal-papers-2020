module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2012_11752.CommutatorFourier
public import Papers.arxiv_2012_11752.Section5Invariant

/-!
# Spatio-Spectral Limiting Operators and Level Cardinalities on $\mathcal{C}_5^4$

This module formalizes the enumerative geometry and spatio-spectral limiting operators from
Section 6 of Hogan–Lakey (`arXiv:2012.11752`) on $\mathcal{C}_5^4$ ($625$ vertices) with
spatial truncation radius $K = 3$:

1. **Two-level cardinalities and radius-$3$ ball**:
   $|\Sigma_{p,q}| = \binom{N}{p} \binom{N - p}{q} 2^{p + q}$ (`card_twoLevelSet_c5`), yielding
   $1, 8, 24, 8, 32, 48$ and $|B_3| = 121$ (`card_ball3Finset`).
2. **Graph Fourier transform and cutoffs**:
   Mutual inversion (`invGraphFourierOp_graphFourierOp`, `graphFourierOp_invGraphFourierOp`,
   `graphFourierEquiv`), idempotence, self-adjointness, and rank $121$ for `spatialCutoffOp` ($Q$)
   and `spectralCutoffOp` ($P = F^{-1} Q F$), $\ell^2$-adjointness of `sslOp` ($P Q$), and
   self-adjointness of $Q P Q$.

## Main declarations

- `Papers.arxiv_2012_11752.SSL.card_vertices_c5_4`, `card_twoLevelSet_c5`,
  `twoLevelFinset`, `card_twoLevelFinset`, `ball3Finset`, `card_twoLevelSet_0_0`,
  `card_twoLevelSet_1_0`, `card_twoLevelSet_2_0`, `card_twoLevelSet_0_1`,
  `card_twoLevelSet_3_0`, `card_twoLevelSet_1_1`, `ball3Finset_eq_union`, `card_ball3Finset`.
- `Papers.arxiv_2012_11752.SSL.graphFourierOp`, `invGraphFourierOp`, `graphFourierEquiv`,
  `invGraphFourierOp_graphFourierOp`, `graphFourierOp_invGraphFourierOp`.
- `Papers.arxiv_2012_11752.SSL.spatialCutoffOp`, `spatialCutoffOp_idem`,
  `spatialCutoffOp_isSelfAdjoint`, `finrank_range_spatialCutoffOp`.
- `Papers.arxiv_2012_11752.SSL.spectralCutoffOp`, `spectralCutoffOp_idem`,
  `spectralCutoffOp_isSelfAdjoint`, `finrank_range_spectralCutoffOp`.
- `Papers.arxiv_2012_11752.SSL.sslOp`, `sslOp_adjoint`,
  `spatialCutoff_spectralCutoff_spatialCutoff_isSelfAdjoint`.

## Source correspondence

References to `hl_jfaa_2020.tex` (`arXiv:2012.11752`), Section 6:
- Lines 709–725: `card_vertices_c5_4`, `graphFourierOp`, `invGraphFourierOp`, `graphFourierEquiv`,
  `spatialCutoffOp`, `finrank_range_spatialCutoffOp`, `spectralCutoffOp`,
  `finrank_range_spectralCutoffOp`, `sslOp`, `sslOp_adjoint`,
  `spatialCutoff_spectralCutoff_spatialCutoff_isSelfAdjoint` (injectivity of $P$ on
  $\mathrm{range}(Q)$ and the $121$ eigenvectors are proved in `Section6Injectivity.lean`).
- Table 1 (, lines 758–777): `card_twoLevelSet_c5`,
  `twoLevelFinset`, `card_twoLevelSet_0_0` through `card_twoLevelSet_1_1`,
  `ball3Finset_eq_union`, `card_ball3Finset`.

## Formalization Notes

1. Line 725 refers to $P Q$ (`sslOp`) as a "self-adjoint operator". On $\mathcal{C}_5^4$, $P Q$
   has adjoint $Q P$ (`sslOp_adjoint`) and is not self-adjoint
   (`Errata.c5_sslOp_not_selfAdjoint`), whereas $Q P Q$ is self-adjoint
   (`spatialCutoff_spectralCutoff_spatialCutoff_isSelfAdjoint`) and induces $121$ linearly
   independent eigenvectors of $P Q$ in $\mathrm{range}(P)$ (`Section6Injectivity.lean`).
2. Line 728 claims "$F P Q$ is a polynomial in the adjacency operator"; on $\mathcal{C}_5^4$,
   `graphFourierOp 5 4 ∘ₗ sslOp` does not commute with `adjOp 5 4`
   (`Errata.c5_fpq_not_poly_in_adjOp`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_11752.SSL

open Finset
open Papers.arxiv_2012_11752.C5

private lemma zmod5_level1 {x : ZMod 5} : coordLevel 5 x = 1 ↔ x = 1 ∨ x = 4 := by
  revert x; decide
private lemma zmod5_level2 {x : ZMod 5} : coordLevel 5 x = 2 ↔ x = 2 ∨ x = 3 := by
  revert x; decide

/-! ### 1. Vertex and Two-Level Stratum Cardinalities on `C_5^N` and `C_5^4` -/

/-- The vertex set `(ZMod 5)^4` has cardinality `5^4 = 625`. -/
theorem card_vertices_c5_4 : Fintype.card (Fin 4 → ZMod 5) = 625 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl

/-- Cardinality of `Σ_{p,q}` in `(ZMod 5)^N`:
`|Σ_{p,q}| = Nat.choose N p * Nat.choose (N - p) q * 2 ^ (p + q)`. -/
theorem card_twoLevelSet_c5 (N p q : ℕ) :
    (Finset.univ.filter fun v : Fin N → ZMod 5 ↦ v ∈ twoLevelSet 5 N p q).card =
      Nat.choose N p * Nat.choose (N - p) q * 2 ^ (p + q) := by
  let supp (ℓ : ℕ) (v : Fin N → ZMod 5) := Finset.univ.filter fun k ↦ coordLevel 5 (v k) = ℓ
  let B : Finset (Σ _ : Finset (Fin N), Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard p).sigma fun S1 ↦
      (Finset.univ \ S1).powersetCard q
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin N → ZMod 5 ↦ v ∈ twoLevelSet 5 N p q),
      (⟨supp 1 v, supp 2 v⟩ : Σ _ : Finset (Fin N), Finset (Fin N)) ∈ B := fun v hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_twoLevelSet_iff] at hv
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv.1⟩,
      Finset.mem_powersetCard.mpr ⟨fun k hk2 ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k,
        fun hk1 ↦ by
          have h1 := (Finset.mem_filter.mp hk1).2; have h2 := (Finset.mem_filter.mp hk2).2
          omega⟩, hv.2⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ P ∈ B,
      ((Finset.univ.filter fun v : Fin N → ZMod 5 ↦ v ∈ twoLevelSet 5 N p q).filter
        fun v ↦ (⟨supp 1 v, supp 2 v⟩ : Σ _ : Finset (Fin N), Finset (Fin N)) = P).card =
      2 ^ (p + q) := by
    rintro ⟨S1, S2⟩ hP; rcases Finset.mem_sigma.mp hP with ⟨hS1, hS2⟩
    have hS1c : S1.card = p := (Finset.mem_powersetCard.mp hS1).2
    rcases Finset.mem_powersetCard.mp hS2 with ⟨hS2sub, hS2c⟩
    have hdisj : Disjoint S1 S2 :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ (Finset.mem_sdiff.mp (hS2sub hk2)).2 hk1
    let encode : ((S1 → Bool) × (S2 → Bool)) → (Fin N → ZMod 5) := fun ⟨b1, b2⟩ k ↦
      if hk1 : k ∈ S1 then if b1 ⟨k, hk1⟩ then 1 else 4
      else if hk2 : k ∈ S2 then if b2 ⟨k, hk2⟩ then 2 else 3 else 0
    have hinj : Set.InjOn encode (↑(Finset.univ : Finset ((S1 → Bool) × (S2 → Bool)))) := by
      rintro ⟨b1, b2⟩ _ ⟨b1', b2'⟩ _ heq
      refine Prod.ext (funext fun ⟨k, hk1⟩ ↦ ?_) (funext fun ⟨k, hk2⟩ ↦ ?_)
      · have hk := congrFun heq k; simp only [encode, hk1, ↓reduceDIte] at hk
        cases hb1 : b1 ⟨k, hk1⟩ <;> cases hb1' : b1' ⟨k, hk1⟩ <;> simp only [hb1, hb1'] at hk ⊢
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
      · have hk1 : k ∉ S1 := Finset.disjoint_right.mp hdisj hk2
        have hk := congrFun heq k; simp only [encode, hk1, hk2, ↓reduceDIte] at hk
        cases hb2 : b2 ⟨k, hk2⟩ <;> cases hb2' : b2' ⟨k, hk2⟩ <;> simp only [hb2, hb2'] at hk ⊢
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
    have himg : (Finset.univ : Finset ((S1 → Bool) × (S2 → Bool))).image encode =
        (Finset.univ.filter fun v : Fin N → ZMod 5 ↦ v ∈ twoLevelSet 5 N p q).filter
          fun v ↦ (⟨supp 1 v, supp 2 v⟩ : Σ _ : Finset (Fin N), Finset (Fin N)) = ⟨S1, S2⟩ := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        mem_twoLevelSet_iff, Sigma.mk.inj_iff, heq_eq_eq]
      refine ⟨fun ⟨⟨b1, b2⟩, hb⟩ ↦ ?_, fun ⟨_, hv1, hv2⟩ ↦ ?_⟩
      · subst hb
        have hc14 (b : Bool) : coordLevel 5 (if b then (1 : ZMod 5) else 4) = 1 := by
          cases b <;> decide
        have hc23 (b : Bool) : coordLevel 5 (if b then (2 : ZMod 5) else 3) = 2 := by
          cases b <;> decide
        have hs1 : supp 1 (encode ⟨b1, b2⟩) = S1 := by
          ext k; by_cases hk1 : k ∈ S1
          · simp [supp, encode, hk1, hc14]
          · by_cases hk2 : k ∈ S2 <;> simp [supp, encode, hk1, hk2, hc23, coordLevel_zero]
        have hs2 : supp 2 (encode ⟨b1, b2⟩) = S2 := by
          ext k; by_cases hk2 : k ∈ S2
          · simp [supp, encode, Finset.disjoint_right.mp hdisj hk2, hk2, hc23]
          · by_cases hk1 : k ∈ S1 <;> simp [supp, encode, hk1, hk2, hc14, coordLevel_zero]
        exact ⟨⟨(congrArg Finset.card hs1).trans hS1c,
          (congrArg Finset.card hs2).trans hS2c⟩, hs1, hs2⟩
      · subst hv1; subst hv2
        refine ⟨⟨fun ⟨k, _⟩ ↦ decide (v k = 1), fun ⟨k, _⟩ ↦ decide (v k = 2)⟩, funext fun k ↦ ?_⟩
        by_cases hk1 : k ∈ supp 1 v
        · rcases zmod5_level1.mp (Finset.mem_filter.mp hk1).2 with h1 | h4
          · simp [encode, hk1, h1]
          · simp [encode, hk1, h4, show (4 : ZMod 5) ≠ 1 by decide]
        · by_cases hk2 : k ∈ supp 2 v
          · have hk2' : k ∈ supp 2 v := hk2
            rcases zmod5_level2.mp (Finset.mem_filter.mp hk2').2 with h2 | h3
            · simp [encode, hk1, hk2, h2]
            · simp [encode, hk1, hk2, h3, show (3 : ZMod 5) ≠ 2 by decide]
          · have h1 : coordLevel 5 (v k) ≠ 1 := fun h ↦ hk1 (Finset.mem_filter.mpr ⟨mem_univ k, h⟩)
            have h2 : coordLevel 5 (v k) ≠ 2 := fun h ↦ hk2 (Finset.mem_filter.mpr ⟨mem_univ k, h⟩)
            have hle := coordLevel_le_two (v k)
            have hv0 : v k = 0 := (coordLevel_eq_zero_iff 5).mp (by omega)
            simp [encode, hk1, hk2, hv0]
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
      hS1c, hS2c, ← pow_add]
  have hB : B.card = Nat.choose N p * Nat.choose (N - p) q := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun S1 hS1 ↦ by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S1),
        Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hS1).2],
      Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hB]

/-- The two-level stratum `Σ_{p,q}` in `(ZMod 5)^4` as a `Finset`. -/
def twoLevelFinset (p q : ℕ) : Finset (Fin 4 → ZMod 5) :=
  Finset.univ.filter fun v ↦ v ∈ twoLevelSet 5 4 p q

theorem twoLevelFinset_def (p q : ℕ) :
    twoLevelFinset p q = Finset.univ.filter fun v ↦ v ∈ twoLevelSet 5 4 p q := by rfl

@[simp] theorem mem_twoLevelFinset_iff (p q : ℕ) (v : Fin 4 → ZMod 5) :
    v ∈ twoLevelFinset p q ↔ v ∈ twoLevelSet 5 4 p q := by
  rw [twoLevelFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ v)]

/-- Closed formula for `(twoLevelFinset p q).card` on `(ZMod 5)^4`. -/
theorem card_twoLevelFinset (p q : ℕ) :
    (twoLevelFinset p q).card = Nat.choose 4 p * Nat.choose (4 - p) q * 2 ^ (p + q) := by
  rw [twoLevelFinset_def, card_twoLevelSet_c5]

/-- Vertices of `(ZMod 5)^4` at path distance `≤ 3` from the origin. -/
def ball3Finset : Finset (Fin 4 → ZMod 5) := Finset.univ.filter fun v ↦ pathDist 5 4 v ≤ 3

theorem ball3Finset_def : ball3Finset = Finset.univ.filter fun v ↦ pathDist 5 4 v ≤ 3 := by rfl

@[simp] theorem mem_ball3Finset_iff (v : Fin 4 → ZMod 5) :
    v ∈ ball3Finset ↔ pathDist 5 4 v ≤ 3 := by
  rw [ball3Finset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ v)]

/-- `|Σ_{0,0}| = 1` in `(ZMod 5)^4`. -/
theorem card_twoLevelSet_0_0 : (twoLevelFinset 0 0).card = 1 := by rw [card_twoLevelFinset]; rfl
/-- `|Σ_{1,0}| = 8` in `(ZMod 5)^4`. -/
theorem card_twoLevelSet_1_0 : (twoLevelFinset 1 0).card = 8 := by rw [card_twoLevelFinset]; rfl
/-- `|Σ_{2,0}| = 24` in `(ZMod 5)^4`. -/
theorem card_twoLevelSet_2_0 : (twoLevelFinset 2 0).card = 24 := by rw [card_twoLevelFinset]; rfl
/-- `|Σ_{0,1}| = 8` in `(ZMod 5)^4`. -/
theorem card_twoLevelSet_0_1 : (twoLevelFinset 0 1).card = 8 := by rw [card_twoLevelFinset]; rfl
/-- `|Σ_{3,0}| = 32` in `(ZMod 5)^4`. -/
theorem card_twoLevelSet_3_0 : (twoLevelFinset 3 0).card = 32 := by rw [card_twoLevelFinset]; rfl
/-- `|Σ_{1,1}| = 48` in `(ZMod 5)^4`. -/
theorem card_twoLevelSet_1_1 : (twoLevelFinset 1 1).card = 48 := by rw [card_twoLevelFinset]; rfl

private lemma disjoint_twoLevelFinset {p₁ q₁ p₂ q₂ : ℕ} (hne : (p₁, q₁) ≠ (p₂, q₂)) :
    Disjoint (twoLevelFinset p₁ q₁) (twoLevelFinset p₂ q₂) :=
  Finset.disjoint_left.mpr fun _ hv1 hv2 ↦ by
    rw [mem_twoLevelFinset_iff, mem_twoLevelSet_iff] at hv1 hv2
    exact hne (Prod.ext (hv1.1.symm.trans hv2.1) (hv1.2.symm.trans hv2.2))

/-- Partition of the radius-`3` ball in `(ZMod 5)^4` into the six two-level strata `p + 2q ≤ 3`. -/
theorem ball3Finset_eq_union :
    ball3Finset =
      twoLevelFinset 0 0 ∪ twoLevelFinset 1 0 ∪ twoLevelFinset 2 0 ∪
      twoLevelFinset 0 1 ∪ twoLevelFinset 3 0 ∪ twoLevelFinset 1 1 := by
  ext v; simp only [mem_ball3Finset_iff, Finset.mem_union, mem_twoLevelFinset_iff,
    mem_twoLevelSet_iff, pathDist_eq_p_add_two_q]; omega

/-- The radius-`3` ball `B_3` in `(ZMod 5)^4` contains `121` vertices. -/
theorem card_ball3Finset : ball3Finset.card = 121 := by
  have hd (p q : ℕ) (S : Finset (Fin 4 → ZMod 5)) (h : Disjoint S (twoLevelFinset p q)) :
      (S ∪ twoLevelFinset p q).card = S.card + (twoLevelFinset p q).card :=
    Finset.card_union_of_disjoint h
  rw [ball3Finset_eq_union,
    hd 1 1 _ (by simp [disjoint_twoLevelFinset]), hd 3 0 _ (by simp [disjoint_twoLevelFinset]),
    hd 0 1 _ (by simp [disjoint_twoLevelFinset]), hd 2 0 _ (by simp [disjoint_twoLevelFinset]),
    hd 1 0 _ (disjoint_twoLevelFinset (by decide)),
    card_twoLevelSet_0_0, card_twoLevelSet_1_0, card_twoLevelSet_2_0,
    card_twoLevelSet_0_1, card_twoLevelSet_3_0, card_twoLevelSet_1_1]

/-! ### 2. Graph Fourier Transform, Spatial Cutoff `Q`, Spectral Cutoff `P`, and `PQ` -/

/-- Graph Fourier analysis operator `(F f)(k) = ∑_v f(v) conj(E_k(v))` on `(ZMod m)^N`. -/
noncomputable def graphFourierOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) where
  toFun f k := ∑ v : Fin N → ZMod m, f v * star (dftChar m N k v)
  map_add' _ _ := by ext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

@[simp] theorem graphFourierOp_apply (m N : ℕ) [NeZero m]
    (f : (Fin N → ZMod m) → ℂ) (k : Fin N → ZMod m) :
    graphFourierOp m N f k = ∑ v : Fin N → ZMod m, f v * star (dftChar m N k v) := by rfl

/-- Inverse graph Fourier transform `(F⁻¹ g)(v) = (1 / m^N) ∑_k g(k) E_k(v)` on `(ZMod m)^N`. -/
noncomputable def invGraphFourierOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) where
  toFun g v := ((1 : ℂ) / (m ^ N : ℕ)) * ∑ k : Fin N → ZMod m, g k * dftChar m N k v
  map_add' _ _ := by ext v; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring

@[simp] theorem invGraphFourierOp_apply (m N : ℕ) [NeZero m]
    (g : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    invGraphFourierOp m N g v =
      ((1 : ℂ) / (m ^ N : ℕ)) * ∑ k : Fin N → ZMod m, g k * dftChar m N k v := by rfl

private lemma dftChar_symm (m N : ℕ) (k v : Fin N → ZMod m) :
    dftChar m N k v = dftChar m N v k := by
  rw [dftChar_def, dftChar_def]
  exact congrArg (fun s ↦ Complex.exp (2 * Real.pi * Complex.I * s / m))
    (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

private theorem sum_star_exp_zmod (m : ℕ) [NeZero m] (a b : ZMod m) :
    (∑ k : ZMod m, star (Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (a.val : ℂ)) / m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (b.val : ℂ)) / m)) =
      if a = b then (m : ℂ) else 0 := by
  let δ : ℤ := (b.val : ℤ) - (a.val : ℤ)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ) / m)
  have hterm (k : ZMod m) :
      star (Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (a.val : ℂ)) / m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (b.val : ℂ)) / m) = ω ^ k.val := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1; simp only [δ, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, Int.cast_sub, Int.cast_natCast]; ring
  simp_rw [hterm]
  rw [Finset.sum_nbij ZMod.val (fun k _ ↦ Finset.mem_range.mpr (ZMod.val_lt k))
    (fun _ _ _ _ h ↦ ZMod.val_injective m h)
    (fun n hn ↦ ⟨(n : ZMod m), Finset.mem_coe.mpr (Finset.mem_univ _), by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]⟩) (fun _ _ ↦ rfl)]
  by_cases hab : a = b
  · subst hab; simp [ω, δ]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hωm : ω ^ m = 1 := by
      rw [← Complex.exp_nat_mul]; exact Complex.exp_eq_one_iff.mpr ⟨δ, by field_simp [hm0]⟩
    have hω1 : ω ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hδc : (δ : ℂ) = (n : ℂ) * (m : ℂ) := mul_left_cancel₀ h2piI <| by
        calc (2 * Real.pi * Complex.I) * (δ : ℂ)
            = (2 * Real.pi * Complex.I * (δ : ℂ) / m) * m := by field_simp [hm0]
          _ = ((n : ℂ) * (2 * Real.pi * Complex.I)) * m := by rw [hn]
          _ = (2 * Real.pi * Complex.I) * ((n : ℂ) * (m : ℂ)) := by ring
      have hδz : δ = n * (m : ℤ) := by exact_mod_cast hδc
      have ha_lt : (a.val : ℤ) < m := Nat.cast_lt.mpr (ZMod.val_lt a)
      have hb_lt : (b.val : ℤ) < m := Nat.cast_lt.mpr (ZMod.val_lt b)
      have hδ0 : δ = 0 := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simpa using hδz
        · rcases lt_or_gt_of_ne hn0 with hneg | hpos <;>
            nlinarith [Int.natCast_nonneg a.val, Int.natCast_nonneg b.val]
      exact hab (ZMod.val_injective m (by omega))
    have hgeom := mul_geom_sum ω m; rw [hωm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω1)

private theorem sum_star_dftChar_mul (m N : ℕ) [NeZero m] (w v : Fin N → ZMod m) :
    (∑ k : Fin N → ZMod m, star (dftChar m N k w) * dftChar m N k v) =
      if w = v then ((m ^ N : ℕ) : ℂ) else 0 := by
  have hprod (k : Fin N → ZMod m) : star (dftChar m N k w) * dftChar m N k v =
      ∏ j : Fin N,
        (star (Complex.exp (2 * Real.pi * Complex.I * ((k j).val * (w j).val : ℂ) / m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k j).val * (v j).val : ℂ) / m)) := by
    rw [dftChar_def, dftChar_def, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_div,
      Complex.exp_sum, Complex.exp_sum, star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j (x : ZMod m) ↦
    star (Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * ((w j).val : ℂ)) / m)) *
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) * ((v j).val : ℂ)) / m))]
  simp_rw [sum_star_exp_zmod]
  by_cases hwv : w = v
  · subst hwv; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hwv h).elim]
    obtain ⟨j0, hj0⟩ : ∃ j : Fin N, w j ≠ v j := by by_contra h; push Not at h; exact hwv (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim)

/-- Left Fourier inversion `F⁻¹ (F f) = f` on `(ZMod m)^N` (`[NeZero m]`). -/
theorem invGraphFourierOp_graphFourierOp (m N : ℕ) [NeZero m]
    (f : (Fin N → ZMod m) → ℂ) : invGraphFourierOp m N (graphFourierOp m N f) = f := by
  ext v; rw [invGraphFourierOp_apply]
  have hswap : (∑ k : Fin N → ZMod m, graphFourierOp m N f k * dftChar m N k v) =
      ∑ w : Fin N → ZMod m,
        f w * ∑ k : Fin N → ZMod m, star (dftChar m N k w) * dftChar m N k v := by
    simp_rw [graphFourierOp_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm0 : ((m : ℂ) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (NeZero.ne m))
  rw [hswap]; simp_rw [sum_star_dftChar_mul m N]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    one_div, Nat.cast_pow]
  rw [mul_comm (f v), ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]

/-- Right Fourier inversion `F (F⁻¹ g) = g` on `(ZMod m)^N` (`[NeZero m]`). -/
theorem graphFourierOp_invGraphFourierOp (m N : ℕ) [NeZero m]
    (g : (Fin N → ZMod m) → ℂ) : graphFourierOp m N (invGraphFourierOp m N g) = g := by
  ext k; rw [graphFourierOp_apply]
  have hswap : (∑ v : Fin N → ZMod m, invGraphFourierOp m N g v * star (dftChar m N k v)) =
      ((1 : ℂ) / (m ^ N : ℕ)) * ∑ l : Fin N → ZMod m, g l *
        ∑ v : Fin N → ZMod m, star (dftChar m N v k) * dftChar m N v l := by
    simp_rw [invGraphFourierOp_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by
      rw [dftChar_symm m N l v, dftChar_symm m N k v]; ring
  have hm0 : ((m : ℂ) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (NeZero.ne m))
  rw [hswap]; simp_rw [sum_star_dftChar_mul m N]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    one_div, Nat.cast_pow]
  rw [mul_comm (g k), ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]

/-- The graph Fourier transform as a `ℂ`-linear equivalence on `(ZMod m)^N` (`[NeZero m]`). -/
noncomputable def graphFourierEquiv (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) ≃ₗ[ℂ] ((Fin N → ZMod m) → ℂ) :=
  { graphFourierOp m N with
    invFun := invGraphFourierOp m N
    left_inv := invGraphFourierOp_graphFourierOp m N
    right_inv := graphFourierOp_invGraphFourierOp m N }

@[simp] theorem graphFourierEquiv_apply (m N : ℕ) [NeZero m]
    (f : (Fin N → ZMod m) → ℂ) : graphFourierEquiv m N f = graphFourierOp m N f := by rfl

@[simp] theorem graphFourierEquiv_symm_apply (m N : ℕ) [NeZero m]
    (g : (Fin N → ZMod m) → ℂ) : (graphFourierEquiv m N).symm g = invGraphFourierOp m N g := by
  rfl

private theorem inner_invGraphFourierOp (m N : ℕ) [NeZero m] (h f : (Fin N → ZMod m) → ℂ) :
    (∑ v : Fin N → ZMod m, star (invGraphFourierOp m N h v) * f v) =
      ((1 : ℂ) / (m ^ N : ℕ)) * ∑ k : Fin N → ZMod m, star (h k) * graphFourierOp m N f k := by
  simp only [invGraphFourierOp_apply, star_mul', star_div₀, star_one, star_natCast, star_sum,
    mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [graphFourierOp_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Spatial cutoff operator `(Q f)(v) = 1_{d(v) ≤ 3} f(v)` on `(ZMod 5)^4`. -/
def spatialCutoffOp : ((Fin 4 → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin 4 → ZMod 5) → ℂ) where
  toFun f v := if pathDist 5 4 v ≤ 3 then f v else 0
  map_add' _ _ := by ext v; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] theorem spatialCutoffOp_apply (f : (Fin 4 → ZMod 5) → ℂ) (v : Fin 4 → ZMod 5) :
    spatialCutoffOp f v = if pathDist 5 4 v ≤ 3 then f v else 0 := by rfl

/-- Idempotence `Q ∘ Q = Q` of `spatialCutoffOp`. -/
theorem spatialCutoffOp_idem : spatialCutoffOp ∘ₗ spatialCutoffOp = spatialCutoffOp :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.comp_apply, spatialCutoffOp_apply]; split_ifs <;> rfl

/-- Self-adjointness of `spatialCutoffOp` with respect to the standard `ℓ²` inner product. -/
theorem spatialCutoffOp_isSelfAdjoint (f g : (Fin 4 → ZMod 5) → ℂ) :
    (∑ v : Fin 4 → ZMod 5, star (spatialCutoffOp f v) * g v) =
      ∑ v : Fin 4 → ZMod 5, star (f v) * spatialCutoffOp g v :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [spatialCutoffOp_apply]; split_ifs <;> simp

/-- The range of `spatialCutoffOp` on `(ZMod 5)^4` has complex dimension `121`. -/
theorem finrank_range_spatialCutoffOp :
    Module.finrank ℂ (LinearMap.range spatialCutoffOp) = 121 := by
  let emb (c : ball3Finset → ℂ) : (Fin 4 → ZMod 5) → ℂ :=
    fun v ↦ if hv : v ∈ ball3Finset then c ⟨v, hv⟩ else 0
  have heq (c : ball3Finset → ℂ) : spatialCutoffOp (emb c) = emb c := by
    ext v; rw [spatialCutoffOp_apply]; by_cases hv : v ∈ ball3Finset
    · simp only [emb, (mem_ball3Finset_iff v).mp hv, ↓reduceIte, hv, ↓reduceDIte]
    · simp only [emb, mt (mem_ball3Finset_iff v).mpr hv, ↓reduceIte, hv, ↓reduceDIte]
  let e : (ball3Finset → ℂ) ≃ₗ[ℂ] LinearMap.range spatialCutoffOp :=
    { toFun := fun c ↦ ⟨emb c, emb c, heq c⟩
      map_add' := fun a b ↦ Subtype.ext <| funext fun v ↦ by
        by_cases hv : v ∈ ball3Finset
        · simp only [emb, hv, ↓reduceDIte, AddMemClass.coe_add, Pi.add_apply]
        · simp only [emb, hv, ↓reduceDIte, AddMemClass.coe_add, Pi.add_apply, add_zero]
      map_smul' := fun r a ↦ Subtype.ext <| funext fun v ↦ by
        by_cases hv : v ∈ ball3Finset
        · simp only [emb, hv, ↓reduceDIte, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
        · simp only [emb, hv, ↓reduceDIte, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, mul_zero]
      invFun := fun g u ↦ g.1 u.1
      left_inv := fun _ ↦ funext fun ⟨v, hv⟩ ↦ by simp only [emb, hv, ↓reduceDIte]
      right_inv := fun ⟨_, _, hgf⟩ ↦ Subtype.ext <| funext fun v ↦ by
        by_cases hv : v ∈ ball3Finset
        · simp only [emb, hv, ↓reduceDIte]
        · simp only [emb, hv, ↓reduceDIte, ← hgf, spatialCutoffOp_apply]
          exact (ite_eq_right_iff.mpr fun h ↦ (hv ((mem_ball3Finset_iff v).mpr h)).elim).symm }
  rw [e.symm.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_ball3Finset]

/-- Spectral cutoff operator `P = F⁻¹ ∘ Q ∘ F` on `(ZMod 5)^4`. -/
noncomputable def spectralCutoffOp : ((Fin 4 → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin 4 → ZMod 5) → ℂ) :=
  invGraphFourierOp 5 4 ∘ₗ spatialCutoffOp ∘ₗ graphFourierOp 5 4

theorem spectralCutoffOp_def :
    spectralCutoffOp = invGraphFourierOp 5 4 ∘ₗ spatialCutoffOp ∘ₗ graphFourierOp 5 4 := by rfl

/-- Idempotence `P ∘ P = P` of `spectralCutoffOp`. -/
theorem spectralCutoffOp_idem : spectralCutoffOp ∘ₗ spectralCutoffOp = spectralCutoffOp :=
  LinearMap.ext fun f ↦ by
    simp only [spectralCutoffOp_def, LinearMap.comp_apply,
      graphFourierOp_invGraphFourierOp 5 4]
    exact congrArg (invGraphFourierOp 5 4)
      (LinearMap.congr_fun spatialCutoffOp_idem (graphFourierOp 5 4 f))

/-- Self-adjointness of `spectralCutoffOp` with respect to the standard `ℓ²` inner product. -/
theorem spectralCutoffOp_isSelfAdjoint (f g : (Fin 4 → ZMod 5) → ℂ) :
    (∑ v : Fin 4 → ZMod 5, star (spectralCutoffOp f v) * g v) =
      ∑ v : Fin 4 → ZMod 5, star (f v) * spectralCutoffOp g v := by
  have hr : (∑ v : Fin 4 → ZMod 5, star (f v) * spectralCutoffOp g v) =
      ((1 : ℂ) / (5 ^ 4 : ℕ)) * ∑ k : Fin 4 → ZMod 5,
        star (graphFourierOp 5 4 f k) * spatialCutoffOp (graphFourierOp 5 4 g) k := by
    have hs := congrArg star
      (inner_invGraphFourierOp 5 4 (spatialCutoffOp (graphFourierOp 5 4 g)) f)
    simp only [star_sum, star_mul', star_star, star_div₀, star_one, star_natCast] at hs
    rw [spectralCutoffOp_def]; simp only [LinearMap.comp_apply]; simpa only [mul_comm] using hs
  rw [hr, spectralCutoffOp_def]; simp only [LinearMap.comp_apply]
  rw [inner_invGraphFourierOp 5 4, spatialCutoffOp_isSelfAdjoint]

/-- The range of `spectralCutoffOp` on `(ZMod 5)^4` has complex dimension `121`. -/
theorem finrank_range_spectralCutoffOp :
    Module.finrank ℂ (LinearMap.range spectralCutoffOp) = 121 := by
  let e : LinearMap.range spatialCutoffOp ≃ₗ[ℂ] LinearMap.range spectralCutoffOp :=
    { toFun := fun g ↦ ⟨invGraphFourierOp 5 4 g.1, by
        obtain ⟨f, hf⟩ := g.2
        exact ⟨invGraphFourierOp 5 4 f, by
          simp only [spectralCutoffOp_def, LinearMap.comp_apply,
            graphFourierOp_invGraphFourierOp 5 4, hf]⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (invGraphFourierOp 5 4) a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul (invGraphFourierOp 5 4) c a.1)
      invFun := fun h ↦ ⟨graphFourierOp 5 4 h.1, by
        obtain ⟨f, hf⟩ := h.2
        exact ⟨graphFourierOp 5 4 f, by
          rw [← hf, spectralCutoffOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
            graphFourierOp_invGraphFourierOp 5 4]⟩⟩
      left_inv := fun g ↦ Subtype.ext (graphFourierOp_invGraphFourierOp 5 4 g.1)
      right_inv := fun h ↦ Subtype.ext (invGraphFourierOp_graphFourierOp 5 4 h.1) }
  rw [e.symm.finrank_eq, finrank_range_spatialCutoffOp]

/-- Spatio-spectral limiting operator `P ∘ Q` on `(ZMod 5)^4`. -/
noncomputable def sslOp : ((Fin 4 → ZMod 5) → ℂ) →ₗ[ℂ] ((Fin 4 → ZMod 5) → ℂ) :=
  spectralCutoffOp ∘ₗ spatialCutoffOp

theorem sslOp_def : sslOp = spectralCutoffOp ∘ₗ spatialCutoffOp := by rfl

/-- Adjoint relation `⟨P Q f, g⟩ = ⟨f, Q P g⟩` for `sslOp = P ∘ Q`. -/
theorem sslOp_adjoint (f g : (Fin 4 → ZMod 5) → ℂ) :
    (∑ v : Fin 4 → ZMod 5, star (sslOp f v) * g v) =
      ∑ v : Fin 4 → ZMod 5, star (f v) * (spatialCutoffOp ∘ₗ spectralCutoffOp) g v := by
  simp only [sslOp_def, LinearMap.comp_apply]
  rw [spectralCutoffOp_isSelfAdjoint, spatialCutoffOp_isSelfAdjoint]

/-- Self-adjointness of the compressed spatio-spectral operator `Q ∘ P ∘ Q`. -/
theorem spatialCutoff_spectralCutoff_spatialCutoff_isSelfAdjoint
    (f g : (Fin 4 → ZMod 5) → ℂ) :
    (∑ v : Fin 4 → ZMod 5,
        star ((spatialCutoffOp ∘ₗ spectralCutoffOp ∘ₗ spatialCutoffOp) f v) * g v) =
      ∑ v : Fin 4 → ZMod 5,
        star (f v) * (spatialCutoffOp ∘ₗ spectralCutoffOp ∘ₗ spatialCutoffOp) g v := by
  simp only [LinearMap.comp_apply]
  rw [spatialCutoffOp_isSelfAdjoint, spectralCutoffOp_isSelfAdjoint, spatialCutoffOp_isSelfAdjoint]

end Papers.arxiv_2012_11752.SSL
