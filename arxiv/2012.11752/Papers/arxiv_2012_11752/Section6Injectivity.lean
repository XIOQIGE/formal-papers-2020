module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2012_11752.Section6EvenBlock

/-!
# Injectivity of `P` on `range Q` and `121` Eigenvectors of `Q P Q` and `P Q`

This module combines the `w = 1, 2, 3, 4` odd-coordinate block reductions with `Section6EvenBlock`
(`w = 0`) and `Section6Parity` to prove that `spectralCutoffOp` ($P = F^{-1} Q F$) is injective on
the $121$-dimensional range of `spatialCutoffOp` ($Q$) on $\mathcal{C}_5^4$
(`spectralCutoffOp_injOn_range_spatialCutoffOp`), and deduces via the spectral theorem for the
self-adjoint compression $Q P Q$ that:

1. $Q P Q$ admits an orthonormal basis of $121$ eigenvectors $\{u_i\}_{i=0}^{120}$ in
   $\mathrm{range}(Q)$ with strictly positive eigenvalues $\mu_i > 0$
   (`exists_eigenvectors_q_p_q`).
2. `sslOp` ($P Q$) admits $121$ linearly independent eigenvectors $w_i = P u_i$ in
   $\mathrm{range}(P)$ with the same positive eigenvalues $\mu_i > 0$
   (`exists_linearIndependent_eigenvectors_sslOp`).

## Main declarations

- `Papers.arxiv_2012_11752.SSL.spectralCutoffOp_eq_zero_of_spatialCutoffOp`,
  `spectralCutoffOp_injOn_range_spatialCutoffOp`.
- `Papers.arxiv_2012_11752.SSL.exists_eigenvectors_q_p_q`,
  `exists_linearIndependent_eigenvectors_sslOp`.

## Source correspondence

Formalizes Section 6 (`hl_jfaa_2020.tex`, lines 724–725) of
Hogan–Lakey (`arXiv:2012.11752`): injectivity of $P$ on $\mathrm{range}(Q)$ and existence of
$121$ linearly independent eigenvectors.

## Formalization Notes

Line 725 calls $P Q$ (`sslOp`) "self-adjoint". As proved in `Errata.c5_sslOp_not_selfAdjoint`, $P Q$
is not self-adjoint ($P Q^* = Q P$ by `sslOp_adjoint`); instead `Q P Q` is self-adjoint
(`spatialCutoff_spectralCutoff_spatialCutoff_isSelfAdjoint`), and its $121$ positive-eigenvalue
orthonormal eigenvectors in $\mathrm{range}(Q)$ map under $P$ to $121$ linearly independent
eigenvectors of $P Q$ in $\mathrm{range}(P)$.
-/

public section

namespace Papers.arxiv_2012_11752.SSL

open Finset

private lemma eq_zero_of_canon_w4 {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 4 then (-1 : ℂ) else 1) • h) :
    h = 0 := by
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
  have hno : ∀ a : Fin 4 → Fin 3, ¬ IsCanon 4 (emb3 a) := by decide
  exact (hno a hv).elim

private lemma eq_zero_of_canon_w3 {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 3 then (-1 : ℂ) else 1) • h) :
    h = 0 := by
  have hunique : ∀ a : Fin 4 → Fin 3, IsCanon 3 (emb3 a) → emb3 a = ![1, 1, 1, 0] := by decide
  have his1 : IsCanon 3 ![1, 1, 1, 0] := by decide
  have hk1 : kProd 3 ![1, 1, 1, 0] ![1, 1, 1, 0] = 1 := kProd_w3_self
  have hcan : canonFinset 3 = {![1, 1, 1, 0]} := by
    ext v; rw [mem_canonFinset_iff, Finset.mem_singleton]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ his1⟩
    obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
    exact hunique a hv
  have h0 := canon_kernel_eq_zero (by omega : 3 ≤ 4) hQ hFQ href his1
  rw [hcan, Finset.sum_singleton, hk1, zAlphaToComplex.map_one, one_mul] at h0
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  have hv1 : v = ![1, 1, 1, 0] := by
    obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
    exact hunique a hv
  rw [hv1, h0]

private lemma eq_zero_of_canon_w2 {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 2 then (-1 : ℂ) else 1) • h) :
    h = 0 := by
  have hmem : ∀ j : Fin 5, IsCanon 2 (reps2 j) := by decide
  have hinj : Function.Injective reps2 := by decide
  have hcov : ∀ a : Fin 4 → Fin 3, IsCanon 2 (emb3 a) → ∃ j : Fin 5, emb3 a = reps2 j := by
    decide
  have hcan : canonFinset 2 = Finset.univ.image reps2 := by
    ext v; rw [mem_canonFinset_iff, Finset.mem_image]
    refine ⟨fun hv ↦ ?_, fun ⟨j, _, hj⟩ ↦ hj ▸ hmem j⟩
    obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
    obtain ⟨j, hj⟩ := hcov a hv
    exact ⟨j, Finset.mem_univ j, hj.symm⟩
  let c : Fin 5 → ℂ := fun j ↦ h (reps2 j)
  have hmul : Matrix.mulVec (mat2.map zAlphaToComplex) c = 0 := by
    ext i
    have hi := canon_kernel_eq_zero (by omega : 2 ≤ 4) hQ hFQ href (hmem i)
    rw [hcan, Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)] at hi
    simpa [Matrix.mulVec, dotProduct, mat2_apply, c] using hi
  have hc0 : c = 0 := eq_zero_of_mulVec_block2 hmul
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
  obtain ⟨j, hj⟩ := hcov a hv
  rw [hj]; exact congrFun hc0 j

private lemma permSwap12_sq : permSwap12 * permSwap12 = 1 := by decide

private lemma permSwap12_fix0 (j : Fin 4) : (permSwap12.symm j).val < 1 ↔ j.val < 1 := by
  revert j; decide

private lemma permSwap12_lt_one (j : Fin 4) : (permSwap12 j).val < 1 ↔ j.val < 1 := by
  revert j; decide

private lemma eq_zero_of_canon_w1_pos {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 1 then (-1 : ℂ) else 1) • h)
    (hsym : permOp permSwap12 h = h) : h = 0 := by
  let orb (j : Fin 10) : Finset (Fin 4 → ZMod 5) := {reps1p j, reps1p j ∘ permSwap12}
  have hmem : ∀ j : Fin 10, IsCanon 1 (reps1p j) := by decide
  have hdisj : ∀ i j : Fin 10, i ≠ j → Disjoint (orb i) (orb j) := by decide
  have hcov : ∀ a : Fin 4 → Fin 3, IsCanon 1 (emb3 a) →
      ∃ j : Fin 10, emb3 a ∈ orb j := by decide
  have hperm_canon : ∀ v : Fin 4 → ZMod 5, IsCanon 1 v → IsCanon 1 (v ∘ permSwap12) := fun v hv ↦ by
    refine ⟨by rw [pathDist_comp_perm]; exact hv.1, fun j ↦ ?_⟩
    have hj := hv.2 (permSwap12 j)
    have hp := permSwap12_lt_one j
    exact ⟨fun h1 ↦ hj.1 (hp.mpr h1), fun h1 ↦ hj.2 (fun h2 ↦ h1 (hp.mp h2))⟩
  have hcan : canonFinset 1 = (Finset.univ : Finset (Fin 10)).biUnion orb := by
    ext v; rw [mem_canonFinset_iff, Finset.mem_biUnion]
    refine ⟨fun hv ↦ ?_, fun ⟨j, _, hj⟩ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
      obtain ⟨j, hj⟩ := hcov a hv
      exact ⟨j, Finset.mem_univ j, hj⟩
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hmem j
      · rw [Finset.mem_singleton.mp hj']; exact hperm_canon _ (hmem j)
  let c : Fin 10 → ℂ := fun j ↦ h (reps1p j)
  have hmul : Matrix.mulVec (mat1p.map zAlphaToComplex) c = 0 := by
    ext i
    have hi := canon_kernel_eq_zero (by omega : 1 ≤ 4) hQ hFQ href (hmem i)
    rw [hcan, Finset.sum_biUnion (fun x _ y _ hxy ↦ hdisj x y hxy)] at hi
    have horb (j : Fin 10) :
        (∑ v ∈ orb j, zAlphaToComplex (kProd 1 (reps1p i) v) * h v) =
          zAlphaToComplex (mat1p i j) * c j := by
      have hv' : h (reps1p j ∘ permSwap12) = c j := by
        simpa [permOp_apply] using congrFun hsym (reps1p j)
      by_cases heq : reps1p j ∘ permSwap12 = reps1p j
      · have horb_eq : orb j = {reps1p j} := by simp [orb, heq]
        rw [horb_eq, Finset.sum_singleton]
        simp [mat1p_apply, heq, c]
      · have hne : reps1p j ≠ reps1p j ∘ permSwap12 := Ne.symm heq
        rw [Finset.sum_pair hne, hv']
        simp only [mat1p_apply, heq, ↓reduceIte, map_add]
        change zAlphaToComplex (kProd 1 (reps1p i) (reps1p j)) * c j +
            zAlphaToComplex (kProd 1 (reps1p i) (reps1p j ∘ permSwap12)) * c j =
          (zAlphaToComplex (kProd 1 (reps1p i) (reps1p j)) +
            zAlphaToComplex (kProd 1 (reps1p i) (reps1p j ∘ permSwap12))) * c j
        ring
    simp_rw [horb] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  have hc0 : c = 0 := eq_zero_of_mulVec_block1p hmul
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
  obtain ⟨j, hj⟩ := hcov a hv
  rcases Finset.mem_insert.mp hj with h0 | h1
  · rw [h0]; exact congrFun hc0 j
  · rw [Finset.mem_singleton.mp h1, ← permOp_apply permSwap12 h (reps1p j), hsym]
    exact congrFun hc0 j

private lemma eq_zero_of_canon_w1_neg {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 1 then (-1 : ℂ) else 1) • h)
    (hanti : permOp permSwap12 h = -h) : h = 0 := by
  let orb (j : Fin 4) : Finset (Fin 4 → ZMod 5) := {reps1m j, reps1m j ∘ permSwap12}
  have hmem : ∀ j : Fin 4, IsCanon 1 (reps1m j) ∧ reps1m j ∘ permSwap12 ≠ reps1m j := by decide
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (orb i) (orb j) := by decide
  have hcov : ∀ a : Fin 4 → Fin 3, IsCanon 1 (emb3 a) → emb3 a ∘ permSwap12 ≠ emb3 a →
      ∃ j : Fin 4, emb3 a ∈ orb j := by decide
  have hfix0 (v : Fin 4 → ZMod 5) (hf : v ∘ permSwap12 = v) : h v = 0 := by
    have hv := congrFun hanti v
    rw [permOp_apply, hf, Pi.neg_apply] at hv
    linear_combination (1 / 2 : ℂ) * hv
  have hsub : (Finset.univ : Finset (Fin 4)).biUnion orb ⊆ canonFinset 1 := by
    intro v hv; rw [Finset.mem_biUnion] at hv; obtain ⟨j, _, hj⟩ := hv
    rw [mem_canonFinset_iff]
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact (hmem j).1
    · rw [Finset.mem_singleton.mp hj']
      refine ⟨by rw [pathDist_comp_perm]; exact (hmem j).1.1, fun k ↦ ?_⟩
      have hk := (hmem j).1.2 (permSwap12 k)
      have hp := permSwap12_lt_one k
      exact ⟨fun h1 ↦ hk.1 (hp.mpr h1), fun h1 ↦ hk.2 (fun h2 ↦ h1 (hp.mp h2))⟩
  let c : Fin 4 → ℂ := fun j ↦ h (reps1m j)
  have hmul : Matrix.mulVec (mat1m.map zAlphaToComplex) c = 0 := by
    ext i
    have hi := canon_kernel_eq_zero (by omega : 1 ≤ 4) hQ hFQ href (hmem i).1
    rw [← Finset.sum_subset hsub (fun v hv hvnot ↦ ?_),
      Finset.sum_biUnion (fun x _ y _ hxy ↦ hdisj x y hxy)] at hi
    · have horb (j : Fin 4) :
          (∑ v ∈ orb j, zAlphaToComplex (kProd 1 (reps1m i) v) * h v) =
            zAlphaToComplex (mat1m i j) * c j := by
        have hne : reps1m j ≠ reps1m j ∘ permSwap12 := Ne.symm (hmem j).2
        have hv' : h (reps1m j ∘ permSwap12) = -c j := by
          simpa [permOp_apply] using congrFun hanti (reps1m j)
        rw [Finset.sum_pair hne, hv']
        simp only [mat1m_apply, map_sub]
        change zAlphaToComplex (kProd 1 (reps1m i) (reps1m j)) * c j +
            zAlphaToComplex (kProd 1 (reps1m i) (reps1m j ∘ permSwap12)) * (-c j) =
          (zAlphaToComplex (kProd 1 (reps1m i) (reps1m j)) -
            zAlphaToComplex (kProd 1 (reps1m i) (reps1m j ∘ permSwap12))) * c j
        ring
      simp_rw [horb] at hi
      simpa [Matrix.mulVec, dotProduct] using hi
    · rw [mem_canonFinset_iff] at hv
      by_cases hfx : v ∘ permSwap12 = v
      · rw [hfix0 v hfx, mul_zero]
      · exfalso; obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
        obtain ⟨j, hj⟩ := hcov a hv hfx
        exact hvnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have hc0 : c = 0 := eq_zero_of_mulVec_block1m hmul
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  by_cases hfx : v ∘ permSwap12 = v
  · exact hfix0 v hfx
  · obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
    obtain ⟨j, hj⟩ := hcov a hv hfx
    have hc0j : h (reps1m j) = 0 := congrFun hc0 j
    rcases Finset.mem_insert.mp hj with h0 | h1
    · rw [h0, hc0j]
    · rw [Finset.mem_singleton.mp h1, ← permOp_apply permSwap12 h (reps1m j), hanti, Pi.neg_apply,
        hc0j, neg_zero]

private lemma eq_zero_of_canon_w1 {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 1 then (-1 : ℂ) else 1) • h) :
    h = 0 := by
  let hp : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (h + permOp permSwap12 h)
  let hm : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (h - permOp permSwap12 h)
  have hdec : h = hp + hm := by ext v; simp only [hp, hm, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]; ring
  obtain ⟨hQp, hFQp, hrefp⟩ := canon_permOp_eq_zero_iff (by omega : 1 ≤ 4) permSwap12
    permSwap12_fix0 hQ hFQ href
  have hsq : permOp permSwap12 (permOp permSwap12 h) = h := by
    rw [permOp_mul, permSwap12_sq, permOp_one]
  have hp0 : hp = 0 := by
    refine eq_zero_of_canon_w1_pos ?_ ?_ (fun j ↦ ?_) ?_
    · dsimp only [hp]; rw [map_smul, map_add, hQ, hQp]
    · dsimp only [hp]; rw [map_smul, map_add, map_smul, map_add, hFQ, hFQp, add_zero, smul_zero]
    · dsimp only [hp]; rw [map_smul, map_add, href j, hrefp j, ← smul_add, smul_comm]
    · dsimp only [hp]; rw [map_smul, map_add, hsq, add_comm]
  have hm0 : hm = 0 := by
    refine eq_zero_of_canon_w1_neg ?_ ?_ (fun j ↦ ?_) ?_
    · dsimp only [hm]; rw [map_smul, map_sub, hQ, hQp]
    · dsimp only [hm]; rw [map_smul, map_sub, map_smul, map_sub, hFQ, hFQp, sub_zero, smul_zero]
    · dsimp only [hm]; rw [map_smul, map_sub, href j, hrefp j, ← smul_sub, smul_comm]
    · dsimp only [hm]; rw [map_smul, map_sub, hsq, ← neg_sub, smul_neg]
  rw [hdec, hp0, hm0, add_zero]

private lemma eq_zero_of_canon_any {w : ℕ} (hw : w ≤ 4) {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < w then (-1 : ℂ) else 1) • h) :
    h = 0 := by
  interval_cases w
  · exact eq_zero_of_canon_w0 hQ hFQ href
  · exact eq_zero_of_canon_w1 hQ hFQ href
  · exact eq_zero_of_canon_w2 hQ hFQ href
  · exact eq_zero_of_canon_w3 hQ hFQ href
  · exact eq_zero_of_canon_w4 hQ href

/-! ### Injectivity of `P` on `range Q` and `121` Eigenvectors -/

/-- If `Q f = f` and `P f = 0` on `C_5^4`, then `f = 0`. -/
theorem spectralCutoffOp_eq_zero_of_spatialCutoffOp {f : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp f = f) (hP : spectralCutoffOp f = 0) : f = 0 := by
  have hFQ : spatialCutoffOp (graphFourierOp 5 4 f) = 0 := by
    have h1 := congrArg (graphFourierOp 5 4) hP
    rwa [spectralCutoffOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
      graphFourierOp_invGraphFourierOp 5 4, map_zero] at h1
  have hpart (s : Fin 4 → Bool) : parityProj s f = 0 := by
    let g := parityProj s f
    have hgQ : spatialCutoffOp g = g := by rw [spatialCutoffOp_parityProj, hQ]
    have hgFQ : spatialCutoffOp (graphFourierOp 5 4 g) = 0 := by
      simp only [g]
      rw [graphFourierOp_parityProj, spatialCutoffOp_parityProj, hFQ, map_zero]
    have hgref (j : Fin 4) : reflectOp 5 4 j g = (if s j then (-1 : ℂ) else 1) • g :=
      reflectOp_parityProj s j f
    let τ := sortOddPerm s
    let w := oddCount s
    have hw : w ≤ 4 := oddCount_le_four s
    let h := permOp τ⁻¹ g
    have hhQ : spatialCutoffOp h = h := by
      rw [← LinearMap.comp_apply, ← permOp_comm_spatialCutoffOp, LinearMap.comp_apply, hgQ]
    have hhFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0 := by
      rw [graphFourierOp_permOp, ← LinearMap.comp_apply, ← permOp_comm_spatialCutoffOp,
        LinearMap.comp_apply, hgFQ, map_zero]
    have hhref (j : Fin 4) :
        reflectOp 5 4 j h = (if j.val < w then (-1 : ℂ) else 1) • h := by
      rw [reflectOp_permOp, show (τ⁻¹).symm = τ from rfl, hgref (τ j), map_smul,
        sortOddPerm_spec s j]
      simp only [w, decide_eq_true_eq]; rfl
    have hh0 : h = 0 := eq_zero_of_canon_any hw hhQ hhFQ hhref
    calc parityProj s f = permOp 1 g := (permOp_one g).symm
      _ = permOp (τ * τ⁻¹) g := by simp
      _ = permOp τ h := (permOp_mul τ τ⁻¹ g).symm
      _ = 0 := by rw [hh0, map_zero]
  calc f = LinearMap.id f := rfl
    _ = (∑ s : Fin 4 → Bool, parityProj s) f := by rw [← sum_parityProj]
    _ = ∑ s : Fin 4 → Bool, parityProj s f := LinearMap.sum_apply _ _ _
    _ = 0 := Finset.sum_eq_zero fun s _ ↦ hpart s

/-- Line 724: `spectralCutoffOp` (`P`) is injective on `LinearMap.range spatialCutoffOp`
(`range Q`). -/
theorem spectralCutoffOp_injOn_range_spatialCutoffOp :
    Set.InjOn spectralCutoffOp (LinearMap.range spatialCutoffOp) := by
  intro f₁ ⟨g₁, hg₁⟩ f₂ ⟨g₂, hg₂⟩ heq
  have hQdiff : spatialCutoffOp (f₁ - f₂) = f₁ - f₂ := by
    rw [map_sub, ← hg₁, ← hg₂, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      spatialCutoffOp_idem]
  have hPdiff : spectralCutoffOp (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
  exact sub_eq_zero.mp (spectralCutoffOp_eq_zero_of_spatialCutoffOp hQdiff hPdiff)

private noncomputable def toEuclid :
    ((Fin 4 → ZMod 5) → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 4 → ZMod 5) :=
  (WithLp.linearEquiv 2 ℂ ((Fin 4 → ZMod 5) → ℂ)).symm

private lemma toEuclid_inner (f g : (Fin 4 → ZMod 5) → ℂ) :
    @inner ℂ (EuclideanSpace ℂ (Fin 4 → ZMod 5)) _ (toEuclid f) (toEuclid g) =
      ∑ v : Fin 4 → ZMod 5, star (f v) * g v := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [RCLike.inner_apply', Complex.star_def]; rfl

/-- Line 725 (compressed self-adjoint operator `Q P Q`): `Q P Q` admits `121` orthonormal
eigenvectors `{u_i}` in `range Q` with strictly positive eigenvalues `0 < μ_i`. -/
theorem exists_eigenvectors_q_p_q :
    ∃ (u : Fin 121 → ((Fin 4 → ZMod 5) → ℂ)) (μ : Fin 121 → ℝ),
      (∀ i : Fin 121, u i ∈ LinearMap.range spatialCutoffOp) ∧
      (∀ i : Fin 121, 0 < μ i) ∧
      (∀ i : Fin 121,
        (spatialCutoffOp ∘ₗ spectralCutoffOp ∘ₗ spatialCutoffOp) (u i) = (μ i : ℂ) • u i) ∧
      (∀ i j : Fin 121, (∑ v : Fin 4 → ZMod 5, star (u i v) * u j v) = if i = j then 1 else 0) ∧
      LinearIndependent ℂ u := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 4 → ZMod 5)) :=
    (LinearMap.range spatialCutoffOp).map toEuclid.toLinearMap
  have hdim : Module.finrank ℂ W = 121 := by
    rw [LinearEquiv.finrank_map_eq, finrank_range_spatialCutoffOp]
  let qpq := spatialCutoffOp ∘ₗ spectralCutoffOp ∘ₗ spatialCutoffOp
  let T : W →ₗ[ℂ] W :=
    { toFun := fun x ↦
        ⟨toEuclid (qpq (toEuclid.symm x.1)), Submodule.mem_map.mpr
          ⟨qpq (toEuclid.symm x.1), ⟨(spectralCutoffOp ∘ₗ spatialCutoffOp) (toEuclid.symm x.1),
            rfl⟩, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add])
      map_smul' := fun c x ↦ Subtype.ext (by
        simp only [SetLike.val_smul, RingHom.id_apply, map_smul]) }
  have hT : T.IsSymmetric := fun x y ↦ by
    change @inner ℂ (EuclideanSpace ℂ (Fin 4 → ZMod 5)) _ (T x).1 y.1 =
      @inner ℂ (EuclideanSpace ℂ (Fin 4 → ZMod 5)) _ x.1 (T y).1
    have hx : x.1 = toEuclid (toEuclid.symm x.1) := (toEuclid.apply_symm_apply x.1).symm
    have hy : y.1 = toEuclid (toEuclid.symm y.1) := (toEuclid.apply_symm_apply y.1).symm
    conv_lhs => rw [hy]
    conv_rhs => rw [hx]
    change @inner ℂ _ _ (toEuclid (qpq (toEuclid.symm x.1))) (toEuclid (toEuclid.symm y.1)) =
      @inner ℂ _ _ (toEuclid (toEuclid.symm x.1)) (toEuclid (qpq (toEuclid.symm y.1)))
    rw [toEuclid_inner, toEuclid_inner]
    exact spatialCutoff_spectralCutoff_spatialCutoff_isSelfAdjoint _ _
  let b := hT.eigenvectorBasis hdim
  let μ := hT.eigenvalues hdim
  let u : Fin 121 → ((Fin 4 → ZMod 5) → ℂ) := fun i ↦ toEuclid.symm (b i).1
  have hu_mem (i : Fin 121) : u i ∈ LinearMap.range spatialCutoffOp := by
    obtain ⟨f, hf, hfeq⟩ := Submodule.mem_map.mp (b i).2
    have h1 : toEuclid.symm (b i).1 = f := by rw [← hfeq]; exact toEuclid.symm_apply_apply f
    change toEuclid.symm (b i).1 ∈ LinearMap.range spatialCutoffOp
    rwa [h1]
  have hu_orth (i j : Fin 121) :
      (∑ v : Fin 4 → ZMod 5, star (u i v) * u j v) = if i = j then 1 else 0 := by
    have hbij : @inner ℂ W _ (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite i j
    have hcoe : @inner ℂ (EuclideanSpace ℂ (Fin 4 → ZMod 5)) _
        (toEuclid (u i)) (toEuclid (u j)) = @inner ℂ W _ (b i) (b j) := by
      simp only [u, toEuclid.apply_symm_apply]; rfl
    rw [← toEuclid_inner, hcoe, hbij]
  have hu_eig (i : Fin 121) : qpq (u i) = (μ i : ℂ) • u i := by
    have hb := congrArg (fun x : W ↦ toEuclid.symm x.1) (hT.apply_eigenvectorBasis hdim i)
    change toEuclid.symm (toEuclid (qpq (u i))) = toEuclid.symm ↑((μ i : ℂ) • b i) at hb
    rwa [toEuclid.symm_apply_apply, SetLike.val_smul, map_smul] at hb
  have hμ_pos (i : Fin 121) : 0 < μ i := by
    obtain ⟨g, hg⟩ := hu_mem i
    have hQi : spatialCutoffOp (u i) = u i := by
      rw [← hg, ← LinearMap.comp_apply, spatialCutoffOp_idem]
    have hPu_ne : spectralCutoffOp (u i) ≠ 0 := by
      intro h0
      have hsub := spectralCutoffOp_injOn_range_spatialCutoffOp (hu_mem i)
        (LinearMap.range spatialCutoffOp).zero_mem (h0.trans (map_zero _).symm)
      have h1 := hu_orth i i
      simp only [hsub, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero,
        ↓reduceIte] at h1
      exact zero_ne_one h1
    have hnorm :
        (μ i : ℂ) = ∑ v : Fin 4 → ZMod 5,
          star (spectralCutoffOp (u i) v) * spectralCutoffOp (u i) v := by
      calc (μ i : ℂ) = (μ i : ℂ) * ∑ v : Fin 4 → ZMod 5, star (u i v) * u i v := by
            rw [hu_orth i i, ite_eq_left rfl, mul_one]
        _ = ∑ v : Fin 4 → ZMod 5, star (u i v) * ((μ i : ℂ) • u i) v := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by simp; ring
        _ = ∑ v : Fin 4 → ZMod 5, star (u i v) * qpq (u i) v := by rw [hu_eig i]
        _ = ∑ v : Fin 4 → ZMod 5,
              star (spatialCutoffOp (u i) v) * (spectralCutoffOp ∘ₗ spatialCutoffOp) (u i) v := by
            exact (spatialCutoffOp_isSelfAdjoint (u i) _).symm
        _ = ∑ v : Fin 4 → ZMod 5, star (u i v) * spectralCutoffOp (u i) v := by
            rw [LinearMap.comp_apply, hQi]
        _ = ∑ v : Fin 4 → ZMod 5,
              star (u i v) * spectralCutoffOp (spectralCutoffOp (u i)) v := by
            have hid := LinearMap.congr_fun spectralCutoffOp_idem (u i)
            simp only [LinearMap.comp_apply] at hid
            rw [hid]
        _ = ∑ v : Fin 4 → ZMod 5,
              star (spectralCutoffOp (u i) v) * spectralCutoffOp (u i) v :=
            (spectralCutoffOp_isSelfAdjoint _ _).symm
    obtain ⟨v0, hv0⟩ := Function.ne_iff.mp hPu_ne
    have hre := congrArg Complex.re hnorm
    rw [Complex.ofReal_re] at hre
    have hterm_eq (v : Fin 4 → ZMod 5) :
        (star (spectralCutoffOp (u i) v) * spectralCutoffOp (u i) v).re =
          Complex.normSq (spectralCutoffOp (u i) v) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp only [Complex.re_sum, hterm_eq] at hre
    rw [hre]
    exact Finset.sum_pos' (fun v _ ↦ Complex.normSq_nonneg _)
      ⟨v0, Finset.mem_univ v0, Complex.normSq_pos.mpr hv0⟩
  have hu_li : LinearIndependent ℂ u := by
    have h1 : LinearIndependent ℂ (fun i ↦ (b i).1) :=
      b.toBasis.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    exact h1.map' toEuclid.symm.toLinearMap (LinearMap.ker_eq_bot.mpr toEuclid.symm.injective)
  exact ⟨u, μ, hu_mem, hμ_pos, hu_eig, hu_orth, hu_li⟩

/-- Line 725 (`P Q` eigenvectors): `sslOp` (`P Q`) admits `121` linearly independent
eigenvectors `{w_i}` in `range P` with strictly positive eigenvalues `0 < μ_i`. -/
theorem exists_linearIndependent_eigenvectors_sslOp :
    ∃ (w : Fin 121 → ((Fin 4 → ZMod 5) → ℂ)) (μ : Fin 121 → ℝ),
      (∀ i : Fin 121, w i ∈ LinearMap.range spectralCutoffOp) ∧
      (∀ i : Fin 121, 0 < μ i) ∧
      (∀ i : Fin 121, w i ≠ 0) ∧
      (∀ i : Fin 121, sslOp (w i) = (μ i : ℂ) • w i) ∧
      LinearIndependent ℂ w := by
  obtain ⟨u, μ, hu_mem, hμ_pos, hu_eig, hu_orth, hu_li⟩ := exists_eigenvectors_q_p_q
  let w : Fin 121 → ((Fin 4 → ZMod 5) → ℂ) := fun i ↦ spectralCutoffOp (u i)
  have hw_mem (i : Fin 121) : w i ∈ LinearMap.range spectralCutoffOp := ⟨u i, rfl⟩
  have hw_ne (i : Fin 121) : w i ≠ 0 := fun h0 ↦ by
    have hsub := spectralCutoffOp_injOn_range_spatialCutoffOp (hu_mem i)
      (LinearMap.range spatialCutoffOp).zero_mem (h0.trans (map_zero _).symm)
    have h1 := hu_orth i i
    simp only [hsub, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, ↓reduceIte] at h1
    exact zero_ne_one h1
  have hw_eig (i : Fin 121) : sslOp (w i) = (μ i : ℂ) • w i := by
    obtain ⟨g, hg⟩ := hu_mem i
    have hQi : spatialCutoffOp (u i) = u i := by
      rw [← hg, ← LinearMap.comp_apply, spatialCutoffOp_idem]
    calc sslOp (w i) = spectralCutoffOp (spatialCutoffOp (spectralCutoffOp (u i))) := by
          rw [sslOp_def]; rfl
      _ = spectralCutoffOp (spatialCutoffOp (spectralCutoffOp (spatialCutoffOp (u i)))) := by
          rw [hQi]
      _ = spectralCutoffOp ((spatialCutoffOp ∘ₗ spectralCutoffOp ∘ₗ spatialCutoffOp) (u i)) := rfl
      _ = spectralCutoffOp ((μ i : ℂ) • u i) := by rw [hu_eig i]
      _ = (μ i : ℂ) • w i := map_smul spectralCutoffOp _ _
  have hw_li : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_mem : (∑ j : Fin 121, c j • u j) ∈ LinearMap.range spatialCutoffOp :=
      (LinearMap.range spatialCutoffOp).sum_mem fun j _ ↦
        (LinearMap.range spatialCutoffOp).smul_mem (c j) (hu_mem j)
    have hP0 : spectralCutoffOp (∑ j : Fin 121, c j • u j) = 0 := by
      simpa [w, map_sum, map_smul] using hc
    have hsum0 : (∑ j : Fin 121, c j • u j) = 0 :=
      spectralCutoffOp_injOn_range_spatialCutoffOp hsum_mem
        (LinearMap.range spatialCutoffOp).zero_mem (hP0.trans (map_zero _).symm)
    exact (Fintype.linearIndependent_iff.mp hu_li) c hsum0 i
  exact ⟨w, μ, hw_mem, hμ_pos, hw_ne, hw_eig, hw_li⟩

end Papers.arxiv_2012_11752.SSL
