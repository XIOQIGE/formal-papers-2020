module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_11752.Section6Parity

/-!
# Even-Parity Symmetry Block Kernel Vanishing on $\mathcal{C}_5^4$ (`w = 0`)

This module proves `eq_zero_of_canon_w0`: any all-even (`w = 0`) vertex function `h` on
$\mathcal{C}_5^4$ supported in $B_3$ whose Fourier transform vanishes on $B_3$ is identically zero.
The `w = 0` parity subspace is split under the commuting transpositions `permSwap01` and
`permSwap23` and the pair swap `permPairSwap` into the `(--)`, `(+-)`, `(-+)` (reduced to `(+-)`),
`(+++)`, and `(++-)` blocks, each discharged by the invertible `ZAlpha` block certificates in
`Section6FourierBlocks.lean`.

## Main declarations

- `Papers.arxiv_2012_11752.SSL.eq_zero_of_canon_w0`.

## Source correspondence

Supports Section 6 (`hl_jfaa_2020.tex`, lines 724–725) of
Hogan–Lakey (`arXiv:2012.11752`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_11752.SSL

open Finset

private lemma permSwap01_sq : permSwap01 * permSwap01 = 1 := by decide
private lemma permSwap23_sq : permSwap23 * permSwap23 = 1 := by decide
private lemma permPairSwap_sq : permPairSwap * permPairSwap = 1 := by decide
private lemma permSwap01_comm_23 : permSwap01 * permSwap23 = permSwap23 * permSwap01 := by decide
private lemma permPairSwap_conj01 :
    permSwap01 * permPairSwap = permPairSwap * permSwap23 := by decide
private lemma permPairSwap_conj23 :
    permSwap23 * permPairSwap = permPairSwap * permSwap01 := by decide

private lemma canon0_perm_fix (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    (σ.symm j).val < 0 ↔ j.val < 0 := by simp

private lemma canon0_perm_preserve {v : Fin 4 → ZMod 5} (σ : Equiv.Perm (Fin 4))
    (hv : IsCanon 0 v) : IsCanon 0 (v ∘ σ) :=
  ⟨by rw [pathDist_comp_perm]; exact hv.1,
    fun j ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ (hv.2 (σ j)).2 (Nat.not_lt_zero _)⟩⟩

private lemma eq_zero_of_canon_w0_mm {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 0 then (-1 : ℂ) else 1) • h)
    (h01 : permOp permSwap01 h = -h) (h23 : permOp permSwap23 h = -h) : h = 0 := by
  have hmem : ∀ j : Fin 3, IsCanon 0 (reps0mm j) ∧
      (reps0mm j) 0 ≠ (reps0mm j) 1 ∧ (reps0mm j) 2 ≠ (reps0mm j) 3 := by decide
  have hdisj : ∀ i j : Fin 3, i ≠ j →
      Disjoint (orbitFinset0pp (reps0mm i)) (orbitFinset0pp (reps0mm j)) := by decide
  have hcov : ∀ a : Fin 4 → Fin 3, IsCanon 0 (emb3 a) →
      (emb3 a) 0 ≠ (emb3 a) 1 → (emb3 a) 2 ≠ (emb3 a) 3 →
      ∃ j : Fin 3, emb3 a ∈ orbitFinset0pp (reps0mm j) := by decide
  have hfix01 (v : Fin 4 → ZMod 5) (hv : v 0 = v 1) : h v = 0 := by
    have hcomp : v ∘ permSwap01 = v := by
      ext i; fin_cases i <;> simp [permSwap01_def, Equiv.swap_apply_def, hv]
    have hval := congrFun h01 v
    rw [permOp_apply, hcomp, Pi.neg_apply] at hval; linear_combination (1 / 2 : ℂ) * hval
  have hfix23 (v : Fin 4 → ZMod 5) (hv : v 2 = v 3) : h v = 0 := by
    have hcomp : v ∘ permSwap23 = v := by
      ext i; fin_cases i <;> simp [permSwap23_def, Equiv.swap_apply_def, hv]
    have hval := congrFun h23 v
    rw [permOp_apply, hcomp, Pi.neg_apply] at hval; linear_combination (1 / 2 : ℂ) * hval
  have hsub :
      (Finset.univ : Finset (Fin 3)).biUnion (fun j ↦ orbitFinset0pp (reps0mm j)) ⊆
        canonFinset 0 := by
    intro v hv; rw [Finset.mem_biUnion] at hv; obtain ⟨j, _, hj⟩ := hv
    rw [mem_canonFinset_iff]
    simp only [orbitFinset0pp_def, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact (hmem j).1
    · exact canon0_perm_preserve permSwap01 (hmem j).1
    · exact canon0_perm_preserve permSwap23 (hmem j).1
    · exact canon0_perm_preserve permSwap23 (canon0_perm_preserve permSwap01 (hmem j).1)
  let c : Fin 3 → ℂ := fun j ↦ h (reps0mm j)
  have hmul : Matrix.mulVec (mat0mm.map zAlphaToComplex) c = 0 := by
    ext i
    have hi := canon_kernel_eq_zero (by omega : 0 ≤ 4) hQ hFQ href (hmem i).1
    rw [← Finset.sum_subset hsub (fun v hv hvnot ↦ ?_),
      Finset.sum_biUnion (fun x _ y _ hxy ↦ hdisj x y hxy)] at hi
    · have horb (j : Fin 3) :
          (∑ v ∈ orbitFinset0pp (reps0mm j), zAlphaToComplex (kProd 0 (reps0mm i) v) * h v) =
            zAlphaToComplex (mat0mm i j) * c j := by
        let r := reps0mm j
        have hd1 : r ≠ r ∘ permSwap01 := fun heq ↦ (hmem j).2.1 (by
          have := congrFun heq 0; simpa [permSwap01_def, Equiv.swap_apply_def] using this)
        have hd2 : r ≠ r ∘ permSwap23 := fun heq ↦ (hmem j).2.2 (by
          have := congrFun heq 2; simpa [permSwap23_def, Equiv.swap_apply_def] using this)
        have hd3 : r ≠ r ∘ permSwap01 ∘ permSwap23 := fun heq ↦ (hmem j).2.1 (by
          have := congrFun heq 0; simpa [permSwap01_def, permSwap23_def,
            Equiv.swap_apply_def] using this)
        have hd4 : r ∘ permSwap01 ≠ r ∘ permSwap23 := fun heq ↦ (hmem j).2.1 (by
          have := congrFun heq 0; simpa [permSwap01_def, permSwap23_def,
            Equiv.swap_apply_def] using this.symm)
        have hd5 : r ∘ permSwap01 ≠ r ∘ permSwap01 ∘ permSwap23 := fun heq ↦ (hmem j).2.2 (by
          have := congrFun heq 2; simpa [permSwap01_def, permSwap23_def,
            Equiv.swap_apply_def] using this)
        have hd6 : r ∘ permSwap23 ≠ r ∘ permSwap01 ∘ permSwap23 := fun heq ↦ (hmem j).2.1 (by
          have := congrFun heq 0; simpa [permSwap01_def, permSwap23_def,
            Equiv.swap_apply_def] using this)
        have ha : h (r ∘ permSwap01) = -c j := by simpa [permOp_apply] using congrFun h01 r
        have hb : h (r ∘ permSwap23) = -c j := by simpa [permOp_apply] using congrFun h23 r
        have hc_eq : h (r ∘ permSwap01 ∘ permSwap23) = c j := by
          have := congrFun h23 (r ∘ permSwap01)
          rw [permOp_apply] at this; change h ((r ∘ permSwap01) ∘ permSwap23) = -h (r ∘ permSwap01)
            at this
          rw [ha, neg_neg] at this; exact this
        have hneq1 : r ∉ ({r ∘ permSwap01, r ∘ permSwap23, r ∘ permSwap01 ∘ permSwap23} :
            Finset _) := by simp [hd1, hd2, hd3]
        have hneq2 : r ∘ permSwap01 ∉ ({r ∘ permSwap23, r ∘ permSwap01 ∘ permSwap23} :
            Finset _) := by simp [hd4, hd5]
        have hneq3 : r ∘ permSwap23 ∉ ({r ∘ permSwap01 ∘ permSwap23} : Finset _) := by simp [hd6]
        rw [orbitFinset0pp_def, Finset.sum_insert hneq1, Finset.sum_insert hneq2,
          Finset.sum_insert hneq3, Finset.sum_singleton, ha, hb, hc_eq]
        simp only [mat0mm_apply, map_add, map_sub]
        change zAlphaToComplex (kProd 0 (reps0mm i) r) * c j +
            (zAlphaToComplex (kProd 0 (reps0mm i) (r ∘ permSwap01)) * (-c j) +
            (zAlphaToComplex (kProd 0 (reps0mm i) (r ∘ permSwap23)) * (-c j) +
            zAlphaToComplex (kProd 0 (reps0mm i) (r ∘ permSwap01 ∘ permSwap23)) * c j)) =
          (zAlphaToComplex (kProd 0 (reps0mm i) r) -
            zAlphaToComplex (kProd 0 (reps0mm i) (r ∘ permSwap01)) -
            zAlphaToComplex (kProd 0 (reps0mm i) (r ∘ permSwap23)) +
            zAlphaToComplex (kProd 0 (reps0mm i) (r ∘ permSwap01 ∘ permSwap23))) * c j
        ring
      simp_rw [horb] at hi
      simpa [Matrix.mulVec, dotProduct] using hi
    · rw [mem_canonFinset_iff] at hv
      by_cases h1 : v 0 = v 1
      · rw [hfix01 v h1, mul_zero]
      · by_cases h2 : v 2 = v 3
        · rw [hfix23 v h2, mul_zero]
        · exfalso; obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
          obtain ⟨j, hj⟩ := hcov a hv h1 h2
          exact hvnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have hc0 : c = 0 := eq_zero_of_mulVec_block0mm hmul
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  by_cases h1 : v 0 = v 1
  · exact hfix01 v h1
  · by_cases h2 : v 2 = v 3
    · exact hfix23 v h2
    · obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
      obtain ⟨j, hj⟩ := hcov a hv h1 h2
      have hk : h (reps0mm j) = 0 := congrFun hc0 j
      simp only [orbitFinset0pp_def, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj0 | hj1 | hj2 | hj3
      · rw [hj0]; exact hk
      · rw [hj1, ← permOp_apply permSwap01 h (reps0mm j), h01, Pi.neg_apply, hk, neg_zero]
      · rw [hj2, ← permOp_apply permSwap23 h (reps0mm j), h23, Pi.neg_apply, hk, neg_zero]
      · rw [hj3]
        change h ((reps0mm j ∘ permSwap01) ∘ permSwap23) = 0
        rw [← permOp_apply permSwap23 h (reps0mm j ∘ permSwap01), h23, Pi.neg_apply,
          ← permOp_apply permSwap01 h (reps0mm j), h01, Pi.neg_apply, hk, neg_zero, neg_zero]

private lemma eq_zero_of_canon_w0_pm {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 0 then (-1 : ℂ) else 1) • h)
    (h01 : permOp permSwap01 h = h) (h23 : permOp permSwap23 h = -h) : h = 0 := by
  let orb (j : Fin 7) : Finset (Fin 4 → ZMod 5) :=
    orbitFinset01 (reps0pm j) ∪ orbitFinset01 (reps0pm j ∘ permSwap23)
  have hmem : ∀ j : Fin 7, IsCanon 0 (reps0pm j) ∧ (reps0pm j) 2 ≠ (reps0pm j) 3 := by decide
  have hdisj_self : ∀ j : Fin 7,
      Disjoint (orbitFinset01 (reps0pm j)) (orbitFinset01 (reps0pm j ∘ permSwap23)) := by decide
  have hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (orb i) (orb j) := by decide
  have hcov : ∀ a : Fin 4 → Fin 3, IsCanon 0 (emb3 a) → (emb3 a) 2 ≠ (emb3 a) 3 →
      ∃ j : Fin 7, emb3 a ∈ orb j := by decide
  have hfix23 (v : Fin 4 → ZMod 5) (hv : v 2 = v 3) : h v = 0 := by
    have hcomp : v ∘ permSwap23 = v := by
      ext i; fin_cases i <;> simp [permSwap23_def, Equiv.swap_apply_def, hv]
    have hval := congrFun h23 v
    rw [permOp_apply, hcomp, Pi.neg_apply] at hval; linear_combination (1 / 2 : ℂ) * hval
  have hsub : (Finset.univ : Finset (Fin 7)).biUnion orb ⊆ canonFinset 0 := by
    intro v hv; rw [Finset.mem_biUnion] at hv; obtain ⟨j, _, hj⟩ := hv
    rw [mem_canonFinset_iff]
    simp only [orb, orbitFinset01_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hj
    rcases hj with (rfl | rfl) | (rfl | rfl)
    · exact (hmem j).1
    · exact canon0_perm_preserve permSwap01 (hmem j).1
    · exact canon0_perm_preserve permSwap23 (hmem j).1
    · exact canon0_perm_preserve permSwap01 (canon0_perm_preserve permSwap23 (hmem j).1)
  let c : Fin 7 → ℂ := fun j ↦ h (reps0pm j)
  have horb01_val (r : Fin 4 → ZMod 5) :
      ∀ w ∈ orbitFinset01 r, h w = h r := by
    intro w hw; simp only [orbitFinset01_def, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rfl
    · have hr := congrFun h01 r; rwa [permOp_apply] at hr
  have hmul : Matrix.mulVec (mat0pm.map zAlphaToComplex) c = 0 := by
    ext i
    have hi := canon_kernel_eq_zero (by omega : 0 ≤ 4) hQ hFQ href (hmem i).1
    rw [← Finset.sum_subset hsub (fun v hv hvnot ↦ ?_),
      Finset.sum_biUnion (fun x _ y _ hxy ↦ hdisj x y hxy)] at hi
    · have horb (j : Fin 7) :
          (∑ v ∈ orb j, zAlphaToComplex (kProd 0 (reps0pm i) v) * h v) =
            zAlphaToComplex (mat0pm i j) * c j := by
        rw [Finset.sum_union (hdisj_self j)]
        have hs1 :
            (∑ v ∈ orbitFinset01 (reps0pm j), zAlphaToComplex (kProd 0 (reps0pm i) v) * h v) =
            (∑ v ∈ orbitFinset01 (reps0pm j), zAlphaToComplex (kProd 0 (reps0pm i) v)) * c j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv ↦ by rw [horb01_val _ v hv]
        have hs2 : (∑ v ∈ orbitFinset01 (reps0pm j ∘ permSwap23),
              zAlphaToComplex (kProd 0 (reps0pm i) v) * h v) =
            -(∑ v ∈ orbitFinset01 (reps0pm j ∘ permSwap23),
                zAlphaToComplex (kProd 0 (reps0pm i) v)) * c j := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [horb01_val _ v hv, ← permOp_apply permSwap23 h (reps0pm j), h23, Pi.neg_apply]; ring
        rw [hs1, hs2]
        simp only [mat0pm_apply, map_sub, map_sum]
        ring
      simp_rw [horb] at hi
      simpa [Matrix.mulVec, dotProduct] using hi
    · rw [mem_canonFinset_iff] at hv
      by_cases h2 : v 2 = v 3
      · rw [hfix23 v h2, mul_zero]
      · exfalso; obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
        obtain ⟨j, hj⟩ := hcov a hv h2
        exact hvnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have hc0 : c = 0 := eq_zero_of_mulVec_block0pm hmul
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  by_cases h2 : v 2 = v 3
  · exact hfix23 v h2
  · obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
    obtain ⟨j, hj⟩ := hcov a hv h2
    have hcj : h (reps0pm j) = 0 := congrFun hc0 j
    simp only [orb, Finset.mem_union] at hj
    rcases hj with hL | hR
    · rw [horb01_val _ _ hL, hcj]
    · rw [horb01_val _ _ hR, ← permOp_apply permSwap23 h (reps0pm j), h23, Pi.neg_apply,
        hcj, neg_zero]

private lemma eq_zero_of_canon_w0_ppp {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 0 then (-1 : ℂ) else 1) • h)
    (h01 : permOp permSwap01 h = h) (h23 : permOp permSwap23 h = h)
    (hpair : permOp permPairSwap h = h) : h = 0 := by
  have hmem : ∀ j : Fin 8, IsCanon 0 (reps0ppp j) := by decide
  have hdisj : ∀ i j : Fin 8, i ≠ j →
      Disjoint (orbitFinset0ppp (reps0ppp i)) (orbitFinset0ppp (reps0ppp j)) := by decide
  have hcov : ∀ a : Fin 4 → Fin 3, IsCanon 0 (emb3 a) →
      ∃ j : Fin 8, emb3 a ∈ orbitFinset0ppp (reps0ppp j) := by decide
  have horb0pp_val (r : Fin 4 → ZMod 5) :
      ∀ w ∈ orbitFinset0pp r, h w = h r := fun w hw ↦ by
    simp only [orbitFinset0pp_def, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · simpa [permOp_apply] using congrFun h01 r
    · simpa [permOp_apply] using congrFun h23 r
    · change h ((r ∘ permSwap01) ∘ permSwap23) = h r
      rw [← permOp_apply permSwap23 h (r ∘ permSwap01), h23, ← permOp_apply permSwap01 h r, h01]
  have horb0ppp_val (r : Fin 4 → ZMod 5) :
      ∀ w ∈ orbitFinset0ppp r, h w = h r := fun w hw ↦ by
    simp only [orbitFinset0ppp_def, Finset.mem_union] at hw
    rcases hw with hL | hR
    · exact horb0pp_val r w hL
    · rw [horb0pp_val (r ∘ permPairSwap) w hR, ← permOp_apply permPairSwap h r, hpair]
  have hcan : canonFinset 0 =
      (Finset.univ : Finset (Fin 8)).biUnion (fun j ↦ orbitFinset0ppp (reps0ppp j)) := by
    ext v; rw [mem_canonFinset_iff, Finset.mem_biUnion]
    refine ⟨fun hv ↦ ?_, fun ⟨j, _, hj⟩ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
      obtain ⟨j, hj⟩ := hcov a hv
      exact ⟨j, Finset.mem_univ j, hj⟩
    · simp only [orbitFinset0ppp_def, orbitFinset0pp_def, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hj
      rcases hj with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      · exact hmem j
      · exact canon0_perm_preserve permSwap01 (hmem j)
      · exact canon0_perm_preserve permSwap23 (hmem j)
      · exact canon0_perm_preserve permSwap23 (canon0_perm_preserve permSwap01 (hmem j))
      · exact canon0_perm_preserve permPairSwap (hmem j)
      · exact canon0_perm_preserve permSwap01 (canon0_perm_preserve permPairSwap (hmem j))
      · exact canon0_perm_preserve permSwap23 (canon0_perm_preserve permPairSwap (hmem j))
      · exact canon0_perm_preserve permSwap23
          (canon0_perm_preserve permSwap01 (canon0_perm_preserve permPairSwap (hmem j)))
  let c : Fin 8 → ℂ := fun j ↦ h (reps0ppp j)
  have hmul : Matrix.mulVec (mat0ppp.map zAlphaToComplex) c = 0 := by
    ext i
    have hi := canon_kernel_eq_zero (by omega : 0 ≤ 4) hQ hFQ href (hmem i)
    rw [hcan, Finset.sum_biUnion (fun x _ y _ hxy ↦ hdisj x y hxy)] at hi
    have horb (j : Fin 8) :
        (∑ v ∈ orbitFinset0ppp (reps0ppp j), zAlphaToComplex (kProd 0 (reps0ppp i) v) * h v) =
          zAlphaToComplex (mat0ppp i j) * c j := by
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [horb0ppp_val (reps0ppp j) v hv], ← Finset.sum_mul]
      simp only [mat0ppp_apply, map_sum]; rfl
    simp_rw [horb] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  have hc0 : c = 0 := eq_zero_of_mulVec_block0ppp hmul
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
  obtain ⟨j, hj⟩ := hcov a hv
  rw [horb0ppp_val (reps0ppp j) _ hj]; exact congrFun hc0 j

private lemma eq_zero_of_canon_w0_ppm {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 0 then (-1 : ℂ) else 1) • h)
    (h01 : permOp permSwap01 h = h) (h23 : permOp permSwap23 h = h)
    (hpair : permOp permPairSwap h = -h) : h = 0 := by
  let orb (j : Fin 6) : Finset (Fin 4 → ZMod 5) :=
    orbitFinset0pp (reps0ppm j) ∪ orbitFinset0pp (reps0ppm j ∘ permPairSwap)
  have hmem : ∀ j : Fin 6, IsCanon 0 (reps0ppm j) := by decide
  have hdisj_self : ∀ j : Fin 6,
      Disjoint (orbitFinset0pp (reps0ppm j)) (orbitFinset0pp (reps0ppm j ∘ permPairSwap)) := by
    decide
  have hdisj : ∀ i j : Fin 6, i ≠ j → Disjoint (orb i) (orb j) := by decide
  have hcov : ∀ a : Fin 4 → Fin 3, IsCanon 0 (emb3 a) →
      ¬ (emb3 a ∘ permPairSwap ∈ orbitFinset0pp (emb3 a)) →
      ∃ j : Fin 6, emb3 a ∈ orb j := by decide
  have horb0pp_val (r : Fin 4 → ZMod 5) :
      ∀ w ∈ orbitFinset0pp r, h w = h r := fun w hw ↦ by
    simp only [orbitFinset0pp_def, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · simpa [permOp_apply] using congrFun h01 r
    · simpa [permOp_apply] using congrFun h23 r
    · change h ((r ∘ permSwap01) ∘ permSwap23) = h r
      rw [← permOp_apply permSwap23 h (r ∘ permSwap01), h23, ← permOp_apply permSwap01 h r, h01]
  have hfix_pair (v : Fin 4 → ZMod 5) (hv : v ∘ permPairSwap ∈ orbitFinset0pp v) : h v = 0 := by
    have h1 := horb0pp_val v (v ∘ permPairSwap) hv
    have h2 : h (v ∘ permPairSwap) = -h v := by simpa [permOp_apply] using congrFun hpair v
    linear_combination (1 / 2 : ℂ) * (h2 - h1)
  have hsub : (Finset.univ : Finset (Fin 6)).biUnion orb ⊆ canonFinset 0 := by
    intro v hv; rw [Finset.mem_biUnion] at hv; obtain ⟨j, _, hj⟩ := hv
    rw [mem_canonFinset_iff]
    simp only [orb, orbitFinset0pp_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hj
    rcases hj with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact hmem j
    · exact canon0_perm_preserve permSwap01 (hmem j)
    · exact canon0_perm_preserve permSwap23 (hmem j)
    · exact canon0_perm_preserve permSwap23 (canon0_perm_preserve permSwap01 (hmem j))
    · exact canon0_perm_preserve permPairSwap (hmem j)
    · exact canon0_perm_preserve permSwap01 (canon0_perm_preserve permPairSwap (hmem j))
    · exact canon0_perm_preserve permSwap23 (canon0_perm_preserve permPairSwap (hmem j))
    · exact canon0_perm_preserve permSwap23
        (canon0_perm_preserve permSwap01 (canon0_perm_preserve permPairSwap (hmem j)))
  let c : Fin 6 → ℂ := fun j ↦ h (reps0ppm j)
  have hmul : Matrix.mulVec (mat0ppm.map zAlphaToComplex) c = 0 := by
    ext i
    have hi := canon_kernel_eq_zero (by omega : 0 ≤ 4) hQ hFQ href (hmem i)
    rw [← Finset.sum_subset hsub (fun v hv hvnot ↦ ?_),
      Finset.sum_biUnion (fun x _ y _ hxy ↦ hdisj x y hxy)] at hi
    · have horb (j : Fin 6) :
          (∑ v ∈ orb j, zAlphaToComplex (kProd 0 (reps0ppm i) v) * h v) =
            zAlphaToComplex (mat0ppm i j) * c j := by
        rw [Finset.sum_union (hdisj_self j)]
        have hs1 :
            (∑ v ∈ orbitFinset0pp (reps0ppm j), zAlphaToComplex (kProd 0 (reps0ppm i) v) * h v) =
              (∑ v ∈ orbitFinset0pp (reps0ppm j),
                zAlphaToComplex (kProd 0 (reps0ppm i) v)) * c j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v hv ↦ by rw [horb0pp_val _ v hv]
        have hs2 :
            (∑ v ∈ orbitFinset0pp (reps0ppm j ∘ permPairSwap),
              zAlphaToComplex (kProd 0 (reps0ppm i) v) * h v) =
              -(∑ v ∈ orbitFinset0pp (reps0ppm j ∘ permPairSwap),
                zAlphaToComplex (kProd 0 (reps0ppm i) v)) * c j := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [horb0pp_val _ v hv, ← permOp_apply permPairSwap h (reps0ppm j), hpair, Pi.neg_apply]
          ring
        rw [hs1, hs2]
        simp only [mat0ppm_apply, map_sub, map_sum]; ring
      simp_rw [horb] at hi
      simpa [Matrix.mulVec, dotProduct] using hi
    · rw [mem_canonFinset_iff] at hv
      by_cases hfx : v ∘ permPairSwap ∈ orbitFinset0pp v
      · rw [hfix_pair v hfx, mul_zero]
      · exfalso; obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
        obtain ⟨j, hj⟩ := hcov a hv hfx
        exact hvnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have hc0 : c = 0 := eq_zero_of_mulVec_block0ppm hmul
  refine eq_zero_of_canon_eq_zero hQ href fun v hv ↦ ?_
  by_cases hfx : v ∘ permPairSwap ∈ orbitFinset0pp v
  · exact hfix_pair v hfx
  · obtain ⟨a, rfl⟩ := exists_emb3_of_isCanon hv
    obtain ⟨j, hj⟩ := hcov a hv hfx
    have hcj : h (reps0ppm j) = 0 := congrFun hc0 j
    simp only [orb, Finset.mem_union] at hj
    rcases hj with hL | hR
    · rw [horb0pp_val _ _ hL, hcj]
    · rw [horb0pp_val _ _ hR, ← permOp_apply permPairSwap h (reps0ppm j), hpair, Pi.neg_apply,
        hcj, neg_zero]

/-- Vanishing of the all-even (`w = 0`) symmetry component on `B_3`. -/
lemma eq_zero_of_canon_w0 {h : (Fin 4 → ZMod 5) → ℂ}
    (hQ : spatialCutoffOp h = h) (hFQ : spatialCutoffOp (graphFourierOp 5 4 h) = 0)
    (href : ∀ j : Fin 4, reflectOp 5 4 j h = (if j.val < 0 then (-1 : ℂ) else 1) • h) :
    h = 0 := by
  let S01 := permOp permSwap01
  let S23 := permOp permSwap23
  have hS01_sq (g : (Fin 4 → ZMod 5) → ℂ) : S01 (S01 g) = g := by
    simp [S01, permOp_mul, permSwap01_sq, permOp_one]
  have hS23_sq (g : (Fin 4 → ZMod 5) → ℂ) : S23 (S23 g) = g := by
    simp [S23, permOp_mul, permSwap23_sq, permOp_one]
  have hS_comm (g : (Fin 4 → ZMod 5) → ℂ) : S01 (S23 g) = S23 (S01 g) := by
    simp [S01, S23, permOp_mul, permSwap01_comm_23]
  have hpkg (g : (Fin 4 → ZMod 5) → ℂ) (σ : Equiv.Perm (Fin 4))
      (hgQ : spatialCutoffOp g = g) (hgFQ : spatialCutoffOp (graphFourierOp 5 4 g) = 0)
      (hgref : ∀ j : Fin 4, reflectOp 5 4 j g = (if j.val < 0 then (-1 : ℂ) else 1) • g) :=
    canon_permOp_eq_zero_iff (by omega : 0 ≤ 4) σ (canon0_perm_fix σ) hgQ hgFQ hgref
  obtain ⟨hQ01, hFQ01, href01⟩ := hpkg h permSwap01 hQ hFQ href
  let hp01 : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (h + S01 h)
  let hm01 : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (h - S01 h)
  have hQ_p01 : spatialCutoffOp hp01 = hp01 := by
    dsimp only [hp01, S01]; rw [map_smul, map_add, hQ, hQ01]
  have hFQ_p01 : spatialCutoffOp (graphFourierOp 5 4 hp01) = 0 := by
    dsimp only [hp01, S01]
    rw [map_smul, map_add, map_smul, map_add, hFQ, hFQ01, add_zero, smul_zero]
  have href_p01 (j : Fin 4) :
      reflectOp 5 4 j hp01 = (if j.val < 0 then (-1 : ℂ) else 1) • hp01 := by
    dsimp only [hp01, S01]
    rw [map_smul, map_add, href j, href01 j, ← smul_add, smul_comm]
  have h01_p01 : S01 hp01 = hp01 := by
    dsimp only [hp01]; rw [map_smul, map_add, hS01_sq, add_comm]
  have hQ_m01 : spatialCutoffOp hm01 = hm01 := by
    dsimp only [hm01, S01]; rw [map_smul, map_sub, hQ, hQ01]
  have hFQ_m01 : spatialCutoffOp (graphFourierOp 5 4 hm01) = 0 := by
    dsimp only [hm01, S01]
    rw [map_smul, map_sub, map_smul, map_sub, hFQ, hFQ01, sub_zero, smul_zero]
  have href_m01 (j : Fin 4) :
      reflectOp 5 4 j hm01 = (if j.val < 0 then (-1 : ℂ) else 1) • hm01 := by
    dsimp only [hm01, S01]
    rw [map_smul, map_sub, href j, href01 j, ← smul_sub, smul_comm]
  have h01_m01 : S01 hm01 = -hm01 := by
    dsimp only [hm01]; rw [map_smul, map_sub, hS01_sq, ← neg_sub, smul_neg]
  obtain ⟨hQ_p01_23, hFQ_p01_23, href_p01_23⟩ := hpkg hp01 permSwap23 hQ_p01 hFQ_p01 href_p01
  let hpp : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (hp01 + S23 hp01)
  let hpm : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (hp01 - S23 hp01)
  have hQ_pp : spatialCutoffOp hpp = hpp := by
    dsimp only [hpp, S23]; rw [map_smul, map_add, hQ_p01, hQ_p01_23]
  have hFQ_pp : spatialCutoffOp (graphFourierOp 5 4 hpp) = 0 := by
    dsimp only [hpp, S23]
    rw [map_smul, map_add, map_smul, map_add, hFQ_p01, hFQ_p01_23, add_zero, smul_zero]
  have href_pp (j : Fin 4) : reflectOp 5 4 j hpp = (if j.val < 0 then (-1 : ℂ) else 1) • hpp := by
    dsimp only [hpp, S23]
    rw [map_smul, map_add, href_p01 j, href_p01_23 j, ← smul_add, smul_comm]
  have h01_pp : S01 hpp = hpp := by
    dsimp only [hpp]; rw [map_smul, map_add, hS_comm, h01_p01]
  have h23_pp : S23 hpp = hpp := by
    dsimp only [hpp]; rw [map_smul, map_add, hS23_sq, add_comm]
  have hpm0 : hpm = 0 := by
    refine eq_zero_of_canon_w0_pm ?_ ?_ (fun j ↦ ?_) ?_ ?_
    · dsimp only [hpm, S23]; rw [map_smul, map_sub, hQ_p01, hQ_p01_23]
    · dsimp only [hpm, S23]
      rw [map_smul, map_sub, map_smul, map_sub, hFQ_p01, hFQ_p01_23, sub_zero, smul_zero]
    · dsimp only [hpm, S23]
      rw [map_smul, map_sub, href_p01 j, href_p01_23 j, ← smul_sub, smul_comm]
    · dsimp only [hpm]; rw [map_smul, map_sub, hS_comm, h01_p01]
    · dsimp only [hpm]; rw [map_smul, map_sub, hS23_sq, ← neg_sub, smul_neg]
  obtain ⟨hQ_m01_23, hFQ_m01_23, href_m01_23⟩ := hpkg hm01 permSwap23 hQ_m01 hFQ_m01 href_m01
  let hmp : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (hm01 + S23 hm01)
  let hmm : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (hm01 - S23 hm01)
  have hmp0 : hmp = 0 := by
    have hQ_mp : spatialCutoffOp hmp = hmp := by
      dsimp only [hmp, S23]; rw [map_smul, map_add, hQ_m01, hQ_m01_23]
    have hFQ_mp : spatialCutoffOp (graphFourierOp 5 4 hmp) = 0 := by
      dsimp only [hmp, S23]
      rw [map_smul, map_add, map_smul, map_add, hFQ_m01, hFQ_m01_23, add_zero, smul_zero]
    have href_mp (j : Fin 4) : reflectOp 5 4 j hmp = (if j.val < 0 then (-1 : ℂ) else 1) • hmp := by
      dsimp only [hmp, S23]
      rw [map_smul, map_add, href_m01 j, href_m01_23 j, ← smul_add, smul_comm]
    have h01_mp : S01 hmp = -hmp := by
      dsimp only [hmp]; rw [map_smul, map_add, hS_comm, h01_m01, map_neg, ← neg_add, smul_neg]
    have h23_mp : S23 hmp = hmp := by
      dsimp only [hmp]; rw [map_smul, map_add, hS23_sq, add_comm]
    obtain ⟨hQp', hFQp', hrefp'⟩ := hpkg hmp permPairSwap hQ_mp hFQ_mp href_mp
    have hp01' : S01 (permOp permPairSwap hmp) = permOp permPairSwap hmp := by
      calc permOp permSwap01 (permOp permPairSwap hmp)
          = permOp (permSwap01 * permPairSwap) hmp := permOp_mul _ _ _
        _ = permOp (permPairSwap * permSwap23) hmp := by rw [permPairSwap_conj01]
        _ = permOp permPairSwap (S23 hmp) := (permOp_mul _ _ _).symm
        _ = permOp permPairSwap hmp := by rw [h23_mp]
    have hp23' : S23 (permOp permPairSwap hmp) = -permOp permPairSwap hmp := by
      calc permOp permSwap23 (permOp permPairSwap hmp)
          = permOp (permSwap23 * permPairSwap) hmp := permOp_mul _ _ _
        _ = permOp (permPairSwap * permSwap01) hmp := by rw [permPairSwap_conj23]
        _ = permOp permPairSwap (S01 hmp) := (permOp_mul _ _ _).symm
        _ = -permOp permPairSwap hmp := by rw [h01_mp, map_neg]
    have hswap0 : permOp permPairSwap hmp = 0 :=
      eq_zero_of_canon_w0_pm hQp' hFQp' hrefp' hp01' hp23'
    calc hmp = permOp 1 hmp := (permOp_one hmp).symm
      _ = permOp (permPairSwap * permPairSwap) hmp := by rw [permPairSwap_sq]
      _ = permOp permPairSwap (permOp permPairSwap hmp) := (permOp_mul _ _ _).symm
      _ = 0 := by rw [hswap0, map_zero]
  have hmm0 : hmm = 0 := by
    refine eq_zero_of_canon_w0_mm ?_ ?_ (fun j ↦ ?_) ?_ ?_
    · dsimp only [hmm, S23]; rw [map_smul, map_sub, hQ_m01, hQ_m01_23]
    · dsimp only [hmm, S23]
      rw [map_smul, map_sub, map_smul, map_sub, hFQ_m01, hFQ_m01_23, sub_zero, smul_zero]
    · dsimp only [hmm, S23]
      rw [map_smul, map_sub, href_m01 j, href_m01_23 j, ← smul_sub, smul_comm]
    · dsimp only [hmm]
      rw [map_smul, map_sub, hS_comm, h01_m01, map_neg, sub_neg_eq_add, neg_add_eq_sub,
        ← neg_sub, smul_neg]
    · dsimp only [hmm]; rw [map_smul, map_sub, hS23_sq, ← neg_sub, smul_neg]
  obtain ⟨hQ_pp_p, hFQ_pp_p, href_pp_p⟩ := hpkg hpp permPairSwap hQ_pp hFQ_pp href_pp
  have hpp01_p : S01 (permOp permPairSwap hpp) = permOp permPairSwap hpp := by
    calc permOp permSwap01 (permOp permPairSwap hpp)
        = permOp (permSwap01 * permPairSwap) hpp := permOp_mul _ _ _
      _ = permOp (permPairSwap * permSwap23) hpp := by rw [permPairSwap_conj01]
      _ = permOp permPairSwap (S23 hpp) := (permOp_mul _ _ _).symm
      _ = permOp permPairSwap hpp := by rw [h23_pp]
  have hpp23_p : S23 (permOp permPairSwap hpp) = permOp permPairSwap hpp := by
    calc permOp permSwap23 (permOp permPairSwap hpp)
        = permOp (permSwap23 * permPairSwap) hpp := permOp_mul _ _ _
      _ = permOp (permPairSwap * permSwap01) hpp := by rw [permPairSwap_conj23]
      _ = permOp permPairSwap (S01 hpp) := (permOp_mul _ _ _).symm
      _ = permOp permPairSwap hpp := by rw [h01_pp]
  have hpair_sq : permOp permPairSwap (permOp permPairSwap hpp) = hpp := by
    rw [permOp_mul, permPairSwap_sq, permOp_one]
  let hppp : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (hpp + permOp permPairSwap hpp)
  let hppm : (Fin 4 → ZMod 5) → ℂ := (1 / 2 : ℂ) • (hpp - permOp permPairSwap hpp)
  have hppp0 : hppp = 0 := by
    refine eq_zero_of_canon_w0_ppp ?_ ?_ (fun j ↦ ?_) ?_ ?_ ?_
    · dsimp only [hppp]; rw [map_smul, map_add, hQ_pp, hQ_pp_p]
    · dsimp only [hppp]
      rw [map_smul, map_add, map_smul, map_add, hFQ_pp, hFQ_pp_p, add_zero, smul_zero]
    · dsimp only [hppp]
      rw [map_smul, map_add, href_pp j, href_pp_p j, ← smul_add, smul_comm]
    · dsimp only [hppp, S01]; rw [map_smul, map_add, h01_pp, hpp01_p]
    · dsimp only [hppp, S23]; rw [map_smul, map_add, h23_pp, hpp23_p]
    · dsimp only [hppp]; rw [map_smul, map_add, hpair_sq, add_comm]
  have hppm0 : hppm = 0 := by
    refine eq_zero_of_canon_w0_ppm ?_ ?_ (fun j ↦ ?_) ?_ ?_ ?_
    · dsimp only [hppm]; rw [map_smul, map_sub, hQ_pp, hQ_pp_p]
    · dsimp only [hppm]
      rw [map_smul, map_sub, map_smul, map_sub, hFQ_pp, hFQ_pp_p, sub_zero, smul_zero]
    · dsimp only [hppm]
      rw [map_smul, map_sub, href_pp j, href_pp_p j, ← smul_sub, smul_comm]
    · dsimp only [hppm, S01]; rw [map_smul, map_sub, h01_pp, hpp01_p]
    · dsimp only [hppm, S23]; rw [map_smul, map_sub, h23_pp, hpp23_p]
    · dsimp only [hppm]; rw [map_smul, map_sub, hpair_sq, ← neg_sub, smul_neg]
  have hpp0 : hpp = 0 := by
    have hsum : hpp = hppp + hppm := by
      ext v; simp [hppp, hppm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, hppp0, hppm0, add_zero]
  have hp01_0 : hp01 = 0 := by
    have hsum : hp01 = hpp + hpm := by
      ext v; simp [hpp, hpm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, hpp0, hpm0, add_zero]
  have hm01_0 : hm01 = 0 := by
    have hsum : hm01 = hmp + hmm := by
      ext v; simp [hmp, hmm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, hmp0, hmm0, add_zero]
  have hsum : h = hp01 + hm01 := by
    ext v; simp [hp01, hm01, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, hp01_0, hm01_0, add_zero]

end Papers.arxiv_2012_11752.SSL
