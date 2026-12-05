module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "On Tur\'an-good graphs",
   arXiv:2012.12646, https://arxiv.org/abs/2012.12646. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12646.MultipartiteCompletionBase
public import Papers.arxiv_2012_12646.MultipartiteCompletionHelpers
public import Papers.arxiv_2012_12646.ColorCriticalCounterexamples

import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Multipartite Completion and Color-Critical Vertex Theorem (`arXiv:2012.12646`, Sec. 3)

Completes Section 3 of Dániel Gerbner, "On Turán-good graphs" (`arXiv:2012.12646`), on canonical
`Mathlib`/`PaperLib` `SimpleGraph` carriers using only standard Lean axioms:

1. `isFTuranGood_completeMultipartite_one_const` (`Theorem \ref{compl}`): `K_{b,...,b}` is
   `K_{1,a,...,a}`-Turán-good for `b > 2a - 2`, and every large extremal graph contains `T_k(n)`.
2. `exists_isFTuranGood_of_hasColorCriticalVertex` and
   `exists_isFTuranGood_iff_hasColorCriticalVertex` (`Theorem \ref{critver}`): a finite graph `F`
   with `3 ≤ χ(F)` and no isolated vertices admits a non-edgeless `F`-Turán-good graph `H ≠ ⊥`
   if and only if `F` has a color-critical vertex.
3. Concrete witnesses illustrating both theorems.
-/

public section

namespace Papers.arxiv_2012_12646

open Filter Finset SimpleGraph


/-! ### 3. Progressive Induction Step Contradiction (`Claim L425-427` + `L443-444`) -/

private lemma card_biUnion_const {V : Type*} [DecidableEq V] {k c : ℕ} {A : Fin k → Finset V}
    (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hAc : ∀ i, (A i).card = c) :
    (Finset.univ.biUnion A).card = k * c := by
  rw [Finset.card_biUnion fun i _ j _ hij ↦ hAd hij]; simp [hAc]

private lemma compl_step_Q_size_diff {n k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG_ext : IsExtremalGraph G (complTarget k b) (complForbidden k a))
    (Q : Fin k → Finset (Fin n)) (hQ_disj : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hQ_deg : ∀ r : Fin k, ∀ w ∈ Q r,
      (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a)
    {η₁ ηA ε : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le_4k : η₁ ≤ 1 / (4 * (k : ℝ)))
    (hηA_nn : 0 ≤ ηA) (hηA_2k : ηA ≤ 1 / (2 * (k : ℝ))) (hηA_k : (k : ℝ) * ηA ≤ 1)
    (hηA_kb : ((k * b : ℕ) : ℝ) * ((k : ℝ) * ηA) ≤ η₁ ^ 2 / 2)
    (hε_A : (k : ℝ) ^ (k * b) *
      ((((Nat.factorial b : ℕ) : ℝ) ^ k * (2 * ((k ^ 2 * b : ℕ) : ℝ))) * ε) ≤ η₁ ^ 2 / 2)
    (hsubA : (1 / (k : ℝ) - ηA) * (n : ℝ) ≤ ((n / k - b : ℕ) : ℝ))
    (hBad_card_le : ((Finset.univ \ Finset.univ.biUnion Q).card : ℝ) ≤
      2 * (k : ℝ) * ε * (n : ℝ)) :
    ∀ r : Fin k, |(Q r).card / (n : ℝ) - 1 / (k : ℝ)| ≤ η₁ := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let facB : ℝ := ((Nat.factorial b : ℕ) : ℝ)
  let C_A : ℝ := facB ^ k * (2 * ((k ^ 2 * b : ℕ) : ℝ))
  let Q' : Finset (Fin n) := Finset.univ.biUnion Q
  let Bad : Finset (Fin n) := Finset.univ \ Q'
  have hG_ind_le : (G.induce (Bad : Set (Fin n))ᶜ).copyCount (complTarget k b) ≤
      ∏ r : Fin k, (Q r).card.choose b := by
    let Q_in (r : Fin k) : Finset ↥((Bad : Set (Fin n))ᶜ) :=
      Finset.univ.filter fun x ↦ x.1 ∈ Q r
    have hQin_disj : Pairwise fun i j ↦ Disjoint (Q_in i) (Q_in j) := fun i j hij ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Finset.disjoint_left.mp (hQ_disj hij) h1 h2
    have hQin_cov : ∀ x : ↥((Bad : Set (Fin n))ᶜ), ∃ r : Fin k, x ∈ Q_in r := fun x ↦ by
      have hxQ' : x.1 ∈ Q' := by
        have hx := x.2; dsimp only [Bad] at hx; simpa using hx
      rcases Finset.mem_biUnion.mp hxQ' with ⟨r, _, hr⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    have hQin_deg (r : Fin k) : ∀ x ∈ Q_in r,
        Nat.card {y : ↥((Bad : Set (Fin n))ᶜ) //
          y ∈ Q_in r ∧ (G.induce (Bad : Set (Fin n))ᶜ).Adj x y} < a := fun x hx ↦ by
      refine lt_of_le_of_lt ?_ (hQ_deg r x.1 (Finset.mem_filter.mp hx).2)
      rw [← Fintype.card_coe (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj x.1 u),
        Fintype.card_eq_nat_card]
      exact Nat.card_le_card_of_injective
        (fun y ↦ ⟨y.1.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2.1).2, y.2.2⟩⟩)
        fun ⟨⟨y₁, _⟩, _⟩ ⟨⟨y₂, _⟩, _⟩ h ↦ by obtain rfl : y₁ = y₂ := congrArg Subtype.val h; rfl
    have hcard_Q_in (r : Fin k) : (Q_in r).card = (Q r).card := Finset.card_bij (fun x _ ↦ x.1)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, by
        have hwQ' : w ∈ Q' := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hw⟩
        dsimp only [Bad]; simpa using hwQ'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
    calc (G.induce (Bad : Set (Fin n))ᶜ).copyCount (complTarget k b)
        ≤ ∏ r : Fin k, (Q_in r).card.choose b :=
          copyCount_complTarget_le_prod_choose hb _ Q_in hQin_disj hQin_cov hQin_deg
      _ = ∏ r : Fin k, (Q r).card.choose b :=
          Finset.prod_congr rfl fun r _ ↦ congrArg (·.choose b) (hcard_Q_in r)
  have hT_le_G : (turanGraph n k).copyCount (complTarget k b) ≤ G.copyCount (complTarget k b) :=
    copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
      (free_completeMultipartiteGraph_one_const_turanGraph n k a hk1 ha) |>.trans
      (by simpa [Fintype.card_fin] using hG_ext.copyCount_eq.symm.le)
  have hsplit := copyCount_eq_copyCountIntersecting_add_induce (complTarget k b) G Bad
  have hBad_hit := copyCountIntersecting_complTarget_le G k b Bad
  rw [Fintype.card_fin] at hBad_hit
  have hT_eq : (turanGraph n k).copyCount (complTarget k b) =
      ∏ r : Fin k, (balancedPartSizes n k r).choose b := by
    rw [← copyCount_iso_congr (completeMultipartiteBalancedIsoTuranGraph n k hk1) .refl,
      partGraph_copyCount_completeMultipartiteGraph hb1]
  have hnat_comb : ∏ r : Fin k, (balancedPartSizes n k r).choose b ≤
      ∏ r : Fin k, (Q r).card.choose b + (k * b) * Bad.card * n ^ (k * b - 1) := by omega
  have hnat_mul : ∏ r : Fin k, (balancedPartSizes n k r).descFactorial b ≤
      ∏ r : Fin k, (Q r).card.descFactorial b +
        (Nat.factorial b) ^ k * ((k * b) * Bad.card * n ^ (k * b - 1)) := by
    have hfac (m : Fin k → ℕ) : (Nat.factorial b) ^ k * ∏ r : Fin k, (m r).choose b =
        ∏ r : Fin k, (m r).descFactorial b := by
      have hfk : (Nat.factorial b) ^ k = ∏ _r : Fin k, Nat.factorial b := by simp
      rw [hfk, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have := Nat.mul_le_mul_left ((Nat.factorial b) ^ k) hnat_comb
    rw [mul_add, hfac, hfac] at this; exact this
  have hk_etaA_nn : 0 ≤ 1 / (k : ℝ) - ηA := by
    have h2 : 1 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos_r (by linarith)
    linarith
  have hLHS_lb : (1 / (k : ℝ)) ^ (k * b) * (1 - η₁ ^ 2 / 2) * (n : ℝ) ^ (k * b) ≤
      ∏ r : Fin k, ((balancedPartSizes n k r).descFactorial b : ℝ) := by
    have hterm (r : Fin k) : ((1 / (k : ℝ) - ηA) * (n : ℝ)) ^ b ≤
        ((balancedPartSizes n k r).descFactorial b : ℝ) := by
      have hbal_ge : n / k ≤ balancedPartSizes n k r := by rw [balancedPartSizes_def]; omega
      exact (pow_le_pow_left₀ (mul_nonneg hk_etaA_nn hn_pos.le) hsubA b).trans (by
        exact_mod_cast (Nat.pow_le_pow_left (Nat.sub_le_sub_right hbal_ge b) b).trans
          (sub_pow_le_descFactorial _ b))
    have hprod_lb : ((1 / (k : ℝ) - ηA) * (n : ℝ)) ^ (k * b) ≤
        ∏ r : Fin k, ((balancedPartSizes n k r).descFactorial b : ℝ) := by
      have hnonneg : 0 ≤ ((1 / (k : ℝ) - ηA) * (n : ℝ)) ^ b :=
        pow_nonneg (mul_nonneg hk_etaA_nn hn_pos.le) b
      calc ((1 / (k : ℝ) - ηA) * (n : ℝ)) ^ (k * b)
          = ∏ _r : Fin k, ((1 / (k : ℝ) - ηA) * (n : ℝ)) ^ b := by
              rw [mul_comm k b, pow_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hnonneg) fun r _ ↦ hterm r
    have hbern : 1 - η₁ ^ 2 / 2 ≤ (1 - (k : ℝ) * ηA) ^ (k * b) :=
      (by linarith : 1 - η₁ ^ 2 / 2 ≤ 1 - ((k * b : ℕ) : ℝ) * ((k : ℝ) * ηA)).trans
        (one_sub_mul_le_pow' (k * b) (mul_nonneg hk_pos_r.le hηA_nn) hηA_k)
    have hfac_eq : ((1 / (k : ℝ) - ηA) * (n : ℝ)) ^ (k * b) =
        (1 / (k : ℝ)) ^ (k * b) * (1 - (k : ℝ) * ηA) ^ (k * b) * (n : ℝ) ^ (k * b) := by
      rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hk_pos_r.ne']
    rw [hfac_eq] at hprod_lb
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern (by positivity))
      (by positivity)).trans hprod_lb
  have hRHS_ub : (∏ r : Fin k, ((Q r).card.descFactorial b : ℝ)) +
      facB ^ k * (((k * b : ℕ) : ℝ) * (Bad.card : ℝ) * (n : ℝ) ^ (k * b - 1)) ≤
      (∏ r : Fin k, ((Q r).card : ℝ) / (n : ℝ)) ^ b * (n : ℝ) ^ (k * b) +
        (C_A * ε) * (n : ℝ) ^ (k * b) := by
    have hprodQ_le : ∏ r : Fin k, ((Q r).card.descFactorial b : ℝ) ≤
        (∏ r : Fin k, ((Q r).card : ℝ) / (n : ℝ)) ^ b * (n : ℝ) ^ (k * b) := calc
      _ ≤ ∏ r : Fin k, ((Q r).card : ℝ) ^ b := Finset.prod_le_prod₀
          (fun _ _ ↦ Nat.cast_nonneg _) fun r _ ↦ by exact_mod_cast Nat.descFactorial_le_pow _ _
      _ = ∏ r : Fin k, (((Q r).card : ℝ) / (n : ℝ) * (n : ℝ)) ^ b :=
          Finset.prod_congr rfl fun r _ ↦ by rw [div_mul_cancel₀ _ hn_pos.ne']
      _ = _ := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← pow_mul, mul_comm b k, ← Finset.prod_pow]
    have hBad_term : facB ^ k * (((k * b : ℕ) : ℝ) * (Bad.card : ℝ) * (n : ℝ) ^ (k * b - 1)) ≤
        (C_A * ε) * (n : ℝ) ^ (k * b) := by
      have hpow_n : (n : ℝ) * (n : ℝ) ^ (k * b - 1) = (n : ℝ) ^ (k * b) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_pos hk1 hb1)]
      calc _ ≤ facB ^ k * (((k * b : ℕ) : ℝ) * (2 * (k : ℝ) * ε * (n : ℝ)) *
            (n : ℝ) ^ (k * b - 1)) := by gcongr
        _ = facB ^ k * (2 * ((k ^ 2 * b : ℕ) : ℝ)) * ε *
            ((n : ℝ) * (n : ℝ) ^ (k * b - 1)) := by push_cast; ring
        _ = (C_A * ε) * (n : ℝ) ^ (k * b) := by rw [hpow_n]
    exact add_le_add hprodQ_le hBad_term
  have hcomb_real : (1 / (k : ℝ)) ^ (k * b) * (1 - η₁ ^ 2 / 2) * (n : ℝ) ^ (k * b) ≤
      ((∏ r : Fin k, ((Q r).card : ℝ) / (n : ℝ)) ^ b + C_A * ε) * (n : ℝ) ^ (k * b) := by
    have hcast : (∏ r : Fin k, ((balancedPartSizes n k r).descFactorial b : ℝ)) ≤
        (∏ r : Fin k, ((Q r).card.descFactorial b : ℝ)) +
          facB ^ k * (((k * b : ℕ) : ℝ) * (Bad.card : ℝ) * (n : ℝ) ^ (k * b - 1)) := by
      dsimp only [facB]; exact_mod_cast hnat_mul
    exact (hLHS_lb.trans (hcast.trans hRHS_ub)).trans_eq (by ring)
  have hdiv_n := le_of_mul_le_mul_right hcomb_real (pow_pos hn_pos (k * b))
  have hsimp_lb : (1 / (k : ℝ)) ^ (k * b) * (1 - η₁ ^ 2) ≤
      (∏ r : Fin k, ((Q r).card : ℝ) / (n : ℝ)) ^ b := by
    have hε_A' : C_A * ε ≤ (1 / (k : ℝ)) ^ (k * b) * (η₁ ^ 2 / 2) := by
      rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (pow_pos hk_pos_r _)]; linarith [hε_A]
    linarith
  have hsum_x : ∑ r : Fin k, ((Q r).card : ℝ) / (n : ℝ) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hn_pos]
    exact_mod_cast (by rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hQ_disj hij)]
                       exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n) :
      ∑ r : Fin k, (Q r).card ≤ n)
  by_contra! hbad_r₀; obtain ⟨r₀, hr₀⟩ := hbad_r₀
  let x (r : Fin k) : ℝ := ((Q r).card : ℝ) / (n : ℝ)
  have hx_nn : ∀ r, 0 ≤ x r := fun r ↦ div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hprod_lt : ∏ r : Fin k, x r < (1 / (k : ℝ)) ^ k * (1 - η₁ ^ 2) := by
    by_contra! hge
    exact hr₀.not_ge (prod_fin_simplex_abs_sub_le hk x hx_nn hsum_x hη₁_pos.le hge r₀)
  have h0_le_1m : 0 ≤ 1 - η₁ ^ 2 := by
    have h1 : η₁ ≤ 1 := hη₁_le_4k.trans (div_le_one_of_le₀
      (by exact_mod_cast (by omega : 1 ≤ 4 * k)) (by positivity))
    exact sub_nonneg.mpr (pow_le_one₀ hη₁_pos.le h1)
  have hpow_lt : (∏ r : Fin k, x r) ^ b < (1 / (k : ℝ)) ^ (k * b) * (1 - η₁ ^ 2) := by
    calc (∏ r : Fin k, x r) ^ b
        < ((1 / (k : ℝ)) ^ k * (1 - η₁ ^ 2)) ^ b :=
          pow_lt_pow_left₀ hprod_lt (Finset.prod_nonneg fun r _ ↦ hx_nn r) (by omega)
      _ = (1 / (k : ℝ)) ^ (k * b) * (1 - η₁ ^ 2) ^ b := by rw [mul_pow, ← pow_mul]
      _ ≤ (1 / (k : ℝ)) ^ (k * b) * (1 - η₁ ^ 2) := mul_le_mul_of_nonneg_left
          (pow_le_of_le_one h0_le_1m (by linarith [sq_nonneg η₁]) (Nat.one_le_iff_ne_zero.mp hb1))
          (by positivity)
  exact hpow_lt.not_ge hsimp_lb

private lemma compl_step_Q_neighbor_lb {n k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (hn : 1 ≤ n) (hk_b2_le : k * (b + 2) ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : ∀ v : Fin n,
      copyCountIntersecting (complTarget k b) (turanGraph n k)
        {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} ≤
      copyCountIntersecting (complTarget k b) G {v})
    (Q : Fin k → Finset (Fin n)) (hQ_disj : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hQ_deg : ∀ r : Fin k, ∀ w ∈ Q r,
      (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a)
    {η₀ η₁ η₂ ε : ℝ} (hη₀_pos : 0 < η₀) (hη₀_2k : η₀ ≤ 1 / (2 * (k : ℝ)))
    (hη₀_k : (k : ℝ) * η₀ ≤ 1)
    (hη₀_kb : ((k * b - 1 : ℕ) : ℝ) * ((k : ℝ) * η₀) ≤ (k : ℝ) * η₂ / 4)
    (hη₁_pos : 0 < η₁) (hη₁_kb1 : ((k * b - 1 - b : ℕ) : ℝ) * ((k : ℝ) * η₁) ≤ 1 / 2)
    (hη₁_kb2 : 2 * ((k * b - 1 - b : ℕ) : ℝ) * ((k : ℝ) * η₁) ≤ (k : ℝ) * η₂ / 2)
    (hη₂_pos : 0 < η₂) (hη₂_k : η₂ ≤ 1 / (4 * (k : ℝ)))
    (hε_B : (k : ℝ) ^ (k * b - 1) *
      ((((Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1) : ℕ) : ℝ) *
        ((k * b : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ))) * ε) ≤ (k : ℝ) * η₂ / 8)
    (hsub0 : (1 / (k : ℝ) - η₀) * (n : ℝ) ≤ ((n / k - 1 - b : ℕ) : ℝ))
    (hBad_card_le : ((Finset.univ \ Finset.univ.biUnion Q).card : ℝ) ≤
      2 * (k : ℝ) * ε * (n : ℝ))
    (hQ_upper : ∀ r : Fin k, ((Q r).card : ℝ) ≤ (1 / (k : ℝ) + η₁) * (n : ℝ)) :
    ∀ (w : Fin n) (r : Fin k),
      (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a →
      ∀ j : Fin k, j ≠ r →
        (1 / (k : ℝ) - η₂) * (n : ℝ) ≤ ((Q j ∩ G.neighborFinset w).card : ℝ) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let denom : ℝ := ((Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1) : ℕ) : ℝ)
  let C_B : ℝ := denom * ((k * b : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ))
  let Q' : Finset (Fin n) := Finset.univ.biUnion Q
  let Bad : Finset (Fin n) := Finset.univ \ Q'
  intro w r hw_deg j hjr; by_contra! hlt_nbr
  have hnat_up :=
    copyCountIntersecting_singleton_le_of_lt_part hk ha hb G Q hQ_disj hQ_deg w r hw_deg
  have hnat_lo := sharp_lower_bound_copyCountIntersecting_turanGraph_last hk1 hb1 hk_b2_le
  have hcomb_nat : (n / k - 1 - b) ^ (k * b - 1) ≤
      (Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1)) *
        ((k * b) ^ 2 * Bad.card * n ^ (k * b - 2) +
          (Q r).card.choose (b - 1) *
            ∏ s ∈ Finset.univ.erase r, (Q s ∩ G.neighborFinset w).card.choose b) :=
    hnat_lo.trans (Nat.mul_le_mul_left _ ((hmin w).trans hnat_up))
  have hmul_prod : (Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1)) *
      ((Q r).card.choose (b - 1) *
        ∏ s ∈ Finset.univ.erase r, (Q s ∩ G.neighborFinset w).card.choose b) =
      (Q r).card.descFactorial (b - 1) *
        ∏ s ∈ Finset.univ.erase r, (Q s ∩ G.neighborFinset w).card.descFactorial b := by
    have hfac_prod : (Nat.factorial b) ^ (k - 1) *
        ∏ s ∈ Finset.univ.erase r, (Q s ∩ G.neighborFinset w).card.choose b =
        ∏ s ∈ Finset.univ.erase r, (Q s ∩ G.neighborFinset w).card.descFactorial b := by
      have hfk : (Nat.factorial b) ^ (k - 1) =
          ∏ _s ∈ Finset.univ.erase r, Nat.factorial b := by
        simp [Finset.card_erase_of_mem, Finset.card_univ]
      rw [hfk, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ ↦ (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    calc _ = (Nat.factorial (b - 1) * (Q r).card.choose (b - 1)) *
            ((Nat.factorial b) ^ (k - 1) *
              ∏ s ∈ Finset.univ.erase r, (Q s ∩ G.neighborFinset w).card.choose b) := by ring
      _ = _ := by rw [← Nat.descFactorial_eq_factorial_mul_choose, hfac_prod]
  rw [mul_add, hmul_prod] at hcomb_nat
  have hreal_comb : ((1 / (k : ℝ) - η₀) * (n : ℝ)) ^ (k * b - 1) ≤
      denom * (((k * b : ℕ) : ℝ) ^ 2 * (Bad.card : ℝ) * (n : ℝ) ^ (k * b - 2)) +
        ((Q r).card : ℝ) ^ (b - 1) *
          ∏ s ∈ Finset.univ.erase r, ((Q s ∩ G.neighborFinset w).card : ℝ) ^ b := by
    have hk_eta0_nn : 0 ≤ 1 / (k : ℝ) - η₀ := by
      have h2 : 1 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos_r (by linarith)
      linarith
    have h1 : ((1 / (k : ℝ) - η₀) * (n : ℝ)) ^ (k * b - 1) ≤
        ((n / k - 1 - b : ℕ) : ℝ) ^ (k * b - 1) :=
      pow_le_pow_left₀ (mul_nonneg hk_eta0_nn hn_pos.le) hsub0 _
    have h4 : (∏ s ∈ Finset.univ.erase r,
          (((Q s ∩ G.neighborFinset w).card.descFactorial b : ℕ) : ℝ)) ≤
        ∏ s ∈ Finset.univ.erase r, ((Q s ∩ G.neighborFinset w).card : ℝ) ^ b :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun s _ ↦
        by exact_mod_cast Nat.descFactorial_le_pow ((Q s ∩ G.neighborFinset w).card) b
    have hcast : ((n / k - 1 - b : ℕ) : ℝ) ^ (k * b - 1) ≤
        denom * (((k * b : ℕ) : ℝ) ^ 2 * (Bad.card : ℝ) * (n : ℝ) ^ (k * b - 2)) +
          (((Q r).card.descFactorial (b - 1) : ℕ) : ℝ) *
            ∏ s ∈ Finset.univ.erase r,
              (((Q s ∩ G.neighborFinset w).card.descFactorial b : ℕ) : ℝ) := by
      dsimp only [denom]; exact_mod_cast hcomb_nat
    have hdesc_r : (((Q r).card.descFactorial (b - 1) : ℕ) : ℝ) ≤ ((Q r).card : ℝ) ^ (b - 1) := by
      exact_mod_cast Nat.descFactorial_le_pow (Q r).card (b - 1)
    exact h1.trans (hcast.trans (add_le_add le_rfl (mul_le_mul hdesc_r h4
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) (b - 1)))))
  have hBad_ub : denom * (((k * b : ℕ) : ℝ) ^ 2 * (Bad.card : ℝ) * (n : ℝ) ^ (k * b - 2)) ≤
      (C_B * ε) * (n : ℝ) ^ (k * b - 1) := by
    have hpow_n : (n : ℝ) * (n : ℝ) ^ (k * b - 2) = (n : ℝ) ^ (k * b - 1) := by
      have hk_kb : k ≤ k * b := Nat.le_mul_of_pos_right k hb1
      rw [← pow_succ', show k * b - 2 + 1 = k * b - 1 by omega]
    calc _ ≤ denom * (((k * b : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ) * ε * (n : ℝ)) *
            (n : ℝ) ^ (k * b - 2)) := by gcongr
      _ = (denom * ((k * b : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) * ε) *
            ((n : ℝ) * (n : ℝ) ^ (k * b - 2)) := by ring
      _ = (C_B * ε) * (n : ℝ) ^ (k * b - 1) := by rw [hpow_n]
  have hprod_ub : ((Q r).card : ℝ) ^ (b - 1) *
      ∏ s ∈ Finset.univ.erase r, ((Q s ∩ G.neighborFinset w).card : ℝ) ^ b ≤
      ((1 / (k : ℝ) + η₁) ^ (k * b - 1 - b) * (1 / (k : ℝ) - η₂) ^ b) *
        (n : ℝ) ^ (k * b - 1) := by
    have hj_er : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ _⟩
    have hrest_s (s : Fin k) : ((Q s ∩ G.neighborFinset w).card : ℝ) ^ b ≤
        ((1 / (k : ℝ) + η₁) * (n : ℝ)) ^ b := pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
        ((Q s ∩ G.neighborFinset w).card : ℝ) ≤ ((Q s).card : ℝ)).trans (hQ_upper s)) b
    have h1k_eta1_nn : 0 ≤ (1 / (k : ℝ) + η₁) * (n : ℝ) :=
      mul_nonneg (add_nonneg (one_div_nonneg.mpr hk_pos_r.le) hη₁_pos.le) hn_pos.le
    have h1k_eta2_nn : 0 ≤ 1 / (k : ℝ) - η₂ := by
      have h2 : 1 / (4 * (k : ℝ)) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le hk_pos_r (le_mul_of_one_le_left hk_pos_r.le (by norm_num))
      exact sub_nonneg.mpr (hη₂_k.trans h2)
    have hprod_er : ∏ s ∈ (Finset.univ.erase r).erase j,
          ((Q s ∩ G.neighborFinset w).card : ℝ) ^ b ≤
        (((1 / (k : ℝ) + η₁) * (n : ℝ)) ^ b) ^ (k - 2) := by
      calc _ ≤ ∏ _s ∈ (Finset.univ.erase r).erase j, ((1 / (k : ℝ) + η₁) * (n : ℝ)) ^ b :=
            Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) b) fun s _ ↦ hrest_s s
        _ = _ := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hj_er,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              show k - 1 - 1 = k - 2 by omega]
    rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ hj_er]
    have hmul_b : b - 1 + b * (k - 2) = k * b - 1 - b := by
      have : k * b = 2 * b + b * (k - 2) := by
        rw [mul_comm k b, mul_comm 2 b, ← mul_add, show 2 + (k - 2) = k by omega]
      omega
    have hmul_tot : k * b - 1 - b + b = k * b - 1 := by
      have : 2 * b ≤ k * b := Nat.mul_le_mul_right b hk; omega
    calc ((Q r).card : ℝ) ^ (b - 1) * (((Q j ∩ G.neighborFinset w).card : ℝ) ^ b *
            ∏ s ∈ (Finset.univ.erase r).erase j, ((Q s ∩ G.neighborFinset w).card : ℝ) ^ b)
        ≤ ((1 / (k : ℝ) + η₁) * (n : ℝ)) ^ (b - 1) *
            (((1 / (k : ℝ) - η₂) * (n : ℝ)) ^ b * (((1 / (k : ℝ) + η₁) * (n : ℝ)) ^ b) ^ (k - 2)) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hQ_upper r) _)
            (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hlt_nbr.le b) hprod_er
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) b)
              (pow_nonneg (mul_nonneg h1k_eta2_nn hn_pos.le) b))
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) b)
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) b))
            (pow_nonneg h1k_eta1_nn (b - 1))
      _ = ((1 / (k : ℝ) + η₁) ^ (b - 1 + b * (k - 2)) * (1 / (k : ℝ) - η₂) ^ b) *
            (n : ℝ) ^ (b - 1 + b * (k - 2) + b) := by
          simp only [mul_pow, ← pow_mul]; rw [pow_add, pow_add]; ring
      _ = _ := by rw [hmul_b, hmul_tot]
  have htot : (1 / (k : ℝ) - η₀) ^ (k * b - 1) * (n : ℝ) ^ (k * b - 1) ≤
      ((1 / (k : ℝ) + η₁) ^ (k * b - 1 - b) * (1 / (k : ℝ) - η₂) ^ b + C_B * ε) *
        (n : ℝ) ^ (k * b - 1) := by
    have h1 := hreal_comb.trans (add_le_add hBad_ub hprod_ub)
    rw [mul_pow] at h1
    exact h1.trans_eq (by ring)
  have hdiv_n : (1 / (k : ℝ) - η₀) ^ (k * b - 1) ≤
      (1 / (k : ℝ) + η₁) ^ (k * b - 1 - b) * (1 / (k : ℝ) - η₂) ^ b + C_B * ε :=
    le_of_mul_le_mul_right htot (pow_pos hn_pos _)
  have hk_sub : k * b - 1 - b + b = k * b - 1 := by
    have : 2 * b ≤ k * b := Nat.mul_le_mul_right b hk; omega
  have hscale := mul_le_mul_of_nonneg_left hdiv_n (pow_pos hk_pos_r (k * b - 1)).le
  have hLHS_sc : (k : ℝ) ^ (k * b - 1) * (1 / (k : ℝ) - η₀) ^ (k * b - 1) =
      (1 - (k : ℝ) * η₀) ^ (k * b - 1) := by
    rw [← mul_pow]; congr 1; field_simp [hk_pos_r.ne']
  have hRHS_sc : (k : ℝ) ^ (k * b - 1) *
      ((1 / (k : ℝ) + η₁) ^ (k * b - 1 - b) * (1 / (k : ℝ) - η₂) ^ b) =
      (1 + (k : ℝ) * η₁) ^ (k * b - 1 - b) * (1 - (k : ℝ) * η₂) ^ b := by
    calc _ = ((k : ℝ) ^ (k * b - 1 - b) * (k : ℝ) ^ b) *
            ((1 / (k : ℝ) + η₁) ^ (k * b - 1 - b) * (1 / (k : ℝ) - η₂) ^ b) := by
          rw [← pow_add, hk_sub]
      _ = ((k : ℝ) * (1 / (k : ℝ) + η₁)) ^ (k * b - 1 - b) *
            ((k : ℝ) * (1 / (k : ℝ) - η₂)) ^ b := by rw [mul_pow, mul_pow]; ring
      _ = _ := by congr 2 <;> field_simp [hk_pos_r.ne']
  rw [hLHS_sc, mul_add, hRHS_sc] at hscale
  have h1 : 1 - (k : ℝ) * η₂ / 4 ≤ (1 - (k : ℝ) * η₀) ^ (k * b - 1) :=
    (by linarith only [hη₀_kb] :
        1 - (k : ℝ) * η₂ / 4 ≤ 1 - ((k * b - 1 : ℕ) : ℝ) * ((k : ℝ) * η₀)).trans
      (one_sub_mul_le_pow' (k * b - 1) (mul_nonneg hk_pos_r.le hη₀_pos.le) hη₀_k)
  have h0_le : 0 ≤ 1 - (k : ℝ) * η₂ := by
    rw [sub_nonneg, ← le_div_iff₀' hk_pos_r]
    exact hη₂_k.trans (div_le_div_of_nonneg_left zero_le_one hk_pos_r (by linarith only [hk_pos_r]))
  have h2 : (1 + (k : ℝ) * η₁) ^ (k * b - 1 - b) * (1 - (k : ℝ) * η₂) ^ b ≤
      1 - (k : ℝ) * η₂ / 2 := calc
    _ ≤ (1 + (k : ℝ) * η₂ / 2) * (1 - (k : ℝ) * η₂) := mul_le_mul
        ((one_add_pow_le (k * b - 1 - b) (mul_nonneg hk_pos_r.le hη₁_pos.le) hη₁_kb1).trans
          (by linarith only [hη₁_kb2]))
        (pow_le_of_le_one h0_le (by linarith only [mul_pos hk_pos_r hη₂_pos])
          (Nat.one_le_iff_ne_zero.mp hb1))
        (pow_nonneg h0_le b) (add_nonneg zero_le_one (div_nonneg (mul_nonneg hk_pos_r.le hη₂_pos.le)
          (by norm_num)))
    _ = 1 - (k : ℝ) * η₂ / 2 - ((k : ℝ) * η₂) ^ 2 / 2 := by ring
    _ ≤ 1 - (k : ℝ) * η₂ / 2 := by linarith only [sq_nonneg ((k : ℝ) * η₂)]
  have hε_B' : (k : ℝ) ^ (k * b - 1) * (C_B * ε) ≤ (k : ℝ) * η₂ / 8 := by
    dsimp only [C_B, denom]; exact hε_B
  linarith only [hscale, h1, h2, hε_B', mul_pos hk_pos_r hη₂_pos]

private lemma compl_step_B_deg_in_Q {n k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : (complForbidden k a).Free G)
    (A Q : Fin k → Finset (Fin n))
    (hAc : ∀ i : Fin k, (A i).card = 2 * a - 1)
    (hQ_disj : Pairwise fun i j ↦ Disjoint (Q i) (Q j))
    (hQ_disj_U' : ∀ r : Fin k, Disjoint (Q r) (Finset.univ.biUnion A))
    (hQ_deg : ∀ r : Fin k, ∀ w ∈ Q r,
      (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a)
    (hQ_deg_A : ∀ r : Fin k, ∀ u ∈ Q r, Nat.card {w : Fin n // w ∈ A r ∧ G.Adj u w} < a)
    (BadAdj_all : Finset (Fin n))
    (hNotBad_inQ : ∀ u : Fin n, u ∉ Finset.univ.biUnion A → u ∉ BadAdj_all →
      u ∈ Finset.univ.biUnion Q)
    {δ η₁ η₂ ε : ℝ}
    (hη₁_nn : 0 ≤ η₁) (hη₂_nn : 0 ≤ η₂) (hη₁_le_η₂ : η₁ ≤ η₂)
    (hη₂_c₁ : ((k * a + a + 1 : ℕ) : ℝ) * η₂ ≤ (δ / (2 * ((k * b : ℕ) : ℝ) ^ 2)) / 4)
    (ha_c₁ : (a : ℝ) ≤ ((δ / (2 * ((k * b : ℕ) : ℝ) ^ 2)) / 2) * (n : ℝ))
    (hε_δ : ((k * b : ℕ) : ℝ) ^ 2 * ((k : ℝ) * ε) ≤ δ / 2)
    (hBadAll_card : (BadAdj_all.card : ℝ) ≤ (k : ℝ) * ε * (n : ℝ))
    (hL438 : ∀ (w : Fin n) (r : Fin k),
      (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a →
      ∀ j : Fin k, j ≠ r → (1 / (k : ℝ) - η₂) * (n : ℝ) ≤ ((Q j ∩ G.neighborFinset w).card : ℝ))
    (hB_not_Q_other : ∀ (i j : Fin k), j ≠ i →
      ∀ {v : Fin n}, v ∈ replaceablePart G A b δ i → v ∉ Q j)
    (hmiss_Q : ∀ (u : Fin n) (s : Fin k),
      (1 / (k : ℝ) - η₂) * (n : ℝ) ≤ ((Q s ∩ G.neighborFinset u).card : ℝ) →
      (((Q s).filter fun w ↦ ¬ G.Adj u w).card : ℝ) ≤ (η₁ + η₂) * (n : ℝ))
    (i : Fin k) {v : Fin n} (hv : v ∈ replaceablePart G A b δ i) :
    (Finset.univ.filter fun u ↦ u ∈ Q i ∧ G.Adj v u).card < a := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let c₁ : ℝ := δ / (2 * ((k * b : ℕ) : ℝ) ^ 2)
  let denomK : ℝ := ((k * a + a + 1 : ℕ) : ℝ)
  have hdenomK_pos : 0 < denomK := by dsimp only [denomK]; positivity
  let U' : Finset (Fin n) := Finset.univ.biUnion A
  let Q' : Finset (Fin n) := Finset.univ.biUnion Q
  by_contra! hge
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hge
  have hv_not_T₀ : v ∉ T₀ := fun h ↦ G.loopless.irrefl v (Finset.mem_filter.mp (hT₀_sub h)).2.2
  have hT₀_adj : ∀ u ∈ T₀, G.Adj v u := fun u hu ↦ (Finset.mem_filter.mp (hT₀_sub hu)).2.2
  have hT₀_inQ : T₀ ⊆ Q i := fun u hu ↦ (Finset.mem_filter.mp (hT₀_sub hu)).2.1
  obtain ⟨hvU, hnice_cnt⟩ := (mem_replaceablePart_iff G A b δ i v).mp hv
  let G' := G.induce (U' : Set (Fin n))ᶜ; let v' : ↥((U' : Set (Fin n))ᶜ) := ⟨v, hvU⟩
  let NiceAt := {K : G'.Subgraph // Nonempty (complTarget k b ≃g K.coe) ∧
    v' ∈ K.verts ∧ IsNiceCopyOfSubOneFor b G A i (subgraphDeleteVert K v')}
  let pHit (K : NiceAt) : Prop := ∃ u ∈ K.1.verts, u ≠ v' ∧ u.1 ∈ BadAdj_all
  let HitBad := {K : NiceAt // pHit K}; let InQ := {K : NiceAt // ¬ pHit K}
  let mapG : NiceAt → G.Subgraph := fun K ↦ K.1.map (Embedding.induce (U' : Set (Fin n))ᶜ).toHom
  have hmapG_inj : Function.Injective mapG := fun K₁ K₂ hEq ↦ Subtype.ext (Subgraph.ext
    (Set.ext fun x ↦ by
      have hv' := Set.ext_iff.mp (congrArg Subgraph.verts hEq) x.1
      dsimp only [mapG] at hv'
      rw [Subgraph.map_verts, Subgraph.map_verts, Set.mem_image, Set.mem_image] at hv'
      exact ⟨fun hx ↦ by
          obtain ⟨y, hy, hyx⟩ := hv'.mp ⟨x, hx, rfl⟩
          obtain rfl : y = x := Subtype.ext hyx; exact hy,
        fun hx ↦ by
          obtain ⟨y, hy, hyx⟩ := hv'.mpr ⟨x, hx, rfl⟩
          obtain rfl : y = x := Subtype.ext hyx; exact hy⟩)
    (funext₂ fun x y ↦ propext (by
      have ha' := congrFun (congrFun (congrArg Subgraph.Adj hEq) x.1) y.1
      dsimp only [mapG] at ha'
      rw [Subgraph.map_adj, Subgraph.map_adj] at ha'
      exact ⟨fun hxy ↦ by
          obtain ⟨a', c', hac, ha1, hc1⟩ := ha'.mp ⟨x, y, hxy, rfl, rfl⟩
          obtain rfl : a' = x := Subtype.ext ha1
          obtain rfl : c' = y := Subtype.ext hc1; exact hac,
        fun hxy ↦ by
          obtain ⟨a', c', hac, ha1, hc1⟩ := ha'.mpr ⟨x, y, hxy, rfl, rfl⟩
          obtain rfl : a' = x := Subtype.ext ha1
          obtain rfl : c' = y := Subtype.ext hc1; exact hac⟩)))
  have hmapG_iso (K : NiceAt) : Nonempty (complTarget k b ≃g (mapG K).coe) :=
    K.2.1.map fun φ ↦ ((Embedding.induce (U' : Set (Fin n))ᶜ).toCopy.isoSubgraphMap K.1).comp φ
  have hHit_le : (Nat.card HitBad : ℝ) ≤ (δ / 2) * (n : ℝ) ^ (k * b - 1) := by
    let P1 (KG : G.Subgraph) : Prop := v ∈ KG.verts ∧ ∃ u ∈ KG.verts, u ≠ v ∧ u ∈ BadAdj_all
    have hcard_le : Nat.card HitBad ≤ Nat.card
        {KG : G.Subgraph // Nonempty (complTarget k b ≃g KG.coe) ∧ P1 KG} :=
      Nat.card_le_card_of_injective (fun K ↦ ⟨mapG K.1, hmapG_iso K.1,
        ⟨⟨v', K.1.2.2.1, rfl⟩, let ⟨u, huK, hu_ne, huB⟩ := K.2
          ⟨u.1, ⟨u, huK, rfl⟩, fun h ↦ hu_ne (Subtype.ext h), huB⟩⟩⟩)
        fun K₁ K₂ hEq ↦ Subtype.ext (hmapG_inj (congrArg Subtype.val hEq))
    have hpair := card_complTarget_pair_in_finset_le' G k b {v} BadAdj_all P1
      fun _ _ ⟨hvK, u, huK, hu_ne, huB⟩ ↦
        ⟨v, hvK, u, huK, hu_ne.symm, Finset.mem_singleton_self _, huB⟩
    rw [Finset.card_singleton, Fintype.card_fin] at hpair
    have hpow_n : (n : ℝ) * (n : ℝ) ^ (k * b - 2) = (n : ℝ) ^ (k * b - 1) := by
      have hk_kb : k ≤ k * b := Nat.le_mul_of_pos_right k hb1
      rw [← pow_succ', show k * b - 2 + 1 = k * b - 1 by omega]
    have hHit_0 : (Nat.card HitBad : ℝ) ≤
        ((k * b : ℕ) : ℝ) ^ 2 * (BadAdj_all.card : ℝ) * (n : ℝ) ^ (k * b - 2) := by
      exact_mod_cast hcard_le.trans (by simpa using hpair)
    calc (Nat.card HitBad : ℝ)
        ≤ ((k * b : ℕ) : ℝ) ^ 2 * (BadAdj_all.card : ℝ) * (n : ℝ) ^ (k * b - 2) := hHit_0
      _ ≤ ((k * b : ℕ) : ℝ) ^ 2 * ((k : ℝ) * ε * (n : ℝ)) * (n : ℝ) ^ (k * b - 2) := by gcongr
      _ = ((k * b : ℕ) : ℝ) ^ 2 * ((k : ℝ) * ε) * ((n : ℝ) * (n : ℝ) ^ (k * b - 2)) := by ring
      _ ≤ (δ / 2) * (n : ℝ) ^ (k * b - 1) := by
          rw [hpow_n]; exact mul_le_mul_of_nonneg_right hε_δ (pow_nonneg hn_pos.le _)
  have hInQ_ge : (δ / 2) * (n : ℝ) ^ (k * b - 1) ≤ (Nat.card InQ : ℝ) := by
    have hsp := Nat.card_congr (Equiv.sumCompl pHit).symm; rw [Nat.card_sum] at hsp
    have hcnt' : δ * (n : ℝ) ^ (k * b - 1) ≤ (Nat.card NiceAt : ℝ) := by
      simpa [Fintype.card_fin] using hnice_cnt
    have hsp_r : (Nat.card NiceAt : ℝ) = (Nat.card HitBad : ℝ) + (Nat.card InQ : ℝ) := by
      exact_mod_cast hsp
    linarith only [hHit_le, hcnt', hsp_r]
  have hv_nbr_ge : ∀ j : Fin k, j ≠ i → c₁ * (n : ℝ) ≤ ((Q j ∩ G.neighborFinset v).card : ℝ) := by
    intro j hj
    let P2 (KG : G.Subgraph) : Prop :=
      v ∈ KG.verts ∧ ∃ u ∈ KG.verts, u ≠ v ∧ u ∈ Q j ∩ G.neighborFinset v
    have hInQ_to_P2 : ∀ K : InQ, P2 (mapG K.1) := fun K ↦ by
      refine ⟨⟨v', K.1.2.2.1, rfl⟩, ?_⟩
      have hnot_bad : ∀ u ∈ K.1.1.verts, u ≠ v' → u.1 ∈ Q' := fun u huK hu_ne ↦
        hNotBad_inQ u.1 u.2 fun h ↦ K.2 ⟨u, huK, hu_ne, h⟩
      obtain ⟨w, hwK, hw_ne, hwQ, hvw⟩ := nice_copy_exists_neighbor_in_Q hk ha hb G A hAc Q
        hQ_disj hQ_disj_U' hQ_deg hQ_deg_A i v hvU K.1.2.1 K.1.2.2.1 K.1.2.2.2 hnot_bad j hj
      exact ⟨w.1, ⟨w, hwK, rfl⟩, fun h ↦ hw_ne (Subtype.ext h),
        Finset.mem_inter.mpr ⟨hwQ, (G.mem_neighborFinset v w.1).mpr hvw⟩⟩
    have hcard_le : Nat.card InQ ≤ Nat.card
        {KG : G.Subgraph // Nonempty (complTarget k b ≃g KG.coe) ∧ P2 KG} :=
      Nat.card_le_card_of_injective (fun K ↦ ⟨mapG K.1, hmapG_iso K.1, hInQ_to_P2 K⟩)
        fun K₁ K₂ hEq ↦ Subtype.ext (hmapG_inj (congrArg Subtype.val hEq))
    have hpair := card_complTarget_pair_in_finset_le' G k b {v} (Q j ∩ G.neighborFinset v) P2
      fun _ _ ⟨hvK, u, huK, hu_ne, huQ⟩ ↦
        ⟨v, hvK, u, huK, hu_ne.symm, Finset.mem_singleton_self _, huQ⟩
    rw [Finset.card_singleton, Fintype.card_fin] at hpair
    have hpow_n : (n : ℝ) * (n : ℝ) ^ (k * b - 2) = (n : ℝ) ^ (k * b - 1) := by
      have hk_kb : k ≤ k * b := Nat.le_mul_of_pos_right k hb1
      rw [← pow_succ', show k * b - 2 + 1 = k * b - 1 by omega]
    have hle_real : (δ / 2 * (n : ℝ)) * (n : ℝ) ^ (k * b - 2) ≤
        ((k * b : ℕ) : ℝ) ^ 2 * ((Q j ∩ G.neighborFinset v).card : ℝ) * (n : ℝ) ^ (k * b - 2) := by
      rw [mul_assoc, hpow_n]
      exact hInQ_ge.trans (by exact_mod_cast hcard_le.trans (by simpa using hpair))
    have hlin := le_of_mul_le_mul_right hle_real (pow_pos hn_pos (k * b - 2))
    have hkb_pos : (0 : ℝ) < ((k * b : ℕ) : ℝ) ^ 2 :=
      pow_pos (by exact_mod_cast Nat.mul_pos hk1 hb1) 2
    dsimp only [c₁]; rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hkb_pos)]
    linarith only [hlin]
  refine not_free_of_common_neighbors_sets G hfree i v T₀ hv_not_T₀ hT₀_card hT₀_adj Q
    hQ_disj (fun j hj ↦ hB_not_Q_other i j hj hv)
    (fun j hj ↦ (hQ_disj hj.symm).mono_left hT₀_inQ) fun j hj S hS_card hS_inQ ↦ ?_
  let BadCand := (T₀ ∪ S).biUnion fun u ↦ (Q j).filter fun w ↦ ¬ G.Adj u w
  have hsub : (Q j ∩ G.neighborFinset v) \ BadCand ⊆
      (Q j).filter fun w ↦ G.Adj v w ∧ (∀ u ∈ T₀, G.Adj u w) ∧ (∀ u ∈ S, G.Adj u w) :=
    fun w hw ↦ by
      rcases Finset.mem_sdiff.mp hw with ⟨hw_v, hw_nb⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw_v).1,
        (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw_v).2, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · by_contra hnad; exact hw_nb (Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ hu,
          Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw_v).1, hnad⟩⟩)
      · by_contra hnad; exact hw_nb (Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_right _ hu,
          Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hw_v).1, hnad⟩⟩)
  have hBadCand_le : (BadCand.card : ℝ) ≤ ((T₀ ∪ S).card : ℝ) * ((η₁ + η₂) * (n : ℝ)) := by
    have h1 : BadCand.card ≤ ∑ u ∈ T₀ ∪ S, ((Q j).filter fun w ↦ ¬ G.Adj u w).card :=
      Finset.card_biUnion_le
    have h2 : ∑ u ∈ T₀ ∪ S, (((Q j).filter fun w ↦ ¬ G.Adj u w).card : ℝ) ≤
        ∑ _u ∈ T₀ ∪ S, (η₁ + η₂) * (n : ℝ) := Finset.sum_le_sum fun u hu ↦ by
      rcases Finset.mem_union.mp hu with huT | huS
      · exact hmiss_Q u j (hL438 u i (hQ_deg i u (hT₀_inQ huT)) j hj)
      · obtain ⟨r, _, hrj, hur⟩ := hS_inQ u huS
        exact hmiss_Q u j (hL438 u r (hQ_deg r u hur) j hrj.symm)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    exact (by exact_mod_cast h1 : (BadCand.card : ℝ) ≤ _).trans h2
  have hTS_le : ((T₀ ∪ S).card : ℝ) ≤ denomK := by
    have h1 := (Finset.card_union_le T₀ S).trans (Nat.add_le_add hT₀_card.le hS_card)
    have h2 : a + (k - 1) * a ≤ k * a + a + 1 := by
      have : a + (k - 1) * a = k * a := by
        rw [← one_add_mul, Nat.add_sub_cancel' hk1]
      omega
    dsimp only [denomK]; exact_mod_cast h1.trans h2
  have hcard_r : (a : ℝ) ≤ (((Q j ∩ G.neighborFinset v) \ BadCand).card : ℝ) := by
    have hsdiff : ((Q j ∩ G.neighborFinset v).card : ℝ) - (BadCand.card : ℝ) ≤
        (((Q j ∩ G.neighborFinset v) \ BadCand).card : ℝ) := by
      have hnat := Finset.card_sdiff_add_card_inter (Q j ∩ G.neighborFinset v) BadCand
      have hint : (Q j ∩ G.neighborFinset v ∩ BadCand).card ≤ BadCand.card :=
        Finset.card_le_card Finset.inter_subset_right
      have hnat' : (Q j ∩ G.neighborFinset v).card ≤
          ((Q j ∩ G.neighborFinset v) \ BadCand).card + BadCand.card := by omega
      have hreal' : ((Q j ∩ G.neighborFinset v).card : ℝ) ≤
          (((Q j ∩ G.neighborFinset v) \ BadCand).card : ℝ) + (BadCand.card : ℝ) := by
        exact_mod_cast hnat'
      linarith only [hreal']
    have hη_sum : denomK * (η₁ + η₂) ≤ c₁ / 2 := by
      have h1 : denomK * η₁ ≤ denomK * η₂ := mul_le_mul_of_nonneg_left hη₁_le_η₂ hdenomK_pos.le
      have h2 : denomK * η₂ ≤ c₁ / 4 := hη₂_c₁
      linarith only [h1, h2]
    have hmul_sum : denomK * ((η₁ + η₂) * (n : ℝ)) ≤ (c₁ / 2) * (n : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hη_sum hn_pos.le
    have hmul_TS : ((T₀ ∪ S).card : ℝ) * ((η₁ + η₂) * (n : ℝ)) ≤
        denomK * ((η₁ + η₂) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hTS_le (mul_nonneg (add_nonneg hη₁_nn hη₂_nn) hn_pos.le)
    have ha_c₁' : (a : ℝ) ≤ (c₁ / 2) * (n : ℝ) := ha_c₁
    calc (a : ℝ) ≤ (c₁ / 2) * (n : ℝ) := ha_c₁'
      _ ≤ c₁ * (n : ℝ) - denomK * ((η₁ + η₂) * (n : ℝ)) := by linarith only [hmul_sum]
      _ ≤ ((Q j ∩ G.neighborFinset v).card : ℝ) -
            ((T₀ ∪ S).card : ℝ) * ((η₁ + η₂) * (n : ℝ)) := by
          linarith only [hv_nbr_ge j hj, hmul_TS]
      _ ≤ ((Q j ∩ G.neighborFinset v).card : ℝ) - (BadCand.card : ℝ) := by
          linarith only [hBadCand_le]
      _ ≤ (((Q j ∩ G.neighborFinset v) \ BadCand).card : ℝ) := hsdiff
  refine (by exact_mod_cast hcard_r :
    a ≤ ((Q j ∩ G.neighborFinset v) \ BadCand).card).trans ?_
  convert Finset.card_le_card hsub

private lemma compl_progressive_step_contradiction {k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) :
    let H := complTarget k b; let F := complForbidden k a; let c := 2 * a - 1
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsExtremalGraph G H F → ¬ (turanGraph n k ⊑ G) →
      (∀ v : Fin n,
        copyCountIntersecting H (turanGraph n k) {⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩} ≤
          copyCountIntersecting H G {v}) →
      ∀ (A : Fin k → Finset (Fin n)), (Pairwise fun i j ↦ Disjoint (A i) (A j)) →
        (∀ i : Fin k, (A i).card = c) →
        (∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v) →
        copyCountIntersecting H (turanGraph n k) (turanFirstBlock n k c) ≤
          copyCountIntersecting H G (Finset.univ.biUnion A) →
        False := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  let c := 2 * a - 1
  have hca : a ≤ c := by dsimp only [c]; omega
  obtain ⟨δ, hδ_pos, hadj_ev⟩ := compl_claim_all_but_littleO_adj hk ha hb
  let denom : ℝ := ((Nat.factorial (b - 1) * (Nat.factorial b) ^ (k - 1) : ℕ) : ℝ)
  let facB : ℝ := ((Nat.factorial b : ℕ) : ℝ)
  let c₁ : ℝ := δ / (2 * ((k * b : ℕ) : ℝ) ^ 2)
  let denomK : ℝ := ((k * a + a + 1 : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  have hfacB_pos : 0 < facB := by dsimp only [facB]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hdenomK_pos : 0 < denomK := by dsimp only [denomK]; positivity
  let η₂ : ℝ := min (1 / (4 * (k : ℝ) * denomK)) (c₁ / (4 * denomK))
  have hη₂_pos : 0 < η₂ := lt_min (by positivity) (by positivity)
  have hη₂_k : η₂ ≤ 1 / (4 * (k : ℝ)) := by
    have h1 : 1 ≤ denomK := by dsimp only [denomK]; exact_mod_cast (by omega : 1 ≤ k * a + a + 1)
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith : 4 * (k : ℝ) ≤ 4 * (k : ℝ) * denomK))
  have hη₂_c₁ : denomK * η₂ ≤ c₁ / 4 := by
    have := (min_le_right _ _ : η₂ ≤ c₁ / (4 * denomK)); rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hη₂_k2 : denomK * η₂ ≤ 1 / (4 * (k : ℝ)) := by
    have := (min_le_left _ _ : η₂ ≤ 1 / (4 * (k : ℝ) * denomK))
    rw [le_div_iff₀ (by positivity)] at this; rw [le_div_iff₀ (by positivity)]; linarith
  let η₁ : ℝ := min η₂ (min (1 / (4 * (k : ℝ)))
    (min (1 / (2 * (k : ℝ) * ((k * b + 1 : ℕ) : ℝ))) (η₂ / (4 * ((k * b + 1 : ℕ) : ℝ)))))
  have hη₁_pos : 0 < η₁ :=
    lt_min hη₂_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hη₁_le_η₂ : η₁ ≤ η₂ := min_le_left _ _
  have hη₁_le_4k : η₁ ≤ 1 / (4 * (k : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη₁_kb1 : ((k * b - 1 - b : ℕ) : ℝ) * ((k : ℝ) * η₁) ≤ 1 / 2 := by
    have h1 : η₁ ≤ 1 / (2 * (k : ℝ) * ((k * b + 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ((k * b - 1 - b : ℕ) : ℝ) ≤ ((k * b + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k * b - 1 - b ≤ k * b + 1)
    rw [le_div_iff₀ (by positivity)] at h1
    have h3 : ((k * b - 1 - b : ℕ) : ℝ) * (2 * (k : ℝ) * η₁) ≤
        ((k * b + 1 : ℕ) : ℝ) * (2 * (k : ℝ) * η₁) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have hη₁_kb2 : 2 * ((k * b - 1 - b : ℕ) : ℝ) * ((k : ℝ) * η₁) ≤ (k : ℝ) * η₂ / 2 := by
    have h1 : η₁ ≤ η₂ / (4 * ((k * b + 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ((k * b - 1 - b : ℕ) : ℝ) ≤ ((k * b + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k * b - 1 - b ≤ k * b + 1)
    rw [le_div_iff₀ (by positivity)] at h1
    have h3 : ((k * b - 1 - b : ℕ) : ℝ) * η₁ ≤ η₂ / 4 :=
      (mul_le_mul_of_nonneg_right h2 hη₁_pos.le).trans (by linarith)
    nlinarith
  let η₀ : ℝ := min (1 / (2 * (k : ℝ))) (η₂ / (4 * ((k * b : ℕ) : ℝ)))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_k : (k : ℝ) * η₀ ≤ 1 := by
    have h1 : η₀ ≤ 1 / (2 * (k : ℝ)) := min_le_left _ _; rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη₀_kb : ((k * b - 1 : ℕ) : ℝ) * ((k : ℝ) * η₀) ≤ (k : ℝ) * η₂ / 4 := by
    have h1 : η₀ ≤ η₂ / (4 * ((k * b : ℕ) : ℝ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : ((k * b - 1 : ℕ) : ℝ) ≤ ((k * b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k * b) 1
    have h3 : ((k * b - 1 : ℕ) : ℝ) * (4 * η₀) ≤ ((k * b : ℕ) : ℝ) * (4 * η₀) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : ((k * b - 1 : ℕ) : ℝ) * η₀ ≤ η₂ / 4 := by linarith
    calc ((k * b - 1 : ℕ) : ℝ) * ((k : ℝ) * η₀)
        = (k : ℝ) * (((k * b - 1 : ℕ) : ℝ) * η₀) := by ring
      _ ≤ (k : ℝ) * (η₂ / 4) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (k : ℝ) * η₂ / 4 := by ring
  let ηA : ℝ := min (1 / (2 * (k : ℝ))) (η₁ ^ 2 / (2 * ((k ^ 2 * b : ℕ) : ℝ)))
  have hηA_pos : 0 < ηA := lt_min (by positivity) (by positivity)
  have hηA_k : (k : ℝ) * ηA ≤ 1 := by
    have h1 : ηA ≤ 1 / (2 * (k : ℝ)) := min_le_left _ _; rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hηA_kb : ((k * b : ℕ) : ℝ) * ((k : ℝ) * ηA) ≤ η₁ ^ 2 / 2 := by
    have h1 : ηA ≤ η₁ ^ 2 / (2 * ((k ^ 2 * b : ℕ) : ℝ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have hcast : ((k * b : ℕ) : ℝ) * (k : ℝ) = ((k ^ 2 * b : ℕ) : ℝ) := by push_cast; ring
    nlinarith
  let C_A : ℝ := facB ^ k * (2 * ((k ^ 2 * b : ℕ) : ℝ))
  let C_B : ℝ := denom * ((k * b : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ))
  have hCA_pos : 0 < C_A := by dsimp only [C_A]; positivity
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  let ε : ℝ := min (η₁ ^ 2 / (2 * (k : ℝ) ^ (k * b) * C_A))
    (min ((k : ℝ) * η₂ / (8 * (k : ℝ) ^ (k * b - 1) * C_B))
      (δ / (2 * ((k * b : ℕ) : ℝ) ^ 2 * (k : ℝ))))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_A : (k : ℝ) ^ (k * b) * (C_A * ε) ≤ η₁ ^ 2 / 2 := by
    have h1 : ε ≤ η₁ ^ 2 / (2 * (k : ℝ) ^ (k * b) * C_A) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hε_B : (k : ℝ) ^ (k * b - 1) * (C_B * ε) ≤ (k : ℝ) * η₂ / 8 := by
    have h1 : ε ≤ (k : ℝ) * η₂ / (8 * (k : ℝ) ^ (k * b - 1) * C_B) :=
      (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hε_δ : ((k * b : ℕ) : ℝ) ^ 2 * ((k : ℝ) * ε) ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * ((k * b : ℕ) : ℝ) ^ 2 * (k : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨N_kc, hN_kc⟩ := exists_nat_gt ((k * c : ℝ) / ε)
  obtain ⟨N_b1, hN_b1⟩ := exists_nat_gt (((b + 1 : ℕ) : ℝ) / ηA)
  obtain ⟨N_b2, hN_b2⟩ := exists_nat_gt (((b + 2 : ℕ) : ℝ) / η₀)
  obtain ⟨N_a1, hN_a1⟩ := exists_nat_gt ((a : ℝ) / (c₁ / 2))
  obtain ⟨N_a2, hN_a2⟩ := exists_nat_gt ((a : ℝ) * (4 * (k : ℝ)))
  let N₀ := max (k * (b + 2)) (max N_kc (max N_b1 (max N_b2 (max N_a1 N_a2))))
  filter_upwards [hadj_ev hε_pos, eventually_ge_atTop N₀] with
    n hadj_n hn_ge hn G _ hG_ext hG_notT hmin A hAd hAc hAa hNI
  have hfree : (complForbidden k a).Free G := hG_ext.free
  have hk_b2_le : k * (b + 2) ≤ n := le_trans (le_max_left _ _) hn_ge
  have hk_b_le : k * b ≤ n := (Nat.mul_le_mul_left k (by omega : b ≤ b + 2)).trans hk_b2_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkc_eps : ((k * c : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : (N_kc : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)
    have h2 := ((div_lt_iff₀ hε_pos).mp (hN_kc.trans_le h1)).le
    push_cast; linarith
  have hdiv_real : (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k : ℕ) : ℝ) := by
    have hmod := Nat.div_add_mod n k; have hmod_lt := Nat.mod_lt n hk1
    have hreal_div : (n : ℝ) ≤ (k : ℝ) * ((n / k : ℕ) : ℝ) + (k : ℝ) := by
      exact_mod_cast (by omega : n ≤ k * (n / k) + k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; linarith
  have hsubA : (1 / (k : ℝ) - ηA) * (n : ℝ) ≤ ((n / k - b : ℕ) : ℝ) := by
    have h1 : (N_b1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge))
    have h2 := ((div_lt_iff₀ hηA_pos).mp (hN_b1.trans_le h1)).le
    have hdiv_le : b ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by simpa [mul_comm] using hk_b_le)
    rw [Nat.cast_sub hdiv_le, sub_mul, one_div_mul_eq_div]; push_cast at h2 ⊢; linarith
  have hsub0 : (1 / (k : ℝ) - η₀) * (n : ℝ) ≤ ((n / k - 1 - b : ℕ) : ℝ) := by
    have h1 : (N_b2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
    have h2 := ((div_lt_iff₀ hη₀_pos).mp (hN_b2.trans_le h1)).le
    have hdiv_le : 1 + b ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr
      (by rw [mul_comm]; exact (Nat.mul_le_mul_left k (by omega : 1 + b ≤ b + 2)).trans hk_b2_le)
    rw [← Nat.sub_add_eq, Nat.cast_sub hdiv_le, sub_mul, one_div_mul_eq_div]
    push_cast at h2 ⊢; linarith
  have ha_c₁ : (a : ℝ) ≤ (c₁ / 2) * (n : ℝ) := by
    have h1 : (N_a1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge))))
    have h2 := ((div_lt_iff₀ (by positivity : 0 < c₁ / 2)).mp (hN_a1.trans_le h1)).le; linarith
  have ha_4k : (a : ℝ) ≤ (1 / (4 * (k : ℝ))) * (n : ℝ) := by
    have h1 : (N_a2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge))))
    have h2 := hN_a2.trans_le h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨hcov, hdeg_A, hbad_card⟩ := hadj_n hn G hfree hmin A hAd hAc hAa hNI
  let U' := Finset.univ.biUnion A
  have hU'_card : U'.card = k * c := card_biUnion_const hAd hAc
  let partOf (v : Fin n) (hv : v ∉ U') : Fin k := (hcov v hv).choose
  let P (r : Fin k) : Finset (Fin n) :=
    Finset.univ.filter fun v ↦ ∃ hv : v ∉ U', partOf v hv = r
  have hP_sub (r : Fin k) : P r ⊆ replaceablePart G A b δ r := fun v hv ↦ by
    obtain ⟨hvU, rfl⟩ := (Finset.mem_filter.mp hv).2; exact (hcov v hvU).choose_spec
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_filter.mpr fun _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hij (h1.symm.trans h2)
  have hP_disj_U' (r : Fin k) : Disjoint (P r) U' :=
    Finset.disjoint_left.mpr fun _ hvP hvU ↦ (Finset.mem_filter.mp hvP).2.choose hvU
  let BadAdj (r : Fin k) : Finset (Fin n) :=
    (P r).filter fun v ↦ ∃ j : Fin k, j ≠ r ∧ ∃ u ∈ A j, ¬ G.Adj v u
  let Q (r : Fin k) : Finset (Fin n) := P r \ BadAdj r
  have hQ_sub_P (r : Fin k) : Q r ⊆ P r := Finset.sdiff_subset
  have hQ_sub_B (r : Fin k) : Q r ⊆ replaceablePart G A b δ r := (hQ_sub_P r).trans (hP_sub r)
  have hQ_disj : Pairwise fun i j ↦ Disjoint (Q i) (Q j) := fun i j hij ↦
    (hP_disj hij).mono (hQ_sub_P i) (hQ_sub_P j)
  have hQ_disj_U' (r : Fin k) : Disjoint (Q r) U' := (hP_disj_U' r).mono_left (hQ_sub_P r)
  have hQ_adj_A (r : Fin k) : ∀ w ∈ Q r, ∀ j : Fin k, j ≠ r → ∀ u ∈ A j, G.Adj w u :=
    fun w hw j hj u hu ↦ by
      by_contra hnad
      exact (Finset.mem_sdiff.mp hw).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, j, hj, u, hu, hnad⟩)
  have hQ_deg (r : Fin k) : ∀ w ∈ Q r,
      (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a := fun w hw ↦ by
    by_contra! hge
    let T := Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u
    refine not_free_completeMultipartiteGraph_one_const_of_sets w
      (fun j ↦ if j = r then T else A j)
      (fun j ↦ by
        by_cases hjr : j = r
        · subst hjr; simp [T]
        · simp only [hjr, ↓reduceIte]; intro hwA
          exact (Finset.mem_filter.mp (hQ_sub_P r hw)).2.choose
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hwA⟩))
      (fun j₁ j₂ h12 ↦ by
        by_cases h1 : j₁ = r <;> by_cases h2 : j₂ = r
        · exact absurd (h1.trans h2.symm) h12
        · subst h1; simp only [↓reduceIte, h12.symm]
          exact ((hQ_disj_U' j₁).mono_left fun _ hx ↦ (Finset.mem_filter.mp hx).2.1).mono_right
            (Finset.subset_biUnion_of_mem A (Finset.mem_univ j₂))
        · subst h2; simp only [h1, ↓reduceIte]
          exact (((hQ_disj_U' j₂).mono_left
            fun _ hx ↦ (Finset.mem_filter.mp hx).2.1).mono_right
            (Finset.subset_biUnion_of_mem A (Finset.mem_univ j₁))).symm
        · simp only [h1, h2, ↓reduceIte]; exact hAd h12)
      (fun j ↦ by
        by_cases hjr : j = r
        · simp only [hjr, ↓reduceIte]; exact hge
        · simp only [hjr, ↓reduceIte]; rw [hAc j]; exact hca)
      (fun j u hu ↦ by
        by_cases hjr : j = r
        · subst hjr; simp only [↓reduceIte] at hu; exact (Finset.mem_filter.mp hu).2.2
        · simp only [hjr, ↓reduceIte] at hu; exact hQ_adj_A r w hw j hjr u hu)
      (fun j₁ j₂ h12 u hu x hx ↦ by
        by_cases h1 : j₁ = r <;> by_cases h2 : j₂ = r
        · exact absurd (h1.trans h2.symm) h12
        · subst h1; simp only [↓reduceIte, h12.symm] at hu hx
          exact hQ_adj_A j₁ u (Finset.mem_filter.mp hu).2.1 j₂ h2 x hx
        · subst h2; simp only [h1, ↓reduceIte] at hu hx
          exact (hQ_adj_A j₂ x (Finset.mem_filter.mp hx).2.1 j₁ h1 u hu).symm
        · simp only [h1, h2, ↓reduceIte] at hu hx; exact hAa j₁ j₂ h12 u hu x hx) hfree
  let Q' : Finset (Fin n) := Finset.univ.biUnion Q
  let Bad : Finset (Fin n) := Finset.univ \ Q'
  have hBadAdj_le (r : Fin k) : ((BadAdj r).card : ℝ) ≤ ε * (n : ℝ) := by
    have hnat : (BadAdj r).card ≤ Nat.card {v : Fin n // v ∈ replaceablePart G A b δ r ∧
        ∃ j : Fin k, j ≠ r ∧ ∃ u ∈ A j, ¬ G.Adj v u} := by
      rw [← Fintype.card_coe (BadAdj r), Fintype.card_eq_nat_card]
      exact Nat.card_le_card_of_injective
        (fun x ↦ ⟨x.1, hP_sub r (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩)
        fun _ _ h ↦ Subtype.ext
          (congrArg (Subtype.val : {v : Fin n // v ∈ replaceablePart G A b δ r ∧
            ∃ j : Fin k, j ≠ r ∧ ∃ u ∈ A j, ¬ G.Adj v u} → Fin n) h)
    exact (Nat.cast_le (α := ℝ).mpr hnat).trans (hbad_card r)
  have hBadAll_card : ((Finset.univ.biUnion BadAdj).card : ℝ) ≤ (k : ℝ) * ε * (n : ℝ) := by
    calc ((Finset.univ.biUnion BadAdj).card : ℝ) ≤ ∑ r : Fin k, ((BadAdj r).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k, ε * (n : ℝ) := Finset.sum_le_sum fun r _ ↦ hBadAdj_le r
      _ = (k : ℝ) * ε * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hBad_card_le : (Bad.card : ℝ) ≤ 2 * (k : ℝ) * ε * (n : ℝ) := by
    have hBad_sub : Bad ⊆ U' ∪ Finset.univ.biUnion BadAdj := fun v hv ↦ by
      by_cases hvU : v ∈ U'
      · exact Finset.mem_union_left _ hvU
      · refine Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨partOf v hvU, Finset.mem_univ _, ?_⟩)
        by_contra hnb
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨partOf v hvU, Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, rfl⟩, hnb⟩⟩)
    have h1 : (Bad.card : ℝ) ≤ (U'.card : ℝ) + ((Finset.univ.biUnion BadAdj).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
    have hk_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have heps_le : ε * (n : ℝ) ≤ (k : ℝ) * ε * (n : ℝ) := by
      calc ε * (n : ℝ) = (1 * ε) * (n : ℝ) := by ring
        _ ≤ ((k : ℝ) * ε) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hε_pos.le) hn_pos.le
        _ = (k : ℝ) * ε * (n : ℝ) := by ring
    rw [hU'_card] at h1; linarith only [h1, hkc_eps, heps_le, hBadAll_card]
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hQ_size_diff : ∀ r : Fin k, |(Q r).card / (n : ℝ) - 1 / (k : ℝ)| ≤ η₁ :=
    compl_step_Q_size_diff hk ha hb hn G hG_ext Q hQ_disj hQ_deg
      hη₁_pos hη₁_le_4k hηA_pos.le (min_le_left _ _) hηA_k hηA_kb hε_A hsubA hBad_card_le
  have hQ_upper (r : Fin k) : ((Q r).card : ℝ) ≤ (1 / (k : ℝ) + η₁) * (n : ℝ) := by
    have h1 := (abs_le.mp (hQ_size_diff r)).2; rw [← div_le_iff₀ hn_pos]; linarith only [h1]
  have hQ_lower (r : Fin k) : (1 / (k : ℝ) - η₁) * (n : ℝ) ≤ ((Q r).card : ℝ) := by
    have h1 := (abs_le.mp (hQ_size_diff r)).1; rw [← le_div_iff₀ hn_pos]; linarith only [h1]
  have hL438 : ∀ (w : Fin n) (r : Fin k),
      (Finset.univ.filter fun u ↦ u ∈ Q r ∧ G.Adj w u).card < a →
      ∀ j : Fin k, j ≠ r → (1 / (k : ℝ) - η₂) * (n : ℝ) ≤ ((Q j ∩ G.neighborFinset w).card : ℝ) :=
    compl_step_Q_neighbor_lb hk ha hb hn hk_b2_le G hmin Q hQ_disj hQ_deg
      hη₀_pos (min_le_left _ _) hη₀_k hη₀_kb hη₁_pos hη₁_kb1 hη₁_kb2 hη₂_pos hη₂_k
      hε_B hsub0 hBad_card_le hQ_upper
  have hB_not_Q_other (i j : Fin k) (hij : j ≠ i) {v : Fin n}
      (hv : v ∈ replaceablePart G A b δ i) : v ∉ Q j := fun hvQ ↦ by
    have hdeg_lt := hdeg_A i v hv
    have hsub : Nat.card {u : Fin n // u ∈ A i ∧ G.Adj v u} = (A i).card := by
      have he : {u : Fin n // u ∈ A i ∧ G.Adj v u} ≃ ↥(A i) :=
        ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun x ↦ ⟨x.1, x.2, hQ_adj_A j v hvQ i hij.symm x.1 x.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hAc i] at hsub; omega
  have hmiss_Q (u : Fin n) (s : Fin k)
      (hu : (1 / (k : ℝ) - η₂) * (n : ℝ) ≤ ((Q s ∩ G.neighborFinset u).card : ℝ)) :
      (((Q s).filter fun w ↦ ¬ G.Adj u w).card : ℝ) ≤ (η₁ + η₂) * (n : ℝ) := by
    have hsplit : (Q s ∩ G.neighborFinset u).card + ((Q s).filter fun w ↦ ¬ G.Adj u w).card =
        (Q s).card := by
      rw [show Q s ∩ G.neighborFinset u = (Q s).filter fun w ↦ G.Adj u w by
        ext w; simp [G.mem_neighborFinset]]
      exact Finset.card_filter_add_card_filter_not _
    have h1 := hQ_upper s
    have h3 : ((Q s ∩ G.neighborFinset u).card : ℝ) +
        (((Q s).filter fun w ↦ ¬ G.Adj u w).card : ℝ) = ((Q s).card : ℝ) := by exact_mod_cast hsplit
    linarith only [h1, hu, h3]
  have hB_lt_Qi (i : Fin k) {v : Fin n} (hv : v ∈ replaceablePart G A b δ i) :
      (Finset.univ.filter fun u ↦ u ∈ Q i ∧ G.Adj v u).card < a :=
    compl_step_B_deg_in_Q hk ha hb hn G hfree A Q hAc hQ_disj hQ_disj_U' hQ_deg
      (fun r u hu ↦ hdeg_A r u (hQ_sub_B r hu)) (Finset.univ.biUnion BadAdj)
      (fun u huU huB ↦ Finset.mem_biUnion.mpr ⟨partOf u huU, Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU, rfl⟩,
          fun h ↦ huB (Finset.mem_biUnion.mpr ⟨partOf u huU, Finset.mem_univ _, h⟩)⟩⟩)
      hη₁_pos.le hη₂_pos.le hη₁_le_η₂ hη₂_c₁ ha_c₁ hε_δ hBadAll_card
      hL438 hB_not_Q_other hmiss_Q i hv
  let P' (r : Fin k) : Finset (Fin n) := A r ∪ P r
  have hP'_disj : Pairwise fun i j ↦ Disjoint (P' i) (P' j) := fun i j hij ↦ by
    dsimp only [P']
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hAd hij, (hP_disj_U' j).symm.mono_left (Finset.subset_biUnion_of_mem A
      (Finset.mem_univ i))⟩,
      ⟨(hP_disj_U' i).mono_right (Finset.subset_biUnion_of_mem A (Finset.mem_univ j)), hP_disj hij⟩⟩
  have hP'_cov : ∀ v : Fin n, ∃ r : Fin k, v ∈ P' r := fun v ↦ by
    by_cases hvU : v ∈ U'
    · rcases Finset.mem_biUnion.mp hvU with ⟨r, _, hr⟩; exact ⟨r, Finset.mem_union_left _ hr⟩
    · exact ⟨partOf v hvU, Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, rfl⟩)⟩
  have hP'_deg : ∀ i : Fin k, ∀ v ∈ P' i,
      (Finset.univ.filter fun w ↦ w ∈ P' i ∧ G.Adj v w).card < a := fun i v hv ↦ by
    by_contra! hge
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hge
    have hv_not_T₀ : v ∉ T₀ := fun h ↦ G.loopless.irrefl v (Finset.mem_filter.mp (hT₀_sub h)).2.2
    have hT₀_adj : ∀ u ∈ T₀, G.Adj v u := fun u hu ↦ (Finset.mem_filter.mp (hT₀_sub hu)).2.2
    have hT₀_inP' : T₀ ⊆ P' i := fun u hu ↦ (Finset.mem_filter.mp (hT₀_sub hu)).2.1
    have hu_miss (u : Fin n) (hu : u ∈ P' i) (j : Fin k) (hj : j ≠ i) :
        (((Q j).filter fun w ↦ ¬ G.Adj u w).card : ℝ) ≤ (η₁ + η₂) * (n : ℝ) := by
      rcases Finset.mem_union.mp hu with huA | huP
      · have h0 : (Q j).filter (fun w ↦ ¬ G.Adj u w) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
            (Finset.mem_filter.mp hw).2
              (hQ_adj_A j w (Finset.mem_filter.mp hw).1 i hj.symm u huA).symm
        rw [h0, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (add_nonneg hη₁_pos.le hη₂_pos.le) hn_pos.le
      · exact hmiss_Q u j (hL438 u i (hB_lt_Qi i (hP_sub i huP)) j hj)
    refine not_free_of_common_neighbors_sets G hfree i v T₀ hv_not_T₀ hT₀_card hT₀_adj Q
      hQ_disj
      (fun j hj hvQ ↦ Finset.disjoint_left.mp (hP'_disj hj.symm) hv
        (Finset.mem_union_right _ (hQ_sub_P j hvQ)))
      (fun j hj ↦ (hP'_disj hj.symm).mono hT₀_inP' ((hQ_sub_P j).trans Finset.subset_union_right))
      fun j hj S hS_card hS_inQ ↦ ?_
    let BadCand := (insert v T₀ ∪ S).biUnion fun u ↦ (Q j).filter fun w ↦ ¬ G.Adj u w
    have hsub : Q j \ BadCand ⊆
        (Q j).filter fun w ↦ G.Adj v w ∧ (∀ u ∈ T₀, G.Adj u w) ∧ (∀ u ∈ S, G.Adj u w) :=
      fun w hw ↦ by
        rcases Finset.mem_sdiff.mp hw with ⟨hwQ, hw_nb⟩
        refine Finset.mem_filter.mpr ⟨hwQ, ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · by_contra hnad; exact hw_nb (Finset.mem_biUnion.mpr ⟨v,
            Finset.mem_union_left _ (Finset.mem_insert_self _ _),
            Finset.mem_filter.mpr ⟨hwQ, hnad⟩⟩)
        · by_contra hnad; exact hw_nb (Finset.mem_biUnion.mpr ⟨u,
            Finset.mem_union_left _ (Finset.mem_insert_of_mem hu),
            Finset.mem_filter.mpr ⟨hwQ, hnad⟩⟩)
        · by_contra hnad; exact hw_nb (Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_right _ hu,
            Finset.mem_filter.mpr ⟨hwQ, hnad⟩⟩)
    have hBadCand_le :
        (BadCand.card : ℝ) ≤ ((insert v T₀ ∪ S).card : ℝ) * ((η₁ + η₂) * (n : ℝ)) := by
      have h1 : BadCand.card ≤ ∑ u ∈ insert v T₀ ∪ S, ((Q j).filter fun w ↦ ¬ G.Adj u w).card :=
        Finset.card_biUnion_le
      have h2 : ∑ u ∈ insert v T₀ ∪ S, (((Q j).filter fun w ↦ ¬ G.Adj u w).card : ℝ) ≤
          ∑ _u ∈ insert v T₀ ∪ S, (η₁ + η₂) * (n : ℝ) := Finset.sum_le_sum fun u hu ↦ by
        rcases Finset.mem_union.mp hu with huT | huS
        · rcases Finset.mem_insert.mp huT with rfl | huT₀
          · exact hu_miss u hv j hj
          · exact hu_miss u (hT₀_inP' huT₀) j hj
        · obtain ⟨r, _, hrj, hur⟩ := hS_inQ u huS
          exact hmiss_Q u j (hL438 u r (hQ_deg r u hur) j hrj.symm)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact (by exact_mod_cast h1 : (BadCand.card : ℝ) ≤ _).trans h2
    have hTS_le : ((insert v T₀ ∪ S).card : ℝ) ≤ denomK := by
      have h1 := (Finset.card_union_le (insert v T₀) S).trans
        (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by rw [hT₀_card])) hS_card)
      have h2 : a + 1 + (k - 1) * a ≤ k * a + a + 1 := by
        have : a + (k - 1) * a = k * a := by rw [← one_add_mul, Nat.add_sub_cancel' hk1]
        omega
      dsimp only [denomK]; exact_mod_cast h1.trans h2
    have hcard_r : (a : ℝ) ≤ ((Q j \ BadCand).card : ℝ) := by
      have hsdiff : ((Q j).card : ℝ) - (BadCand.card : ℝ) ≤ ((Q j \ BadCand).card : ℝ) := by
        have hnat := Finset.card_sdiff_add_card_inter (Q j) BadCand
        have hint : (Q j ∩ BadCand).card ≤ BadCand.card :=
          Finset.card_le_card Finset.inter_subset_right
        have hnat' : (Q j).card ≤ (Q j \ BadCand).card + BadCand.card := by omega
        have hreal' : ((Q j).card : ℝ) ≤ ((Q j \ BadCand).card : ℝ) + (BadCand.card : ℝ) := by
          exact_mod_cast hnat'
        linarith only [hreal']
      have hη_sum : denomK * (η₁ + η₂) ≤ 1 / (2 * (k : ℝ)) := by
        have h1 : denomK * η₁ ≤ denomK * η₂ := mul_le_mul_of_nonneg_left hη₁_le_η₂ hdenomK_pos.le
        have hdiv : (2 : ℝ) * (1 / (4 * (k : ℝ))) = 1 / (2 * (k : ℝ)) := by
          field_simp [hk_pos_r.ne']; ring
        linarith only [h1, hη₂_k2, hdiv]
      have hmul_sum : denomK * ((η₁ + η₂) * (n : ℝ)) ≤ (1 / (2 * (k : ℝ))) * (n : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hη_sum hn_pos.le
      have hmul_TS : ((insert v T₀ ∪ S).card : ℝ) * ((η₁ + η₂) * (n : ℝ)) ≤
          denomK * ((η₁ + η₂) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hTS_le
          (mul_nonneg (add_nonneg hη₁_pos.le hη₂_pos.le) hn_pos.le)
      have hQj_lb : (3 / (4 * (k : ℝ))) * (n : ℝ) ≤ ((Q j).card : ℝ) := by
        have h4 : 1 / (k : ℝ) - 1 / (4 * (k : ℝ)) = 3 / (4 * (k : ℝ)) := by
          field_simp [hk_pos_r.ne']; ring
        have h1 : 3 / (4 * (k : ℝ)) ≤ 1 / (k : ℝ) - η₁ := by linarith only [h4, hη₁_le_4k]
        calc (3 / (4 * (k : ℝ))) * (n : ℝ) ≤ (1 / (k : ℝ) - η₁) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hn_pos.le
          _ ≤ ((Q j).card : ℝ) := hQ_lower j
      calc (a : ℝ) ≤ (1 / (4 * (k : ℝ))) * (n : ℝ) := ha_4k
        _ ≤ (3 / (4 * (k : ℝ))) * (n : ℝ) - denomK * ((η₁ + η₂) * (n : ℝ)) := by
            have h4 : 3 / (4 * (k : ℝ)) - 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) := by
              field_simp [hk_pos_r.ne']; ring
            have hsub : (3 / (4 * (k : ℝ)) - 1 / (2 * (k : ℝ))) * (n : ℝ) =
                (1 / (4 * (k : ℝ))) * (n : ℝ) := by rw [h4]
            rw [sub_mul] at hsub
            linarith only [hmul_sum, hsub]
        _ ≤ ((Q j).card : ℝ) - ((insert v T₀ ∪ S).card : ℝ) * ((η₁ + η₂) * (n : ℝ)) := by
            linarith only [hQj_lb, hmul_TS]
        _ ≤ ((Q j).card : ℝ) - (BadCand.card : ℝ) := by linarith only [hBadCand_le]
        _ ≤ ((Q j \ BadCand).card : ℝ) := hsdiff
    refine (by exact_mod_cast hcard_r : a ≤ (Q j \ BadCand).card).trans ?_
    convert Finset.card_le_card hsub
  have hP'_deg_nat : ∀ i : Fin k, ∀ v ∈ P' i,
      Nat.card {w : Fin n // w ∈ P' i ∧ G.Adj v w} < a := fun i v hv ↦ by
    refine lt_of_le_of_lt ?_ (hP'_deg i v hv)
    rw [← Fintype.card_coe (Finset.univ.filter fun w ↦ w ∈ P' i ∧ G.Adj v w),
      Fintype.card_eq_nat_card]
    exact Nat.card_le_card_of_injective
      (fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩)
      fun ⟨w₁, _⟩ ⟨w₂, _⟩ h ↦ by obtain rfl : w₁ = w₂ := congrArg Subtype.val h; rfl
  exact compl_step_final_kPartite hk1 ha hb hk_b_le G hG_ext hG_notT P' hP'_disj hP'_cov hP'_deg_nat

/-! ### 4. Main Completion Theorem (`Theorem \ref{compl}`) -/

/-- `Theorem \ref{compl}` (`main.tex:354-355`): for `k ≥ 2`, `a ≥ 1`, and `b > 2a - 2`, the
complete balanced `k`-partite graph `K_{b,...,b}` is `K_{1,a,...,a}`-Turán-good, and every
sufficiently large extremal graph contains `T_k(n)`. -/
theorem isFTuranGood_completeMultipartite_one_const {k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 * a - 2 < b) :
    let H := completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)
    let F := completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
    IsFTuranGood H F ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F → turanGraph n k ⊑ G := by
  classical
  intro H F
  have hk1 : 1 ≤ k := by omega
  have hb1 : 1 ≤ b := by omega
  have hba : a ≤ b := by omega
  let c := 2 * a - 1
  have hcb : c ≤ b := by dsimp only [c]; omega
  have hc1 : 1 ≤ c := by dsimp only [c]; omega
  let 𝒢 : (n : ℕ) → SimpleGraph (Fin n) → Prop := fun n Gm ↦ F.Free Gm ∧ turanGraph n k ⊑ Gm
  have h𝒢_nonempty : ∀ n : ℕ, ∃ G : SimpleGraph (Fin n), 𝒢 n G := fun n ↦
    ⟨turanGraph n k, free_completeMultipartiteGraph_one_const_turanGraph n k a hk1 ha,
      IsContained.refl _⟩
  have h𝒢_free : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), 𝒢 n G → F.Free G := fun _ _ h ↦ h.1
  have h𝒢_const : ∀ n : ℕ, ∀ G₁ G₂ : SimpleGraph (Fin n), 𝒢 n G₁ → 𝒢 n G₂ →
      G₁.copyCount H = G₂.copyCount H := fun n G₁ G₂ h₁ h₂ ↦ by
    by_cases hn : k * a ≤ n
    · exact (copyCount_eq_turanGraph_of_free_of_turanGraph_isContained hk1 ha hb hn h₁.1 h₁.2).trans
        (copyCount_eq_turanGraph_of_free_of_turanGraph_isContained hk1 ha hb hn h₂.1 h₂.2).symm
    · have hzero (Gm : SimpleGraph (Fin n)) : Gm.copyCount H = 0 := by
        rw [copyCount_eq_zero]; rintro ⟨f⟩
        have hle := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
          smul_eq_mul] at hle
        have : k * a ≤ k * b := Nat.mul_le_mul_left k hba
        omega
      rw [hzero G₁, hzero G₂]
  obtain ⟨_, _, hturi_ev⟩ := compl_claim_turi hk ha hb
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hturi_ev
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (compl_progressive_step_contradiction hk ha hb)
  let n₀ := max (max N₁ N₂) (max (2 * k * c) (k * b + 1))
  have hprog := progressive_induction H F 𝒢 n₀ h𝒢_nonempty h𝒢_free h𝒢_const fun n hn G hG ↦ by
    have hn1 : 1 ≤ n := by have := le_trans (le_max_right _ _) hn; omega
    have hkb_le : k * b ≤ n := by have := le_trans (le_max_right _ _) hn; omega
    have hkc_le : k * c ≤ n := (Nat.mul_le_mul_left k hcb).trans hkb_le
    have hkc_half : k * c ≤ n / 2 := by
      have h1 : 2 * (k * c) ≤ n := by
        rw [← mul_assoc]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      omega
    rcases hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)) hn1 G hG.free with
      hleft | ⟨hnot𝒢, hmin, _⟩
    · exact hleft
    · have hnotT : ¬ (turanGraph n k ⊑ G) := fun hT ↦ hnot𝒢 ⟨hG.free, hT⟩
      have hKc_in_G : complTarget k c ⊑ G := by
        by_contra hnotKc
        have hKc_in_H : complTarget k c ⊑ H :=
          ⟨⟨⟨fun ⟨i, y⟩ ↦ ⟨i, ⟨y.1, lt_of_lt_of_le y.2 hcb⟩⟩,
             fun {x y} hxy ↦ hxy⟩, fun ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ hEq ↦ by
               obtain rfl : i₁ = i₂ := congrArg Sigma.fst hEq
               have hv := congrArg (fun z : Σ _ : Fin k, Fin b ↦ z.2.1) hEq
               exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))⟩⟩
        have hG0 : G.copyCount H = 0 := by
          rw [copyCount_eq_zero]; rintro ⟨f⟩; exact hnotKc (hKc_in_H.trans ⟨f⟩)
        have hT_pos : 0 < (turanGraph n k).copyCount H := by
          rw [← copyCount_iso_congr (completeMultipartiteBalancedIsoTuranGraph n k hk1) .refl,
            partGraph_copyCount_completeMultipartiteGraph hb1]
          refine Finset.prod_pos fun i _ ↦ Nat.choose_pos ?_
          rw [balancedPartSizes_def]
          have : b ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by simpa [mul_comm] using hkb_le)
          omega
        have hT_le_G : (turanGraph n k).copyCount H ≤ G.copyCount H :=
          (copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n)
            (free_completeMultipartiteGraph_one_const_turanGraph n k a hk1 ha)).trans
            (by simpa [Fintype.card_fin] using hG.copyCount_eq.symm.le)
        omega
      obtain ⟨f⟩ := hKc_in_G
      let A : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.image fun y : Fin c ↦ f ⟨i, y⟩
      have hAd : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
        Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
          rcases Finset.mem_image.mp hu1 with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hu2 with ⟨y₂, _, hEq⟩
          exact hij (Sigma.ext_iff.mp (f.injective hEq)).1.symm
      have hAc : ∀ i : Fin k, (A i).card = c := fun i ↦ by
        dsimp only [A]
        rw [Finset.card_image_of_injective Finset.univ
          (fun y₁ y₂ (hEq : f ⟨i, y₁⟩ = f ⟨i, y₂⟩) ↦
            eq_of_heq (Sigma.ext_iff.mp (f.injective hEq)).2),
          Finset.card_univ, Fintype.card_fin]
      have hAa : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v :=
        fun i j hij u hu v hv ↦ by
          rcases Finset.mem_image.mp hu with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨y₂, _, rfl⟩
          exact f.toHom.map_adj hij
      let U' := Finset.univ.biUnion A
      have hU'_card : U'.card = k * c := card_biUnion_const hAd hAc
      have hcontra : ¬ (copyCountIntersecting H (turanGraph n k) (turanFirstBlock n k c) ≤
          copyCountIntersecting H G U') := fun hNI ↦
        hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
          hn1 G hG hnotT hmin A hAd hAc hAa hNI
      have hT_del : (turanGraph (n - U'.card) k).copyCount H ≤
          ((turanGraph n k).induce (turanFirstBlock n k c : Set (Fin n))ᶜ).copyCount H := by
        rw [hU'_card, copyCount_iso_congr (turanGraphInduceFirstBlockIso n k c hkc_le) .refl]
      exact ⟨U', turanGraph n k, turanFirstBlock n k c,
        ⟨free_completeMultipartiteGraph_one_const_turanGraph n k a hk1 ha, IsContained.refl _⟩,
        by rw [hU'_card]; exact Nat.mul_pos hk1 hc1, by rw [hU'_card]; exact hkc_half,
        Nat.le_of_lt (not_le.mp hcontra), fun hEq ↦ absurd hEq.ge hcontra,
        turanGraph (n - U'.card) k,
        ⟨free_completeMultipartiteGraph_one_const_turanGraph (n - U'.card) k a hk1 ha,
          IsContained.refl _⟩, hT_del⟩
  have hχF : F.chromaticNumber = (k + 1 : ℕ) :=
    chromaticNumber_completeMultipartiteGraph_one_const ha
  have hfree_H : F.Free H := free_of_chromaticNumber_eq_of_colorable hχF
    ⟨Coloring.mk Sigma.fst fun h ↦ h⟩
  constructor
  · rw [isFTuranGood_iff_of_chromaticNumber_eq hχF]
    refine ⟨hfree_H, ?_⟩
    filter_upwards [hprog] with n hn
    exact hn.1 (turanGraph n k)
      ⟨free_completeMultipartiteGraph_one_const_turanGraph n k a hk1 ha, IsContained.refl _⟩
  · filter_upwards [hprog] with n hn G hG
    exact (hn.2 G hG).2

/-! ### 5. Color-Critical Vertex Characterization (`Theorem \ref{critver}`) -/

private lemma exists_nat_add_one_chromaticNumber {U : Type*} [Finite U] {F : SimpleGraph U}
    (hχ : 3 ≤ F.chromaticNumber) :
    ∃ k : ℕ, 2 ≤ k ∧ F.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
  have := Fintype.ofFinite U
  have hne_top : F.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (F.colorable_of_fintype).chromaticNumber_le
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hm3 : 3 ≤ m := by exact_mod_cast hm.symm ▸ hχ
  refine ⟨m - 1, by omega, ?_⟩
  rw [← hm, show m - 1 + 1 = m by omega]

/-- Backward direction of `Theorem \ref{critver}` (`main.tex:462`): if `F` is a finite graph with
`3 ≤ χ(F)` and a color-critical vertex, then there exists a non-edgeless `F`-Turán-good graph
`H ≠ ⊥` (without needing an isolated-vertex restriction on `F`). -/
theorem exists_isFTuranGood_of_hasColorCriticalVertex
    {U : Type*} [Finite U] {F : SimpleGraph U}
    (hχ : 3 ≤ F.chromaticNumber) (hcrit : HasColorCriticalVertex F) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H ≠ ⊥ ∧ IsFTuranGood H F := by
  classical
  have := Fintype.ofFinite U
  obtain ⟨k, hk, hχ_eq⟩ := exists_nat_add_one_chromaticNumber hχ
  obtain ⟨v₀, ⟨C₀⟩⟩ := (hasColorCriticalVertex_iff_exists_colorable hχ_eq).mp hcrit
  have hne : Nonempty U := ⟨v₀⟩
  let a : ℕ := Fintype.card U
  have ha : 1 ≤ a := Fintype.card_pos
  let b : ℕ := 2 * a
  have hb : 2 * a - 2 < b := by dsimp only [b]; omega
  let W := Σ _ : Fin k, Fin b
  let H : SimpleGraph W := completeMultipartiteGraph (fun _ : Fin k ↦ Fin b)
  let F' := completeMultipartiteGraph (fun i : Fin (k + 1) ↦ Fin (if i = 0 then 1 else a))
  have hH_ne : H ≠ ⊥ := fun hbot ↦ by
    have hadj : H.Adj ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ ⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩ := by
      simp [H, Fin.ext_iff]
    rw [hbot] at hadj; exact hadj
  let eU : U ≃ Fin a := Fintype.equivFin U
  have hneq (j : Fin k) : (if j.succ = (0 : Fin (k + 1)) then 1 else a) = a := by simp
  let f : U → Σ i : Fin (k + 1), Fin (if i = 0 then 1 else a) := fun u ↦
    if hu : u = v₀ then ⟨0, ⟨0, by simp⟩⟩
    else ⟨(C₀ ⟨u, hu⟩).succ, Fin.cast (hneq (C₀ ⟨u, hu⟩)).symm (eU u)⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ hEq ↦ by
    dsimp only [f] at hEq
    by_cases h1 : u₁ = v₀ <;> by_cases h2 : u₂ = v₀
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact absurd (congrArg Sigma.fst hEq).symm (Fin.succ_ne_zero _)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      exact absurd (congrArg Sigma.fst hEq) (Fin.succ_ne_zero _)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hp := Fin.succ_injective _ (congrArg Sigma.fst hEq)
      have hv : (Fin.cast (hneq (C₀ ⟨u₁, h1⟩)).symm (eU u₁)).val =
          (Fin.cast (hneq (C₀ ⟨u₂, h2⟩)).symm (eU u₂)).val := by
        have := (Sigma.ext_iff.mp hEq).2
        have heq_fin : ∀ {i₁ i₂ : Fin (k + 1)} (_ : i₁ = i₂)
            (x : Fin (if i₁ = 0 then 1 else a)) (y : Fin (if i₂ = 0 then 1 else a)),
            HEq x y → x.val = y.val := by
          rintro i₁ _ rfl x y h; exact congrArg Fin.val (eq_of_heq h)
        exact heq_fin (congrArg Fin.succ hp) _ _ this
      exact eU.injective (Fin.ext (by simpa using hv))
  have hF_in_F' : F ⊑ F' := ⟨⟨⟨f, fun {u₁ u₂} huv ↦ by
    dsimp only [f]
    by_cases h1 : u₁ = v₀ <;> by_cases h2 : u₂ = v₀
    · subst h1 h2; exact absurd huv (F.loopless.irrefl _)
    · simp only [h1, h2, ↓reduceDIte]; exact (Fin.succ_ne_zero _).symm
    · simp only [h1, h2, ↓reduceDIte]; exact Fin.succ_ne_zero _
    · simp only [h1, h2, ↓reduceDIte]
      exact Fin.succ_injective _ |>.ne (C₀.valid huv)⟩, hf_inj⟩⟩
  obtain ⟨hH_good_F', _⟩ := isFTuranGood_completeMultipartite_one_const hk ha hb
  have hfree_H : F.Free H := free_of_chromaticNumber_eq_of_colorable hχ_eq
    ⟨Coloring.mk Sigma.fst fun h ↦ h⟩
  have hgood_H : IsFTuranGood H F := by
    rw [isFTuranGood_iff_of_chromaticNumber_eq hχ_eq]
    refine ⟨hfree_H, ?_⟩
    have hev := ((isFTuranGood_iff_of_chromaticNumber_eq
      (chromaticNumber_completeMultipartiteGraph_one_const ha)).mp hH_good_F').2
    filter_upwards [hev] with n hn
    refine le_antisymm ?_ ?_
    · rw [← hn]; exact hF_in_F'.generalizedExtremalNumber_le
    · exact copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
        (free_turanGraph_of_chromaticNumber_eq (by omega) hχ_eq n)
  exact ⟨W, inferInstance, H, hH_ne, hgood_H⟩

/-- Repaired `Theorem \ref{critver}` (`main.tex:237-239, 451-463`): for any finite graph `F` with
`3 ≤ χ(F)` and no isolated vertices, there exists a non-edgeless `F`-Turán-good graph `H ≠ ⊥` if
and only if `F` has a color-critical vertex. -/
theorem exists_isFTuranGood_iff_hasColorCriticalVertex
    {U : Type*} [Finite U] {F : SimpleGraph U}
    (hχ : 3 ≤ F.chromaticNumber) (hnoIso : ∀ u : U, ∃ v : U, F.Adj u v) :
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H ≠ ⊥ ∧ IsFTuranGood H F) ↔
      HasColorCriticalVertex F := by
  refine ⟨?_, exists_isFTuranGood_of_hasColorCriticalVertex hχ⟩
  rintro ⟨W, _, H, hH_ne, hgood⟩
  obtain ⟨k, hk, hχ_eq⟩ := exists_nat_add_one_chromaticNumber hχ
  have hH_col : H.Colorable k := by
    by_contra hnot_col
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.mp ((isFTuranGood_iff_of_chromaticNumber_eq hχ_eq).mp hgood).2
    let n : ℕ := max N₀ (Fintype.card W)
    have hT_zero : (turanGraph n k).copyCount H = 0 := by
      rw [copyCount_eq_zero]; rintro ⟨f⟩
      have : NeZero k := ⟨by omega⟩
      exact hnot_col ((Colorable.turanGraph n k).of_hom f.toHom)
    let G : SimpleGraph (W ⊕ Fin (n - Fintype.card W)) := H ⊕g (⊥ : SimpleGraph _)
    have hcardG : Fintype.card (W ⊕ Fin (n - Fintype.card W)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin]; exact Nat.add_sub_cancel' (le_max_right _ _)
    have hG_free : F.Free G := free_sum_bot_of_no_isolated hnoIso hgood.free
    have hG_pos : 1 ≤ G.copyCount H := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, copyCount_eq_zero]
      exact fun h ↦ h ⟨Embedding.sumInl.toCopy⟩
    have hle := copyCount_le_generalizedExtremalNumber hcardG hG_free (H := H)
    rw [hN₀ n (le_max_left _ _), hT_zero] at hle; omega
  by_contra hnot_crit
  exact not_isFTuranGood_of_not_hasColorCriticalVertex hk hχ_eq hnot_crit hH_ne hH_col hgood

/-- Concrete witness for `Theorem \ref{compl}`: `K_{3, 3}` is `K_{1, 2, 2}`-Turán-good and every
sufficiently large extremal graph contains `T_2(n)`. -/
theorem isFTuranGood_completeMultipartite_two_three_witness :
    let H := completeMultipartiteGraph (fun _ : Fin 2 ↦ Fin 3)
    let F := completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (if i = 0 then 1 else 2))
    IsFTuranGood H F ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ G : SimpleGraph (Fin n), IsExtremalGraph G H F → turanGraph n 2 ⊑ G :=
  isFTuranGood_completeMultipartite_one_const (by omega) (by omega) (by omega)

/-- Concrete witness for `Theorem \ref{critver}`: `C_5` has a non-edgeless `C_5`-Turán-good
graph, while `K_3 ⊕g K_3` does not. -/
theorem exists_isFTuranGood_cycleGraph_five_witness :
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H ≠ ⊥ ∧ IsFTuranGood H (cycleGraph 5)) ∧
    ¬ ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H ≠ ⊥ ∧ IsFTuranGood H ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨(exists_isFTuranGood_iff_hasColorCriticalVertex ?_ ?_).mpr ?_, ?_⟩
  · rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)]
  · intro u; fin_cases u
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨0, by decide⟩
  · exact hasColorCriticalVertex_of_isVertexCritical isVertexCritical_cycleGraph_five
  · rw [exists_isFTuranGood_iff_hasColorCriticalVertex]
    · exact not_hasColorCriticalVertex_sum_top_fin_three
    · simp
    · rintro (a | b)
      · obtain ⟨a', ha'⟩ : ∃ a' : Fin 3, a ≠ a' := by fin_cases a <;> [exact ⟨1, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        exact ⟨.inl a', by simp [ha']⟩
      · obtain ⟨b', hb'⟩ : ∃ b' : Fin 3, b ≠ b' := by fin_cases b <;> [exact ⟨1, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        exact ⟨.inr b', by simp [hb']⟩

end Papers.arxiv_2012_12646
