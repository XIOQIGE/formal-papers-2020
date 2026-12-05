module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03155.Basic
public import Papers.arxiv_2012_03155.GeneralizedPetersen
public import Papers.arxiv_2012_03155.LowerBounds
public import Papers.arxiv_2012_03155.UpperBound
public import Papers.arxiv_2012_03155.WagnerK33

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combined Corollaries and Exact Values

This module combines the lower bounds (`LowerBounds`), general upper bound (`UpperBound`),
Generalized Petersen constructions (`GeneralizedPetersen`), and Wagner $K_{3,3}$ lower bound
(`WagnerK33`) to establish the remaining remarks and combined results from `main.tex`:

- `minorSat_k33_upper` and `minorSat_k33_asymptotic` (`main.tex:33, 71`):
  $\mathrm{sat}(n, \mathcal{M}(K_{3,3})) = \frac{9}{4} n + O(1)$, matching Theorem 2.2;
- `minorSat_16_k6_eq`, `minorSat_26_k7_eq`, `minorSat_38_k8_eq` (`main.tex:183`):
  $\mathrm{sat}(16, \mathcal{M}(K^6)) = 24$, $\mathrm{sat}(26, \mathcal{M}(K^7)) = 39$,
  $\mathrm{sat}(38, \mathcal{M}(K^8)) = 57$;
- `triangleFree_necessary_k6`, `triangleFree_necessary_k7`, `triangleFree_necessary_k8`
  (`main.tex:49`): the triangle-free hypothesis in Theorem 2.1 Part 2 is necessary for
  $5 \le \delta(H) \le 7$;
- `minorSat_not_monotone_of_subgraph` (`main.tex:28`): minor saturation is not monotone under
  taking subgraphs ($K_{3,3} \subseteq K^6$ yet $\mathrm{sat}(16, \mathcal{M}(K^6)) <
  \mathrm{sat}(16, \mathcal{M}(K_{3,3}))$).
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

/-! ### 1. Exact Asymptotic Constant for $K_{3,3}$ (`main.tex:33, 71`) -/

private lemma connected_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  refine Connected.mk fun u v ↦ ?_
  rcases u with a | a <;> rcases v with b | b
  · have h1 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl a) (Sum.inr 0) :=
      Or.inl ⟨rfl, rfl⟩
    have h2 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 0) (Sum.inl b) :=
      Or.inr ⟨rfl, rfl⟩
    exact h1.reachable.trans h2.reachable
  · exact (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl a) (Sum.inr b) from
      Or.inl ⟨rfl, rfl⟩).reachable
  · exact (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr a) (Sum.inl b) from
      Or.inr ⟨rfl, rfl⟩).reachable
  · have h1 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr a) (Sum.inl 0) :=
      Or.inr ⟨rfl, rfl⟩
    have h2 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr b) :=
      Or.inl ⟨rfl, rfl⟩
    exact h1.reachable.trans h2.reachable

private lemma degree_k33 [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj]
    (v : Fin 3 ⊕ Fin 3) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases v with a | a
  · have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl a) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      rcases x with b | b <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hset : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr a) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rcases x with b | b <;> simp [SimpleGraph.mem_neighborFinset]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma minDegree_k33 [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).minDegree = 3 := by
  refine le_antisymm ?_ ?_
  · exact le_trans ((completeBipartiteGraph (Fin 3) (Fin 3)).minDegree_le_degree (Sum.inl 0))
      (le_of_eq (degree_k33 (Sum.inl 0)))
  · obtain ⟨v, hv⟩ := (completeBipartiteGraph (Fin 3) (Fin 3)).exists_minimal_degree_vertex
    rw [hv, degree_k33 v]

/-- Upper bound $\mathrm{sat}(n, \mathcal{M}(K_{3,3})) \le \frac{9}{4} n + O(1)$ obtained by
specializing Theorem 2.2 (`main.tex:71`). -/
theorem minorSat_k33_upper :
    ∃ C : ℝ, ∀ n : ℕ,
      (minorSat n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤ (9 / 4 : ℝ) * n + C := by
  classical
  obtain ⟨C, hC⟩ := theorem_2_2 connected_k33 (by rw [minDegree_k33])
  refine ⟨C, fun n ↦ ?_⟩
  have hn := hC n
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  rw [minDegree_k33, hcard] at hn
  norm_num [Nat.choose] at hn
  linarith

/-- **Asymptotic saturation number for $K_{3,3}$** (`main.tex:33, 71`):
$\mathrm{sat}(n, \mathcal{M}(K_{3,3})) = \frac{9}{4} n + O(1)$. -/
theorem minorSat_k33_asymptotic :
    ∃ C : ℝ, ∀ n : ℕ,
      |(minorSat n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) - (9 / 4 : ℝ) * n| ≤ C := by
  obtain ⟨C, hC⟩ := minorSat_k33_upper
  refine ⟨max C (15 / 4), fun n ↦ ?_⟩
  have hup := hC n
  have hlo : (9 : ℝ) * (n : ℝ) ≤
      4 * (minorSat n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) + 15 := by
    exact_mod_cast minorSat_k33_lower n
  rw [abs_le]
  constructor
  · linarith [le_max_right C (15 / 4 : ℝ)]
  · linarith [le_max_left C (15 / 4 : ℝ)]

/-! ### 2. Exact Small-`n` Saturation Numbers for $K^6, K^7, K^8$ (`main.tex:183`) -/

private lemma completeGraph_degree_fin {r : ℕ} (w : Fin r) :
    (completeGraph (Fin r)).degree w = r - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (completeGraph (Fin r)).neighborFinset w = Finset.univ.erase w := by
    ext x
    simp [ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]

/-- Exact value $\mathrm{sat}(16, \mathcal{M}(K^6)) = 24$ (`main.tex:183`). -/
theorem minorSat_16_k6_eq : minorSat 16 (completeGraph (Fin 6)) = 24 := by
  have hle := minorSat_16_k6_le
  have hge := theorem_2_1_part1_ge_six (H := completeGraph (Fin 6))
    (fun w ↦ by rw [completeGraph_degree_fin]; omega) (show 6 ≤ 16 by omega)
  omega

/-- Exact value $\mathrm{sat}(26, \mathcal{M}(K^7)) = 39$ (`main.tex:183`). -/
theorem minorSat_26_k7_eq : minorSat 26 (completeGraph (Fin 7)) = 39 := by
  have hle := minorSat_26_k7_le
  have hge := theorem_2_1_part1_ge_six (H := completeGraph (Fin 7))
    (fun w ↦ by rw [completeGraph_degree_fin]; omega) (show 6 ≤ 26 by omega)
  omega

/-- Exact value $\mathrm{sat}(38, \mathcal{M}(K^8)) = 57$ (`main.tex:183`). -/
theorem minorSat_38_k8_eq : minorSat 38 (completeGraph (Fin 8)) = 57 := by
  have hle := minorSat_38_k8_le
  have hge := theorem_2_1_part1_ge_six (H := completeGraph (Fin 8))
    (fun w ↦ by rw [completeGraph_degree_fin]; omega) (show 6 ≤ 38 by omega)
  omega

/-! ### 3. Necessity of the Triangle-Free Hypothesis (`main.tex:49`) -/

private lemma exists_eventually_lt_two_mul {r : ℕ} {α : ℝ} (hα : α < 2)
    (hbound : ∃ C : ℝ, ∀ n : ℕ, (minorSat n (completeGraph (Fin r)) : ℝ) ≤ α * n + C) :
    ∃ N : ℕ, ∀ n ≥ N, minorSat n (completeGraph (Fin r)) < 2 * n := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (2 - α))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpos : (0 : ℝ) < 2 - α := by linarith
  have hCN : C < (2 - α) * (N : ℝ) := (div_lt_iff₀' hpos).mp hN
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hCn : C < (2 - α) * (n : ℝ) := lt_of_lt_of_le hCN (mul_le_mul_of_nonneg_left hNn hpos.le)
  have hlt : (minorSat n (completeGraph (Fin r)) : ℝ) < (2 * n : ℝ) := by linarith [hC n]
  exact_mod_cast hlt

/-- Necessity of the triangle-free hypothesis in Theorem 2.1 Part 2 for $\delta(H) = 5$
(`main.tex:49`): $K^6$ has minimum degree `5 ≥ 4`, yet $\mathrm{sat}(n, \mathcal{M}(K^6)) < 2n$
for all sufficiently large `n` (and in particular at `n = 16`). -/
theorem triangleFree_necessary_k6 :
    (∀ w : Fin 6, 5 ≤ (completeGraph (Fin 6)).degree w) ∧
      ∃ N : ℕ, ∀ n ≥ N, minorSat n (completeGraph (Fin 6)) < 2 * n :=
  ⟨fun w ↦ by rw [completeGraph_degree_fin],
    exists_eventually_lt_two_mul (by norm_num) theorem_2_4_k6⟩

/-- Necessity of the triangle-free hypothesis in Theorem 2.1 Part 2 for $\delta(H) = 6$
(`main.tex:49`): $K^7$ has minimum degree `6 ≥ 4`, yet $\mathrm{sat}(n, \mathcal{M}(K^7)) < 2n$
for all sufficiently large `n` (and in particular at `n = 26`). -/
theorem triangleFree_necessary_k7 :
    (∀ w : Fin 7, 6 ≤ (completeGraph (Fin 7)).degree w) ∧
      ∃ N : ℕ, ∀ n ≥ N, minorSat n (completeGraph (Fin 7)) < 2 * n :=
  ⟨fun w ↦ by rw [completeGraph_degree_fin],
    exists_eventually_lt_two_mul (by norm_num) theorem_2_4_k7⟩

/-- Necessity of the triangle-free hypothesis in Theorem 2.1 Part 2 for $\delta(H) = 7$
(`main.tex:49`): $K^8$ has minimum degree `7 ≥ 4`, yet $\mathrm{sat}(n, \mathcal{M}(K^8)) < 2n$
for all sufficiently large `n` (and in particular at `n = 38`). -/
theorem triangleFree_necessary_k8 :
    (∀ w : Fin 8, 7 ≤ (completeGraph (Fin 8)).degree w) ∧
      ∃ N : ℕ, ∀ n ≥ N, minorSat n (completeGraph (Fin 8)) < 2 * n :=
  ⟨fun w ↦ by rw [completeGraph_degree_fin],
    exists_eventually_lt_two_mul (by norm_num) theorem_2_4_k8⟩

/-! ### 4. Non-Monotonicity Under Subgraphs (`main.tex:28`) -/

/-- Minor saturation is not monotone under subgraphs (`main.tex:28`): $K_{3,3} \le K^6$ on the
same 6-vertex set, yet $\mathrm{sat}(16, \mathcal{M}(K^6)) = 24 < 33 \le
\mathrm{sat}(16, \mathcal{M}(K_{3,3}))$. -/
theorem minorSat_not_monotone_of_subgraph :
    ∃ (H' H : SimpleGraph (Fin 3 ⊕ Fin 3)),
      H' ≤ H ∧ minorSat 16 H < minorSat 16 H' := by
  refine ⟨completeBipartiteGraph (Fin 3) (Fin 3), ⊤, le_top, ?_⟩
  have e : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)) ≃g completeGraph (Fin 6) :=
    { toEquiv := (Fintype.equivFin (Fin 3 ⊕ Fin 3)).trans (finCongr (by decide))
      map_rel_iff' := by
        intro a b
        simp [SimpleGraph.top_adj] }
  have htop : minorSat 16 (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)) = 24 := by
    rw [minorSat_congr e, minorSat_16_k6_eq]
  have hk33 := minorSat_k33_lower 16
  omega

end

end Papers.arxiv_2012_03155
