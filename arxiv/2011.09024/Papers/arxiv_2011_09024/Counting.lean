module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Conlon, Cosmin Pohoata, and Dmitriy Zakharov, "Random multilinear maps and the Erdős box
problem", arXiv:2011.09024 (v3), https://arxiv.org/abs/2011.09024. Original paper copyright (c)
2020 D. Conlon, C. Pohoata, and D. Zakharov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HypergraphRegularity.SparseEnumeration
public import Papers.arxiv_2011_09024.MainTheorem

/-!
# Optimal Enumeration of Box-Free Uniform Hypergraphs (`arXiv:2011.09024v3`)

Formalization of Corollary 2 (Section 1) of David Conlon, Cosmin Pohoata, and
Dmitriy Zakharov, *Random multilinear maps and the Erdős box problem*
(`pohoata2021_v3.tex`, `arXiv:2011.09024v3`):

1. **Exact maximum `d`-density of the box hypergraph `K^{(d)}_{2, …, 2}`**:
   - `two_le_card_boxHypergraph_edges`: `2 ≤ #(boxHypergraph d).edges` for `d ≥ 2`.
   - `maxUniformDensity_boxHypergraph`:
     `(boxHypergraph d).maxUniformDensity = (2 ^ d - 1) / d` for `d ≥ 2`.
2. **Optimal enumeration of `K^{(d)}_{2, …, 2}`-free `d`-uniform hypergraphs (Corollary 2)**:
   - `boxFreeHypergraphs`, `boxFreeHypergraphs_def`, `mem_boxFreeHypergraphs_iff`: the finite
     family `ℱ_n(K^{(d)}_{2, …, 2})` of all labeled `K^{(d)}_{2, …, 2}`-free `d`-uniform
     hypergraphs on `Fin n`.
   - `empty_mem_boxFreeHypergraphs`, `complete_notMem_boxFreeHypergraphs`: basic membership and
     non-membership witnesses.
   - `two_pow_singleTuranNumber_le_card_boxFreeHypergraphs`: the matching lower bound
     `2 ^ ex_d(n, K^{(d)}_{2, …, 2}) ≤ |ℱ_n(K^{(d)}_{2, …, 2})|`.
   - `exists_frequently_card_boxFreeHypergraphs_le` and `exists_seq_card_boxFreeHypergraphs_le`:
     combining `maxUniformDensity_boxHypergraph`, `exists_le_singleTuranNumber_boxHypergraph_ceil`,
     `deletion_exponent_lt_ceil_exponent`, and Ferber–McKinley–Samotij Theorem 9
     (`exists_frequently_card_freeHypergraphs_le_two_pow_singleTuranNumber`) gives a constant
     `C > 0` depending only on `d` and a strictly increasing infinite sequence of positive integers
     `n` such that `|ℱ_n(K^{(d)}_{2, …, 2})| ≤ 2 ^ (C * ex_d(n, K^{(d)}_{2, …, 2}))`.
3. **Concrete `d = 2, 3` evaluations and finite non-vacuity checks**:
   - `maxUniformDensity_boxHypergraph_two`: `(boxHypergraph 2).maxUniformDensity = 3 / 2`.
   - `maxUniformDensity_boxHypergraph_three`: `(boxHypergraph 3).maxUniformDensity = 7 / 3`.
   - `one_le_card_boxFreeHypergraphs_two_four`: `1 ≤ #(boxFreeHypergraphs 2 4)`.

## Main declarations

- `Papers.arxiv_2011_09024.two_le_card_boxHypergraph_edges`,
  `maxUniformDensity_boxHypergraph`
- `Papers.arxiv_2011_09024.boxFreeHypergraphs`, `boxFreeHypergraphs_def`,
  `mem_boxFreeHypergraphs_iff`, `empty_mem_boxFreeHypergraphs`,
  `complete_notMem_boxFreeHypergraphs`, `two_pow_singleTuranNumber_le_card_boxFreeHypergraphs`,
  `exists_frequently_card_boxFreeHypergraphs_le`, `exists_seq_card_boxFreeHypergraphs_le`
- `Papers.arxiv_2011_09024.maxUniformDensity_boxHypergraph_two`,
  `maxUniformDensity_boxHypergraph_three`, `one_le_card_boxFreeHypergraphs_two_four`

## Source correspondence

- `pohoata2021_v3.tex` (`arXiv:2011.09024v3`):
  - Section 1 (`lines 197–202`, Corollary 2): `two_le_card_boxHypergraph_edges`,
    `maxUniformDensity_boxHypergraph`, `boxFreeHypergraphs`, `mem_boxFreeHypergraphs_iff`,
    `two_pow_singleTuranNumber_le_card_boxFreeHypergraphs`,
    `exists_frequently_card_boxFreeHypergraphs_le`, `exists_seq_card_boxFreeHypergraphs_le`,
    `maxUniformDensity_boxHypergraph_two`, `maxUniformDensity_boxHypergraph_three`,
    `one_le_card_boxFreeHypergraphs_two_four`.
-/

public section

open Finset Filter

namespace Papers.arxiv_2011_09024

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Exact Maximum `d`-Density of `K^{(d)}_{2, …, 2}` -/

section MaxUniformDensity

/-- For every `d ≥ 2`, the box hypergraph `K^{(d)}_{2, …, 2}` has at least `2` hyperedges. -/
theorem two_le_card_boxHypergraph_edges {d : ℕ} (hd : 2 ≤ d) :
    2 ≤ #(boxHypergraph d).edges := by
  rw [card_boxHypergraph_edges]
  calc 2 ≤ 2 ^ 2 := by decide
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd

private lemma mul_two_pow_sub_one_le {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (2 ^ k - 1) * d ≤ (2 ^ d - 1) * k := by
  induction hkd with
  | refl => exact le_rfl
  | @step m hkm ih =>
    have hpow_le : 2 ^ k - 1 ≤ 2 ^ m - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hkm) 1
    have hpow_succ : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    have hmul_le : 2 ^ k - 1 ≤ (2 ^ m - 1) * k :=
      hpow_le.trans (Nat.le_mul_of_pos_right _ (by omega))
    calc (2 ^ k - 1) * (m + 1)
        = (2 ^ k - 1) * m + (2 ^ k - 1) := by ring
      _ ≤ (2 ^ m - 1) * k + (2 ^ m - 1) * k := Nat.add_le_add ih hmul_le
      _ ≤ (2 * (2 ^ m - 1) + 1) * k := by
          have : (2 * (2 ^ m - 1) + 1) * k = (2 ^ m - 1) * k + (2 ^ m - 1) * k + k := by ring
          omega
      _ = (2 ^ (m + 1) - 1) * k := by rw [hpow_succ]

private lemma biUnion_boxHypergraph_edges (d : ℕ) :
    (boxHypergraph d).edges.biUnion id = Finset.univ := by
  ext ⟨i, b⟩
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  let g : Fin d → Fin 2 := fun j ↦ if j = i then b else 0
  refine ⟨Finset.univ.image fun j : Fin d ↦ (⟨j, g j⟩ : Σ _ : Fin d, Fin 2), ?_, ?_⟩
  · rw [boxHypergraph_def, mem_completeMultipartite_edges_iff]
    exact ⟨g, rfl⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [g]⟩

/-- Exact maximum `d`-density of the box hypergraph `K^{(d)}_{2, …, 2}`: for every `d ≥ 2`,
`m_d(K^{(d)}_{2, …, 2}) = (2 ^ d - 1) / d`. -/
theorem maxUniformDensity_boxHypergraph {d : ℕ} (hd : 2 ≤ d) :
    (boxHypergraph d).maxUniformDensity = ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) := by
  refine le_antisymm (maxUniformDensity_le (by positivity) fun S hS hS2 ↦ ?_) ?_
  · let U : Finset (Σ _ : Fin d, Fin 2) := S.biUnion id
    let part : Fin d → Finset (Fin 2) := fun i ↦
      Finset.univ.filter fun b : Fin 2 ↦ (⟨i, b⟩ : Σ _ : Fin d, Fin 2) ∈ U
    have hU_eq : U = Finset.univ.sigma part := by
      ext ⟨i, b⟩
      simp [part]
    have hpart_le : ∀ i : Fin d, #(part i) ≤ 2 := fun i ↦ by
      simpa [Fintype.card_fin] using Finset.card_le_univ (part i)
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hpart_pos : ∀ i : Fin d, 1 ≤ #(part i) := fun i ↦ by
      rcases (mem_completeMultipartite_edges_iff _).mp (boxHypergraph_def d ▸ hS he₀) with
        ⟨g, rfl⟩
      refine Finset.card_pos.mpr ⟨g i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨_, he₀, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let K : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ #(part i) = 2
    have hU_card : #U = d + #K := by
      rw [hU_eq, Finset.card_sigma]
      have hterm : ∀ i : Fin d, #(part i) = 1 + if i ∈ K then 1 else 0 := fun i ↦ by
        have h1 := hpart_pos i
        have h2 := hpart_le i
        by_cases hi : i ∈ K
        · have hcard : #(part i) = 2 := (Finset.mem_filter.mp hi).2
          simp [hi, hcard]
        · have hne : #(part i) ≠ 2 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          simp only [hi, ↓reduceIte, add_zero]
          omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Nat.cast_id]
    have hS_le_pow : #S ≤ 2 ^ #K := by
      let toEdge : (Fin d → Fin 2) → Finset (Σ _ : Fin d, Fin 2) := fun g ↦
        Finset.univ.image fun i : Fin d ↦ (⟨i, g i⟩ : Σ _ : Fin d, Fin 2)
      have hsub : S ⊆ (Fintype.piFinset part).image toEdge := fun e he ↦ by
        rcases (mem_completeMultipartite_edges_iff _).mp (boxHypergraph_def d ▸ hS he) with
          ⟨g, rfl⟩
        refine Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨_, he, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
      have hprod : ∏ i : Fin d, #(part i) = 2 ^ #K := by
        have hterm : ∀ i : Fin d, #(part i) = if i ∈ K then 2 else 1 := fun i ↦ by
          have h1 := hpart_pos i
          have h2 := hpart_le i
          by_cases hi : i ∈ K
          · simp [hi, (Finset.mem_filter.mp hi).2]
          · have hne : #(part i) ≠ 2 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            simp only [hi, ↓reduceIte]
            omega
        simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
      calc #S ≤ #((Fintype.piFinset part).image toEdge) := Finset.card_le_card hsub
        _ ≤ #(Fintype.piFinset part) := Finset.card_image_le
        _ = ∏ i : Fin d, #(part i) := Fintype.card_piFinset part
        _ = 2 ^ #K := hprod
    have hk_pos : 1 ≤ #K := by
      by_contra hlt
      have hk0 : #K = 0 := by omega
      rw [hk0, pow_zero] at hS_le_pow
      omega
    have hk_le : #K ≤ d := by simpa [Fintype.card_fin] using Finset.card_le_univ K
    have hU_sub : #(S.biUnion id) - d = #K := by
      change #U - d = #K
      omega
    have hk_real : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hk_pos
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hU_sub]
    calc ((#S - 1 : ℕ) : ℝ) / (#K : ℝ)
        ≤ ((2 ^ #K - 1 : ℕ) : ℝ) / (#K : ℝ) :=
          div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (Nat.sub_le_sub_right hS_le_pow 1)) hk_real.le
      _ ≤ ((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ hk_real hd_real]
          exact_mod_cast mul_two_pow_sub_one_le hk_pos hk_le
  · have hdiv := div_le_maxUniformDensity (F := boxHypergraph d) Subset.rfl
      (two_le_card_boxHypergraph_edges hd)
    have hbi_all : #((boxHypergraph d).edges.biUnion id) = 2 * d := by
      rw [biUnion_boxHypergraph_edges, Finset.card_univ, Fintype.card_sigma]
      simp [mul_comm]
    rw [card_boxHypergraph_edges, hbi_all, show 2 * d - d = d by omega] at hdiv
    exact hdiv

end MaxUniformDensity

/-! ### 2. Optimal Enumeration of `K^{(d)}_{2, …, 2}`-Free Hypergraphs (Corollary 2) -/

section BoxFreeEnumeration

/-- The finite set `ℱ_n(K^{(d)}_{2, …, 2})` of all labeled `K^{(d)}_{2, …, 2}`-free `d`-uniform
hypergraphs on `Fin n`. -/
noncomputable def boxFreeHypergraphs (d n : ℕ) : Finset (UniformHypergraph d (Fin n)) :=
  freeHypergraphs d (singletonFamily (boxHypergraph d)) n

/-- Definitional unfolding of `boxFreeHypergraphs`. -/
theorem boxFreeHypergraphs_def (d n : ℕ) :
    boxFreeHypergraphs d n = freeHypergraphs d (singletonFamily (boxHypergraph d)) n := by rfl

/-- A `d`-uniform hypergraph `H` on `Fin n` belongs to `boxFreeHypergraphs d n` iff
`boxHypergraph d` does not embed into `H`. -/
@[simp, grind =]
theorem mem_boxFreeHypergraphs_iff {d n : ℕ} {H : UniformHypergraph d (Fin n)} :
    H ∈ boxFreeHypergraphs d n ↔ ¬ (boxHypergraph d).Embeds H := by
  rw [boxFreeHypergraphs_def, mem_freeHypergraphs_iff, isFree_singletonFamily_iff]

private lemma not_embeds_boxHypergraph_empty (d n : ℕ) :
    ¬ (boxHypergraph d).Embeds (empty d (Fin n)) := by
  rw [boxHypergraph_def, embeds_completeMultipartite_iff]
  rintro ⟨f, -, hf⟩
  simpa using hf fun _ ↦ 0

/-- The empty `d`-uniform hypergraph on `Fin n` belongs to `boxFreeHypergraphs d n`. -/
theorem empty_mem_boxFreeHypergraphs (d n : ℕ) :
    empty d (Fin n) ∈ boxFreeHypergraphs d n := by
  rw [mem_boxFreeHypergraphs_iff]
  exact not_embeds_boxHypergraph_empty d n

/-- The complete `d`-uniform hypergraph on `Fin (2 * d)` contains an embedded copy of
`K^{(d)}_{2, …, 2}` and therefore does not belong to `boxFreeHypergraphs d (2 * d)`. -/
theorem complete_notMem_boxFreeHypergraphs (d : ℕ) :
    complete d (Fin (2 * d)) ∉ boxFreeHypergraphs d (2 * d) := by
  rw [mem_boxFreeHypergraphs_iff, not_not, boxHypergraph_def, embeds_completeMultipartite_iff]
  let f : (Σ _ : Fin d, Fin 2) → Fin (2 * d) := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hval : 2 * i₁.val + b₁.val = 2 * i₂.val + b₂.val := congrArg Fin.val h
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hb : b₁ = b₂ := Fin.ext (by omega)
    subst hi; subst hb; rfl
  refine ⟨f, hf_inj, fun g ↦ ?_⟩
  rw [mem_edges_complete, Finset.card_image_of_injective _ fun i₁ i₂ h ↦ by
    have := hf_inj h; injection this, Finset.card_fin]

/-- Trivial lower bound on `boxFreeHypergraphs`: every extremal `K^{(d)}_{2, …, 2}`-free
`d`-uniform hypergraph on `Fin n` yields `2 ^ ex_d(n, K^{(d)}_{2, …, 2})` box-free subhypergraphs,
showing that the upper bound `2 ^ (C * ex_d(n, K^{(d)}_{2, …, 2}))` is optimal up to the constant
`C` in the exponent. -/
theorem two_pow_singleTuranNumber_le_card_boxFreeHypergraphs (d n : ℕ) :
    2 ^ singleTuranNumber (boxHypergraph d) n ≤ #(boxFreeHypergraphs d n) := by
  rw [boxFreeHypergraphs_def, singleTuranNumber_def]
  exact two_pow_turanNumber_le_card_freeHypergraphs
    (isFree_singletonFamily_iff.mpr (not_embeds_boxHypergraph_empty d n))

/-- Optimal counting of `K^{(d)}_{2, …, 2}`-free `d`-uniform hypergraphs (`Filter.Frequently`
form): for every `d ≥ 2`, there exists `C > 0` depending only on `d` such that for infinitely many
positive integers `n`,
`|ℱ_n(K^{(d)}_{2, …, 2})| ≤ 2 ^ (C * ex_d(n, K^{(d)}_{2, …, 2}))`. -/
theorem exists_frequently_card_boxFreeHypergraphs_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ (#(boxFreeHypergraphs d n) : ℝ) ≤
        (2 : ℝ) ^ (C * (singleTuranNumber (boxHypergraph d) n : ℝ)) := by
  obtain ⟨c₀, hc₀, N, hN⟩ := exists_le_singleTuranNumber_boxHypergraph_ceil hd
  let ε : ℝ :=
    ((d : ℝ) - (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹) -
      ((d : ℝ) - (d : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ))
  have hε : 0 < ε := sub_pos.mpr (deletion_exponent_lt_ceil_exponent hd)
  have hexp : (d : ℝ) - 1 / (boxHypergraph d).maxUniformDensity + ε =
      (d : ℝ) - (⌈((2 ^ d - 1 : ℕ) : ℝ) / (d : ℝ)⌉₊ : ℝ)⁻¹ := by
    rw [maxUniformDensity_boxHypergraph hd, one_div_div]
    dsimp only [ε]
    ring
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      c₀ * (n : ℝ) ^ ((d : ℝ) - 1 / (boxHypergraph d).maxUniformDensity + ε) ≤
        (singleTuranNumber (boxHypergraph d) n : ℝ) := by
    rw [hexp]
    exact Filter.eventually_atTop.mpr ⟨N, hN⟩
  obtain ⟨C, hC, hfreq⟩ :=
    exists_frequently_card_freeHypergraphs_le_two_pow_singleTuranNumber hd
      (boxHypergraph d) (two_le_card_boxHypergraph_edges hd) hε hc₀ hbound
  refine ⟨C, hC, Filter.frequently_atTop.mpr fun N₀ ↦ ?_⟩
  obtain ⟨n, hn, hle⟩ := Filter.frequently_atTop.mp hfreq (max N₀ 1)
  refine ⟨n, le_trans (le_max_left N₀ 1) hn, le_trans (le_max_right N₀ 1) hn, ?_⟩
  rw [boxFreeHypergraphs_def]
  exact hle

/-- Optimal counting of `K^{(d)}_{2, …, 2}`-free `d`-uniform hypergraphs (strictly increasing
sequence form): for every `d ≥ 2`, there exist `C > 0` depending only on `d` and a strictly
increasing infinite sequence `seq : ℕ → ℕ` of positive integers such that
`|ℱ_{seq k}(K^{(d)}_{2, …, 2})| ≤ 2 ^ (C * ex_d(seq k, K^{(d)}_{2, …, 2}))` for all `k`. -/
theorem exists_seq_card_boxFreeHypergraphs_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 1 ≤ seq k) ∧
      ∀ k, (#(boxFreeHypergraphs d (seq k)) : ℝ) ≤
        (2 : ℝ) ^ (C * (singleTuranNumber (boxHypergraph d) (seq k) : ℝ)) := by
  obtain ⟨C, hC, hfreq⟩ := exists_frequently_card_boxFreeHypergraphs_le hd
  have hstep := Filter.frequently_atTop.mp hfreq
  let seq : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hseq_spec : ∀ k : ℕ, 1 ≤ seq k ∧
      (#(boxFreeHypergraphs d (seq k)) : ℝ) ≤
        (2 : ℝ) ^ (C * (singleTuranNumber (boxHypergraph d) (seq k) : ℝ)) := fun k ↦ by
    cases k with
    | zero => exact (hstep 0).choose_spec.2
    | succ k => exact (hstep (seq k + 1)).choose_spec.2
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep (seq k + 1)).choose_spec.1
  exact ⟨C, hC, seq, hseq_mono, fun k ↦ (hseq_spec k).1, fun k ↦ (hseq_spec k).2⟩

end BoxFreeEnumeration

/-! ### 3. Concrete Evaluations and Finite Non-Vacuity Checks -/

section ConcreteChecks

/-- Exact maximum `2`-density of `K_{2, 2}`: `m_2(K_{2, 2}) = 3 / 2`. -/
theorem maxUniformDensity_boxHypergraph_two :
    (boxHypergraph 2).maxUniformDensity = 3 / 2 := by
  rw [maxUniformDensity_boxHypergraph le_rfl]
  norm_num

/-- Exact maximum `3`-density of `K^{(3)}_{2, 2, 2}`: `m_3(K^{(3)}_{2, 2, 2}) = 7 / 3`. -/
theorem maxUniformDensity_boxHypergraph_three :
    (boxHypergraph 3).maxUniformDensity = 7 / 3 := by
  rw [maxUniformDensity_boxHypergraph (by decide)]
  norm_num

/-- Concrete finite non-vacuity check: `boxFreeHypergraphs 2 4` is nonempty (it contains the empty
`2`-uniform hypergraph on `Fin 4`). -/
theorem one_le_card_boxFreeHypergraphs_two_four :
    1 ≤ #(boxFreeHypergraphs 2 4) :=
  Finset.card_pos.mpr ⟨empty 2 (Fin 4), empty_mem_boxFreeHypergraphs 2 4⟩

end ConcreteChecks

end Papers.arxiv_2011_09024
