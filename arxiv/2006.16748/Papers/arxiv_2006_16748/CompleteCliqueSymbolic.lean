module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Symbolic powers in weighted oriented graphs", arXiv:2006.16748v1,
   https://arxiv.org/abs/2006.16748. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2006_16748.UndirectedGraphSymbolic

/-!
# Undirected Symbolic Power Decompositions for Complete Graphs and Odd-Cycle Clique Sums

This module proves under standard Lean axioms the symbolic power decompositions of undirected edge
ideals invoked in Section 3 of `main.tex` (`arXiv:2006.16748v1`) for
complete graphs $K_n$ and 1-clique sums of two odd cycles of equal length.

## Main declarations

- `symbolicPower_edgeIdeal_complete_eq_iSup`: decomposition of $I(K_n)^{(s)}$ ($2 \le n \le s$).
- `IsOddCycleCliqueSum`, `symbolicPower_edgeIdeal_eq_pow_of_oddCycleCliqueSum_le`,
  `symbolicPower_edgeIdeal_succ_of_oddCycleCliqueSum`, and
  `symbolicPower_edgeIdeal_eq_iSup_of_oddCycleCliqueSum`: symbolic powers on 1-clique sums.

## Source correspondence

Section 3 of `main.tex` (`arXiv:2006.16748v1`): `\label{com-sym}`
(line 439) and `\label{clique-sym}` (lines 570–574).
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

open SimpleGraph MvPolynomial

section CompleteGraph

private lemma monomial_mem_symbolicPower_complete_iff {V K : Type*} [Field K] [Fintype V]
    [DecidableEq V] (hne : Nonempty V) (s : ℕ) (a : V →₀ ℕ) :
    monomial a (1 : K) ∈ symbolicPower ((⊤ : SimpleGraph V).edgeIdeal K) s ↔
      ∀ v : V, s ≤ ∑ u ∈ Finset.univ.erase v, a u := by
  rw [monomial_mem_symbolicPower_edgeIdeal_iff_finset]
  refine ⟨fun h v ↦ h (Finset.univ.erase v) fun x y hxy ↦ ?_, fun h C hC ↦ ?_⟩
  · by_cases hxv : x = v
    · subst hxv
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩))
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩))
  · by_cases hC_univ : C = Finset.univ
    · obtain ⟨v₀⟩ := hne
      exact (h v₀).trans (hC_univ ▸ Finset.sum_le_sum_of_subset (Finset.erase_subset v₀ _))
    · obtain ⟨v, _, hv_notC⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card ((Finset.card_lt_iff_ne_univ C).mpr hC_univ)
      exact (h v).trans (Finset.sum_le_sum_of_subset fun u hu ↦
        (hC ((Finset.mem_erase.mp hu).1 : (⊤ : SimpleGraph V).Adj u v)).resolve_right hv_notC)

private lemma complete_monomial_mem_exists_prod {V K : Type*} [Field K] [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) : ∀ (s : ℕ), 1 ≤ s → ∀ (a : V →₀ ℕ),
      monomial a (1 : K) ∈ symbolicPower ((⊤ : SimpleGraph V).edgeIdeal K) s →
      ∃ r : Fin (n - 1) → ℕ, (∑ j : Fin (n - 1), (j.val + 1) * r j = s) ∧ monomial a (1 : K) ∈
        ∏ j : Fin (n - 1), (symbolicPower ((⊤ : SimpleGraph V).edgeIdeal K) (j.val + 1)) ^ r j := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let I := (⊤ : SimpleGraph V).edgeIdeal K
  intro s; induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs_pos a ha; by_cases hs_lt : s < n
    · let j₀ : Fin (n - 1) := ⟨s - 1, by omega⟩
      let r : Fin (n - 1) → ℕ := fun j ↦ if j = j₀ then 1 else 0; refine ⟨r, ?_, ?_⟩
      · rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [r, hj])
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀)))]
        simp only [r, ↓reduceIte, mul_one, j₀]; omega
      · rw [Finset.prod_eq_single j₀ (fun _ _ hj ↦ by simp [r, hj, Ideal.one_eq_top])
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀)))]
        simpa [r, show j₀.val + 1 = s by dsimp [j₀]; omega] using ha
    · have ha_cov := (monomial_mem_symbolicPower_complete_iff hne s a).mp ha
      let T := a.support; have hT_card_le : T.card ≤ n := hcard ▸ Finset.card_le_univ T
      have hT_card_ge : 2 ≤ T.card := by
        obtain ⟨v₀⟩ := hne
        obtain ⟨u, _, hau⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by have := ha_cov v₀; omega : ∑ u ∈ Finset.univ.erase v₀, a u ≠ 0)
        obtain ⟨w, hw_er, haw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by have := ha_cov u; omega : ∑ w ∈ Finset.univ.erase u, a w ≠ 0)
        exact Finset.one_lt_card.mpr ⟨u, Finsupp.mem_support_iff.mpr hau, w,
          Finsupp.mem_support_iff.mpr haw, (Finset.mem_erase.mp hw_er).1.symm⟩
      let d := T.card - 1; let j₀ : Fin (n - 1) := ⟨d - 1, by omega⟩
      have hj₀_val : j₀.val + 1 = d := by dsimp only [j₀]; omega
      let e_T : V →₀ ℕ := ∑ u ∈ T, Finsupp.single u 1
      have he_T_apply (v : V) : e_T v = if v ∈ T then 1 else 0 := by
        change (∑ u ∈ T, Finsupp.single u (1 : ℕ)) v = _; rw [Finset.sum_apply']; split_ifs with hv
        · rw [Finset.sum_eq_single v (fun _ _ huv ↦ Finsupp.single_eq_of_ne huv.symm)
            (fun hnot ↦ False.elim (hnot hv))]; simp
        · exact Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne fun hvu ↦ hv (hvu ▸ hu)
      have he_T_le : e_T ≤ a := fun v ↦ by
        rw [he_T_apply]; split_ifs with hv
        · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
        · exact Nat.zero_le _
      have he_T_erase_sum (v : V) :
          ∑ u ∈ Finset.univ.erase v, e_T u = if v ∈ T then d else d + 1 := by
        simp_rw [he_T_apply]; rw [← Finset.card_filter]
        have hfilt : (Finset.univ.erase v).filter (· ∈ T) = T.erase v := by ext u; simp [and_comm]
        rw [hfilt]; split_ifs with hv; · exact Finset.card_erase_of_mem hv
        rw [Finset.erase_eq_of_notMem hv]; omega
      have he_T_sym : monomial e_T (1 : K) ∈ symbolicPower I d := by
        rw [monomial_mem_symbolicPower_complete_iff hne]
        intro v; rw [he_T_erase_sum]; split_ifs <;> omega
      let b := a - e_T
      have hb_sym : monomial b (1 : K) ∈ symbolicPower I (s - d) := by
        rw [monomial_mem_symbolicPower_complete_iff hne]; intro v
        have hsum_sub : (∑ u ∈ Finset.univ.erase v, b u) + (∑ u ∈ Finset.univ.erase v, e_T u) =
            ∑ u ∈ Finset.univ.erase v, a u := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (he_T_le u)
        rw [he_T_erase_sum] at hsum_sub; by_cases hvT : v ∈ T
        · rw [ite_eq_left hvT] at hsum_sub; have := ha_cov v; omega
        · rw [ite_eq_right hvT] at hsum_sub
          have hav0 : a v = 0 := Finsupp.notMem_support_iff.mp hvT
          obtain ⟨w, hwT⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
          have haw_pos := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hwT)
          have htot_v := Finset.add_sum_erase Finset.univ a (Finset.mem_univ v)
          have htot_w := Finset.add_sum_erase Finset.univ a (Finset.mem_univ w)
          have := ha_cov w; omega
      obtain ⟨r', hr'_sum, hr'_mem⟩ := ih (s - d) (by omega) (by omega) b hb_sym
      let r : Fin (n - 1) → ℕ := fun j ↦ r' j + if j = j₀ then 1 else 0; refine ⟨r, ?_, ?_⟩
      · simp_rw [r, mul_add, Finset.sum_add_distrib]
        rw [hr'_sum, Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [hj])
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀)))]
        simp only [↓reduceIte, mul_one, hj₀_val]; omega
      · have hprod_eq : (∏ j : Fin (n - 1), (symbolicPower I (j.val + 1)) ^ r j) =
            (∏ j : Fin (n - 1), (symbolicPower I (j.val + 1)) ^ r' j) * symbolicPower I d := by
          have hfac (j : Fin (n - 1)) : (symbolicPower I (j.val + 1)) ^ r j =
              (symbolicPower I (j.val + 1)) ^ r' j * (if j = j₀ then symbolicPower I d else 1) := by
            dsimp only [r]; split_ifs with hj; · subst hj; rw [pow_succ, hj₀_val]
            rw [add_zero, mul_one]
          simp_rw [hfac, Finset.prod_mul_distrib]; congr 1
          rw [Finset.prod_eq_single j₀ (fun _ _ hj ↦ by simp [hj])
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ j₀)))]; simp
        have ha_eq : monomial a (1 : K) = monomial b (1 : K) * monomial e_T (1 : K) := by
          rw [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le he_T_le]
        rw [hprod_eq, ha_eq]; exact Ideal.mul_mem_mul hr'_mem he_T_sym

/-- **Symbolic power decomposition for complete graphs.** Over a field `K` and a finite vertex set
`V` of cardinality `n ≥ 2`, for every `s ≥ n`,
$I(K_n)^{(s)} = \sum_{\sum_{j=1}^{n-1} j r_j = s} \prod_{j=1}^{n-1} (I(K_n)^{(j)})^{r_j}$. -/
theorem symbolicPower_edgeIdeal_complete_eq_iSup {V K : Type*} [Field K] [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) {s : ℕ} (hs : n ≤ s) :
    symbolicPower ((⊤ : SimpleGraph V).edgeIdeal K) s =
      ⨆ r ∈ {r : Fin (n - 1) → ℕ | ∑ j : Fin (n - 1), (j.val + 1) * r j = s},
        ∏ j : Fin (n - 1), (symbolicPower ((⊤ : SimpleGraph V).edgeIdeal K) (j.val + 1)) ^ r j := by
  let I := (⊤ : SimpleGraph V).edgeIdeal K
  have hmon := isMonomialIdeal_symbolicPower
    (isMonomialIdeal_edgeIdeal (R := K) (⊤ : SimpleGraph V)) s
  refine le_antisymm ?_ (iSup₂_le fun r hr ↦ ?_)
  · rw [← hmon.monomialUpperSet_subset_iff]
    intro a ha; rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at ha ⊢
    obtain ⟨r, hr_sum, hr_mem⟩ := complete_monomial_mem_exists_prod hcard hn s (by omega) a ha
    exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr_sum hr_mem)
  · have hr_sum : ∑ j : Fin (n - 1), (j.val + 1) * r j = s := hr
    have hS : ∀ S : Finset (Fin (n - 1)), (∏ j ∈ S, (symbolicPower I (j.val + 1)) ^ r j) ≤
        ∏ j ∈ S, symbolicPower I ((j.val + 1) * r j) := fun S ↦ by
      induction S using Finset.cons_induction with
      | empty => exact le_rfl
      | cons j T _ ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact Ideal.mul_mono (symbolicPower_pow_le I (j.val + 1) (r j)) ih
    exact (hS Finset.univ).trans ((finset_prod_symbolicPower_le I Finset.univ _).trans_eq
      (congrArg (symbolicPower I) hr_sum))

end CompleteGraph

section OddCycleCliqueSum

/-- A simple graph `G` on `V` is the 1-clique sum of two odd cycles `c₁, c₂ : Fin (2 * n + 1) ↪ V`
(`1 ≤ n`) meeting only at `c₁ 0 = c₂ 0`, covering `V`, with edges given by `c₁` and `c₂`. -/
def IsOddCycleCliqueSum {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (c₁ c₂ : Fin (2 * n + 1) ↪ V) : Prop :=
  1 ≤ n ∧ c₁ 0 = c₂ 0 ∧ (∀ i j : Fin (2 * n + 1), c₁ i = c₂ j → i = 0 ∧ j = 0) ∧
    Set.range c₁ ∪ Set.range c₂ = Set.univ ∧ ∀ u v : V, G.Adj u v ↔
      (∃ i j, (cycleGraph (2 * n + 1)).Adj i j ∧ c₁ i = u ∧ c₁ j = v) ∨
      (∃ i j, (cycleGraph (2 * n + 1)).Adj i j ∧ c₂ i = u ∧ c₂ j = v)

/-- Definitional unfolding of `IsOddCycleCliqueSum`. -/
lemma isOddCycleCliqueSum_def {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (c₁ c₂ : Fin (2 * n + 1) ↪ V) : IsOddCycleCliqueSum G n c₁ c₂ =
      (1 ≤ n ∧ c₁ 0 = c₂ 0 ∧ (∀ i j : Fin (2 * n + 1), c₁ i = c₂ j → i = 0 ∧ j = 0) ∧
        Set.range c₁ ∪ Set.range c₂ = Set.univ ∧ ∀ u v : V, G.Adj u v ↔
          (∃ i j, (cycleGraph (2 * n + 1)).Adj i j ∧ c₁ i = u ∧ c₁ j = v) ∨
          (∃ i j, (cycleGraph (2 * n + 1)).Adj i j ∧ c₂ i = u ∧ c₂ j = v)) := rfl

/-- Characterization of `IsOddCycleCliqueSum`. -/
@[simp, grind =]
theorem isOddCycleCliqueSum_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {c₁ c₂ : Fin (2 * n + 1) ↪ V} : IsOddCycleCliqueSum G n c₁ c₂ ↔
      1 ≤ n ∧ c₁ 0 = c₂ 0 ∧ (∀ i j : Fin (2 * n + 1), c₁ i = c₂ j → i = 0 ∧ j = 0) ∧
        Set.range c₁ ∪ Set.range c₂ = Set.univ ∧ ∀ u v : V, G.Adj u v ↔
          (∃ i j, (cycleGraph (2 * n + 1)).Adj i j ∧ c₁ i = u ∧ c₁ j = v) ∨
          (∃ i j, (cycleGraph (2 * n + 1)).Adj i j ∧ c₂ i = u ∧ c₂ j = v) := Iff.rfl

private lemma oddCycleCliqueSum_monomial_mem_exists {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V}
    (hG : IsOddCycleCliqueSum G n c₁ c₂) (s : ℕ) (a : V →₀ ℕ)
    (ha : monomial a (1 : K) ∈ symbolicPower (G.edgeIdeal K) s) :
    ∃ pq : ℕ × ℕ, pq.1 + pq.2 ≤ s / (n + 1) ∧ monomial a (1 : K) ∈
      (G.edgeIdeal K) ^ (s - (pq.1 + pq.2) * (n + 1)) *
        (Ideal.span {∏ i : Fin (2 * n + 1), (X (c₁ i) : MvPolynomial V K)}) ^ pq.1 *
        (Ideal.span {∏ i : Fin (2 * n + 1), (X (c₂ i) : MvPolynomial V K)}) ^ pq.2 := by
  classical
  cases nonempty_fintype V; obtain ⟨hn, hc0, hmeet, hcov_univ, hadj_iff⟩ := hG
  let G₀ := cycleGraph (2 * n + 1)
  have hc₁_adj (i j : Fin (2 * n + 1)) (hij : G₀.Adj i j) : G.Adj (c₁ i) (c₁ j) :=
    (hadj_iff _ _).mpr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
  have hc₂_adj (i j : Fin (2 * n + 1)) (hij : G₀.Adj i j) : G.Adj (c₂ i) (c₂ j) :=
    (hadj_iff _ _).mpr (Or.inr ⟨i, j, hij, rfl, rfl⟩)
  let Cov₀ : Finset (Finset (Fin (2 * n + 1))) :=
    Finset.univ.filter fun C ↦ G₀.IsVertexCover (C : Set _) ∧ (0 : Fin (2 * n + 1)) ∉ C
  let Cov₁ : Finset (Finset (Fin (2 * n + 1))) :=
    Finset.univ.filter fun C ↦ G₀.IsVertexCover (C : Set _) ∧ (0 : Fin (2 * n + 1)) ∈ C
  have hCov₀_ne : Cov₀.Nonempty := ⟨Finset.univ.erase 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun i j hij ↦ by
      by_cases hi0 : i = 0
      · subst hi0
        exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ _⟩))
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩)), by simp⟩⟩
  have hCov₁_ne : Cov₁.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, Finset.mem_univ 0⟩⟩
  let w₁ (C : Finset _) : ℕ := ∑ i ∈ C.erase 0, a (c₁ i)
  let w₂ (C : Finset _) : ℕ := ∑ j ∈ C.erase 0, a (c₂ j)
  obtain ⟨C₁₀, hC₁₀_mem, hC₁₀_min⟩ := Cov₀.exists_min_image w₁ hCov₀_ne
  obtain ⟨C₁₁, hC₁₁_mem, hC₁₁_min⟩ := Cov₁.exists_min_image w₁ hCov₁_ne
  obtain ⟨C₂₀, hC₂₀_mem, hC₂₀_min⟩ := Cov₀.exists_min_image w₂ hCov₀_ne
  obtain ⟨C₂₁, hC₂₁_mem, hC₂₁_min⟩ := Cov₁.exists_min_image w₂ hCov₁_ne
  let M₀ := w₁ C₁₀; let M₁ := w₁ C₁₁; let N₀ := w₂ C₂₀; let N₁ := w₂ C₂₁; let A := a (c₁ 0)
  have le_01 (c : Fin (2 * n + 1) ↪ V) {D₀ D₁ : Finset _} (hD₀ : D₀ ∈ Cov₀)
      (hmin : ∀ C ∈ Cov₁, ∑ i ∈ D₁.erase 0, a (c i) ≤ ∑ i ∈ C.erase 0, a (c i)) :
      ∑ i ∈ D₁.erase 0, a (c i) ≤ ∑ i ∈ D₀.erase 0, a (c i) := by
    obtain ⟨hcov, hn0⟩ := (Finset.mem_filter.mp hD₀).2
    have hle := hmin (insert 0 D₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov.subset (by simp), Finset.mem_insert_self _ _⟩)
    rw [Finset.erase_insert hn0] at hle; rwa [Finset.erase_eq_of_notMem hn0]
  have hM₁_le_M₀ : M₁ ≤ M₀ := le_01 c₁ hC₁₀_mem hC₁₁_min
  have hN₁_le_N₀ : N₁ ≤ N₀ := le_01 c₂ hC₂₀_mem hC₂₁_min
  have glue_cov {D₁ D₂ : Finset _} (hD₁ : G₀.IsVertexCover (D₁ : Set _))
      (hD₂ : G₀.IsVertexCover (D₂ : Set _)) :
      G.IsVertexCover (((D₁.map c₁ ∪ D₂.map c₂ : Finset V) : Set V)) := fun u v huv ↦ by
    rcases (hadj_iff u v).mp huv with ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · exact (hD₁ hij).imp
        (fun hi ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map_of_mem c₁ hi)))
        (fun hj ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map_of_mem c₁ hj)))
    · exact (hD₂ hij).imp
        (fun hi ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_map_of_mem c₂ hi)))
        (fun hj ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_map_of_mem c₂ hj)))
  have hdisj_erase (D₁ D₂ : Finset (Fin (2 * n + 1))) :
      Disjoint ((D₁.erase 0).map c₁) ((D₂.erase 0).map c₂) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    by obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h2
       exact (Finset.mem_erase.mp hi).1 (hmeet i j hj.symm).1
  have ha_cov := (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G)).mp ha
  have hs_le_M₀_N₀ : s ≤ M₀ + N₀ := by
    obtain ⟨hc1, hn1⟩ := (Finset.mem_filter.mp hC₁₀_mem).2
    obtain ⟨hc2, hn2⟩ := (Finset.mem_filter.mp hC₂₀_mem).2
    have hge := ha_cov (C₁₀.map c₁ ∪ C₂₀.map c₂) (glue_cov hc1 hc2)
    have her1 := Finset.erase_eq_of_notMem hn1; have her2 := Finset.erase_eq_of_notMem hn2
    rw [Finset.sum_union (her1 ▸ her2 ▸ hdisj_erase C₁₀ C₂₀), Finset.sum_map, Finset.sum_map] at hge
    dsimp only [M₀, N₀, w₁, w₂]; rwa [her1, her2]
  have hs_le_A_M₁_N₁ : s ≤ A + M₁ + N₁ := by
    obtain ⟨hc1, hm1⟩ := (Finset.mem_filter.mp hC₁₁_mem).2
    obtain ⟨hc2, hm2⟩ := (Finset.mem_filter.mp hC₂₁_mem).2
    have hge := ha_cov (C₁₁.map c₁ ∪ C₂₁.map c₂) (glue_cov hc1 hc2)
    let U := (C₁₁.erase 0).map c₁ ∪ (C₂₁.erase 0).map c₂
    have hunion_eq : C₁₁.map c₁ ∪ C₂₁.map c₂ = insert (c₁ 0) U := by
      conv_lhs => rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2,
        Finset.map_insert, Finset.map_insert, ← hc0]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, U]; tauto
    have hc0_not_U : c₁ 0 ∉ U := by
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_erase, U]
      rintro (⟨i, ⟨hi0, _⟩, heq⟩ | ⟨j, ⟨hj0, _⟩, heq⟩)
      · exact hi0 (c₁.injective heq)
      · exact hj0 (c₂.injective (heq.trans hc0))
    rw [hunion_eq, Finset.sum_insert hc0_not_U, Finset.sum_union (hdisj_erase C₁₁ C₂₁),
      Finset.sum_map, Finset.sum_map] at hge; dsimp only [A, M₁, N₁, w₁, w₂]; omega
  let b₁ : ℕ := min A (M₀ - M₁); let b₂ : ℕ := A - b₁
  have hb_sum : b₁ + b₂ = A := by dsimp only [b₁, b₂]; omega
  let s₁ : ℕ := min M₀ (b₁ + M₁); let s₂ : ℕ := min N₀ (b₂ + N₁)
  have hs_le_s12 : s ≤ s₁ + s₂ := by dsimp only [s₁, s₂, b₁, b₂]; omega
  let s₁' : ℕ := min s s₁; let s₂' : ℕ := s - s₁'
  have hs'_sum : s₁' + s₂' = s := by dsimp only [s₁', s₂']; omega
  have mk_branch (c : Fin (2 * n + 1) ↪ V) (b_val s_val s'_val K₀ K₁ : ℕ)
      (hmin0 : ∀ C ∈ Cov₀, (∑ i ∈ C.erase 0, a (c i)) ≥ K₀)
      (hmin1 : ∀ C ∈ Cov₁, (∑ i ∈ C.erase 0, a (c i)) ≥ K₁) (hs_def : s_val = min K₀ (b_val + K₁))
      (hs'_le : s'_val ≤ s_val) : monomial (Finsupp.equivFunOnFinite.symm fun i : Fin (2 * n + 1) ↦
        if i = 0 then b_val else a (c i)) (1 : K) ∈ symbolicPower (G₀.edgeIdeal K) s'_val := by
    let a' : Fin (2 * n + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i ↦ if i = 0 then b_val else a (c i)
    change monomial a' (1 : K) ∈ _; rw [monomial_mem_symbolicPower_edgeIdeal_iff_finset]; intro C hC
    have ha'_ap (i : Fin (2 * n + 1)) : a' i = if i = 0 then b_val else a (c i) := rfl
    by_cases h0 : (0 : Fin (2 * n + 1)) ∈ C
    · have hmin := hmin1 C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, h0⟩)
      have hsum_eq : ∑ i ∈ C, a' i = b_val + ∑ i ∈ C.erase 0, a (c i) := by
        rw [← Finset.add_sum_erase C a' h0, ha'_ap 0, ite_eq_left rfl]; congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [ha'_ap, ite_eq_right (Finset.mem_erase.mp hi).1]
      omega
    · have hmin := hmin0 C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, h0⟩)
      have hsum_eq : ∑ i ∈ C, a' i = ∑ i ∈ C.erase 0, a (c i) := by
        rw [Finset.erase_eq_of_notMem h0]; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [ha'_ap, ite_eq_right (fun h : i = 0 ↦ h0 (h ▸ hi))]
      omega
  let a₁' : Fin (2 * n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ if i = 0 then b₁ else a (c₁ i)
  let a₂' : Fin (2 * n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j ↦ if j = 0 then b₂ else a (c₂ j)
  obtain ⟨p, hp_le, hp_mem⟩ := cycleGraph_monomial_mem_exists_pow_mul hn s₁' a₁'
    (mk_branch c₁ b₁ s₁ s₁' M₀ M₁ hC₁₀_min hC₁₁_min rfl (Nat.min_le_right s s₁))
  obtain ⟨q, hq_le, hq_mem⟩ := cycleGraph_monomial_mem_exists_pow_mul hn s₂' a₂'
    (mk_branch c₂ b₂ s₂ s₂' N₀ N₁ hC₂₀_min hC₂₁_min rfl (by dsimp only [s₁', s₂']; omega))
  have hp_mul := (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mp hp_le
  have hq_mul := (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mp hq_le
  have hpq_mul : (p + q) * (n + 1) ≤ s := by
    have : (p + q) * (n + 1) = p * (n + 1) + q * (n + 1) := (by ring); omega
  refine ⟨(p, q), (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mpr hpq_mul, ?_⟩
  have hren1 := rename_mem_edgeIdeal_pow_mul_span_pow c₁ hc₁_adj
    (∏ i : Fin (2 * n + 1), (X i : MvPolynomial _ K)) (s₁' - p * (n + 1)) p hp_mem
  have hren2 := rename_mem_edgeIdeal_pow_mul_span_pow c₂ hc₂_adj
    (∏ i : Fin (2 * n + 1), (X i : MvPolynomial _ K)) (s₂' - q * (n + 1)) q hq_mem
  simp only [map_prod, rename_X, rename_monomial] at hren1 hren2
  have ha₁'_ap (i : _) : a₁' i = if i = 0 then b₁ else a (c₁ i) := rfl
  have ha₂'_ap (j : _) : a₂' j = if j = 0 then b₂ else a (c₂ j) := rfl
  have hmap_sum : a₁'.mapDomain c₁ + a₂'.mapDomain c₂ = a := Finsupp.ext fun x ↦ by
    rw [Finsupp.add_apply]; by_cases hx0 : x = c₁ 0
    · subst hx0; rw [Finsupp.mapDomain_apply_of_injective c₁.injective, ha₁'_ap, ite_eq_left rfl,
        hc0, Finsupp.mapDomain_apply_of_injective c₂.injective, ha₂'_ap, ite_eq_left rfl, ← hc0]
      exact hb_sum
    · rcases (hcov_univ.symm ▸ Set.mem_univ x : x ∈ Set.range c₁ ∪ Set.range c₂) with
        ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hi0 : i ≠ 0 := fun h ↦ hx0 (congrArg c₁ h)
        have hnot2 : c₁ i ∉ Set.range c₂ := fun ⟨j, hj⟩ ↦ hi0 (hmeet i j hj.symm).1
        rw [Finsupp.mapDomain_apply_of_injective c₁.injective,
          Finsupp.mapDomain_of_notMem_range a₂' _ hnot2, add_zero, ha₁'_ap, ite_eq_right hi0]
      · have hj0 : j ≠ 0 := fun h ↦ hx0 ((congrArg c₂ h).trans hc0.symm)
        have hnot1 : c₂ j ∉ Set.range c₁ := fun ⟨i, hi⟩ ↦ hj0 (hmeet i j hi).2
        rw [Finsupp.mapDomain_of_notMem_range a₁' _ hnot1, zero_add,
          Finsupp.mapDomain_apply_of_injective c₂.injective, ha₂'_ap, ite_eq_right hj0]
  have ha_prod : monomial a (1 : K) =
      monomial (a₁'.mapDomain c₁) (1 : K) * monomial (a₂'.mapDomain c₂) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, hmap_sum]
  have hexp_sum : (s₁' - p * (n + 1)) + (s₂' - q * (n + 1)) = s - (p + q) * (n + 1) := by
    have : (p + q) * (n + 1) = p * (n + 1) + q * (n + 1) := (by ring); omega
  let I := G.edgeIdeal K
  let J₁ := Ideal.span {∏ i : Fin (2 * n + 1), (X (c₁ i) : MvPolynomial V K)}
  let J₂ := Ideal.span {∏ i : Fin (2 * n + 1), (X (c₂ i) : MvPolynomial V K)}
  have hideal_eq : (I ^ (s₁' - p * (n + 1)) * J₁ ^ p) * (I ^ (s₂' - q * (n + 1)) * J₂ ^ q) =
      I ^ (s - (p + q) * (n + 1)) * J₁ ^ p * J₂ ^ q := by
    calc (I ^ (s₁' - p * (n + 1)) * J₁ ^ p) * (I ^ (s₂' - q * (n + 1)) * J₂ ^ q)
      _ = (I ^ (s₁' - p * (n + 1)) * I ^ (s₂' - q * (n + 1))) * J₁ ^ p * J₂ ^ q := by
        simp only [mul_assoc]; congr 1; rw [← mul_assoc, mul_comm (J₁ ^ p), mul_assoc]
      _ = I ^ (s - (p + q) * (n + 1)) * J₁ ^ p * J₂ ^ q := by rw [← pow_add, hexp_sum]
  rw [ha_prod]; exact hideal_eq ▸ Ideal.mul_mem_mul hren1 hren2

/-- **Symbolic power decomposition for the 1-clique sum of two odd cycles.** Over a field `K` and
a finite vertex set `V`, if `G` satisfies `IsOddCycleCliqueSum G n c₁ c₂`, then
$I(G)^{(s)} = \sum_{p + q \le \lfloor s / (n + 1) \rfloor} I(G)^{s - (p + q)(n + 1)} (\gamma_1)^p
(\gamma_2)^q$. -/
theorem symbolicPower_edgeIdeal_eq_iSup_of_oddCycleCliqueSum {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V}
    (hG : IsOddCycleCliqueSum G n c₁ c₂) (s : ℕ) :
    symbolicPower (G.edgeIdeal K) s = ⨆ pq ∈ {pq : ℕ × ℕ | pq.1 + pq.2 ≤ s / (n + 1)},
      (G.edgeIdeal K) ^ (s - (pq.1 + pq.2) * (n + 1)) *
        (Ideal.span {∏ i : Fin (2 * n + 1), X (c₁ i)}) ^ pq.1 *
        (Ideal.span {∏ i : Fin (2 * n + 1), X (c₂ i)}) ^ pq.2 := by
  let I := G.edgeIdeal K
  have hmon := isMonomialIdeal_symbolicPower (isMonomialIdeal_edgeIdeal (R := K) G) s
  refine le_antisymm ?_ (iSup₂_le fun pq hpq ↦ ?_)
  · rw [← hmon.monomialUpperSet_subset_iff]
    intro a ha; rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at ha ⊢
    obtain ⟨pq, hpq, hmem⟩ := oddCycleCliqueSum_monomial_mem_exists hG s a ha
    exact Submodule.mem_iSup_of_mem pq (Submodule.mem_iSup_of_mem hpq hmem)
  · have hpq_le : pq.1 + pq.2 ≤ s / (n + 1) := hpq
    have hpq_mul := (Nat.le_div_iff_mul_le (by have := hG.1; omega : 0 < n + 1)).mp hpq_le
    have h1 := span_cycleProd_pow_le_symbolicPower (K := K) hG.1 c₁
      (fun i j hij ↦ (hG.2.2.2.2 _ _).mpr (Or.inl ⟨i, j, hij, rfl, rfl⟩)) pq.1
    have h2 := span_cycleProd_pow_le_symbolicPower (K := K) hG.1 c₂
      (fun i j hij ↦ (hG.2.2.2.2 _ _).mpr (Or.inr ⟨i, j, hij, rfl, rfl⟩)) pq.2
    let m₀ := s - (pq.1 + pq.2) * (n + 1); let m₁ := pq.1 * (n + 1); let m₂ := pq.2 * (n + 1)
    have hsum : m₀ + m₁ + m₂ = s := by
      dsimp only [m₀, m₁, m₂]
      have : (pq.1 + pq.2) * (n + 1) = pq.1 * (n + 1) + pq.2 * (n + 1) := (by ring); omega
    have step1 := (Ideal.mul_mono (pow_le_symbolicPower I m₀) h1).trans
      (symbolicPower_mul_le I m₀ m₁)
    have step2 := (Ideal.mul_mono le_rfl h2).trans (symbolicPower_mul_le I (m₀ + m₁) m₂)
    exact (Ideal.mul_mono step1 le_rfl).trans (step2.trans_eq (congrArg (symbolicPower I) hsum))

/-- For a 1-clique sum `G` of two odd cycles `C_{2n+1}`, $I(G)^{(k)} = I(G)^k$ for all $k \le n$. -/
theorem symbolicPower_edgeIdeal_eq_pow_of_oddCycleCliqueSum_le {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V}
    (hG : IsOddCycleCliqueSum G n c₁ c₂) {k : ℕ} (hk : k ≤ n) :
    symbolicPower (G.edgeIdeal K) k = (G.edgeIdeal K) ^ k := by
  rw [symbolicPower_edgeIdeal_eq_iSup_of_oddCycleCliqueSum hG k,
    show k / (n + 1) = 0 from Nat.div_eq_of_lt (by omega)]
  refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_)
    (le_iSup₂_of_le (0, 0) (by simp) (by simp [Ideal.one_eq_top]))
  rcases pq with ⟨p, q⟩; have hpq0 : p + q ≤ 0 := hpq
  rcases (by omega : p = 0 ∧ q = 0) with ⟨rfl, rfl⟩; simp [Ideal.one_eq_top]

/-- For a 1-clique sum `G` of two odd cycles `C_{2n+1}`,
$I(G)^{(n + 1)} = I(G)^{n + 1} + (\gamma_1) + (\gamma_2)$. -/
theorem symbolicPower_edgeIdeal_succ_of_oddCycleCliqueSum {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) :
    symbolicPower (G.edgeIdeal K) (n + 1) = (G.edgeIdeal K) ^ (n + 1) ⊔
      Ideal.span {∏ i : Fin (2 * n + 1), X (c₁ i)} ⊔
      Ideal.span {∏ i : Fin (2 * n + 1), X (c₂ i)} := by
  rw [symbolicPower_edgeIdeal_eq_iSup_of_oddCycleCliqueSum hG (n + 1),
    show (n + 1) / (n + 1) = 1 from Nat.div_self (by omega)]
  refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (sup_le (sup_le
    (le_iSup₂_of_le (0, 0) (by simp) (by simp [Ideal.one_eq_top]))
    (le_iSup₂_of_le (1, 0) (by simp) (by simp [Ideal.one_eq_top])))
    (le_iSup₂_of_le (0, 1) (by simp) (by simp [Ideal.one_eq_top])))
  rcases pq with ⟨p, q⟩; have hpq1 : p + q ≤ 1 := hpq
  rcases (by omega : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact le_sup_of_le_left (le_sup_of_le_left (by simp [Ideal.one_eq_top]))
  · exact le_sup_of_le_left (le_sup_of_le_right (by simp [Ideal.one_eq_top]))
  · exact le_sup_of_le_right (by simp [Ideal.one_eq_top])

end OddCycleCliqueSum

end Papers.arxiv_2006_16748
