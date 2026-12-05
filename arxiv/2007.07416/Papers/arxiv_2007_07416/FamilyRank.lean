module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Wu, Jingming Zhu, Taras Radul, "On
   metric spaces with given transfinite asymptotic dimensions", arXiv:2007.07416v4,
   https://arxiv.org/abs/2007.07416. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_07416.Families

/-!
# Borst Ordinal Rank of the Families `S_ξ` and `S_ξ[L]`

This module proves the structural inductive lemmas and exact Borst ordinal rank evaluations
`Borst.ord (familyS ξ) = ξ` and `Borst.ord (shiftedFamilyS ξ) = ξ` for every countable ordinal
`ξ < ω₁`, formalizing Lemmas 3.1–3.5, Proposition 3.1, and Corollary 2.1 (applied to `S_ξ[L]`) of
Wu--Zhu--Radul (`arXiv:2007.07416v4`, §3.1--3.2).

## Main declarations

- `Papers.arxiv_2007_07416.mem_familyS_fundamentalSeq_of_mem`,
  `Papers.arxiv_2007_07416.mem_shiftedFamilyS_fundamentalSeq_of_mem`: Lemma 3.1 reduction from
  `S_ξ` to `S_{ζ_l(γ) + l + n + 1}`.
- `Papers.arxiv_2007_07416.isInclusive_familyS`,
  `Papers.arxiv_2007_07416.isInclusive_shiftedFamilyS`,
  `Papers.arxiv_2007_07416.familyS_add_mono_nat`,
  `Papers.arxiv_2007_07416.familyS_subset_add_one`: inclusiveness (Lemma 3.2) and successor-step
  monotonicity (Lemma 3.3).
- `Papers.arxiv_2007_07416.ord_familyS_le`,
  `Papers.arxiv_2007_07416.mem_familyS_of_pointwiseLE`,
  `Papers.arxiv_2007_07416.ord_familyS`,
  `Papers.arxiv_2007_07416.ord_shiftedFamilyS`: Borst rank upper bound (Lemma 3.4),
  pointwise-order upward closure (Lemma 3.5), and exact evaluation `Borst.ord (familyS ξ) = ξ`
  and `Borst.ord (shiftedFamilyS ξ) = ξ` (Proposition 3.1 and Corollary 2.1).

## Source correspondence

- `main.tex` (`arXiv:2007.07416v4`), Section 3.1 (`312–478`) and Section 3.2 (`540–541`).
- Lemma 3.1: `Papers.arxiv_2007_07416.mem_familyS_fundamentalSeq_of_mem`,
  `Papers.arxiv_2007_07416.mem_shiftedFamilyS_fundamentalSeq_of_mem`.
- Lemma 3.2: `Papers.arxiv_2007_07416.isInclusive_familyS`,
  `Papers.arxiv_2007_07416.isInclusive_shiftedFamilyS`.
- Lemma 3.3: `Papers.arxiv_2007_07416.familyS_add_mono_nat`.
- Lemma 3.4: `Papers.arxiv_2007_07416.ord_familyS_le`.
- Lemma 3.5: `Papers.arxiv_2007_07416.mem_familyS_of_pointwiseLE`.
- Proposition 3.1 / Corollary 2.1: `Papers.arxiv_2007_07416.ord_familyS`,
  `Papers.arxiv_2007_07416.ord_shiftedFamilyS`.

## Formalization notes

- In Lemma 3.5, the argument of `ζ_l` is the limit part `γ(ξ)` rather than `ξ` (handled
  transparently via `Ordinal.limitPart ξ + Ordinal.natPart ξ` decomposition).
- In Lemma 3.4 (`n(ξ) = 0`), when `ζ_l(γ(ξ)) = 0` (e.g., `γ(ξ) = ω`), the inclusion
  `S_{ζ_l + l} ⊆ S_{ζ_l + l + 1}` uses `familyS_subset_add_one`, which holds uniformly for all
  countable ordinals `α < ω₁`.
-/

@[expose] public section

open Ordinal Cardinal Order Set

namespace Papers.arxiv_2007_07416

/-! ### 1. Inductive Reduction, Inclusiveness, and Monotonicity -/

private lemma mem_familyS_insert_tailDrop_of_mem {α : Ordinal.{0}} (hα : α < ω₁)
    {τ : Finset ℕ+} {n : ℕ} (hmem : tailDrop τ n ∈ familyS α) :
    τ ∈ familyS (α + ((n + 1 : ℕ) : Ordinal.{0})) := by
  have htd_ne : (tailDrop τ n).Nonempty := familyS_nonempty hmem
  have hcard_gt : n + 1 < τ.card := (tailDrop_nonempty_iff τ n).1 htd_ne
  have hτ : τ.Nonempty := Finset.card_pos.1 (Nat.lt_trans (Nat.zero_lt_succ n) hcard_gt)
  let suf : ∀ m : ℕ, m ≤ n + 1 → Finset ℕ+ := fun m hm ↦
    τ.filter (fun x ↦ τ.orderEmbOfFin rfl ⟨m, hm.trans_lt hcard_gt⟩ ≤ x)
  have hsuf_ne : ∀ m (hm : m ≤ n + 1), (suf m hm).Nonempty := fun m hm ↦
    ⟨τ.orderEmbOfFin rfl ⟨m, hm.trans_lt hcard_gt⟩,
      Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem τ rfl _, le_rfl⟩⟩
  have hsuf_step : ∀ m (hm : m ≤ n),
      suf m (hm.trans (Nat.le_succ n)) =
        insert (τ.orderEmbOfFin rfl ⟨m, (hm.trans (Nat.le_succ n)).trans_lt hcard_gt⟩)
          (suf (m + 1) (Nat.succ_le_succ hm)) := by
    intro m hm; ext x; simp only [suf, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hxτ, hle⟩
      have hx_range : x ∈ Set.range (τ.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hxτ
      obtain ⟨j, rfl⟩ := hx_range
      rcases eq_or_lt_of_le (Fin.mk_le_mk.1 ((τ.orderEmbOfFin rfl).le_iff_le.1 hle)) with
        rfl | hlt_j
      · exact Or.inl rfl
      · exact Or.inr ⟨hxτ, (τ.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 hlt_j)⟩
    · rintro (rfl | ⟨hxτ, hle⟩)
      · exact ⟨Finset.orderEmbOfFin_mem τ rfl _, le_rfl⟩
      · exact ⟨hxτ, le_trans ((τ.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (Nat.le_succ m))) hle⟩
  have hsuf_lt : ∀ m (hm : m ≤ n),
      τ.orderEmbOfFin rfl ⟨m, (hm.trans (Nat.le_succ n)).trans_lt hcard_gt⟩ <
        (suf (m + 1) (Nat.succ_le_succ hm)).min' (hsuf_ne (m + 1) (Nat.succ_le_succ hm)) := by
    intro m hm; rw [Finset.lt_min'_iff]; intro y hy; rw [Finset.mem_filter] at hy
    exact ((τ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))).trans_le hy.2
  have hsuf_base : suf (n + 1) le_rfl = tailDrop τ n := by
    ext x
    rw [mem_tailDrop_iff hτ, nthOrMax_eq_orderEmbOfFin hτ n (Nat.lt_of_succ_lt hcard_gt)]
    simp only [suf, Finset.mem_filter]
    refine and_congr_right fun hxτ ↦ ?_
    have hx_range : x ∈ Set.range (τ.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hxτ
    obtain ⟨j, rfl⟩ := hx_range
    simp only [(τ.orderEmbOfFin rfl).le_iff_le, (τ.orderEmbOfFin rfl).lt_iff_lt]
    change n + 1 ≤ (j : ℕ) ↔ n < (j : ℕ); omega
  have hsuf_zero : suf 0 (Nat.zero_le (n + 1)) = τ := by
    ext x; simp only [suf, Finset.mem_filter, and_iff_left_iff_imp]; intro hxτ
    rw [Finset.orderEmbOfFin_zero rfl hτ.card_pos]; exact Finset.min'_le _ _ hxτ
  have hwalk : ∀ k (hk : k ≤ n + 1),
      suf (n + 1 - k) (Nat.sub_le (n + 1) k) ∈ familyS (α + (k : Ordinal.{0})) := by
    intro k
    induction k with
    | zero => intro _; simpa [hsuf_base] using hmem
    | succ k ih =>
      intro hk
      have hm_le : n + 1 - (k + 1) ≤ n := by omega
      have hsub_eq : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
      have hαk : α + (k : Ordinal.{0}) < ω₁ := add_natCast_lt_omega_one hα k
      have ih' := ih (Nat.le_of_succ_le hk)
      have hsuf_idx : suf (n + 1 - (k + 1) + 1) (Nat.succ_le_succ hm_le) =
          suf (n + 1 - k) (Nat.sub_le (n + 1) k) := by simp only [hsub_eq]
      have hlt_min : τ.orderEmbOfFin rfl ⟨n + 1 - (k + 1),
            (hm_le.trans (Nat.le_succ n)).trans_lt hcard_gt⟩ <
          (suf (n + 1 - k) (Nat.sub_le (n + 1) k)).min'
            (hsuf_ne (n + 1 - k) (Nat.sub_le (n + 1) k)) := by
        simpa only [hsuf_idx] using hsuf_lt (n + 1 - (k + 1)) hm_le
      have hcons := remarkadd_cons hαk ih' hlt_min
      have heq_set : insert (τ.orderEmbOfFin rfl
              ⟨n + 1 - (k + 1), (hm_le.trans (Nat.le_succ n)).trans_lt hcard_gt⟩)
            (suf (n + 1 - k) (Nat.sub_le (n + 1) k)) =
          suf (n + 1 - (k + 1)) (Nat.sub_le (n + 1) (k + 1)) := by
        rw [← hsuf_idx, ← hsuf_step (n + 1 - (k + 1)) hm_le]
      rw [heq_set] at hcons; simpa [add_assoc, Nat.cast_add_one] using hcons
  simpa [hsuf_zero] using hwalk (n + 1) le_rfl

/-- **Lemma 3.1**: if `γ` is a countable limit ordinal (`IsSuccPrelimit γ`, `0 < γ`, `γ + n < ω₁`)
and `τ ∈ familyS (γ + n)`, then `τ ∈ familyS (fundamentalSeq γ l + l + n + 1)` for some
`1 ≤ l ≤ nthOrMax τ n`. -/
theorem mem_familyS_fundamentalSeq_of_mem {γ : Ordinal.{0}} (hγ_pre : IsSuccPrelimit γ)
    (hγ_pos : 0 < γ) {n : ℕ} (hξ : γ + n < ω₁) {τ : Finset ℕ+} (hτ : τ ∈ familyS (γ + n)) :
    ∃ l : ℕ+, l ≤ nthOrMax τ n ∧
      τ ∈ familyS (fundamentalSeq γ l + (l : Ordinal.{0}) + (n : Ordinal.{0}) + 1) := by
  have hγ : IsSuccLimit γ := isSuccLimit_iff_of_orderBot.2 ⟨hγ_pos.ne', hγ_pre⟩
  have hγlt : γ < ω₁ := le_self_add.trans_lt hξ
  have hτ_ne : τ.Nonempty := familyS_nonempty hτ
  rw [mem_familyS_of_omega0_le_iff hγ hξ] at hτ
  rcases hτ.2 with hemp | ⟨l, hl, htd⟩
  · rw [tailDrop_eq_empty_iff] at hemp
    refine ⟨1, one_le, ?_⟩
    have hord : fundamentalSeq γ 1 + ((1 : ℕ+) : Ordinal.{0}) + (n : Ordinal.{0}) + 1 =
        fundamentalSeq γ 1 + ((n + 2 : ℕ) : Ordinal.{0}) := by
      rw [add_assoc, add_assoc]; congr 1; norm_cast; omega
    rw [hord]
    exact remarkadd_prelimit (isSuccPrelimit_fundamentalSeq γ 1)
      (fundamentalSeq_lt_omega_one hγlt 1) hτ_ne (hemp.trans (Nat.le_succ (n + 1)))
  · refine ⟨l, hl, ?_⟩
    have hα : fundamentalSeq γ l + (l : Ordinal.{0}) < ω₁ :=
      (fundamentalSeq_add_lt hγ hγlt l).trans hγlt
    have hres := mem_familyS_insert_tailDrop_of_mem hα htd
    have hord : fundamentalSeq γ l + (l : Ordinal.{0}) + ((n + 1 : ℕ) : Ordinal.{0}) =
        fundamentalSeq γ l + (l : Ordinal.{0}) + (n : Ordinal.{0}) + 1 := by
      rw [Nat.cast_add_one, ← add_assoc]
    rwa [← hord]

/-- **Lemma 3.1** for `shiftedFamilyS`: if `τ ∈ shiftedFamilyS (γ + n)` (`IsSuccPrelimit γ`,
`0 < γ`, `γ + n < ω₁`), then `τ ∈ shiftedFamilyS (fundamentalSeq γ l + l + n + 1)` for some
`l : ℕ+` with `(l : ℕ) + 2 ≤ nthOrMax τ n`. -/
theorem mem_shiftedFamilyS_fundamentalSeq_of_mem {γ : Ordinal.{0}} (hγ_pre : IsSuccPrelimit γ)
    (hγ_pos : 0 < γ) {n : ℕ} (hξ : γ + n < ω₁) {τ : Finset ℕ}
    (hτ : τ ∈ shiftedFamilyS (γ + n)) :
    ∃ l : ℕ+, (l : ℕ) + 2 ≤ nthOrMax τ n ∧
      τ ∈ shiftedFamilyS (fundamentalSeq γ l + (l : Ordinal.{0}) + (n : Ordinal.{0}) + 1) := by
  obtain ⟨σ, hσ, rfl⟩ := hτ
  obtain ⟨l, hl, hσ'⟩ := mem_familyS_fundamentalSeq_of_mem hγ_pre hγ_pos hξ hσ
  have hmono : StrictMono (fun k : ℕ+ ↦ (k : ℕ) + 2) := fun _ _ h ↦
    Nat.add_lt_add_right ((PNat.coe_lt_coe _ _).2 h) 2
  refine ⟨l, ?_, σ, hσ', rfl⟩
  rw [nthOrMax_image_pnat_nat hmono (familyS_nonempty hσ) n]
  exact Nat.add_le_add_right ((PNat.coe_le_coe l (nthOrMax σ n)).2 hl) 2

/-- **Lemma 3.2**: for every ordinal `ξ`, `familyS ξ` is inclusive. -/
theorem isInclusive_familyS (ξ : Ordinal.{0}) : Borst.IsInclusive (familyS ξ) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rcases lt_or_ge ξ ω with hfin | hinf
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
      rw [familyS_natCast]; exact Borst.isInclusive_cardLeFamily ℕ+ n
    · rcases lt_or_ge ξ ω₁ with hξ | hbig
      · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
          (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
        have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ :=
          Ordinal.limitPart_add_natPart ξ
        have hγlt : Ordinal.limitPart ξ < ω₁ := (Ordinal.limitPart_le ξ).trans_lt hξ
        have hξ' : Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0}) < ω₁ := by
          simpa [hdecomp] using hξ
        intro σ τ hσ hτ hτσ
        have hσ' : σ ∈ familyS (Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0})) := by
          simpa [hdecomp] using hσ
        rw [mem_familyS_of_omega0_le_iff hlim hξ'] at hσ'
        have hgoal : τ ∈ familyS (Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0})) := by
          rw [mem_familyS_of_omega0_le_iff hlim hξ']; refine ⟨hτ, ?_⟩
          by_cases hcard : τ.card ≤ Ordinal.natPart ξ + 1
          · exact Or.inl ((tailDrop_eq_empty_iff τ (Ordinal.natPart ξ)).2 hcard)
          · have hlt_τ : Ordinal.natPart ξ + 1 < τ.card := not_le.1 hcard
            have hlt_σ : Ordinal.natPart ξ + 1 < σ.card := hlt_τ.trans_le (Finset.card_le_card hτσ)
            have hne_σ : tailDrop σ (Ordinal.natPart ξ) ≠ ∅ := by
              rw [ne_eq, tailDrop_eq_empty_iff]; omega
            rcases hσ'.2 with hemp | ⟨l, hl, htd⟩
            · exact absurd hemp hne_σ
            · refine Or.inr ⟨l, hl.trans (nthOrMax_antitone_subset hτσ _ (Nat.lt_of_succ_lt hlt_τ)),
                ?_⟩
              have hlt_sub : fundamentalSeq (Ordinal.limitPart ξ) l + (l : Ordinal.{0}) < ξ := by
                simpa [hdecomp] using (fundamentalSeq_add_lt hlim hγlt l).trans_le
                  (le_self_add (a := Ordinal.limitPart ξ)
                    (b := (Ordinal.natPart ξ : Ordinal.{0})))
              exact ih _ hlt_sub htd ((tailDrop_nonempty_iff τ (Ordinal.natPart ξ)).2 hlt_τ)
                (tailDrop_mono_subset hτσ _)
        simpa [hdecomp] using hgoal
      · rw [familyS_eq_empty_of_omega_one_le hbig]; exact Borst.isInclusive_empty

/-- `shiftedFamilyS ξ` is inclusive for every ordinal `ξ`. -/
theorem isInclusive_shiftedFamilyS (ξ : Ordinal.{0}) :
    Borst.IsInclusive (shiftedFamilyS ξ) := (isInclusive_familyS ξ).image _

/-- **Lemma 3.3**: for a countable limit ordinal `γ` and `n ≤ m`,
`familyS (γ + n) ⊆ familyS (γ + m)`. -/
theorem familyS_add_mono_nat {γ : Ordinal.{0}} (hγ : IsSuccLimit γ) (hγlt : γ < ω₁)
    {n m : ℕ} (hnm : n ≤ m) : familyS (γ + n) ⊆ familyS (γ + m) := by
  have hξn : γ + n < ω₁ := add_natCast_lt_omega_one hγlt n
  have hξm : γ + m < ω₁ := add_natCast_lt_omega_one hγlt m
  intro σ hσ
  rw [mem_familyS_of_omega0_le_iff hγ hξn] at hσ
  rw [mem_familyS_of_omega0_le_iff hγ hξm]
  refine ⟨hσ.1, ?_⟩
  by_cases hcard : σ.card ≤ m + 1
  · exact Or.inl ((tailDrop_eq_empty_iff σ m).2 hcard)
  · have hlt_m : m + 1 < σ.card := not_le.1 hcard
    have hlt_n : n + 1 < σ.card := by omega
    have hne_n : tailDrop σ n ≠ ∅ := by rw [ne_eq, tailDrop_eq_empty_iff]; omega
    rcases hσ.2 with hemp | ⟨l, hl, htd⟩
    · exact absurd hemp hne_n
    · refine Or.inr ⟨l, hl.trans (nthOrMax_mono_nat σ hnm), ?_⟩
      exact isInclusive_familyS _ htd ((tailDrop_nonempty_iff σ m).2 hlt_m)
        (tailDrop_anti_nat σ hnm)

/-- Successor-step inclusion `familyS ξ ⊆ familyS (ξ + 1)` for every `ξ < ω₁`. -/
theorem familyS_subset_add_one {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    familyS ξ ⊆ familyS (ξ + 1) := by
  rcases lt_or_ge ξ ω with hfin | hinf
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
    intro σ hσ; rw [← Nat.cast_add_one, mem_familyS_natCast_iff]
    rw [mem_familyS_natCast_iff] at hσ; exact ⟨hσ.1, hσ.2.trans (Nat.le_succ n)⟩
  · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
      (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
    have hγlt : Ordinal.limitPart ξ < ω₁ := (Ordinal.limitPart_le ξ).trans_lt hξ
    have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ := Ordinal.limitPart_add_natPart ξ
    intro σ hσ
    have hsub := familyS_add_mono_nat hlim hγlt (Nat.le_succ (Ordinal.natPart ξ))
    have hσ' : σ ∈ familyS (Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0})) := by
      simpa [hdecomp] using hσ
    simpa [← add_assoc, hdecomp, Nat.cast_add_one] using hsub hσ'

/-! ### 2. Borst Rank Upper Bound, Pointwise Closure, and Exact Evaluation -/

private lemma deriv_mem_fundamentalSeq_add {γ : Ordinal.{0}} (hlim : IsSuccLimit γ)
    (hγlt : γ < ω₁) {a l : ℕ+} {n : ℕ} {σ : Finset ℕ+} (hσ_ne : σ.Nonempty)
    (htd : tailDrop (insert a σ) n ∈ familyS (fundamentalSeq γ l + (l : Ordinal.{0}))) :
    σ ∈ familyS (fundamentalSeq γ l + (l : Ordinal.{0}) + (n : Ordinal.{0}) + 1) := by
  have hαl : fundamentalSeq γ l + (l : Ordinal.{0}) < ω₁ :=
    (fundamentalSeq_add_lt hlim hγlt l).trans hγlt
  have hsub_td : tailDrop σ n ⊆ tailDrop (insert a σ) n := tailDrop_erase_subset σ a n
  by_cases htd_σ : tailDrop σ n = ∅
  · rw [tailDrop_eq_empty_iff] at htd_σ
    have hord : fundamentalSeq γ l + (l : Ordinal.{0}) + (n : Ordinal.{0}) + 1 =
        fundamentalSeq γ l + (((l : ℕ) + (n + 1) : ℕ) : Ordinal.{0}) := by
      rw [add_assoc, add_assoc]; congr 1; push_cast; rfl
    rw [hord]; have hl1 : 1 ≤ (l : ℕ) := l.pos
    exact remarkadd_prelimit (isSuccPrelimit_fundamentalSeq γ l)
      (fundamentalSeq_lt_omega_one hγlt l) hσ_ne (htd_σ.trans (by omega))
  · have htd_ne : (tailDrop σ n).Nonempty := Finset.nonempty_iff_ne_empty.2 htd_σ
    have htd_σ_mem : tailDrop σ n ∈ familyS (fundamentalSeq γ l + (l : Ordinal.{0})) :=
      isInclusive_familyS _ htd htd_ne hsub_td
    have hres := mem_familyS_insert_tailDrop_of_mem hαl htd_σ_mem
    have hord : fundamentalSeq γ l + (l : Ordinal.{0}) + ((n + 1 : ℕ) : Ordinal.{0}) =
        fundamentalSeq γ l + (l : Ordinal.{0}) + (n : Ordinal.{0}) + 1 := by
      rw [Nat.cast_add_one, ← add_assoc]
    rwa [← hord]

private lemma borst_ord_biUnion_Iic_le {a : ℕ+} {f : ℕ+ → Set (Finset ℕ+)}
    {c : WithTop Ordinal.{0}} (h : ∀ l ≤ a, Borst.ord (f l) ≤ c) :
    Borst.ord (⋃ l : ℕ+, ⋃ _ : l ≤ a, f l) ≤ c := by
  let s : Finset ℕ+ := (Finset.Icc 1 (a : ℕ)).attach.image
    fun k ↦ ⟨k.1, (Finset.mem_Icc.1 k.2).1⟩
  have hsub : (⋃ l : ℕ+, ⋃ _ : l ≤ a, f l) = ⋃ l ∈ s, f l := by
    ext x; simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨l, hla, hx⟩
      exact ⟨l, Finset.mem_image.2 ⟨⟨(l : ℕ), Finset.mem_Icc.2 ⟨l.pos, hla⟩⟩,
        Finset.mem_attach _ _, PNat.eq rfl⟩, hx⟩
    · rintro ⟨l, hls, hx⟩
      obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.1 hls
      exact ⟨⟨k, (Finset.mem_Icc.1 hk).1⟩, (Finset.mem_Icc.1 hk).2, hx⟩
  rw [hsub]
  refine Borst.ord_biUnion_finset_le_of_forall fun l hl ↦ ?_
  obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.1 hl
  exact h _ (Finset.mem_Icc.1 hk).2

/-- **Lemma 3.4** (`arXiv:2007.07416v4`, §3.1): for every countable ordinal `ξ < ω₁`,
`Borst.ord (familyS ξ) ≤ ξ`. -/
theorem ord_familyS_le {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    Borst.ord (familyS ξ) ≤ (ξ : WithTop Ordinal.{0}) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rcases lt_or_ge ξ ω with hfin | hinf
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
      rw [familyS_natCast, WithTop.coe_natCast]; exact Borst.ord_cardLeFamily_le ℕ+ n
    · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
        (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
      have hγlt : Ordinal.limitPart ξ < ω₁ := (Ordinal.limitPart_le ξ).trans_lt hξ
      have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ := Ordinal.limitPart_add_natPart ξ
      let γ := Ordinal.limitPart ξ
      let n := Ordinal.natPart ξ
      have hξ_eq : γ + n = ξ := hdecomp
      refine Borst.ord_le_of_forall_deriv_lt fun a ↦ ?_
      cases hn : n with
      | zero =>
        have hγξ : γ = ξ := by simpa [hn] using hξ_eq
        have hderiv_sub : Borst.deriv (familyS ξ) {a} ⊆
            ⋃ l : ℕ+, ⋃ _ : l ≤ a,
              familyS (fundamentalSeq γ l + (l : Ordinal.{0}) + 1) := by
          intro σ hσ
          rw [Borst.mem_deriv_singleton] at hσ; obtain ⟨hσ_ne, ha_not, hcons⟩ := hσ
          let τ : Finset ℕ+ := insert a σ
          have hτ_mem : τ ∈ familyS (γ + (0 : ℕ)) := by
            rw [Nat.cast_zero, add_zero, hγξ]; simpa [τ, Finset.cons_eq_insert] using hcons
          have hτ_ne : τ.Nonempty := ⟨a, Finset.mem_insert_self a σ⟩
          have hτ0 : γ + (0 : ℕ) < ω₁ := by simpa using hγlt
          rw [mem_familyS_of_omega0_le_iff hlim hτ0] at hτ_mem
          have hle_a : nthOrMax τ 0 ≤ a := by
            rw [nthOrMax_eq_orderEmbOfFin hτ_ne 0 hτ_ne.card_pos,
              Finset.orderEmbOfFin_zero rfl hτ_ne.card_pos]
            exact Finset.min'_le _ _ (Finset.mem_insert_self a σ)
          simp only [Set.mem_iUnion, exists_prop]
          rcases hτ_mem.2 with hemp | ⟨l, hl, htd⟩
          · rw [tailDrop_eq_empty_iff] at hemp
            have hcard_ins : τ.card = σ.card + 1 := Finset.card_insert_of_notMem ha_not
            refine ⟨1, one_le, ?_⟩
            have hord : fundamentalSeq γ 1 + ((1 : ℕ+) : Ordinal.{0}) + 1 =
                fundamentalSeq γ 1 + ((2 : ℕ) : Ordinal.{0}) := by
              rw [add_assoc, PNat.one_coe, Nat.cast_one]; simp only [Nat.cast_ofNat]
              exact congrArg (fundamentalSeq γ 1 + ·) one_add_one_eq_two
            rw [hord]
            exact remarkadd_prelimit (isSuccPrelimit_fundamentalSeq γ 1)
              (fundamentalSeq_lt_omega_one hγlt 1) hσ_ne (by omega)
          · refine ⟨l, hl.trans hle_a, ?_⟩
            simpa only [γ, Nat.cast_zero, add_zero] using
              deriv_mem_fundamentalSeq_add hlim hγlt hσ_ne htd
        have hbound : Borst.ord (Borst.deriv (familyS ξ) {a}) ≤
            ((fundamentalSeq γ a + (a : Ordinal.{0}) + 1 : Ordinal.{0}) : WithTop Ordinal.{0}) := by
          refine (Borst.ord_mono hderiv_sub).trans (borst_ord_biUnion_Iic_le fun l hla ↦ ?_)
          have hord_le : fundamentalSeq γ l + (l : Ordinal.{0}) + 1 ≤
              fundamentalSeq γ a + (a : Ordinal.{0}) + 1 :=
            add_le_add_left ((fundamentalSeq_add_strictMono γ).monotone hla) 1
          have hlt_ξ : fundamentalSeq γ l + (l : Ordinal.{0}) + 1 < ξ := by
            rw [← hγξ]; exact hlim.succ_lt (fundamentalSeq_add_lt hlim hγlt l)
          exact (ih _ hlt_ξ (hlt_ξ.trans hξ)).trans (WithTop.coe_le_coe.2 hord_le)
        have hlt_ξ : ((fundamentalSeq γ a + (a : Ordinal.{0}) + 1 : Ordinal.{0}) :
            WithTop Ordinal.{0}) < (ξ : WithTop Ordinal.{0}) := by
          rw [WithTop.coe_lt_coe, ← hγξ]
          exact hlim.succ_lt (fundamentalSeq_add_lt hlim hγlt a)
        exact hbound.trans_lt hlt_ξ
      | succ m =>
        have hξm : γ + (m : Ordinal.{0}) < ξ := by
          rw [← hξ_eq, hn, Nat.cast_add_one, ← add_assoc]; exact lt_add_one _
        have hξ_succ : γ + ((m + 1 : ℕ) : Ordinal.{0}) < ω₁ := by
          have h1 : γ + ((m + 1 : ℕ) : Ordinal.{0}) = ξ := by rw [← hξ_eq, hn]
          rwa [h1]
        have hderiv_sub : Borst.deriv (familyS ξ) {a} ⊆
            familyS (γ + (m : Ordinal.{0})) ∪ ⋃ l : ℕ+, ⋃ _ : l ≤ a,
              familyS (fundamentalSeq γ l + (l : Ordinal.{0}) + (m + 1 : ℕ) + 1) := by
          intro σ hσ; rw [Borst.mem_deriv_singleton] at hσ; obtain ⟨hσ_ne, ha_not, hcons⟩ := hσ
          let τ : Finset ℕ+ := insert a σ
          have hτ_mem : τ ∈ familyS (γ + (m + 1 : ℕ)) := by
            rw [← hn, hξ_eq]; simpa [τ, Finset.cons_eq_insert] using hcons
          have hξ_m : γ + (m : Ordinal.{0}) < ω₁ := hξm.trans hξ
          rw [mem_familyS_of_omega0_le_iff hlim hξ_succ] at hτ_mem
          by_cases ha_lt : a < nthOrMax τ (m + 1)
          · refine Set.mem_union_left _ ?_
            rw [mem_familyS_of_omega0_le_iff hlim hξ_m]; refine ⟨hσ_ne, ?_⟩
            have hnth := nthOrMax_erase_of_lt hσ_ne ha_not (Nat.succ_pos m) ha_lt
            have htd := tailDrop_erase_of_lt hσ_ne ha_not (Nat.succ_pos m) ha_lt
            change nthOrMax σ m = nthOrMax (insert a σ) (m + 1) at hnth
            change tailDrop σ m = tailDrop (insert a σ) (m + 1) at htd
            rw [htd, hnth]; exact hτ_mem.2
          · have hle_a : nthOrMax τ (m + 1) ≤ a := not_lt.1 ha_lt
            rcases hτ_mem.2 with hemp | ⟨l, hl, htd⟩
            · refine Set.mem_union_left _ ?_; rw [tailDrop_eq_empty_iff] at hemp
              have hcard_ins : τ.card = σ.card + 1 := Finset.card_insert_of_notMem ha_not
              exact remarkadd_infinite hlim hξ_m hσ_ne (by omega)
            · refine Set.mem_union_right _ ?_; simp only [Set.mem_iUnion, exists_prop]
              exact ⟨l, hl.trans hle_a, deriv_mem_fundamentalSeq_add hlim hγlt hσ_ne htd⟩
        have hleft_le : Borst.ord (familyS (γ + (m : Ordinal.{0}))) ≤
            ((γ + (m : Ordinal.{0}) : Ordinal.{0}) : WithTop Ordinal.{0}) :=
          ih _ hξm (hξm.trans hξ)
        have hright_le : Borst.ord (⋃ l : ℕ+, ⋃ _ : l ≤ a,
            familyS (fundamentalSeq γ l + (l : Ordinal.{0}) + (m + 1 : ℕ) + 1)) ≤
            ((γ + (m : Ordinal.{0}) : Ordinal.{0}) : WithTop Ordinal.{0}) := by
          refine borst_ord_biUnion_Iic_le fun l _ ↦ ?_
          have hlt_γ : fundamentalSeq γ l + (l : Ordinal.{0}) + (m + 1 : ℕ) + 1 < γ := by
            have h1 := IsSuccLimit.add_natCast_lt hlim (fundamentalSeq_add_lt hlim hγlt l) (m + 2)
            simpa [add_assoc, Nat.cast_add_one] using h1
          have hlt_ξ : fundamentalSeq γ l + (l : Ordinal.{0}) + (m + 1 : ℕ) + 1 < ξ :=
            hlt_γ.trans_le (le_self_add.trans_eq hξ_eq)
          have hle_γm : fundamentalSeq γ l + (l : Ordinal.{0}) + (m + 1 : ℕ) + 1 ≤
              γ + (m : Ordinal.{0}) := (hlt_γ.trans_le le_self_add).le
          exact (ih _ hlt_ξ (hlt_ξ.trans hξ)).trans (WithTop.coe_le_coe.2 hle_γm)
        have hbound : Borst.ord (Borst.deriv (familyS ξ) {a}) ≤
            ((γ + (m : Ordinal.{0}) : Ordinal.{0}) : WithTop Ordinal.{0}) := by
          refine (Borst.ord_mono hderiv_sub).trans ?_; rw [Borst.ord_union]
          exact max_le hleft_le hright_le
        exact hbound.trans_lt (WithTop.coe_lt_coe.2 hξm)

/-- **Lemma 3.5** (`arXiv:2007.07416v4`, §3.1): `familyS ξ` is closed upward under the pointwise
finset order `FinsetPointwiseLE`. -/
theorem mem_familyS_of_pointwiseLE {ξ : Ordinal.{0}} (hξ : ξ < ω₁) {σ τ : Finset ℕ+}
    (hle : FinsetPointwiseLE σ τ) (hσ : σ ∈ familyS ξ) : τ ∈ familyS ξ := by
  induction ξ using WellFoundedLT.induction generalizing σ τ with
  | ind ξ ih =>
    rcases lt_or_ge ξ ω with hfin | hinf
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
      rw [mem_familyS_natCast_iff] at hσ ⊢; obtain ⟨hcard, _⟩ := hle
      exact ⟨Finset.card_pos.1 (hcard ▸ hσ.1.card_pos), hcard ▸ hσ.2⟩
    · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
        (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
      have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ := Ordinal.limitPart_add_natPart ξ
      have hγlt : Ordinal.limitPart ξ < ω₁ := (Ordinal.limitPart_le ξ).trans_lt hξ
      have hξ' : Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0}) < ω₁ := by
        simpa [hdecomp] using hξ
      have hσ' : σ ∈ familyS (Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0})) := by
        simpa [hdecomp] using hσ
      rw [mem_familyS_of_omega0_le_iff hlim hξ'] at hσ'
      have hτ_ne : τ.Nonempty := Finset.card_pos.1 (hle.1 ▸ hσ'.1.card_pos)
      have hgoal : τ ∈ familyS (Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0})) := by
        rw [mem_familyS_of_omega0_le_iff hlim hξ']; refine ⟨hτ_ne, ?_⟩
        by_cases hcard : τ.card ≤ Ordinal.natPart ξ + 1
        · exact Or.inl ((tailDrop_eq_empty_iff τ (Ordinal.natPart ξ)).2 hcard)
        · have hlt_τ : Ordinal.natPart ξ + 1 < τ.card := not_le.1 hcard
          have hlt_σ : Ordinal.natPart ξ + 1 < σ.card := hle.1 ▸ hlt_τ
          have hne_σ : tailDrop σ (Ordinal.natPart ξ) ≠ ∅ := by
            rw [ne_eq, tailDrop_eq_empty_iff]; omega
          rcases hσ'.2 with hemp | ⟨l, hl, htd⟩
          · exact absurd hemp hne_σ
          · refine Or.inr ⟨l, hl.trans (nthOrMax_le_of_pointwiseLE hle _), ?_⟩
            have hlt_sub : fundamentalSeq (Ordinal.limitPart ξ) l + (l : Ordinal.{0}) < ξ := by
              simpa [hdecomp] using (fundamentalSeq_add_lt hlim hγlt l).trans_le
                (le_self_add (a := Ordinal.limitPart ξ) (b := (Ordinal.natPart ξ : Ordinal.{0})))
            exact ih _ hlt_sub (hlt_sub.trans hξ) (tailDrop_pointwiseLE hle _) htd
      simpa [hdecomp] using hgoal

/-- **Proposition 3.1** (`arXiv:2007.07416v4`, §3.1): for every countable ordinal `ξ < ω₁`,
`Borst.ord (familyS ξ) = ξ`. -/
@[simp]
theorem ord_familyS {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    Borst.ord (familyS ξ) = (ξ : WithTop Ordinal.{0}) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    refine le_antisymm (ord_familyS_le hξ) ?_
    rcases lt_or_ge ξ ω with hfin | hinf
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
      rw [familyS_natCast, WithTop.coe_natCast]
      exact (Borst.ord_cardLeFamily_eq_of_infinite ℕ+ n).ge
    · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
        (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
      have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ := Ordinal.limitPart_add_natPart ξ
      have hγlt : Ordinal.limitPart ξ < ω₁ := (Ordinal.limitPart_le ξ).trans_lt hξ
      let γ := Ordinal.limitPart ξ; let n := Ordinal.natPart ξ
      have hξ_eq : γ + n = ξ := hdecomp
      cases hn : n with
      | zero =>
        have hγξ : γ = ξ := by simpa [hn] using hξ_eq
        have hk_le : ∀ k : ℕ+, ((fundamentalSeq γ k + (k : Ordinal.{0}) : Ordinal.{0}) :
            WithTop Ordinal.{0}) ≤ Borst.ord (familyS ξ) := by
          intro k
          have hlt_ξ : fundamentalSeq γ k + (k : Ordinal.{0}) < ξ :=
            hγξ ▸ fundamentalSeq_add_lt hlim hγlt k
          rw [← ih _ hlt_ξ (hlt_ξ.trans hξ)]
          refine Borst.ord_le_of_map (· + k) fun σ hσ hσ_ne ↦ ?_
          have hmono : StrictMono (· + k : ℕ+ → ℕ+) := fun a b hab ↦ add_lt_add_left hab k
          have hσ'_mem : σ.image (· + k) ∈ familyS (fundamentalSeq γ k + (k : Ordinal.{0})) :=
            mem_familyS_of_pointwiseLE (hlt_ξ.trans hξ)
              (finsetPointwiseLE_image_of_strictMono hmono
                (fun a ↦ (PNat.lt_add_right a k).le) σ) hσ
          have hσ'_ne : (σ.image (· + k)).Nonempty := hσ_ne.image _
          have hk_lt_min : k < (σ.image (· + k)).min' hσ'_ne := by
            rw [Finset.lt_min'_iff]; intro y hy
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
            exact (PNat.lt_add_right k a).trans_eq (add_comm k a)
          have hins_mem : insert k (σ.image (· + k)) ∈ familyS ξ := by
            rw [← hγξ]
            have hγ0 : γ + (0 : ℕ) < ω₁ := by simpa using hγlt
            have hmem' : insert k (σ.image (· + k)) ∈ familyS (γ + (0 : ℕ)) := by
              rw [mem_familyS_of_omega0_le_iff hlim hγ0]
              refine ⟨⟨k, Finset.mem_insert_self k _⟩, Or.inr ⟨k, ?_, ?_⟩⟩
              · rw [nthOrMax_insert_lt_min'_zero hσ'_ne hk_lt_min]
              · rw [tailDrop_insert_lt_min'_zero hσ'_ne hk_lt_min]; exact hσ'_mem
            simpa using hmem'
          exact ⟨isInclusive_familyS ξ hins_mem hσ'_ne (Finset.subset_insert k _),
            Finset.card_image_of_injective σ hmono.injective⟩
        by_contra hlt; push Not at hlt
        obtain ⟨β, hβξ, hβ⟩ := Borst.ord_lt_coe_iff.1 hlt
        have hsup : ⨆ k : ℕ+, (fundamentalSeq γ k + (k : Ordinal.{0})) ≤ β :=
          Ordinal.iSup_le fun k ↦ WithTop.coe_le_coe.1 ((hk_le k).trans (Borst.ord_le_coe_iff.2 hβ))
        have hsup_eq : ⨆ k : ℕ+, (fundamentalSeq γ k + (k : Ordinal.{0})) = ξ := by
          simpa [γ, hγξ] using iSup_fundamentalSeq_add hlim hγlt
        rw [hsup_eq] at hsup; exact hβξ.not_ge hsup
      | succ m =>
        have hξm : γ + (m : Ordinal.{0}) < ξ := by
          rw [← hξ_eq, hn, Nat.cast_add_one, ← add_assoc]; exact lt_add_one _
        have hξ_succ : γ + ((m + 1 : ℕ) : Ordinal.{0}) < ω₁ := by
          have h1 : γ + ((m + 1 : ℕ) : Ordinal.{0}) = ξ := by rw [← hξ_eq, hn]
          rwa [h1]
        have hderiv_ge : ((γ + (m : Ordinal.{0}) : Ordinal.{0}) : WithTop Ordinal.{0}) ≤
            Borst.ord (Borst.deriv (familyS ξ) {1}) := by
          rw [← ih _ hξm (hξm.trans hξ)]
          refine Borst.ord_le_of_map (· + 1) fun σ hσ hσ_ne ↦ ?_
          have hmono : StrictMono (· + 1 : ℕ+ → ℕ+) := fun a b hab ↦ add_lt_add_left hab 1
          have hσ'_mem : σ.image (· + 1) ∈ familyS (γ + (m : Ordinal.{0})) :=
            mem_familyS_of_pointwiseLE (hξm.trans hξ)
              (finsetPointwiseLE_image_of_strictMono hmono
                (fun a ↦ (PNat.lt_add_right a 1).le) σ) hσ
          have hσ'_ne : (σ.image (· + 1)).Nonempty := hσ_ne.image _
          have h1_lt : 1 < (σ.image (· + 1)).min' hσ'_ne := by
            rw [Finset.lt_min'_iff]; intro y hy
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
            exact (PNat.lt_add_right 1 a).trans_eq (add_comm 1 a)
          have hins : insert 1 (σ.image (· + 1)) ∈ familyS ξ := by
            have hcons := remarkadd_cons (hξm.trans hξ) hσ'_mem h1_lt
            have hξ_succ_eq : γ + (m : Ordinal.{0}) + 1 = ξ := by
              rw [← hξ_eq, hn, Nat.cast_add_one, ← add_assoc]
            rwa [hξ_succ_eq] at hcons
          refine ⟨?_, Finset.card_image_of_injective σ hmono.injective⟩
          rw [Borst.mem_deriv_singleton_iff]
          exact ⟨hσ'_ne, fun hm ↦ h1_lt.not_ge (Finset.min'_le _ _ hm), hins⟩
        have hact : ∃ σ ∈ familyS ξ, σ.Nonempty := by
          refine ⟨{1}, ?_, Finset.singleton_nonempty 1⟩
          rw [← hξ_eq, hn]
          exact remarkadd_infinite hlim hξ_succ (Finset.singleton_nonempty 1) (by simp)
        have hle_sum : ((γ + (m : Ordinal.{0}) : Ordinal.{0}) : WithTop Ordinal.{0}) + 1 ≤
            Borst.ord (familyS ξ) :=
          (add_le_add hderiv_ge le_rfl).trans (Borst.ord_deriv_singleton_add_one_le hact 1)
        have hcoe : ((γ + (m : Ordinal.{0}) : Ordinal.{0}) : WithTop Ordinal.{0}) + 1 =
            (ξ : WithTop Ordinal.{0}) := by
          rw [← WithTop.coe_one, ← WithTop.coe_add, ← hξ_eq, hn, Nat.cast_add_one, ← add_assoc]
        rwa [← hcoe]

/-- **Corollary 2.1** applied to `shiftedFamilyS` (`arXiv:2007.07416v4`, §2, §3.2): for every
countable ordinal `ξ < ω₁`, `Borst.ord (shiftedFamilyS ξ) = ξ`. -/
@[simp]
theorem ord_shiftedFamilyS {ξ : Ordinal.{0}} (hξ : ξ < ω₁) :
    Borst.ord (shiftedFamilyS ξ) = (ξ : WithTop Ordinal.{0}) := by
  have hinj : Function.Injective (fun n : ℕ+ ↦ (n : ℕ) + 2) := fun a b hab ↦
    PNat.coe_inj.1 (Nat.add_right_cancel hab)
  rw [shiftedFamilyS_def, Borst.ord_image_of_injective hinj, ord_familyS hξ]

end Papers.arxiv_2007_07416
