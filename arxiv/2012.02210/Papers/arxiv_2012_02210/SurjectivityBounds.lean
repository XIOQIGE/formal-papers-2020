module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02210.MinEntropySurjectivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Adversary Lower Bound for Surjectivity (`arXiv:2012.02210v3`, §8.2, Lemma 8.5)

This module formalizes Lemma 8.5 of Filmus, Meir, and Tal (`arXiv:2012.02210v3`):

* **Lemma 8.5 (`lemma_surj_amb`, Beame–Machmouchi 2012)**:
  $\mathrm{Adv}_u(\mathrm{Surj}_{[s], 2s-2}) \ge s / 2$ for every $s \ge 2$ over binary inputs.
* **Padding monotonicity (`unweightedAdversary_pad_ge`)** and **explicit binary surjectivity lower
  bound (`surjBool_adversary_lower_bound`)**:
  $\mathrm{Adv}_s(\mathrm{Surj}_n) \ge \mathrm{Adv}_u(\mathrm{Surj}_n) \ge
  \mathrm{surjParamS}(n) / 2$, giving $\mathrm{Adv}_s(\mathrm{Surj}_n) \ge n / (8 \lceil \log_2 n
  \rceil)$
  for every $n \ge 4$.
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset
open scoped BigOperators

/-- **Lemma 8.5** (`lemma:surj-amb`, Beame–Machmouchi 2012, `v019a007.tex:2298-2301`):
for every natural number $s \ge 2$, the unweighted adversary bound of binary-encoded surjectivity
$\mathrm{Surj}_{[s], 2s-2}$ satisfies $\mathrm{Adv}_u(\mathrm{Surj}_{[s], 2s-2}) \ge s / 2$
(hence $\Omega(s)$). -/
theorem lemma_surj_amb {s : ℕ} (hs : 2 ≤ s) :
    have : NeZero s := ⟨by omega⟩
    (s : ℝ) / 2 ≤ unweightedAdversary (surjBits s (2 * s - 2)) := by
  have : NeZero s := ⟨by omega⟩
  let r := 2 * s - 2
  let k₃ := (s - 2) / 4
  let k₁ := k₃
  let k₂ := s - 1 - 2 * k₃
  have hk₃_ub : 4 * k₃ ≤ s - 2 := Nat.mul_div_le (s - 2) 4
  have hk₃_lb : s - 2 < 4 * k₃ + 4 := by
    have := Nat.lt_div_mul_add (a := s - 2) (b := 4) (by norm_num)
    omega
  have hk₂_ge1 : 1 ≤ k₂ := by dsimp [k₂]; omega
  have hsum_sym : 1 + k₁ + k₂ + k₃ = s := by dsimp [k₁, k₂]; omega
  have hsum_pos : k₁ + 2 * k₂ + 3 * k₃ = r := by dsimp [r, k₁, k₂]; omega
  let InB (b : Fin r → Fin s) : Prop :=
    (Finset.univ.filter fun c => symMult b c = 0).card = 1 ∧
    (Finset.univ.filter fun c => symMult b c = 1).card = k₁ ∧
    (Finset.univ.filter fun c => symMult b c = 2).card = k₂ ∧
    (Finset.univ.filter fun c => symMult b c = 3).card = k₃
  let InA (a : Fin r → Fin s) : Prop :=
    (Finset.univ.filter fun c => symMult a c = 1).card = k₁ + 2 ∧
    (Finset.univ.filter fun c => symMult a c = 2).card = k₂ - 1 ∧
    (Finset.univ.filter fun c => symMult a c = 3).card = k₃
  have hA_surj : ∀ a, InA a → surjectivity (Fin s) r a = true := by
    intro a ⟨ha1, ha2, ha3⟩
    rw [surjectivity_eq_true_iff]
    have hd12 : Disjoint (Finset.univ.filter fun c => symMult a c = 1)
        (Finset.univ.filter fun c => symMult a c = 2) :=
      Finset.disjoint_filter.mpr fun _ _ x y => by omega
    have hd12_3 : Disjoint ((Finset.univ.filter fun c => symMult a c = 1) ∪
        (Finset.univ.filter fun c => symMult a c = 2))
        (Finset.univ.filter fun c => symMult a c = 3) :=
      Finset.disjoint_left.mpr fun c hc1 hc2 => by
        rcases Finset.mem_union.mp hc1 with h | h <;>
          have := (Finset.mem_filter.mp h).2 <;> have := (Finset.mem_filter.mp hc2).2 <;> omega
    have heq_u : ((Finset.univ.filter fun c => symMult a c = 1) ∪
        (Finset.univ.filter fun c => symMult a c = 2)) ∪
        (Finset.univ.filter fun c => symMult a c = 3) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
          ha1, ha2, ha3]
        simp; omega)
    intro c
    have hc : c ∈ ((Finset.univ.filter fun c => symMult a c = 1) ∪
        (Finset.univ.filter fun c => symMult a c = 2)) ∪
        (Finset.univ.filter fun c => symMult a c = 3) := by
      rw [heq_u]; exact Finset.mem_univ c
    have hpos : 0 < symMult a c := by
      rcases Finset.mem_union.mp hc with hc12 | hc3
      · rcases Finset.mem_union.mp hc12 with h | h <;>
          have := (Finset.mem_filter.mp h).2 <;> omega
      · have := (Finset.mem_filter.mp hc3).2; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  have hB_not_surj : ∀ b, InB b → surjectivity (Fin s) r b = false := by
    intro b ⟨hb0, _, _, _⟩
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c =>
      symMult b c = 0).card)
    have hm0 : symMult b c₀ = 0 := (Finset.mem_filter.mp hc₀).2
    rw [surjectivity_eq_false_iff]
    intro hsurj
    obtain ⟨j, hj⟩ := hsurj c₀
    have hmem : j ∈ Finset.univ.filter (fun k => b k = c₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_pos.mpr ⟨j, hmem⟩
    rw [symMult_eq_card_filter] at hm0; omega
  let a₀ : Fin r → Fin s := fun j =>
    if h1 : j.val < k₁ + 2 then ⟨j.val, by omega⟩
    else if h2 : j.val < (k₁ + 2) + 2 * (k₂ - 1) then
      ⟨(k₁ + 2) + (j.val - (k₁ + 2)) / 2, by omega⟩
    else
      ⟨(k₁ + 2) + (k₂ - 1) + (j.val - ((k₁ + 2) + 2 * (k₂ - 1))) / 3, by omega⟩
  have ha₀_mult : ∀ c : Fin s,
      symMult a₀ c =
        if c.val < k₁ + 2 then 1
        else if c.val < (k₁ + 2) + (k₂ - 1) then 2
        else 3 := by
    intro c
    rw [symMult_eq_card_filter]
    by_cases hc1 : c.val < k₁ + 2
    · simp only [hc1, ↓reduceIte]
      let j₀ : Fin r := ⟨c.val, by omega⟩
      have heq_f : (Finset.univ.filter fun j : Fin r => a₀ j = c) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, j₀, a₀]
        split_ifs <;> simp only [] <;> omega
      rw [heq_f, Finset.card_singleton]
    · by_cases hc2 : c.val < (k₁ + 2) + (k₂ - 1)
      · simp only [hc1, hc2, ↓reduceIte]
        let base := (k₁ + 2) + 2 * (c.val - (k₁ + 2))
        let j₀ : Fin r := ⟨base, by omega⟩
        let j₁ : Fin r := ⟨base + 1, by omega⟩
        have heq_f : (Finset.univ.filter fun j : Fin r => a₀ j = c) = {j₀, j₁} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, j₀, j₁, base, a₀]
          split_ifs <;> simp only [] <;> omega
        rw [heq_f, Finset.card_pair (by simp [Fin.ext_iff, j₀, j₁, base])]
      · simp only [hc1, hc2, ↓reduceIte]
        let base := (k₁ + 2) + 2 * (k₂ - 1) + 3 * (c.val - ((k₁ + 2) + (k₂ - 1)))
        let j₀ : Fin r := ⟨base, by omega⟩
        let j₁ : Fin r := ⟨base + 1, by omega⟩
        let j₂ : Fin r := ⟨base + 2, by omega⟩
        have heq_f : (Finset.univ.filter fun j : Fin r => a₀ j = c) = {j₀, j₁, j₂} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, j₀, j₁, j₂, base, a₀]
          split_ifs <;> simp only [] <;> omega
        rw [heq_f, Finset.card_insert_of_notMem (by simp [Fin.ext_iff, j₀, j₁, j₂, base]),
          Finset.card_pair (by simp [Fin.ext_iff, j₁, j₂, base])]
  have ha₀_InA : InA a₀ := by
    refine ⟨?_, ?_, ?_⟩
    · let emb1 : Fin (k₁ + 2) ↪ Fin s :=
        ⟨fun t => ⟨t.val, by omega⟩, fun t₁ t₂ h => Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)⟩
      have heq : (Finset.univ.filter fun c : Fin s => symMult a₀ c = 1) =
          (Finset.univ : Finset (Fin (k₁ + 2))).map emb1 := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha₀_mult, Finset.mem_map, emb1]
        constructor
        · intro h; split_ifs at h with h1 _
          · exact ⟨⟨c.val, h1⟩, Fin.ext rfl⟩
          · omega
          · omega
        · rintro ⟨t, rfl⟩
          change (if t.val < k₁ + 2 then 1 else if t.val < (k₁ + 2) + (k₂ - 1) then 2 else 3) = 1
          simp [t.isLt]
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · let emb2 : Fin (k₂ - 1) ↪ Fin s :=
        ⟨fun t => ⟨(k₁ + 2) + t.val, by omega⟩, fun t₁ t₂ h => Fin.ext (by
          have hv : (k₁ + 2) + t₁.val = (k₁ + 2) + t₂.val := congrArg Fin.val h; omega)⟩
      have heq : (Finset.univ.filter fun c : Fin s => symMult a₀ c = 2) =
          (Finset.univ : Finset (Fin (k₂ - 1))).map emb2 := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha₀_mult, Finset.mem_map, emb2]
        constructor
        · intro h; split_ifs at h with h1 h2
          · omega
          · exact ⟨⟨c.val - (k₁ + 2), by omega⟩,
              Fin.ext (by change (k₁ + 2) + (c.val - (k₁ + 2)) = c.val; omega)⟩
          · omega
        · rintro ⟨t, rfl⟩
          change (if (k₁ + 2) + t.val < k₁ + 2 then 1
            else if (k₁ + 2) + t.val < (k₁ + 2) + (k₂ - 1) then 2 else 3) = 2
          have h1 : ¬ ((k₁ + 2) + t.val < k₁ + 2) := by omega
          have h2 : (k₁ + 2) + t.val < (k₁ + 2) + (k₂ - 1) := by omega
          simp [h1, h2]
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · let emb3 : Fin k₃ ↪ Fin s :=
        ⟨fun t => ⟨(k₁ + 2) + (k₂ - 1) + t.val, by omega⟩, fun t₁ t₂ h => Fin.ext (by
          have hv : (k₁ + 2) + (k₂ - 1) + t₁.val = (k₁ + 2) + (k₂ - 1) + t₂.val :=
            congrArg Fin.val h
          omega)⟩
      have heq : (Finset.univ.filter fun c : Fin s => symMult a₀ c = 3) =
          (Finset.univ : Finset (Fin k₃)).map emb3 := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha₀_mult, Finset.mem_map, emb3]
        constructor
        · intro h; split_ifs at h with h1 h2
          · omega
          · omega
          · exact ⟨⟨c.val - ((k₁ + 2) + (k₂ - 1)), by omega⟩,
              Fin.ext (by
                change (k₁ + 2) + (k₂ - 1) + (c.val - ((k₁ + 2) + (k₂ - 1))) = c.val; omega)⟩
        · rintro ⟨t, rfl⟩
          change (if (k₁ + 2) + (k₂ - 1) + t.val < k₁ + 2 then 1
            else if (k₁ + 2) + (k₂ - 1) + t.val < (k₁ + 2) + (k₂ - 1) then 2 else 3) = 3
          have h1 : ¬ ((k₁ + 2) + (k₂ - 1) + t.val < k₁ + 2) := by omega
          have h2 : ¬ ((k₁ + 2) + (k₂ - 1) + t.val < (k₁ + 2) + (k₂ - 1)) := by omega
          simp [h1, h2]
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hB_to_A : ∀ b, InB b → ∀ (j : Fin r) (c₀ : Fin s),
      symMult b c₀ = 0 → symMult b (b j) = 2 → InA (Function.update b j c₀) := by
    intro b ⟨hb0, hb1, hb2, hb3⟩ j c₀ hc₀0 hbj2
    have hc₀_ne : c₀ ≠ b j := fun h => by rw [h, hbj2] at hc₀0; omega
    have hall_0123 : ∀ c : Fin s,
        symMult b c = 0 ∨ symMult b c = 1 ∨ symMult b c = 2 ∨ symMult b c = 3 := by
      let F0 := Finset.univ.filter fun c => symMult b c = 0
      let F1 := Finset.univ.filter fun c => symMult b c = 1
      let F2 := Finset.univ.filter fun c => symMult b c = 2
      let F3 := Finset.univ.filter fun c => symMult b c = 3
      have hd01 : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ x y => by omega
      have hd01_2 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun c hc1 hc2 => by
        rcases Finset.mem_union.mp hc1 with h | h <;>
          have := (Finset.mem_filter.mp h).2 <;> have := (Finset.mem_filter.mp hc2).2 <;> omega
      have hd012_3 : Disjoint ((F0 ∪ F1) ∪ F2) F3 := Finset.disjoint_left.mpr fun c hc1 hc2 => by
        rcases Finset.mem_union.mp hc1 with hc01 | h2
        · rcases Finset.mem_union.mp hc01 with h | h <;>
            have := (Finset.mem_filter.mp h).2 <;> have := (Finset.mem_filter.mp hc2).2 <;> omega
        · have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp hc2).2; omega
      have heq_u : ((F0 ∪ F1) ∪ F2) ∪ F3 = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
            Finset.card_union_of_disjoint hd01, hb0, hb1, hb2, hb3]
          simp; omega)
      intro c
      have hc : c ∈ ((F0 ∪ F1) ∪ F2) ∪ F3 := by rw [heq_u]; exact Finset.mem_univ c
      rcases Finset.mem_union.mp hc with hc012 | hc3
      · rcases Finset.mem_union.mp hc012 with hc01 | hc2
        · rcases Finset.mem_union.mp hc01 with h | h
          · exact .inl (Finset.mem_filter.mp h).2
          · exact .inr (.inl (Finset.mem_filter.mp h).2)
        · exact .inr (.inr (.inl (Finset.mem_filter.mp hc2).2))
      · exact .inr (.inr (.inr (Finset.mem_filter.mp hc3).2))
    have hf1 : (Finset.univ.filter fun c => symMult (Function.update b j c₀) c = 1) =
        insert c₀ (insert (b j) (Finset.univ.filter fun c => symMult b c = 1)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        symMult_update b j hc₀_ne c]
      by_cases h1 : c = c₀
      · subst h1; simp [hc₀0]
      · by_cases h2 : c = b j
        · subst h2; simp [h1, hbj2]
        · simp [h1, h2]
    have hf2 : (Finset.univ.filter fun c => symMult (Function.update b j c₀) c = 2) =
        (Finset.univ.filter fun c => symMult b c = 2).erase (b j) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        symMult_update b j hc₀_ne c]
      by_cases h1 : c = c₀
      · subst h1; simp [hc₀0, hc₀_ne]
      · by_cases h2 : c = b j
        · subst h2; simp [h1, hbj2]
        · rcases hall_0123 c with h | h | h | h <;> simp [h1, h2, h]
    have hf3 : (Finset.univ.filter fun c => symMult (Function.update b j c₀) c = 3) =
        Finset.univ.filter fun c => symMult b c = 3 := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, symMult_update b j hc₀_ne c]
      by_cases h1 : c = c₀
      · subst h1; simp [hc₀0]
      · by_cases h2 : c = b j
        · subst h2; simp [h1, hbj2]
        · simp [h1, h2]
    refine ⟨?_, ?_, by rw [hf3, hb3]⟩
    · rw [hf1, Finset.card_insert_of_notMem (by simp [hc₀_ne, hc₀0]),
        Finset.card_insert_of_notMem (by simp [hbj2]), hb1]
    · rw [hf2, Finset.card_erase_of_mem (by simp [hbj2]), hb2]
  have hA_to_B : ∀ a, InA a → ∀ (j : Fin r) (c₁ : Fin s),
      symMult a (a j) = 1 → symMult a c₁ = 1 → c₁ ≠ a j →
      let b := Function.update a j c₁
      InB b ∧ symMult b (a j) = 0 ∧ symMult b (b j) = 2 ∧ a = Function.update b j (a j) := by
    intro a ⟨ha1, ha2, ha3⟩ j c₁ haj1 hc₁1 hne_c
    dsimp only
    let b := Function.update a j c₁
    have hall_123 : ∀ c : Fin s, symMult a c = 1 ∨ symMult a c = 2 ∨ symMult a c = 3 := by
      let F1 := Finset.univ.filter fun c => symMult a c = 1
      let F2 := Finset.univ.filter fun c => symMult a c = 2
      let F3 := Finset.univ.filter fun c => symMult a c = 3
      have hd12 : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ x y => by omega
      have hd12_3 : Disjoint (F1 ∪ F2) F3 := Finset.disjoint_left.mpr fun c hc1 hc2 => by
        rcases Finset.mem_union.mp hc1 with h | h <;>
          have := (Finset.mem_filter.mp h).2 <;> have := (Finset.mem_filter.mp hc2).2 <;> omega
      have heq_u : (F1 ∪ F2) ∪ F3 = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
            ha1, ha2, ha3]; simp; omega)
      intro c
      have hc : c ∈ (F1 ∪ F2) ∪ F3 := by rw [heq_u]; exact Finset.mem_univ c
      rcases Finset.mem_union.mp hc with hc12 | hc3
      · rcases Finset.mem_union.mp hc12 with h | h
        · exact .inl (Finset.mem_filter.mp h).2
        · exact .inr (.inl (Finset.mem_filter.mp h).2)
      · exact .inr (.inr (Finset.mem_filter.mp hc3).2)
    have hf0 : (Finset.univ.filter fun c => symMult b c = 0) = {a j} := by
      ext c
      simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        symMult_update a j hne_c c]
      by_cases h1 : c = c₁
      · subst h1; simp [hne_c, hc₁1]
      · by_cases h2 : c = a j
        · subst h2; simp [h1, haj1]
        · rcases hall_123 c with h | h | h <;> simp [h1, h2, h]
    have hf1 : (Finset.univ.filter fun c => symMult b c = 1) =
        ((Finset.univ.filter fun c => symMult a c = 1).erase c₁).erase (a j) := by
      ext c
      simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        symMult_update a j hne_c c]
      by_cases h1 : c = c₁
      · subst h1; simp [hc₁1]
      · by_cases h2 : c = a j
        · subst h2; simp [h1, haj1]
        · simp [h1, h2]
    have hf2 : (Finset.univ.filter fun c => symMult b c = 2) =
        insert c₁ (Finset.univ.filter fun c => symMult a c = 2) := by
      ext c
      simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        symMult_update a j hne_c c]
      by_cases h1 : c = c₁
      · subst h1; simp [hc₁1]
      · by_cases h2 : c = a j
        · subst h2; simp [h1, haj1]
        · simp [h1, h2]
    have hf3 : (Finset.univ.filter fun c => symMult b c = 3) =
        Finset.univ.filter fun c => symMult a c = 3 := by
      ext c
      simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, symMult_update a j hne_c c]
      by_cases h1 : c = c₁
      · subst h1; simp [hc₁1]
      · by_cases h2 : c = a j
        · subst h2; simp [h1, haj1]
        · simp [h1, h2]
    refine ⟨⟨by rw [hf0, Finset.card_singleton], ?_, ?_, by rw [hf3, ha3]⟩, ?_, ?_, ?_⟩
    · rw [hf1, Finset.card_erase_of_mem (by simp [hne_c.symm, haj1]),
        Finset.card_erase_of_mem (by simp [hc₁1]), ha1]; omega
    · rw [hf2, Finset.card_insert_of_notMem (by simp [hc₁1]), ha2]; omega
    · simp [symMult_update a j hne_c (a j), hne_c.symm, haj1]
    · rw [Function.update_self j c₁ a]
      simp [symMult_update a j hne_c c₁, hc₁1]
    · funext k; by_cases hk : k = j <;> simp [hk]
  let encStr (w : Fin r → Fin s) : Cslib.BitString (r * Nat.clog 2 s) :=
    fun u => encSymbol s (w (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2
  have hinj_encSym : Function.Injective (encSymbol s) :=
    Function.LeftInverse.injective decodeSymbol_encSymbol
  have hinj_encStr : Function.Injective encStr := by
    intro w₁ w₂ heq
    funext j
    apply hinj_encSym
    funext c
    have h := congrFun heq (finProdFinEquiv (j, c))
    dsimp only [encStr] at h
    rwa [Equiv.symm_apply_apply] at h
  have hsurjBits_encStr : ∀ w : Fin r → Fin s,
      surjBits s r (encStr w) = surjectivity (Fin s) r w := by
    intro w
    rw [surjBits_apply]
    congr 1; funext j
    dsimp only [encStr]
    simp only [Equiv.symm_apply_apply]
    exact decodeSymbol_encSymbol (w j)
  let A_sym := Finset.univ.filter InA
  let B_sym := Finset.univ.filter InB
  let R_sym : Finset ((Fin r → Fin s) × (Fin r → Fin s)) :=
    Finset.univ.filter fun q =>
      InA q.1 ∧ InB q.2 ∧ ∃ (j : Fin r) (c₀ : Fin s),
        symMult q.2 c₀ = 0 ∧ symMult q.2 (q.2 j) = 2 ∧ q.1 = Function.update q.2 j c₀
  let A_bin := A_sym.map ⟨encStr, hinj_encStr⟩
  let B_bin := B_sym.map ⟨encStr, hinj_encStr⟩
  let R_bin := R_sym.map ⟨fun q => (encStr q.1, encStr q.2),
    fun q₁ q₂ h => Prod.ext (hinj_encStr (Prod.mk.inj h).1) (hinj_encStr (Prod.mk.inj h).2)⟩
  have hmemA : ∀ x, x ∈ A_bin ↔ ∃ a ∈ A_sym, encStr a = x := fun x => by simp [A_bin]
  have hmemB : ∀ y, y ∈ B_bin ↔ ∃ b ∈ B_sym, encStr b = y := fun y => by simp [B_bin]
  have hmemR : ∀ p, p ∈ R_bin ↔ ∃ q ∈ R_sym, (encStr q.1, encStr q.2) = p := fun _ =>
    Finset.mem_map
  have hA_ne : A_sym.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_InA⟩⟩
  have hB_ne : B_sym.Nonempty := by
    let j0 : Fin r := ⟨0, by dsimp [r]; omega⟩
    let j1 : Fin r := ⟨1, by dsimp [r]; omega⟩
    have haj0 : symMult a₀ (a₀ j0) = 1 := by
      rw [ha₀_mult]; have : (a₀ j0).val = 0 := by simp [a₀, j0]
      rw [this]; simp
    have haj1 : symMult a₀ (a₀ j1) = 1 := by
      rw [ha₀_mult]; have : (a₀ j1).val = 1 := by simp [a₀, j1]
      rw [this]; simp
    have hne01 : a₀ j1 ≠ a₀ j0 := by simp [a₀, j0, j1, Fin.ext_iff]
    obtain ⟨hb_wit, _, _, _⟩ := hA_to_B a₀ ha₀_InA j0 (a₀ j1) haj0 haj1 hne01
    exact ⟨Function.update a₀ j0 (a₀ j1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_wit⟩⟩
  have hAbin_ne : A_bin.Nonempty := hA_ne.map
  have hBbin_ne : B_bin.Nonempty := hB_ne.map
  have hvalid : IsValidAdvTriple (surjBits s r) A_bin B_bin R_bin := by
    refine ⟨?_, ?_, ?_, hAbin_ne, hBbin_ne⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := (hmemA x).mp hx
      rw [hsurjBits_encStr]
      exact hA_surj a (Finset.mem_filter.mp ha).2
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := (hmemB y).mp hy
      rw [hsurjBits_encStr]
      exact hB_not_surj b (Finset.mem_filter.mp hb).2
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := (hmemR p).mp hp
      obtain ⟨hqA, hqB, -⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨(hmemA _).mpr ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqA⟩, rfl⟩,
        (hmemB _).mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩, rfl⟩⟩
  have hm0_ge : 2 * k₂ ≤ advM0 B_bin hBbin_ne R_bin := by
    rw [advM0_eq_inf']
    refine (Finset.le_inf'_iff hBbin_ne _).mpr fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    have hbB : InB b := (Finset.mem_filter.mp hb).2
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hbB.1
    have hc₀_mem : c₀ ∈ Finset.univ.filter (fun c => symMult b c = 0) := by
      rw [hc₀]; exact Finset.mem_singleton_self c₀
    have hc₀0 : symMult b c₀ = 0 := (Finset.mem_filter.mp hc₀_mem).2
    let J₂ := Finset.univ.filter fun j : Fin r => symMult b (b j) = 2
    have hJ₂_card : J₂.card = 2 * k₂ := by
      have hsum := sum_symMult_filter b (fun c => symMult b c = 2)
      have hc : ∑ c ∈ Finset.univ.filter (fun c => symMult b c = 2), symMult b c =
          (Finset.univ.filter fun c => symMult b c = 2).card * 2 :=
        (Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2).trans (by simp)
      dsimp only [J₂]; rw [hsum, hc, hbB.2.2.1]; ring
    rw [← hJ₂_card]
    refine Finset.card_le_card_of_injOn (fun j => (encStr (Function.update b j c₀), encStr b))
      (fun j hj => ?_) (fun j₁ hj₁ j₂ _ heq => ?_)
    · have hbj2 : symMult b (b j) = 2 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨(Function.update b j c₀, b),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_to_A b hbB j c₀ hc₀0 hbj2, hbB,
          j, c₀, hc₀0, hbj2, rfl⟩, rfl⟩, rfl⟩
    · by_contra hne
      have h1 := congrFun (hinj_encStr (Prod.mk.inj heq).1) j₁
      simp only [Function.update_self, Function.update_of_ne hne] at h1
      have hbj2 : symMult b (b j₁) = 2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
      rw [← h1, hc₀0] at hbj2; omega
  have hm1_ge : (k₁ + 2) * (k₁ + 1) ≤ advM1 A_bin hAbin_ne R_bin := by
    rw [advM1_eq_inf']
    refine (Finset.le_inf'_iff hAbin_ne _).mpr fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    have haA : InA a := (Finset.mem_filter.mp ha).2
    let C₁ := Finset.univ.filter fun c : Fin s => symMult a c = 1
    let J₁ := Finset.univ.filter fun j : Fin r => symMult a (a j) = 1
    have hC₁_card : C₁.card = k₁ + 2 := haA.1
    have hJ₁_card : J₁.card = k₁ + 2 := by
      have hsum := sum_symMult_filter a (fun c => symMult a c = 1)
      have hc : ∑ c ∈ Finset.univ.filter (fun c => symMult a c = 1), symMult a c =
          (Finset.univ.filter fun c => symMult a c = 1).card :=
        (Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2).trans (by simp)
      dsimp only [J₁]; rw [hsum, hc, haA.1]
    let P_pairs := (J₁ ×ˢ C₁).filter fun p => p.2 ≠ a p.1
    have hP_card : P_pairs.card = (k₁ + 2) * (k₁ + 1) := by
      have hbi : P_pairs = J₁.biUnion fun j =>
          (C₁.erase (a j)).map ⟨fun c₁ => (j, c₁), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨j, c₁⟩
        simp only [P_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map, Finset.mem_erase]
        exact ⟨fun ⟨⟨hj, hc₁⟩, hne⟩ => ⟨j, hj, c₁, ⟨hne, hc₁⟩, rfl⟩,
          fun ⟨j', hj', c₁', ⟨hne, hc₁'⟩, hp⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact ⟨⟨hj', hc₁'⟩, hne⟩⟩
      rw [hbi, Finset.card_biUnion]
      · have hterm : ∀ j ∈ J₁,
            ((C₁.erase (a j)).map ⟨fun c₁ => (j, c₁), fun _ _ h => (Prod.mk.inj h).2⟩).card =
              k₁ + 1 := by
          intro j hj
          have hajC : a j ∈ C₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          rw [Finset.card_map, Finset.card_erase_of_mem hajC, hC₁_card]; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hJ₁_card, smul_eq_mul]
      · intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, -, rfl⟩ := hp1; obtain ⟨_, -, hp⟩ := hp2
        exact (Prod.mk.inj hp).1.symm
    rw [← hP_card]
    refine Finset.card_le_card_of_injOn (fun p => (encStr a, encStr (Function.update a p.1 p.2)))
      (fun ⟨j, c₁⟩ hp => ?_) (fun ⟨j₁, c₁⟩ hp₁ ⟨j₂, c₂⟩ _ heq => ?_)
    · have hp' : (j ∈ J₁ ∧ c₁ ∈ C₁) ∧ c₁ ≠ a j := by simpa [P_pairs] using hp
      obtain ⟨hB', hm0, hm2, hrec⟩ := hA_to_B a haA j c₁
        (Finset.mem_filter.mp hp'.1.1).2 (Finset.mem_filter.mp hp'.1.2).2 hp'.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨(a, Function.update a j c₁),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haA, hB', j, a j, hm0, hm2, hrec⟩, rfl⟩, rfl⟩
    · have hp₁' : (j₁ ∈ J₁ ∧ c₁ ∈ C₁) ∧ c₁ ≠ a j₁ := by
        simpa [P_pairs] using Finset.mem_coe.mp hp₁
      have hb_eq := hinj_encStr (Prod.mk.inj heq).2
      have hj_eq : j₁ = j₂ := by_contra fun hne_j => by
        have := congrFun hb_eq j₁
        simp only [Function.update_self, Function.update_of_ne hne_j] at this
        exact hp₁'.2 this
      subst hj_eq
      exact Prod.ext rfl (by simpa using congrFun hb_eq j₁)
  have hL0_le : advL0 B_bin R_bin ≤ 1 := by
    rw [advL0_le_iff]
    intro y _ u
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
    obtain ⟨hp₁R, hdiff₁, rfl⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂R, hdiff₂, hp₂y⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨q₁, hq₁, heq₁⟩ := (hmemR p₁).mp hp₁R
    obtain ⟨q₂, hq₂, heq₂⟩ := (hmemR p₂).mp hp₂R
    have hq₁₂_2 : q₁.2 = q₂.2 :=
      hinj_encStr ((Prod.mk.inj heq₁).2.trans (hp₂y.symm.trans (Prod.mk.inj heq₂).2.symm))
    obtain ⟨_, hq₁B, j₁, c₁, hc₁0, _, hq₁_eq⟩ := (Finset.mem_filter.mp hq₁).2
    obtain ⟨_, _, j₂, c₂, hc₂0, _, hq₂_eq⟩ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hq₁B.1
    have hc₁_eq : c₁ = c₀ := by
      have hm : c₁ ∈ Finset.univ.filter (fun c => symMult q₁.2 c = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁0⟩
      rw [hc₀] at hm; exact Finset.mem_singleton.mp hm
    have hc₂_eq : c₂ = c₀ := by
      have hm : c₂ ∈ Finset.univ.filter (fun c => symMult q₁.2 c = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁₂_2 ▸ hc₂0⟩
      rw [hc₀] at hm; exact Finset.mem_singleton.mp hm
    let j_u := (finProdFinEquiv.symm u).1
    have hj₁_eq : j₁ = j_u := by_contra fun hne => hdiff₁ (by
      rw [← (Prod.mk.inj heq₁).1, ← (Prod.mk.inj heq₁).2]
      dsimp only [encStr]
      rw [hq₁_eq, Function.update_of_ne (Ne.symm hne)])
    have hj₂_eq : j₂ = j_u := by_contra fun hne => hdiff₂ (by
      rw [← (Prod.mk.inj heq₂).1, ← (Prod.mk.inj heq₂).2]
      dsimp only [encStr]
      rw [hq₂_eq, Function.update_of_ne (Ne.symm hne)])
    subst hc₁_eq hc₂_eq hj₁_eq hj₂_eq
    have hq₁₂_1 : q₁.1 = q₂.1 := by rw [hq₁_eq, hq₂_eq, hq₁₂_2]
    rw [← heq₁, ← heq₂, hq₁₂_1, hq₁₂_2]
  have hL1_le : advL1 A_bin R_bin ≤ k₁ + 1 := by
    rw [advL1_le_iff]
    intro x hx u
    obtain ⟨a, ha, rfl⟩ := (hmemA x).mp hx
    have haA : InA a := (Finset.mem_filter.mp ha).2
    let j_u := (finProdFinEquiv.symm u).1
    let C₁ := Finset.univ.filter fun c : Fin s => symMult a c = 1
    have hC₁_card : C₁.card = k₁ + 2 := haA.1
    by_cases haju : a j_u ∈ C₁
    · have hsub_img : (R_bin.filter fun p => p.1 u ≠ p.2 u ∧ p.1 = encStr a) ⊆
          (C₁.erase (a j_u)).image (fun c₁ => (encStr a, encStr (Function.update a j_u c₁))) := by
        intro p hp
        obtain ⟨hpR, hdiff, hp1⟩ := Finset.mem_filter.mp hp
        obtain ⟨q, hq, rfl⟩ := (hmemR p).mp hpR
        have hq1a : q.1 = a := hinj_encStr hp1
        subst hq1a
        obtain ⟨_, _, j', c₀, hc₀0, hbj2, ha_eq⟩ := (Finset.mem_filter.mp hq).2
        have hj' : j' = j_u := by_contra fun hne => hdiff (by
          dsimp only [encStr]; rw [ha_eq, Function.update_of_ne (Ne.symm hne)])
        subst j'
        have haj_c₀ : q.1 j_u = c₀ := by rw [ha_eq]; simp
        subst haj_c₀
        have hne_c : q.1 j_u ≠ q.2 j_u := fun heq_c => hdiff (by dsimp only [encStr]; rw [heq_c])
        have hm_bj : symMult q.1 (q.2 j_u) = 1 := by
          rw [ha_eq, symMult_update q.2 j_u hne_c (q.2 j_u)]
          simp [hne_c.symm, hbj2]
        have hb_eq : q.2 = Function.update q.1 j_u (q.2 j_u) := by
          funext k; by_cases hk : k = j_u
          · subst hk; simp
          · rw [ha_eq, Function.update_of_ne hk, Function.update_of_ne hk]
        exact Finset.mem_image.mpr ⟨q.2 j_u,
          Finset.mem_erase.mpr ⟨hne_c.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_bj⟩⟩,
          Prod.ext rfl (congrArg encStr hb_eq.symm)⟩
      calc (R_bin.filter fun p => p.1 u ≠ p.2 u ∧ p.1 = encStr a).card
          ≤ ((C₁.erase (a j_u)).image
              (fun c₁ => (encStr a, encStr (Function.update a j_u c₁)))).card :=
            Finset.card_le_card hsub_img
        _ ≤ (C₁.erase (a j_u)).card := Finset.card_image_le
        _ = k₁ + 1 := by rw [Finset.card_erase_of_mem haju, hC₁_card]; omega
    · have hemp : (R_bin.filter fun p => p.1 u ≠ p.2 u ∧ p.1 = encStr a) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hpR hdiff hp1
        obtain ⟨q, hq, rfl⟩ := (hmemR p).mp hpR
        have hq1a : q.1 = a := hinj_encStr hp1
        subst hq1a
        obtain ⟨_, _, j', c₀, hc₀0, hbj2, ha_eq⟩ := (Finset.mem_filter.mp hq).2
        have hj' : j' = j_u := by_contra fun hne => hdiff (by
          dsimp only [encStr]; rw [ha_eq, Function.update_of_ne (Ne.symm hne)])
        subst j'
        have hc₀_ne : c₀ ≠ q.2 j_u := fun h => by rw [h, hbj2] at hc₀0; omega
        have hm1 : symMult q.1 (q.1 j_u) = 1 := by
          have haj_c₀ : q.1 j_u = c₀ := by rw [ha_eq]; simp
          rw [haj_c₀, ha_eq, symMult_update q.2 j_u hc₀_ne c₀]; simp [hc₀0]
        exact haju (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)
      rw [hemp, Finset.card_empty]; omega
  obtain ⟨x₀, hx₀⟩ := hvalid.2.2.2.1
  have hk12_pos : 1 ≤ (k₁ + 2) * (k₁ + 1) := Nat.mul_pos (by omega) (by omega)
  have hRx₀ : 1 ≤ (R_bin.filter fun p => p.1 = x₀).card :=
    hk12_pos.trans (hm1_ge.trans (Finset.inf'_le _ hx₀))
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hRx₀
  have hp₀R : p₀ ∈ R_bin := (Finset.mem_filter.mp hp₀).1
  have hp₀AB := hvalid.2.2.1 p₀ hp₀R
  have hne_p₀ : p₀.1 ≠ p₀.2 := fun heq =>
    Bool.noConfusion ((hvalid.1 p₀.1 hp₀AB.1).symm.trans (heq ▸ hvalid.2.1 p₀.2 hp₀AB.2))
  obtain ⟨u₀, hu₀⟩ : ∃ u, p₀.1 u ≠ p₀.2 u := by
    by_contra hall; push Not at hall; exact hne_p₀ (funext hall)
  have hL0_pos : 1 ≤ advL0 B_bin R_bin := one_le_advL0_of_mem hp₀R hp₀AB.2 hu₀
  have hL1_pos : 1 ≤ advL1 A_bin R_bin := one_le_advL1_of_mem hp₀R hp₀AB.1 hu₀
  refine (?_ : (s : ℝ) / 2 ≤ unweightedAdvScore A_bin B_bin hAbin_ne hBbin_ne R_bin).trans
    (le_unweightedAdversary hvalid)
  rw [unweightedAdvScore_eq]
  have hsq_s : (s : ℝ) / 2 = Real.sqrt ((s : ℝ) ^ 2 / 4) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg s),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq_s]
  refine Real.sqrt_le_sqrt ?_
  have hden_pos : (0 : ℝ) < (advL0 B_bin R_bin : ℝ) * advL1 A_bin R_bin := by
    have : 1 ≤ advL0 B_bin R_bin * advL1 A_bin R_bin := Nat.mul_pos hL0_pos hL1_pos
    exact_mod_cast this
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]
  have h2k₂_ge : s ≤ 2 * k₂ := by dsimp [k₂]; omega
  have h4k₁_ge : s ≤ 4 * (k₁ + 2) := by dsimp [k₁]; omega
  have hnat_ineq : s ^ 2 * (advL0 B_bin R_bin * advL1 A_bin R_bin) ≤
      (advM0 B_bin hBbin_ne R_bin * advM1 A_bin hAbin_ne R_bin) * 4 := by
    calc s ^ 2 * (advL0 B_bin R_bin * advL1 A_bin R_bin)
        ≤ s ^ 2 * (1 * (k₁ + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hL0_le hL1_le)
      _ = (s * s) * (k₁ + 1) := by ring
      _ ≤ ((2 * k₂) * (4 * (k₁ + 2))) * (k₁ + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2k₂_ge h4k₁_ge)
      _ = ((2 * k₂) * ((k₁ + 2) * (k₁ + 1))) * 4 := by ring
      _ ≤ (advM0 B_bin hBbin_ne R_bin * advM1 A_bin hAbin_ne R_bin) * 4 :=
          Nat.mul_le_mul_right 4 (Nat.mul_le_mul hm0_ge hm1_ge)
  exact_mod_cast hnat_ineq

/-- Padding a Boolean function with unused coordinates can only preserve or increase
`unweightedAdversary`. -/
theorem unweightedAdversary_pad_ge {m n : ℕ} (hm : m ≤ n) (g : BoolFun m) :
    unweightedAdversary g ≤ unweightedAdversary (fun x : Cslib.BitString n =>
      g (fun u => x (Fin.castLE hm u))) := by
  classical
  by_cases hg : IsConstant g
  · rw [unweightedAdversary_eq_zero_of_isConstant hg]
    exact unweightedAdversary_nonneg _
  · obtain ⟨A, B, R, h, heq, -⟩ := exists_attains_unweightedAdversary hg
    rw [heq]
    let pad (w : Cslib.BitString m) : Cslib.BitString n :=
      fun i => if hi : i.val < m then w ⟨i.val, hi⟩ else false
    have hpad_proj : ∀ w : Cslib.BitString m, (fun u => pad w (Fin.castLE hm u)) = w :=
      fun w => funext fun u => by simp [pad, u.isLt]
    have hinj_pad : Function.Injective pad := fun w₁ w₂ heq_p => by
      rw [← hpad_proj w₁, ← hpad_proj w₂, heq_p]
    let A' := A.map ⟨pad, hinj_pad⟩
    let B' := B.map ⟨pad, hinj_pad⟩
    let R' := R.map ⟨fun q => (pad q.1, pad q.2),
      fun q₁ q₂ h => Prod.ext (hinj_pad (Prod.mk.inj h).1) (hinj_pad (Prod.mk.inj h).2)⟩
    have hmemA' : ∀ x, x ∈ A' ↔ ∃ a ∈ A, pad a = x := fun x => by simp [A']
    have hmemB' : ∀ y, y ∈ B' ↔ ∃ b ∈ B, pad b = y := fun y => by simp [B']
    have hmemR' : ∀ p, p ∈ R' ↔ ∃ q ∈ R, (pad q.1, pad q.2) = p := fun _ => Finset.mem_map
    have hvalid' : IsValidAdvTriple (fun x => g (fun u => x (Fin.castLE hm u))) A' B' R' := by
      refine ⟨?_, ?_, ?_, h.2.2.2.1.map, h.2.2.2.2.map⟩
      · intro x hx; obtain ⟨a, ha, rfl⟩ := (hmemA' x).mp hx
        dsimp only; rw [hpad_proj]; exact h.1 a ha
      · intro y hy; obtain ⟨b, hb, rfl⟩ := (hmemB' y).mp hy
        dsimp only; rw [hpad_proj]; exact h.2.1 b hb
      · intro p hp; obtain ⟨q, hq, rfl⟩ := (hmemR' p).mp hp
        exact ⟨(hmemA' _).mpr ⟨q.1, (h.2.2.1 q hq).1, rfl⟩,
          (hmemB' _).mpr ⟨q.2, (h.2.2.1 q hq).2, rfl⟩⟩
    refine (?_ : unweightedAdvScore A B h.2.2.2.1 h.2.2.2.2 R ≤
      unweightedAdvScore A' B' hvalid'.2.2.2.1 hvalid'.2.2.2.2 R').trans
      (le_unweightedAdversary hvalid')
    have hm1_eq : advM1 A' hvalid'.2.2.2.1 R' = advM1 A h.2.2.2.1 R := by
      have hmap1 : ∀ a : Cslib.BitString m,
          (R'.filter fun p => p.1 = pad a).card = (R.filter fun q => q.1 = a).card := by
        intro a
        have heq_f : R'.filter (fun p => p.1 = pad a) =
            (R.filter fun q => q.1 = a).map ⟨fun q => (pad q.1, pad q.2),
              fun q₁ q₂ h => Prod.ext (hinj_pad (Prod.mk.inj h).1)
                (hinj_pad (Prod.mk.inj h).2)⟩ := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_map, R']
          exact ⟨fun ⟨⟨q, hqR, hqp⟩, hxa⟩ => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
              exact ⟨q, ⟨hqR, hinj_pad hxa⟩, rfl⟩,
            fun ⟨q, ⟨hqR, hqa⟩, hqp⟩ => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
              exact ⟨⟨q, hqR, rfl⟩, congrArg pad hqa⟩⟩
        rw [heq_f, Finset.card_map]
      rw [advM1_eq_inf', advM1_eq_inf']
      refine le_antisymm ?_ ?_
      · refine (Finset.le_inf'_iff _ _).mpr fun a ha => ?_
        exact (Finset.inf'_le _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)).trans_eq (hmap1 a)
      · refine (Finset.le_inf'_iff _ _).mpr fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.inf'_le _ ha).trans_eq (hmap1 a).symm
    have hm0_eq : advM0 B' hvalid'.2.2.2.2 R' = advM0 B h.2.2.2.2 R := by
      have hmap0 : ∀ b : Cslib.BitString m,
          (R'.filter fun p => p.2 = pad b).card = (R.filter fun q => q.2 = b).card := by
        intro b
        have heq_f : R'.filter (fun p => p.2 = pad b) =
            (R.filter fun q => q.2 = b).map ⟨fun q => (pad q.1, pad q.2),
              fun q₁ q₂ h => Prod.ext (hinj_pad (Prod.mk.inj h).1)
                (hinj_pad (Prod.mk.inj h).2)⟩ := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_map, R']
          exact ⟨fun ⟨⟨q, hqR, hqp⟩, hyb⟩ => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
              exact ⟨q, ⟨hqR, hinj_pad hyb⟩, rfl⟩,
            fun ⟨q, ⟨hqR, hqb⟩, hqp⟩ => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
              exact ⟨⟨q, hqR, rfl⟩, congrArg pad hqb⟩⟩
        rw [heq_f, Finset.card_map]
      rw [advM0_eq_inf', advM0_eq_inf']
      refine le_antisymm ?_ ?_
      · refine (Finset.le_inf'_iff _ _).mpr fun b hb => ?_
        exact (Finset.inf'_le _ (Finset.mem_map.mpr ⟨b, hb, rfl⟩)).trans_eq (hmap0 b)
      · refine (Finset.le_inf'_iff _ _).mpr fun y hy => ?_
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.inf'_le _ hb).trans_eq (hmap0 b).symm
    have hL1_le : advL1 A' R' ≤ advL1 A R := by
      rw [advL1_le_iff]
      intro x hx i
      obtain ⟨a, ha, rfl⟩ := (hmemA' x).mp hx
      by_cases hi : i.val < m
      · let u : Fin m := ⟨i.val, hi⟩
        have heq_f : R'.filter (fun q => q.1 i ≠ q.2 i ∧ q.1 = pad a) =
            (R.filter fun q => q.1 u ≠ q.2 u ∧ q.1 = a).map ⟨fun q => (pad q.1, pad q.2),
              fun q₁ q₂ h => Prod.ext (hinj_pad (Prod.mk.inj h).1)
                (hinj_pad (Prod.mk.inj h).2)⟩ := by
          ext ⟨x', y'⟩
          simp only [Finset.mem_filter, Finset.mem_map, R']
          constructor
          · rintro ⟨⟨q, hqR, hqp⟩, hdiff, hpa⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
            exact ⟨q, ⟨hqR, by simpa [pad, hi, u] using hdiff, hinj_pad hpa⟩, rfl⟩
          · rintro ⟨q, ⟨hqR, hdiff, rfl⟩, hqp⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
            exact ⟨⟨q, hqR, rfl⟩, by simpa [pad, hi, u] using hdiff, rfl⟩
        rw [heq_f, Finset.card_map]
        exact card_filter_le_advL1 R ha u
      · have hemp : R'.filter (fun q => q.1 i ≠ q.2 i ∧ q.1 = pad a) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hpR hdiff _
          obtain ⟨q, _, rfl⟩ := (hmemR' p).mp hpR
          exact hdiff (by simp [pad, hi])
        rw [hemp, Finset.card_empty]; omega
    have hL0_le : advL0 B' R' ≤ advL0 B R := by
      rw [advL0_le_iff]
      intro y hy i
      obtain ⟨b, hb, rfl⟩ := (hmemB' y).mp hy
      by_cases hi : i.val < m
      · let u : Fin m := ⟨i.val, hi⟩
        have heq_f : R'.filter (fun q => q.1 i ≠ q.2 i ∧ q.2 = pad b) =
            (R.filter fun q => q.1 u ≠ q.2 u ∧ q.2 = b).map ⟨fun q => (pad q.1, pad q.2),
              fun q₁ q₂ h => Prod.ext (hinj_pad (Prod.mk.inj h).1)
                (hinj_pad (Prod.mk.inj h).2)⟩ := by
          ext ⟨x', y'⟩
          simp only [Finset.mem_filter, Finset.mem_map, R']
          constructor
          · rintro ⟨⟨q, hqR, hqp⟩, hdiff, hpb⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
            exact ⟨q, ⟨hqR, by simpa [pad, hi, u] using hdiff, hinj_pad hpb⟩, rfl⟩
          · rintro ⟨q, ⟨hqR, hdiff, rfl⟩, hqp⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
            exact ⟨⟨q, hqR, rfl⟩, by simpa [pad, hi, u] using hdiff, rfl⟩
        rw [heq_f, Finset.card_map]
        exact card_filter_le_advL0 R hb u
      · have hemp : R'.filter (fun q => q.1 i ≠ q.2 i ∧ q.2 = pad b) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hpR hdiff _
          obtain ⟨q, _, rfl⟩ := (hmemR' p).mp hpR
          exact hdiff (by simp [pad, hi])
        rw [hemp, Finset.card_empty]; omega
    rw [unweightedAdvScore_eq, unweightedAdvScore_eq]
    rw [hm0_eq, hm1_eq]
    by_cases hm_zero : advM0 B h.2.2.2.2 R * advM1 A h.2.2.2.1 R = 0
    · have : (advM0 B h.2.2.2.2 R : ℝ) * advM1 A h.2.2.2.1 R = 0 := by exact_mod_cast hm_zero
      simp [this]
    · have hm1_pos : 1 ≤ advM1 A' hvalid'.2.2.2.1 R' := by
        rw [hm1_eq]
        exact Nat.pos_of_ne_zero (right_ne_zero_of_mul hm_zero)
      have hA'_ne : A'.Nonempty := hvalid'.2.2.2.1
      obtain ⟨x₀, hx₀⟩ := hA'_ne
      have hRx₀ : 1 ≤ (R'.filter fun p => p.1 = x₀).card := hm1_pos.trans (Finset.inf'_le _ hx₀)
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hRx₀
      have hp₀R : p₀ ∈ R' := (Finset.mem_filter.mp hp₀).1
      have hp₀AB := hvalid'.2.2.1 p₀ hp₀R
      have hne_p₀ : p₀.1 ≠ p₀.2 := fun heq_p =>
        Bool.noConfusion ((hvalid'.1 p₀.1 hp₀AB.1).symm.trans (heq_p ▸ hvalid'.2.1 p₀.2 hp₀AB.2))
      obtain ⟨i₀, hi₀⟩ : ∃ i, p₀.1 i ≠ p₀.2 i := by
        by_contra hall; push Not at hall; exact hne_p₀ (funext hall)
      have hL0'_pos : 1 ≤ advL0 B' R' := one_le_advL0_of_mem hp₀R hp₀AB.2 hi₀
      have hL1'_pos : 1 ≤ advL1 A' R' := one_le_advL1_of_mem hp₀R hp₀AB.1 hi₀
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) ?_ ?_)
      · have : 1 ≤ advL0 B' R' * advL1 A' R' := Nat.mul_pos hL0'_pos hL1'_pos
        exact_mod_cast this
      · exact_mod_cast Nat.mul_le_mul hL0_le hL1_le

/-- Lower bound $\mathrm{Adv}_s(\mathrm{Surj}_n) \ge \mathrm{Adv}_u(\mathrm{Surj}_n) \ge
\mathrm{surjParamS}(n) / 2$ for $n \ge 2$, and explicit $\Omega(n / \log_2 n)$ bound
(`v019a007.tex:2311-2315`). -/
theorem surjBool_adversary_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (surjParamS n : ℝ) / 2 ≤ unweightedAdversary (surjBool n) ∧
    (surjParamS n : ℝ) / 2 ≤ softAdversary (surjBool n) ∧
    (4 ≤ n → (n : ℝ) / (8 * (Nat.clog 2 n : ℝ)) ≤ softAdversary (surjBool n)) := by
  have hs2 : 2 ≤ surjParamS n := by
    unfold surjParamS
    have hnot : ¬ n < 2 := by omega
    simp only [hnot, ↓reduceIte]
    have hsat : 2 ≤ 2 ∧ (2 * 2 - 2) * Nat.clog 2 2 ≤ n := by
      have hc : Nat.clog 2 2 = 1 := by decide
      rw [hc]; omega
    exact Nat.le_findGreatest hn hsat
  have hm_le : (2 * surjParamS n - 2) * Nat.clog 2 (surjParamS n) ≤ n := by
    unfold surjParamS
    have hnot : ¬ n < 2 := by omega
    simp only [hnot, ↓reduceIte]
    have hsat : 2 ≤ 2 ∧ (2 * 2 - 2) * Nat.clog 2 2 ≤ n := by
      have hc : Nat.clog 2 2 = 1 := by decide
      rw [hc]; omega
    have hspec := @Nat.findGreatest_spec 2
      (fun s => 2 ≤ s ∧ (2 * s - 2) * Nat.clog 2 s ≤ n) _ n hn hsat
    exact hspec.2
  have hs_ne : NeZero (surjParamS n) := ⟨by omega⟩
  have hsurj_eq : surjBool n = (fun x : Cslib.BitString n =>
      surjBits (surjParamS n) (2 * surjParamS n - 2) (fun u => x (Fin.castLE hm_le u))) :=
    surjBool_eq_of_le n hm_le
  have hu : (surjParamS n : ℝ) / 2 ≤ unweightedAdversary (surjBool n) := by
    rw [hsurj_eq]
    exact (lemma_surj_amb hs2).trans (unweightedAdversary_pad_ge hm_le _)
  have hs_adv : (surjParamS n : ℝ) / 2 ≤ softAdversary (surjBool n) :=
    hu.trans (prop_Amb_Am (surjBool n))
  refine ⟨hu, hs_adv, fun hn4 => ?_⟩
  have hclog_ge2 : 2 ≤ Nat.clog 2 n := by
    have : Nat.clog 2 4 ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hn4
    have hc4 : Nat.clog 2 4 = 2 := by decide
    omega
  let c := Nat.clog 2 n
  let s₀ := max 2 (n / (2 * c))
  have hs₀_le_n : s₀ ≤ n := max_le (by omega) (Nat.div_le_self _ _)
  have hs₀_sat : 2 ≤ s₀ ∧ (2 * s₀ - 2) * Nat.clog 2 s₀ ≤ n := by
    refine ⟨le_max_left _ _, ?_⟩
    by_cases hcase : n / (2 * c) ≤ 2
    · have hs₀2 : s₀ = 2 := max_eq_left hcase
      rw [hs₀2]
      have : Nat.clog 2 2 = 1 := by decide
      omega
    · have hs₀_eq : s₀ = n / (2 * c) := max_eq_right (by omega)
      have hclog_le : Nat.clog 2 s₀ ≤ c := Nat.clog_mono_right 2 hs₀_le_n
      calc (2 * s₀ - 2) * Nat.clog 2 s₀
          ≤ 2 * s₀ * c := by
            have : 2 * s₀ - 2 ≤ 2 * s₀ := Nat.sub_le _ _
            exact Nat.mul_le_mul this hclog_le
        _ = 2 * c * (n / (2 * c)) := by rw [hs₀_eq]; ring
        _ ≤ n := Nat.mul_div_le n (2 * c)
  have hs₀_le_param : s₀ ≤ surjParamS n := by
    unfold surjParamS
    simp only [show ¬ n < 2 by omega, ↓reduceIte]
    exact Nat.le_findGreatest hs₀_le_n hs₀_sat
  have hn_le_4cs₀ : n ≤ 4 * c * s₀ := by
    have hdiv_mod := Nat.lt_div_mul_add (a := n) (b := 2 * c) (by omega)
    have h1 : n / (2 * c) + 1 ≤ 2 * s₀ := by
      have : 2 ≤ s₀ := le_max_left _ _
      have : n / (2 * c) ≤ s₀ := le_max_right _ _
      omega
    nlinarith
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hreal_bound : (n : ℝ) / (8 * c) ≤ (surjParamS n : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have h1 : (n : ℝ) ≤ 4 * (c : ℝ) * s₀ := by exact_mod_cast hn_le_4cs₀
    have h2 : (s₀ : ℝ) ≤ surjParamS n := by exact_mod_cast hs₀_le_param
    nlinarith
  exact hreal_bound.trans hs_adv

end Papers.arxiv_2012_02210
