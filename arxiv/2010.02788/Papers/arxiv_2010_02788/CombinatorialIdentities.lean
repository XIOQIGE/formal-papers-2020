module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen,
Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, and Edward L. Smith,
"Counting the parts divisible by k in all the partitions of n whose parts have multiplicity less
than k", arXiv:2010.02788 (v1), https://arxiv.org/abs/2010.02788v1. Original paper copyright (c)
2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2010_02788.Definitions

import Papers.arxiv_2010_02788.GlaisherMap

/-!
# Combinatorial Bijection Between $B_{k,m}(n)$ and $C_{k,m}(n)$

This module formalizes the Glaisher-type combinatorial bijection between $B_{k,m}(n)$ and
$C_{k,m}(n)$ (`arXiv:2010.02788`, Section 3.2), building on the base-$k$ multiset maps in
`Papers.arxiv_2010_02788.GlaisherMap`:

1. Proof that every partition in $B_{k,0}(n) \cup B_{k,1}(n)$ corresponds bijectively to a
   partition in $C_{k,0}(n) \cup C_{k,1}(n)$
   (`Papers.arxiv_2010_02788.oneDivisibleBaseEquivOneHighMult`).
2. Restriction of the bijection to the two parity components $m = 0$ and $m = 1$
   (`Papers.arxiv_2010_02788.oneDivisibleBaseMultDivEquiv` and
   `Papers.arxiv_2010_02788.oneDivisibleBaseMultNotDivEquiv`, Theorem `\ref{B to C}`).
3. Specialization to $k = 2$, recovering the $j = 1$ case of Franklin's theorem equating
   partitions of $n$ with exactly one distinct even part to partitions of $n$ with exactly one
   repeated part (`Papers.arxiv_2010_02788.card_oneEvenBase_eq_card_oneRepeatedBase`,
   Remark 3.5 / Theorem `\ref{Franklin}`).

## Main declarations

* `Papers.arxiv_2010_02788.oneDivisibleBaseEquivOneHighMult`: explicit bijection
  $B_{k,0}(n) \cup B_{k,1}(n) \simeq C_{k,0}(n) \cup C_{k,1}(n)$ for $k \ge 2$.
* `Papers.arxiv_2010_02788.oneDivisibleBaseMultDivEquiv`: explicit bijection
  $B_{k,0}(n) \simeq C_{k,0}(n)$ for $k \ge 2$.
* `Papers.arxiv_2010_02788.oneDivisibleBaseMultNotDivEquiv`: explicit bijection
  $B_{k,1}(n) \simeq C_{k,1}(n)$ for $k \ge 2$.
* `Papers.arxiv_2010_02788.card_oneEvenBase_eq_card_oneRepeatedBase`: $k = 2$ specialization
  showing that the number of partitions of $n$ with exactly one distinct even part equals the
  number of partitions of $n$ with exactly one repeated part.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2010.02788`):
* Section 3.2 (Theorem ):
  `oneDivisibleBaseMultDivEquiv`, `oneDivisibleBaseMultNotDivEquiv`,
  `oneDivisibleBaseEquivOneHighMult`.
* Section 3.2 (Remark 3.5 / Theorem , $j = 1$):
  `card_oneEvenBase_eq_card_oneRepeatedBase`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_02788

open Finset Multiset Nat.Partition

/-! ### Bijection Between $B_{k,m}(n)$ and $C_{k,m}(n)$ -/

/-- Auxiliary decomposition of `p ∈ B_{k,0}(n) ∪ B_{k,1}(n)` into its unique `k`-divisible part `a`,
its multiplicity `b = p.parts.count a`, and the remaining multiset `M`. -/
private noncomputable def bDecomp {k n : ℕ} (p : n.Partition)
    (hp : p ∈ oneDivisibleBaseMultDivSet k n ∪ oneDivisibleBaseMultNotDivSet k n) :
    {t : ℕ × ℕ × Multiset ℕ //
      k ∣ t.1 ∧ 0 < t.1 ∧ 0 < t.2.1 ∧
      (∀ x ∈ t.2.2, 0 < x ∧ ¬ k ∣ x) ∧
      t.2.2 + Multiset.replicate t.2.1 t.1 = p.parts} := by
  classical
  have hex : ∃ a ∈ p.parts, k ∣ a ∧ (∀ x ∈ p.parts, x ≠ a → ¬ k ∣ x) := by
    rw [Finset.mem_union, mem_oneDivisibleBaseMultDivSet, mem_oneDivisibleBaseMultNotDivSet] at hp
    rcases hp with ⟨a, ha, hka, huniq, _⟩ | ⟨a, ha, hka, huniq, _⟩
    · exact ⟨a, ha, hka, huniq⟩
    · exact ⟨a, ha, hka, huniq⟩
  let a := hex.choose
  have ha_spec := hex.choose_spec
  let b := p.parts.count a
  let M := p.parts.filter (· ≠ a)
  refine ⟨(a, b, M), ha_spec.2.1, p.parts_pos ha_spec.1, Multiset.count_pos.mpr ha_spec.1,
    fun x hx ↦ ?_, ?_⟩
  · rw [Multiset.mem_filter] at hx
    exact ⟨p.parts_pos hx.1, ha_spec.2.2 x hx.1 hx.2⟩
  · ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hxa : x = a
    · subst hxa; simp [b]
    · simp [hxa, Ne.symm hxa]

/-- Auxiliary decomposition of `q ∈ C_{k,0}(n) ∪ C_{k,1}(n)` into its unique high-multiplicity
part `b`, its multiplicity `α = q.parts.count b ≥ k`, and the remaining multiset `R`. -/
private noncomputable def cDecomp {k n : ℕ} (q : n.Partition)
    (hq : q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n) :
    {t : ℕ × ℕ × Multiset ℕ //
      0 < t.1 ∧ k ≤ t.2.1 ∧
      (∀ x ∈ t.2.2, 0 < x) ∧ (∀ x ∈ t.2.2, t.2.2.count x < k) ∧
      t.1 ∉ t.2.2 ∧
      t.2.2 + Multiset.replicate t.2.1 t.1 = q.parts} := by
  classical
  have hex : ∃ b ∈ q.parts, k ≤ q.parts.count b ∧
      (∀ x ∈ q.parts, x ≠ b → q.parts.count x < k) := by
    rw [Finset.mem_union, mem_oneHighMultBaseDivSet, mem_oneHighMultBaseNotDivSet] at hq
    rcases hq with ⟨b, hb, hge, hlt, _⟩ | ⟨b, hb, hge, hlt, _⟩
    · exact ⟨b, hb, hge, hlt⟩
    · exact ⟨b, hb, hge, hlt⟩
  let b := hex.choose
  have hb_spec := hex.choose_spec
  let α := q.parts.count b
  let R := q.parts.filter (· ≠ b)
  refine ⟨(b, α, R), q.parts_pos hb_spec.1, hb_spec.2.1,
    fun x hx ↦ q.parts_pos (Multiset.mem_filter.mp hx).1,
    fun x hx ↦ ?_,
    fun hmem ↦ (Multiset.mem_filter.mp hmem).2 rfl, ?_⟩
  · dsimp only [R] at hx ⊢
    have hx' := Multiset.mem_filter.mp hx
    rw [Multiset.count_filter_of_pos (p := (· ≠ b)) hx'.2]
    exact hb_spec.2.2 x hx'.1 hx'.2
  · ext x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hxb : x = b
    · subst hxb; simp [α]
    · simp [hxb, Ne.symm hxb]

/-- Forward map sending `p ∈ B_{k,0}(n) ∪ B_{k,1}(n)` to `C_{k,0}(n) ∪ C_{k,1}(n)`. -/
private noncomputable def bToCFun {k n : ℕ} (hk : 2 ≤ k)
    (p : {p : n.Partition // p ∈ oneDivisibleBaseMultDivSet k n ∪
      oneDivisibleBaseMultNotDivSet k n}) :
    {q : n.Partition // q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n} := by
  let d := bDecomp p.1 p.2
  obtain ⟨hka, ha_pos, hb_pos, hM, hM_eq⟩ := d.2
  set a := d.1.1
  set b := d.1.2.1
  set M := d.1.2.2
  let parts' : Multiset ℕ := glaisherForward k M + Multiset.replicate a b
  have hpos' : ∀ {x}, x ∈ parts' → 0 < x := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact glaisherForward_pos hk (fun y hy ↦ (hM y hy).1) x hx
    · rw [(Multiset.mem_replicate.mp hx).2]; exact hb_pos
  have hsum' : parts'.sum = n := by
    rw [Multiset.sum_add, glaisherForward_sum k M, Multiset.sum_replicate, smul_eq_mul,
      mul_comm a b]
    have hs := congrArg Multiset.sum hM_eq
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.parts_sum] at hs
    exact hs
  let q : n.Partition := ⟨parts', hpos', hsum'⟩
  have hge_b : k ≤ q.parts.count b := by
    change k ≤ (glaisherForward k M + Multiset.replicate a b).count b
    rw [Multiset.count_add, Multiset.count_replicate_self]
    have hka_le : k ≤ a := Nat.le_of_dvd ha_pos hka
    omega
  have hb_mem : b ∈ q.parts := Multiset.count_pos.mp (by omega)
  have hlt_other : ∀ x ∈ q.parts, x ≠ b → q.parts.count x < k := by
    intro x _ hne
    change (glaisherForward k M + Multiset.replicate a b).count x < k
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hne), add_zero]
    exact glaisherForward_count_lt hk (fun y hy ↦ (hM y hy).1) (fun y hy ↦ (hM y hy).2) x
  refine ⟨q, ?_⟩
  rw [Finset.mem_union, mem_oneHighMultBaseDivSet, mem_oneHighMultBaseNotDivSet]
  by_cases hkb : k ∣ b
  · exact Or.inl ⟨b, hb_mem, hge_b, hlt_other, hkb⟩
  · exact Or.inr ⟨b, hb_mem, hge_b, hlt_other, hkb⟩

/-- Inverse map sending `q ∈ C_{k,0}(n) ∪ C_{k,1}(n)` to `B_{k,0}(n) ∪ B_{k,1}(n)`. -/
private noncomputable def cToBFun {k n : ℕ} (hk : 2 ≤ k)
    (q : {q : n.Partition // q ∈ oneHighMultBaseDivSet k n ∪
      oneHighMultBaseNotDivSet k n}) :
    {p : n.Partition // p ∈ oneDivisibleBaseMultDivSet k n ∪
      oneDivisibleBaseMultNotDivSet k n} := by
  let d := cDecomp q.1 q.2
  obtain ⟨hb_pos, hα_ge, hR_pos, _, _, hR_eq⟩ := d.2
  set b := d.1.1
  set α := d.1.2.1
  set R := d.1.2.2
  let a := k * (α / k)
  let r := α % k
  have hα_split : a + r = α := by
    simpa [a, r] using Nat.div_add_mod α k
  have ha_pos : 0 < a := by
    have hq_pos : 0 < α / k := Nat.div_pos hα_ge (by omega)
    exact Nat.mul_pos (by omega) hq_pos
  have hka : k ∣ a := dvd_mul_right k (α / k)
  let N := R + Multiset.replicate r b
  have hN_pos : ∀ x ∈ N, 0 < x := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact hR_pos x hx
    · rw [(Multiset.mem_replicate.mp hx).2]; exact hb_pos
  let parts' : Multiset ℕ := glaisherBackward k N + Multiset.replicate b a
  have hpos' : ∀ {x}, x ∈ parts' → 0 < x := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact glaisherBackward_pos hk hN_pos x hx
    · rw [(Multiset.mem_replicate.mp hx).2]; exact ha_pos
  have hsum' : parts'.sum = n := by
    rw [Multiset.sum_add, glaisherBackward_sum hk hN_pos, Multiset.sum_replicate, smul_eq_mul,
      Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    have hs := congrArg Multiset.sum hR_eq
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.1.parts_sum] at hs
    rw [← hs, add_assoc]
    congr 1
    rw [← hα_split]
    ring
  let p : n.Partition := ⟨parts', hpos', hsum'⟩
  have ha_mem : a ∈ p.parts := by
    change a ∈ glaisherBackward k N + Multiset.replicate b a
    rw [Multiset.mem_add]
    exact Or.inr (Multiset.mem_replicate.mpr ⟨hb_pos.ne', rfl⟩)
  have huniq : ∀ x ∈ p.parts, x ≠ a → ¬ k ∣ x := by
    intro x hx hne
    change x ∈ glaisherBackward k N + Multiset.replicate b a at hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact glaisherBackward_not_dvd hk hN_pos x hx
    · exact absurd (Multiset.mem_replicate.mp hx).2 hne
  refine ⟨p, ?_⟩
  rw [Finset.mem_union, mem_oneDivisibleBaseMultDivSet, mem_oneDivisibleBaseMultNotDivSet]
  by_cases hkb : k ∣ p.parts.count a
  · exact Or.inl ⟨a, ha_mem, hka, huniq, hkb⟩
  · exact Or.inr ⟨a, ha_mem, hka, huniq, hkb⟩

private lemma cToBFun_bToCFun {k n : ℕ} (hk : 2 ≤ k)
    (p : {p : n.Partition // p ∈ oneDivisibleBaseMultDivSet k n ∪
      oneDivisibleBaseMultNotDivSet k n}) :
    cToBFun hk (bToCFun hk p) = p := by
  apply Subtype.ext
  apply Nat.Partition.ext
  let dp := bDecomp p.1 p.2
  obtain ⟨hka, _, _, hM, hM_eq⟩ := dp.2
  set a := dp.1.1
  set b := dp.1.2.1
  set M := dp.1.2.2
  set q := bToCFun hk p
  let dq := cDecomp q.1 q.2
  obtain ⟨_, _, _, _, hb'_notR, hR_eq⟩ := dq.2
  set b' := dq.1.1
  set α := dq.1.2.1
  set R := dq.1.2.2
  have hq_parts : q.1.parts = glaisherForward k M + Multiset.replicate a b := rfl
  have hb_eq : b' = b := by
    by_contra hne
    have hcnt : q.1.parts.count b' < k := by
      rw [hq_parts, Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hne),
        add_zero]
      exact glaisherForward_count_lt hk (fun y hy ↦ (hM y hy).1) (fun y hy ↦ (hM y hy).2) b'
    have hcnt' : q.1.parts.count b' = α := by
      rw [← hR_eq, Multiset.count_add, Multiset.count_eq_zero.mpr hb'_notR, zero_add,
        Multiset.count_replicate_self]
    omega
  have hα_eq : α = (glaisherForward k M).count b + a := by
    have hcnt : q.1.parts.count b' = α := by
      rw [← hR_eq, Multiset.count_add, Multiset.count_eq_zero.mpr hb'_notR, zero_add,
        Multiset.count_replicate_self]
    rw [← hcnt, hb_eq, hq_parts, Multiset.count_add, Multiset.count_replicate_self]
  have hr_lt : (glaisherForward k M).count b < k :=
    glaisherForward_count_lt hk (fun y hy ↦ (hM y hy).1) (fun y hy ↦ (hM y hy).2) b
  obtain ⟨t, ht⟩ := hka
  have hdiv : k * (α / k) = a := by
    rw [hα_eq, ht, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr_lt, zero_add]
  have hmod : α % k = (glaisherForward k M).count b := by
    rw [hα_eq, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
  have hN_eq : R + Multiset.replicate (α % k) b' = glaisherForward k M := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, hb_eq, hmod]
    by_cases hxb : x = b
    · subst hxb
      rw [ite_eq_left rfl, Multiset.count_eq_zero.mpr (hb_eq ▸ hb'_notR), zero_add]
    · rw [ite_eq_right (Ne.symm hxb), add_zero]
      have hc := congrArg (fun S ↦ Multiset.count x S) (hR_eq.trans hq_parts)
      simp only [Multiset.count_add, Multiset.count_replicate, hb_eq,
        ite_eq_right (Ne.symm hxb), add_zero] at hc
      exact hc
  change glaisherBackward k (R + Multiset.replicate (α % k) b') +
      Multiset.replicate b' (k * (α / k)) = p.1.parts
  rw [hN_eq, hb_eq, hdiv,
    glaisherBackward_glaisherForward hk (fun y hy ↦ (hM y hy).1) (fun y hy ↦ (hM y hy).2), hM_eq]

private lemma bToCFun_cToBFun {k n : ℕ} (hk : 2 ≤ k)
    (q : {q : n.Partition // q ∈ oneHighMultBaseDivSet k n ∪
      oneHighMultBaseNotDivSet k n}) :
    bToCFun hk (cToBFun hk q) = q := by
  apply Subtype.ext
  apply Nat.Partition.ext
  let dq := cDecomp q.1 q.2
  obtain ⟨hb_pos, _, hR_pos, hR_lt, hb_notR, hR_eq⟩ := dq.2
  set b := dq.1.1
  set α := dq.1.2.1
  set R := dq.1.2.2
  let a := k * (α / k)
  let r := α % k
  let N := R + Multiset.replicate r b
  have hka : k ∣ a := dvd_mul_right k (α / k)
  have hr_lt : r < k := Nat.mod_lt α (by omega)
  have hN_pos : ∀ x ∈ N, 0 < x := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact hR_pos x hx
    · rw [(Multiset.mem_replicate.mp hx).2]; exact hb_pos
  have hN_lt : ∀ x ∈ N, N.count x < k := by
    intro x _
    rw [Multiset.count_add, Multiset.count_replicate]
    by_cases hxb : x = b
    · subst hxb
      rw [Multiset.count_eq_zero.mpr hb_notR, zero_add, ite_eq_left rfl]
      exact hr_lt
    · rw [ite_eq_right (Ne.symm hxb), add_zero]
      by_cases hxR : x ∈ R
      · exact hR_lt x hxR
      · rw [Multiset.count_eq_zero.mpr hxR]; omega
  set p := cToBFun hk q
  let dp := bDecomp p.1 p.2
  obtain ⟨hka', _, hb'_pos, hM, hM_eq⟩ := dp.2
  set a' := dp.1.1
  set b' := dp.1.2.1
  set M := dp.1.2.2
  have hp_parts : p.1.parts = glaisherBackward k N + Multiset.replicate b a := rfl
  have ha_eq : a' = a := by
    by_contra hne
    have hmem : a' ∈ p.1.parts := by
      rw [← hM_eq, Multiset.mem_add]
      exact Or.inr (Multiset.mem_replicate.mpr ⟨hb'_pos.ne', rfl⟩)
    rw [hp_parts, Multiset.mem_add] at hmem
    rcases hmem with hmem | hmem
    · exact glaisherBackward_not_dvd hk hN_pos a' hmem hka'
    · exact hne (Multiset.mem_replicate.mp hmem).2
  have hb_eq : b' = b := by
    have hc := congrArg (fun S ↦ Multiset.count a S) (hM_eq.trans hp_parts)
    rw [Multiset.count_add, Multiset.count_add, ha_eq, Multiset.count_replicate_self,
      Multiset.count_replicate_self] at hc
    have h1 : M.count a = 0 := Multiset.count_eq_zero.mpr fun h ↦ (hM a h).2 hka
    have h2 : (glaisherBackward k N).count a = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ glaisherBackward_not_dvd hk hN_pos a h hka
    rw [h1, h2, zero_add, zero_add] at hc
    exact hc
  have hM_eq' : M = glaisherBackward k N := by
    have h := hM_eq.trans hp_parts
    rw [ha_eq, hb_eq] at h
    exact add_right_cancel h
  change glaisherForward k M + Multiset.replicate a' b' = q.1.parts
  rw [hM_eq', ha_eq, hb_eq, glaisherForward_glaisherBackward hk hN_pos hN_lt, ← hR_eq]
  change (R + Multiset.replicate r b) + Multiset.replicate a b = R + Multiset.replicate α b
  rw [add_assoc, ← Multiset.replicate_add]
  congr 2
  have hsplit := Nat.div_add_mod α k
  change a + r = α at hsplit
  omega

/-- Combined Glaisher-type bijection between partitions of `n` with a unique `k`-divisible base
and partitions of `n` with a unique part of multiplicity at least `k`. -/
noncomputable def oneDivisibleBaseEquivOneHighMult {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    {p : n.Partition // p ∈ oneDivisibleBaseMultDivSet k n ∪
      oneDivisibleBaseMultNotDivSet k n} ≃
    {q : n.Partition // q ∈ oneHighMultBaseDivSet k n ∪ oneHighMultBaseNotDivSet k n} where
  toFun := bToCFun hk
  invFun := cToBFun hk
  left_inv := cToBFun_bToCFun hk
  right_inv := bToCFun_cToBFun hk

private lemma bToCFun_mem_div_iff {k n : ℕ} (hk : 2 ≤ k)
    (p : {p : n.Partition // p ∈ oneDivisibleBaseMultDivSet k n ∪
      oneDivisibleBaseMultNotDivSet k n}) :
    (bToCFun hk p).1 ∈ oneHighMultBaseDivSet k n ↔ p.1 ∈ oneDivisibleBaseMultDivSet k n := by
  let dp := bDecomp p.1 p.2
  obtain ⟨hka, ha_pos, hb_pos, hM, hM_eq⟩ := dp.2
  set a := dp.1.1
  set b := dp.1.2.1
  set M := dp.1.2.2
  have hp_cnt : p.1.parts.count a = b := by
    rw [← hM_eq, Multiset.count_add, Multiset.count_replicate_self]
    have h0 : M.count a = 0 := Multiset.count_eq_zero.mpr fun h ↦ (hM a h).2 hka
    rw [h0, zero_add]
  have hp_iff : p.1 ∈ oneDivisibleBaseMultDivSet k n ↔ k ∣ b := by
    rw [mem_oneDivisibleBaseMultDivSet]
    constructor
    · rintro ⟨a', ha', hka', _, hkm'⟩
      have haa' : a' = a := by
        rw [← hM_eq, Multiset.mem_add] at ha'
        rcases ha' with ha' | ha'
        · exact absurd hka' (hM a' ha').2
        · exact (Multiset.mem_replicate.mp ha').2
      subst haa'
      rwa [hp_cnt] at hkm'
    · intro hkb
      have ha_mem : a ∈ p.1.parts := by
        rw [← hM_eq, Multiset.mem_add]
        exact Or.inr (Multiset.mem_replicate.mpr ⟨hb_pos.ne', rfl⟩)
      refine ⟨a, ha_mem, hka, fun x hx hne ↦ ?_, hp_cnt.symm ▸ hkb⟩
      rw [← hM_eq, Multiset.mem_add] at hx
      rcases hx with hx | hx
      · exact (hM x hx).2
      · exact absurd (Multiset.mem_replicate.mp hx).2 hne
  have hq_parts : (bToCFun hk p).1.parts = glaisherForward k M + Multiset.replicate a b := rfl
  have hq_iff : (bToCFun hk p).1 ∈ oneHighMultBaseDivSet k n ↔ k ∣ b := by
    rw [mem_oneHighMultBaseDivSet]
    constructor
    · rintro ⟨b', hb', hge', _, hkb'⟩
      have hbb' : b' = b := by
        by_contra hne
        have hlt : (bToCFun hk p).1.parts.count b' < k := by
          rw [hq_parts, Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hne),
            add_zero]
          exact glaisherForward_count_lt hk (fun y hy ↦ (hM y hy).1) (fun y hy ↦ (hM y hy).2) b'
        omega
      rwa [← hbb']
    · intro hkb
      have hge : k ≤ (bToCFun hk p).1.parts.count b := by
        rw [hq_parts, Multiset.count_add, Multiset.count_replicate_self]
        have hka_le : k ≤ a := Nat.le_of_dvd ha_pos hka
        omega
      refine ⟨b, Multiset.count_pos.mp (by omega), hge, fun x _ hne ↦ ?_, hkb⟩
      rw [hq_parts, Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hne),
        add_zero]
      exact glaisherForward_count_lt hk (fun y hy ↦ (hM y hy).1) (fun y hy ↦ (hM y hy).2) x
  exact hq_iff.trans hp_iff.symm

/-- Extension of Glaisher's bijection establishing $B_{k,0}(n) \simeq C_{k,0}(n)$ for all
$k \ge 2$ and $n \ge 0$. -/
noncomputable def oneDivisibleBaseMultDivEquiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    {p : n.Partition // p ∈ oneDivisibleBaseMultDivSet k n} ≃
    {q : n.Partition // q ∈ oneHighMultBaseDivSet k n} where
  toFun p :=
    let res := oneDivisibleBaseEquivOneHighMult hk n ⟨p.1, Finset.mem_union_left _ p.2⟩
    ⟨res.1, (bToCFun_mem_div_iff hk ⟨p.1, Finset.mem_union_left _ p.2⟩).mpr p.2⟩
  invFun q :=
    let res := (oneDivisibleBaseEquivOneHighMult hk n).symm ⟨q.1, Finset.mem_union_left _ q.2⟩
    ⟨res.1, by
      have h := (bToCFun_mem_div_iff hk res).mp
      have hright : (bToCFun hk res).1 = q.1 :=
        congrArg Subtype.val ((oneDivisibleBaseEquivOneHighMult hk n).apply_symm_apply
          ⟨q.1, Finset.mem_union_left _ q.2⟩)
      exact h (hright.symm ▸ q.2)⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((oneDivisibleBaseEquivOneHighMult hk n).symm_apply_apply
      ⟨p.1, Finset.mem_union_left _ p.2⟩)
  right_inv q := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((oneDivisibleBaseEquivOneHighMult hk n).apply_symm_apply
      ⟨q.1, Finset.mem_union_left _ q.2⟩)

/-- Extension of Glaisher's bijection establishing $B_{k,1}(n) \simeq C_{k,1}(n)$ for all
$k \ge 2$ and $n \ge 0$. -/
noncomputable def oneDivisibleBaseMultNotDivEquiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    {p : n.Partition // p ∈ oneDivisibleBaseMultNotDivSet k n} ≃
    {q : n.Partition // q ∈ oneHighMultBaseNotDivSet k n} where
  toFun p :=
    let res := oneDivisibleBaseEquivOneHighMult hk n ⟨p.1, Finset.mem_union_right _ p.2⟩
    ⟨res.1, by
      have hnot0 : res.1 ∉ oneHighMultBaseDivSet k n := fun h ↦
        Finset.disjoint_left.mp (disjoint_oneDivisibleBaseMultDivSet_notDiv k n)
          ((bToCFun_mem_div_iff hk ⟨p.1, Finset.mem_union_right _ p.2⟩).mp h) p.2
      exact (Finset.mem_union.mp res.2).resolve_left hnot0⟩
  invFun q :=
    let res := (oneDivisibleBaseEquivOneHighMult hk n).symm ⟨q.1, Finset.mem_union_right _ q.2⟩
    ⟨res.1, by
      have hright : (bToCFun hk res).1 = q.1 :=
        congrArg Subtype.val ((oneDivisibleBaseEquivOneHighMult hk n).apply_symm_apply
          ⟨q.1, Finset.mem_union_right _ q.2⟩)
      have hnot0 : res.1 ∉ oneDivisibleBaseMultDivSet k n := fun h ↦
        Finset.disjoint_left.mp (disjoint_oneHighMultBaseDivSet_notDiv k n)
          (hright ▸ (bToCFun_mem_div_iff hk res).mpr h) q.2
      exact (Finset.mem_union.mp res.2).resolve_left hnot0⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((oneDivisibleBaseEquivOneHighMult hk n).symm_apply_apply
      ⟨p.1, Finset.mem_union_right _ p.2⟩)
  right_inv q := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((oneDivisibleBaseEquivOneHighMult hk n).apply_symm_apply
      ⟨q.1, Finset.mem_union_right _ q.2⟩)

@[simp]
lemma coe_oneDivisibleBaseMultDivEquiv_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (p : {p : n.Partition // p ∈ oneDivisibleBaseMultDivSet k n}) :
    (oneDivisibleBaseMultDivEquiv hk n p).1 =
      (oneDivisibleBaseEquivOneHighMult hk n ⟨p.1, Finset.mem_union_left _ p.2⟩).1 := by
  rfl

@[simp]
lemma coe_oneDivisibleBaseMultDivEquiv_symm_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (q : {q : n.Partition // q ∈ oneHighMultBaseDivSet k n}) :
    ((oneDivisibleBaseMultDivEquiv hk n).symm q).1 =
      ((oneDivisibleBaseEquivOneHighMult hk n).symm ⟨q.1, Finset.mem_union_left _ q.2⟩).1 := by
  rfl

@[simp]
lemma coe_oneDivisibleBaseMultNotDivEquiv_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (p : {p : n.Partition // p ∈ oneDivisibleBaseMultNotDivSet k n}) :
    (oneDivisibleBaseMultNotDivEquiv hk n p).1 =
      (oneDivisibleBaseEquivOneHighMult hk n ⟨p.1, Finset.mem_union_right _ p.2⟩).1 := by
  rfl

@[simp]
lemma coe_oneDivisibleBaseMultNotDivEquiv_symm_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (q : {q : n.Partition // q ∈ oneHighMultBaseNotDivSet k n}) :
    ((oneDivisibleBaseMultNotDivEquiv hk n).symm q).1 =
      ((oneDivisibleBaseEquivOneHighMult hk n).symm ⟨q.1, Finset.mem_union_right _ q.2⟩).1 := by
  rfl

/-- The number of partitions of `n` with exactly one distinct even part equals the number of
partitions of `n` with exactly one repeated part. -/
theorem card_oneEvenBase_eq_card_oneRepeatedBase (n : ℕ) :
    (Finset.univ.filter fun p : n.Partition ↦ (divisibleBases 2 p).card = 1).card =
    (Finset.univ.filter fun p : n.Partition ↦ (highMultBases 2 p).card = 1).card := by
  have hB : Finset.univ.filter (fun p : n.Partition ↦ (divisibleBases 2 p).card = 1) =
      oneDivisibleBaseMultDivSet 2 n ∪ oneDivisibleBaseMultNotDivSet 2 n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_oneDivisibleBaseMultDivSet_iff_divisibleBases,
      mem_oneDivisibleBaseMultNotDivSet_iff_divisibleBases, Finset.card_eq_one]
    constructor
    · rintro ⟨a, ha⟩
      by_cases hd : 2 ∣ p.parts.count a
      · exact Or.inl ⟨a, ha, hd⟩
      · exact Or.inr ⟨a, ha, hd⟩
    · rintro (⟨a, ha, _⟩ | ⟨a, ha, _⟩) <;> exact ⟨a, ha⟩
  have hC : Finset.univ.filter (fun p : n.Partition ↦ (highMultBases 2 p).card = 1) =
      oneHighMultBaseDivSet 2 n ∪ oneHighMultBaseNotDivSet 2 n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_oneHighMultBaseDivSet_iff_highMultBases,
      mem_oneHighMultBaseNotDivSet_iff_highMultBases, Finset.card_eq_one]
    constructor
    · rintro ⟨a, ha⟩
      by_cases hd : 2 ∣ a
      · exact Or.inl ⟨a, ha, hd⟩
      · exact Or.inr ⟨a, ha, hd⟩
    · rintro (⟨a, ha, _⟩ | ⟨a, ha, _⟩) <;> exact ⟨a, ha⟩
  rw [hB, hC, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (oneDivisibleBaseEquivOneHighMult (le_refl 2) n)

end Papers.arxiv_2010_02788
