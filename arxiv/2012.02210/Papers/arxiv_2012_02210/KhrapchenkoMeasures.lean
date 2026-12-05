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

public import Papers.arxiv_2012_02210.SoftAdversary
public import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khrapchenko and Min-Entropy Khrapchenko Measures (`arXiv:2012.02210v3`, §7.2, Appendices B & C)

This module formalizes Section 7.2 and the general Khrapchenko / min-entropy Khrapchenko theory of
Appendices B and C of Filmus, Meir, and Tal (`arXiv:2012.02210v3`):

* **Definition 7.9 (`khrapchenko`, $\mathrm{Khr}(f)$)** and **Theorem 7.10
  (`thm_khrapchenko_formula_size`, Khrapchenko 1972)**: $L(f) \ge \mathrm{Khr}(f)$.
* **Auxiliary measure $\mathrm{Khr}_{\min}(f)$ (`khrapchenkoMinAlph`, `khrapchenkoMin`)** and
  **Appendix C Claims C.1 (`claim_K_Kmin`), C.2 (`claim_Km_Kmin`), C.3 (`claim_Amb_Kmin`)**.
* **Proposition 7.11 (`prop_K_Amb`)**: $\mathrm{Adv}_u(f) \ge \sqrt{\mathrm{Khr}(f) / 4} \ge
  \sqrt{\mathrm{Khr}(f)} / 4$, and **Corollary 7.12 (`cor_khrapchenko_hiding`)**.
* **Appendix B: Definition B.2 (`minEntropyKhrapchenko`, $\mathrm{Khr}_{H_\infty}(f)$)**,
  min-entropy equivalence `two_rpow_condMinEntropy_eq_khrDistVal`, and
  **Proposition B.7 (`prop_K_Km`)**.
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability.PMF
open Finset
open scoped BigOperators ENNReal

/-! ## General-alphabet Hamming-1 edges, $\mathrm{Khr}(f)$, $\mathrm{Khr}_{\min}(f)$,
  and Claim C.1 -/

/-- Pairs $(a, b) \in A \times B$ differing at exactly one coordinate over a finite alphabet
`Alph`. For `Alph = Bool`, this agrees with `hammingEdges`. -/
def hammingEdgesAlph {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (A B : Finset (Fin n → Alph)) : Finset ((Fin n → Alph) × (Fin n → Alph)) :=
  (A ×ˢ B).filter fun p => hammingDist p.1 p.2 = 1

private theorem hammingEdgesAlph_eq_hammingEdges {n : ℕ}
    (A B : Finset (Cslib.BitString n)) :
    hammingEdgesAlph A B = hammingEdges A B := by
  ext ⟨a, b⟩
  simp [hammingEdgesAlph, mem_hammingEdges, and_assoc]

/-- Valid non-empty cut $(A, B)$ with $A \subseteq f^{-1}(1)$ and $B \subseteq f^{-1}(0)$. -/
public abbrev IsValidCut {Alph : Type*} {n : ℕ} (f : (Fin n → Alph) → Bool)
    (A B : Finset (Fin n → Alph)) : Prop :=
  (∀ a ∈ A, f a = true) ∧ (∀ b ∈ B, f b = false) ∧ A.Nonempty ∧ B.Nonempty

/-- Khrapchenko cut value $\frac{|E(A, B)|^2}{|A| \cdot |B|}$ over alphabet `Alph`. -/
noncomputable def khrCutVal {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (A B : Finset (Fin n → Alph)) : ℝ :=
  ((hammingEdgesAlph A B).card : ℝ) ^ 2 / ((A.card : ℝ) * (B.card : ℝ))

/-- Semantic lower-bound criterion for `khrCutVal A B` on nonempty sets `A`, `B`. -/
theorem le_khrCutVal_of_mul_le {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    {A B : Finset (Fin n → Alph)} (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (h : c * ((A.card : ℝ) * B.card) ≤ ((hammingEdgesAlph A B).card : ℝ) ^ 2) :
    c ≤ khrCutVal A B := by
  unfold khrCutVal
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * B.card :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA))
      (Nat.cast_pos.mpr (Finset.card_pos.mpr hB))
  exact (le_div_iff₀ hAB_pos).mpr h

/-- Minimum-degree Khrapchenko cut value
$\min_{a \in A} |E(a, B)| \cdot \min_{b \in B} |E(A, b)|$. -/
def khrMinCutVal {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (A B : Finset (Fin n → Alph)) (hA : A.Nonempty) (hB : B.Nonempty) : ℕ :=
  (A.inf' hA fun a => (B.filter fun b => hammingDist a b = 1).card) *
    (B.inf' hB fun b => (A.filter fun a => hammingDist a b = 1).card)

/-- Khrapchenko measure $\mathrm{Khr}(f)$ over an arbitrary finite alphabet `Alph`
(`v019a007.tex:2111`, `2848`). -/
noncomputable def khrapchenkoAlph {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (f : (Fin n → Alph) → Bool) : ℝ :=
  sSup {v : ℝ | ∃ A B : Finset (Fin n → Alph), IsValidCut f A B ∧ v = khrCutVal A B}

/-- Auxiliary measure $\mathrm{Khr}_{\min}(f)$ over an arbitrary finite alphabet `Alph`
(`v019a007.tex:2840-2844`). -/
noncomputable def khrapchenkoMinAlph {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (f : (Fin n → Alph) → Bool) : ℝ :=
  sSup {v : ℝ | ∃ (A B : Finset (Fin n → Alph)) (h : IsValidCut f A B),
    v = (khrMinCutVal A B h.2.2.1 h.2.2.2 : ℝ)}

/-- **Definition 7.9** (`def:khrapchenko`, `v019a007.tex:2104-2113`):
the Khrapchenko bound $\mathrm{Khr}(f)$ of a Boolean function $f : \{0, 1\}^n \to \{0, 1\}$. -/
public noncomputable abbrev khrapchenko {n : ℕ} (f : BoolFun n) : ℝ :=
  khrapchenkoAlph f

/-- Auxiliary measure $\mathrm{Khr}_{\min}(f)$ on Boolean inputs (`v019a007.tex:2840-2844`). -/
public noncomputable abbrev khrapchenkoMin {n : ℕ} (f : BoolFun n) : ℝ :=
  khrapchenkoMinAlph f

/-- Every non-constant function $f : \Sigma^n \to \{0, 1\}$ has at least one Hamming-1 boundary
edge $(a, b)$ with $f(a) = 1$, $f(b) = 0$, and $\mathrm{hammingDist}(a, b) = 1$. -/
theorem exists_hammingDist_one_of_not_isConstant {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    {f : (Fin n → Alph) → Bool} (hf : ¬ IsConstant f) :
    ∃ a b : Fin n → Alph, f a = true ∧ f b = false ∧ hammingDist a b = 1 := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := not_isConstant_iff.mp hf
  let walk (k : ℕ) : Fin n → Alph := fun j => if j.val < k then b₀ j else a₀ j
  have hw0 : walk 0 = a₀ := funext fun j => by simp [walk]
  have hwn : walk n = b₀ := funext fun j => by simp [walk, j.isLt]
  -- Find k < n where f (walk k) = true and f (walk (k + 1)) = false
  have hex : ∃ k < n, f (walk k) = true ∧ f (walk (k + 1)) = false := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k ≤ n, f (walk k) = true := by
      intro k hk
      induction k with
      | zero => rwa [hw0]
      | succ k ih =>
        have hfk := ih (by omega)
        cases hfk1 : f (walk (k + 1))
        · exact False.elim (hnone k (by omega) hfk hfk1)
        · rfl
    have := (hall n le_rfl).symm.trans (hwn ▸ hb₀)
    exact Bool.noConfusion this
  obtain ⟨k, hkn, hfk, hfk1⟩ := hex
  refine ⟨walk k, walk (k + 1), hfk, hfk1, ?_⟩
  have hneq : walk k ≠ walk (k + 1) := fun heq =>
    Bool.noConfusion (hfk.symm.trans (heq ▸ hfk1))
  have hagree : ∀ j : Fin n, j ≠ ⟨k, hkn⟩ → walk k j = walk (k + 1) j := by
    intro j hj
    have hjk : j.val ≠ k := fun hv => hj (Fin.ext hv)
    simp only [walk]
    by_cases hlt : j.val < k
    · have hlt1 : j.val < k + 1 := by omega
      simp [hlt, hlt1]
    · have hlt1 : ¬ j.val < k + 1 := by omega
      simp [hlt, hlt1]
  have hdiff_k : walk k ⟨k, hkn⟩ ≠ walk (k + 1) ⟨k, hkn⟩ := by
    intro heqk
    apply hneq
    funext j
    by_cases hj : j = ⟨k, hkn⟩
    · exact hj ▸ heqk
    · exact hagree j hj
  have hfilt : (Finset.univ.filter fun j : Fin n => walk k j ≠ walk (k + 1) j) = {⟨k, hkn⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hne => by_contra fun hj => hne (hagree j hj), fun hj => hj ▸ hdiff_k⟩
  simp [hammingDist, hfilt]

theorem exists_attains_khrapchenkoAlph {Alph : Type*} [Finite Alph] [DecidableEq Alph] {n : ℕ}
    {f : (Fin n → Alph) → Bool} (hf : ¬ IsConstant f) :
    ∃ (A B : Finset (Fin n → Alph)), IsValidCut f A B ∧
      khrapchenkoAlph f = khrCutVal A B ∧
      0 < khrapchenkoAlph f ∧
      ∀ A' B' : Finset (Fin n → Alph), IsValidCut f A' B' →
        khrCutVal A' B' ≤ khrapchenkoAlph f := by
  classical
  rcases nonempty_fintype Alph with ⟨_⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, hdist⟩ := exists_hammingDist_one_of_not_isConstant hf
  let T := {p : Finset (Fin n → Alph) × Finset (Fin n → Alph) // IsValidCut f p.1 p.2}
  have hT_ne : (Finset.univ : Finset T).Nonempty :=
    ⟨⟨({a₀}, {b₀}), by simp [IsValidCut, ha₀, hb₀]⟩, Finset.mem_univ _⟩
  let score (t : T) : ℝ := khrCutVal t.1.1 t.1.2
  obtain ⟨t_max, _, ht_max⟩ := Finset.exists_max_image Finset.univ score hT_ne
  have hset_eq : {v : ℝ | ∃ A B, IsValidCut f A B ∧ v = khrCutVal A B} =
      ↑((Finset.univ : Finset T).image score) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range]
    exact ⟨fun ⟨A, B, h, hv⟩ => ⟨⟨(A, B), h⟩, hv.symm⟩,
      fun ⟨⟨⟨A, B⟩, h⟩, hv⟩ => ⟨A, B, h, hv.symm⟩⟩
  have hsup_eq : khrapchenkoAlph f = score t_max := by
    unfold khrapchenkoAlph
    rw [hset_eq]
    refine le_antisymm
      (csSup_le ⟨score t_max, by simp⟩ fun v hv => by
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hv
        obtain ⟨t', rfl⟩ := hv; exact ht_max t' (Finset.mem_univ _))
      (le_csSup (Finset.finite_toSet _).bddAbove (by simp))
  have hpos_singleton : 0 < khrCutVal ({a₀} : Finset (Fin n → Alph)) {b₀} := by
    have hedge : (a₀, b₀) ∈ hammingEdgesAlph ({a₀} : Finset (Fin n → Alph)) {b₀} := by
      simp [hammingEdgesAlph, hdist]
    have hc_pos : 1 ≤ (hammingEdgesAlph ({a₀} : Finset (Fin n → Alph)) {b₀}).card :=
      Finset.card_pos.mpr ⟨(a₀, b₀), hedge⟩
    unfold khrCutVal
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, div_one]
    have : (1 : ℝ) ≤ (hammingEdgesAlph ({a₀} : Finset (Fin n → Alph)) {b₀}).card := by
      exact_mod_cast hc_pos
    positivity
  have hpos : 0 < score t_max := lt_of_lt_of_le hpos_singleton
    (ht_max ⟨({a₀}, {b₀}), by simp [IsValidCut, ha₀, hb₀]⟩ (Finset.mem_univ _))
  exact ⟨t_max.1.1, t_max.1.2, t_max.2, hsup_eq, hsup_eq ▸ hpos,
    fun A' B' h' => hsup_eq ▸ ht_max ⟨(A', B'), h'⟩ (Finset.mem_univ _)⟩

theorem exists_attains_khrapchenkoMinAlph {Alph : Type*} [Finite Alph] [DecidableEq Alph] {n : ℕ}
    {f : (Fin n → Alph) → Bool} (hf : ¬ IsConstant f) :
    ∃ (A B : Finset (Fin n → Alph)) (h : IsValidCut f A B),
      khrapchenkoMinAlph f = (khrMinCutVal A B h.2.2.1 h.2.2.2 : ℝ) ∧
      1 ≤ khrapchenkoMinAlph f ∧
      ∀ (A' B' : Finset (Fin n → Alph)) (h' : IsValidCut f A' B'),
        (khrMinCutVal A' B' h'.2.2.1 h'.2.2.2 : ℝ) ≤ khrapchenkoMinAlph f := by
  classical
  rcases nonempty_fintype Alph with ⟨_⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, hdist⟩ := exists_hammingDist_one_of_not_isConstant hf
  let T := {p : Finset (Fin n → Alph) × Finset (Fin n → Alph) // IsValidCut f p.1 p.2}
  have hT_ne : (Finset.univ : Finset T).Nonempty :=
    ⟨⟨({a₀}, {b₀}), by simp [IsValidCut, ha₀, hb₀]⟩, Finset.mem_univ _⟩
  let score (t : T) : ℝ := (khrMinCutVal t.1.1 t.1.2 t.2.2.2.1 t.2.2.2.2 : ℝ)
  obtain ⟨t_max, _, ht_max⟩ := Finset.exists_max_image Finset.univ score hT_ne
  have hset_eq : {v : ℝ | ∃ (A B : Finset (Fin n → Alph)) (h : IsValidCut f A B),
      v = (khrMinCutVal A B h.2.2.1 h.2.2.2 : ℝ)} =
      ↑((Finset.univ : Finset T).image score) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range]
    exact ⟨fun ⟨A, B, h, hv⟩ => ⟨⟨(A, B), h⟩, hv.symm⟩,
      fun ⟨⟨⟨A, B⟩, h⟩, hv⟩ => ⟨A, B, h, hv.symm⟩⟩
  have hsup_eq : khrapchenkoMinAlph f = score t_max := by
    unfold khrapchenkoMinAlph
    rw [hset_eq]
    refine le_antisymm
      (csSup_le ⟨score t_max, by simp⟩ fun v hv => by
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hv
        obtain ⟨t', rfl⟩ := hv; exact ht_max t' (Finset.mem_univ _))
      (le_csSup (Finset.finite_toSet _).bddAbove (by simp))
  have h1_singleton : (1 : ℝ) ≤ score ⟨({a₀}, {b₀}), by simp [IsValidCut, ha₀, hb₀]⟩ := by
    dsimp only [score, khrMinCutVal]
    simp [Finset.filter_singleton, hdist]
  have hge1 : 1 ≤ score t_max := h1_singleton.trans (ht_max _ (Finset.mem_univ _))
  exact ⟨t_max.1.1, t_max.1.2, t_max.2, hsup_eq, hsup_eq ▸ hge1,
    fun A' B' h' => hsup_eq ▸ ht_max ⟨(A', B'), h'⟩ (Finset.mem_univ _)⟩

theorem khrapchenkoAlph_eq_zero_of_isConstant {Alph : Type*} [DecidableEq Alph]
    {n : ℕ} {f : (Fin n → Alph) → Bool} (hf : IsConstant f) :
    khrapchenkoAlph f = 0 ∧ khrapchenkoMinAlph f = 0 := by
  have hemp1 : {v : ℝ | ∃ A B, IsValidCut f A B ∧ v = khrCutVal A B} = ∅ := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, B, h, -⟩
    obtain ⟨a, ha⟩ := h.2.2.1; obtain ⟨b, hb⟩ := h.2.2.2
    exact not_isConstant_iff.mpr ⟨⟨a, h.1 a ha⟩, ⟨b, h.2.1 b hb⟩⟩ hf
  have hemp2 : {v : ℝ | ∃ (A B : Finset (Fin n → Alph)) (h : IsValidCut f A B),
      v = (khrMinCutVal A B h.2.2.1 h.2.2.2 : ℝ)} = ∅ := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, B, h, -⟩
    obtain ⟨a, ha⟩ := h.2.2.1; obtain ⟨b, hb⟩ := h.2.2.2
    exact not_isConstant_iff.mpr ⟨⟨a, h.1 a ha⟩, ⟨b, h.2.1 b hb⟩⟩ hf
  simp [khrapchenkoAlph, khrapchenkoMinAlph, hemp1, hemp2]

theorem khrapchenko_eq_zero_of_isConstant {n : ℕ} {f : BoolFun n} (hf : IsConstant f) :
    khrapchenko f = 0 :=
  (khrapchenkoAlph_eq_zero_of_isConstant hf).1

/-- **Theorem 7.10** (`thm:khrapchenko-formula-size`, Khrapchenko 1972, `v019a007.tex:2115-2118`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, $L(f) \ge \mathrm{Khr}(f)$. -/
theorem thm_khrapchenko_formula_size {n : ℕ} (f : BoolFun n) :
    khrapchenko f ≤ (formulaComplexity f : ℝ) := by
  by_cases hf : IsConstant f
  · rw [khrapchenko, (khrapchenkoAlph_eq_zero_of_isConstant hf).1]
    exact Nat.cast_nonneg _
  · obtain ⟨A, B, h, heq, -, -⟩ := exists_attains_khrapchenkoAlph hf
    rw [khrapchenko, heq]
    unfold khrCutVal
    rw [hammingEdgesAlph_eq_hammingEdges]
    obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
    have hkhr := F.sq_card_hammingEdges_le
      (fun a ha => (hF a).trans (h.1 a ha))
      (fun b hb => (hF b).trans (h.2.1 b hb))
    rw [hFL] at hkhr
    have hAB_pos : (0 : ℝ) < (A.card : ℝ) * B.card :=
      mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h.2.2.1))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr h.2.2.2))
    rw [div_le_iff₀ hAB_pos]
    have hkhr_real : ((hammingEdges A B).card : ℝ) ^ 2 ≤
        (formulaComplexity f : ℝ) * A.card * B.card := by exact_mod_cast hkhr
    linarith

theorem card_hammingEdgesAlph_eq_sum_left {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (A B : Finset (Fin n → Alph)) :
    (hammingEdgesAlph A B).card = ∑ a ∈ A, (B.filter fun b => hammingDist a b = 1).card := by
  have heq : hammingEdgesAlph A B =
      A.biUnion fun a => (B.filter fun b => hammingDist a b = 1).map
        ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [hammingEdgesAlph, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map]
    exact ⟨fun ⟨⟨ha, hb⟩, hd⟩ => ⟨a, ha, b, ⟨hb, hd⟩, rfl⟩,
      fun ⟨a', ha', b', ⟨hb', hd⟩, h⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨⟨ha', hb'⟩, hd⟩⟩
  rw [heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun a _ => Finset.card_map _
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨_, -, rfl⟩ := hp1
    obtain ⟨_, -, heq_p⟩ := hp2
    exact (Prod.mk.inj heq_p).1.symm

theorem card_hammingEdgesAlph_eq_sum_right {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (A B : Finset (Fin n → Alph)) :
    (hammingEdgesAlph A B).card = ∑ b ∈ B, (A.filter fun a => hammingDist a b = 1).card := by
  have heq : hammingEdgesAlph A B =
      B.biUnion fun b => (A.filter fun a => hammingDist a b = 1).map
        ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨a, b⟩
    simp only [hammingEdgesAlph, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map]
    exact ⟨fun ⟨⟨ha, hb⟩, hd⟩ => ⟨b, hb, a, ⟨ha, hd⟩, rfl⟩,
      fun ⟨b', hb', a', ⟨ha', hd⟩, h⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨⟨ha', hb'⟩, hd⟩⟩
  rw [heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun b _ => Finset.card_map _
  · intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨_, -, rfl⟩ := hp1
    obtain ⟨_, -, heq_p⟩ := hp2
    exact (Prod.mk.inj heq_p).2.symm

/-- **Claim C.1** (`claim:K-Kmin`, `v019a007.tex:2847-2897`):
for every finite alphabet `Alph` and function $f : \Sigma^n \to \{0, 1\}$,
$\frac{\mathrm{Khr}(f)}{4} \le \mathrm{Khr}_{\min}(f) \le \mathrm{Khr}(f)$. -/
theorem claim_K_Kmin {Alph : Type*} [Finite Alph] [DecidableEq Alph] {n : ℕ}
    (f : (Fin n → Alph) → Bool) :
    khrapchenkoAlph f / 4 ≤ khrapchenkoMinAlph f ∧
      khrapchenkoMinAlph f ≤ khrapchenkoAlph f := by
  classical
  by_cases hf : IsConstant f
  · obtain ⟨h1, h2⟩ := khrapchenkoAlph_eq_zero_of_isConstant hf
    simp [h1, h2]
  · obtain ⟨A, B, hAB, hkhr_eq, hkhr_pos, hkhr_max⟩ := exists_attains_khrapchenkoAlph hf
    obtain ⟨Amin, Bmin, hABmin, hkmin_eq, -, hkmin_max⟩ := exists_attains_khrapchenkoMinAlph hf
    refine ⟨?_, ?_⟩
    · -- Lower bound: at maximizer (A, B) of khrCutVal, min-degree ≥ average-degree / 2!
      have hE_pos : 0 < (hammingEdgesAlph A B).card := by
        by_contra h0
        have hc0 : (hammingEdgesAlph A B).card = 0 := by omega
        rw [hkhr_eq] at hkhr_pos
        simp [khrCutVal, hc0] at hkhr_pos
      have hE_real_pos : (0 : ℝ) < (hammingEdgesAlph A B).card := Nat.cast_pos.mpr hE_pos
      have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hAB.2.2.1)
      have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hAB.2.2.2)
      have hmin_A : ∀ a ∈ A,
          ((hammingEdgesAlph A B).card : ℝ) / (2 * A.card) ≤
            ((B.filter fun b => hammingDist a b = 1).card : ℝ) := by
        intro a ha
        by_contra hlt
        push Not at hlt
        -- Cannot have A.card = 1
        have hA_gt1 : 1 < A.card := by
          by_contra hle1
          have hcard1 : A.card = 1 := by
            have := Finset.card_pos.mpr hAB.2.2.1; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
          subst hx
          have ha_eq : a = x := Finset.mem_singleton.mp ha
          subst ha_eq
          have hsum := card_hammingEdgesAlph_eq_sum_left ({a} : Finset (Fin n → Alph)) B
          simp only [Finset.sum_singleton, Finset.card_singleton] at hsum hlt
          rw [← hsum] at hlt
          linarith
        let A' := A.erase a
        have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem ha]; omega)
        have hAB' : IsValidCut f A' B :=
          ⟨fun x hx => hAB.1 x (Finset.mem_of_mem_erase hx), hAB.2.1, hA'_ne, hAB.2.2.2⟩
        have hE_split : (hammingEdgesAlph A' B).card +
            (B.filter fun b => hammingDist a b = 1).card = (hammingEdgesAlph A B).card := by
          rw [card_hammingEdgesAlph_eq_sum_left A B, card_hammingEdgesAlph_eq_sum_left A' B,
            ← Finset.add_sum_erase A _ ha, add_comm]
        have hE'_gt : ((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (A.card : ℝ))) <
            (hammingEdgesAlph A' B).card := by
          have hcast : ((hammingEdgesAlph A' B).card : ℝ) +
              (B.filter fun b => hammingDist a b = 1).card = (hammingEdgesAlph A B).card := by
            exact_mod_cast hE_split
          have : ((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (A.card : ℝ))) =
              (hammingEdgesAlph A B).card - ((hammingEdgesAlph A B).card : ℝ) / (2 * A.card) := by
            ring
          linarith
        have hA'_card : (A'.card : ℝ) = (A.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem ha, Nat.cast_sub (by omega), Nat.cast_one]
        have hA2_real : (2 : ℝ) ≤ A.card := by exact_mod_cast hA_gt1
        have h1m_pos : 0 < 1 - 1 / (2 * (A.card : ℝ)) := by
          have : 1 / (2 * (A.card : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        have hsq_gt : (((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (A.card : ℝ)))) ^ 2 <
            ((hammingEdgesAlph A' B).card : ℝ) ^ 2 :=
          sq_lt_sq' (by nlinarith) hE'_gt
        have hcut_gt : khrCutVal A B < khrCutVal A' B := by
          unfold khrCutVal
          rw [hA'_card]
          have hden' : 0 < ((A.card : ℝ) - 1) * B.card := mul_pos (by linarith) hB_pos
          have hden : 0 < (A.card : ℝ) * B.card := mul_pos hA_pos hB_pos
          rw [div_lt_div_iff₀ hden hden']
          -- Need E^2 * (|A| - 1) * |B| < E'^2 * |A| * |B|
          have halg : ((hammingEdgesAlph A B).card : ℝ) ^ 2 * ((A.card : ℝ) - 1) <
              (((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (A.card : ℝ)))) ^ 2 * A.card := by
            have hA_ne : (A.card : ℝ) ≠ 0 := hA_pos.ne'
            have hdiff : (((hammingEdgesAlph A B).card : ℝ) *
                (1 - 1 / (2 * (A.card : ℝ)))) ^ 2 * A.card -
                ((hammingEdgesAlph A B).card : ℝ) ^ 2 * ((A.card : ℝ) - 1) =
                ((hammingEdgesAlph A B).card : ℝ) ^ 2 / (4 * A.card) := by
              field_simp [hA_ne]
              ring
            have hpos_rhs : 0 < ((hammingEdgesAlph A B).card : ℝ) ^ 2 / (4 * A.card) := by
              positivity
            linarith
          nlinarith
        have hle_max := hkhr_max A' B hAB'
        rw [hkhr_eq] at hle_max
        linarith
      have hmin_B : ∀ b ∈ B,
          ((hammingEdgesAlph A B).card : ℝ) / (2 * B.card) ≤
            ((A.filter fun a => hammingDist a b = 1).card : ℝ) := by
        intro b hb
        by_contra hlt
        push Not at hlt
        have hB_gt1 : 1 < B.card := by
          by_contra hle1
          have hcard1 : B.card = 1 := by
            have := Finset.card_pos.mpr hAB.2.2.2; omega
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
          subst hy
          have hb_eq : b = y := Finset.mem_singleton.mp hb
          subst hb_eq
          have hsum := card_hammingEdgesAlph_eq_sum_right A ({b} : Finset (Fin n → Alph))
          simp only [Finset.sum_singleton, Finset.card_singleton] at hsum hlt
          rw [← hsum] at hlt
          linarith
        let B' := B.erase b
        have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hb]; omega)
        have hAB' : IsValidCut f A B' :=
          ⟨hAB.1, fun y hy => hAB.2.1 y (Finset.mem_of_mem_erase hy), hAB.2.2.1, hB'_ne⟩
        have hE_split : (hammingEdgesAlph A B').card +
            (A.filter fun a => hammingDist a b = 1).card = (hammingEdgesAlph A B).card := by
          rw [card_hammingEdgesAlph_eq_sum_right A B, card_hammingEdgesAlph_eq_sum_right A B',
            ← Finset.add_sum_erase B _ hb, add_comm]
        have hE'_gt : ((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (B.card : ℝ))) <
            (hammingEdgesAlph A B').card := by
          have hcast : ((hammingEdgesAlph A B').card : ℝ) +
              (A.filter fun a => hammingDist a b = 1).card = (hammingEdgesAlph A B).card := by
            exact_mod_cast hE_split
          have : ((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (B.card : ℝ))) =
              (hammingEdgesAlph A B).card - ((hammingEdgesAlph A B).card : ℝ) / (2 * B.card) := by
            ring
          linarith
        have hB'_card : (B'.card : ℝ) = (B.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hb, Nat.cast_sub (by omega), Nat.cast_one]
        have hB2_real : (2 : ℝ) ≤ B.card := by exact_mod_cast hB_gt1
        have hsq_gt : (((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (B.card : ℝ)))) ^ 2 <
            ((hammingEdgesAlph A B').card : ℝ) ^ 2 :=
          sq_lt_sq' (by
            have : 1 / (2 * (B.card : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            nlinarith) hE'_gt
        have hcut_gt : khrCutVal A B < khrCutVal A B' := by
          unfold khrCutVal
          rw [hB'_card]
          have hden' : 0 < (A.card : ℝ) * ((B.card : ℝ) - 1) := mul_pos hA_pos (by linarith)
          have hden : 0 < (A.card : ℝ) * B.card := mul_pos hA_pos hB_pos
          rw [div_lt_div_iff₀ hden hden']
          have halg : ((hammingEdgesAlph A B).card : ℝ) ^ 2 * ((B.card : ℝ) - 1) <
              (((hammingEdgesAlph A B).card : ℝ) * (1 - 1 / (2 * (B.card : ℝ)))) ^ 2 * B.card := by
            have hB_ne : (B.card : ℝ) ≠ 0 := hB_pos.ne'
            have hdiff : (((hammingEdgesAlph A B).card : ℝ) *
                (1 - 1 / (2 * (B.card : ℝ)))) ^ 2 * B.card -
                ((hammingEdgesAlph A B).card : ℝ) ^ 2 * ((B.card : ℝ) - 1) =
                ((hammingEdgesAlph A B).card : ℝ) ^ 2 / (4 * B.card) := by
              field_simp [hB_ne]; ring
            have hpos_rhs : 0 < ((hammingEdgesAlph A B).card : ℝ) ^ 2 / (4 * B.card) := by
              positivity
            linarith
          nlinarith
        have hle_max := hkhr_max A B' hAB'
        rw [hkhr_eq] at hle_max
        linarith
      -- Deduce inf'_A ≥ |E| / (2|A|) and inf'_B ≥ |E| / (2|B|)
      obtain ⟨a_min, ha_min, ha_eq⟩ := Finset.exists_mem_eq_inf' hAB.2.2.1
        (fun a => (B.filter fun b => hammingDist a b = 1).card)
      obtain ⟨b_min, hb_min, hb_eq⟩ := Finset.exists_mem_eq_inf' hAB.2.2.2
        (fun b => (A.filter fun a => hammingDist a b = 1).card)
      have h1 : ((hammingEdgesAlph A B).card : ℝ) / (2 * A.card) ≤
          ((A.inf' hAB.2.2.1 fun a => (B.filter fun b => hammingDist a b = 1).card : ℕ) : ℝ) := by
        rw [ha_eq]; exact hmin_A a_min ha_min
      have h2 : ((hammingEdgesAlph A B).card : ℝ) / (2 * B.card) ≤
          ((B.inf' hAB.2.2.2 fun b => (A.filter fun a => hammingDist a b = 1).card : ℕ) : ℝ) := by
        rw [hb_eq]; exact hmin_B b_min hb_min
      calc khrapchenkoAlph f / 4
          = (((hammingEdgesAlph A B).card : ℝ) / (2 * A.card)) *
              (((hammingEdgesAlph A B).card : ℝ) / (2 * B.card)) := by
            rw [hkhr_eq]; unfold khrCutVal; ring
        _ ≤ (khrMinCutVal A B hAB.2.2.1 hAB.2.2.2 : ℝ) := by
            unfold khrMinCutVal; rw [Nat.cast_mul]
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ khrapchenkoMinAlph f := hkmin_max A B hAB
    · -- Upper bound: khrMinCutVal Amin Bmin ≤ khrCutVal Amin Bmin ≤ khrapchenkoAlph f
      rw [hkmin_eq]
      refine (?_ : (khrMinCutVal Amin Bmin hABmin.2.2.1 hABmin.2.2.2 : ℝ) ≤
        khrCutVal Amin Bmin).trans (hkhr_max Amin Bmin hABmin)
      unfold khrMinCutVal khrCutVal
      have hA_pos : (0 : ℝ) < Amin.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hABmin.2.2.1)
      have hB_pos : (0 : ℝ) < Bmin.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hABmin.2.2.2)
      rw [le_div_iff₀ (mul_pos hA_pos hB_pos)]
      have heA : Amin.card *
          (Amin.inf' hABmin.2.2.1 fun a => (Bmin.filter fun b => hammingDist a b = 1).card) ≤
          (hammingEdgesAlph Amin Bmin).card := by
        rw [card_hammingEdgesAlph_eq_sum_left, ← smul_eq_mul]
        exact Finset.card_nsmul_le_sum Amin _ _ fun a ha => Finset.inf'_le _ ha
      have heB : Bmin.card *
          (Bmin.inf' hABmin.2.2.2 fun b => (Amin.filter fun a => hammingDist a b = 1).card) ≤
          (hammingEdgesAlph Amin Bmin).card := by
        rw [card_hammingEdgesAlph_eq_sum_right, ← smul_eq_mul]
        exact Finset.card_nsmul_le_sum Bmin _ _ fun b hb => Finset.inf'_le _ hb
      have hmul : (Amin.card *
          (Amin.inf' hABmin.2.2.1 fun a => (Bmin.filter fun b => hammingDist a b = 1).card)) *
          (Bmin.card *
            (Bmin.inf' hABmin.2.2.2 fun b => (Amin.filter fun a => hammingDist a b = 1).card)) ≤
          (hammingEdgesAlph Amin Bmin).card ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul heA heB
      have hmul_real : ((Amin.card : ℝ) *
          ((Amin.inf' hABmin.2.2.1 fun a =>
            (Bmin.filter fun b => hammingDist a b = 1).card : ℕ) : ℝ)) *
          ((Bmin.card : ℝ) *
            ((Bmin.inf' hABmin.2.2.2 fun b =>
              (Amin.filter fun a => hammingDist a b = 1).card : ℕ) : ℝ)) ≤
          ((hammingEdgesAlph Amin Bmin).card : ℝ) ^ 2 := by exact_mod_cast hmul
      push_cast
      linarith

/-! ## Appendix B: Min-Entropy Khrapchenko Bound $\mathrm{Khr}_{H_\infty}(f)$ -/

/-- Conditional min-entropy $H_\infty(\boldsymbol{x} \mid \boldsymbol{y}) =
\min_{x, y \in \mathrm{supp}(\boldsymbol{y})} \log_2 \frac{1}{\Pr[\boldsymbol{x} = x \mid
\boldsymbol{y} = y]}$ (`v019a007.tex:2631-2633`). -/
noncomputable def condMinEntropy {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    (μ : PMF Ω) (rvX : Ω → X) (rvY : Ω → Y) : ℝ :=
  if h : (Finset.univ : Finset (Y × X)).Nonempty then
    -Real.logb 2 (Finset.univ.sup' h fun p =>
      condProbPMF μ {ω | rvX ω = p.2} {ω | rvY ω = p.1})
  else 0

/-- **Definition B.2** (`def:min-entropy-khrapchenko`, `v019a007.tex:2635-2648`):
a joint distribution $\mu$ on $\Sigma^n \times \Sigma^n$ is a *Khrapchenko distribution* for $f$
when every pair $(a, b) \in \mathrm{supp}(\mu)$ satisfies $f(a) = 1$, $f(b) = 0$, and
$\mathrm{hammingDist}(a, b) = 1$. -/
@[expose] def IsKhrapchenkoDist {Alph : Type*} [DecidableEq Alph] {n : ℕ}
    (f : (Fin n → Alph) → Bool)
    (μ : PMF ((Fin n → Alph) × (Fin n → Alph))) : Prop :=
  ∀ p ∈ μ.support, f p.1 = true ∧ f p.2 = false ∧ hammingDist p.1 p.2 = 1

/-- Unique differing coordinate $\boldsymbol{i}(a, b)$ of a Hamming-1 pair (`0` off-support). -/
noncomputable def uniqueDiffCoord {Alph : Type*} [DecidableEq Alph] {n : ℕ} [NeZero n]
    (p : (Fin n → Alph) × (Fin n → Alph)) : Fin n :=
  if h : ∃ i : Fin n, p.1 i ≠ p.2 i then Classical.choose h else 0

private theorem uniqueDiffCoord_eq_iff_of_hammingDist_one {Alph : Type*} [DecidableEq Alph]
    {n : ℕ} [NeZero n] {p : (Fin n → Alph) × (Fin n → Alph)} (hd : hammingDist p.1 p.2 = 1)
    (i : Fin n) :
    uniqueDiffCoord p = i ↔ p.1 i ≠ p.2 i := by
  obtain ⟨l, hl, hother⟩ := hammingDist_eq_one_iff.mp hd
  have hex : ∃ j : Fin n, p.1 j ≠ p.2 j := ⟨l, hl⟩
  have hspec := Classical.choose_spec hex
  have hfl : Classical.choose hex = l := by_contra fun hne => hspec (hother _ hne)
  simp only [uniqueDiffCoord, hex, ↓reduceDIte, hfl]
  exact ⟨fun hi => hi ▸ hl, fun hne => (by_contra fun hil => hne (hother i hil)).symm⟩

/-- Maximal conditional coordinate-disagreement probability given $\boldsymbol{b} = b$. -/
@[expose] noncomputable def khrDistQ0 {Alph : Type*} [Fintype Alph] {n : ℕ}
    (μ : PMF ((Fin n → Alph) × (Fin n → Alph))) : ℝ :=
  if h : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty then
    Finset.univ.sup' h fun p => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.2 = p.1}
  else 0

/-- Maximal conditional coordinate-disagreement probability given $\boldsymbol{a} = a$. -/
@[expose] noncomputable def khrDistQ1 {Alph : Type*} [Fintype Alph] {n : ℕ}
    (μ : PMF ((Fin n → Alph) × (Fin n → Alph))) : ℝ :=
  if h : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty then
    Finset.univ.sup' h fun p => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.1 = p.1}
  else 0

/-- Objective $2^{H_\infty(\boldsymbol{i} \mid \boldsymbol{a}) +
H_\infty(\boldsymbol{i} \mid \boldsymbol{b})} = \frac{1}{q_1(\mu) \cdot q_0(\mu)}$ of a
Khrapchenko distribution (`v019a007.tex:2644-2646`). -/
@[expose] noncomputable def khrDistVal {Alph : Type*} [Fintype Alph] {n : ℕ}
    (μ : PMF ((Fin n → Alph) × (Fin n → Alph))) : ℝ :=
  (1 / khrDistQ1 μ) * (1 / khrDistQ0 μ)

theorem khrDistVal_eq {Alph : Type*} [Fintype Alph] {n : ℕ}
    (μ : PMF ((Fin n → Alph) × (Fin n → Alph))) :
    khrDistVal μ = (1 / khrDistQ1 μ) * (1 / khrDistQ0 μ) := rfl

theorem khrDistQ0_le_of_forall {Alph : Type*} [Fintype Alph] [Nonempty Alph] {n : ℕ} [NeZero n]
    {μ : PMF ((Fin n → Alph) × (Fin n → Alph))} {q : ℝ}
    (h : ∀ b i, condProbPMF μ {p | p.1 i ≠ p.2 i} {p | p.2 = b} ≤ q) : khrDistQ0 μ ≤ q := by
  have hne : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [khrDistQ0, hne, ↓reduceDIte]; exact Finset.sup'_le hne _ fun ⟨b, i⟩ _ => h b i

theorem khrDistQ1_le_of_forall {Alph : Type*} [Fintype Alph] [Nonempty Alph] {n : ℕ} [NeZero n]
    {μ : PMF ((Fin n → Alph) × (Fin n → Alph))} {q : ℝ}
    (h : ∀ a i, condProbPMF μ {p | p.1 i ≠ p.2 i} {p | p.1 = a} ≤ q) : khrDistQ1 μ ≤ q := by
  have hne : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [khrDistQ1, hne, ↓reduceDIte]; exact Finset.sup'_le hne _ fun ⟨a, i⟩ _ => h a i

/-- **Definition B.2** (`def:min-entropy-khrapchenko`, `v019a007.tex:2635-2648`):
the min-entropy Khrapchenko bound $\mathrm{Khr}_{H_\infty}(f)$ over a finite alphabet `Alph`. -/
@[expose] noncomputable def minEntropyKhrapchenko {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    {n : ℕ} (f : (Fin n → Alph) → Bool) : ℝ :=
  sSup {v : ℝ | ∃ μ : PMF ((Fin n → Alph) × (Fin n → Alph)),
    IsKhrapchenkoDist f μ ∧ v = khrDistVal μ}

theorem condProb_le_khrDistQ0 {Alph : Type*} [Fintype Alph]
    [Nonempty Alph] {n : ℕ} [NeZero n] (μ : PMF ((Fin n → Alph) × (Fin n → Alph)))
    (b : Fin n → Alph) (i : Fin n) :
    condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = b} ≤ khrDistQ0 μ := by
  have hne : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [khrDistQ0, hne, ↓reduceDIte]
  exact Finset.le_sup'
    (fun p : (Fin n → Alph) × Fin n => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.2 = p.1})
    (Finset.mem_univ (b, i))

theorem condProb_le_khrDistQ1 {Alph : Type*} [Fintype Alph]
    [Nonempty Alph] {n : ℕ} [NeZero n] (μ : PMF ((Fin n → Alph) × (Fin n → Alph)))
    (a : Fin n → Alph) (i : Fin n) :
    condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = a} ≤ khrDistQ1 μ := by
  have hne : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty := Finset.univ_nonempty
  simp only [khrDistQ1, hne, ↓reduceDIte]
  exact Finset.le_sup'
    (fun p : (Fin n → Alph) × Fin n => condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.1 = p.1})
    (Finset.mem_univ (a, i))

theorem one_div_le_khrDistQ0_and_Q1 {Alph : Type*} [Fintype Alph] [DecidableEq Alph] {n : ℕ}
    {f : (Fin n → Alph) → Bool} {μ : PMF ((Fin n → Alph) × (Fin n → Alph))}
    (hμ : IsKhrapchenkoDist f μ) :
    1 / (n : ℝ) ≤ khrDistQ0 μ ∧ khrDistQ0 μ ≤ 1 ∧
      1 / (n : ℝ) ≤ khrDistQ1 μ ∧ khrDistQ1 μ ≤ 1 := by
  obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
  have : Nonempty Alph := by
    obtain ⟨i₀, _, -⟩ := hammingDist_eq_one_iff.mp (hμ p₀ hp₀).2.2
    exact ⟨p₀.1 i₀⟩
  have hn_ne : NeZero n := ⟨by
    rintro rfl
    obtain ⟨i₀, _, -⟩ := hammingDist_eq_one_iff.mp (hμ p₀ hp₀).2.2
    exact i₀.elim0⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hne : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty := Finset.univ_nonempty
  have hcond_le1 : ∀ A B : Set ((Fin n → Alph) × (Fin n → Alph)), condProbPMF μ A B ≤ 1 :=
    fun A B => condProbPMF_le_of_mul_le zero_le_one
      ((probPMF_mono μ Set.inter_subset_right).trans_eq (one_mul _).symm)
  have hq0_le1 : khrDistQ0 μ ≤ 1 := by
    simp only [khrDistQ0, hne, ↓reduceDIte]; exact Finset.sup'_le hne _ fun _ _ => hcond_le1 _ _
  have hq1_le1 : khrDistQ1 μ ≤ 1 := by
    simp only [khrDistQ1, hne, ↓reduceDIte]; exact Finset.sup'_le hne _ fun _ _ => hcond_le1 _ _
  have hp₀_pos : 0 < (μ p₀).toReal := ENNReal.toReal_pos hp₀ (PMF.apply_ne_top _ _)
  have hb_pos : 0 < probPMF μ {q | q.2 = p₀.2} :=
    lt_of_lt_of_le hp₀_pos (by
      rw [← probPMF_singleton μ p₀]
      exact probPMF_mono μ fun q hq => by rw [Set.mem_singleton_iff.mp hq]; rfl)
  have ha_pos : 0 < probPMF μ {q | q.1 = p₀.1} :=
    lt_of_lt_of_le hp₀_pos (by
      rw [← probPMF_singleton μ p₀]
      exact probPMF_mono μ fun q hq => by rw [Set.mem_singleton_iff.mp hq]; rfl)
  have hsum_q0 : 1 ≤ ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2} := by
    have h1 : ∀ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2} =
        probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2}) / probPMF μ {q | q.2 = p₀.2} :=
      fun _ => condProbPMF_of_ne_zero _ _ _ hb_pos.ne'
    simp_rw [h1, ← Finset.sum_div, one_le_div hb_pos]
    calc probPMF μ {q | q.2 = p₀.2}
        = probPMF μ ({q | ∃ i : Fin n, q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2}) :=
          probPMF_eq_of_support μ fun q hqs => by
            obtain ⟨i₀, hi₀, -⟩ := hammingDist_eq_one_iff.mp (hμ q hqs).2.2
            exact ⟨fun h => ⟨⟨i₀, hi₀⟩, h⟩, fun h => h.2⟩
      _ = probPMF μ (⋃ i ∈ (Finset.univ : Finset (Fin n)),
            {q | q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2}) := by congr 1; ext; simp
      _ ≤ ∑ i : Fin n, probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = p₀.2}) :=
          probPMF_biUnion_le μ Finset.univ _
  have hsum_q1 : 1 ≤ ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1} := by
    have h1 : ∀ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1} =
        probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1}) / probPMF μ {q | q.1 = p₀.1} :=
      fun _ => condProbPMF_of_ne_zero _ _ _ ha_pos.ne'
    simp_rw [h1, ← Finset.sum_div, one_le_div ha_pos]
    calc probPMF μ {q | q.1 = p₀.1}
        = probPMF μ ({q | ∃ i : Fin n, q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1}) :=
          probPMF_eq_of_support μ fun q hqs => by
            obtain ⟨i₀, hi₀, -⟩ := hammingDist_eq_one_iff.mp (hμ q hqs).2.2
            exact ⟨fun h => ⟨⟨i₀, hi₀⟩, h⟩, fun h => h.2⟩
      _ = probPMF μ (⋃ i ∈ (Finset.univ : Finset (Fin n)),
            {q | q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1}) := by congr 1; ext; simp
      _ ≤ ∑ i : Fin n, probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = p₀.1}) :=
          probPMF_biUnion_le μ Finset.univ _
  have hq0_ge : 1 / (n : ℝ) ≤ khrDistQ0 μ := by
    rw [div_le_iff₀ hn_pos]
    have hle : ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2} ≤
        (n : ℝ) * khrDistQ0 μ := by
      calc ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.2 = p₀.2}
          ≤ ∑ _i : Fin n, khrDistQ0 μ := Finset.sum_le_sum fun i _ => condProb_le_khrDistQ0 μ p₀.2 i
        _ = (n : ℝ) * khrDistQ0 μ := by simp
    linarith [mul_comm (khrDistQ0 μ) (n : ℝ)]
  have hq1_ge : 1 / (n : ℝ) ≤ khrDistQ1 μ := by
    rw [div_le_iff₀ hn_pos]
    have hle : ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1} ≤
        (n : ℝ) * khrDistQ1 μ := by
      calc ∑ i : Fin n, condProbPMF μ {q | q.1 i ≠ q.2 i} {q | q.1 = p₀.1}
          ≤ ∑ _i : Fin n, khrDistQ1 μ := Finset.sum_le_sum fun i _ => condProb_le_khrDistQ1 μ p₀.1 i
        _ = (n : ℝ) * khrDistQ1 μ := by simp
    linarith [mul_comm (khrDistQ1 μ) (n : ℝ)]
  exact ⟨hq0_ge, hq0_le1, hq1_ge, hq1_le1⟩

/-- Equivalence of `khrDistVal μ` with $2^{H_\infty(\boldsymbol{i} \mid \boldsymbol{a}) +
H_\infty(\boldsymbol{i} \mid \boldsymbol{b})}$ (`v019a007.tex:2644-2646`). -/
theorem two_rpow_condMinEntropy_eq_khrDistVal {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    {n : ℕ} [NeZero n] {f : (Fin n → Alph) → Bool}
    {μ : PMF ((Fin n → Alph) × (Fin n → Alph))} (hμ : IsKhrapchenkoDist f μ) :
    (2 : ℝ) ^ (condMinEntropy μ uniqueDiffCoord Prod.fst +
      condMinEntropy μ uniqueDiffCoord Prod.snd) = khrDistVal μ := by
  obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
  have : Nonempty Alph := by
    obtain ⟨i₀, _, -⟩ := hammingDist_eq_one_iff.mp (hμ p₀ hp₀).2.2
    exact ⟨p₀.1 i₀⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_khrDistQ0_and_Q1 hμ
  have hq0_pos : 0 < khrDistQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
  have hq1_pos : 0 < khrDistQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
  have hne : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty := Finset.univ_nonempty
  have hcond1 : ∀ p : (Fin n → Alph) × Fin n,
      condProbPMF μ {q | uniqueDiffCoord q = p.2} {q | q.1 = p.1} =
        condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.1 = p.1} := by
    classical
    intro ⟨a, i⟩
    have hnum : probPMF μ ({q | uniqueDiffCoord q = i} ∩ {q | q.1 = a}) =
        probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = a}) :=
      probPMF_eq_of_support μ fun q hqs => by
        simp [Set.mem_inter_iff, uniqueDiffCoord_eq_iff_of_hammingDist_one (hμ q hqs).2.2 i]
    simp only [condProbPMF_eq_ite, hnum]
  have hcond0 : ∀ p : (Fin n → Alph) × Fin n,
      condProbPMF μ {q | uniqueDiffCoord q = p.2} {q | q.2 = p.1} =
        condProbPMF μ {q | q.1 p.2 ≠ q.2 p.2} {q | q.2 = p.1} := by
    classical
    intro ⟨b, i⟩
    have hnum : probPMF μ ({q | uniqueDiffCoord q = i} ∩ {q | q.2 = b}) =
        probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = b}) :=
      probPMF_eq_of_support μ fun q hqs => by
        simp [Set.mem_inter_iff, uniqueDiffCoord_eq_iff_of_hammingDist_one (hμ q hqs).2.2 i]
    simp only [condProbPMF_eq_ite, hnum]
  have heq1 : condMinEntropy μ uniqueDiffCoord Prod.fst = Real.logb 2 (1 / khrDistQ1 μ) := by
    simp only [condMinEntropy, khrDistQ1, hne, ↓reduceDIte, hcond1, one_div, Real.logb_inv]
  have heq0 : condMinEntropy μ uniqueDiffCoord Prod.snd = Real.logb 2 (1 / khrDistQ0 μ) := by
    simp only [condMinEntropy, khrDistQ0, hne, ↓reduceDIte, hcond0, one_div, Real.logb_inv]
  rw [heq1, heq0, Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rfl

theorem exists_attains_minEntropyKhrapchenko {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    {n : ℕ} {f : (Fin n → Alph) → Bool} (hf : ¬ IsConstant f) :
    ∃ μ₀ : PMF ((Fin n → Alph) × (Fin n → Alph)),
      IsKhrapchenkoDist f μ₀ ∧
      minEntropyKhrapchenko f = khrDistVal μ₀ ∧
      1 ≤ minEntropyKhrapchenko f ∧
      ∀ μ : PMF ((Fin n → Alph) × (Fin n → Alph)),
        IsKhrapchenkoDist f μ → khrDistVal μ ≤ minEntropyKhrapchenko f := by
  classical
  obtain ⟨a₀, b₀, ha₀, hb₀, hdist⟩ := exists_hammingDist_one_of_not_isConstant hf
  obtain ⟨i₀, _, -⟩ := hammingDist_eq_one_iff.mp hdist
  have : Nonempty Alph := ⟨a₀ i₀⟩
  have : NeZero n := ⟨fun hn => by subst hn; exact i₀.elim0⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let S : Finset ((Fin n → Alph) × (Fin n → Alph)) :=
    Finset.univ.filter fun q => f q.1 = true ∧ f q.2 = false ∧ hammingDist q.1 q.2 = 1
  have hS : S.Nonempty := ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀, hb₀, hdist⟩⟩
  have hI : (Finset.univ : Finset ((Fin n → Alph) × Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨μ₀, hμ₀_S, hmin⟩ := exists_min_prod_sup_condRatio hS
    hI (fun p q => decide (q.1 p.2 ≠ q.2 p.2)) (fun p q => decide (q.2 = p.1))
    hI (fun p q => decide (q.1 p.2 ≠ q.2 p.2)) (fun p q => decide (q.1 = p.1))
  have hμ₀_dist : IsKhrapchenkoDist f μ₀ := fun q hq => (Finset.mem_filter.mp (hμ₀_S q hq)).2
  have hQ_eq : ∀ μ,
      (Finset.univ.sup' hI fun p : (Fin n → Alph) × Fin n =>
        condProbPMF μ {q | decide (q.1 p.2 ≠ q.2 p.2) = true} {q | decide (q.2 = p.1) = true}) =
        khrDistQ0 μ ∧
      (Finset.univ.sup' hI fun p : (Fin n → Alph) × Fin n =>
        condProbPMF μ {q | decide (q.1 p.2 ≠ q.2 p.2) = true} {q | decide (q.1 = p.1) = true}) =
        khrDistQ1 μ := fun μ => by simp [khrDistQ0, khrDistQ1, hI]
  have hval_le : ∀ μ, IsKhrapchenkoDist f μ → khrDistVal μ ≤ khrDistVal μ₀ := by
    intro μ hμ
    have hprod_le := hmin μ (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ q hq⟩)
    rw [(hQ_eq μ).1, (hQ_eq μ).2, (hQ_eq μ₀).1, (hQ_eq μ₀).2] at hprod_le
    obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_khrDistQ0_and_Q1 hμ₀_dist
    have hq0_pos : 0 < khrDistQ0 μ₀ := lt_of_lt_of_le (by positivity) hq0_ge
    have hq1_pos : 0 < khrDistQ1 μ₀ := lt_of_lt_of_le (by positivity) hq1_ge
    unfold khrDistVal
    rw [one_div_mul_one_div, one_div_mul_one_div, mul_comm (khrDistQ1 μ), mul_comm (khrDistQ1 μ₀)]
    exact one_div_le_one_div_of_le (mul_pos hq0_pos hq1_pos) hprod_le
  have hsup_eq : minEntropyKhrapchenko f = khrDistVal μ₀ := by
    unfold minEntropyKhrapchenko
    refine le_antisymm
      (csSup_le ⟨khrDistVal μ₀, μ₀, hμ₀_dist, rfl⟩ fun _ ⟨μ, hμ, hv⟩ => hv ▸ hval_le μ hμ)
      (le_csSup ⟨khrDistVal μ₀, fun _ ⟨μ, hμ, hv⟩ => hv ▸ hval_le μ hμ⟩ ⟨μ₀, hμ₀_dist, rfl⟩)
  have hge1 : 1 ≤ khrDistVal μ₀ := by
    obtain ⟨hq0_ge, hq0_le1, hq1_ge, hq1_le1⟩ := one_div_le_khrDistQ0_and_Q1 hμ₀_dist
    have hq0_pos : 0 < khrDistQ0 μ₀ := lt_of_lt_of_le (by positivity) hq0_ge
    have hq1_pos : 0 < khrDistQ1 μ₀ := lt_of_lt_of_le (by positivity) hq1_ge
    unfold khrDistVal
    have h1 : 1 ≤ 1 / khrDistQ1 μ₀ := (one_le_div hq1_pos).mpr hq1_le1
    have h0 : 1 ≤ 1 / khrDistQ0 μ₀ := (one_le_div hq0_pos).mpr hq0_le1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 / khrDistQ1 μ₀) * (1 / khrDistQ0 μ₀) :=
          mul_le_mul h1 h0 zero_le_one (by positivity)
  exact ⟨μ₀, hμ₀_dist, hsup_eq, hsup_eq ▸ hge1, fun μ hμ => hsup_eq ▸ hval_le μ hμ⟩

theorem le_minEntropyKhrapchenko {Alph : Type*} [Fintype Alph] [DecidableEq Alph] {n : ℕ}
    {f : (Fin n → Alph) → Bool} {μ : PMF ((Fin n → Alph) × (Fin n → Alph))}
    (hμ : IsKhrapchenkoDist f μ) :
    khrDistVal μ ≤ minEntropyKhrapchenko f := by
  obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
  have hf : ¬ IsConstant f :=
    not_isConstant_iff.mpr ⟨⟨p₀.1, (hμ p₀ hp₀).1⟩, ⟨p₀.2, (hμ p₀ hp₀).2.1⟩⟩
  obtain ⟨_, -, -, -, hmax⟩ := exists_attains_minEntropyKhrapchenko hf
  exact hmax μ hμ

theorem minEntropyKhrapchenko_eq_zero_of_isConstant {Alph : Type*} [Fintype Alph]
    [DecidableEq Alph] {n : ℕ} {f : (Fin n → Alph) → Bool} (hf : IsConstant f) :
    minEntropyKhrapchenko f = 0 := by
  have hemp : {v : ℝ | ∃ μ, IsKhrapchenkoDist f μ ∧ v = khrDistVal μ} = ∅ := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro μ hμ _
    obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
    exact not_isConstant_iff.mpr ⟨⟨p₀.1, (hμ p₀ hp₀).1⟩, ⟨p₀.2, (hμ p₀ hp₀).2.1⟩⟩ hf
  simp [minEntropyKhrapchenko, hemp]

/-! ## Appendix C Claims C.2 & C.3, Proposition B.7, Proposition 7.11, and Corollary 7.12 -/

private theorem bool_hammingDist_one_unique_partner {n : ℕ} {a b₁ b₂ : Cslib.BitString n}
    {i : Fin n} (hd₁ : hammingDist a b₁ = 1) (hd₂ : hammingDist a b₂ = 1)
    (h₁ : a i ≠ b₁ i) (h₂ : a i ≠ b₂ i) :
    b₁ = b₂ := by
  obtain ⟨l₁, _, ho₁⟩ := hammingDist_eq_one_iff.mp hd₁
  obtain ⟨l₂, _, ho₂⟩ := hammingDist_eq_one_iff.mp hd₂
  have hl₁ : l₁ = i := by_contra fun h => h₁ (ho₁ i (Ne.symm h))
  have hl₂ : l₂ = i := by_contra fun h => h₂ (ho₂ i (Ne.symm h))
  rw [hl₁] at ho₁
  rw [hl₂] at ho₂
  funext j
  by_cases hj : j = i
  · rw [hj]
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> cases ha : a i <;> simp_all
  · exact (ho₁ j hj).symm.trans (ho₂ j hj)

/-- **Claim C.2** (`claim:Km-Kmin`, `v019a007.tex:2900-2931`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$,
$\mathrm{Khr}_{H_\infty}(f) = \mathrm{Khr}_{\min}(f)$. -/
theorem claim_Km_Kmin {n : ℕ} (f : BoolFun n) :
    minEntropyKhrapchenko f = khrapchenkoMin f := by
  classical
  by_cases hf : IsConstant f
  · rw [minEntropyKhrapchenko_eq_zero_of_isConstant hf, khrapchenkoMin,
      (khrapchenkoAlph_eq_zero_of_isConstant hf).2]
  · have : NeZero n := neZero_of_not_isConstant hf
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hne_univ : (Finset.univ : Finset (Cslib.BitString n × Fin n)).Nonempty :=
      Finset.univ_nonempty
    refine le_antisymm ?_ ?_
    · -- Direction 1: minEntropyKhrapchenko f ≤ khrapchenkoMin f
      obtain ⟨μ, hμ, hkm_eq, -, -⟩ := exists_attains_minEntropyKhrapchenko hf
      obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_khrDistQ0_and_Q1 hμ
      have hq0_pos : 0 < khrDistQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
      have hq1_pos : 0 < khrDistQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
      let A : Finset (Cslib.BitString n) :=
        Finset.univ.filter fun a => 0 < probPMF μ {q | q.1 = a}
      let B : Finset (Cslib.BitString n) :=
        Finset.univ.filter fun b => 0 < probPMF μ {q | q.2 = b}
      obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
      have hp₀_pos : 0 < (μ p₀).toReal := ENNReal.toReal_pos hp₀ (PMF.apply_ne_top _ _)
      have hA_ne : A.Nonempty := ⟨p₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hp₀_pos (by
          rw [← probPMF_singleton μ p₀]
          exact probPMF_mono μ fun q hq => by rw [Set.mem_singleton_iff.mp hq]; rfl)⟩⟩
      have hB_ne : B.Nonempty := ⟨p₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hp₀_pos (by
          rw [← probPMF_singleton μ p₀]
          exact probPMF_mono μ fun q hq => by rw [Set.mem_singleton_iff.mp hq]; rfl)⟩⟩
      have hcut : IsValidCut f A B := by
        refine ⟨fun a ha => ?_, fun b hb => ?_, hA_ne, hB_ne⟩
        · have hpos := (Finset.mem_filter.mp ha).2
          have hex : ∃ q ∈ μ.support, q.1 = a := by
            by_contra hnone; push Not at hnone
            have h0 : probPMF μ {q | q.1 = a} = 0 :=
              (probPMF_eq_of_support μ (E₂ := ∅) fun q hqs => by simp [hnone q hqs]).trans
                (probPMF_empty μ)
            linarith
          obtain ⟨q, hqs, rfl⟩ := hex
          exact (hμ q hqs).1
        · have hpos := (Finset.mem_filter.mp hb).2
          have hex : ∃ q ∈ μ.support, q.2 = b := by
            by_contra hnone; push Not at hnone
            have h0 : probPMF μ {q | q.2 = b} = 0 :=
              (probPMF_eq_of_support μ (E₂ := ∅) fun q hqs => by simp [hnone q hqs]).trans
                (probPMF_empty μ)
            linarith
          obtain ⟨q, hqs, rfl⟩ := hex
          exact (hμ q hqs).2.1
      -- For every a ∈ A, 1 / khrDistQ1 μ ≤ |E(a, B)|
      have hdegA : ∀ a ∈ A, 1 / khrDistQ1 μ ≤
          ((B.filter fun b => hammingDist a b = 1).card : ℝ) := by
        intro a ha
        have ha_pos := (Finset.mem_filter.mp ha).2
        rw [div_le_iff₀ hq1_pos]
        -- Partition {q | q.1 = a} on μ.support over b ∈ B with hammingDist a b = 1
        let N_a := B.filter fun b => hammingDist a b = 1
        have hpart : probPMF μ {q | q.1 = a} ≤
            ∑ b ∈ N_a, probPMF μ {q | q.1 = a ∧ q.2 = b} := by
          classical
          simp only [probPMF_eq_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hqs : q ∈ μ.support
          · by_cases hqa : q.1 = a
            · have hq2B : q.2 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le (ENNReal.toReal_pos hqs (PMF.apply_ne_top _ _)) (by
                  rw [← probPMF_singleton μ q]
                  exact probPMF_mono μ fun r hr => by rw [Set.mem_singleton_iff.mp hr]; rfl)⟩
              have hq2N : q.2 ∈ N_a :=
                Finset.mem_filter.mpr ⟨hq2B, hqa ▸ (hμ q hqs).2.2⟩
              rw [Finset.sum_eq_single q.2]
              · simp [hqa]
              · intro b _ hne; simp [hne.symm]
              · intro h; exact False.elim (h hq2N)
            · simp only [Set.mem_ofPred_eq, hqa, ↓reduceIte]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          · have h0 : μ q = 0 := not_not.mp hqs
            simp [h0]
        have hterm_le : ∀ b ∈ N_a,
            probPMF μ {q | q.1 = a ∧ q.2 = b} ≤ khrDistQ1 μ * probPMF μ {q | q.1 = a} := by
          intro b hb
          have hd : hammingDist a b = 1 := (Finset.mem_filter.mp hb).2
          obtain ⟨i, hi, -⟩ := hammingDist_eq_one_iff.mp hd
          have hsub : {q : Cslib.BitString n × Cslib.BitString n | q.1 = a ∧ q.2 = b} ⊆
              ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = a}) :=
            fun q ⟨h1, h2⟩ => ⟨by change q.1 i ≠ q.2 i; rwa [h1, h2], h1⟩
          have hc := condProb_le_khrDistQ1 μ a i
          rw [condProbPMF_of_ne_zero _ _ _ ha_pos.ne', div_le_iff₀ ha_pos] at hc
          exact (probPMF_mono μ hsub).trans hc
        have hsum_le : probPMF μ {q | q.1 = a} ≤
            (N_a.card : ℝ) * (khrDistQ1 μ * probPMF μ {q | q.1 = a}) := by
          calc probPMF μ {q | q.1 = a}
              ≤ ∑ b ∈ N_a, probPMF μ {q | q.1 = a ∧ q.2 = b} := hpart
            _ ≤ ∑ _b ∈ N_a, khrDistQ1 μ * probPMF μ {q | q.1 = a} :=
                Finset.sum_le_sum hterm_le
            _ = (N_a.card : ℝ) * (khrDistQ1 μ * probPMF μ {q | q.1 = a}) := by simp
        nlinarith
      have hdegB : ∀ b ∈ B, 1 / khrDistQ0 μ ≤
          ((A.filter fun a => hammingDist a b = 1).card : ℝ) := by
        intro b hb
        have hb_pos := (Finset.mem_filter.mp hb).2
        rw [div_le_iff₀ hq0_pos]
        let N_b := A.filter fun a => hammingDist a b = 1
        have hpart : probPMF μ {q | q.2 = b} ≤
            ∑ a ∈ N_b, probPMF μ {q | q.1 = a ∧ q.2 = b} := by
          classical
          simp only [probPMF_eq_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hqs : q ∈ μ.support
          · by_cases hqb : q.2 = b
            · have hq1A : q.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le (ENNReal.toReal_pos hqs (PMF.apply_ne_top _ _)) (by
                  rw [← probPMF_singleton μ q]
                  exact probPMF_mono μ fun r hr => by rw [Set.mem_singleton_iff.mp hr]; rfl)⟩
              have hq1N : q.1 ∈ N_b :=
                Finset.mem_filter.mpr ⟨hq1A, hqb ▸ (hμ q hqs).2.2⟩
              rw [Finset.sum_eq_single q.1]
              · simp [hqb]
              · intro a _ hne; simp [hne.symm]
              · intro h; exact False.elim (h hq1N)
            · simp only [Set.mem_ofPred_eq, hqb, ↓reduceIte]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          · have h0 : μ q = 0 := not_not.mp hqs
            simp [h0]
        have hterm_le : ∀ a ∈ N_b,
            probPMF μ {q | q.1 = a ∧ q.2 = b} ≤ khrDistQ0 μ * probPMF μ {q | q.2 = b} := by
          intro a ha
          have hd : hammingDist a b = 1 := (Finset.mem_filter.mp ha).2
          obtain ⟨i, hi, -⟩ := hammingDist_eq_one_iff.mp hd
          have hsub : {q : Cslib.BitString n × Cslib.BitString n | q.1 = a ∧ q.2 = b} ⊆
              ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = b}) :=
            fun q ⟨h1, h2⟩ => ⟨by change q.1 i ≠ q.2 i; rwa [h1, h2], h2⟩
          have hc := condProb_le_khrDistQ0 μ b i
          rw [condProbPMF_of_ne_zero _ _ _ hb_pos.ne', div_le_iff₀ hb_pos] at hc
          exact (probPMF_mono μ hsub).trans hc
        have hsum_le : probPMF μ {q | q.2 = b} ≤
            (N_b.card : ℝ) * (khrDistQ0 μ * probPMF μ {q | q.2 = b}) := by
          calc probPMF μ {q | q.2 = b}
              ≤ ∑ a ∈ N_b, probPMF μ {q | q.1 = a ∧ q.2 = b} := hpart
            _ ≤ ∑ _a ∈ N_b, khrDistQ0 μ * probPMF μ {q | q.2 = b} :=
                Finset.sum_le_sum hterm_le
            _ = (N_b.card : ℝ) * (khrDistQ0 μ * probPMF μ {q | q.2 = b}) := by simp
        nlinarith
      obtain ⟨_, _, _, -, -, hkmin_max⟩ := exists_attains_khrapchenkoMinAlph hf
      obtain ⟨a_min, ha_min, ha_eq⟩ := Finset.exists_mem_eq_inf' hA_ne
        (fun a => (B.filter fun b => hammingDist a b = 1).card)
      obtain ⟨b_min, hb_min, hb_eq⟩ := Finset.exists_mem_eq_inf' hB_ne
        (fun b => (A.filter fun a => hammingDist a b = 1).card)
      rw [hkm_eq]
      unfold khrDistVal
      calc (1 / khrDistQ1 μ) * (1 / khrDistQ0 μ)
          ≤ ((A.inf' hA_ne fun a => (B.filter fun b => hammingDist a b = 1).card : ℕ) : ℝ) *
              ((B.inf' hB_ne fun b => (A.filter fun a => hammingDist a b = 1).card : ℕ) : ℝ) := by
            rw [ha_eq, hb_eq]
            exact mul_le_mul (hdegA a_min ha_min) (hdegB b_min hb_min) (by positivity)
              (by positivity)
        _ = (khrMinCutVal A B hA_ne hB_ne : ℝ) := by unfold khrMinCutVal; push_cast; rfl
        _ ≤ khrapchenkoMin f := hkmin_max A B hcut
    · -- Direction 2: khrapchenkoMin f ≤ minEntropyKhrapchenko f via uniform distribution on E(A, B)
      obtain ⟨A, B, hAB, hkmin_eq, hge1, -⟩ := exists_attains_khrapchenkoMinAlph hf
      rw [khrapchenkoMin, hkmin_eq]
      rw [hkmin_eq] at hge1
      let d₁ := A.inf' hAB.2.2.1 fun a => (B.filter fun b => hammingDist a b = 1).card
      let d₀ := B.inf' hAB.2.2.2 fun b => (A.filter fun a => hammingDist a b = 1).card
      have hd_prod : 1 ≤ d₁ * d₀ := by exact_mod_cast hge1
      have hd_ne : d₁ * d₀ ≠ 0 := by omega
      have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero (left_ne_zero_of_mul hd_ne)
      have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_ne_zero (right_ne_zero_of_mul hd_ne)
      let E := hammingEdgesAlph A B
      obtain ⟨a₀, ha₀⟩ := hAB.2.2.1
      have hEa₀ : 1 ≤ (B.filter fun b => hammingDist a₀ b = 1).card :=
        hd₁_pos.trans (Finset.inf'_le _ ha₀)
      obtain ⟨b₀, hb₀_f⟩ := Finset.card_pos.mp hEa₀
      have hE_ne : E.Nonempty := ⟨(a₀, b₀), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha₀, (Finset.mem_filter.mp hb₀_f).1⟩,
         (Finset.mem_filter.mp hb₀_f).2⟩⟩
      let μ : PMF (Cslib.BitString n × Cslib.BitString n) := uniformOfFinset E hE_ne
      have hμ_khr : IsKhrapchenkoDist f μ := by
        intro q hq
        rw [mem_support_uniformOfFinset_iff hE_ne] at hq
        obtain ⟨hqAB, hd⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hqAB
        exact ⟨hAB.1 q.1 hqA, hAB.2.1 q.2 hqB, hd⟩
      have hprob_E : ∀ (P : Cslib.BitString n × Cslib.BitString n → Prop) [DecidablePred P],
          probPMF μ {q | P q} = ((E.filter P).card : ℝ) / (E.card : ℝ) :=
        fun P _ => probPMF_uniformOfFinset hE_ne P
      have hEcard_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE_ne)
      -- Bound khrDistQ1 μ ≤ 1 / d₁ and khrDistQ0 μ ≤ 1 / d₀
      have hQ1_le : khrDistQ1 μ ≤ 1 / (d₁ : ℝ) := by
        simp only [khrDistQ1, hne_univ, ↓reduceDIte]
        refine Finset.sup'_le hne_univ _ fun ⟨a, i⟩ _ => ?_
        refine condProbPMF_le_of_mul_le (by positivity) ?_
        have hinter : ({q : Cslib.BitString n × Cslib.BitString n | q.1 i ≠ q.2 i} ∩
            {q | q.1 = a}) = {q | q.1 i ≠ q.2 i ∧ q.1 = a} := rfl
        rw [hinter, hprob_E (fun q => q.1 i ≠ q.2 i ∧ q.1 = a), hprob_E (fun q => q.1 = a)]
        by_cases haA : a ∈ A
        · -- At most 1 edge in E from a differs at i!
          have hle1 : (E.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
            obtain ⟨hq₁E, hdiff₁, rfl⟩ := Finset.mem_filter.mp hq₁
            obtain ⟨hq₂E, hdiff₂, hq₂a⟩ := Finset.mem_filter.mp hq₂
            have hd₁' := (Finset.mem_filter.mp hq₁E).2
            have hd₂' := hq₂a ▸ (Finset.mem_filter.mp hq₂E).2
            exact Prod.ext hq₂a.symm
              (bool_hammingDist_one_unique_partner hd₁' hd₂' hdiff₁ (by rwa [← hq₂a]))
          have hge_d₁ : d₁ ≤ (E.filter fun q => q.1 = a).card := by
            have hcard_eq : (E.filter fun q => q.1 = a).card =
                (B.filter fun b => hammingDist a b = 1).card := by
              have heq_f : E.filter (fun q => q.1 = a) =
                  (B.filter fun b => hammingDist a b = 1).map
                    ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
                ext ⟨x, y⟩
                simp only [Finset.mem_filter, Finset.mem_map, E, hammingEdgesAlph,
                  Finset.mem_product]
                exact ⟨fun ⟨⟨⟨_, hyB⟩, hd⟩, hxa⟩ => ⟨y, ⟨hyB, hxa ▸ hd⟩, Prod.ext hxa.symm rfl⟩,
                  fun ⟨b, ⟨hbB, hd⟩, hxy⟩ => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact ⟨⟨⟨haA, hbB⟩, hd⟩, rfl⟩⟩
              rw [heq_f, Finset.card_map]
            rw [hcard_eq]
            exact Finset.inf'_le _ haA
          rw [div_eq_mul_inv, div_eq_mul_inv (a := ((E.filter fun q => q.1 = a).card : ℝ)),
            ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hEcard_pos.le)
          have hd₁_rpos : (0 : ℝ) < d₁ := by exact_mod_cast hd₁_pos
          rw [one_div_mul_eq_div, le_div_iff₀ hd₁_rpos]
          have hc1 : ((E.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card : ℝ) ≤ 1 := by
            exact_mod_cast hle1
          have hc2 : (d₁ : ℝ) ≤ (E.filter fun q => q.1 = a).card := by exact_mod_cast hge_d₁
          nlinarith
        · have h0L : (E.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hqE _ hqa
            exact haA (hqa ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hqE).1).1)
          rw [h0L, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
      have hQ0_le : khrDistQ0 μ ≤ 1 / (d₀ : ℝ) := by
        simp only [khrDistQ0, hne_univ, ↓reduceDIte]
        refine Finset.sup'_le hne_univ _ fun ⟨b, i⟩ _ => ?_
        refine condProbPMF_le_of_mul_le (by positivity) ?_
        have hinter : ({q : Cslib.BitString n × Cslib.BitString n | q.1 i ≠ q.2 i} ∩
            {q | q.2 = b}) = {q | q.1 i ≠ q.2 i ∧ q.2 = b} := rfl
        rw [hinter, hprob_E (fun q => q.1 i ≠ q.2 i ∧ q.2 = b), hprob_E (fun q => q.2 = b)]
        by_cases hbB : b ∈ B
        · have hle1 : (E.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
            obtain ⟨hq₁E, hdiff₁, rfl⟩ := Finset.mem_filter.mp hq₁
            obtain ⟨hq₂E, hdiff₂, hq₂b⟩ := Finset.mem_filter.mp hq₂
            have hd₁' : hammingDist q₁.2 q₁.1 = 1 :=
              (hammingDist_comm _ _).trans (Finset.mem_filter.mp hq₁E).2
            have hd₂' : hammingDist q₁.2 q₂.1 = 1 :=
              hq₂b ▸ (hammingDist_comm _ _).trans (Finset.mem_filter.mp hq₂E).2
            exact Prod.ext
              (bool_hammingDist_one_unique_partner hd₁' hd₂' hdiff₁.symm
                (by rw [← hq₂b]; exact hdiff₂.symm))
              hq₂b.symm
          have hge_d₀ : d₀ ≤ (E.filter fun q => q.2 = b).card := by
            have hcard_eq : (E.filter fun q => q.2 = b).card =
                (A.filter fun a => hammingDist a b = 1).card := by
              have heq_f : E.filter (fun q => q.2 = b) =
                  (A.filter fun a => hammingDist a b = 1).map
                    ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
                ext ⟨x, y⟩
                simp only [Finset.mem_filter, Finset.mem_map, E, hammingEdgesAlph,
                  Finset.mem_product]
                exact ⟨fun ⟨⟨⟨hxA, _⟩, hd⟩, hyb⟩ => ⟨x, ⟨hxA, hyb ▸ hd⟩, Prod.ext rfl hyb.symm⟩,
                  fun ⟨a, ⟨haA, hd⟩, hxy⟩ => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact ⟨⟨⟨haA, hbB⟩, hd⟩, rfl⟩⟩
              rw [heq_f, Finset.card_map]
            rw [hcard_eq]
            exact Finset.inf'_le _ hbB
          rw [div_eq_mul_inv, div_eq_mul_inv (a := ((E.filter fun q => q.2 = b).card : ℝ)),
            ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hEcard_pos.le)
          have hd₀_rpos : (0 : ℝ) < d₀ := by exact_mod_cast hd₀_pos
          rw [one_div_mul_eq_div, le_div_iff₀ hd₀_rpos]
          have hc1 : ((E.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card : ℝ) ≤ 1 := by
            exact_mod_cast hle1
          have hc2 : (d₀ : ℝ) ≤ (E.filter fun q => q.2 = b).card := by exact_mod_cast hge_d₀
          nlinarith
        · have h0L : (E.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hqE _ hqb
            exact hbB (hqb ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hqE).1).2)
          rw [h0L, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
      refine (?_ : (khrMinCutVal A B hAB.2.2.1 hAB.2.2.2 : ℝ) ≤ khrDistVal μ).trans
        (le_minEntropyKhrapchenko hμ_khr)
      obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_khrDistQ0_and_Q1 hμ_khr
      have hq0_pos : 0 < khrDistQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
      have hq1_pos : 0 < khrDistQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
      have h1 : (d₁ : ℝ) ≤ 1 / khrDistQ1 μ := by
        simpa using one_div_le_one_div_of_le hq1_pos hQ1_le
      have h0 : (d₀ : ℝ) ≤ 1 / khrDistQ0 μ := by
        simpa using one_div_le_one_div_of_le hq0_pos hQ0_le
      unfold khrMinCutVal khrDistVal
      rw [Nat.cast_mul]
      exact mul_le_mul h1 h0 (by positivity) (by positivity)

/-- **Proposition B.7** (`prop:K-Km`, `v019a007.tex:2776-2782`, `2832-2834`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$,
$\frac{\mathrm{Khr}(f)}{4} \le \mathrm{Khr}_{H_\infty}(f) \le \mathrm{Khr}(f)$. -/
theorem prop_K_Km {n : ℕ} (f : BoolFun n) :
    khrapchenko f / 4 ≤ minEntropyKhrapchenko f ∧
      minEntropyKhrapchenko f ≤ khrapchenko f := by
  rw [claim_Km_Kmin]
  exact claim_K_Kmin f

/-- **Claim C.3** (`claim:Amb-Kmin`, `v019a007.tex:2935-2946`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$,
$\mathrm{Adv}_u(f) \ge \sqrt{\mathrm{Khr}_{\min}(f)}$. -/
theorem claim_Amb_Kmin {n : ℕ} (f : BoolFun n) :
    Real.sqrt (khrapchenkoMin f) ≤ unweightedAdversary f := by
  classical
  by_cases hf : IsConstant f
  · rw [khrapchenkoMin, (khrapchenkoAlph_eq_zero_of_isConstant hf).2, Real.sqrt_zero]
    exact unweightedAdversary_nonneg f
  · obtain ⟨A, B, hAB, hkmin_eq, hge1, -⟩ := exists_attains_khrapchenkoMinAlph hf
    rw [khrapchenkoMin, hkmin_eq]
    let R := hammingEdgesAlph A B
    have hvalid : IsValidAdvTriple f A B R :=
      ⟨hAB.1, hAB.2.1, fun p hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1,
        hAB.2.2.1, hAB.2.2.2⟩
    refine (?_ : Real.sqrt (khrMinCutVal A B hAB.2.2.1 hAB.2.2.2 : ℝ) ≤
      unweightedAdvScore A B hAB.2.2.1 hAB.2.2.2 R).trans (le_unweightedAdversary hvalid)
    -- Every vertex has |R(a, B)| = |E(a, B)| and |R_i(a, B)| ≤ 1!
    have hm1_eq : advM1 A hAB.2.2.1 R =
        A.inf' hAB.2.2.1 fun a => (B.filter fun b => hammingDist a b = 1).card := by
      rw [advM1_eq_inf']
      refine Finset.inf'_congr hAB.2.2.1 rfl fun a ha => ?_
      have heq_f : R.filter (fun p => p.1 = a) =
          (B.filter fun b => hammingDist a b = 1).map
            ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_map, R, hammingEdgesAlph, Finset.mem_product]
        exact ⟨fun ⟨⟨⟨_, hyB⟩, hd⟩, hxa⟩ => ⟨y, ⟨hyB, hxa ▸ hd⟩, Prod.ext hxa.symm rfl⟩,
          fun ⟨b, ⟨hbB, hd⟩, hxy⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact ⟨⟨⟨ha, hbB⟩, hd⟩, rfl⟩⟩
      rw [heq_f, Finset.card_map]
    have hm0_eq : advM0 B hAB.2.2.2 R =
        B.inf' hAB.2.2.2 fun b => (A.filter fun a => hammingDist a b = 1).card := by
      rw [advM0_eq_inf']
      refine Finset.inf'_congr hAB.2.2.2 rfl fun b hb => ?_
      have heq_f : R.filter (fun p => p.2 = b) =
          (A.filter fun a => hammingDist a b = 1).map
            ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_map, R, hammingEdgesAlph, Finset.mem_product]
        exact ⟨fun ⟨⟨⟨hxA, _⟩, hd⟩, hyb⟩ => ⟨x, ⟨hxA, hyb ▸ hd⟩, Prod.ext rfl hyb.symm⟩,
          fun ⟨a, ⟨haA, hd⟩, hxy⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact ⟨⟨⟨haA, hb⟩, hd⟩, rfl⟩⟩
      rw [heq_f, Finset.card_map]
    have hL1_le : advL1 A R ≤ 1 := by
      rw [advL1_le_iff]
      intro a _ i
      refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
      obtain ⟨hq₁R, hdiff₁, rfl⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨hq₂R, hdiff₂, hq₂a⟩ := Finset.mem_filter.mp hq₂
      exact Prod.ext hq₂a.symm (bool_hammingDist_one_unique_partner
        (Finset.mem_filter.mp hq₁R).2 (hq₂a ▸ (Finset.mem_filter.mp hq₂R).2)
        hdiff₁ (by rwa [← hq₂a]))
    have hL0_le : advL0 B R ≤ 1 := by
      rw [advL0_le_iff]
      intro b _ i
      refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
      obtain ⟨hq₁R, hdiff₁, rfl⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨hq₂R, hdiff₂, hq₂b⟩ := Finset.mem_filter.mp hq₂
      have hd₁' := (hammingDist_comm _ _).trans (Finset.mem_filter.mp hq₁R).2
      have hd₂' := hq₂b ▸ (hammingDist_comm _ _).trans (Finset.mem_filter.mp hq₂R).2
      exact Prod.ext
        (bool_hammingDist_one_unique_partner hd₁' hd₂' hdiff₁.symm
          (by rw [← hq₂b]; exact hdiff₂.symm))
        hq₂b.symm
    -- Also advL1 ≥ 1 and advL0 ≥ 1 since khrMinCutVal ≥ 1
    have hprod_pos : 1 ≤ advM0 B hAB.2.2.2 R * advM1 A hAB.2.2.1 R := by
      rw [hm0_eq, hm1_eq, mul_comm]
      exact_mod_cast (hkmin_eq ▸ hge1)
    have hprod_ne : advM0 B hAB.2.2.2 R * advM1 A hAB.2.2.1 R ≠ 0 := by omega
    have hm1_pos : 1 ≤ advM1 A hAB.2.2.1 R := Nat.pos_of_ne_zero (right_ne_zero_of_mul hprod_ne)
    have hA_ne : A.Nonempty := hAB.2.2.1
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hRa₀ : 1 ≤ (R.filter fun p => p.1 = a₀).card :=
      hm1_pos.trans (Finset.inf'_le _ ha₀)
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hRa₀
    have hp₀R : p₀ ∈ R := (Finset.mem_filter.mp hp₀).1
    obtain ⟨i₀, hi₀, -⟩ := hammingDist_eq_one_iff.mp (Finset.mem_filter.mp hp₀R).2
    have hL1_pos : 1 ≤ advL1 A R :=
      one_le_advL1_of_mem hp₀R (Finset.mem_product.mp (Finset.mem_filter.mp hp₀R).1).1 hi₀
    have hL0_pos : 1 ≤ advL0 B R :=
      one_le_advL0_of_mem hp₀R (Finset.mem_product.mp (Finset.mem_filter.mp hp₀R).1).2 hi₀
    have hL1_eq1 : advL1 A R = 1 := le_antisymm hL1_le hL1_pos
    have hL0_eq1 : advL0 B R = 1 := le_antisymm hL0_le hL0_pos
    rw [unweightedAdvScore_eq]
    unfold khrMinCutVal
    rw [hL0_eq1, hL1_eq1, hm0_eq, hm1_eq]
    simp [mul_comm]

/-- **Proposition 7.11** (`prop:K-Amb`, `v019a007.tex:2124-2127`, `2836-2838`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, both the stronger Appendix C bound
$\mathrm{Adv}_u(f) \ge \sqrt{\mathrm{Khr}(f) / 4} = \sqrt{\mathrm{Khr}(f)} / 2$ and the Section 7.2
statement $\mathrm{Adv}_u(f) \ge \sqrt{\mathrm{Khr}(f)} / 4$ hold. -/
theorem prop_K_Amb {n : ℕ} (f : BoolFun n) :
    Real.sqrt (khrapchenko f / 4) ≤ unweightedAdversary f ∧
      Real.sqrt (khrapchenko f) / 4 ≤ unweightedAdversary f := by
  have h1 : Real.sqrt (khrapchenko f / 4) ≤ unweightedAdversary f :=
    (Real.sqrt_le_sqrt (claim_K_Kmin f).1).trans (claim_Amb_Kmin f)
  refine ⟨h1, ?_⟩
  have hhalf : Real.sqrt (khrapchenko f) / 4 ≤ Real.sqrt (khrapchenko f / 4) := by
    have hk_nn : 0 ≤ khrapchenko f := by
      by_cases hf : IsConstant f
      · simp [khrapchenko, (khrapchenkoAlph_eq_zero_of_isConstant hf).1]
      · obtain ⟨_, _, -, -, hk_pos, -⟩ := exists_attains_khrapchenkoAlph hf
        exact hk_pos.le
    rw [Real.sqrt_div hk_nn,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith [Real.sqrt_nonneg (khrapchenko f)]
  exact hhalf.trans h1

/-- **Corollary 7.12** (`cor:khrapchenko-hiding`, `v019a007.tex:2133-2138`):
for every non-constant Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, there exists a
$\sqrt{4 / \mathrm{Khr}(f)}$-hiding projection $\mu_{\mathrm{proj}}$ to a single variable $y$ such
that $f|_{\boldsymbol{\pi}}$ is non-constant with probability $1$. -/
theorem cor_khrapchenko_hiding {n : ℕ} {f : BoolFun n} (hf : ¬ IsConstant f) :
    ∃ μ_proj : PMF (Projection n 1),
      IsHidingProjection (Real.sqrt (4 / khrapchenko f)) μ_proj ∧
      (∀ π ∈ μ_proj.support, ¬ IsConstant (projFun f π)) ∧
      probPMF μ_proj {π | ¬ IsConstant (projFun f π)} = 1 := by
  obtain ⟨μ_proj, hhid, hsupp, hprob1⟩ := lemma_ambainis_hiding hf
  obtain ⟨_, _, _, _, hkhr_pos, -⟩ := exists_attains_khrapchenkoAlph hf
  have hle : 1 / softAdversary f ≤ Real.sqrt (4 / khrapchenko f) := by
    have hamb : Real.sqrt (khrapchenko f / 4) ≤ softAdversary f :=
      (prop_K_Amb f).1.trans (prop_Amb_Am f)
    have hpos_sqrt : 0 < Real.sqrt (khrapchenko f / 4) := Real.sqrt_pos.mpr (by positivity)
    calc 1 / softAdversary f
        ≤ 1 / Real.sqrt (khrapchenko f / 4) := one_div_le_one_div_of_le hpos_sqrt hamb
      _ = Real.sqrt (1 / (khrapchenko f / 4)) := by simp only [one_div, Real.sqrt_inv]
      _ = Real.sqrt (4 / khrapchenko f) := by congr 1; field_simp [hkhr_pos.ne']
  exact ⟨μ_proj, hhid.mono hle, hsupp, hprob1⟩

end Papers.arxiv_2012_02210
