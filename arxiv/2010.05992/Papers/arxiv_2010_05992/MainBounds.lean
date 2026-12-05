module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noga Alon, Ron Holzman, "Near-sunflowers and focal families", arXiv:2010.05992v1,
https://arxiv.org/abs/2010.05992, DOI: https://doi.org/10.1007/s11856-023-2500-1. Original
paper copyright (c) 2020 the author(s) (published in Israel Journal of Mathematics, 2023),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2010_05992.Defs
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Extremal Bounds for Near-Sunflowers and Focal Families (Sections 1–3)

Formalization of the main upper and lower bounds in Sections 1–3 of Alon–Holzman,
*Near-sunflowers and focal families* (`arXiv:2010.05992v1`, `near1.tex`):
- Partition upper bound for `q`-ary and binary focal families and near-sunflowers
  (Theorem 1.3(a), Section 2, Theorem 3.1 upper bound);
- Probabilistic alteration lower bounds via finite Bernoulli expectation and matrix-pattern
  counting (Theorem 1.3(b), Section 2, Theorem 3.1 lower bound);
- Specialization to `r = 4` (Section 1);
- Constructive Reed–Solomon evaluation code lower bound over `GaloisField p k` when `q = p ^ k ≥ n`
  (Proposition 3.2);
- Concrete small-parameter witnesses under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_05992

open Finset

/-! ### Section 1: Partition Upper Bound (Theorem 1.3(a) & Theorem 3.1 upper bound) -/

private def modPart (m n : ℕ) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 % m = j.1

private lemma card_modPart_ge {m n : ℕ} (hm : 0 < m) (j : Fin m) :
    n / m ≤ #(modPart m n j) := by
  let f : Fin (n / m) → Fin n := fun k ↦ ⟨k.1 * m + j.1, by
    have hk1 : (k.1 + 1) * m ≤ n :=
      (Nat.mul_le_mul_right m (Nat.succ_le_of_lt k.2)).trans (Nat.div_mul_le_self n m)
    rw [Nat.add_mul, Nat.one_mul] at hk1; omega⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ Fin.ext
    (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel (congrArg Fin.val h)))
  calc n / m = #(Finset.univ : Finset (Fin (n / m))) := (card_fin _).symm
    _ = #((Finset.univ : Finset (Fin (n / m))).image f) :=
      (card_image_of_injective _ hf_inj).symm
    _ ≤ #(modPart m n j) := card_le_card fun x hx ↦ by
      obtain ⟨k, -, rfl⟩ := mem_image.mp hx; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (k.1 * m + j.1) % m = j.1
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

private lemma card_sdiff_modPart_le_ceil {r n : ℕ} (hr : 3 ≤ r) (j : Fin (r - 1)) :
    #(Finset.univ \ modPart (r - 1) n j) ≤
      ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ := by
  rw [ceil_sub_two_mul_div_sub_one (by omega : 2 ≤ r),
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hm : 0 < r - 1 := by omega
  refine (Nat.sub_le_sub_left (card_modPart_ge hm j) n).trans ((Nat.le_div_iff_mul_le hm).mpr ?_)
  have hdivmod : n / (r - 1) * (r - 1) + n % (r - 1) = n := Nat.div_add_mod' n (r - 1)
  have hmod : n % (r - 1) < r - 1 := Nat.mod_lt n hm
  have hmul : (n - n / (r - 1)) * (r - 1) + n / (r - 1) * (r - 1) = n * (r - 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.div_le_self n (r - 1))]
  have hr1 : r - 1 = (r - 2) + 1 := by omega
  nlinarith

private lemma biUnion_modPart_subset {m n : ℕ} (S : Finset (Fin m)) (j : Fin m)
    (hjS : j ∉ S) : S.biUnion (modPart m n) ⊆ Finset.univ \ modPart m n j := by
  intro i hi; obtain ⟨k, hkS, hik⟩ := mem_biUnion.mp hi
  refine mem_sdiff.mpr ⟨mem_univ i, fun hij ↦ hjS ?_⟩
  exact (Fin.ext ((mem_filter.mp hij).2.symm.trans (mem_filter.mp hik).2) : j = k) ▸ hkS

private lemma card_focalFree_le_of_alphabet {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 1 ≤ Fintype.card Ω) {r n : ℕ} (hr : 3 ≤ r) {ℱ : Finset (Fin n → Ω)}
    (hℱ : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ) :
    #ℱ ≤ (r - 1) * (Fintype.card Ω) ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ := by
  classical
  let m := r - 1
  let M := ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊
  let subs : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard (r - 2)
  let U : Finset (Fin m) → Finset (Fin n) := fun S ↦ S.biUnion (modPart m n)
  let uniq : Finset (Fin m) → Finset (Fin n → Ω) := fun S ↦
    ℱ.filter fun x ↦ ∀ y ∈ ℱ, (∀ i ∈ U S, y i = x i) → y = x
  have huniq_card : ∀ S ∈ subs, #(uniq S) ≤ (Fintype.card Ω) ^ M := by
    intro S hS
    have hnot : (Finset.univ \ S).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin,
        (mem_powersetCard.mp hS).2]
      omega
    obtain ⟨j, hj⟩ := hnot
    have hUM : #(U S) ≤ M :=
      (card_le_card (biUnion_modPart_subset S j (mem_sdiff.mp hj).2)).trans
        (card_sdiff_modPart_le_ceil hr j)
    let proj : (Fin n → Ω) → (U S → Ω) := fun x u ↦ x u.1
    have hinj : Set.InjOn proj (uniq S) := fun x hx y hy hxy ↦
      (mem_filter.mp hy).2 x (mem_filter.mp hx).1 fun i hi ↦ congr_fun hxy ⟨i, hi⟩
    calc #(uniq S) = #((uniq S).image proj) := (card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (U S → Ω) := card_le_univ _
      _ = (Fintype.card Ω) ^ #(U S) := by rw [Fintype.card_fun, Fintype.card_coe]
      _ ≤ (Fintype.card Ω) ^ M := Nat.pow_le_pow_right hΩ hUM
  have hsubs_card : #subs = r - 1 := by
    have hm1 : m = (r - 2) + 1 := by dsimp [m]; omega
    rw [card_powersetCard, card_univ, Fintype.card_fin, hm1, Nat.choose_succ_self_right]; omega
  have hunion_le : #(subs.biUnion uniq) ≤ (r - 1) * (Fintype.card Ω) ^ M :=
    (card_biUnion_le).trans ((sum_le_sum huniq_card).trans (by
      rw [sum_const, hsubs_card, smul_eq_mul]))
  by_contra hgt; push Not at hgt
  have hrem : (ℱ \ subs.biUnion uniq).Nonempty := by
    dsimp [M] at hunion_le; rw [← card_pos]
    have hsub := le_card_sdiff (subs.biUnion uniq) ℱ; omega
  obtain ⟨x₀, hx₀_diff⟩ := hrem; obtain ⟨hx₀ℱ, hx₀_not⟩ := mem_sdiff.mp hx₀_diff
  have hex_y : ∀ j : Fin m, ∃ y ∈ ℱ, y ≠ x₀ ∧ ∀ i, i ∉ modPart m n j → y i = x₀ i := by
    intro j; let Sj : Finset (Fin m) := Finset.univ.erase j
    have hSj_mem : Sj ∈ subs := mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega⟩
    have hx₀_notSj : x₀ ∉ uniq Sj := fun h ↦ hx₀_not (mem_biUnion.mpr ⟨Sj, hSj_mem, h⟩)
    simp only [uniq, mem_filter, hx₀ℱ, true_and, not_forall] at hx₀_notSj
    obtain ⟨y, hyℱ, hy_agree, hy_ne⟩ := hx₀_notSj
    refine ⟨y, hyℱ, hy_ne, fun i hi ↦ hy_agree i (mem_biUnion.mpr ?_)⟩
    let k : Fin m := ⟨i.1 % m, Nat.mod_lt i.1 (by omega)⟩
    have hkj : k ≠ j := fun h ↦ hi (mem_filter.mpr ⟨mem_univ i, congrArg Fin.val h⟩)
    exact ⟨k, mem_erase.mpr ⟨hkj, mem_univ k⟩, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  choose y hyℱ hy_ne hy_agree using hex_y
  have hy_pair_ne : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → y j₁ ≠ y j₂ := fun j₁ j₂ hne heq ↦ by
    apply hy_ne j₁; ext i; by_cases hi1 : i ∈ modPart m n j₁
    · exact (congr_fun heq i).trans (hy_agree j₂ i fun hi2 ↦
        hne (Fin.ext (((mem_filter.mp hi1).2).symm.trans (mem_filter.mp hi2).2)))
    · exact hy_agree j₁ i hi1
  let e : Fin r ≃ Fin (m + 1) := finCongr (by omega : r = m + 1)
  have he0 : e ⟨0, by omega⟩ = 0 := Fin.ext rfl
  let tup₀ : Fin (m + 1) → Fin n → Ω := Fin.cases x₀ y
  have htup₀_inj : Function.Injective tup₀ := Fin.cases
    (Fin.cases (fun _ ↦ rfl) fun j₂ h ↦ absurd (by simpa [tup₀] using h.symm) (hy_ne j₂))
    (fun j₁ ↦ Fin.cases (fun h ↦ absurd (by simpa [tup₀] using h) (hy_ne j₁))
      fun j₂ h ↦ congrArg Fin.succ (by
        by_contra hne; exact hy_pair_ne j₁ j₂ hne (by simpa [tup₀] using h)))
  let tup : Fin r → Fin n → Ω := fun j ↦ tup₀ (e j)
  have htup_foc : ∀ i : Fin n, r - 2 ≤
      #((Finset.univ.erase ⟨0, by omega⟩).filter fun k ↦ tup k i = tup ⟨0, by omega⟩ i) := by
    intro i; let j₀ : Fin m := ⟨i.1 % m, Nat.mod_lt i.1 (by omega)⟩
    let f : Fin m → Fin r := fun j ↦ e.symm (Fin.succ j)
    have hsub : ((Finset.univ.erase j₀).image f) ⊆
        (Finset.univ.erase ⟨0, by omega⟩).filter fun k ↦ tup k i = tup ⟨0, by omega⟩ i := by
      intro k hk; obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hne0 : f j ≠ ⟨0, by omega⟩ := fun h ↦ by
        have h' := congrArg e h; simp only [f, Equiv.apply_symm_apply, he0] at h'
        exact Fin.succ_ne_zero j h'
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne0, mem_univ _⟩, ?_⟩
      simp only [tup, f, Equiv.apply_symm_apply, he0, tup₀, Fin.cases_succ, Fin.cases_zero]
      exact hy_agree j i fun hij ↦ (mem_erase.mp hj).1 (Fin.ext ((mem_filter.mp hij).2.symm))
    calc r - 2 = #((Finset.univ.erase j₀).image f) := by
          rw [card_image_of_injective _ (show Function.Injective f from
              fun a b h ↦ Fin.succ_injective m (e.symm.injective h)),
            card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin]; omega
      _ ≤ _ := card_le_card hsub
  exact hℱ ((exists_subset_isFocalFamily_iff_tuple (by omega : 1 ≤ r) ℱ).mpr
    ⟨tup, htup₀_inj.comp e.injective, fun j ↦ by
      change tup₀ (e j) ∈ ℱ
      exact Fin.cases (motive := fun k ↦ tup₀ k ∈ ℱ) hx₀ℱ hyℱ (e j), htup_foc⟩)

/-- Upper bound for `q`-ary focal-free families (Theorem 3.1 upper bound). -/
theorem maxQaryFocalFreeCard_le {q r n : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) :
    maxQaryFocalFreeCard q r n ≤ (r - 1) * q ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_card_eq_maxQaryFocalFreeCard q r n
  rw [← hcard]
  have hΩ : 1 ≤ Fintype.card (Fin q) := by rw [Fintype.card_fin]; omega
  simpa [Fintype.card_fin] using card_focalFree_le_of_alphabet hΩ hr hℱ

/-- Upper bound for binary focal-free families (Theorem 1.3(a)). -/
theorem maxFocalFreeCard_le {r n : ℕ} (hr : 3 ≤ r) :
    maxFocalFreeCard r n ≤ (r - 1) * 2 ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ := by
  rw [← maxQaryFocalFreeCard_two]; exact maxQaryFocalFreeCard_le (by omega) hr

/-- Upper bound for binary near-sunflower-free families (Theorem 1.3(a)). -/
theorem maxNearSunflowerFreeCard_le {r n : ℕ} (hr : 3 ≤ r) :
    maxNearSunflowerFreeCard r n ≤ (r - 1) * 2 ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ :=
  (maxNearSunflowerFreeCard_le_maxFocalFreeCard r n).trans (maxFocalFreeCard_le hr)

/-- Combined upper bound of Theorem 1.3(a). -/
theorem thm_main_upper {r n : ℕ} (hr : 3 ≤ r) :
    maxNearSunflowerFreeCard r n ≤ maxFocalFreeCard r n ∧
      maxFocalFreeCard r n ≤ (r - 1) * 2 ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ :=
  ⟨maxNearSunflowerFreeCard_le_maxFocalFreeCard r n, maxFocalFreeCard_le hr⟩

/-! ### Section 2: Probabilistic Alteration Lower Bounds (Theorem 1.3(b) & Theorem 3.1) -/

private def bernoulliExp (V : Type*) [Fintype V] (p : ℝ)
    (F : Finset V → ℝ) : ℝ :=
  ∑ 𝒢 : Finset V, p ^ #𝒢 * (1 - p) ^ (Fintype.card V - #𝒢) * F 𝒢

private lemma bernoulliExp_sub {V : Type*} [Fintype V] (p : ℝ)
    (F₁ F₂ : Finset V → ℝ) :
    bernoulliExp V p (fun 𝒢 ↦ F₁ 𝒢 - F₂ 𝒢) = bernoulliExp V p F₁ - bernoulliExp V p F₂ := by
  simp only [bernoulliExp, mul_sub, sum_sub_distrib]

private lemma bernoulliExp_sum {V ι : Type*} [Fintype V] (p : ℝ)
    (s : Finset ι) (F : ι → Finset V → ℝ) :
    bernoulliExp V p (fun 𝒢 ↦ ∑ b ∈ s, F b 𝒢) = ∑ b ∈ s, bernoulliExp V p (F b) := by
  simp only [bernoulliExp, mul_sum]; exact sum_comm

private lemma bernoulliExp_one (V : Type*) [Fintype V] (p : ℝ) :
    bernoulliExp V p (fun _ ↦ 1) = 1 := by
  classical
  have hprod : (∏ _v : V, (p + (1 - p))) = 1 := by simp
  rw [bernoulliExp]
  conv_rhs => rw [← hprod, prod_add, powerset_univ]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_one, prod_const, prod_const, card_sdiff_of_subset (subset_univ s), card_univ]

private lemma bernoulliExp_indicator_subset {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ)
    (ℋ : Finset V) :
    bernoulliExp V p (fun 𝒢 ↦ if ℋ ⊆ 𝒢 then (1 : ℝ) else 0) = p ^ #ℋ := by
  let W := {v : V // v ∉ ℋ}
  have hfilt : bernoulliExp V p (fun 𝒢 ↦ if ℋ ⊆ 𝒢 then (1 : ℝ) else 0) =
      ∑ 𝒢 ∈ (Finset.univ : Finset (Finset V)).filter (ℋ ⊆ ·),
        p ^ #𝒢 * (1 - p) ^ (Fintype.card V - #𝒢) := by
    simp only [bernoulliExp, mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [hfilt]
  have hbij : ∑ 𝒢' : Finset W, p ^ #(ℋ ∪ 𝒢'.image Subtype.val) *
      (1 - p) ^ (Fintype.card V - #(ℋ ∪ 𝒢'.image Subtype.val)) =
      ∑ 𝒢 ∈ (Finset.univ : Finset (Finset V)).filter (ℋ ⊆ ·),
        p ^ #𝒢 * (1 - p) ^ (Fintype.card V - #𝒢) := by
    refine Finset.sum_bij (fun 𝒢' _ ↦ ℋ ∪ 𝒢'.image Subtype.val)
      (fun 𝒢' _ ↦ mem_filter.mpr ⟨mem_univ _, subset_union_left⟩) ?_ ?_ (fun _ _ ↦ rfl)
    · intro 𝒢₁ _ 𝒢₂ _ h; ext ⟨v, hv⟩
      have := congrArg (v ∈ ·) h; simpa [hv] using this
    · intro 𝒢 h𝒢; have hsub := (mem_filter.mp h𝒢).2
      refine ⟨(𝒢 \ ℋ).subtype (· ∉ ℋ), mem_univ _, ?_⟩
      ext v; simp only [mem_union, mem_image, mem_subtype, mem_sdiff, Subtype.exists]
      by_cases hv : v ∈ ℋ
      · simp [hv, hsub hv]
      · simp [hv]
  have honeW : ∑ 𝒢' : Finset W, p ^ #𝒢' * (1 - p) ^ (Fintype.card W - #𝒢') * 1 = 1 := by
    simpa [bernoulliExp] using bernoulliExp_one W p
  calc ∑ 𝒢 ∈ (Finset.univ : Finset (Finset V)).filter (ℋ ⊆ ·),
        p ^ #𝒢 * (1 - p) ^ (Fintype.card V - #𝒢)
      = ∑ 𝒢' : Finset W, p ^ #(ℋ ∪ 𝒢'.image Subtype.val) *
          (1 - p) ^ (Fintype.card V - #(ℋ ∪ 𝒢'.image Subtype.val)) := hbij.symm
    _ = ∑ 𝒢' : Finset W, p ^ #ℋ * (p ^ #𝒢' * (1 - p) ^ (Fintype.card W - #𝒢') * 1) := by
        refine sum_congr rfl fun 𝒢' _ ↦ ?_
        have hdisj : Disjoint ℋ (𝒢'.image Subtype.val) := disjoint_left.mpr fun v hvH hvI ↦ by
          obtain ⟨⟨w, hw⟩, _, rfl⟩ := mem_image.mp hvI; exact hw hvH
        have hcard : #(ℋ ∪ 𝒢'.image Subtype.val) = #ℋ + #𝒢' := by
          rw [card_union_of_disjoint hdisj, card_image_of_injective _ Subtype.val_injective]
        have hW : Fintype.card W = Fintype.card V - #ℋ := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        have hsub : Fintype.card V - (#ℋ + #𝒢') = Fintype.card V - #ℋ - #𝒢' := by omega
        rw [hcard, hW, pow_add, mul_one, hsub]; ring
    _ = p ^ #ℋ * ∑ 𝒢' : Finset W, p ^ #𝒢' * (1 - p) ^ (Fintype.card W - #𝒢') * 1 :=
        (mul_sum _ _ _).symm
    _ = p ^ #ℋ := by rw [honeW, mul_one]

private lemma bernoulliExp_card (V : Type*) [Fintype V] (p : ℝ) :
    bernoulliExp V p (fun 𝒢 ↦ (#𝒢 : ℝ)) = (Fintype.card V : ℝ) * p := by
  classical
  have hcard : ∀ 𝒢 : Finset V, (#𝒢 : ℝ) = ∑ v : V, if ({v} : Finset V) ⊆ 𝒢 then 1 else 0 :=
    fun 𝒢 ↦ by
      have hfilt : (Finset.univ.filter fun v : V ↦ ({v} : Finset V) ⊆ 𝒢) = 𝒢 := by ext v; simp
      rw [sum_boole, hfilt]
  simp_rw [hcard]; rw [bernoulliExp_sum]; simp_rw [bernoulliExp_indicator_subset]; simp

private lemma exists_ge_bernoulliExp {V : Type*} [Fintype V] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset V → ℝ) :
    ∃ 𝒢 : Finset V, bernoulliExp V p F ≤ F 𝒢 := by
  classical
  by_contra hlt; push Not at hlt
  let w : Finset V → ℝ := fun 𝒢 ↦ p ^ #𝒢 * (1 - p) ^ (Fintype.card V - #𝒢)
  have hw_nonneg : ∀ 𝒢 : Finset V, 0 ≤ w 𝒢 := fun 𝒢 ↦
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hsum_pos : 0 < ∑ 𝒢 : Finset V, w 𝒢 * (bernoulliExp V p F - F 𝒢) := by
    refine sum_pos' (fun 𝒢 _ ↦ mul_nonneg (hw_nonneg 𝒢) (sub_nonneg.mpr (hlt 𝒢).le)) ?_
    by_contra hall; push Not at hall
    have hzero : ∀ 𝒢 : Finset V, w 𝒢 = 0 := fun 𝒢 ↦ le_antisymm
      (nonpos_of_mul_nonpos_left (hall 𝒢 (mem_univ 𝒢)) (sub_pos.mpr (hlt 𝒢))) (hw_nonneg 𝒢)
    have hone := bernoulliExp_one V p; change ∑ 𝒢 : Finset V, w 𝒢 * 1 = 1 at hone
    simp [hzero] at hone
  have hsum_eq : ∑ 𝒢 : Finset V, w 𝒢 * (bernoulliExp V p F - F 𝒢) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    have hone : ∑ 𝒢 : Finset V, w 𝒢 = 1 := by simpa [w, bernoulliExp] using bernoulliExp_one V p
    rw [hone, one_mul]; change bernoulliExp V p F - ∑ 𝒢 : Finset V, w 𝒢 * F 𝒢 = 0
    simp [bernoulliExp, w]
  linarith

private lemma exists_avoiding_alteration {V : Type*} [Fintype V]
    (ℬ : Finset (Finset V)) (hne : ∀ ℋ ∈ ℬ, ℋ.Nonempty) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ ℱ : Finset V, (∀ ℋ ∈ ℬ, ¬ ℋ ⊆ ℱ) ∧
      (Fintype.card V : ℝ) * p - ∑ ℋ ∈ ℬ, p ^ #ℋ ≤ (#ℱ : ℝ) := by
  classical
  let F : Finset V → ℝ := fun 𝒢 ↦ (#𝒢 : ℝ) - #(ℬ.filter (· ⊆ 𝒢))
  have hexp : bernoulliExp V p F = (Fintype.card V : ℝ) * p - ∑ ℋ ∈ ℬ, p ^ #ℋ := by
    dsimp [F]; rw [bernoulliExp_sub, bernoulliExp_card]
    simp_rw [← sum_boole]; rw [bernoulliExp_sum]; simp_rw [bernoulliExp_indicator_subset]
  obtain ⟨𝒢, h𝒢⟩ := exists_ge_bernoulliExp hp0 hp1 F; rw [hexp] at h𝒢
  let bad := ℬ.filter (· ⊆ 𝒢)
  let rep : ↥bad → V := fun ℋ ↦ (hne ℋ.1 (mem_filter.mp ℋ.2).1).choose
  let ℱ := 𝒢 \ bad.attach.image rep
  refine ⟨ℱ, fun ℋ hℋ hℋℱ ↦ ?_, ?_⟩
  · have hrmem : rep ⟨ℋ, mem_filter.mpr ⟨hℋ, hℋℱ.trans sdiff_subset⟩⟩ ∈ bad.attach.image rep :=
      mem_image.mpr ⟨⟨ℋ, mem_filter.mpr ⟨hℋ, hℋℱ.trans sdiff_subset⟩⟩, mem_attach _ _, rfl⟩
    exact (mem_sdiff.mp (hℋℱ (hne ℋ hℋ).choose_spec)).2 hrmem
  · have hsub : #𝒢 - #bad ≤ #ℱ := calc #𝒢 - #bad = #𝒢 - #bad.attach := by rw [card_attach]
      _ ≤ #𝒢 - #(bad.attach.image rep) := Nat.sub_le_sub_left card_image_le #𝒢
      _ ≤ #(𝒢 \ bad.attach.image rep) := le_card_sdiff _ 𝒢
    dsimp [F] at h𝒢
    rcases le_or_gt #bad #𝒢 with hle | hgt
    · exact h𝒢.trans (by rw [← Nat.cast_sub hle]; exact_mod_cast hsub)
    · exact h𝒢.trans ((sub_neg.mpr (by exact_mod_cast hgt : (#𝒢 : ℝ) < #bad)).le.trans
        (Nat.cast_nonneg _))

private lemma card_attach_filter_eq {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : #(s.attach.filter fun y ↦ p y.1) = #(s.filter p) := by
  classical
  have h : s.filter p = (s.attach.filter fun y ↦ p y.1).image Subtype.val := by
    ext y; simp only [mem_filter, mem_image, mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨hy, hpy⟩ ↦ ⟨y, hy, hpy, rfl⟩, fun ⟨y', hy', hpy', he⟩ ↦ he ▸ ⟨hy', hpy'⟩⟩
  rw [h, card_image_of_injective _ Subtype.val_injective]

private lemma card_filter_pi_le {r n K : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ColPat : Finset (Fin r → Ω)) (hK : #ColPat ≤ K) :
    #(Finset.univ.filter fun x : Fin r → Fin n → Ω ↦
      ∀ i : Fin n, (fun j ↦ x j i) ∈ ColPat) ≤ K ^ n := by
  let flip : (Fin r → Fin n → Ω) ≃ (Fin n → Fin r → Ω) := Equiv.piComm _
  have himg : (Finset.univ.filter fun x : Fin r → Fin n → Ω ↦
      ∀ i : Fin n, (fun j ↦ x j i) ∈ ColPat).image flip ⊆
      Fintype.piFinset (fun _ : Fin n ↦ ColPat) := by
    intro M hM; obtain ⟨x, hx, rfl⟩ := mem_image.mp hM
    exact Fintype.mem_piFinset.mpr fun i ↦ (mem_filter.mp hx).2 i
  calc #(Finset.univ.filter fun x : Fin r → Fin n → Ω ↦ ∀ i : Fin n, (fun j ↦ x j i) ∈ ColPat)
      = #((Finset.univ.filter fun x : Fin r → Fin n → Ω ↦
          ∀ i : Fin n, (fun j ↦ x j i) ∈ ColPat).image flip) :=
        (card_image_of_injective _ flip.injective).symm
    _ ≤ #(Fintype.piFinset (fun _ : Fin n ↦ ColPat)) := card_le_card himg
    _ = (#ColPat) ^ n := by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    _ ≤ K ^ n := Nat.pow_le_pow_left hK n

private lemma card_sigma_equiv {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α)) (k : ℕ)
    (S : ℬ → Finset α) (hS : ∀ ℋ : ℬ, #(S ℋ) = k) :
    Fintype.card (Σ ℋ : ℬ, (Fin k ≃ ↥(S ℋ))) = #ℬ * k.factorial := by
  rw [Fintype.card_sigma, show #ℬ * k.factorial = ∑ _ℋ : ℬ, k.factorial by
    rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]]
  refine sum_congr rfl fun ℋ _ ↦ ?_
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS ℋ]))),
    Fintype.card_perm, Fintype.card_fin]

private lemma card_binaryNearSunflowers_mul_factorial_le {r n : ℕ} (hr : 3 ≤ r) :
    #((Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter
      fun ℋ ↦ #ℋ = r ∧ IsBinaryNearSunflower ℋ) * r.factorial ≤ (2 * r + 2) ^ n := by
  have hz0 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  classical
  let ℬ := (Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter
    fun ℋ ↦ #ℋ = r ∧ IsBinaryNearSunflower ℋ
  let ColPat : Finset (Fin r → ZMod 2) := Finset.univ.filter fun c ↦
    #(Finset.univ.filter fun j ↦ c j = 1) = 0 ∨ #(Finset.univ.filter fun j ↦ c j = 1) = 1 ∨
    #(Finset.univ.filter fun j ↦ c j = 1) = r - 1 ∨ #(Finset.univ.filter fun j ↦ c j = 1) = r
  let GoodTup : Finset (Fin r → Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ ∀ i : Fin n, (fun j ↦ x j i) ∈ ColPat
  let toTup : (Σ ℋ : ℬ, (Fin r ≃ ℋ.1)) → GoodTup := fun ⟨ℋ, e⟩ ↦
    ⟨fun j ↦ (e j).1, mem_filter.mpr ⟨mem_univ _, fun i ↦ by
      obtain ⟨-, hℋr, hℋns⟩ := mem_filter.mp ℋ.2
      have hfilt : (Finset.univ.filter fun j : Fin r ↦ (e j).1 i = 1) =
          (ℋ.1.attach.filter fun y ↦ y.1 i = 1).image e.symm := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
        exact ⟨fun hj ↦ ⟨e j, hj, e.symm_apply_apply j⟩, fun ⟨y, hyi, h⟩ ↦ h ▸ by simpa using hyi⟩
      have hcard_eq : #(Finset.univ.filter fun j : Fin r ↦ (e j).1 i = 1) =
          #(ℋ.1.filter fun y ↦ y i = 1) := by
        rw [hfilt, card_image_of_injective _ e.symm.injective]
        exact card_attach_filter_eq ℋ.1 fun y ↦ y i = 1
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩; rw [hcard_eq, ← hℋr]
      exact (isBinaryNearSunflower_iff.mp hℋns) i⟩⟩
  have himg_eq : ∀ (ℋ : ℬ) (e : Fin r ≃ ℋ.1), Finset.univ.image (fun j ↦ (e j).1) = ℋ.1 :=
    fun ℋ e ↦ by
      ext y; simp only [mem_image, mem_univ, true_and]
      exact ⟨by rintro ⟨j, rfl⟩; exact (e j).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have htoTup_inj : Function.Injective toTup := by
    rintro ⟨ℋ₁, e₁⟩ ⟨ℋ₂, e₂⟩ h
    have hx : (fun j ↦ (e₁ j).1) = (fun j ↦ (e₂ j).1) := congrArg Subtype.val h
    have hsub_eq : ℋ₁ = ℋ₂ := Subtype.ext (by rw [← himg_eq ℋ₁ e₁, ← himg_eq ℋ₂ e₂, hx])
    subst hsub_eq
    exact Sigma.ext rfl (heq_of_eq (Equiv.ext fun j ↦ Subtype.ext (congr_fun hx j)))
  have hsigma_card : Fintype.card (Σ ℋ : ℬ, (Fin r ≃ ℋ.1)) = #ℬ * r.factorial :=
    card_sigma_equiv ℬ r (fun ℋ ↦ ℋ.1) fun ℋ ↦ (mem_filter.mp ℋ.2).2.1
  have hcol_le : #ColPat ≤ 2 * r + 2 := by
    let S0 : Finset (Fin r → ZMod 2) := {fun _ ↦ 0}
    let S1 : Finset (Fin r → ZMod 2) := Finset.univ.image fun j₀ j ↦ if j = j₀ then 1 else 0
    let Sr1 : Finset (Fin r → ZMod 2) := Finset.univ.image fun j₀ j ↦ if j = j₀ then 0 else 1
    let Sr : Finset (Fin r → ZMod 2) := {fun _ ↦ 1}
    have hsub : ColPat ⊆ S0 ∪ (S1 ∪ (Sr1 ∪ Sr)) := by
      intro c hc; obtain ⟨-, hcases⟩ := mem_filter.mp hc
      simp only [mem_union, S0, S1, Sr1, Sr, mem_singleton, mem_image, mem_univ, true_and]
      rcases hcases with h0 | h1 | hr1 | hfull
      · left; funext j; refine hz0 _ fun hj ↦ ?_
        exact notMem_empty j (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨mem_univ _, hj⟩)
      · right; left; obtain ⟨j₀, hj₀⟩ := card_eq_one.mp h1
        refine ⟨j₀, funext fun j ↦ Eq.symm ?_⟩; split_ifs with hj
        · have hm : j₀ ∈ Finset.univ.filter fun k : Fin r ↦ c k = 1 := by simp [hj₀]
          exact hj ▸ (mem_filter.mp hm).2
        · refine hz0 _ fun h ↦ hj (mem_singleton.mp ?_)
          exact hj₀ ▸ mem_filter.mpr ⟨mem_univ _, h⟩
      · right; right; left
        have hcompl : #(Finset.univ.filter fun j : Fin r ↦ ¬ c j = 1) = 1 := by
          have hp := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
            (p := fun j ↦ c j = 1)
          rw [card_univ, Fintype.card_fin, hr1] at hp; omega
        obtain ⟨j₀, hj₀⟩ := card_eq_one.mp hcompl
        refine ⟨j₀, funext fun j ↦ Eq.symm ?_⟩; split_ifs with hj
        · have hm : j₀ ∈ Finset.univ.filter fun k : Fin r ↦ ¬ c k = 1 := by simp [hj₀]
          exact hj ▸ hz0 _ (mem_filter.mp hm).2
        · refine not_not.mp fun h ↦ hj (mem_singleton.mp ?_)
          exact hj₀ ▸ mem_filter.mpr ⟨mem_univ _, h⟩
      · right; right; right; funext j
        have hall : (Finset.univ.filter fun k : Fin r ↦ c k = 1) = Finset.univ :=
          eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfull)
        have hm : j ∈ Finset.univ.filter fun k : Fin r ↦ c k = 1 := by rw [hall]; exact mem_univ j
        exact (mem_filter.mp hm).2
    calc #ColPat ≤ #(S0 ∪ (S1 ∪ (Sr1 ∪ Sr))) := card_le_card hsub
      _ ≤ #S0 + (#S1 + (#Sr1 + #Sr)) :=
        (card_union_le _ _).trans (Nat.add_le_add_left
          ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)
      _ ≤ 1 + (r + (r + 1)) := by
        have hS1 : #S1 ≤ r := card_image_le.trans (by simp)
        have hSr1 : #Sr1 ≤ r := card_image_le.trans (by simp)
        simp only [S0, Sr, card_singleton]; omega
      _ = 2 * r + 2 := by omega
  calc #ℬ * r.factorial = Fintype.card (Σ ℋ : ℬ, (Fin r ≃ ℋ.1)) := hsigma_card.symm
    _ ≤ Fintype.card GoodTup := Fintype.card_le_of_injective toTup htoTup_inj
    _ = #GoodTup := Fintype.card_coe GoodTup
    _ ≤ (2 * r + 2) ^ n := card_filter_pi_le ColPat hcol_le

private lemma card_qaryFocalFamilies_mul_factorial_le {q r n : ℕ} (hr : 1 ≤ r) :
    #((Finset.univ : Finset (Finset (Fin n → Fin q))).filter
      fun ℋ ↦ #ℋ = r ∧ IsFocalFamily ℋ) * (r - 1).factorial ≤
        (q * ((q - 1) * (r - 1) + 1)) ^ n := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr; rw [Nat.add_sub_cancel]
  let ℬ := (Finset.univ : Finset (Finset (Fin n → Fin q))).filter
    fun ℋ ↦ #ℋ = r' + 1 ∧ IsFocalFamily ℋ
  classical
  let x₀ : ℬ → (Fin n → Fin q) := fun ℋ ↦
    (isFocalFamily_iff.mp (mem_filter.mp ℋ.2).2.2).choose
  have hx₀ : ∀ ℋ : ℬ, IsFocalWithFocus ℋ.1 (x₀ ℋ) := fun ℋ ↦
    (isFocalFamily_iff.mp (mem_filter.mp ℋ.2).2.2).choose_spec
  let ColPat : Finset (Fin (r' + 1) → Fin q) := Finset.univ.filter fun c ↦
    (r' + 1) - 2 ≤ #((Finset.univ.erase (0 : Fin (r' + 1))).filter fun j ↦ c j = c 0)
  let GoodTup : Finset (Fin (r' + 1) → Fin n → Fin q) :=
    Finset.univ.filter fun x ↦ ∀ i : Fin n, (fun j ↦ x j i) ∈ ColPat
  let tup : ∀ ℋ : ℬ, (Fin r' ≃ ↥(ℋ.1.erase (x₀ ℋ))) → (Fin (r' + 1) → Fin n → Fin q) :=
    fun ℋ e ↦ Fin.cases (motive := fun _ ↦ Fin n → Fin q) (x₀ ℋ) fun j ↦ (e j).1
  let toTup : (Σ ℋ : ℬ, (Fin r' ≃ ↥(ℋ.1.erase (x₀ ℋ)))) → GoodTup := fun ⟨ℋ, e⟩ ↦
    ⟨tup ℋ e, mem_filter.mpr ⟨mem_univ _, fun i ↦ by
      obtain ⟨_, hcoord⟩ := isFocalWithFocus_iff.mp (hx₀ ℋ)
      let f : ↥(ℋ.1.erase (x₀ ℋ)) → Fin (r' + 1) := fun y ↦ Fin.succ (e.symm y)
      have hf_inj : Function.Injective f := (Fin.succ_injective r').comp e.symm.injective
      have hsub : ((ℋ.1.erase (x₀ ℋ)).attach.filter fun y ↦ y.1 i = x₀ ℋ i).image f ⊆
          (Finset.univ.erase (0 : Fin (r' + 1))).filter fun j ↦ tup ℋ e j i = tup ℋ e 0 i := by
        intro j hj; obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨Fin.succ_ne_zero _, mem_univ _⟩, ?_⟩
        change (e (e.symm y)).1 i = x₀ ℋ i
        rw [e.apply_symm_apply]; exact (mem_filter.mp hy).2
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      calc (r' + 1) - 2 = #ℋ.1 - 2 := by rw [(mem_filter.mp ℋ.2).2.1]
        _ ≤ #((ℋ.1.erase (x₀ ℋ)).filter fun y ↦ y i = x₀ ℋ i) := hcoord i
        _ = #(((ℋ.1.erase (x₀ ℋ)).attach.filter fun y ↦ y.1 i = x₀ ℋ i).image f) := by
          rw [← card_attach_filter_eq, card_image_of_injective _ hf_inj]
        _ ≤ _ := card_le_card hsub⟩⟩
  have himg_eq : ∀ (ℋ : ℬ) (e : Fin r' ≃ ↥(ℋ.1.erase (x₀ ℋ))),
      Finset.univ.image (tup ℋ e) = ℋ.1 := fun ℋ e ↦ by
    ext y; simp only [mem_image, mem_univ, true_and]; constructor
    · rintro ⟨j, rfl⟩
      exact Fin.cases (motive := fun k ↦ tup ℋ e k ∈ ℋ.1)
        (isFocalWithFocus_iff.mp (hx₀ ℋ)).1 (fun j ↦ mem_of_mem_erase (e j).2) j
    · intro hy; by_cases hy0 : y = x₀ ℋ
      · exact ⟨0, by simp [tup, hy0]⟩
      · exact ⟨Fin.succ (e.symm ⟨y, mem_erase.mpr ⟨hy0, hy⟩⟩), by simp [tup]⟩
  have htoTup_inj : Function.Injective toTup := by
    rintro ⟨ℋ₁, e₁⟩ ⟨ℋ₂, e₂⟩ h
    have hx : tup ℋ₁ e₁ = tup ℋ₂ e₂ := congrArg Subtype.val h
    have hsub_eq : ℋ₁ = ℋ₂ := Subtype.ext (by rw [← himg_eq ℋ₁ e₁, ← himg_eq ℋ₂ e₂, hx])
    subst hsub_eq
    exact Sigma.ext rfl (heq_of_eq (Equiv.ext fun j ↦ Subtype.ext (by
      simpa [tup] using congr_fun hx (Fin.succ j))))
  have hsigma_card : Fintype.card (Σ ℋ : ℬ, (Fin r' ≃ ↥(ℋ.1.erase (x₀ ℋ)))) =
      #ℬ * r'.factorial :=
    card_sigma_equiv ℬ r' (fun ℋ ↦ ℋ.1.erase (x₀ ℋ)) fun ℋ ↦ by
      rw [card_erase_of_mem (isFocalWithFocus_iff.mp (hx₀ ℋ)).1,
        (mem_filter.mp ℋ.2).2.1, Nat.add_sub_cancel]
  have hcol_le : #ColPat ≤ q * ((q - 1) * r' + 1) := by
    let S0 : Finset (Fin (r' + 1) → Fin q) := Finset.univ.image fun a : Fin q ↦ fun _ ↦ a
    let S1 : Finset (Fin (r' + 1) → Fin q) := Finset.univ.biUnion fun a : Fin q ↦
      (Finset.univ.erase (0 : Fin (r' + 1))).biUnion fun j₀ ↦
        (Finset.univ.erase a).image fun b j ↦ if j = j₀ then b else a
    have hsub : ColPat ⊆ S0 ∪ S1 := by
      intro c hc; have hge := (mem_filter.mp hc).2
      let diff := (Finset.univ.erase (0 : Fin (r' + 1))).filter fun j ↦ ¬ c j = c 0
      have hp := card_filter_add_card_filter_not
        (s := Finset.univ.erase (0 : Fin (r' + 1))) (p := fun j ↦ c j = c 0)
      have her : #(Finset.univ.erase (0 : Fin (r' + 1))) = r' := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
      have hdiff_le : #diff ≤ 1 := by dsimp [diff] at *; omega
      rw [mem_union]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiff_le with h0 | h1
      · left; refine mem_image.mpr ⟨c 0, mem_univ _, funext fun j ↦ ?_⟩
        by_cases hj : j = 0
        · simp [hj]
        · exact (not_not.mp fun h ↦ notMem_empty j (card_eq_zero.mp h0 ▸
            mem_filter.mpr ⟨mem_erase.mpr ⟨hj, mem_univ _⟩, h⟩)).symm
      · right; obtain ⟨j₀, hj₀⟩ := card_eq_one.mp h1
        obtain ⟨hj₀_er, hj₀_ne⟩ := mem_filter.mp (hj₀ ▸ mem_singleton_self j₀)
        refine mem_biUnion.mpr ⟨c 0, mem_univ _, mem_biUnion.mpr ⟨j₀, hj₀_er,
          mem_image.mpr ⟨c j₀, mem_erase.mpr ⟨hj₀_ne, mem_univ _⟩, funext fun j ↦ ?_⟩⟩⟩
        split_ifs with hjj₀
        · simp [hjj₀]
        · by_cases hj0 : j = 0
          · simp [hj0]
          · exact (not_not.mp fun h ↦ hjj₀ (mem_singleton.mp
              (hj₀ ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hj0, mem_univ _⟩, h⟩))).symm
    have hS0 : #S0 ≤ q := card_image_le.trans (by simp)
    have hS1 : #S1 ≤ q * (r' * (q - 1)) := by
      have h1 (a : Fin q) : ∑ _j₀ ∈ Finset.univ.erase (0 : Fin (r' + 1)),
          #(Finset.univ.erase a) = r' * (q - 1) := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ a),
          card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel,
          smul_eq_mul]
      calc #S1 ≤ ∑ a : Fin q, #((Finset.univ.erase (0 : Fin (r' + 1))).biUnion fun j₀ ↦
            (Finset.univ.erase a).image fun b j ↦ if j = j₀ then b else a) := card_biUnion_le
        _ ≤ ∑ a : Fin q, ∑ _j₀ ∈ Finset.univ.erase (0 : Fin (r' + 1)),
            #(Finset.univ.erase a) := sum_le_sum fun a _ ↦
              card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
        _ = q * (r' * (q - 1)) := by
          simp_rw [h1]; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    calc #ColPat ≤ #(S0 ∪ S1) := card_le_card hsub
      _ ≤ #S0 + #S1 := card_union_le _ _
      _ ≤ q + q * (r' * (q - 1)) := Nat.add_le_add hS0 hS1
      _ = q * ((q - 1) * r' + 1) := by ring
  calc #ℬ * r'.factorial = Fintype.card (Σ ℋ : ℬ, (Fin r' ≃ ↥(ℋ.1.erase (x₀ ℋ)))) :=
        hsigma_card.symm
    _ ≤ Fintype.card GoodTup := Fintype.card_le_of_injective toTup htoTup_inj
    _ = #GoodTup := Fintype.card_coe GoodTup
    _ ≤ (q * ((q - 1) * r' + 1)) ^ n := card_filter_pi_le ColPat hcol_le

private lemma alteration_lower_bound {V : Type*} [Fintype V] (ℬ : Finset (Finset V))
    {Q A k : ℝ} {r n : ℕ} (hQ : 0 ≤ Q) (hA : 1 ≤ A) (hr : 3 ≤ r) (hk : 2 ≤ k)
    (hV : (Fintype.card V : ℝ) = Q ^ n) (hsz : ∀ ℋ ∈ ℬ, #ℋ = r) (hB : (#ℬ : ℝ) * k ≤ (Q * A) ^ n) :
    ∃ ℱ : Finset V, (∀ ℋ ∈ ℬ, ¬ ℋ ⊆ ℱ) ∧
      (1 / 2 : ℝ) * (Q / A ^ (1 / ((r : ℝ) - 1))) ^ n ≤ (#ℱ : ℝ) := by
  let p := A ^ (-(n : ℝ) / ((r : ℝ) - 1))
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have hA0 : (0 : ℝ) < A := by linarith
  have hp0 : 0 ≤ p := (Real.rpow_pos_of_pos hA0 _).le
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hr1.le)
  have hAnp : A ^ n * p ^ (r - 1) = 1 := by
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [← Real.rpow_natCast A n, ← Real.rpow_natCast p (r - 1), hr_cast]
    dsimp [p]
    rw [← Real.rpow_mul hA0.le, div_mul_cancel₀ _ hr1.ne', ← Real.rpow_add hA0,
      add_neg_cancel, Real.rpow_zero]
  have hpow_r : p ^ r = p ^ (r - 1) * p := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  have hb_le : (#ℬ : ℝ) * p ^ r ≤ (1 / 2 : ℝ) * (Q ^ n * p) := by
    have hk0 : 0 < k := by linarith
    have hb1 : (#ℬ : ℝ) ≤ (Q * A) ^ n / k := (le_div_iff₀ hk0).mpr hB
    have heq : ((Q * A) ^ n / k) * p ^ r = (1 / k) * (Q ^ n * p) := by
      rw [mul_pow, hpow_r]; linear_combination (1 / k) * Q ^ n * p * hAnp
    exact (mul_le_mul_of_nonneg_right hb1 (pow_nonneg hp0 r)).trans (heq ▸
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hk)
        (mul_nonneg (pow_nonneg hQ n) hp0))
  have hbase : (Q / A ^ (1 / ((r : ℝ) - 1))) ^ n = Q ^ n * p := by
    rw [div_pow, ← Real.rpow_natCast (A ^ (1 / ((r : ℝ) - 1))) n, ← Real.rpow_mul hA0.le,
      one_div_mul_eq_div, div_eq_mul_inv, ← Real.rpow_neg hA0.le, ← neg_div]
  obtain ⟨ℱ, hℱ, hcardℱ⟩ := exists_avoiding_alteration ℬ
    (fun ℋ hℋ ↦ card_pos.mp (by rw [hsz ℋ hℋ]; omega)) hp0 hp1
  have hsum : ∑ ℋ ∈ ℬ, p ^ #ℋ = (#ℬ : ℝ) * p ^ r := by
    calc ∑ ℋ ∈ ℬ, p ^ #ℋ = ∑ _ℋ ∈ ℬ, p ^ r := sum_congr rfl fun ℋ hℋ ↦ by rw [hsz ℋ hℋ]
      _ = (#ℬ : ℝ) * p ^ r := by rw [sum_const, nsmul_eq_mul]
  refine ⟨ℱ, hℱ, ?_⟩
  rw [hV, hsum] at hcardℱ; rw [hbase]; linarith

/-- Lower bound for binary near-sunflower-free families (Theorem 1.3(b)). -/
theorem exists_const_le_maxNearSunflowerFreeCard {r : ℕ} (hr : 3 ≤ r) :
    ∃ c > 0, ∀ n : ℕ,
      c * (2 / ((r : ℝ) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤
        (maxNearSunflowerFreeCard r n : ℝ) := by
  refine ⟨1 / 2, by norm_num, fun n ↦ ?_⟩
  let ℬ := (Finset.univ : Finset (Finset (Fin n → ZMod 2))).filter
    fun ℋ ↦ #ℋ = r ∧ IsBinaryNearSunflower ℋ
  have hB : (#ℬ : ℝ) * (r.factorial : ℝ) ≤ (2 * ((r : ℝ) + 1)) ^ n := by
    have hnat : ((#ℬ * r.factorial : ℕ) : ℝ) ≤ (((2 * r + 2) ^ n : ℕ) : ℝ) := by
      exact_mod_cast card_binaryNearSunflowers_mul_factorial_le (n := n) hr
    push_cast at hnat ⊢; convert hnat using 2; ring
  have hk2 : (2 : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast (by simpa using Nat.factorial_le (by omega : 2 ≤ r) : 2 ≤ r.factorial)
  have hV : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_cast
  obtain ⟨ℱ, hℱ, hle⟩ := alteration_lower_bound ℬ (by norm_num)
    (by exact_mod_cast (by omega : 1 ≤ r + 1)) hr hk2 hV
    (fun ℋ hℋ ↦ (mem_filter.mp hℋ).2.1) hB
  exact hle.trans (Nat.cast_le.mpr (card_le_maxNearSunflowerFreeCard
    fun ⟨ℋ, hℋℱ, hℋr, hℋns⟩ ↦ hℱ ℋ (mem_filter.mpr ⟨mem_univ _, hℋr, hℋns⟩) hℋℱ))

/-- Lower bound for `q`-ary focal-free families (Theorem 3.1). -/
theorem exists_const_le_maxQaryFocalFreeCard {q r : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) :
    ∃ c > 0, ∀ n : ℕ,
      c * ((q : ℝ) / (((q : ℝ) - 1) * ((r : ℝ) - 1) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤
        (maxQaryFocalFreeCard q r n : ℝ) := by
  refine ⟨1 / 2, by norm_num, fun n ↦ ?_⟩
  let ℬ := (Finset.univ : Finset (Finset (Fin n → Fin q))).filter
    fun ℋ ↦ #ℋ = r ∧ IsFocalFamily ℋ
  let A : ℝ := ((q : ℝ) - 1) * ((r : ℝ) - 1) + 1
  have hB : (#ℬ : ℝ) * ((r - 1).factorial : ℝ) ≤ ((q : ℝ) * A) ^ n := by
    have hnat : ((#ℬ * (r - 1).factorial : ℕ) : ℝ) ≤
        (((q * ((q - 1) * (r - 1) + 1)) ^ n : ℕ) : ℝ) := by
      exact_mod_cast
        card_qaryFocalFamilies_mul_factorial_le (q := q) (n := n) (by omega : 1 ≤ r)
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 1 ≤ r)] at hnat ⊢
    exact hnat
  have hA1 : 1 ≤ A := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp [A]; nlinarith
  have hk2 : (2 : ℝ) ≤ ((r - 1).factorial : ℝ) := by
    exact_mod_cast (by simpa using Nat.factorial_le (by omega : 2 ≤ r - 1) : 2 ≤ (r - 1).factorial)
  have hV : (Fintype.card (Fin n → Fin q) : ℝ) = (q : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_cast
  obtain ⟨ℱ, hℱ, hle⟩ := alteration_lower_bound ℬ (Nat.cast_nonneg q) hA1 hr hk2 hV
    (fun ℋ hℋ ↦ (mem_filter.mp hℋ).2.1) hB
  exact hle.trans (Nat.cast_le.mpr (card_le_maxQaryFocalFreeCard
    fun ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩ ↦ hℱ ℋ (mem_filter.mpr ⟨mem_univ _, hℋr, hℋfoc⟩) hℋℱ))

/-- Lower bound for binary focal-free families (Theorem 1.3(b)). -/
theorem exists_const_le_maxFocalFreeCard {r : ℕ} (hr : 3 ≤ r) :
    ∃ c > 0, ∀ n : ℕ,
      c * (2 / (r : ℝ) ^ (1 / ((r : ℝ) - 1))) ^ n ≤ (maxFocalFreeCard r n : ℝ) := by
  obtain ⟨c, hc, hbd⟩ := exists_const_le_maxQaryFocalFreeCard (q := 2) (by omega) hr
  have hA : ((2 : ℝ) - 1) * ((r : ℝ) - 1) + 1 = (r : ℝ) := by ring
  exact ⟨c, hc, fun n ↦ by simpa [maxQaryFocalFreeCard_two, hA] using hbd n⟩

/-- Theorem 1.3: combined upper and lower bounds for binary near-sunflower-free and focal-free
families when `3 ≤ r`. -/
theorem thm_main {r : ℕ} (hr : 3 ≤ r) :
    (∀ n : ℕ, maxNearSunflowerFreeCard r n ≤ maxFocalFreeCard r n ∧
      maxFocalFreeCard r n ≤ (r - 1) * 2 ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊) ∧
    (∃ c_ns > 0, ∀ n : ℕ,
      c_ns * (2 / ((r : ℝ) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤
        (maxNearSunflowerFreeCard r n : ℝ)) ∧
    (∃ c_ff > 0, ∀ n : ℕ,
      c_ff * (2 / (r : ℝ) ^ (1 / ((r : ℝ) - 1))) ^ n ≤ (maxFocalFreeCard r n : ℝ)) :=
  ⟨fun _ ↦ thm_main_upper hr, exists_const_le_maxNearSunflowerFreeCard hr,
    exists_const_le_maxFocalFreeCard hr⟩

/-- Theorem 3.1: combined lower and upper bounds for `q`-ary focal-free families when `2 ≤ q`
and `3 ≤ r`. -/
theorem thm_q {q r : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) :
    (∃ c > 0, ∀ n : ℕ,
      c * ((q : ℝ) / (((q : ℝ) - 1) * ((r : ℝ) - 1) + 1) ^ (1 / ((r : ℝ) - 1))) ^ n ≤
        (maxQaryFocalFreeCard q r n : ℝ)) ∧
    (∀ n : ℕ,
      maxQaryFocalFreeCard q r n ≤ (r - 1) * q ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊) :=
  ⟨exists_const_le_maxQaryFocalFreeCard hq hr, fun _ ↦ maxQaryFocalFreeCard_le hq hr⟩

/-- Specialization of Theorem 1.3 to `r = 4` (Section 1). -/
theorem thm_main_r_four :
    (∀ n : ℕ, (maxNearSunflowerFreeCard 4 n : ℝ) ≤ (maxFocalFreeCard 4 n : ℝ) ∧
      (maxFocalFreeCard 4 n : ℝ) ≤ (3 : ℝ) * 2 ^ ⌈(2 * (n : ℝ)) / 3⌉₊) ∧
    (∃ c_ns > 0, ∀ n : ℕ,
      c_ns * ((8 / 5 : ℝ) ^ (1 / 3 : ℝ)) ^ n ≤ (maxNearSunflowerFreeCard 4 n : ℝ)) ∧
    (∃ c_ff > 0, ∀ n : ℕ,
      c_ff * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ n ≤ (maxFocalFreeCard 4 n : ℝ)) := by
  obtain ⟨hup, ⟨c_ns, hns0, hns⟩, ⟨c_ff, hff0, hff⟩⟩ := thm_main (r := 4) (by omega)
  have hns_base : (2 : ℝ) / ((4 : ℝ) + 1) ^ (1 / ((4 : ℝ) - 1)) = (8 / 5 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num),
      show (8 : ℝ) ^ (1 / 3 : ℝ) = 2 by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
    norm_num
  have hff_base : (2 : ℝ) / (4 : ℝ) ^ (1 / ((4 : ℝ) - 1)) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (1 / ((4 : ℝ) - 1)) := Real.rpow_pos_of_pos (by norm_num) _
    symm; refine eq_div_of_mul_eq hpos.ne' ?_
    rw [show (1 / ((4 : ℝ) - 1) : ℝ) = (1 / 3 : ℝ) by norm_num,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (2 : ℝ) * 4 = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨fun n ↦ ?_, ⟨c_ns, hns0, fun n ↦ by rw [← hns_base]; exact hns n⟩,
    ⟨c_ff, hff0, fun n ↦ by rw [← hff_base]; exact hff n⟩⟩
  obtain ⟨h1, h2⟩ := hup n
  have h2R : (maxFocalFreeCard 4 n : ℝ) ≤
      (3 : ℝ) * 2 ^ ⌈((4 : ℝ) - 2) * (n : ℝ) / ((4 : ℝ) - 1)⌉₊ := by exact_mod_cast h2
  rw [show ⌈((4 : ℝ) - 2) * (n : ℝ) / ((4 : ℝ) - 1)⌉₊ = ⌈(2 * (n : ℝ)) / 3⌉₊ by
    congr 1; ring] at h2R
  exact ⟨by exact_mod_cast h1, h2R⟩

/-! ### Section 3: Constructive Reed–Solomon Lower Bound (Proposition 3.2) & Concrete Witnesses -/

private lemma ceil_sub_two_le {r n : ℕ} (hr : 3 ≤ r) :
    ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ ≤ n := by
  rw [Nat.ceil_le, div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (by omega : 1 < r)))]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma card_reedSolomonCode_finset {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} {α : Fin n → F} (hα : Function.Injective α) (hk : k ≤ n)
    (ℱ : Finset (Fin n → F)) (hℱ : ∀ x, x ∈ ℱ ↔ x ∈ TauCeti.reedSolomonCode α k) :
    #ℱ = Fintype.card F ^ k := by
  classical
  let C := TauCeti.reedSolomonCode α k
  let _ : Fintype C := Fintype.ofFinite C
  let e : ℱ ≃ C :=
    ⟨fun x ↦ ⟨x.1, (hℱ x.1).mp x.2⟩, fun x ↦ ⟨x.1, (hℱ x.1).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  calc #ℱ = Fintype.card ℱ := (Fintype.card_coe ℱ).symm
    _ = Fintype.card C := Fintype.card_congr e
    _ = Fintype.card F ^ Module.finrank F C := Module.card_eq_pow_finrank
    _ = Fintype.card F ^ k := by rw [TauCeti.finrank_reedSolomonCode hα (by simpa using hk)]

private lemma reedSolomonCode_focalFree {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {r n : ℕ} (hr : 3 ≤ r) {α : Fin n → F} (hα : Function.Injective α)
    (ℱ : Finset (Fin n → F))
    (hℱ : ∀ x, x ∈ ℱ ↔ x ∈ TauCeti.reedSolomonCode α
      ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊) :
    ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsFocalFamily ℋ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let k := ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊
  have hk_le : k ≤ n := ceil_sub_two_le hr
  rintro ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have hcardℱ : #ℱ = Fintype.card F ^ 0 :=
      card_reedSolomonCode_finset hα (by omega) ℱ (by simpa [k, hk0] using hℱ)
    rw [pow_zero] at hcardℱ; exact absurd ((card_le_card hℋℱ).trans_eq hcardℱ) (by omega)
  · obtain ⟨x₀, hx₀⟩ := isFocalFamily_iff.mp hℋfoc
    obtain ⟨hx₀ℋ, hx₀_coord⟩ := isFocalWithFocus_iff.mp hx₀
    have hmd : (TauCeti.reedSolomonCode α k : Set (Fin n → F)).hammingMinDist = n - k + 1 := by
      simpa using TauCeti.hammingMinDist_reedSolomonCode hα hk1 (by simpa using hk_le)
    have hagree_row : ∀ x ∈ ℋ.erase x₀,
        #(Finset.univ.filter fun i : Fin n ↦ x i = x₀ i) ≤ k - 1 := fun x hx ↦ by
      have hdist : n - k + 1 ≤ hammingDist x x₀ := hmd ▸ Set.hammingMinDist_le
        ((hℱ x).mp (hℋℱ (mem_of_mem_erase hx))) ((hℱ x₀).mp (hℋℱ hx₀ℋ)) (mem_erase.mp hx).1
      have hpart := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ x i = x₀ i)
      have hhd : hammingDist x x₀ = #(Finset.univ.filter fun i : Fin n ↦ ¬ x i = x₀ i) := rfl
      rw [card_univ, Fintype.card_fin, ← hhd] at hpart; omega
    have hnat : n * (r - 2) ≤ (r - 1) * (k - 1) := by
      calc n * (r - 2) = ∑ _i : Fin n, (r - 2) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin n, #((ℋ.erase x₀).filter fun x ↦ x i = x₀ i) :=
          sum_le_sum fun i _ ↦ hℋr ▸ hx₀_coord i
        _ = ∑ x ∈ ℋ.erase x₀, #(Finset.univ.filter fun i : Fin n ↦ x i = x₀ i) := by
          simp_rw [card_filter]; exact sum_comm
        _ ≤ (r - 1) * (k - 1) := (sum_le_sum hagree_row).trans_eq (by
          rw [sum_const, card_erase_of_mem hx₀ℋ, hℋr, smul_eq_mul])
    have hlt_ceil : ((k - 1 : ℕ) : ℝ) < ((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1) :=
      Nat.lt_ceil.mp (by omega : k - 1 < k)
    rw [lt_div_iff₀ (sub_pos.mpr (by exact_mod_cast (by omega : 1 < r)))] at hlt_ceil
    have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have h2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat]
    have hcast : (n : ℝ) * ((r : ℝ) - 2) ≤ ((r : ℝ) - 1) * ((k - 1 : ℕ) : ℝ) := by
      rw [← h1, ← h2]; exact_mod_cast hnat
    linarith

/-- Proposition 3.2: constructive Reed–Solomon lower bound for `q`-ary focal-free families when
`q` is a prime power and `n ≤ q`. -/
theorem le_maxQaryFocalFreeCard_of_isPrimePow {q r n : ℕ} (hr : 3 ≤ r)
    (hq : IsPrimePow q) (hnq : n ≤ q) :
    q ^ ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊ ≤ maxQaryFocalFreeCard q r n := by
  classical
  obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p m
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m (by omega)
  let eF : F ≃ Fin (p ^ m) := Fintype.equivFinOfCardEq hcardF
  let α : Fin n → F := fun i ↦ eF.symm (Fin.castLE hnq i)
  have hα : Function.Injective α := eF.symm.injective.comp (Fin.castLE_injective hnq)
  let k := ⌈((r : ℝ) - 2) * (n : ℝ) / ((r : ℝ) - 1)⌉₊
  let ℱF : Finset (Fin n → F) := Finset.univ.filter fun x ↦ x ∈ TauCeti.reedSolomonCode α k
  have hℱF : ∀ x, x ∈ ℱF ↔ x ∈ TauCeti.reedSolomonCode α k := by simp [ℱF]
  let e : (Fin n → F) ≃ (Fin n → Fin (p ^ m)) :=
    (Equiv.refl (Fin n)).piCongr (W := fun _ ↦ F) (Z := fun _ ↦ Fin (p ^ m)) fun _ ↦ eF
  let ℱ : Finset (Fin n → Fin (p ^ m)) := ℱF.image e
  have hcardℱ : #ℱ = (p ^ m) ^ k := by
    rw [card_image_of_injective _ e.injective,
      card_reedSolomonCode_finset hα (ceil_sub_two_le hr) ℱF hℱF, hcardF]
  rw [← hcardℱ]
  refine card_le_maxQaryFocalFreeCard fun ⟨ℋ, hℋℱ, hℋr, hℋfoc⟩ ↦ ?_
  apply reedSolomonCode_focalFree hr hα ℱF hℱF
  refine ⟨ℋ.image e.symm, ?_, (card_image_of_injective _ e.symm.injective).trans hℋr, ?_⟩
  · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨x', hx', hxy⟩ := mem_image.mp (hℋℱ hy); simpa [← hxy] using hx'
  · have himg : (ℋ.image e.symm).image e = ℋ := by ext y; simp
    exact (isFocalFamily_image_piCongr (Equiv.refl (Fin n)) eF (ℋ.image e.symm)).mp
      (himg.symm ▸ hℋfoc)

/-- Concrete Reed–Solomon witness (Proposition 3.2 at `r = 3, q = 3, n = 3`): the `[3, 2, 2]_3`
Reed–Solomon code over `ZMod 3` yields a `3`-ary family of size `9` avoiding `3`-element focal
subfamilies, witnessing `9 ≤ maxQaryFocalFreeCard 3 3 3 ≤ 18`. -/
theorem witness_reedSolomon_three_three_three :
    (∃ ℱ : Finset (Fin 3 → ZMod 3),
      (∀ x, x ∈ ℱ ↔ x ∈ TauCeti.reedSolomonCode (fun i : Fin 3 ↦ ((i.1 : ℕ) : ZMod 3)) 2) ∧
      #ℱ = 9 ∧ ¬ ∃ ℋ ⊆ ℱ, #ℋ = 3 ∧ IsFocalFamily ℋ) ∧
    9 ≤ maxQaryFocalFreeCard 3 3 3 ∧ maxQaryFocalFreeCard 3 3 3 ≤ 18 := by
  let α : Fin 3 → ZMod 3 := fun i ↦ ((i.1 : ℕ) : ZMod 3)
  have hα : Function.Injective α := by decide
  classical
  have hceil : ⌈((3 : ℝ) - 2) * (3 : ℝ) / ((3 : ℝ) - 1)⌉₊ = 2 :=
    (Nat.ceil_eq_iff (by omega)).mpr (by norm_num)
  let ℱ : Finset (Fin 3 → ZMod 3) := Finset.univ.filter fun x ↦ x ∈ TauCeti.reedSolomonCode α 2
  have hℱ : ∀ x, x ∈ ℱ ↔ x ∈ TauCeti.reedSolomonCode α 2 := by simp [ℱ]
  have hcard : #ℱ = 9 := by simpa [ZMod.card] using card_reedSolomonCode_finset hα (by omega) ℱ hℱ
  have hfree : ¬ ∃ ℋ ⊆ ℱ, #ℋ = 3 ∧ IsFocalFamily ℋ :=
    reedSolomonCode_focalFree (by omega) hα ℱ (by simpa [hceil] using hℱ)
  have hlo : 9 ≤ maxQaryFocalFreeCard 3 3 3 := by
    simpa [hceil] using le_maxQaryFocalFreeCard_of_isPrimePow (q := 3) (r := 3) (n := 3)
      (by omega) Nat.prime_three.isPrimePow (le_refl 3)
  have hhi : maxQaryFocalFreeCard 3 3 3 ≤ 18 := by
    simpa [hceil] using maxQaryFocalFreeCard_le (q := 3) (r := 3) (n := 3) (by omega) (by omega)
  exact ⟨⟨ℱ, hℱ, hcard, hfree⟩, hlo, hhi⟩

/-- Concrete binary witness (Theorem 1.3 at `r = 4, n = 2`): the full hypercube
`Fin 2 → ZMod 2` avoids `4`-element binary near-sunflowers, witnessing
`maxNearSunflowerFreeCard 4 2 = 4` and `4 ≤ maxFocalFreeCard 4 2 ≤ 12`. -/
theorem witness_binary_four_two :
    maxNearSunflowerFreeCard 4 2 = 4 ∧
    4 ≤ maxFocalFreeCard 4 2 ∧ maxFocalFreeCard 4 2 ≤ 12 := by
  have hnot : ¬ IsBinaryNearSunflower (Finset.univ : Finset (Fin 2 → ZMod 2)) := by decide
  have hfree : ¬ ∃ ℋ ⊆ (Finset.univ : Finset (Fin 2 → ZMod 2)),
      #ℋ = 4 ∧ IsBinaryNearSunflower ℋ := by
    rintro ⟨ℋ, _, hcard, hns⟩
    exact hnot (eq_univ_of_card ℋ (by simpa [ZMod.card] using hcard) ▸ hns)
  have h4_le : 4 ≤ maxNearSunflowerFreeCard 4 2 :=
    (by simp [ZMod.card] : #(Finset.univ : Finset (Fin 2 → ZMod 2)) = 4) ▸
      card_le_maxNearSunflowerFreeCard hfree
  have hle_4 : maxNearSunflowerFreeCard 4 2 ≤ 4 := by
    obtain ⟨ℱ, -, hcard⟩ := exists_card_eq_maxNearSunflowerFreeCard (by omega : 1 ≤ 4) 2
    rw [← hcard]; exact (card_le_univ ℱ).trans (by simp [ZMod.card])
  have hceil : ⌈((4 : ℝ) - 2) * (2 : ℝ) / ((4 : ℝ) - 1)⌉₊ = 2 :=
    (Nat.ceil_eq_iff (by omega)).mpr (by norm_num)
  have hhi : maxFocalFreeCard 4 2 ≤ 12 := by
    simpa [hceil] using maxFocalFreeCard_le (r := 4) (n := 2) (by omega)
  exact ⟨le_antisymm hle_4 h4_le,
    h4_le.trans (maxNearSunflowerFreeCard_le_maxFocalFreeCard 4 2), hhi⟩

end Papers.arxiv_2010_05992
end
