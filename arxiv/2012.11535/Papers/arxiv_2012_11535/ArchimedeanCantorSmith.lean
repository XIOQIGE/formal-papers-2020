module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel L. Lapidus, Hùng Lũ', Machiel van
   Frankenhuijsen, "$p$-adic fractal strings of arbitrary rational dimensions and Cantor
   strings", arXiv:2012.11535 (v1), https://arxiv.org/abs/2012.11535v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Archimedean Base-$p$ Cantor Strings and Smith's General Cantor Strings

This module formalizes the archimedean base-$p$ Cantor sets $\mathcal{C}_p^*$ and strings
$\mathcal{CS}_p^*$ (`arXiv:2012.11535v1`, Section 4.2, lines 725--746) and Smith's general base-$m$
Cantor sets $\mathcal{C}_m$, strings $\mathcal{CS}_m$, and geometric zeta functions
$\zeta_{\mathcal{CS}_m}(s) = (m^s + 1 - m)^{-1}$ (Section 4.4, lines 787--808).

## Main declarations

* `Papers.arxiv_2012_11535.exists_unshifted_even_base_series_not_mem_Icc`: counterexample to
  $\sum_{i=0}^\infty a_i p^{-i} \subseteq [0, 1]$ for $p > 2$.
* `Papers.arxiv_2012_11535.evenDigitRealEval`, `Papers.arxiv_2012_11535.archimedeanCantorSet`,
  `Papers.arxiv_2012_11535.archimedeanCantorHomeomorphSeq`,
  `Papers.arxiv_2012_11535.archimedeanCantorSet_three_eq_cantorSet`,
  `Papers.arxiv_2012_11535.archimedeanCantorString`,
  `Papers.arxiv_2012_11535.archimedeanCantorComponent`: base-$p$ Cantor set and string.
* `Papers.arxiv_2012_11535.smithDigit`, `Papers.arxiv_2012_11535.smithCantorSet`,
  `Papers.arxiv_2012_11535.smithCantorString`, `Papers.arxiv_2012_11535.smithCantorComponent`,
  `Papers.arxiv_2012_11535.smithCantorZeta`, `Papers.arxiv_2012_11535.poles_smithCantorZeta`,
  `Papers.arxiv_2012_11535.residue_smithCantorZeta_of_pole`: Cantor--Smith set, string, and zeta.

## Source correspondence and errata

* `arXiv:2012.11535v1`, Section 4.2 (lines 725--746) and Section 4.4 (lines 787--808).
* In Section 4.2, line 726, the unshifted series $\sum_{i=0}^\infty a_i p^{-i}$ ($a_i$ even) takes
  values outside $[0, 1]$ for all $p > 2$ (`exists_unshifted_even_base_series_not_mem_Icc`); using
  $\sum_{i=0}^\infty a_i p^{-(i+1)}$ places $\mathcal{C}_p^*$ in $[0, 1]$, matches `cantorSet` at
  $p = 3$, and yields component lengths $p^{-(n+1)}$ with multiplicity
  $\frac{p - 1}{2}\left(\frac{p + 1}{2}\right)^n$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

section BaseEngine

private noncomputable def baseMap (b : ℕ) (c : Fin b) (x : ℝ) : ℝ := ((c.1 : ℝ) + x) / (b : ℝ)

private lemma baseMap_inj {b : ℕ} (hb : 0 < b) (c : Fin b) : Function.Injective (baseMap b c) := by
  intro x y h; have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hm := congrArg (· * (b : ℝ)) h; dsimp [baseMap] at hm
  rw [div_mul_cancel₀ _ hb_ne, div_mul_cancel₀ _ hb_ne] at hm; linarith

private lemma baseMap_image_Ioo {b : ℕ} (hb : 0 < b) (c : Fin b) (u v : ℝ) :
    baseMap b c '' Set.Ioo u v = Set.Ioo (baseMap b c u) (baseMap b c v) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  ext y; constructor
  · rintro ⟨x, ⟨hu, hv⟩, rfl⟩
    exact ⟨div_lt_div_of_pos_right (by linarith) hb_pos,
      div_lt_div_of_pos_right (by linarith) hb_pos⟩
  · rintro ⟨hu, hv⟩; dsimp [baseMap] at hu hv
    refine ⟨y * (b : ℝ) - (c.1 : ℝ), ⟨?_, ?_⟩, by dsimp [baseMap]; field_simp [hb_pos.ne']; ring⟩
    · have := (div_lt_iff₀ hb_pos).mp hu; linarith
    · have := (lt_div_iff₀ hb_pos).mp hv; linarith

private lemma disjoint_baseMap_Ioo_Icc {b : ℕ} (hb : 0 < b) {c₁ c₂ : Fin b} (hne : c₁ ≠ c₂) :
    Disjoint (baseMap b c₁ '' Set.Ioo 0 1) (baseMap b c₂ '' Set.Icc 0 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [Set.disjoint_left]; rintro _ ⟨x₁, ⟨hx₁0, hx₁1⟩, rfl⟩ ⟨x₂, ⟨hx₂0, hx₂1⟩, heq⟩
  have hm := congrArg (· * (b : ℝ)) heq; dsimp [baseMap] at hm
  rw [div_mul_cancel₀ _ hb_pos.ne', div_mul_cancel₀ _ hb_pos.ne'] at hm
  rcases Nat.lt_or_lt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have : (c₁.1 : ℝ) + 1 ≤ (c₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (c₂.1 : ℝ) + 1 ≤ (c₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith

private noncomputable def baseEval (b : ℕ) (P : Fin b → Prop) (a : ℕ → {c : Fin b // P c}) : ℝ :=
  ∑' i : ℕ, ((a i).1.1 : ℝ) * ((b : ℝ)⁻¹) ^ (i + 1)

private lemma baseEval_eq_ofDigits (b : ℕ) (P : Fin b → Prop) (a : ℕ → {c : Fin b // P c}) :
    baseEval b P a = Real.ofDigits (fun i ↦ (a i).1) := by
  simp only [baseEval, Real.ofDigits, Real.ofDigitsTerm, inv_pow]

private lemma continuous_baseEval (b : ℕ) (P : Fin b → Prop) : Continuous (baseEval b P) := by
  rw [show baseEval b P = Real.ofDigits ∘ fun (a : ℕ → {c : Fin b // P c}) i ↦ (a i).1 from
    funext (baseEval_eq_ofDigits b P)]
  exact Real.continuous_ofDigits.comp
    (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))

private def consSeq {α : Type*} (c : α) (a : ℕ → α) : ℕ → α
  | 0 => c
  | i + 1 => a i

private lemma baseEval_cons {b : ℕ} (hb : 0 < b) {P : Fin b → Prop}
    (c : {c : Fin b // P c}) (a : ℕ → {c : Fin b // P c}) :
    baseEval b P (consSeq c a) = baseMap b c.1 (baseEval b P a) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [baseEval_eq_ofDigits, baseEval_eq_ofDigits,
    Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one, Real.ofDigitsTerm]
  simp only [zero_add, pow_one, baseMap, consSeq]; field_simp [hb_ne]

private lemma iUnion_baseMap_range_baseEval {b : ℕ} (hb : 0 < b) (P : Fin b → Prop) :
    (⋃ c : {c : Fin b // P c}, baseMap b c.1 '' Set.range (baseEval b P)) =
      Set.range (baseEval b P) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range]; constructor
  · rintro ⟨c, _, ⟨a, rfl⟩, rfl⟩; exact ⟨consSeq c a, baseEval_cons hb c a⟩
  · rintro ⟨a, rfl⟩; refine ⟨a 0, baseEval b P (fun i ↦ a (i + 1)), ⟨_, rfl⟩, ?_⟩
    have hcons : consSeq (a 0) (fun j ↦ a (j + 1)) = a := by ext (_ | i) <;> rfl
    exact ((congrArg (baseEval b P) hcons).symm.trans (baseEval_cons hb (a 0) _)).symm

private noncomputable def preSet (b : ℕ) (P : Fin b → Prop) : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 => ⋃ c : {c : Fin b // P c}, baseMap b c.1 '' preSet b P n

private lemma preSet_antitone {b : ℕ} (hb : 0 < b) (P : Fin b → Prop) : Antitone (preSet b P) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
    rintro _ ⟨_, ⟨c, rfl⟩, x, ⟨hx0, hx1⟩, rfl⟩
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hc1 : (c.1.1 : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt c.1.2
    exact ⟨div_nonneg (by positivity) hb_pos.le, (div_le_one hb_pos).mpr (by linarith)⟩
  | succ _ ih => exact Set.iUnion_mono fun _ ↦ Set.image_mono ih

private lemma iInter_preSet_eq_range {b : ℕ} (hb : 1 < b) {P : Fin b → Prop}
    (hne : Nonempty {c : Fin b // P c}) :
    (⋂ n : ℕ, preSet b P n) = Set.range (baseEval b P) := by
  have hb0 : 0 < b := by omega
  apply Subset.antisymm
  · intro x hx; obtain ⟨c₀⟩ := hne
    have hy₀_Icc : baseEval b P (fun _ ↦ c₀) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [baseEval_eq_ofDigits]; exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
    have hclose : ∀ n : ℕ, ∀ z ∈ preSet b P n,
        ∃ y ∈ Set.range (baseEval b P), |z - y| ≤ ((b : ℝ)⁻¹) ^ n := fun n ↦ by
      induction n with
      | zero =>
        refine fun z hz ↦ ⟨baseEval b P (fun _ ↦ c₀), ⟨_, rfl⟩, ?_⟩
        rw [pow_zero, abs_le]; exact ⟨by linarith [hz.1, hy₀_Icc.2], by linarith [hz.2, hy₀_Icc.1]⟩
      | succ n ih =>
        rintro _ ⟨_, ⟨c, rfl⟩, z, hz, rfl⟩; obtain ⟨y, hy, hzy⟩ := ih z hz
        refine ⟨baseMap b c.1 y, ?_, ?_⟩
        · rw [← iUnion_baseMap_range_baseEval hb0 P]; exact Set.mem_iUnion.mpr ⟨c, y, hy, rfl⟩
        · rw [show baseMap b c.1 z - baseMap b c.1 y = (b : ℝ)⁻¹ * (z - y) by dsimp [baseMap]; ring,
            abs_mul, abs_of_pos (by positivity), pow_succ']
          exact mul_le_mul_of_nonneg_left hzy (by positivity)
    choose y hy_mem hy_dist using fun n ↦ hclose n x (Set.mem_iInter.mp hx n)
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have htend0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)
    have htend : Tendsto y atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by have h := (tendsto_const_nhds (x := x)).sub htend0; rwa [sub_zero] at h)
      (by have h := (tendsto_const_nhds (x := x)).add htend0; rwa [add_zero] at h)
      (fun n ↦ by linarith [(abs_le.mp (hy_dist n)).2])
      (fun n ↦ by linarith [(abs_le.mp (hy_dist n)).1])
    have : Finite {c : Fin b // P c} := Subtype.finite
    exact (isCompact_range (continuous_baseEval b P)).isClosed.mem_of_tendsto htend
      (Eventually.of_forall hy_mem)
  · refine Set.subset_iInter fun n ↦ ?_
    induction n with
    | zero =>
      rintro _ ⟨a, rfl⟩; rw [baseEval_eq_ofDigits]
      exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
    | succ _ ih =>
      rw [← iUnion_baseMap_range_baseEval hb0 P, preSet]
      exact Set.iUnion_mono fun _ ↦ Set.image_mono ih

private noncomputable def basePref {b n : ℕ} {P : Fin b → Prop}
    (w : Fin n → {c : Fin b // P c}) : ℝ :=
  ∑ i : Fin n, ((w i).1.1 : ℝ) * ((b : ℝ)⁻¹) ^ ((i : ℕ) + 1)

private noncomputable def baseComp (b : ℕ) (P : Fin b → Prop) (n : ℕ)
    (w : Fin n → {c : Fin b // P c}) (d : {c : Fin b // ¬ P c}) : Set ℝ :=
  Set.Ioo (basePref w + (d.1.1 : ℝ) * ((b : ℝ)⁻¹) ^ (n + 1))
    (basePref w + ((d.1.1 : ℝ) + 1) * ((b : ℝ)⁻¹) ^ (n + 1))

private lemma basePref_cons {b n : ℕ} {P : Fin b → Prop}
    (w : Fin (n + 1) → {c : Fin b // P c}) :
    basePref w = ((w 0).1.1 : ℝ) * (b : ℝ)⁻¹ + (b : ℝ)⁻¹ * basePref (Fin.tail w) := by
  rw [basePref, Fin.sum_univ_succ, basePref, Finset.mul_sum]
  simp only [Fin.val_zero, zero_add, pow_one]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.tail, Fin.val_succ, pow_succ']; ring

private lemma baseComp_succ {b n : ℕ} (hb : 0 < b) {P : Fin b → Prop}
    (w : Fin (n + 1) → {c : Fin b // P c}) (d : {c : Fin b // ¬ P c}) :
    baseComp b P (n + 1) w d = baseMap b (w 0).1 '' baseComp b P n (Fin.tail w) d := by
  rw [baseComp, baseComp, baseMap_image_Ioo hb, basePref_cons]
  congr 1 <;> (dsimp [baseMap]; rw [div_eq_mul_inv, pow_succ]; ring)

private lemma baseComp_subset_Ioo {b : ℕ} (hb : 0 < b) {P : Fin b → Prop} :
    ∀ (n : ℕ) (w : Fin n → {c : Fin b // P c}) (d : {c : Fin b // ¬ P c}),
      baseComp b P n w d ⊆ Set.Ioo 0 1
  | 0, w, d => fun x hx ↦ by
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hd1 : (d.1.1 : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt d.1.2
    simp only [baseComp, basePref, Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_one] at hx
    exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans_le ((div_le_one hb_pos).mpr hd1)⟩
  | n + 1, w, d => by
    rw [baseComp_succ hb]; rintro _ ⟨x, hx, rfl⟩
    have hx' := baseComp_subset_Ioo hb n (Fin.tail w) d hx
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hw0 : (0 : ℝ) ≤ ((w 0).1.1 : ℝ) := Nat.cast_nonneg _
    have hw1 : ((w 0).1.1 : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (w 0).1.2
    exact ⟨div_pos (by linarith [hx'.1]) hb_pos, (div_lt_one hb_pos).mpr (by linarith [hx'.2])⟩

private lemma preSet_diff_succ {b : ℕ} (hb : 1 < b) {P : Fin b → Prop}
    (hP0 : P ⟨0, by omega⟩) (hPlast : P ⟨b - 1, by omega⟩)
    (hPgap : ∀ d : Fin b, ¬ P d → 0 < d.1 ∧ ∃ h2 : d.1 + 1 < b,
      P ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ ∧ P ⟨d.1 + 1, h2⟩) :
    ∀ n : ℕ, preSet b P n \ preSet b P (n + 1) =
      ⋃ (w : Fin n → {c : Fin b // P c}) (d : {c : Fin b // ¬ P c}), baseComp b P n w d
  | 0 => by
    have hb0 : 0 < b := by omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
    ext x; refine ⟨fun ⟨hx01, hx_out⟩ ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hno; apply hx_out
      have mem_of : ∀ c : {c : Fin b // P c},
          (c.1.1 : ℝ) ≤ x * (b : ℝ) → x * (b : ℝ) ≤ (c.1.1 : ℝ) + 1 → x ∈ preSet b P 1 :=
        fun c hlo hhi ↦ Set.mem_iUnion.mpr ⟨c, x * (b : ℝ) - (c.1.1 : ℝ),
          ⟨by linarith, by linarith⟩, by dsimp [baseMap]; field_simp [hb_pos.ne']; ring⟩
      rcases eq_or_lt_of_le hx01.2 with rfl | hxlt1
      · exact mem_of ⟨⟨b - 1, by omega⟩, hPlast⟩
          (by dsimp; rw [one_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]; linarith)
          (by dsimp; rw [one_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]; linarith)
      · let k : ℕ := ⌊x * (b : ℝ)⌋₊
        have hk_lt : k < b := (Nat.floor_lt (mul_nonneg hx01.1 hb_pos.le)).mpr
          (mul_lt_of_lt_one_left hb_pos hxlt1)
        have hk_lo : (k : ℝ) ≤ x * (b : ℝ) := Nat.floor_le (mul_nonneg hx01.1 hb_pos.le)
        have hk_hi : x * (b : ℝ) ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
        by_cases hkP : P ⟨k, hk_lt⟩
        · exact mem_of ⟨⟨k, hk_lt⟩, hkP⟩ hk_lo hk_hi
        · obtain ⟨hk1, hk2, hprev, hnext⟩ := hPgap ⟨k, hk_lt⟩ hkP
          rcases eq_or_lt_of_le hk_lo with heq_lo | hlt_lo
          · exact mem_of ⟨⟨k - 1, _⟩, hprev⟩
              (by dsimp; rw [← heq_lo]; exact_mod_cast Nat.sub_le k 1)
              (by dsimp; rw [← heq_lo, Nat.cast_sub (by exact hk1 : 1 ≤ k), Nat.cast_one]; linarith)
          · rcases eq_or_lt_of_le hk_hi with heq_hi | hlt_hi
            · exact mem_of ⟨⟨k + 1, hk2⟩, hnext⟩ (by dsimp; rw [heq_hi]; exact_mod_cast le_rfl)
                (by dsimp; rw [heq_hi]; push_cast; linarith)
            · exfalso; apply hno; refine Set.mem_iUnion₂.mpr ⟨Fin.elim0, ⟨⟨k, hk_lt⟩, hkP⟩, ?_⟩
              simp only [baseComp, basePref, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
                pow_one, ← div_eq_mul_inv]
              exact ⟨(div_lt_iff₀ hb_pos).mpr hlt_lo, (lt_div_iff₀ hb_pos).mpr hlt_hi⟩
    · rcases Set.mem_iUnion₂.mp hx with ⟨w, d, hwd⟩
      refine ⟨Ioo_subset_Icc_self (baseComp_subset_Ioo hb0 0 w d hwd), ?_⟩
      rintro ⟨_, ⟨c, rfl⟩, y, hy, rfl⟩
      simp only [baseComp, basePref, Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_one,
        baseMap] at hwd
      have h1 := (mul_lt_mul_of_pos_right hwd.1 hb_pos).trans_eq (div_mul_cancel₀ _ hb_pos.ne')
      have h2 := (div_mul_cancel₀ ((c.1.1 : ℝ) + y) hb_pos.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right hwd.2 hb_pos)
      rw [mul_assoc, inv_mul_cancel₀ hb_pos.ne', mul_one] at h1 h2
      have hn1 : d.1.1 < c.1.1 + 1 :=
        by exact_mod_cast (by linarith [hy.2] : (d.1.1 : ℝ) < c.1.1 + 1)
      have hn2 : c.1.1 < d.1.1 + 1 :=
        by exact_mod_cast (by linarith [hy.1] : (c.1.1 : ℝ) < d.1.1 + 1)
      exact d.2 (Fin.ext (by omega : c.1.1 = d.1.1) ▸ c.2)
  | n + 1 => by
    have hb0 : 0 < b := by omega
    have ih := preSet_diff_succ hb hP0 hPlast hPgap n
    ext x; constructor
    · rintro ⟨hx_in, hx_out⟩; rcases Set.mem_iUnion.mp hx_in with ⟨c, y, hy, rfl⟩
      have hy_diff : y ∈ preSet b P n \ preSet b P (n + 1) :=
        ⟨hy, fun hy1 ↦ hx_out (Set.mem_iUnion.mpr ⟨c, y, hy1, rfl⟩)⟩
      rw [ih] at hy_diff; rcases Set.mem_iUnion₂.mp hy_diff with ⟨w', d, hwd⟩
      refine Set.mem_iUnion₂.mpr ⟨Fin.cons c w', d, ?_⟩
      rw [baseComp_succ hb0, Fin.cons_zero, Fin.tail_cons]; exact ⟨y, hwd, rfl⟩
    · intro hx; rcases Set.mem_iUnion₂.mp hx with ⟨w, d, hwd⟩
      rw [baseComp_succ hb0] at hwd; rcases hwd with ⟨y, hy_comp, rfl⟩
      have hy_diff : y ∈ preSet b P n \ preSet b P (n + 1) := by
        rw [ih]; exact Set.mem_iUnion₂.mpr ⟨Fin.tail w, d, hy_comp⟩
      refine ⟨Set.mem_iUnion.mpr ⟨w 0, y, hy_diff.1, rfl⟩, ?_⟩
      rintro ⟨_, ⟨c₂, rfl⟩, z, hz, heq⟩
      by_cases hc : w 0 = c₂
      · subst hc; exact hy_diff.2 (baseMap_inj hb0 (w 0).1 heq ▸ hz)
      · exact Set.disjoint_left.mp (disjoint_baseMap_Ioo_Icc hb0 (Subtype.coe_ne_coe.mpr hc))
          ⟨y, baseComp_subset_Ioo hb0 n (Fin.tail w) d hy_comp, rfl⟩
          (heq ▸ ⟨z, preSet_antitone hb0 P (Nat.zero_le _) hz, rfl⟩)

private lemma compl_range_baseEval_eq_iUnion {b : ℕ} (hb : 1 < b) {P : Fin b → Prop}
    (hP0 : P ⟨0, by omega⟩) (hPlast : P ⟨b - 1, by omega⟩)
    (hPgap : ∀ d : Fin b, ¬ P d → 0 < d.1 ∧ ∃ h2 : d.1 + 1 < b,
      P ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ ∧ P ⟨d.1 + 1, h2⟩) :
    Set.Icc 0 1 \ Set.range (baseEval b P) =
      ⋃ (n : ℕ) (w : Fin n → {c : Fin b // P c}) (d : {c : Fin b // ¬ P c}),
        baseComp b P n w d := by
  rw [← iInter_preSet_eq_range hb ⟨⟨⟨0, by omega⟩, hP0⟩⟩]; ext x
  simp only [Set.mem_sdiff, Set.mem_iInter, not_forall, ← preSet_diff_succ hb hP0 hPlast hPgap,
    Set.mem_iUnion]
  refine ⟨fun ⟨hx0, k, hxk⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨preSet_antitone (by omega) P (Nat.zero_le n) hn.1,
    n + 1, hn.2⟩⟩
  classical
  have hex : ∃ m : ℕ, x ∉ preSet b P (m + 1) := by
    cases k with | zero => exact absurd hx0 hxk | succ m => exact ⟨m, hxk⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rwa [h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm]; by_contra hxm
    exact Nat.find_min hex (hm ▸ Nat.lt_succ_self m) hxm

private lemma pairwise_disjoint_baseComp_level {b : ℕ} (hb : 0 < b) (P : Fin b → Prop) :
    ∀ n : ℕ, Pairwise fun (u v : (Fin n → {c : Fin b // P c}) × {c : Fin b // ¬ P c}) ↦
      Disjoint (baseComp b P n u.1 u.2) (baseComp b P n v.1 v.2)
  | 0 => fun ⟨w₁, d₁⟩ ⟨w₂, d₂⟩ huv ↦ by
    dsimp only; rw [Set.disjoint_left]; intro x hx₁ hx₂
    have hd_ne : d₁.1.1 ≠ d₂.1.1 := fun h ↦ huv (Prod.ext (Subsingleton.elim w₁ w₂)
      (Subtype.ext (Fin.ext h)))
    simp only [baseComp, basePref, Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_one]
      at hx₁ hx₂
    have hr : (0 : ℝ) < (b : ℝ)⁻¹ := by positivity
    rcases Nat.lt_or_lt_of_ne hd_ne with hlt | hlt
    · have : (d₁.1.1 : ℝ) + 1 ≤ (d₂.1.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hx₁.2, hx₂.1]
    · have : (d₂.1.1 : ℝ) + 1 ≤ (d₁.1.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hx₁.1, hx₂.2]
  | n + 1 => fun ⟨w₁, d₁⟩ ⟨w₂, d₂⟩ huv ↦ by
    dsimp only; rw [baseComp_succ hb, baseComp_succ hb]
    by_cases hw0 : w₁ 0 = w₂ 0
    · rw [← hw0, Set.disjoint_image_iff (baseMap_inj hb (w₁ 0).1)]
      refine @pairwise_disjoint_baseComp_level b hb P n (Fin.tail w₁, d₁)
        (Fin.tail w₂, d₂) fun h ↦ huv ?_
      injection h with htail hd; subst hd
      exact Prod.ext (Fin.cons_self_tail w₁ ▸ Fin.cons_self_tail w₂ ▸ by rw [hw0, htail]) rfl
    · exact (disjoint_baseMap_Ioo_Icc hb (Subtype.coe_ne_coe.mpr hw0)).mono
        (Set.image_mono (baseComp_subset_Ioo hb n _ _))
        (Set.image_mono ((baseComp_subset_Ioo hb n _ _).trans Ioo_subset_Icc_self))

private lemma pairwise_disjoint_baseComp {b : ℕ} (hb : 1 < b) {P : Fin b → Prop}
    (hP0 : P ⟨0, by omega⟩) (hPlast : P ⟨b - 1, by omega⟩)
    (hPgap : ∀ d : Fin b, ¬ P d → 0 < d.1 ∧ ∃ h2 : d.1 + 1 < b,
      P ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ ∧ P ⟨d.1 + 1, h2⟩) :
    Pairwise fun (i j : Σ n : ℕ, (Fin n → {c : Fin b // P c}) × {c : Fin b // ¬ P c}) ↦
      Disjoint (baseComp b P i.1 i.2.1 i.2.2) (baseComp b P j.1 j.2.1 j.2.2) := by
  have hb0 : 0 < b := by omega
  have hmem : ∀ n w d, baseComp b P n w d ⊆ preSet b P n \ preSet b P (n + 1) := fun n w d x hx ↦ by
    rw [preSet_diff_succ hb hP0 hPlast hPgap n]; exact Set.mem_iUnion₂.mpr ⟨w, d, hx⟩
  rintro ⟨n₁, u⟩ ⟨n₂, v⟩ hij; dsimp only
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · rw [Set.disjoint_left]; intro x hxi hxj
    exact (hmem n₁ u.1 u.2 hxi).2
      (preSet_antitone hb0 P (Nat.succ_le_of_lt hlt) (hmem n₂ v.1 v.2 hxj).1)
  · exact pairwise_disjoint_baseComp_level hb0 P n₁ fun huv ↦ hij (congrArg (Sigma.mk n₁) huv)
  · rw [Set.disjoint_left]; intro x hxi hxj
    exact (hmem n₂ v.1 v.2 hxj).2
      (preSet_antitone hb0 P (Nat.succ_le_of_lt hgt) (hmem n₁ u.1 u.2 hxi).1)

private lemma endpoints_mem_range_baseEval {b : ℕ} (hb : 1 < b) {P : Fin b → Prop}
    (hP0 : P ⟨0, by omega⟩) (hPlast : P ⟨b - 1, by omega⟩)
    (hPgap : ∀ d : Fin b, ¬ P d → 0 < d.1 ∧ ∃ h2 : d.1 + 1 < b,
      P ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ ∧ P ⟨d.1 + 1, h2⟩) :
    ∀ (n : ℕ) (w : Fin n → {c : Fin b // P c}) (d : {c : Fin b // ¬ P c}),
      (basePref w + (d.1.1 : ℝ) * ((b : ℝ)⁻¹) ^ (n + 1)) ∈ Set.range (baseEval b P) ∧
        (basePref w + ((d.1.1 : ℝ) + 1) * ((b : ℝ)⁻¹) ^ (n + 1)) ∈ Set.range (baseEval b P)
  | 0, w, d => by
    have hb0 : 0 < b := by omega
    obtain ⟨hd1, hd2, hprev, hnext⟩ := hPgap d.1 d.2
    have h0_mem : (0 : ℝ) ∈ Set.range (baseEval b P) :=
      ⟨fun _ ↦ ⟨⟨0, hb0⟩, hP0⟩, by simp [baseEval]⟩
    have h1_mem : (1 : ℝ) ∈ Set.range (baseEval b P) :=
      ⟨fun _ ↦ ⟨⟨b - 1, by omega⟩, hPlast⟩, by
        rw [baseEval_eq_ofDigits]; exact Real.ofDigits_const_last_eq_one' hb⟩
    simp only [basePref, Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_one]
    rw [← iUnion_baseMap_range_baseEval hb0 P]
    refine ⟨Set.mem_iUnion.mpr ⟨⟨⟨d.1.1 - 1, _⟩, hprev⟩, 1, h1_mem, ?_⟩,
      Set.mem_iUnion.mpr ⟨⟨⟨d.1.1 + 1, hd2⟩, hnext⟩, 0, h0_mem, ?_⟩⟩
    · dsimp [baseMap]; rw [Nat.cast_sub (by exact hd1 : 1 ≤ d.1.1), Nat.cast_one]; ring
    · dsimp [baseMap]; push_cast; ring
  | n + 1, w, d => by
    have hb0 : 0 < b := by omega
    obtain ⟨hL, hR⟩ := endpoints_mem_range_baseEval hb hP0 hPlast hPgap n (Fin.tail w) d
    rw [← iUnion_baseMap_range_baseEval hb0 P, basePref_cons]
    refine ⟨Set.mem_iUnion.mpr ⟨w 0, _, hL, ?_⟩, Set.mem_iUnion.mpr ⟨w 0, _, hR, ?_⟩⟩ <;>
      (dsimp [baseMap]; rw [div_eq_mul_inv, pow_succ]; ring)

private lemma connectedComponentIn_eq_Ioo_of_endpoints {S : Set ℝ} {L R x : ℝ}
    (hsub : Set.Ioo L R ⊆ S) (hL : L ∉ S) (hR : R ∉ S) (hx : x ∈ Set.Ioo L R) :
    connectedComponentIn S x = Set.Ioo L R := by
  refine Subset.antisymm (fun y hy ↦ ?_) (isPreconnected_Ioo.subset_connectedComponentIn hx hsub)
  have hord : OrdConnected (connectedComponentIn S x) :=
    (isPreconnected_connectedComponentIn (x := x) (F := S)).ordConnected
  have hx_cc : x ∈ connectedComponentIn S x := mem_connectedComponentIn (hsub hx)
  refine ⟨?_, ?_⟩
  · by_contra! h; exact hL (connectedComponentIn_subset S x (hord.out hy hx_cc ⟨h, hx.1.le⟩))
  · by_contra! h; exact hR (connectedComponentIn_subset S x (hord.out hx_cc hy ⟨hx.2.le, h⟩))

private lemma volume_compl_and_range_baseEval {b : ℕ} (hb : 1 < b) {P : Fin b → Prop}
    (hP0 : P ⟨0, by omega⟩) (hPlast : P ⟨b - 1, by omega⟩)
    (hPgap : ∀ d : Fin b, ¬ P d → 0 < d.1 ∧ ∃ h2 : d.1 + 1 < b,
      P ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ ∧ P ⟨d.1 + 1, h2⟩)
    (hg_ne : Nonempty {c : Fin b // ¬ P c}) :
    volume (Set.Icc 0 1 \ Set.range (baseEval b P)) = 1 ∧
      volume (Set.range (baseEval b P)) = 0 := by
  classical
  have hb0 : 0 < b := by omega
  let Idx := Σ n : ℕ, (Fin n → {c : Fin b // P c}) × {c : Fin b // ¬ P c}
  have hunion : Set.Icc 0 1 \ Set.range (baseEval b P) =
      ⋃ i : Idx, baseComp b P i.1 i.2.1 i.2.2 := by
    rw [compl_range_baseEval_eq_iUnion hb hP0 hPlast hPgap]; ext x; simp [Idx]
  have hvol_S : volume (Set.Icc 0 1 \ Set.range (baseEval b P)) = 1 := by
    rw [hunion, measure_iUnion (pairwise_disjoint_baseComp hb hP0 hPlast hPgap)
      (fun _ ↦ measurableSet_Ioo)]
    have hvc : ∀ i : Idx,
        volume (baseComp b P i.1 i.2.1 i.2.2) = ENNReal.ofReal (((b : ℝ)⁻¹) ^ (i.1 + 1)) := by
      intro i; dsimp [baseComp]; rw [Real.volume_Ioo]; congr 1; ring
    simp_rw [hvc]; rw [tsum_sigma']
    let v : ℕ := Fintype.card {x : Fin b // P x}
    let g : ℕ := Fintype.card {x : Fin b // ¬ P x}
    have hvg : v + g = b := by
      have hle : v ≤ b := Fintype.card_fin b ▸ Fintype.card_subtype_le P
      have hc : g = b - v := Fintype.card_fin b ▸ Fintype.card_subtype_compl P
      omega
    have hg_pos : 0 < g := Fintype.card_pos
    have hlevel : (fun n : ℕ ↦ ∑' _ : (Fin n → {c : Fin b // P c}) × {c : Fin b // ¬ P c},
        ENNReal.ofReal (((b : ℝ)⁻¹) ^ (n + 1))) =
        fun n : ℕ ↦ ENNReal.ofReal (((g : ℝ) * (b : ℝ)⁻¹) * ((v : ℝ) * (b : ℝ)⁻¹) ^ n) := by
      ext n; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
      congr 1; rw [pow_succ', mul_pow]; ring
    have hq_nn : 0 ≤ (v : ℝ) * (b : ℝ)⁻¹ := by positivity
    have hq_lt : (v : ℝ) * (b : ℝ)⁻¹ < 1 := by
      have hv_lt : (v : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : v < b)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
      exact (mul_lt_mul_of_pos_right hv_lt (inv_pos.mpr hb_pos)).trans_eq
        (mul_inv_cancel₀ hb_pos.ne')
    have hsum := (summable_geometric_of_lt_one hq_nn hq_lt).mul_left ((g : ℝ) * (b : ℝ)⁻¹)
    rw [hlevel, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, tsum_mul_left,
      tsum_geometric_of_lt_one hq_nn hq_lt]
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
    have h1 : 1 - (v : ℝ) * (b : ℝ)⁻¹ = (g : ℝ) * (b : ℝ)⁻¹ := by
      have hvg_r : (v : ℝ) + (g : ℝ) = (b : ℝ) := by exact_mod_cast hvg
      field_simp [hb_ne]; linarith
    rw [h1, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hg_pos.ne') (inv_ne_zero hb_ne)),
      ENNReal.ofReal_one]
  refine ⟨hvol_S, ?_⟩
  have hsub : Set.range (baseEval b P) ⊆ Set.Icc 0 1 := by
    rintro _ ⟨a, rfl⟩; rw [baseEval_eq_ofDigits]
    exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  have : Finite {c : Fin b // P c} := Subtype.finite
  have hmeas := (isCompact_range (continuous_baseEval b P)).isClosed.measurableSet
  have hdisj : Disjoint (Set.Icc 0 1 \ Set.range (baseEval b P)) (Set.range (baseEval b P)) :=
    disjoint_sdiff_self_left
  have hadd := measure_union (μ := volume) hdisj hmeas
  rw [Set.sdiff_union_of_subset hsub, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hvol_S] at hadd
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rw [add_zero, ← hadd])

end BaseEngine

/-! ### Part 1: Archimedean Base-$p$ Cantor Set and Base-$p$ Cantor String -/

section ArchimedeanCantor

/-- For every $p > 2$, an even base-$p$ digit sequence has unshifted sum
$\sum_{i=0}^\infty a_i p^{-i}$ outside $[0, 1]$. -/
theorem exists_unshifted_even_base_series_not_mem_Icc {p : ℕ} (hp : 2 < p) :
    ∃ a : ℕ → {c : Fin p // Even c.1},
      Summable (fun i : ℕ ↦ ((a i).1.1 : ℝ) * (p : ℝ) ^ (-(i : ℤ))) ∧
        (∑' i : ℕ, ((a i).1.1 : ℝ) * (p : ℝ) ^ (-(i : ℤ))) ∉ Set.Icc (0 : ℝ) 1 := by
  let a : ℕ → {c : Fin p // Even c.1} := fun i ↦
    if i = 0 then ⟨⟨2, hp⟩, even_two⟩ else ⟨⟨0, by omega⟩, Even.zero⟩
  have hhas : HasSum (fun i : ℕ ↦ ((a i).1.1 : ℝ) * (p : ℝ) ^ (-(i : ℤ))) 2 :=
    (hasSum_single 0 fun i hi ↦ by simp [a, hi]).trans_eq (by simp [a])
  exact ⟨a, hhas.summable, by rw [hhas.tsum_eq, Set.mem_Icc]; norm_num⟩

/-- Specialization at $p = 3$ of the unshifted exponent counterexample. -/
theorem exists_unshifted_even_base_series_three_not_mem_Icc :
    ∃ a : ℕ → {c : Fin 3 // Even c.1},
      Summable (fun i : ℕ ↦ ((a i).1.1 : ℝ) * (3 : ℝ) ^ (-(i : ℤ))) ∧
        (∑' i : ℕ, ((a i).1.1 : ℝ) * (3 : ℝ) ^ (-(i : ℤ))) ∉ Set.Icc (0 : ℝ) 1 :=
  exists_unshifted_even_base_series_not_mem_Icc (by decide)

/-- Evaluation map $\sum_{i=0}^\infty a_i p^{-(i+1)}$ on even base-$p$ digit sequences. -/
noncomputable def evenDigitRealEval (p : ℕ) (a : ℕ → {c : Fin p // Even c.1}) : ℝ :=
  ∑' i : ℕ, ((a i).1.1 : ℝ) * ((p : ℝ)⁻¹) ^ (i + 1)

private lemma evenDigitRealEval_eq_baseEval (p : ℕ) :
    evenDigitRealEval p = baseEval p (fun c ↦ Even c.1) := rfl

/-- Agreement of `evenDigitRealEval` with `Real.ofDigits`. -/
theorem evenDigitRealEval_eq_ofDigits (p : ℕ) (a : ℕ → {c : Fin p // Even c.1}) :
    evenDigitRealEval p a = Real.ofDigits (fun i ↦ (a i).1) :=
  baseEval_eq_ofDigits p (fun c ↦ Even c.1) a

/-- Continuity of `evenDigitRealEval p`. -/
theorem continuous_evenDigitRealEval (p : ℕ) : Continuous (evenDigitRealEval p) :=
  continuous_baseEval p (fun c ↦ Even c.1)

/-- Quantitative separation $p^{-(n+1)}$ at the first differing index $n$ of two even-digit
sequences. -/
theorem le_abs_evenDigitRealEval_sub_of_first_diff {p n : ℕ}
    {a b : ℕ → {c : Fin p // Even c.1}} (heq : ∀ i < n, a i = b i) (hne : a n ≠ b n) :
    ((p : ℝ)⁻¹) ^ (n + 1) ≤ |evenDigitRealEval p a - evenDigitRealEval p b| := by
  have hp : 0 < p := (a n).1.pos
  have h2le : (2 : ℝ) ≤ |((a n).1.1 : ℝ) - ((b n).1.1 : ℝ)| := by
    rcases (a n).2 with ⟨k₁, hk₁⟩; rcases (b n).2 with ⟨k₂, hk₂⟩
    have hk_ne : k₁ ≠ k₂ := fun hk ↦ hne (Subtype.ext (Fin.ext (by omega)))
    rcases Nat.lt_or_lt_of_ne hk_ne with hlt | hlt
    · have hle : ((a n).1.1 : ℝ) + 2 ≤ ((b n).1.1 : ℝ) := by exact_mod_cast (by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hle : ((b n).1.1 : ℝ) + 2 ≤ ((a n).1.1 : ℝ) := by exact_mod_cast (by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [evenDigitRealEval_eq_ofDigits p a, evenDigitRealEval_eq_ofDigits p b,
    Real.ofDigits_eq_sum_add_ofDigits (fun j ↦ (a j).1) (n + 1),
    Real.ofDigits_eq_sum_add_ofDigits (fun j ↦ (b j).1) (n + 1),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hpref : (∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j ↦ (a j).1) i) =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j ↦ (b j).1) i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Real.ofDigitsTerm, heq i (Finset.mem_range.mp hi)]
  let r : ℝ := ((p : ℝ)⁻¹) ^ (n + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let ta : ℝ := Real.ofDigits (fun i ↦ (a (i + (n + 1))).1)
  let tb : ℝ := Real.ofDigits (fun i ↦ (b (i + (n + 1))).1)
  have hdiff : ((∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j ↦ (a j).1) i +
        Real.ofDigitsTerm (fun j ↦ (a j).1) n) + ((p : ℝ) ^ (n + 1))⁻¹ * ta) -
      ((∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j ↦ (b j).1) i +
        Real.ofDigitsTerm (fun j ↦ (b j).1) n) + ((p : ℝ) ^ (n + 1))⁻¹ * tb) =
      ((((a n).1.1 : ℝ) - ((b n).1.1 : ℝ)) + (ta - tb)) * r := by
    rw [hpref]; dsimp [r, Real.ofDigitsTerm]; rw [inv_pow]; ring
  change r ≤ |((∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j ↦ (a j).1) i +
      Real.ofDigitsTerm (fun j ↦ (a j).1) n) + ((p : ℝ) ^ (n + 1))⁻¹ * ta) -
    ((∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j ↦ (b j).1) i +
      Real.ofDigitsTerm (fun j ↦ (b j).1) n) + ((p : ℝ) ^ (n + 1))⁻¹ * tb)|
  rw [hdiff, abs_mul, abs_of_pos hr_pos]
  have htail : |ta - tb| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.ofDigits_nonneg (fun i ↦ (a (i + (n + 1))).1),
      Real.ofDigits_le_one (fun i ↦ (b (i + (n + 1))).1)],
      by linarith [Real.ofDigits_le_one (fun i ↦ (a (i + (n + 1))).1),
        Real.ofDigits_nonneg (fun i ↦ (b (i + (n + 1))).1)]⟩
  have htri := abs_sub_abs_le_abs_sub (((a n).1.1 : ℝ) - ((b n).1.1 : ℝ)) (-(ta - tb))
  rw [abs_neg, sub_neg_eq_add] at htri; nlinarith

/-- Injectivity of `evenDigitRealEval p`. -/
theorem evenDigitRealEval_injective (p : ℕ) : Function.Injective (evenDigitRealEval p) := by
  intro a b hab; by_contra! hne; classical
  rw [Function.ne_iff] at hne; let n := Nat.find hne
  have hp : 0 < p := (a n).1.pos
  have hpos : 0 < ((p : ℝ)⁻¹) ^ (n + 1) := by positivity
  have hle := le_abs_evenDigitRealEval_sub_of_first_diff
    (fun i hi ↦ not_ne_iff.mp (Nat.find_min hne hi)) (Nat.find_spec hne)
  rw [hab, sub_self, abs_zero] at hle; linarith

/-- The archimedean base-$p$ Cantor set $\mathcal{C}_p^* \subseteq [0, 1]$. -/
noncomputable def archimedeanCantorSet (p : ℕ) : Set ℝ := Set.range (evenDigitRealEval p)

@[simp, grind =] theorem mem_archimedeanCantorSet_iff {p : ℕ} {x : ℝ} :
    x ∈ archimedeanCantorSet p ↔ ∃ a : ℕ → {c : Fin p // Even c.1}, evenDigitRealEval p a = x :=
  Iff.rfl

/-- Inclusion `archimedeanCantorSet p ⊆ [0, 1]`. -/
theorem archimedeanCantorSet_subset_Icc (p : ℕ) : archimedeanCantorSet p ⊆ Set.Icc 0 1 := by
  rintro _ ⟨a, rfl⟩; rw [evenDigitRealEval_eq_ofDigits]
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- Membership $0 \in \mathcal{C}_p^*$ for $p > 0$. -/
theorem zero_mem_archimedeanCantorSet {p : ℕ} (hp : 0 < p) : (0 : ℝ) ∈ archimedeanCantorSet p :=
  ⟨fun _ ↦ ⟨⟨0, hp⟩, Even.zero⟩, by simp [evenDigitRealEval]⟩

private lemma even_sub_one_of_odd {p : ℕ} (hodd : Odd p) : Even (p - 1) := by
  rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩

/-- Membership $1 \in \mathcal{C}_p^*$ for odd $p > 1$ via constant digit $p - 1$. -/
theorem one_mem_archimedeanCantorSet {p : ℕ} (hp : 1 < p) (hodd : Odd p) :
    (1 : ℝ) ∈ archimedeanCantorSet p :=
  ⟨fun _ ↦ ⟨⟨p - 1, Nat.sub_one_lt_of_lt hp⟩, even_sub_one_of_odd hodd⟩, by
    rw [evenDigitRealEval_eq_ofDigits]; exact Real.ofDigits_const_last_eq_one' hp⟩

/-- Homeomorphism between $\mathbb{N} \to \{c : \mathrm{Fin}\,p \mid \mathrm{Even}\,c\}$ and
`archimedeanCantorSet p`. -/
noncomputable def archimedeanCantorHomeomorphSeq (p : ℕ) :
    (ℕ → {c : Fin p // Even c.1}) ≃ₜ archimedeanCantorSet p := by
  have : Finite {c : Fin p // Even c.1} := Subtype.finite
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun a ↦ ⟨evenDigitRealEval p a, ⟨a, rfl⟩⟩)
      ⟨fun a b h ↦ evenDigitRealEval_injective p (Subtype.ext_iff.mp h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩)
    ((continuous_evenDigitRealEval p).subtype_mk _)

@[simp] theorem coe_archimedeanCantorHomeomorphSeq_apply (p : ℕ)
    (a : ℕ → {c : Fin p // Even c.1}) :
    (archimedeanCantorHomeomorphSeq p a : ℝ) = evenDigitRealEval p a := rfl

/-- Compactness and closedness of `archimedeanCantorSet p`. -/
theorem isCompact_and_isClosed_archimedeanCantorSet (p : ℕ) :
    IsCompact (archimedeanCantorSet p) ∧ IsClosed (archimedeanCantorSet p) := by
  have : Finite {c : Fin p // Even c.1} := Subtype.finite
  have hc := isCompact_range (continuous_evenDigitRealEval p)
  exact ⟨hc, hc.isClosed⟩

/-- Exact agreement `archimedeanCantorSet 3 = cantorSet`. -/
theorem archimedeanCantorSet_three_eq_cantorSet : archimedeanCantorSet 3 = _root_.cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]; ext x
  simp only [mem_archimedeanCantorSet_iff, Set.mem_ofPred_eq]
  have heven_iff : ∀ c : Fin 3, Even c.1 ↔ c ≠ 1 := by decide
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨fun i ↦ (a i).1, fun i ↦ (heven_iff _).mp (a i).2,
      by rwa [← evenDigitRealEval_eq_ofDigits]⟩,
    fun ⟨a, ha1, ha⟩ ↦ ⟨fun i ↦ ⟨a i, (heven_iff _).mpr (ha1 i)⟩,
      by rwa [evenDigitRealEval_eq_ofDigits]⟩⟩

/-- The archimedean base-$p$ Cantor string $\mathcal{CS}_p^* = [0, 1] \setminus \mathcal{C}_p^*$. -/
noncomputable def archimedeanCantorString (p : ℕ) : Set ℝ :=
  Set.Icc 0 1 \ archimedeanCantorSet p

@[simp, grind =] theorem mem_archimedeanCantorString_iff {p : ℕ} {x : ℝ} :
    x ∈ archimedeanCantorString p ↔ x ∈ Set.Icc 0 1 ∧ x ∉ archimedeanCantorSet p := Iff.rfl

section OddPrimeCantorString

variable (p : ℕ) [hp : Fact p.Prime]

private lemma odd_of_prime_gt_two (hp2 : 2 < p) : Odd p := hp.out.odd_of_ne_two (by omega)

private lemma evenDigit_gap (hp2 : 2 < p) (d : Fin p) (hd : ¬ Even d.1) :
    0 < d.1 ∧ ∃ h2 : d.1 + 1 < p,
      Even (⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ : Fin p).1 ∧
        Even (⟨d.1 + 1, h2⟩ : Fin p).1 := by
  rcases Nat.not_even_iff_odd.mp hd with ⟨k, hk⟩
  rcases odd_of_prime_gt_two p hp2 with ⟨m, hm⟩
  have := d.2; exact ⟨by omega, by omega, ⟨k, by dsimp; omega⟩, ⟨k + 1, by dsimp; omega⟩⟩

/-- For odd prime $p > 2$, $\mathcal{CS}_p^* = (0, 1) \setminus \mathcal{C}_p^*$ and is open. -/
theorem archimedeanCantorString_eq_Ioo_diff_and_isOpen (hp2 : 2 < p) :
    archimedeanCantorString p = Set.Ioo 0 1 \ archimedeanCantorSet p ∧
      IsOpen (archimedeanCantorString p) := by
  have heq : archimedeanCantorString p = Set.Ioo 0 1 \ archimedeanCantorSet p := by
    ext x; simp only [mem_archimedeanCantorString_iff, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo]
    refine ⟨fun ⟨⟨h0, h1⟩, hx⟩ ↦ ⟨⟨lt_of_le_of_ne h0 fun h ↦
        hx (h ▸ zero_mem_archimedeanCantorSet hp.out.pos),
      lt_of_le_of_ne h1 fun h ↦ hx (h ▸ one_mem_archimedeanCantorSet (by omega)
        (odd_of_prime_gt_two p hp2))⟩, hx⟩, fun ⟨⟨h0, h1⟩, hx⟩ ↦ ⟨⟨h0.le, h1.le⟩, hx⟩⟩
  exact ⟨heq, heq ▸ isOpen_Ioo.sdiff (isCompact_and_isClosed_archimedeanCantorSet p).2⟩

/-- For odd prime $p > 2$, there are $(p + 1) / 2$ even digits and $(p - 1) / 2$ odd digits. -/
theorem card_even_and_odd_digit (hp2 : 2 < p) :
    Fintype.card {c : Fin p // Even c.1} = (p + 1) / 2 ∧
      Fintype.card {c : Fin p // Odd c.1} = (p - 1) / 2 := by
  rcases odd_of_prime_gt_two p hp2 with ⟨k, hk⟩
  have heven : Fintype.card {c : Fin p // Even c.1} = (p + 1) / 2 := by
    have hbij : Function.Bijective (fun (j : Fin (k + 1)) ↦
        (⟨⟨2 * j.1, by omega⟩, ⟨j.1, by ring⟩⟩ : {c : Fin p // Even c.1})) := by
      refine ⟨fun i j hij ↦ Fin.ext (by have := congrArg (fun x ↦ x.1.1) hij; dsimp at this; omega),
        ?_⟩
      rintro ⟨⟨c, hc_lt⟩, hce⟩; rcases hce with ⟨j, hj⟩; dsimp at hj
      exact ⟨⟨j, by omega⟩, Subtype.ext (Fin.ext (by dsimp; omega))⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]; omega
  refine ⟨heven, ?_⟩
  have hodd_eq : Fintype.card {x : Fin p // Odd x.1} = Fintype.card {x : Fin p // ¬ Even x.1} :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Nat.not_even_iff_odd.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Nat.not_even_iff_odd.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hc := Fintype.card_subtype_compl (fun x : Fin p ↦ Even x.1)
  rw [Fintype.card_fin] at hc; change _ = p - Fintype.card {c : Fin p // Even c.1} at hc
  rw [hodd_eq, hc, heven]; omega

/-- Finite prefix sum $\sum_{i=0}^{n-1} w_i p^{-(i+1)}$ of an even base-$p$ word of length $n$. -/
noncomputable def evenWordPrefixSum {n : ℕ} (w : Fin n → {c : Fin p // Even c.1}) : ℝ :=
  ∑ i : Fin n, ((w i).1.1 : ℝ) * ((p : ℝ)⁻¹) ^ ((i : ℕ) + 1)

/-- Deleted open interval of generation $n$ in `archimedeanCantorString p`. -/
noncomputable def archimedeanCantorComponent (n : ℕ) (w : Fin n → {c : Fin p // Even c.1})
    (d : {c : Fin p // Odd c.1}) : Set ℝ :=
  Set.Ioo (evenWordPrefixSum p w + (d.1.1 : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1))
    (evenWordPrefixSum p w + ((d.1.1 : ℝ) + 1) * ((p : ℝ)⁻¹) ^ (n + 1))

/-- Both endpoints of every `archimedeanCantorComponent` belong to `archimedeanCantorSet p`. -/
theorem endpoints_mem_archimedeanCantorSet (hp2 : 2 < p) (n : ℕ)
    (w : Fin n → {c : Fin p // Even c.1}) (d : {c : Fin p // Odd c.1}) :
    (evenWordPrefixSum p w + (d.1.1 : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1)) ∈ archimedeanCantorSet p ∧
      (evenWordPrefixSum p w + ((d.1.1 : ℝ) + 1) * ((p : ℝ)⁻¹) ^ (n + 1)) ∈
        archimedeanCantorSet p :=
  endpoints_mem_range_baseEval (by omega) Even.zero
    (even_sub_one_of_odd (odd_of_prime_gt_two p hp2)) (evenDigit_gap p hp2) n w
    ⟨d.1, Nat.not_even_iff_odd.mpr d.2⟩

/-- Openness, connectedness, Lebesgue measure $p^{-(n+1)}$, and diameter $p^{-(n+1)}$ of each
`archimedeanCantorComponent`. -/
theorem properties_archimedeanCantorComponent (n : ℕ) (w : Fin n → {c : Fin p // Even c.1})
    (d : {c : Fin p // Odd c.1}) :
    IsOpen (archimedeanCantorComponent p n w d) ∧
      IsConnected (archimedeanCantorComponent p n w d) ∧
      volume (archimedeanCantorComponent p n w d) = ENNReal.ofReal (((p : ℝ)⁻¹) ^ (n + 1)) ∧
      Metric.diam (archimedeanCantorComponent p n w d) = ((p : ℝ)⁻¹) ^ (n + 1) := by
  have hpos : 0 < ((p : ℝ)⁻¹) ^ (n + 1) := by have := hp.out.pos; positivity
  have hdiff : (evenWordPrefixSum p w + ((d.1.1 : ℝ) + 1) * ((p : ℝ)⁻¹) ^ (n + 1)) -
      (evenWordPrefixSum p w + (d.1.1 : ℝ) * ((p : ℝ)⁻¹) ^ (n + 1)) = ((p : ℝ)⁻¹) ^ (n + 1) := by
    ring
  exact ⟨isOpen_Ioo, isConnected_Ioo (by linarith),
    by rw [archimedeanCantorComponent, Real.volume_Ioo, hdiff],
    by rw [archimedeanCantorComponent, Real.diam_Ioo (by linarith), hdiff]⟩

/-- Multiplicity $\left(\frac{p + 1}{2}\right)^n \frac{p - 1}{2}$ at generation $n$. -/
theorem card_archimedeanCantorGenIndex (hp2 : 2 < p) (n : ℕ) :
    Fintype.card ((Fin n → {c : Fin p // Even c.1}) × {c : Fin p // Odd c.1}) =
      ((p + 1) / 2) ^ n * ((p - 1) / 2) := by
  obtain ⟨he, ho⟩ := card_even_and_odd_digit p hp2
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, he, ho]

/-- Pairwise disjointness of all deleted open intervals `archimedeanCantorComponent p n w d`. -/
theorem pairwise_disjoint_archimedeanCantorComponent (hp2 : 2 < p) :
    Pairwise fun (i j : Σ n : ℕ, (Fin n → {c : Fin p // Even c.1}) × {c : Fin p // Odd c.1}) ↦
      Disjoint (archimedeanCantorComponent p i.1 i.2.1 i.2.2)
        (archimedeanCantorComponent p j.1 j.2.1 j.2.2) := by
  rintro ⟨n₁, w₁, d₁⟩ ⟨n₂, w₂, d₂⟩ hij; dsimp only
  refine pairwise_disjoint_baseComp (b := p) (P := fun c ↦ Even c.1) (by omega) Even.zero
    (even_sub_one_of_odd (odd_of_prime_gt_two p hp2)) (evenDigit_gap p hp2)
    (i := ⟨n₁, w₁, ⟨d₁.1, Nat.not_even_iff_odd.mpr d₁.2⟩⟩)
    (j := ⟨n₂, w₂, ⟨d₂.1, Nat.not_even_iff_odd.mpr d₂.2⟩⟩) fun heq ↦ hij ?_
  injection heq with hn hpair; subst hn
  injection hpair with hw hd; subst hw
  injection hd with hd_val; rw [Subtype.ext hd_val]

/-- Decomposition of `archimedeanCantorString p` as the union of `archimedeanCantorComponent`. -/
theorem archimedeanCantorString_eq_iUnion_component (hp2 : 2 < p) :
    archimedeanCantorString p =
      ⋃ (n : ℕ) (w : Fin n → {c : Fin p // Even c.1}) (d : {c : Fin p // Odd c.1}),
        archimedeanCantorComponent p n w d := by
  rw [archimedeanCantorString, archimedeanCantorSet, evenDigitRealEval_eq_baseEval,
    compl_range_baseEval_eq_iUnion (by omega) Even.zero
      (even_sub_one_of_odd (odd_of_prime_gt_two p hp2)) (evenDigit_gap p hp2)]
  ext x; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨n, w, ⟨d, hd⟩, hx⟩ ↦ ⟨n, w, ⟨d, Nat.not_even_iff_odd.mp hd⟩, hx⟩,
    fun ⟨n, w, ⟨d, hd⟩, hx⟩ ↦ ⟨n, w, ⟨d, Nat.not_even_iff_odd.mpr hd⟩, hx⟩⟩

/-- Every `archimedeanCantorComponent p n w d` is a connected component of
`archimedeanCantorString p`. -/
theorem connectedComponentIn_archimedeanCantorString (hp2 : 2 < p) (n : ℕ)
    (w : Fin n → {c : Fin p // Even c.1}) (d : {c : Fin p // Odd c.1})
    {x : ℝ} (hx : x ∈ archimedeanCantorComponent p n w d) :
    connectedComponentIn (archimedeanCantorString p) x = archimedeanCantorComponent p n w d := by
  obtain ⟨hL, hR⟩ := endpoints_mem_archimedeanCantorSet p hp2 n w d
  have hsub : archimedeanCantorComponent p n w d ⊆ archimedeanCantorString p := fun y hy ↦ by
    rw [archimedeanCantorString_eq_iUnion_component p hp2]
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨d, hy⟩⟩⟩
  exact connectedComponentIn_eq_Ioo_of_endpoints hsub (fun h ↦ h.2 hL) (fun h ↦ h.2 hR) hx

/-- For odd prime $p > 2$, `archimedeanCantorString p` has Lebesgue measure $1$ and
`archimedeanCantorSet p` has Lebesgue measure $0$. -/
theorem volume_archimedeanCantorString_and_set (hp2 : 2 < p) :
    volume (archimedeanCantorString p) = 1 ∧ volume (archimedeanCantorSet p) = 0 :=
  volume_compl_and_range_baseEval (b := p) (P := fun c ↦ Even c.1) (by omega) Even.zero
    (even_sub_one_of_odd (odd_of_prime_gt_two p hp2)) (evenDigit_gap p hp2)
    ⟨⟨⟨1, by omega⟩, Nat.not_even_one⟩⟩

end OddPrimeCantorString

end ArchimedeanCantor

/-! ### Part 2: Smith's General Base-$m$ Cantor Set, String, and Geometric Zeta Function -/

section SmithCantor

/-- Retained base-$m$ digits $\{d \in \mathrm{Fin}\,m \mid d \neq 1\}$ in Smith's Cantor set. -/
abbrev smithDigit (m : ℕ) : Type := {d : Fin m // d.1 ≠ 1}

/-- For $m > 1$, `smithDigit m` has cardinality $m - 1$. -/
theorem card_smithDigit {m : ℕ} (hm : 1 < m) : Fintype.card (smithDigit m) = m - 1 := by
  have hone : Fintype.card {d : Fin m // ¬ d.1 ≠ 1} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, hm⟩, not_not.mpr rfl⟩,
      fun ⟨⟨_, _⟩, hd⟩ ↦ Subtype.ext (Fin.ext (not_not.mp hd))⟩
  have h := Fintype.card_subtype_compl (fun d : Fin m ↦ d.1 ≠ 1)
  rw [Fintype.card_fin] at h
  change Fintype.card {d : Fin m // ¬ d.1 ≠ 1} = m - Fintype.card (smithDigit m) at h
  have hle : Fintype.card (smithDigit m) ≤ m := by simp
  rw [hone] at h; omega

/-- Evaluation map $\sum_{i=0}^\infty a_i m^{-(i+1)}$ on sequences in `smithDigit m`. -/
noncomputable def smithRealEval (m : ℕ) (a : ℕ → smithDigit m) : ℝ :=
  ∑' i : ℕ, ((a i).1.1 : ℝ) * ((m : ℝ)⁻¹) ^ (i + 1)

private lemma smithRealEval_eq_baseEval (m : ℕ) :
    smithRealEval m = baseEval m (fun d ↦ d.1 ≠ 1) := rfl

/-- Agreement of `smithRealEval` with `Real.ofDigits`. -/
theorem smithRealEval_eq_ofDigits (m : ℕ) (a : ℕ → smithDigit m) :
    smithRealEval m a = Real.ofDigits (fun i ↦ (a i).1) :=
  baseEval_eq_ofDigits m (fun d ↦ d.1 ≠ 1) a

/-- Smith's general base-$m$ Cantor set $\mathcal{C}_m \subseteq [0, 1]$. -/
noncomputable def smithCantorSet (m : ℕ) : Set ℝ := Set.range (smithRealEval m)

@[simp, grind =] theorem mem_smithCantorSet_iff {m : ℕ} {x : ℝ} :
    x ∈ smithCantorSet m ↔ ∃ a : ℕ → smithDigit m, smithRealEval m a = x := Iff.rfl

/-- Compactness, closedness, and $[0, 1]$-inclusion of `smithCantorSet m`. -/
theorem isCompact_and_subset_smithCantorSet (m : ℕ) :
    IsCompact (smithCantorSet m) ∧ IsClosed (smithCantorSet m) ∧
      smithCantorSet m ⊆ Set.Icc 0 1 := by
  have : Finite (smithDigit m) := Subtype.finite
  have hcomp : IsCompact (smithCantorSet m) := isCompact_range (continuous_baseEval m _)
  refine ⟨hcomp, hcomp.isClosed, ?_⟩
  rintro _ ⟨a, rfl⟩; rw [smithRealEval_eq_ofDigits]
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- For $m > 2$, $0 \in \mathcal{C}_m$, $1 \in \mathcal{C}_m$, and $\mathcal{C}_m$ is nonempty. -/
theorem zero_and_one_mem_smithCantorSet {m : ℕ} (hm : 2 < m) :
    (0 : ℝ) ∈ smithCantorSet m ∧ (1 : ℝ) ∈ smithCantorSet m ∧ (smithCantorSet m).Nonempty := by
  have h0 : (0 : ℝ) ∈ smithCantorSet m :=
    ⟨fun _ ↦ ⟨⟨0, by omega⟩, Nat.zero_ne_one⟩, by simp [smithRealEval]⟩
  have h1 : (1 : ℝ) ∈ smithCantorSet m :=
    ⟨fun _ ↦ ⟨⟨m - 1, by omega⟩, show m - 1 ≠ 1 by omega⟩, by
      rw [smithRealEval_eq_ofDigits]; exact Real.ofDigits_const_last_eq_one' (by omega)⟩
  exact ⟨h0, h1, ⟨0, h0⟩⟩

/-- Exact agreement `smithCantorSet 3 = cantorSet`. -/
theorem smithCantorSet_three_eq_cantorSet : smithCantorSet 3 = _root_.cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]; ext x
  simp only [mem_smithCantorSet_iff, Set.mem_ofPred_eq]
  have hne_iff : ∀ d : Fin 3, d.1 ≠ 1 ↔ d ≠ 1 := fun d ↦ by simp [Fin.ext_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨fun i ↦ (a i).1, fun i ↦ (hne_iff _).mp (a i).2,
      by rwa [← smithRealEval_eq_ofDigits]⟩,
    fun ⟨a, ha1, ha⟩ ↦ ⟨fun i ↦ ⟨a i, (hne_iff _).mpr (ha1 i)⟩,
      by rwa [smithRealEval_eq_ofDigits]⟩⟩

/-- Contracting similarity branches $x \mapsto (d + x) / m$ ($d \in \mathrm{smithDigit}\,m$). -/
noncomputable def smithCantorIFS (m : ℕ) (d : smithDigit m) (x : ℝ) : ℝ :=
  ((d.1.1 : ℝ) + x) / (m : ℝ)

@[simp, grind =] theorem smithCantorIFS_apply (m : ℕ) (d : smithDigit m) (x : ℝ) :
    smithCantorIFS m d x = ((d.1.1 : ℝ) + x) / (m : ℝ) := rfl

/-- For $m > 1$, each branch of `smithCantorIFS m` is a contracting similarity of ratio $m^{-1}$. -/
theorem isContractingSimilarity_smithCantorIFS {m : ℕ} (hm : 1 < m) (d : smithDigit m) :
    Dynamics.IsContractingSimilarity (m : ℝ)⁻¹ (smithCantorIFS m d) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨by positivity, inv_lt_one_of_one_lt₀ hm1, fun x y ↦ ?_⟩
  simp only [smithCantorIFS_apply, Real.dist_eq]
  rw [show ((d.1.1 : ℝ) + x) / (m : ℝ) - ((d.1.1 : ℝ) + y) / (m : ℝ) = (m : ℝ)⁻¹ * (x - y) by ring,
    abs_mul, abs_of_pos (by positivity)]

/-- Self-similarity equation `(⋃ d, smithCantorIFS m d '' smithCantorSet m) = smithCantorSet m`. -/
theorem iUnion_image_smithCantorIFS {m : ℕ} (hm : 0 < m) :
    (⋃ d : smithDigit m, smithCantorIFS m d '' smithCantorSet m) = smithCantorSet m :=
  iUnion_baseMap_range_baseEval hm (fun d ↦ d.1 ≠ 1)

/-- For $m > 2$, `smithCantorSet m` is the Hutchinson attractor of `smithCantorIFS m`. -/
theorem attractor_smithCantorSet {m : ℕ} (hm : 2 < m) :
    have : Nonempty (smithDigit m) := ⟨⟨⟨0, by omega⟩, Nat.zero_ne_one⟩⟩
    ((Dynamics.isHyperbolicIFS_of_isContractingSimilarity
        (isContractingSimilarity_smithCantorIFS (by omega : 1 < m))).attractor : Set ℝ) =
      smithCantorSet m := by
  let _ : Nonempty (smithDigit m) := ⟨⟨⟨0, by omega⟩, Nat.zero_ne_one⟩⟩
  let B : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨smithCantorSet m, (isCompact_and_subset_smithCantorSet m).1⟩,
      (zero_and_one_mem_smithCantorSet hm).2.2⟩
  exact congrArg SetLike.coe (Dynamics.eq_attractor_of_iUnion_image_eq
    (Dynamics.isHyperbolicIFS_of_isContractingSimilarity
      (isContractingSimilarity_smithCantorIFS (by omega : 1 < m)))
    (iUnion_image_smithCantorIFS (by omega)) (B := B)).symm

/-- Smith's general Cantor string $\mathcal{CS}_m = [0, 1] \setminus \mathcal{C}_m$. -/
noncomputable def smithCantorString (m : ℕ) : Set ℝ := Set.Icc 0 1 \ smithCantorSet m

@[simp, grind =] theorem mem_smithCantorString_iff {m : ℕ} {x : ℝ} :
    x ∈ smithCantorString m ↔ x ∈ Set.Icc 0 1 ∧ x ∉ smithCantorSet m := Iff.rfl

/-- Prefix sum $\sum_{i=0}^{n-1} w_i m^{-(i+1)}$ of a word in `smithDigit m`. -/
noncomputable def smithWordPrefixSum (m : ℕ) {n : ℕ} (w : Fin n → smithDigit m) : ℝ :=
  ∑ i : Fin n, ((w i).1.1 : ℝ) * ((m : ℝ)⁻¹) ^ ((i : ℕ) + 1)

/-- Generation-$n$ deleted open interval of `smithCantorString m` indexed by $w$. -/
noncomputable def smithCantorComponent (m n : ℕ) (w : Fin n → smithDigit m) : Set ℝ :=
  Set.Ioo (smithWordPrefixSum m w + ((m : ℝ)⁻¹) ^ (n + 1))
    (smithWordPrefixSum m w + 2 * ((m : ℝ)⁻¹) ^ (n + 1))

private lemma smithDigit_gap {m : ℕ} (hm : 2 < m) (d : Fin m) (hd : ¬ d.1 ≠ 1) :
    0 < d.1 ∧ ∃ h2 : d.1 + 1 < m,
      (⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ : Fin m).1 ≠ 1 ∧
        (⟨d.1 + 1, h2⟩ : Fin m).1 ≠ 1 := by
  have hd1 : d.1 = 1 := not_not.mp hd
  exact ⟨by omega, by omega, by dsimp; omega, by dsimp; omega⟩

private lemma smithCantorComponent_eq_baseComp {m n : ℕ} (hm : 2 < m) (w : Fin n → smithDigit m) :
    smithCantorComponent m n w =
      baseComp m (fun d ↦ d.1 ≠ 1) n w ⟨⟨1, by omega⟩, not_not.mpr rfl⟩ := by
  dsimp [smithCantorComponent, smithWordPrefixSum, baseComp, basePref]; congr 1 <;> norm_num

/-- Both endpoints of every `smithCantorComponent m n w` belong to `smithCantorSet m`. -/
theorem endpoints_mem_smithCantorSet {m : ℕ} (hm : 2 < m) (n : ℕ) (w : Fin n → smithDigit m) :
    (smithWordPrefixSum m w + ((m : ℝ)⁻¹) ^ (n + 1)) ∈ smithCantorSet m ∧
      (smithWordPrefixSum m w + 2 * ((m : ℝ)⁻¹) ^ (n + 1)) ∈ smithCantorSet m := by
  have h := endpoints_mem_range_baseEval (b := m) (P := fun d ↦ d.1 ≠ 1) (by omega)
    Nat.zero_ne_one (show m - 1 ≠ 1 by omega) (smithDigit_gap hm) n w
    ⟨⟨1, by omega⟩, not_not.mpr rfl⟩
  simpa [smithCantorSet, smithRealEval_eq_baseEval, smithWordPrefixSum, basePref,
    one_add_one_eq_two] using h

/-- Multiplicity $(m - 1)^n$ of generation-$n$ intervals in `smithCantorString m`. -/
theorem card_smithWord {m : ℕ} (hm : 1 < m) (n : ℕ) :
    Fintype.card (Fin n → smithDigit m) = (m - 1) ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, card_smithDigit hm]

/-- Pairwise disjointness of all deleted open intervals `smithCantorComponent m n w`. -/
theorem pairwise_disjoint_smithCantorComponent {m : ℕ} (hm : 2 < m) :
    Pairwise fun (i j : Σ n : ℕ, Fin n → smithDigit m) ↦
      Disjoint (smithCantorComponent m i.1 i.2) (smithCantorComponent m j.1 j.2) := by
  rintro ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ hij; dsimp only
  rw [smithCantorComponent_eq_baseComp hm w₁, smithCantorComponent_eq_baseComp hm w₂]
  refine pairwise_disjoint_baseComp (b := m) (P := fun d ↦ d.1 ≠ 1) (by omega) Nat.zero_ne_one
    (show m - 1 ≠ 1 by omega) (smithDigit_gap hm)
    (i := ⟨n₁, w₁, ⟨⟨1, by omega⟩, not_not.mpr rfl⟩⟩)
    (j := ⟨n₂, w₂, ⟨⟨1, by omega⟩, not_not.mpr rfl⟩⟩) fun heq ↦ hij ?_
  injection heq with hn hpair; subst hn
  injection hpair with hw _; subst hw; rfl

/-- Decomposition of `smithCantorString m` as the union of `smithCantorComponent m n w`. -/
theorem smithCantorString_eq_iUnion_component {m : ℕ} (hm : 2 < m) :
    smithCantorString m = ⋃ (n : ℕ) (w : Fin n → smithDigit m), smithCantorComponent m n w := by
  rw [smithCantorString, smithCantorSet, smithRealEval_eq_baseEval,
    compl_range_baseEval_eq_iUnion (b := m) (P := fun d ↦ d.1 ≠ 1) (by omega)
      Nat.zero_ne_one (show m - 1 ≠ 1 by omega) (smithDigit_gap hm)]
  ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨n, w, ⟨⟨d, hd_lt⟩, hd⟩, hx⟩ ↦ ?_,
    fun ⟨n, w, hx⟩ ↦ ⟨n, w, ⟨⟨1, by omega⟩, not_not.mpr rfl⟩,
      by rwa [← smithCantorComponent_eq_baseComp hm w]⟩⟩
  have hd1 : d = 1 := not_not.mp hd; subst hd1
  exact ⟨n, w, by rwa [smithCantorComponent_eq_baseComp hm w]⟩

/-- Every `smithCantorComponent m n w` is a connected component of `smithCantorString m` with
Lebesgue measure $m^{-(n+1)}$. -/
theorem connectedComponentIn_and_volume_smithCantorComponent {m : ℕ} (hm : 2 < m) (n : ℕ)
    (w : Fin n → smithDigit m) :
    volume (smithCantorComponent m n w) = ENNReal.ofReal (((m : ℝ)⁻¹) ^ (n + 1)) ∧
      ∀ x ∈ smithCantorComponent m n w,
        connectedComponentIn (smithCantorString m) x = smithCantorComponent m n w := by
  have hdiff : (smithWordPrefixSum m w + 2 * ((m : ℝ)⁻¹) ^ (n + 1)) -
      (smithWordPrefixSum m w + ((m : ℝ)⁻¹) ^ (n + 1)) = ((m : ℝ)⁻¹) ^ (n + 1) := by ring
  obtain ⟨hL, hR⟩ := endpoints_mem_smithCantorSet hm n w
  have hsub : smithCantorComponent m n w ⊆ smithCantorString m := fun y hy ↦ by
    rw [smithCantorString_eq_iUnion_component hm]; exact Set.mem_iUnion₂.mpr ⟨n, w, hy⟩
  exact ⟨by rw [smithCantorComponent, Real.volume_Ioo, hdiff],
    fun x hx ↦ connectedComponentIn_eq_Ioo_of_endpoints hsub (fun h ↦ h.2 hL) (fun h ↦ h.2 hR) hx⟩

/-- For $m > 2$, `smithCantorString m` has Lebesgue measure $1$ and `smithCantorSet m` has Lebesgue
measure $0$. -/
theorem volume_smithCantorString_and_set {m : ℕ} (hm : 2 < m) :
    volume (smithCantorString m) = 1 ∧ volume (smithCantorSet m) = 0 :=
  volume_compl_and_range_baseEval (b := m) (P := fun d ↦ d.1 ≠ 1) (by omega) Nat.zero_ne_one
    (show m - 1 ≠ 1 by omega) (smithDigit_gap hm) ⟨⟨⟨1, by omega⟩, not_not.mpr rfl⟩⟩

/-! ### Geometric Zeta Function, Complex Dimensions, and Residues of $\mathcal{CS}_m$ -/

/-- Closed-form meromorphic geometric zeta function
$\zeta_{\mathcal{CS}_m}(s) = \frac{1}{m^s + 1 - m}$ of Smith's general Cantor string. -/
noncomputable def smithCantorZeta (m : ℕ) (s : ℂ) : ℂ := 1 / ((m : ℂ) ^ s + 1 - (m : ℂ))

/-- Definitional unfolding of `smithCantorZeta`. -/
theorem smithCantorZeta_def (m : ℕ) (s : ℂ) :
    smithCantorZeta m s = 1 / ((m : ℂ) ^ s + 1 - (m : ℂ)) := rfl

private lemma smith_cpow_eq_exp_log {m : ℕ} (hm : 0 < m) (s : ℂ) :
    (m : ℂ) ^ s = Complex.exp ((Real.log (m : ℝ) : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne'), ← Complex.ofReal_natCast m,
    ← Complex.ofReal_log (Nat.cast_nonneg m)]

private lemma analyticAt_smithDen {m : ℕ} (hm : 0 < m) (z : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ (m : ℂ) ^ s + 1 - (m : ℂ)) z := by
  rw [show (fun s : ℂ ↦ (m : ℂ) ^ s + 1 - (m : ℂ)) =
      fun s : ℂ ↦ Complex.exp ((Real.log (m : ℝ) : ℂ) * s) + 1 - (m : ℂ) from
    funext fun s ↦ by rw [smith_cpow_eq_exp_log hm s]]
  fun_prop

/-- For $m > 2$, `smithCantorZeta m` is meromorphic at every $z \in \mathbb{C}$. -/
theorem meromorphicAt_smithCantorZeta {m : ℕ} (hm : 2 < m) (z : ℂ) :
    MeromorphicAt (smithCantorZeta m) z :=
  analyticAt_const.meromorphicAt.div (analyticAt_smithDen (by omega) z).meromorphicAt

/-- Summability and Dirichlet series evaluation of `smithCantorZeta m` on
$\mathrm{Re}(s) > \frac{\log(m - 1)}{\log m}$. -/
theorem summable_and_tsum_smithCantorZeta {m : ℕ} (hm : 2 < m) {s : ℂ}
    (hs : Real.log ((m : ℝ) - 1) / Real.log (m : ℝ) < s.re) :
    Summable (fun nw : Σ n : ℕ, Fin n → smithDigit m ↦ ((((m : ℝ)⁻¹) ^ (nw.1 + 1) : ℝ) : ℂ) ^ s) ∧
      (∑' nw : Σ n : ℕ, Fin n → smithDigit m, ((((m : ℝ)⁻¹) ^ (nw.1 + 1) : ℝ) : ℂ) ^ s) =
        smithCantorZeta m s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let w_m : ℂ := (m : ℂ) ^ (-s)
  have hwm_inv : w_m = ((m : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have hterm_eq : ∀ n : ℕ, ((((m : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) ^ s = w_m ^ (n + 1) := fun n ↦ by
    have hr_pos : 0 < ((m : ℝ)⁻¹) ^ (n + 1) := by positivity
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_log hr_pos.le, Real.log_pow, Real.log_inv]
    dsimp [w_m]; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      ← Complex.exp_nat_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_log hm_pos.le]
    congr 1; push_cast; ring
  have hnorm_lt : (((m : ℝ) - 1) * ‖w_m‖) < 1 := by
    dsimp [w_m]
    rw [← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
    have hexp := Real.exp_strictMono ((div_lt_iff₀ (Real.log_pos hm1_lt)).mp hs)
    rw [Real.exp_log hm_sub_pos, mul_comm, ← Real.rpow_def_of_pos hm_pos] at hexp
    exact (mul_lt_mul_of_pos_right hexp (Real.rpow_pos_of_pos hm_pos _)).trans_eq
      (by rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero])
  have hnorm_c : ‖((m : ℂ) - 1) * w_m‖ < 1 := by
    rw [norm_mul, show ((m : ℂ) - 1) = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg hm_sub_pos.le]; exact hnorm_lt
  have hsum_norm : Summable (fun nw : Σ n : ℕ, Fin n → smithDigit m ↦
      ‖((((m : ℝ)⁻¹) ^ (nw.1 + 1) : ℝ) : ℂ) ^ s‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hlev : (fun n : ℕ ↦ ∑' _ : Fin n → smithDigit m,
        ‖((((m : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) ^ s‖) =
        fun n : ℕ ↦ ‖w_m‖ * (((m : ℝ) - 1) * ‖w_m‖) ^ n := by
      ext n; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_smithWord (by omega),
        hterm_eq n, norm_pow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one, pow_succ', mul_pow]; ring
    rw [hlev]; exact (summable_geometric_of_lt_one (by positivity) hnorm_lt).mul_left _
  have hsum := Summable.of_norm hsum_norm
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  have hlev_c : (fun n : ℕ ↦ ∑' _ : Fin n → smithDigit m,
      ((((m : ℝ)⁻¹) ^ (n + 1) : ℝ) : ℂ) ^ s) =
      fun n : ℕ ↦ w_m * (((m : ℂ) - 1) * w_m) ^ n := by
    ext n; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_smithWord (by omega),
      hterm_eq n, nsmul_eq_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
      pow_succ', mul_pow]; ring
  rw [hlev_c, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_c, smithCantorZeta, hwm_inv]
  have hms_ne : (m : ℂ) ^ s ≠ 0 := by
    rw [smith_cpow_eq_exp_log (by omega)]; exact Complex.exp_ne_zero _
  rw [one_div, ← mul_inv, mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hms_ne, mul_one]
  congr 1; ring

private lemma smithDen_eq_zero_iff {m : ℕ} (hm : 2 < m) (ω : ℂ) :
    (m : ℂ) ^ ω + 1 - (m : ℂ) = 0 ↔
      ∃ k : ℤ, ω = ((Real.log ((m : ℝ) - 1) / Real.log (m : ℝ) : ℝ) : ℂ) +
        Complex.I * (k : ℂ) * ((2 * Real.pi / Real.log (m : ℝ) : ℝ) : ℂ) := by
  have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let lam_r : ℝ := Real.log (m : ℝ)
  have hlam_pos : 0 < lam_r := Real.log_pos hm1_lt
  have hlam_ne : (lam_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  let D : ℝ := Real.log ((m : ℝ) - 1) / lam_r
  have hv_exp : ((m : ℂ) - 1) = Complex.exp ((lam_r : ℂ) * (D : ℂ)) := by
    have h1 : lam_r * D = Real.log ((m : ℝ) - 1) := mul_div_cancel₀ _ hlam_pos.ne'
    rw [show ((m : ℂ) - 1) = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Real.exp_log hm_sub_pos, Complex.ofReal_exp, ← h1, Complex.ofReal_mul]
  rw [show (m : ℂ) ^ ω + 1 - (m : ℂ) = (m : ℂ) ^ ω - ((m : ℂ) - 1) by ring, sub_eq_zero,
    smith_cpow_eq_exp_log (by omega) ω, hv_exp, Complex.exp_eq_exp_iff_exists_int]
  have hdiv : (lam_r : ℂ) * ((2 * Real.pi / lam_r : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
    push_cast; exact mul_div_cancel₀ _ hlam_ne
  refine exists_congr fun k ↦ ⟨fun h ↦ mul_left_cancel₀ hlam_ne ?_, fun h ↦ ?_⟩
  · rw [h]; linear_combination (Complex.I * (k : ℂ)) * hdiv.symm
  · rw [h]; linear_combination (Complex.I * (k : ℂ)) * hdiv

private lemma tendsto_sub_mul_smithCantorZeta {m : ℕ} (hm : 2 < m) {ω : ℂ}
    (hden0 : (m : ℂ) ^ ω + 1 - (m : ℂ) = 0) :
    Tendsto (fun z : ℂ ↦ (z - ω) * smithCantorZeta m z) (𝓝[≠] ω)
      (𝓝 ((1 : ℂ) / ((((m : ℝ) - 1) * Real.log (m : ℝ) : ℝ) : ℂ))) := by
  have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let lam : ℂ := (Real.log (m : ℝ) : ℂ)
  have hlam_ne : lam ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hm1_lt).ne'
  have hv_ne : ((m : ℂ) - 1) ≠ 0 := by
    rw [show ((m : ℂ) - 1) = (((m : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hm_sub_pos.ne'
  have hexp_ω : Complex.exp (lam * ω) = (m : ℂ) - 1 := by
    rw [← smith_cpow_eq_exp_log (by omega) ω]; linear_combination hden0
  let den : ℂ → ℂ := fun z ↦ Complex.exp (lam * z) - ((m : ℂ) - 1)
  have hderiv : HasDerivAt den (lam * ((m : ℂ) - 1)) ω := by
    have hd1 : HasDerivAt (fun z : ℂ ↦ lam * z) lam ω := by
      simpa using (hasDerivAt_id ω).const_mul lam
    have h2 := hd1.cexp.sub_const ((m : ℂ) - 1)
    rw [hexp_ω, mul_comm] at h2; exact h2
  have hslope : Tendsto (fun z : ℂ ↦ (z - ω)⁻¹ * den z) (𝓝[≠] ω) (𝓝 (lam * ((m : ℂ) - 1))) :=
    hderiv.tendsto_slope.congr fun z ↦ by simp [den, hexp_ω, slope_def_field, div_eq_inv_mul]
  have hinv := hslope.inv₀ (mul_ne_zero hlam_ne hv_ne)
  have hinv_eq : (lam * ((m : ℂ) - 1))⁻¹ =
      (1 : ℂ) / ((((m : ℝ) - 1) * Real.log (m : ℝ) : ℝ) : ℂ) := by
    dsimp [lam]; push_cast; ring
  rw [hinv_eq] at hinv; refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ω)
  rw [smithCantorZeta, smith_cpow_eq_exp_log (by omega) z]; dsimp [den, lam]
  rw [show Complex.exp ((Real.log (m : ℝ) : ℂ) * z) + 1 - (m : ℂ) =
      Complex.exp ((Real.log (m : ℝ) : ℂ) * z) - ((m : ℂ) - 1) by ring]
  field_simp [sub_ne_zero.mpr hz]

private lemma meromorphicOrderAt_smithCantorZeta_of_den_eq_zero {m : ℕ} (hm : 2 < m) {ω : ℂ}
    (hden0 : (m : ℂ) ^ ω + 1 - (m : ℂ) = 0) :
    meromorphicOrderAt (smithCantorZeta m) ω = -1 := by
  have hm1_lt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have htend := tendsto_sub_mul_smithCantorZeta hm hden0
  have hge := TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul htend
  have hres := TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_smithCantorZeta hm ω)
    htend
  have hres_ne : TauCeti.Contour.residue (smithCantorZeta m) ω ≠ 0 := by
    rw [hres]; exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_pos hm_sub_pos (Real.log_pos hm1_lt)).ne')
  have hlt0 : meromorphicOrderAt (smithCantorZeta m) ω < 0 := by
    by_contra! hnn; exact hres_ne (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hnn)
  rcases eq_or_ne (meromorphicOrderAt (smithCantorZeta m) ω) ⊤ with htop | hntop
  · rw [htop] at hlt0; exact absurd le_top hlt0.not_ge
  · lift meromorphicOrderAt (smithCantorZeta m) ω to ℤ using hntop with k
    have hk_ge : (-1 : ℤ) ≤ k := by exact_mod_cast hge
    have hk_lt : k < (0 : ℤ) := by exact_mod_cast hlt0
    rw [show k = -1 by omega]; rfl

/-- Exact vertical line of poles of `smithCantorZeta m`, all of which are simple poles (`-1`). -/
theorem poles_smithCantorZeta {m : ℕ} (hm : 2 < m) :
    {ω : ℂ | meromorphicOrderAt (smithCantorZeta m) ω < 0} =
      {ω : ℂ | ∃ k : ℤ, ω = ((Real.log ((m : ℝ) - 1) / Real.log (m : ℝ) : ℝ) : ℂ) +
        Complex.I * (k : ℂ) * ((2 * Real.pi / Real.log (m : ℝ) : ℝ) : ℂ)} ∧
      ∀ ω : ℂ, meromorphicOrderAt (smithCantorZeta m) ω < 0 →
        meromorphicOrderAt (smithCantorZeta m) ω = -1 := by
  have hpole_iff : ∀ ω : ℂ, meromorphicOrderAt (smithCantorZeta m) ω < 0 ↔
      (m : ℂ) ^ ω + 1 - (m : ℂ) = 0 := fun ω ↦
    ⟨fun hlt ↦ by
      by_contra hne0
      exact hlt.not_ge (analyticAt_const.div (analyticAt_smithDen (by omega) ω)
        hne0).meromorphicOrderAt_nonneg,
      fun h0 ↦ by rw [meromorphicOrderAt_smithCantorZeta_of_den_eq_zero hm h0]; decide⟩
  refine ⟨?_, fun ω hlt ↦ meromorphicOrderAt_smithCantorZeta_of_den_eq_zero hm
    ((hpole_iff ω).mp hlt)⟩
  ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hpole_iff ω, smithDen_eq_zero_iff hm ω]

/-- At every pole $\omega$ of `smithCantorZeta m`, the residue equals $\frac{1}{(m - 1)\log m}$. -/
theorem residue_smithCantorZeta_of_pole {m : ℕ} (hm : 2 < m) {ω : ℂ}
    (hω : meromorphicOrderAt (smithCantorZeta m) ω < 0) :
    TauCeti.Contour.residue (smithCantorZeta m) ω =
      (1 : ℂ) / ((((m : ℝ) - 1) * Real.log (m : ℝ) : ℝ) : ℂ) := by
  have hden0 : (m : ℂ) ^ ω + 1 - (m : ℂ) = 0 := by
    by_contra hne0
    exact hω.not_ge (analyticAt_const.div (analyticAt_smithDen (by omega) ω)
      hne0).meromorphicOrderAt_nonneg
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_smithCantorZeta hm ω)
    (tendsto_sub_mul_smithCantorZeta hm hden0)

end SmithCantor

end Papers.arxiv_2012_11535
