module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Zheng, Qian Xiao, "Topological
   $R$-pressure and topological pressure of free semigroup actions", arXiv:2012.15457,
   https://arxiv.org/abs/2012.15457. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Compactness.Compact

/-!
# Free Semigroup Topological Pressure, Two-Sided Shift, and Skew-Product Formula

This module formalizes Section 2 of Yinan Zheng and Qian Xiao, *Topological $R$-pressure and
topological pressure of free semigroup actions* (`arXiv:2012.15457v1`), in Lean with standard
axioms:

1. **Free semigroup $F_m^+$**: `Word m`, concatenation (`Semigroup`), reversal (`Word.reverse`),
   suffix order (`PartialOrder`), `Word.suffixes`, `Word.suffixEquiv`, `wordsOfLength`, and
   `wordEquivFun`.
2. **Free semigroup topological pressure**: `semigroupAct`, `wordDist`, `wordBirkhoffSum`,
   `IsWordSeparated`, `IsWordSpanning`, partition sums in `ℝ≥0∞`, `freeSemigroupPressure` and
   `freeSemigroupSepPressure` in `EReal`, `freeSemigroupPressure_eq_sep`,
   `tendsto_semigroupSpanPressureEps`, `tendsto_semigroupSepPressureEps`, and
   `freeSemigroupPressure_fin_one`.
3. **Two-sided shift $(\Sigma_m, d', \sigma)$, skew product $(F, g)$, and skew-product pressure
   formula**: `ShiftSpace m`, `shiftDist`, `bernoulliShift`, `shiftWindow`, `skewProduct`,
   `skewPotential`, `skewProduct_iterate`, and `topologicalPressure_skewProduct`.

## Main declarations

- `Papers.«arxiv-2012.15457».Word`, `Papers.«arxiv-2012.15457».wordsOfLength`,
  `Papers.«arxiv-2012.15457».semigroupAct`, `Papers.«arxiv-2012.15457».wordDist`,
  `Papers.«arxiv-2012.15457».wordBirkhoffSum`, `Papers.«arxiv-2012.15457».freeSemigroupPressure`,
  `Papers.«arxiv-2012.15457».freeSemigroupPressure_eq_sep`,
  `Papers.«arxiv-2012.15457».freeSemigroupPressure_fin_one`.
- `Papers.«arxiv-2012.15457».ShiftSpace`, `Papers.«arxiv-2012.15457».shiftDist`,
  `Papers.«arxiv-2012.15457».bernoulliShift`, `Papers.«arxiv-2012.15457».shiftWindow`,
  `Papers.«arxiv-2012.15457».skewProduct`, `Papers.«arxiv-2012.15457».skewPotential`,
  `Papers.«arxiv-2012.15457».skewProduct_iterate`,
  `Papers.«arxiv-2012.15457».topologicalPressure_skewProduct`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.15457v1`), Section 2:
Section 2.1 lines 170–224 (`Word`, `freeSemigroupPressure`, Remark 2.1
`freeSemigroupPressure_fin_one`) and Section 2.2 lines 228–260 (`skewProduct`, Theorem 2.1
`topologicalPressure_skewProduct`).
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology UniformSpace
open scoped Uniformity SetRel NNReal

namespace Papers.arxiv_2012_15457

section AuxLemmas

private lemma ereal_coe_add_le_iff (c : ℝ) (x y : EReal) :
    (c : EReal) + x ≤ y ↔ x ≤ ((-c : ℝ) : EReal) + y := by
  induction x with
  | bot => simp
  | top => induction y <;> simp
  | coe a =>
    induction y with
    | bot => simp
    | top => simp
    | coe b =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma exists_abs_le_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image φ.continuous).isBounded
  refine ⟨max M 0, le_max_right _ _, fun x ↦ (?_ : |φ x| ≤ M).trans (le_max_left _ _)⟩
  simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (mem_univ x))

private lemma exists_real_between_lt_coe {a : EReal} {β : ℝ} (h : a < (β : EReal)) :
    ∃ γ : ℝ, a < (γ : EReal) ∧ γ < β := by
  induction a with
  | bot => exact ⟨β - 1, EReal.bot_lt_coe _, by linarith⟩
  | top => exact absurd h not_top_lt
  | coe α =>
    have hα : α < β := EReal.coe_lt_coe_iff.mp h
    exact ⟨(α + β) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩

private lemma ereal_exp_nat_le_of_le {γ β : ℝ} {k n : ℕ} (h : γ * (k : ℝ) ≤ β * (n : ℝ)) :
    EReal.exp ((γ : EReal) * (k : EReal)) ≤ EReal.exp ((β : EReal) * (n : EReal)) := by
  rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe,
    EReal.exp_coe]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

private lemma expGrowthSup_add_one (u : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ u (n + 1)) = expGrowthSup u := by
  apply le_antisymm <;> rw [expGrowthSup_le_iff] <;> intro b hb
  · induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn)]
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_real_between_lt_coe hb
      obtain ⟨N, hN⟩ := exists_nat_ge (γ / (β - γ))
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_le_exp hγ_gt),
        eventually_ge_atTop N] with n hn hnN
      have h1 : γ ≤ (β - γ) * (n : ℝ) := ((div_le_iff₀ (sub_pos.mpr hγ_lt)).mp hN).trans
        ((by gcongr : (N : ℝ) * _ ≤ (n : ℝ) * _).trans_eq (mul_comm _ _))
      exact hn.trans (ereal_exp_nat_le_of_le (by push_cast; linarith))
  · induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn)]
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_real_between_lt_coe hb
      obtain ⟨N, hN⟩ := exists_nat_ge ((-γ) / (β - γ))
      obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_le_exp hγ_gt)
      filter_upwards [eventually_ge_atTop (max (M + 1) (max N 1))] with n hn
      have hnN : N ≤ n := le_trans (le_max_left N 1) (le_of_max_le_right hn)
      have hn1 : 1 ≤ n := le_trans (le_max_right N 1) (le_of_max_le_right hn)
      have hstep : u n ≤ EReal.exp ((γ : EReal) * ((n - 1 : ℕ) : EReal)) := by
        simpa [Nat.sub_add_cancel hn1] using hM (n - 1) (by omega)
      have h1 : -γ ≤ (β - γ) * (n : ℝ) := ((div_le_iff₀ (sub_pos.mpr hγ_lt)).mp hN).trans
        ((by gcongr : (N : ℝ) * _ ≤ (n : ℝ) * _).trans_eq (mul_comm _ _))
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn1
      exact hstep.trans (ereal_exp_nat_le_of_le (by rw [hcast]; linarith))

private lemma expGrowthSup_nat_pow_mul {m : ℕ} [NeZero m] (v : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ (m : ℝ≥0∞) ^ n * v n) = (Real.log m : EReal) + expGrowthSup v := by
  have hlog : ENNReal.log (m : ℝ≥0∞) = (Real.log m : EReal) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (NeZero.pos m))]
  let u : ℕ → ℝ≥0∞ := fun n ↦ (m : ℝ≥0∞) ^ n
  have hu_sup : expGrowthSup u = (Real.log m : EReal) := expGrowthSup_pow.trans hlog
  have hu_inf : expGrowthInf u = (Real.log m : EReal) := expGrowthInf_pow.trans hlog
  change expGrowthSup (u * v) = (Real.log m : EReal) + expGrowthSup v
  exact le_antisymm ((expGrowthSup_mul_le (.inl (hu_sup ▸ EReal.coe_ne_bot _))
    (.inl (hu_sup ▸ EReal.coe_ne_top _))).trans_eq (by rw [hu_sup]))
    (hu_inf ▸ le_expGrowthSup_mul')

private lemma tendsto_nhdsGT_zero_biSup_of_antitone {g : ℝ → EReal} (hg : Antitone g) :
    Tendsto g (𝓝[>] 0) (𝓝 (⨆ ε > (0 : ℝ), g ε)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε₀, hb'⟩ := lt_iSup_iff.mp hb; obtain ⟨hε₀, hbε₀⟩ := lt_iSup_iff.mp hb'
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hbε₀.trans_le (hg hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ g r) ε hε).trans_lt hb

private lemma finset_sum_iSup_le {α : Type*} (I : Finset α) {ι : α → Type*}
    [∀ a, Nonempty (ι a)] (g : (a : α) → ι a → ℝ≥0∞) :
    (∑ a ∈ I, ⨆ b : ι a, g a b) ≤ ⨆ c : (∀ a, ι a), ∑ a ∈ I, g a (c a) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a₀ s ha₀ ih =>
    rw [Finset.sum_insert ha₀]; refine (add_le_add_right ih _).trans ?_; rw [ENNReal.iSup_add]
    refine iSup_le fun b ↦ (ENNReal.add_iSup _).le.trans (iSup_le fun c ↦ ?_)
    have hsum : g a₀ b + ∑ a ∈ s, g a (c a) =
        ∑ a ∈ insert a₀ s, g a (Function.update c a₀ b a) := by
      rw [Finset.sum_insert ha₀, Function.update_self]
      exact congrArg (g a₀ b + ·) (Finset.sum_congr rfl fun a has ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem has ha₀)])
    exact hsum ▸ le_iSup (fun c' : (∀ a, ι a) ↦ ∑ a ∈ insert a₀ s, g a (c' a))
      (Function.update c a₀ b)

private lemma finset_sum_eq_tsum_set {X : Type*} {g : X → ℝ≥0∞} (E : Finset X) {S : Set X}
    (hES : (E : Set X) = S) : ∑ x ∈ E, g x = ∑' x : S, g x.1 := by
  subst hES; rw [tsum_fintype]
  exact (Finset.sum_bij (fun (x : (E : Set X)) _ ↦ x.1) (fun x _ ↦ x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private def closedDistRel {X : Type*} [PseudoMetricSpace X] (ε : ℝ) : SetRel X X :=
  {p : X × X | dist p.1 p.2 ≤ ε}

private lemma closedDistRel_mem_uniformity {X : Type*} [PseudoMetricSpace X] {ε : ℝ}
    (hε : 0 < ε) : closedDistRel (X := X) ε ∈ 𝓤 X :=
  Filter.mem_of_superset (Metric.dist_mem_uniformity hε)
    fun p (hp : dist p.1 p.2 < ε) ↦ show dist p.1 p.2 ≤ ε from le_of_lt hp

private lemma exists_lt_dist_of_isDynNetIn_closedDistRel {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} {s : Finset X}
    (hs : Dynamics.IsDynNetIn T Set.univ (closedDistRel ε) n (s : Set X))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ k < n, ε < dist (T^[k] x) (T^[k] y) := by
  by_contra hnot; push Not at hnot
  have hself : x ∈ (Dynamics.dynEntourage T (closedDistRel ε) n).inv.ball x :=
    Dynamics.mem_dynEntourage.mpr fun _ _ ↦ by simp [closedDistRel, hε]
  have hyx : x ∈ (Dynamics.dynEntourage T (closedDistRel ε) n).inv.ball y :=
    Dynamics.mem_dynEntourage.mpr fun k hk ↦ by
      change dist (T^[k] y) (T^[k] x) ≤ ε; rw [dist_comm]; exact hnot k hk
  exact hxy (PairwiseDisjoint.elim_set hs.2 hx hy x hself hyx)

private lemma isDynNetIn_closedDistRel_of_sep {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {ε : ℝ} {n : ℕ} {s : Finset X}
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ k < n, ε < dist (T^[k] x) (T^[k] y)) :
    Dynamics.IsDynNetIn T Set.univ (closedDistRel (ε / 2)) n (s : Set X) := by
  refine ⟨subset_univ _, fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  obtain ⟨k, hk, hdist⟩ := hsep x hx y hy hxy
  have h1 : dist (T^[k] x) (T^[k] z) ≤ ε / 2 := Dynamics.mem_dynEntourage.mp hzx k hk
  have h2 : dist (T^[k] y) (T^[k] z) ≤ ε / 2 := Dynamics.mem_dynEntourage.mp hzy k hk
  have htri := dist_triangle (T^[k] x) (T^[k] z) (T^[k] y)
  rw [dist_comm (T^[k] z) (T^[k] y)] at htri; linarith

end AuxLemmas

/-! ### Part 1: Free semigroup $F_m^+$ of nonempty finite words -/

section Words

/-- Nonempty finite word over `Fin m`, forming the free semigroup $F_m^+$ on `m` generators. -/
@[ext]
structure Word (m : ℕ) where
  /-- Underlying nonempty list of symbols in `Fin m`. -/
  toList : List (Fin m)
  /-- Every word in the free semigroup has at least one symbol. -/
  ne_nil : toList ≠ []
  deriving DecidableEq

namespace Word

variable {m : ℕ}

/-- The length `|w|` of a word `w : Word m`. -/
def length (w : Word m) : ℕ := w.toList.length

@[simp, grind =] theorem length_mk (l : List (Fin m)) (hl : l ≠ []) :
    (⟨l, hl⟩ : Word m).length = l.length := rfl
/-- Every word in `Word m` has positive length `1 ≤ w.length`. -/
theorem length_pos (w : Word m) : 1 ≤ w.length :=
  Nat.one_le_iff_ne_zero.mpr (List.length_eq_zero_iff.not.mpr w.ne_nil)
/-- Single-symbol word `[a]` in `Word m`. -/
def singleton (a : Fin m) : Word m := ⟨[a], by simp⟩
@[simp, grind =] theorem toList_singleton (a : Fin m) : (singleton a).toList = [a] := rfl
@[simp, grind =] theorem length_singleton (a : Fin m) : (singleton a).length = 1 := rfl
/-- Reversal $\overline{w}$ of a word `w : Word m`. -/
def reverse (w : Word m) : Word m := ⟨w.toList.reverse, by simpa using w.ne_nil⟩
@[simp, grind =] theorem toList_reverse (w : Word m) : w.reverse.toList = w.toList.reverse := rfl
@[simp, grind =] theorem length_reverse (w : Word m) :
    w.reverse.length = w.length := by simp [length]
@[simp, grind =] theorem reverse_reverse (w : Word m) : w.reverse.reverse = w := Word.ext (by simp)
@[simp, grind =] theorem reverse_singleton (a : Fin m) :
    (singleton a).reverse = singleton a := Word.ext (by simp)

/-- Concatenation of words obtained by writing `w'` to the right of `w`. -/
instance instMul : Mul (Word m) where
  mul w w' := ⟨w.toList ++ w'.toList, by simp [w.ne_nil]⟩
@[simp, grind =] theorem toList_mul (w w' : Word m) : (w * w').toList = w.toList ++ w'.toList := rfl
@[simp, grind =] theorem length_mul (w w' : Word m) :
    (w * w').length = w.length + w'.length := by simp [length]
@[simp, grind =] theorem reverse_mul (w w' : Word m) :
    (w * w').reverse = w'.reverse * w.reverse := Word.ext (by simp)
/-- `Word m` is a semigroup under word concatenation. -/
instance instSemigroup : Semigroup (Word m) where
  mul_assoc _ _ _ := Word.ext (by simp [List.append_assoc])
/-- `Word m` is nonempty whenever `m` is nonzero. -/
instance instNonempty [NeZero m] : Nonempty (Word m) := ⟨singleton 0⟩

/-- Suffix relation on `Word m`: `w ≤ w'` holds iff `w.toList` is a suffix of `w'.toList`. -/
instance instLE : LE (Word m) where
  le w w' := ∃ p : List (Fin m), w'.toList = p ++ w.toList
@[simp, grind =] theorem le_iff_exists_append {w w' : Word m} :
    w ≤ w' ↔ ∃ p : List (Fin m), w'.toList = p ++ w.toList := Iff.rfl
theorem le_iff_isSuffix {w w' : Word m} : w ≤ w' ↔ w.toList <:+ w'.toList :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩
/-- Decidability of the suffix partial order on `Word m`. -/
instance instDecidableRelLE : DecidableRel ((· ≤ ·) : Word m → Word m → Prop) :=
  fun w w' ↦ decidable_of_iff (w.toList <:+ w'.toList) le_iff_isSuffix.symm
/-- Suffix partial order on `Word m`. -/
instance instPartialOrder : PartialOrder (Word m) where
  le_refl _ := ⟨[], rfl⟩
  le_trans _ _ _ := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ ⟨p₂ ++ p₁, by rw [hp₂, hp₁, List.append_assoc]⟩
  le_antisymm _ _ := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ by
    have h1 := congrArg List.length hp₁; have h2 := congrArg List.length hp₂
    simp only [List.length_append] at h1 h2
    have hp₁_nil : p₁ = [] := List.length_eq_zero_iff.mp (by omega)
    exact Word.ext (by rw [hp₁, hp₁_nil, List.nil_append])

/-- A word `w` satisfies `w ≤ w'` iff `w = w'` or `w' = u * w` for some `u : Word m`. -/
theorem le_iff_eq_or_exists_mul {w w' : Word m} :
    w ≤ w' ↔ w = w' ∨ ∃ u : Word m, w' = u * w := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, ?_⟩
  · rcases eq_or_ne p [] with rfl | hp_ne
    · exact .inl (Word.ext (by simpa using hp.symm))
    · exact .inr ⟨⟨p, hp_ne⟩, Word.ext hp⟩
  · rintro (rfl | ⟨u, rfl⟩)
    · exact le_rfl
    · exact ⟨u.toList, rfl⟩

theorem length_le_of_le {w w' : Word m} (h : w ≤ w') : w.length ≤ w'.length := by
  obtain ⟨p, hp⟩ := h; have hlen := congrArg List.length hp
  simp only [List.length_append] at hlen; change w.toList.length ≤ w'.toList.length; omega

/-- The `k`-th suffix of `w : Word m` (`k : Fin w.length`), of length `(k : ℕ) + 1`. -/
def suffixAt (w : Word m) (k : Fin w.length) : Word m :=
  ⟨w.toList.drop (w.length - ((k : ℕ) + 1)), by
    intro h; have hlen := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at hlen
    have hk : (k : ℕ) < w.toList.length := k.isLt
    change w.toList.length - (w.toList.length - ((k : ℕ) + 1)) = 0 at hlen; omega⟩
@[simp, grind =] theorem toList_suffixAt (w : Word m) (k : Fin w.length) :
    (w.suffixAt k).toList = w.toList.drop (w.length - ((k : ℕ) + 1)) := rfl
@[simp, grind =] theorem length_suffixAt (w : Word m) (k : Fin w.length) :
    (w.suffixAt k).length = (k : ℕ) + 1 := by
  simp only [length, toList_suffixAt, List.length_drop]
  have hk : (k : ℕ) < w.toList.length := k.isLt; omega
theorem suffixAt_le (w : Word m) (k : Fin w.length) : w.suffixAt k ≤ w :=
  ⟨w.toList.take (w.length - ((k : ℕ) + 1)), (List.take_append_drop _ w.toList).symm⟩
theorem suffixAt_injective (w : Word m) : Function.Injective w.suffixAt := fun _ _ h ↦ by
  have hlen := congrArg length h; simp only [length_suffixAt] at hlen; exact Fin.ext (by omega)

/-- Bijection between `Fin w.length` and `{w' : Word m // w' ≤ w}` via `suffixAt`. -/
def suffixEquiv (w : Word m) : Fin w.length ≃ {w' : Word m // w' ≤ w} where
  toFun k := ⟨w.suffixAt k, w.suffixAt_le k⟩
  invFun s := ⟨s.1.length - 1, by have := s.1.length_pos; have := length_le_of_le s.2; omega⟩
  left_inv k := by ext; simp
  right_inv := fun ⟨w', ⟨p, hp⟩⟩ ↦ by
    ext1; apply Word.ext
    simp only [toList_suffixAt, Nat.sub_add_cancel w'.length_pos]
    have hplen : w.length - w'.length = p.length := by
      have hlen := congrArg List.length hp; simp only [List.length_append] at hlen
      change w.toList.length - w'.toList.length = p.length; omega
    rw [hplen, hp, List.drop_left]

/-- Canonical `Finset` of all suffixes `{w' : Word m | w' ≤ w}` of `w`. -/
def suffixes (w : Word m) : Finset (Word m) :=
  Finset.univ.map ⟨w.suffixAt, w.suffixAt_injective⟩
@[simp, grind =] theorem mem_suffixes_iff {w w' : Word m} : w' ∈ w.suffixes ↔ w' ≤ w := by
  simp only [suffixes, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ w.suffixAt_le k, fun h ↦
    ⟨w.suffixEquiv.symm ⟨w', h⟩, congrArg Subtype.val (w.suffixEquiv.apply_symm_apply ⟨w', h⟩)⟩⟩
@[simp, grind =] theorem card_suffixes (w : Word m) :
    w.suffixes.card = w.length := by simp [suffixes]
theorem suffixes_nonempty (w : Word m) : w.suffixes.Nonempty := ⟨w, mem_suffixes_iff.mpr le_rfl⟩

end Word

/-- Equivalence between words of length `n` (`1 ≤ n`) in `Word m` and `Fin n → Fin m`. -/
def wordEquivFun (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {w : Word m // w.length = n} ≃ (Fin n → Fin m) where
  toFun w i := w.1.toList[i.val]'(by have := w.2; change i.val < w.1.length; omega)
  invFun g := ⟨⟨List.ofFn g, by
    intro h; have := congrArg List.length h; simp at this; omega⟩, by simp [Word.length]⟩
  left_inv := fun ⟨w, hw⟩ ↦ by
    ext1; apply Word.ext
    refine List.ext_getElem ?_ fun _ _ _ ↦ by simp
    simpa [Word.length] using hw.symm
  right_inv _ := funext fun _ ↦ by simp

/-- Canonical `Finset` of all words in `Word m` of length `n` (empty when `n = 0`). -/
def wordsOfLength (m n : ℕ) : Finset (Word m) :=
  if hn : 1 ≤ n then
    Finset.univ.map ⟨fun g : Fin n → Fin m ↦ ((wordEquivFun m hn).symm g).1,
      fun _ _ h ↦ (wordEquivFun m hn).symm.injective (Subtype.ext h)⟩
  else ∅
@[simp, grind =] theorem mem_wordsOfLength {m n : ℕ} {w : Word m} :
    w ∈ wordsOfLength m n ↔ w.length = n := by
  unfold wordsOfLength; split_ifs with hn
  · simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ ((wordEquivFun m hn).symm g).2, fun hw ↦
      ⟨wordEquivFun m hn ⟨w, hw⟩,
        congrArg Subtype.val ((wordEquivFun m hn).symm_apply_apply ⟨w, hw⟩)⟩⟩
  · simp only [Finset.notMem_empty, false_iff]; have := w.length_pos; omega
/-- Membership characterization for `wordsOfLength m n` when `1 ≤ n`. -/
theorem mem_wordsOfLength_iff {m n : ℕ} (_hn : 1 ≤ n) {w : Word m} :
    w ∈ wordsOfLength m n ↔ w.length = n := mem_wordsOfLength
/-- For `1 ≤ n`, there are `m ^ n` words of length `n` in `Word m`. -/
theorem card_wordsOfLength (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (wordsOfLength m n).card = m ^ n := by simp [wordsOfLength, hn]

end Words

/-! ### Part 2: Free semigroup action, dynamical metric $d_w$, Birkhoff sum $S_w \varphi$, and
topological pressure -/

section SemigroupActAndBirkhoff

variable {m : ℕ} {X : Type*}

/-- Left action of `Word m` on `X` generated by `f : Fin m → X → X`. -/
def semigroupAct (f : Fin m → X → X) (w : Word m) (x : X) : X := w.toList.foldr f x
@[simp, grind =] theorem semigroupAct_singleton (f : Fin m → X → X) (a : Fin m) :
    semigroupAct f (Word.singleton a) = f a := rfl
@[simp, grind =] theorem semigroupAct_mul (f : Fin m → X → X) (w w' : Word m) :
    semigroupAct f (w * w') = semigroupAct f w ∘ semigroupAct f w' := by
  funext x; simp [semigroupAct, List.foldr_append]
theorem semigroupAct_mul_apply (f : Fin m → X → X) (w w' : Word m) (x : X) :
    semigroupAct f (w * w') x = semigroupAct f w (semigroupAct f w' x) := by
  simp [semigroupAct, List.foldr_append]

/-- Continuity of `semigroupAct f w` when every generator `f i` is continuous. -/
theorem continuous_semigroupAct [TopologicalSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (w : Word m) : Continuous (semigroupAct f w) := by
  unfold semigroupAct
  induction w.toList with
  | nil => exact continuous_id
  | cons a _ ih => exact (hf a).comp ih

/-- Word Birkhoff sum $(S_w \varphi)(x) = \sum_{w' \le w} \varphi(f_{w'}(x))$. -/
def wordBirkhoffSum (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (x : X) : ℝ :=
  ∑ w' ∈ w.suffixes, φ (semigroupAct f w' x)
theorem wordBirkhoffSum_eq_sum_suffixAt (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (x : X) :
    wordBirkhoffSum f φ w x = ∑ k : Fin w.length, φ (semigroupAct f (w.suffixAt k) x) := by
  simp [wordBirkhoffSum, Word.suffixes]

end SemigroupActAndBirkhoff

section FreeSemigroupPressure

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X]

/-- Dynamical metric $d_w(x, y) = \max_{w' \le w} d(f_{w'}(x), f_{w'}(y))$ for `w : Word m`. -/
def wordDist (f : Fin m → X → X) (w : Word m) (x y : X) : ℝ :=
  w.suffixes.sup' w.suffixes_nonempty (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' y))
@[simp, grind =] theorem wordDist_le_iff {f : Fin m → X → X} {w : Word m} {x y : X} {ε : ℝ} :
    wordDist f w x y ≤ ε ↔ ∀ w' ≤ w, dist (semigroupAct f w' x) (semigroupAct f w' y) ≤ ε := by
  simp [wordDist, Finset.sup'_le_iff]
theorem lt_wordDist_iff {f : Fin m → X → X} {w : Word m} {x y : X} {ε : ℝ} :
    ε < wordDist f w x y ↔ ∃ w' ≤ w, ε < dist (semigroupAct f w' x) (semigroupAct f w' y) := by
  simp [wordDist, Finset.lt_sup'_iff]
theorem dist_semigroupAct_le_wordDist (f : Fin m → X → X) {w' w : Word m} (h : w' ≤ w) (x y : X) :
    dist (semigroupAct f w' x) (semigroupAct f w' y) ≤ wordDist f w x y :=
  Finset.le_sup' (f := fun u ↦ dist (semigroupAct f u x) (semigroupAct f u y))
    (Word.mem_suffixes_iff.mpr h)
@[simp] theorem wordDist_self (f : Fin m → X → X) (w : Word m) (x : X) : wordDist f w x x = 0 :=
  le_antisymm (wordDist_le_iff.mpr fun _ _ ↦ by simp)
    ((dist_self (semigroupAct f w x)).symm.trans_le
      (dist_semigroupAct_le_wordDist f le_rfl x x))
theorem wordDist_nonneg (f : Fin m → X → X) (w : Word m) (x y : X) : 0 ≤ wordDist f w x y :=
  dist_nonneg.trans (dist_semigroupAct_le_wordDist f le_rfl x y)
theorem wordDist_comm (f : Fin m → X → X) (w : Word m) (x y : X) :
    wordDist f w x y = wordDist f w y x := by
  simp only [wordDist]; congr 1 with _; exact dist_comm _ _
theorem wordDist_triangle (f : Fin m → X → X) (w : Word m) (x y z : X) :
    wordDist f w x z ≤ wordDist f w x y + wordDist f w y z :=
  wordDist_le_iff.mpr fun w' hw' ↦
    (dist_triangle (semigroupAct f w' x) (semigroupAct f w' y) (semigroupAct f w' z)).trans
      (add_le_add (dist_semigroupAct_le_wordDist f hw' x y)
        (dist_semigroupAct_le_wordDist f hw' y z))
/-- Monotonicity of $d_w$ along the suffix order: `w₁ ≤ w₂` implies `d_{w₁} ≤ d_{w₂}`. -/
theorem wordDist_mono (f : Fin m → X → X) {w₁ w₂ : Word m} (h : w₁ ≤ w₂) (x y : X) :
    wordDist f w₁ x y ≤ wordDist f w₂ x y :=
  wordDist_le_iff.mpr fun _ hw' ↦ dist_semigroupAct_le_wordDist f (hw'.trans h) x y

/-- Joint continuity of `wordDist f w` when all generators `f i` are continuous. -/
theorem continuous_wordDist {f : Fin m → X → X} (hf : ∀ i, Continuous (f i)) (w : Word m) :
    Continuous (fun p : X × X ↦ wordDist f w p.1 p.2) := by
  have heq : (fun p : X × X ↦ wordDist f w p.1 p.2) =
      w.suffixes.sup' w.suffixes_nonempty
        (fun w' (p : X × X) ↦ dist (semigroupAct f w' p.1) (semigroupAct f w' p.2)) :=
    funext fun p ↦ (Finset.sup'_apply w.suffixes_nonempty
      (fun w' (q : X × X) ↦ dist (semigroupAct f w' q.1) (semigroupAct f w' q.2)) p).symm
  rw [heq]
  exact Continuous.finset_sup' w.suffixes_nonempty fun w' _ ↦
    ((continuous_semigroupAct hf w').comp continuous_fst).dist
      ((continuous_semigroupAct hf w').comp continuous_snd)

/-- `(w, ε)`-separated subset predicate for `f`. -/
def IsWordSeparated (f : Fin m → X → X) (w : Word m) (ε : ℝ) (E : Set X) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ε < wordDist f w x y
@[simp, grind =] theorem isWordSeparated_iff {f : Fin m → X → X} {w : Word m} {ε : ℝ} {E : Set X} :
    IsWordSeparated f w ε E ↔ ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ε < wordDist f w x y := Iff.rfl
theorem isWordSeparated_empty (f : Fin m → X → X) (w : Word m) (ε : ℝ) :
    IsWordSeparated f w ε ∅ := by simp [IsWordSeparated]
theorem IsWordSeparated.anti_eps {f : Fin m → X → X} {w : Word m} {ε₁ ε₂ : ℝ} {E : Set X}
    (hε : ε₁ ≤ ε₂) (hE : IsWordSeparated f w ε₂ E) : IsWordSeparated f w ε₁ E :=
  fun x hx y hy hxy ↦ hε.trans_lt (hE x hx y hy hxy)
/-- `(w, ε)`-spanning subset predicate for `f`. -/
def IsWordSpanning (f : Fin m → X → X) (w : Word m) (ε : ℝ) (F : Set X) : Prop :=
  ∀ x : X, ∃ y ∈ F, wordDist f w x y ≤ ε
@[simp, grind =] theorem isWordSpanning_iff {f : Fin m → X → X} {w : Word m} {ε : ℝ} {F : Set X} :
    IsWordSpanning f w ε F ↔ ∀ x : X, ∃ y ∈ F, wordDist f w x y ≤ ε := Iff.rfl
theorem IsWordSpanning.mono_eps {f : Fin m → X → X} {w : Word m} {ε₁ ε₂ : ℝ} {F : Set X}
    (hε : ε₁ ≤ ε₂) (hF : IsWordSpanning f w ε₁ F) : IsWordSpanning f w ε₂ F :=
  fun x ↦ let ⟨y, hy, hd⟩ := hF x; ⟨y, hy, hd.trans hε⟩

/-- Word separated partition sum $Q_w^s(f_0, \ldots, f_{m-1}, \varphi, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def wordSepPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨆ (E : Finset X) (_ : IsWordSeparated f w ε (E : Set X)),
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
theorem le_wordSepPartitionSum {f : Fin m → X → X} {φ : X → ℝ} {w : Word m} {ε : ℝ} {E : Finset X}
    (hE : IsWordSeparated f w ε (E : Set X)) :
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) ≤ wordSepPartitionSum f φ w ε :=
  le_iSup₂ (f := fun (E : Finset X) (_ : IsWordSeparated f w ε (E : Set X)) ↦
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) E hE
/-- Averaged separated partition sum $Q_n^s = m^{-n} \sum_{|w| = n} Q_w^s$. -/
noncomputable def semigroupSepPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε : ℝ) :
    ℝ≥0∞ :=
  ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordSepPartitionSum f φ w ε
/-- Word spanning partition sum $Q_w(f_0, \ldots, f_{m-1}, \varphi, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def wordSpanPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε : ℝ) :
    ℝ≥0∞ :=
  ⨅ (F : Finset X) (_ : IsWordSpanning f w ε (F : Set X)),
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
theorem wordSpanPartitionSum_le {f : Fin m → X → X} {φ : X → ℝ} {w : Word m} {ε : ℝ} {F : Finset X}
    (hF : IsWordSpanning f w ε (F : Set X)) :
    wordSpanPartitionSum f φ w ε ≤ ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) :=
  iInf₂_le (f := fun (F : Finset X) (_ : IsWordSpanning f w ε (F : Set X)) ↦
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) F hF
/-- Averaged spanning partition sum $Q_n = m^{-n} \sum_{|w| = n} Q_w$. -/
noncomputable def semigroupSpanPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε : ℝ) :
    ℝ≥0∞ :=
  ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordSpanPartitionSum f φ w ε
/-- Scale-`ε` spanning topological pressure of a free semigroup action in `EReal`. -/
noncomputable def semigroupSpanPressureEps (f : Fin m → X → X) (φ : X → ℝ) (ε : ℝ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ semigroupSpanPartitionSum f φ n ε)
/-- Scale-`ε` separated topological pressure of a free semigroup action in `EReal`. -/
noncomputable def semigroupSepPressureEps (f : Fin m → X → X) (φ : X → ℝ) (ε : ℝ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ semigroupSepPartitionSum f φ n ε)
/-- Topological pressure $P(f_0, \ldots, f_{m-1}, \varphi)$ via spanning partition sums. -/
noncomputable def freeSemigroupPressure (f : Fin m → X → X) (φ : X → ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), semigroupSpanPressureEps f φ ε
/-- Topological pressure of a free semigroup action via separated partition sums. -/
noncomputable def freeSemigroupSepPressure (f : Fin m → X → X) (φ : X → ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), semigroupSepPressureEps f φ ε
theorem freeSemigroupPressure_def (f : Fin m → X → X) (φ : X → ℝ) :
    freeSemigroupPressure f φ = ⨆ ε > (0 : ℝ), semigroupSpanPressureEps f φ ε := rfl
theorem freeSemigroupSepPressure_def (f : Fin m → X → X) (φ : X → ℝ) :
    freeSemigroupSepPressure f φ = ⨆ ε > (0 : ℝ), semigroupSepPressureEps f φ ε := rfl
theorem wordSepPartitionSum_antitone (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) :
    Antitone (wordSepPartitionSum f φ w) := fun _ _ hε ↦ biSup_mono fun _ hE ↦ hE.anti_eps hε
theorem wordSpanPartitionSum_antitone (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) :
    Antitone (wordSpanPartitionSum f φ w) := fun _ _ hε ↦ biInf_mono fun _ hF ↦ hF.mono_eps hε
theorem semigroupSepPressureEps_antitone (f : Fin m → X → X) (φ : X → ℝ) :
    Antitone (semigroupSepPressureEps f φ) := fun _ _ hε ↦ expGrowthSup_monotone fun _ ↦
  mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ wordSepPartitionSum_antitone f φ w hε) _
theorem semigroupSpanPressureEps_antitone (f : Fin m → X → X) (φ : X → ℝ) :
    Antitone (semigroupSpanPressureEps f φ) := fun _ _ hε ↦ expGrowthSup_monotone fun _ ↦
  mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ wordSpanPartitionSum_antitone f φ w hε) _
/-- Convergence of `semigroupSpanPressureEps f φ ε` to `freeSemigroupPressure f φ` as `ε → 0⁺`. -/
theorem tendsto_semigroupSpanPressureEps (f : Fin m → X → X) (φ : X → ℝ) :
    Tendsto (fun ε ↦ semigroupSpanPressureEps f φ ε) (𝓝[>] 0) (𝓝 (freeSemigroupPressure f φ)) :=
  tendsto_nhdsGT_zero_biSup_of_antitone (semigroupSpanPressureEps_antitone f φ)

/-- Oscillation-controlled upper bound of `wordSepPartitionSum` at scale `2 * ε`. -/
theorem wordSepPartitionSum_two_mul_le (f : Fin m → X → X) {φ : X → ℝ} (w : Word m) {ε δ : ℝ}
    (hosc : ∀ x y : X, dist x y ≤ ε → φ x - φ y ≤ δ) :
    wordSepPartitionSum f φ w (2 * ε) ≤
      ENNReal.ofReal (Real.exp ((w.length : ℝ) * δ)) * wordSpanPartitionSum f φ w ε := by
  classical
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((w.length : ℝ) * δ))
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((w.length : ℝ) * δ)))
  have hcd : c * d = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  suffices hd : d * wordSepPartitionSum f φ w (2 * ε) ≤ wordSpanPartitionSum f φ w ε by
    calc wordSepPartitionSum f φ w (2 * ε) = c * (d * wordSepPartitionSum f φ w (2 * ε)) := by
            rw [← mul_assoc, hcd, one_mul]
      _ ≤ c * wordSpanPartitionSum f φ w ε := by gcongr
  refine le_iInf₂ fun F hF ↦ ?_
  suffices hst : wordSepPartitionSum f φ w (2 * ε) ≤
      c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) by
    calc d * wordSepPartitionSum f φ w (2 * ε)
        ≤ d * (c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y))) := by gcongr
      _ = ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
          rw [← mul_assoc, mul_comm d c, hcd, one_mul]
  refine iSup₂_le fun E hE ↦ ?_
  choose g hg_mem hg_dist using fun x : X ↦ hF x
  have hinj : Set.InjOn g (E : Set X) := fun x hx y hy hgxy ↦ by_contra fun hxy ↦ by
    have hgt := hE x hx y hy hxy
    have htri := wordDist_triangle f w x (g x) y
    have hgy : wordDist f w (g x) y ≤ ε := by rw [hgxy, wordDist_comm]; exact hg_dist y
    linarith [hg_dist x]
  calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
      ≤ c * ∑ y ∈ E.image g, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
        rw [Finset.mul_sum, Finset.sum_image fun x hx y hy h ↦ hinj hx hy h]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hb : wordBirkhoffSum f φ w x ≤ wordBirkhoffSum f φ w (g x) + (w.length : ℝ) * δ := by
          calc wordBirkhoffSum f φ w x
              ≤ ∑ w' ∈ w.suffixes, (φ (semigroupAct f w' (g x)) + δ) :=
                Finset.sum_le_sum fun w' hw' ↦ by
                  linarith [hosc _ _ (wordDist_le_iff.mp (hg_dist x) w'
                    (Word.mem_suffixes_iff.mp hw'))]
            _ = wordBirkhoffSum f φ w (g x) + (w.length : ℝ) * δ := by
                simp [wordBirkhoffSum, Finset.sum_add_distrib]
        linarith
    _ ≤ c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) :=
        mul_le_mul_right (Finset.sum_le_sum_of_subset fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩; exact hg_mem x) c

section Compact

variable [CompactSpace X]

/-- Existence of a finite `(w, ε)`-spanning subset of a compact space for `0 < ε`. -/
theorem exists_finset_isWordSpanning {f : Fin m → X → X} (hf : ∀ i, Continuous (f i)) (w : Word m)
    {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset X, IsWordSpanning f w ε (F : Set X) := by
  let U : X → Set X := fun y ↦ {x : X | wordDist f w x y < ε}
  have hopen : ∀ y : X, IsOpen (U y) := fun _ ↦
    isOpen_lt ((continuous_wordDist hf w).comp (continuous_id.prodMk continuous_const))
      continuous_const
  obtain ⟨F, _, hcov⟩ := isCompact_univ.elim_nhds_subcover U fun y _ ↦
    (hopen y).mem_nhds (by simp [U, hε])
  exact ⟨F, fun x ↦ let ⟨y, hyF, hxU⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    ⟨y, hyF, le_of_lt hxU⟩⟩

/-- Finiteness of `wordSpanPartitionSum` on a compact space with continuous generators. -/
theorem wordSpanPartitionSum_lt_top {f : Fin m → X → X} (hf : ∀ i, Continuous (f i)) (φ : X → ℝ)
    (w : Word m) {ε : ℝ} (hε : 0 < ε) : wordSpanPartitionSum f φ w ε < ⊤ := by
  obtain ⟨F, hF⟩ := exists_finset_isWordSpanning hf w hε
  exact (wordSpanPartitionSum_le hF).trans_lt
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)

private lemma exists_inj_of_isWordSeparated (f : Fin m → X → X) (w : Word m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℕ) (Φ : X → Fin B), ∀ E : Set X, IsWordSeparated f w ε E → Set.InjOn Φ E := by
  classical
  obtain ⟨s₀, _, hcov⟩ := isCompact_univ.elim_nhds_subcover (fun z : X ↦ Metric.ball z (ε / 2))
    fun z _ ↦ Metric.ball_mem_nhds z (half_pos hε)
  have hmem : ∀ u : X, ∃ z : s₀, u ∈ Metric.ball z.1 (ε / 2) := fun u ↦ by
    obtain ⟨z, hz, hu⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ u)); exact ⟨⟨z, hz⟩, hu⟩
  choose code hcode using hmem
  let Ψ : X → (w.suffixes → s₀) := fun x w' ↦ code (semigroupAct f w'.1 x)
  let eqv := Fintype.equivFin (w.suffixes → s₀)
  refine ⟨Fintype.card (w.suffixes → s₀), eqv ∘ Ψ,
    fun E hE x hx y hy hxy_eq ↦ by_contra fun hxy ↦ ?_⟩
  obtain ⟨w', hw', hdist⟩ := lt_wordDist_iff.mp (hE x hx y hy hxy)
  have hw'_mem : w' ∈ w.suffixes := Word.mem_suffixes_iff.mpr hw'
  have hceq : Ψ x ⟨w', hw'_mem⟩ = Ψ y ⟨w', hw'_mem⟩ := congrFun (eqv.injective hxy_eq) ⟨w', hw'_mem⟩
  have hx_ball := Metric.mem_ball.mp (hcode (semigroupAct f w' x))
  have hy_ball : dist (semigroupAct f w' y) (Ψ x ⟨w', hw'_mem⟩).1 < ε / 2 := by
    rw [hceq]; exact Metric.mem_ball.mp (hcode (semigroupAct f w' y))
  have htri := dist_triangle (semigroupAct f w' x) (Ψ x ⟨w', hw'_mem⟩).1 (semigroupAct f w' y)
  rw [dist_comm (Ψ x ⟨w', hw'_mem⟩).1 (semigroupAct f w' y)] at htri; linarith

/-- Every `(w, ε)`-separated set in a compact space with `0 < ε` is finite. -/
theorem IsWordSeparated.finite {f : Fin m → X → X} {w : Word m} {ε : ℝ} (hε : 0 < ε) {E : Set X}
    (hE : IsWordSeparated f w ε E) : E.Finite :=
  let ⟨_, Φ, hΦ⟩ := exists_inj_of_isWordSeparated f w hε
  Set.Finite.of_finite_image (Set.toFinite (Φ '' E)) (hΦ E hE)

/-- Equivalence of `wordSepPartitionSum` with arbitrary `(w, ε)`-separated sets for `0 < ε`. -/
theorem wordSepPartitionSum_eq_iSup_set (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) {ε : ℝ}
    (hε : 0 < ε) :
    wordSepPartitionSum f φ w ε =
      ⨆ (E : Set X) (_ : IsWordSeparated f w ε E),
        ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) := by
  classical
  refine le_antisymm (iSup₂_le fun E hE ↦ ?_) (iSup₂_le fun E hE ↦ ?_)
  · rw [finset_sum_eq_tsum_set E rfl]
    exact le_iSup₂ (f := fun (S : Set X) (_ : IsWordSeparated f w ε S) ↦
      ∑' x : S, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) (E : Set X) hE
  · have hfin := hE.finite hε
    rw [← finset_sum_eq_tsum_set (g := fun x ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)))
      hfin.toFinset hfin.coe_toFinset]
    exact le_wordSepPartitionSum (hfin.coe_toFinset.symm ▸ hE)

/-- Equivalence of `wordSpanPartitionSum` with arbitrary `(w, ε)`-spanning sets on compact `X`. -/
theorem wordSpanPartitionSum_eq_iInf_set (f : Fin m → X → X) (φ : C(X, ℝ)) (w : Word m) (ε : ℝ) :
    wordSpanPartitionSum f φ w ε =
      ⨅ (F : Set X) (_ : IsWordSpanning f w ε F),
        ∑' x : F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) := by
  classical
  refine le_antisymm (le_iInf₂ fun F hF ↦ ?_) (le_iInf₂ fun F hF ↦ ?_)
  · rcases F.finite_or_infinite with hfin | hinf
    · rw [← finset_sum_eq_tsum_set
        (g := fun x ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)))
        hfin.toFinset hfin.coe_toFinset]
      exact wordSpanPartitionSum_le (hfin.coe_toFinset.symm ▸ hF)
    · suffices (∑' x : F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) = ⊤ by
        rw [this]; exact le_top
      have : Infinite F := hinf.to_subtype
      obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous φ
      let c : ℝ := Real.exp (-((w.length : ℝ) * M))
      have hlb : ∀ x : F, ENNReal.ofReal c ≤
          ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) := fun x ↦ by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hsum : -((w.length : ℝ) * M) = ∑ _w' ∈ w.suffixes, (-M) := by
          simp [_root_.nsmul_eq_mul]
        rw [hsum, wordBirkhoffSum]
        exact Finset.sum_le_sum fun w' _ ↦ (abs_le.mp (hM (semigroupAct f w' x.1))).1
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_ge ((r : ℝ) / c)
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F k
      have hrk : (r : ℝ) ≤ (k : ℝ) * c := by have := (div_le_iff₀ (Real.exp_pos _)).mp hk; linarith
      calc ((r : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ ≤ ENNReal.ofReal ((k : ℝ) * c) := ENNReal.ofReal_le_ofReal hrk
        _ = ∑ _x ∈ s, ENNReal.ofReal c := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
              Finset.sum_const, hs, _root_.nsmul_eq_mul]
        _ ≤ ∑ x ∈ s, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) :=
            Finset.sum_le_sum fun x _ ↦ hlb x
        _ ≤ ∑' x : F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) := sum_le_tsum s
  · rw [finset_sum_eq_tsum_set F rfl]
    exact iInf₂_le (f := fun (S : Set X) (_ : IsWordSpanning f w ε S) ↦
      ∑' x : S, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) (F : Set X) hF

/-- On a compact space with `0 < ε`, `wordSpanPartitionSum ≤ wordSepPartitionSum`. -/
theorem wordSpanPartitionSum_le_wordSepPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (w : Word m)
    {ε : ℝ} (hε : 0 < ε) : wordSpanPartitionSum f φ w ε ≤ wordSepPartitionSum f φ w ε := by
  classical
  obtain ⟨B, Φ, hΦ⟩ := exists_inj_of_isWordSeparated f w hε
  let S : Set ℕ := Finset.card '' {E : Finset X | IsWordSeparated f w ε (E : Set X)}
  have hS_ne : S.Nonempty := ⟨0, ∅, by simp, Finset.card_empty⟩
  have hS_bdd : BddAbove S := ⟨B, fun _ ⟨E, hE, hcard⟩ ↦ hcard ▸
    ((Finset.card_image_of_injOn (hΦ (E : Set X) hE)).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin B)))⟩
  obtain ⟨E, hE_sep, hE_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hE_span : IsWordSpanning f w ε (E : Set X) := fun x ↦ by_contra fun hnot ↦ by
    have hgt : ∀ y ∈ E, ε < wordDist f w x y := fun y hy ↦ lt_of_not_ge fun hle ↦ hnot ⟨y, hy, hle⟩
    have hx_notMem : x ∉ E := fun hxE ↦ by
      have := hgt x hxE; rw [wordDist_self] at this; linarith
    have hins_sep : IsWordSeparated f w ε ((insert x E : Finset X) : Set X) := by
      rw [Finset.coe_insert, IsWordSeparated]; intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haE <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbE
      · exact absurd rfl hab
      · exact hgt b hbE
      · rw [wordDist_comm]; exact hgt a haE
      · exact hE_sep a haE b hbE hab
    have hcard_le : (insert x E).card ≤ sSup S := le_csSup hS_bdd ⟨insert x E, hins_sep, rfl⟩
    rw [Finset.card_insert_of_notMem hx_notMem, hE_card] at hcard_le; omega
  exact (wordSpanPartitionSum_le hE_span).trans (le_wordSepPartitionSum hE_sep)

/-- Coincidence of spanning and separated topological pressures on a compact metric space. -/
theorem freeSemigroupPressure_eq_sep (f : Fin m → X → X) (φ : C(X, ℝ)) :
    freeSemigroupPressure f φ = freeSemigroupSepPressure f φ := by
  apply le_antisymm
  · refine iSup₂_mono fun ε hε ↦ expGrowthSup_monotone fun _ ↦
      mul_le_mul_right
        (Finset.sum_le_sum fun w _ ↦ wordSpanPartitionSum_le_wordSepPartitionSum f φ w hε) _
  · refine Dynamics.ereal_le_of_forall_pos_le_add fun δ hδ ↦ iSup₂_le fun ε₀ hε₀ ↦ ?_
    obtain ⟨η', hη', hosc'⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous φ.continuous) δ hδ
    let ε : ℝ := min (ε₀ / 2) (η' / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hη')
    have h2ε : 2 * ε ≤ ε₀ := by have : ε ≤ ε₀ / 2 := min_le_left _ _; linarith
    have hosc : ∀ x y : X, dist x y ≤ ε → φ x - φ y ≤ δ := fun x y hxy ↦ by
      have hd := hosc' ((hxy.trans (min_le_right _ _)).trans_lt (half_lt_self hη'))
      rw [Real.dist_eq] at hd; exact (le_abs_self _).trans hd.le
    let w_exp : ℕ → ℝ≥0∞ := fun n ↦ EReal.exp ((δ : EReal) * (n : EReal))
    have hw_sup : expGrowthSup w_exp = (δ : EReal) := expGrowthSup_exp
    have hseq : (fun n ↦ semigroupSepPartitionSum f φ n (2 * ε)) ≤
        w_exp * (fun n ↦ semigroupSpanPartitionSum f φ n ε) := fun n ↦ by
      have hexp : ENNReal.ofReal (Real.exp ((n : ℝ) * δ)) = w_exp n := by
        dsimp [w_exp]; rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm δ (n : ℝ), EReal.exp_coe]
      change semigroupSepPartitionSum f φ n (2 * ε) ≤ w_exp n * semigroupSpanPartitionSum f φ n ε
      rw [← hexp]; simp only [semigroupSepPartitionSum, semigroupSpanPartitionSum]
      let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * δ))
      calc ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordSepPartitionSum f φ w (2 * ε)
          ≤ ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, c * wordSpanPartitionSum f φ w ε := by
            gcongr with w hw
            simpa [c, mem_wordsOfLength.mp hw] using
              wordSepPartitionSum_two_mul_le f (φ := φ) w hosc
        _ = c * (((m : ℝ≥0∞) ^ n)⁻¹ *
              ∑ w ∈ wordsOfLength m n, wordSpanPartitionSum f φ w ε) := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((m : ℝ≥0∞) ^ n)⁻¹ c, mul_assoc]
    have hgrowth : semigroupSepPressureEps f φ (2 * ε) ≤
        semigroupSpanPressureEps f φ ε + (δ : EReal) :=
      (expGrowthSup_monotone hseq).trans <|
        (expGrowthSup_mul_le (.inl (hw_sup ▸ EReal.coe_ne_bot δ))
          (.inl (hw_sup ▸ EReal.coe_ne_top δ))).trans_eq (by rw [hw_sup, add_comm]; rfl)
    exact (semigroupSepPressureEps_antitone f φ h2ε).trans <| hgrowth.trans
      (add_le_add_left
        (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ semigroupSpanPressureEps f φ r) ε hε_pos) _)

/-- Convergence of `semigroupSepPressureEps f φ ε` to `freeSemigroupPressure f φ` as `ε → 0⁺`. -/
theorem tendsto_semigroupSepPressureEps (f : Fin m → X → X) (φ : C(X, ℝ)) :
    Tendsto (fun ε ↦ semigroupSepPressureEps f φ ε) (𝓝[>] 0) (𝓝 (freeSemigroupPressure f φ)) := by
  rw [freeSemigroupPressure_eq_sep f φ]
  exact tendsto_nhdsGT_zero_biSup_of_antitone (semigroupSepPressureEps_antitone f φ)

end Compact

end FreeSemigroupPressure

/-! ### Part 3: Two-sided full shift $(\Sigma_m, d', \sigma)$, skew product $(F, g)$, and the
skew-product pressure formula -/

section SkewProduct

/-- Two-sided full shift space $\Sigma_m$ of bi-infinite sequences in `Fin m`. -/
@[ext]
structure ShiftSpace (m : ℕ) where
  /-- Underlying bi-infinite sequence indexed by `ℤ`. -/
  seq : ℤ → Fin m

namespace ShiftSpace

variable {m : ℕ}

/-- Evaluation of a bi-infinite sequence in `ShiftSpace m` at an integer coordinate. -/
instance instCoeFun : CoeFun (ShiftSpace m) (fun _ ↦ ℤ → Fin m) where coe ω := ω.seq

@[simp]
theorem mk_apply (s : ℤ → Fin m) (i : ℤ) : (⟨s⟩ : ShiftSpace m) i = s i := rfl

theorem ext_iff' {ω ω' : ShiftSpace m} : ω = ω' ↔ ∀ i : ℤ, ω i = ω' i :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ShiftSpace.ext (funext h)⟩

/-- `ShiftSpace m` is nonempty whenever `m` is nonzero. -/
instance instNonempty [NeZero m] : Nonempty (ShiftSpace m) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Distinct sequences in `ShiftSpace m` differ at `k` or `-k` for some `k : ℕ`. -/
theorem exists_nat_coord_ne {ω ω' : ShiftSpace m} (h : ω ≠ ω') :
    ∃ k : ℕ, ω (k : ℤ) ≠ ω' (k : ℤ) ∨ ω (-(k : ℤ)) ≠ ω' (-(k : ℤ)) := by
  by_contra hnot; push Not at hnot
  apply h; apply ShiftSpace.ext; funext n
  rcases Int.natAbs_eq n with hn | hn
  · exact hn ▸ (hnot n.natAbs).1
  · exact hn ▸ (hnot n.natAbs).2

end ShiftSpace

/-- Metric $d'(\omega, \omega') = 2^{-k}$ on `ShiftSpace m`, where
$k = \inf\{|n| : \omega_n \neq \omega'_n\}$ (and `0` when `ω = ω'`). -/
noncomputable def shiftDist {m : ℕ} (ω ω' : ShiftSpace m) : ℝ :=
  @dite ℝ (ω = ω') (Classical.propDecidable _) (fun _ ↦ 0) fun h ↦
    (2 : ℝ) ^ (-(Nat.find (ShiftSpace.exists_nat_coord_ne h) : ℝ))

@[simp]
theorem shiftDist_self {m : ℕ} (ω : ShiftSpace m) : shiftDist ω ω = 0 := by
  unfold shiftDist; cases Classical.propDecidable (ω = ω) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem shiftDist_of_ne {m : ℕ} {ω ω' : ShiftSpace m} (h : ω ≠ ω') :
    shiftDist ω ω' = ((2 : ℝ) ^ Nat.find (ShiftSpace.exists_nat_coord_ne h))⁻¹ := by
  have heq : shiftDist ω ω' = (2 : ℝ) ^ (-(Nat.find (ShiftSpace.exists_nat_coord_ne h) : ℝ)) := by
    unfold shiftDist; cases Classical.propDecidable (ω = ω') with
    | isTrue he => exact absurd he h
    | isFalse _ => rfl
  rw [heq, Real.rpow_neg (by norm_num), Real.rpow_natCast]

theorem shiftDist_nonneg {m : ℕ} (ω ω' : ShiftSpace m) : 0 ≤ shiftDist ω ω' := by
  by_cases h : ω = ω' <;> [simp [h]; (rw [shiftDist_of_ne h]; positivity)]

/-- Ultrametric ball characterization: `shiftDist ω ω' ≤ ((2 : ℝ) ^ K)⁻¹` iff agreement on
`n.natAbs < K`. -/
theorem shiftDist_le_two_pow_inv_iff {m : ℕ} {ω ω' : ShiftSpace m} {K : ℕ} :
    shiftDist ω ω' ≤ ((2 : ℝ) ^ K)⁻¹ ↔ ∀ n : ℤ, n.natAbs < K → ω n = ω' n := by
  by_cases h : ω = ω'
  · subst h; simp only [shiftDist_self, implies_true, iff_true]; positivity
  · rw [shiftDist_of_ne h, inv_le_inv₀ (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2), Nat.le_find_iff]
    refine ⟨fun hfind n hn ↦ ?_, fun hag k hk hne ↦ ?_⟩
    · have hboth := hfind n.natAbs hn; push Not at hboth
      rcases Int.natAbs_eq n with hs | hs <;> [exact hs ▸ hboth.1; exact hs ▸ hboth.2]
    · rcases hne with hne | hne
      · exact hne (hag (k : ℤ) (by simpa using hk))
      · exact hne (hag (-(k : ℤ)) (by simpa using hk))

theorem shiftDist_eq_one_of_zero_ne {m : ℕ} {ω ω' : ShiftSpace m} (h0 : ω 0 ≠ ω' 0) :
    shiftDist ω ω' = 1 := by
  have hne : ω ≠ ω' := fun h ↦ h0 (h ▸ rfl)
  have hfind : Nat.find (ShiftSpace.exists_nat_coord_ne hne) = 0 :=
    (Nat.find_eq_zero (ShiftSpace.exists_nat_coord_ne hne)).mpr (.inl (by simpa using h0))
  simp [shiftDist_of_ne hne, hfind]

theorem shiftDist_comm {m : ℕ} (ω ω' : ShiftSpace m) : shiftDist ω ω' = shiftDist ω' ω := by
  by_cases h : ω = ω'
  · subst h; rfl
  · rw [shiftDist_of_ne h, shiftDist_of_ne (Ne.symm h)]
    congr 2; exact Nat.find_congr' (by simp [ne_comm])

/-- Ultrametric inequality for `shiftDist`. -/
theorem shiftDist_ultrametric {m : ℕ} (ω ω' ω'' : ShiftSpace m) :
    shiftDist ω ω'' ≤ max (shiftDist ω ω') (shiftDist ω' ω'') := by
  by_cases h : ω = ω''
  · subst h; simp only [shiftDist_self]; exact le_max_of_le_left (shiftDist_nonneg ω ω')
  · rw [shiftDist_of_ne h]
    set k := Nat.find (ShiftSpace.exists_nat_coord_ne h)
    by_contra hlt; push Not at hlt
    have hstep : ∀ u v : ShiftSpace m, shiftDist u v < ((2 : ℝ) ^ k)⁻¹ →
        shiftDist u v ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := fun u v huv ↦ by
      by_cases huv_eq : u = v
      · subst huv_eq; rw [shiftDist_self]; positivity
      · rw [shiftDist_of_ne huv_eq] at huv ⊢
        have hk_lt : k < Nat.find (ShiftSpace.exists_nat_coord_ne huv_eq) :=
          (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
            ((inv_lt_inv₀ (by positivity) (by positivity)).mp huv)
        exact inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hk_lt))
    have h1 := shiftDist_le_two_pow_inv_iff.mp (hstep ω ω' (lt_of_le_of_lt (le_max_left _ _) hlt))
    have h2 :=
      shiftDist_le_two_pow_inv_iff.mp (hstep ω' ω'' (lt_of_le_of_lt (le_max_right _ _) hlt))
    have h3 : shiftDist ω ω'' ≤ ((2 : ℝ) ^ (k + 1))⁻¹ :=
      shiftDist_le_two_pow_inv_iff.mpr fun n hn ↦ (h1 n hn).trans (h2 n hn)
    rw [shiftDist_of_ne h, inv_le_inv₀ (by positivity) (by positivity),
      pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at h3
    omega

/-- Metric space structure on `ShiftSpace m` induced by `shiftDist`. -/
noncomputable instance instMetricSpaceShiftSpace {m : ℕ} : MetricSpace (ShiftSpace m) where
  dist := shiftDist
  dist_self := shiftDist_self
  dist_comm := shiftDist_comm
  dist_triangle x y z :=
    (shiftDist_ultrametric x y z).trans
      (max_le_add_of_nonneg (shiftDist_nonneg x y) (shiftDist_nonneg y z))
  eq_of_dist_eq_zero h := by
    by_contra hne
    exact (by rw [shiftDist_of_ne hne]; positivity : 0 < shiftDist _ _).ne' h

@[simp]
theorem dist_shiftSpace_eq {m : ℕ} (ω ω' : ShiftSpace m) : dist ω ω' = shiftDist ω ω' := rfl

/-- Homeomorphism between `(ShiftSpace m, shiftDist)` and the product space `ℤ → Fin m`. -/
def shiftSpaceHomeomorphPi (m : ℕ) : ShiftSpace m ≃ₜ (ℤ → Fin m) where
  toFun := ShiftSpace.seq
  invFun := ShiftSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun ω ↦ ?_
    change Tendsto (fun ω' : ShiftSpace m ↦ ω' n) (𝓝 ω) (𝓝 (ω n))
    rw [nhds_discrete (Fin m), tendsto_pure]
    filter_upwards [Metric.ball_mem_nhds ω (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (n.natAbs + 1))⁻¹)]
      with ω' hω'
    rw [Metric.mem_ball, dist_shiftSpace_eq, shiftDist_comm] at hω'
    exact (shiftDist_le_two_pow_inv_iff.mp hω'.le n (Nat.lt_succ_self _)).symm
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun s ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hK' : ((2 : ℝ) ^ K)⁻¹ < ε := by simpa [one_div, inv_pow] using hK
    let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hopen : IsOpen ((I : Set ℤ).pi fun i ↦ ({s i} : Set (Fin m))) :=
      isOpen_set_pi I.finite_toSet fun _ _ ↦ isOpen_discrete _
    filter_upwards [hopen.mem_nhds (fun _ _ ↦ rfl)] with t ht
    rw [dist_shiftSpace_eq]
    refine (shiftDist_le_two_pow_inv_iff.mpr fun n hn ↦ ?_).trans_lt hK'
    have habs : |n| < (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hn
    rw [abs_lt] at habs
    exact ht n (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨habs.1.le, habs.2.le⟩))

/-- The coordinate map `ShiftSpace.seq : ShiftSpace m → (ℤ → Fin m)` is topologically inducing. -/
theorem isInducing_seq (m : ℕ) : Topology.IsInducing (ShiftSpace.seq (m := m)) :=
  (shiftSpaceHomeomorphPi m).isInducing

/-- Compactness of `ShiftSpace m` with respect to `shiftDist`. -/
instance instCompactSpaceShiftSpace {m : ℕ} : CompactSpace (ShiftSpace m) :=
  (shiftSpaceHomeomorphPi m).symm.compactSpace

/-- Bernoulli shift homeomorphism $\sigma : \Sigma_m \to \Sigma_m$,
$(\sigma \omega)_i = \omega_{i+1}$. -/
def bernoulliShift (m : ℕ) : ShiftSpace m ≃ₜ ShiftSpace m where
  toFun ω := ⟨fun i ↦ ω (i + 1)⟩
  invFun ω := ⟨fun i ↦ ω (i - 1)⟩
  left_inv _ := ShiftSpace.ext (funext fun _ ↦ by simp)
  right_inv _ := ShiftSpace.ext (funext fun _ ↦ by simp)
  continuous_toFun := by
    change Continuous ((shiftSpaceHomeomorphPi m).symm ∘
      fun ω : ShiftSpace m ↦ fun i : ℤ ↦ (shiftSpaceHomeomorphPi m ω) (i + 1))
    exact (shiftSpaceHomeomorphPi m).symm.continuous.comp (continuous_pi fun i ↦
      (continuous_apply (i + 1)).comp (shiftSpaceHomeomorphPi m).continuous)
  continuous_invFun := by
    change Continuous ((shiftSpaceHomeomorphPi m).symm ∘
      fun ω : ShiftSpace m ↦ fun i : ℤ ↦ (shiftSpaceHomeomorphPi m ω) (i - 1))
    exact (shiftSpaceHomeomorphPi m).symm.continuous.comp (continuous_pi fun i ↦
      (continuous_apply (i - 1)).comp (shiftSpaceHomeomorphPi m).continuous)

@[simp, grind =]
theorem bernoulliShift_apply (m : ℕ) (ω : ShiftSpace m) (i : ℤ) :
    bernoulliShift m ω i = ω (i + 1) := rfl

@[simp, grind =]
theorem bernoulliShift_symm_apply (m : ℕ) (ω : ShiftSpace m) (i : ℤ) :
    (bernoulliShift m).symm ω i = ω (i - 1) := rfl

@[simp, grind =]
theorem bernoulliShift_iterate_apply (m n : ℕ) (ω : ShiftSpace m) (i : ℤ) :
    (bernoulliShift m)^[n] ω i = ω (i + n) := by
  induction n generalizing ω with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply, ih, bernoulliShift_apply]; congr 1; omega

@[simp, grind =]
theorem bernoulliShift_symm_iterate_apply (m n : ℕ) (ω : ShiftSpace m) (i : ℤ) :
    ((bernoulliShift m).symm)^[n] ω i = ω (i - n) := by
  induction n generalizing ω with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply, ih, bernoulliShift_symm_apply]; congr 1; omega

/-- Finite subword $\omega|_{[a, b]} = \omega_a \cdots \omega_b \in F_m^+$ for `a ≤ b`. -/
def shiftWindow {m : ℕ} (ω : ShiftSpace m) (a b : ℤ) (_hab : a ≤ b) : Word m :=
  ⟨List.ofFn (fun i : Fin ((b - a).toNat + 1) ↦ ω (a + (i : ℕ))), by simp⟩

@[simp, grind =]
theorem toList_shiftWindow {m : ℕ} (ω : ShiftSpace m) (a b : ℤ) (hab : a ≤ b) :
    (shiftWindow ω a b hab).toList =
      List.ofFn (fun i : Fin ((b - a).toNat + 1) ↦ ω (a + (i : ℕ))) := rfl

@[simp, grind =]
theorem length_shiftWindow {m : ℕ} (ω : ShiftSpace m) (a b : ℤ) (hab : a ≤ b) :
    (shiftWindow ω a b hab).length = (b - a).toNat + 1 := by simp [Word.length]

theorem shiftWindow_congr {m : ℕ} {ω₁ ω₂ : ShiftSpace m} {a₁ a₂ b₁ b₂ : ℤ}
    {h₁ : a₁ ≤ b₁} {h₂ : a₂ ≤ b₂} (hω : ∀ i, a₁ ≤ i → i ≤ b₁ → ω₁ i = ω₂ i)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    shiftWindow ω₁ a₁ b₁ h₁ = shiftWindow ω₂ a₂ b₂ h₂ := by
  subst ha; subst hb; apply Word.ext
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [toList_shiftWindow, List.length_ofFn] at hi1
  simp only [toList_shiftWindow, List.getElem_ofFn]
  exact hω (a₁ + (i : ℕ)) (by omega) (by omega)

@[simp]
theorem shiftWindow_self {m : ℕ} (ω : ShiftSpace m) (a : ℤ) :
    shiftWindow ω a a le_rfl = Word.singleton (ω a) := Word.ext (by simp)

theorem shiftWindow_mul_singleton {m : ℕ} (ω : ShiftSpace m) (a b : ℤ) (hab : a ≤ b) :
    shiftWindow ω a (b + 1) (by omega) =
      shiftWindow ω a b hab * Word.singleton (ω (b + 1)) := by
  apply Word.ext
  have hlen : (b + 1 - a).toNat = (b - a).toNat + 1 := by omega
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ ?_
  simp only [toList_shiftWindow, List.length_ofFn, hlen] at hi1
  simp only [toList_shiftWindow, Word.toList_mul, Word.toList_singleton, List.getElem_ofFn,
    List.getElem_append, List.length_ofFn, List.getElem_singleton]
  split_ifs with hi
  · rfl
  · have hi_eq : i = (b - a).toNat + 1 := by omega
    subst hi_eq; congr 1; omega

/-- Skew-product map $F(\omega, x) = (\sigma \omega, f_{\omega_0}(x))$ on `ShiftSpace m × X`. -/
def skewProduct {m : ℕ} {X : Type*} (f : Fin m → X → X) :
    ShiftSpace m × X → ShiftSpace m × X :=
  fun p ↦ (bernoulliShift m p.1, f (p.1 0) p.2)

@[simp, grind =]
theorem skewProduct_apply {m : ℕ} {X : Type*} (f : Fin m → X → X) (ω : ShiftSpace m) (x : X) :
    skewProduct f (ω, x) = (bernoulliShift m ω, f (ω 0) x) := rfl

/-- Lifted potential $g(\omega, x) = \varphi(x)$ on `ShiftSpace m × X` as a continuous map. -/
def skewPotential {m : ℕ} {X : Type*} [TopologicalSpace X] (φ : C(X, ℝ)) :
    C(ShiftSpace m × X, ℝ) :=
  ⟨fun p ↦ φ p.2, φ.continuous.comp continuous_snd⟩

@[simp, grind =]
theorem skewPotential_apply {m : ℕ} {X : Type*} [TopologicalSpace X] (φ : C(X, ℝ))
    (p : ShiftSpace m × X) : skewPotential (m := m) φ p = φ p.2 := rfl

/-- Continuity of `skewProduct f` when every generator `f i` is continuous. -/
theorem continuous_skewProduct {m : ℕ} {X : Type*} [TopologicalSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) : Continuous (skewProduct f) := by
  refine Continuous.prodMk ((bernoulliShift m).continuous.comp continuous_fst)
    (continuous_iff_continuousAt.mpr fun p ↦ ?_)
  have hcoord : Tendsto (fun q : ShiftSpace m × X ↦ q.1 0) (𝓝 p) (𝓝 (p.1 0)) :=
    ((continuous_apply 0).comp
      ((shiftSpaceHomeomorphPi m).continuous.comp continuous_fst)).continuousAt
  rw [nhds_discrete (Fin m), tendsto_pure] at hcoord
  exact (((hf (p.1 0)).comp continuous_snd).continuousAt :
    Tendsto (fun q : ShiftSpace m × X ↦ f (p.1 0) q.2) (𝓝 p) _).congr'
    (hcoord.mono fun _ hq ↦ by dsimp; rw [hq])

/-- Iterate formula $F^n(\omega, x) = (\sigma^n \omega, f_{\overline{\omega|_{[0, n - 1]}}}(x))$
for `1 ≤ n`. -/
theorem skewProduct_iterate {m : ℕ} {X : Type*} (f : Fin m → X → X) {n : ℕ} (hn : 1 ≤ n)
    (ω : ShiftSpace m) (x : X) :
    (skewProduct f)^[n] (ω, x) =
      ((bernoulliShift m)^[n] ω,
        semigroupAct f (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (Nat.succ_le_succ (Nat.zero_le k)), skewProduct_apply,
      ← Function.iterate_succ_apply' (bernoulliShift m) (k + 1) ω]
    refine Prod.ext rfl ?_
    rw [bernoulliShift_iterate_apply, zero_add]
    have hwin : shiftWindow ω 0 (((k + 1 + 1 : ℕ) : ℤ) - 1) (by omega) =
        shiftWindow ω 0 (((k + 1 : ℕ) : ℤ) - 1) (by omega) *
          Word.singleton (ω ((k + 1 : ℕ) : ℤ)) := by
      have hmul := shiftWindow_mul_singleton ω 0 (((k + 1 : ℕ) : ℤ) - 1) (by omega)
      refine (shiftWindow_congr (h₂ := by omega) (fun _ _ _ ↦ rfl) rfl
        (show (((k + 1 + 1 : ℕ) : ℤ) - 1) = (((k + 1 : ℕ) : ℤ) - 1) + 1 by omega)).trans ?_
      rw [hmul, show (((k + 1 : ℕ) : ℤ) - 1) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
    rw [hwin, Word.reverse_mul, Word.reverse_singleton, semigroupAct_mul_apply,
      semigroupAct_singleton]

private lemma skewProduct_iterate_fst {m : ℕ} {X : Type*} (f : Fin m → X → X) (k : ℕ)
    (p : ShiftSpace m × X) : ((skewProduct f)^[k] p).1 = (bernoulliShift m)^[k] p.1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rfl
  · exact congrArg Prod.fst (skewProduct_iterate f (Nat.one_le_iff_ne_zero.mpr hk0) p.1 p.2)

private lemma suffixAt_reverse_shiftWindow {m : ℕ} (ω : ShiftSpace m) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hw : (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse.length = n) :
    ((shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse).suffixAt ⟨k - 1, by omega⟩ =
      (shiftWindow ω 0 ((k : ℤ) - 1) (by omega)).reverse := by
  apply Word.ext
  rw [Word.toList_suffixAt]; simp only [hw, Word.toList_reverse, toList_shiftWindow,
    List.drop_reverse]
  congr 1
  refine List.ext_getElem ?_ fun _ _ _ ↦ by simp only [List.getElem_take, List.getElem_ofFn]
  simp only [List.length_take, List.length_ofFn]; omega

private lemma birkhoffSum_skewProduct_succ {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X → X) (φ : C(X, ℝ)) {n : ℕ} (hn : 1 ≤ n) (ω : ShiftSpace m) (x : X) :
    birkhoffSum (skewProduct f) (skewPotential φ) (n + 1) (ω, x) =
      φ x + wordBirkhoffSum f φ (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse x := by
  have hw : (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse.length = n := by simp; omega
  rw [birkhoffSum, Finset.sum_range_succ', skewPotential_apply, Function.iterate_zero_apply,
    add_comm]
  congr 1
  rw [wordBirkhoffSum_eq_sum_suffixAt, ← Fin.sum_univ_eq_sum_range _ n]
  refine Fintype.sum_equiv (Fin.castOrderIso hw.symm).toEquiv _ _ fun j ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, skewPotential_apply]
  rw [skewProduct_iterate f (Nat.succ_le_succ (Nat.zero_le j.val)) ω x]
  exact congrArg (fun u ↦ φ (semigroupAct f u x))
    (suffixAt_reverse_shiftWindow ω (k := j.val + 1) (by omega) (by have := j.isLt; omega) hw).symm

private def embedWord {m : ℕ} [NeZero m] (w : Word m) : ShiftSpace m :=
  ⟨fun i : ℤ ↦
    if h : 0 ≤ i ∧ i.toNat < w.reverse.toList.length then w.reverse.toList[i.toNat]'h.2 else 0⟩

private lemma shiftWindow_embedWord_reverse {m : ℕ} [NeZero m] {w : Word m} {n : ℕ}
    (hn : 1 ≤ n) (hw : w.length = n) :
    (shiftWindow (embedWord w) 0 ((n : ℤ) - 1) (by omega)).reverse = w := by
  suffices shiftWindow (embedWord w) 0 ((n : ℤ) - 1) (by omega) = w.reverse by
    rw [this, Word.reverse_reverse]
  apply Word.ext
  have hlen_rev : w.reverse.toList.length = n := by
    rw [Word.toList_reverse, List.length_reverse]; exact hw
  refine List.ext_getElem (by simp only [toList_shiftWindow, List.length_ofFn, hlen_rev]; omega)
    fun i _ h2 ↦ ?_
  simp only [toList_shiftWindow, List.getElem_ofFn, zero_add, embedWord]
  have hcond : 0 ≤ (i : ℤ) ∧ (i : ℤ).toNat < w.reverse.toList.length :=
    ⟨Nat.cast_nonneg i, by simpa using h2⟩
  split_ifs
  simp only [Int.toNat_natCast]

private lemma pow_mul_semigroupSepPartitionSum {m : ℕ} [NeZero m] {X : Type*}
    [PseudoMetricSpace X] (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε : ℝ) :
    (m : ℝ≥0∞) ^ n * semigroupSepPartitionSum f φ n ε =
      ∑ w ∈ wordsOfLength m n, wordSepPartitionSum f φ w ε := by
  rw [semigroupSepPartitionSum, ← mul_assoc, ENNReal.mul_inv_cancel
    (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne m)))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)), one_mul]

private lemma shift_coord_eq_of_mid_out {m : ℕ} {C n k : ℕ} (hn : 1 ≤ n) (hk : k < n + 1)
    {ω₁ ω₂ : ShiftSpace m}
    (hmid : (shiftWindow ω₁ 0 ((n : ℤ) - 1) (by omega)).reverse =
      (shiftWindow ω₂ 0 ((n : ℤ) - 1) (by omega)).reverse)
    (hout : (fun j : Fin (2 * C + 1) ↦
        if j.val < C then ω₁ (-(C : ℤ) + (j.val : ℤ)) else ω₁ ((n : ℤ) + ((j.val - C : ℕ) : ℤ))) =
      fun j : Fin (2 * C + 1) ↦
        if j.val < C then ω₂ (-(C : ℤ) + (j.val : ℤ)) else ω₂ ((n : ℤ) + ((j.val - C : ℕ) : ℤ)))
    {j : ℤ} (hj : j.natAbs < C) : ω₁ (j + (k : ℤ)) = ω₂ (j + (k : ℤ)) := by
  have habs : |j| < (C : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
  rw [abs_lt] at habs; set t : ℤ := j + (k : ℤ)
  by_cases ht0 : t < 0
  · let r : ℕ := (t + (C : ℤ)).toNat
    have hrC : r < C := by omega
    simpa [hrC, show -(C : ℤ) + (r : ℤ) = t by omega] using congrFun hout ⟨r, by omega⟩
  · by_cases htn : t < (n : ℤ)
    · have hwin : shiftWindow ω₁ 0 ((n : ℤ) - 1) (by omega) =
          shiftWindow ω₂ 0 ((n : ℤ) - 1) (by omega) := by simpa using congrArg Word.reverse hmid
      have hget := congrArg (fun w ↦ w.toList[t.toNat]?) hwin
      have hti : ∀ ω : ShiftSpace m,
          t.toNat < (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).toList.length :=
        fun ω ↦ by simp only [toList_shiftWindow, List.length_ofFn]; omega
      rw [List.getElem?_eq_getElem (hti ω₁), List.getElem?_eq_getElem (hti ω₂),
        Option.some.injEq] at hget
      simp only [toList_shiftWindow, List.getElem_ofFn, zero_add] at hget
      have ht_eq : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
      rwa [ht_eq] at hget
    · let r : ℕ := C + (t - (n : ℤ)).toNat
      have hnotC : ¬ (r < C) := by omega
      simpa [hnotC, show (n : ℤ) + ((r - C : ℕ) : ℤ) = t by omega] using congrFun hout ⟨r, by omega⟩

private lemma netPartitionSum_skewProduct_le {m : ℕ} [NeZero m] {X : Type*} [MetricSpace X]
    (f : Fin m → X → X) (φ : C(X, ℝ)) {M ε : ℝ} (hε : 0 < ε) (hM : ∀ x : X, |φ x| ≤ M)
    (s₀ : Finset X) (cell : X → X) (hcell_mem : ∀ x, cell x ∈ s₀)
    (hcell_ball : ∀ x, x ∈ Metric.ball (cell x) (ε / 2))
    {C : ℕ} (hC : ((2 : ℝ) ^ C)⁻¹ ≤ ε) {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.netPartitionSum (skewProduct f) (skewPotential φ) Set.univ (closedDistRel ε) (n + 1) ≤
      (ENNReal.ofReal (Real.exp M) * (s₀.card : ℝ≥0∞) * (m : ℝ≥0∞) ^ (2 * C + 1)) *
        ((m : ℝ≥0∞) ^ n * semigroupSepPartitionSum f φ n ε) := by
  classical
  let F := skewProduct f; let g := skewPotential (m := m) φ
  rw [pow_mul_semigroupSepPartitionSum]
  let mid : ShiftSpace m → Word m := fun ω ↦ (shiftWindow ω 0 ((n : ℤ) - 1) (by omega)).reverse
  let out : ShiftSpace m → (Fin (2 * C + 1) → Fin m) := fun ω j ↦
    if j.val < C then ω (-(C : ℤ) + (j.val : ℤ)) else ω ((n : ℤ) + ((j.val - C : ℕ) : ℤ))
  refine iSup₂_le fun S hS ↦ ?_
  let tag : ShiftSpace m × X → Word m × ((Fin (2 * C + 1) → Fin m) × X) :=
    fun p ↦ (mid p.1, (out p.1, cell p.2))
  let cells := wordsOfLength m n ×ˢ ((Finset.univ : Finset (Fin (2 * C + 1) → Fin m)) ×ˢ s₀)
  have htag_mem : ∀ p ∈ S, tag p ∈ cells := fun p _ ↦ Finset.mem_product.mpr
    ⟨mem_wordsOfLength.mpr (by rw [Word.length_reverse, length_shiftWindow]; omega),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hcell_mem p.2⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to htag_mem]
  have hcell_bound : ∀ c ∈ cells,
      (∑ p ∈ S with tag p = c, ENNReal.ofReal (Real.exp (birkhoffSum F g (n + 1) p))) ≤
        ENNReal.ofReal (Real.exp M) * wordSepPartitionSum f φ c.1 ε := by
    intro c hc
    have hw_len : c.1.length = n := mem_wordsOfLength.mp (Finset.mem_product.mp hc).1
    let Sc := S.filter (fun p ↦ tag p = c)
    have hpair : ∀ p ∈ Sc, ∀ q ∈ Sc, p ≠ q → p.2 ≠ q.2 ∧ ε < wordDist f c.1 p.2 q.2 := by
      intro p hp q hq hpq
      obtain ⟨hpS, hptag⟩ := Finset.mem_filter.mp hp; obtain ⟨hqS, hqtag⟩ := Finset.mem_filter.mp hq
      have hmid_p : mid p.1 = c.1 := (Prod.mk.inj hptag).1
      have hmid_q : mid q.1 = c.1 := (Prod.mk.inj hqtag).1
      have hout_eq : out p.1 = out q.1 :=
        (Prod.mk.inj (Prod.mk.inj hptag).2).1.trans (Prod.mk.inj (Prod.mk.inj hqtag).2).1.symm
      obtain ⟨k, hk, hdist_k⟩ := exists_lt_dist_of_isDynNetIn_closedDistRel hε.le hS hpS hqS hpq
      have hbase_le : dist ((F^[k] p).1) ((F^[k] q).1) ≤ ε := by
        rw [skewProduct_iterate_fst, skewProduct_iterate_fst, dist_shiftSpace_eq]
        refine (shiftDist_le_two_pow_inv_iff.mpr fun j hj ↦ ?_).trans hC
        rw [bernoulliShift_iterate_apply, bernoulliShift_iterate_apply]
        exact shift_coord_eq_of_mid_out hn hk (hmid_p.trans hmid_q.symm) hout_eq hj
      have hfib_gt : ε < dist ((F^[k] p).2) ((F^[k] q).2) := by
        rw [Prod.dist_eq] at hdist_k
        exact (lt_max_iff.mp hdist_k).resolve_left (not_lt_of_ge hbase_le)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by
        subst hk0; simp only [Function.iterate_zero_apply] at hfib_gt
        have hbp := Metric.mem_ball.mp ((Prod.mk.inj (Prod.mk.inj hptag).2).2 ▸ hcell_ball p.2)
        have hbq := Metric.mem_ball.mp ((Prod.mk.inj (Prod.mk.inj hqtag).2).2 ▸ hcell_ball q.2)
        have htri := dist_triangle p.2 c.2.2 q.2; rw [dist_comm c.2.2 q.2] at htri; linarith
      rw [skewProduct_iterate f hk1 p.1 p.2, skewProduct_iterate f hk1 q.1 q.2] at hfib_gt
      have hlen_m : ∀ ω : ShiftSpace m, (mid ω).length = n := fun ω ↦ by
        simp only [mid, Word.length_reverse, length_shiftWindow]; omega
      have hcast : ∀ (v₁ v₂ : Word m) (_ : v₁ = v₂) (hv₁ : k - 1 < v₁.length)
          (hv₂ : k - 1 < v₂.length), v₁.suffixAt ⟨k - 1, hv₁⟩ = v₂.suffixAt ⟨k - 1, hv₂⟩ := by
        rintro v₁ _ rfl _ _; rfl
      have hsuf_p : c.1.suffixAt ⟨k - 1, by omega⟩ =
          (shiftWindow p.1 0 ((k : ℤ) - 1) (by omega)).reverse :=
        (hcast _ _ hmid_p.symm (by omega) (by rw [hlen_m]; omega)).trans
          (suffixAt_reverse_shiftWindow p.1 hk1 (by omega) (hlen_m p.1))
      have hsuf_q : c.1.suffixAt ⟨k - 1, by omega⟩ =
          (shiftWindow q.1 0 ((k : ℤ) - 1) (by omega)).reverse :=
        (hcast _ _ hmid_q.symm (by omega) (by rw [hlen_m]; omega)).trans
          (suffixAt_reverse_shiftWindow q.1 hk1 (by omega) (hlen_m q.1))
      simp only at hfib_gt; rw [← hsuf_p, ← hsuf_q] at hfib_gt
      refine ⟨fun heq ↦ ?_, lt_wordDist_iff.mpr ⟨_, c.1.suffixAt_le _, hfib_gt⟩⟩
      rw [heq, dist_self] at hfib_gt; linarith
    have hinj_snd : Set.InjOn Prod.snd (Sc : Set (ShiftSpace m × X)) :=
      fun p hp q hq heq ↦ by_contra fun hpq ↦ (hpair p hp q hq hpq).1 heq
    have hsep_img : IsWordSeparated f c.1 ε ((Sc.image Prod.snd : Finset X) : Set X) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, hq, rfl⟩
      exact (hpair p hp q hq (fun h ↦ hxy (congrArg Prod.snd h))).2
    calc ∑ p ∈ Sc, ENNReal.ofReal (Real.exp (birkhoffSum F g (n + 1) p))
        ≤ ENNReal.ofReal (Real.exp M) *
            ∑ x ∈ Sc.image Prod.snd, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ c.1 x)) := by
          rw [Finset.mul_sum, Finset.sum_image fun p hp q hq h ↦ hinj_snd hp hq h]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hmid_p : mid p.1 = c.1 := (Prod.mk.inj (Finset.mem_filter.mp hp).2).1
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hb := birkhoffSum_skewProduct_succ f φ hn p.1 p.2
          change birkhoffSum F g (n + 1) (p.1, p.2) =
            φ p.2 + wordBirkhoffSum f φ (mid p.1) p.2 at hb
          rw [hmid_p] at hb
          change birkhoffSum F g (n + 1) (p.1, p.2) ≤ M + wordBirkhoffSum f φ c.1 p.2
          linarith [(abs_le.mp (hM p.2)).2]
      _ ≤ ENNReal.ofReal (Real.exp M) * wordSepPartitionSum f φ c.1 ε :=
          mul_le_mul_right (le_wordSepPartitionSum hsep_img) _
  have hcard_prod : ((Finset.univ : Finset (Fin (2 * C + 1) → Fin m)) ×ˢ s₀).card =
      m ^ (2 * C + 1) * s₀.card := by simp
  calc ∑ c ∈ cells, ∑ p ∈ S with tag p = c, ENNReal.ofReal (Real.exp (birkhoffSum F g (n + 1) p))
      ≤ ∑ c ∈ cells, ENNReal.ofReal (Real.exp M) * wordSepPartitionSum f φ c.1 ε :=
        Finset.sum_le_sum hcell_bound
    _ = ((Finset.univ ×ˢ s₀).card : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp M) * ∑ w ∈ wordsOfLength m n, wordSepPartitionSum f φ w ε) := by
        rw [Finset.sum_product, Finset.sum_comm]
        simp only [Finset.sum_const, _root_.nsmul_eq_mul]; rw [← Finset.mul_sum]
    _ = (ENNReal.ofReal (Real.exp M) * (s₀.card : ℝ≥0∞) * (m : ℝ≥0∞) ^ (2 * C + 1)) *
          ∑ w ∈ wordsOfLength m n, wordSepPartitionSum f φ w ε := by
        rw [hcard_prod]; push_cast; ring

private lemma le_netPartitionSum_skewProduct {m : ℕ} [NeZero m] {X : Type*} [MetricSpace X]
    (f : Fin m → X → X) (φ : C(X, ℝ)) {M ε : ℝ} (hε_lt : ε < 1) (hM : ∀ x : X, |φ x| ≤ M)
    {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (Real.exp (-M)) * ((m : ℝ≥0∞) ^ n * semigroupSepPartitionSum f φ n ε) ≤
      Dynamics.netPartitionSum (skewProduct f) (skewPotential φ) Set.univ
        (closedDistRel (ε / 2)) (n + 1) := by
  classical
  let F := skewProduct f; let g := skewPotential (m := m) φ
  let C_lb : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-M))
  rw [pow_mul_semigroupSepPartitionSum]
  let ι : Word m → Type _ := fun w ↦ {E : Finset X // IsWordSeparated f w ε (E : Set X)}
  have : ∀ w, Nonempty (ι w) := fun w ↦ ⟨⟨∅, by simp⟩⟩
  simp_rw [show ∀ w : Word m, wordSepPartitionSum f φ w ε =
    ⨆ E : ι w, ∑ x ∈ E.1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) from
    fun _ ↦ iSup_subtype']
  refine (mul_le_mul_right (finset_sum_iSup_le (wordsOfLength m n)
    (fun w (E : ι w) ↦ ∑ x ∈ E.1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)))) C_lb).trans
    ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun c ↦ ?_
  let embEmb : Word m → X ↪ ShiftSpace m × X := fun w ↦ ⟨fun x ↦ (embedWord w, x), fun _ _ h ↦
    (Prod.mk.inj h).2⟩
  have hembed_inj : ∀ w₁ ∈ wordsOfLength m n, ∀ w₂ ∈ wordsOfLength m n,
      embedWord w₁ = embedWord w₂ → w₁ = w₂ := fun w₁ hw₁ w₂ hw₂ hemb ↦ by
    rw [← shiftWindow_embedWord_reverse hn (mem_wordsOfLength.mp hw₁),
      ← shiftWindow_embedWord_reverse hn (mem_wordsOfLength.mp hw₂), hemb]
  let S : Finset (ShiftSpace m × X) := (wordsOfLength m n).biUnion fun w ↦ (c w).1.map (embEmb w)
  have hS_net : Dynamics.IsDynNetIn F Set.univ (closedDistRel (ε / 2)) (n + 1)
      (S : Set (ShiftSpace m × X)) := by
    refine isDynNetIn_closedDistRel_of_sep fun p hp q hq hpq ↦ ?_
    rcases Finset.mem_biUnion.mp hp with ⟨w₁, hw₁, hp_map⟩
    rcases Finset.mem_map.mp hp_map with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_biUnion.mp hq with ⟨w₂, hw₂, hq_map⟩
    rcases Finset.mem_map.mp hq_map with ⟨x₂, hx₂, rfl⟩
    have hl₁ := mem_wordsOfLength.mp hw₁; have hl₂ := mem_wordsOfLength.mp hw₂
    by_cases hw_eq : w₁ = w₂
    · subst hw_eq
      obtain ⟨w', hw', hdist⟩ := lt_wordDist_iff.mp
        ((c w₁).2 x₁ hx₁ x₂ hx₂ fun h ↦ hpq (congrArg (embEmb w₁) h))
      let idx := w₁.suffixEquiv.symm ⟨w', hw'⟩
      have hidx_eq : w₁.suffixAt idx = w' :=
        congrArg Subtype.val (w₁.suffixEquiv.apply_symm_apply ⟨w', hw'⟩)
      refine ⟨idx.val + 1, by have := idx.isLt; omega, ?_⟩
      change ε < dist ((skewProduct f)^[idx.val + 1] (embedWord w₁, x₁))
        ((skewProduct f)^[idx.val + 1] (embedWord w₁, x₂))
      rw [skewProduct_iterate f (Nat.succ_le_succ (Nat.zero_le idx.val)),
        skewProduct_iterate f (Nat.succ_le_succ (Nat.zero_le idx.val)), Prod.dist_eq]
      refine lt_max_of_lt_right ?_
      have hwin_w₁ := shiftWindow_embedWord_reverse hn hl₁
      have hlen_emb : (shiftWindow (embedWord w₁) 0 ((n : ℤ) - 1) (by omega)).reverse.length =
          n := by rw [Word.length_reverse, length_shiftWindow]; omega
      have hsuf := suffixAt_reverse_shiftWindow (embedWord w₁) (n := n) (k := idx.val + 1)
        (by omega) (by have := idx.isLt; omega) hlen_emb
      have hcast : ∀ (v₁ v₂ : Word m) (_ : v₁ = v₂) (hv₁ : idx.val + 1 - 1 < v₁.length)
          (hv₂ : idx.val < v₂.length),
          v₁.suffixAt ⟨idx.val + 1 - 1, hv₁⟩ = v₂.suffixAt ⟨idx.val, hv₂⟩ := by
        rintro v₁ _ rfl _ _; congr 1
      have hw'_eq :
          (shiftWindow (embedWord w₁) 0 (((idx.val + 1 : ℕ) : ℤ) - 1) (by omega)).reverse = w' := by
        rw [← hsuf, hcast _ _ hwin_w₁ (by omega) idx.isLt]; exact hidx_eq
      rwa [hw'_eq]
    · have hex_j : ∃ j : Fin n, embedWord w₁ (j : ℕ) ≠ embedWord w₂ (j : ℕ) := by
        by_contra hall; push Not at hall; apply hw_eq
        rw [← shiftWindow_embedWord_reverse hn hl₁, ← shiftWindow_embedWord_reverse hn hl₂]
        refine congrArg Word.reverse (shiftWindow_congr (fun i hi0 _ ↦ ?_) rfl rfl)
        have hi_lt : i.toNat < n := by omega
        have hi_eq : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi0
        simpa [hi_eq] using hall ⟨i.toNat, hi_lt⟩
      obtain ⟨j, hj_ne⟩ := hex_j
      refine ⟨j.val, by have := j.isLt; omega, ?_⟩
      change ε < dist ((skewProduct f)^[j.val] (embedWord w₁, x₁))
        ((skewProduct f)^[j.val] (embedWord w₂, x₂))
      rw [Prod.dist_eq, skewProduct_iterate_fst, skewProduct_iterate_fst, dist_shiftSpace_eq]
      refine lt_max_of_lt_left ?_
      have h0_ne : ((bernoulliShift m)^[j.val] (embedWord w₁)) 0 ≠
          ((bernoulliShift m)^[j.val] (embedWord w₂)) 0 := by simpa using hj_ne
      rwa [shiftDist_eq_one_of_zero_ne h0_ne]
  have hdisj : (wordsOfLength m n : Set (Word m)).PairwiseDisjoint
      (fun w ↦ (c w).1.map (embEmb w)) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, hpair⟩
      exact hne (hembed_inj w₁ hw₁ w₂ hw₂ (Prod.mk.inj hpair).1.symm)
  calc C_lb * ∑ w ∈ wordsOfLength m n,
          ∑ x ∈ (c w).1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
      ≤ ∑ w ∈ wordsOfLength m n, ∑ x ∈ (c w).1,
          ENNReal.ofReal (Real.exp (birkhoffSum F g (n + 1) (embEmb w x))) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun x _ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hb := birkhoffSum_skewProduct_succ f φ hn (embedWord w) x
        rw [shiftWindow_embedWord_reverse hn (mem_wordsOfLength.mp hw)] at hb
        change -M + wordBirkhoffSum f φ w x ≤ birkhoffSum F g (n + 1) (embedWord w, x)
        linarith [(abs_le.mp (hM x)).1]
    _ = ∑ p ∈ S, ENNReal.ofReal (Real.exp (birkhoffSum F g (n + 1) p)) := by
        rw [Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_map]
    _ ≤ Dynamics.netPartitionSum F g Set.univ (closedDistRel (ε / 2)) (n + 1) :=
        Dynamics.le_netPartitionSum_of_isDynNetIn hS_net

/-- **Skew-product topological pressure formula**: on a compact metric space `X` with `1 ≤ m`
(`[NeZero m]`), the Bowen–Walters topological pressure of `skewProduct f` with respect to
`skewPotential φ` equals `Real.log m + freeSemigroupPressure f φ`. -/
theorem topologicalPressure_skewProduct {m : ℕ} [NeZero m] {X : Type*} [MetricSpace X]
    [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ)) :
    Dynamics.topologicalPressure (skewProduct f) (skewPotential φ) Set.univ =
      (Real.log m : EReal) + freeSemigroupPressure f φ := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | _
  · have huniv_prod : (Set.univ : Set (ShiftSpace m × X)) = ∅ := Set.eq_empty_of_isEmpty _
    have hspan_zero : ∀ (w : Word m) (ε : ℝ), wordSpanPartitionSum f φ w ε = 0 := fun w ε ↦ by
      rw [← nonpos_iff_eq_zero]
      exact (wordSpanPartitionSum_le (φ := φ) (F := ∅) fun x ↦ hEmpty.elim x).trans_eq (by simp)
    have hpress_bot : freeSemigroupPressure f φ = ⊥ := by
      simp only [freeSemigroupPressure, semigroupSpanPressureEps, semigroupSpanPartitionSum,
        hspan_zero, Finset.sum_const_zero, mul_zero, ← Pi.zero_def, expGrowthSup_zero, iSup_bot]
    rw [huniv_prod, Dynamics.topologicalPressure_empty, hpress_bot, EReal.add_bot]
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous φ
  rw [freeSemigroupPressure_eq_sep f φ]
  let F := skewProduct f; let g := skewPotential (m := m) φ
  apply le_antisymm
  · rw [Dynamics.topologicalPressure_def]
    refine iSup₂_le fun U hU ↦ ?_
    obtain ⟨ε₀, hε₀, hball_U⟩ := Metric.mem_uniformity_dist.mp hU
    let ε : ℝ := ε₀ / 2; have hε : 0 < ε := half_pos hε₀
    obtain ⟨s₀, _, hcov⟩ := isCompact_univ.elim_nhds_subcover (fun z : X ↦ Metric.ball z (ε / 2))
      fun z _ ↦ Metric.ball_mem_nhds z (half_pos hε)
    choose cell hcell_mem hcell_ball using fun x : X ↦
      Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    obtain ⟨C, hC_lt⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hC : ((2 : ℝ) ^ C)⁻¹ ≤ ε := le_of_lt (by simpa [one_div, inv_pow] using hC_lt)
    have hK_ne_top : ENNReal.ofReal (Real.exp M) * (s₀.card : ℝ≥0∞) *
        (m : ℝ≥0∞) ^ (2 * C + 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))
    have hle : Dynamics.netPressureEntourage F g Set.univ (closedDistRel ε) ≤
        (Real.log m : EReal) + semigroupSepPressureEps f φ ε := by
      rw [Dynamics.netPressureEntourage_def, semigroupSepPressureEps,
        ← expGrowthSup_add_one (Dynamics.netPartitionSum F g Set.univ (closedDistRel ε)),
        ← expGrowthSup_nat_pow_mul (fun n ↦ semigroupSepPartitionSum f φ n ε)]
      refine expGrowthSup_le_of_eventually_le hK_ne_top ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact netPartitionSum_skewProduct_le f φ hε hM s₀ cell hcell_mem hcell_ball hC hn
    exact (Dynamics.netPressureEntourage_antitone F g Set.univ
      (fun _ hp ↦ hball_U (lt_of_le_of_lt hp (half_lt_self hε₀)))).trans <| hle.trans
      (add_le_add_right
        (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ semigroupSepPressureEps f φ r) ε hε) _)
  · rw [ereal_coe_add_le_iff]
    refine iSup₂_le fun ε₀ hε₀ ↦ ?_
    rw [← ereal_coe_add_le_iff]
    let ε : ℝ := min ε₀ (1 / 4)
    have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
    have hε_lt : ε < 1 := (min_le_right ε₀ (1 / 4)).trans_lt (by norm_num)
    have hC_lb_pos : ENNReal.ofReal (Real.exp (-M)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    have hle_eps : (Real.log m : EReal) + semigroupSepPressureEps f φ ε ≤
        Dynamics.netPressureEntourage F g Set.univ (closedDistRel (ε / 2)) := by
      rw [Dynamics.netPressureEntourage_def, semigroupSepPressureEps,
        ← expGrowthSup_add_one (Dynamics.netPartitionSum F g Set.univ (closedDistRel (ε / 2))),
        ← expGrowthSup_nat_pow_mul (fun n ↦ semigroupSepPartitionSum f φ n ε)]
      refine expGrowthSup_of_eventually_ge hC_lb_pos ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_netPartitionSum_skewProduct f φ hε_lt hM hn
    exact (add_le_add_right (semigroupSepPressureEps_antitone f φ (min_le_left _ _)) _).trans <|
      hle_eps.trans
        (Dynamics.netPressureEntourage_le_topologicalPressure F g Set.univ
          (closedDistRel_mem_uniformity (half_pos hε_pos)))

/-- When `m = 1`, the free semigroup topological pressure of `f : Fin 1 → X → X` coincides with
the single-map Bowen–Walters pressure `Dynamics.topologicalPressure (f 0) φ Set.univ`. -/
theorem freeSemigroupPressure_fin_one {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : Fin 1 → X → X) (φ : C(X, ℝ)) :
    freeSemigroupPressure f φ = Dynamics.topologicalPressure (f 0) φ Set.univ := by
  let ω₀ : ShiftSpace 1 := ⟨fun _ ↦ 0⟩
  have hsub : ∀ ω : ShiftSpace 1, ω = ω₀ := fun _ ↦
    ShiftSpace.ext (funext fun _ ↦ Subsingleton.elim _ _)
  let e : X ≃ᵤ ShiftSpace 1 × X :=
    { toFun := fun x ↦ (ω₀, x)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext (hsub p.1).symm rfl
      uniformContinuous_toFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {a b} h ↦ by
          rwa [Prod.dist_eq, dist_shiftSpace_eq, shiftDist_self, max_eq_right dist_nonneg]⟩
      uniformContinuous_invFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {p q} h ↦ (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_lt
          (by rwa [← Prod.dist_eq])⟩ }
  have hsemiconj : Function.Semiconj e (f 0) (skewProduct f) := fun _ ↦ Prod.ext (hsub _) rfl
  have himg : (e : X → ShiftSpace 1 × X) '' Set.univ = Set.univ :=
    Set.image_univ.trans e.surjective.range_eq
  have hskew := topologicalPressure_skewProduct f φ
  rw [Nat.cast_one, Real.log_one, EReal.coe_zero, zero_add] at hskew
  rw [← hskew, ← himg, e.topologicalPressure_image hsemiconj (skewPotential φ) Set.univ]
  rfl

end SkewProduct

end Papers.arxiv_2012_15457
