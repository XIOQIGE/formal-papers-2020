module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Achieving positive
   rates with predetermined dictionaries", arXiv:2012.10897 (v1),
   https://arxiv.org/abs/2012.10897v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Binary Channels with Predetermined Dictionaries: Definitions and Deterministic Tools

This module formalizes the binary channel model with bit substitutions and erasures, error
probabilities, dictionary-achievable rates, Gilbert-Varshamov packing inside arbitrary finite
dictionaries, and the two-stage minimum-Hamming-distance plus erasure-extension decoder.

## Main declarations
* `binaryChannelCorrupt`: binary channel with bit substitutions and erasures (`Option (Fin 2)`).
* `substCount`, `erasureCount`: counts of substituted and erased positions in a noise vector.
* `expectedSubst`, `expectedErasures`: expected numbers of substitutions and erasures.
* `binaryChannelError`: worst-case decoding error probability over a nonempty code.
* `IsDictionaryAchievableRate`: achievable communication rates using predetermined dictionaries.
* `exists_code_gilbert_subset`, `exists_code_gilbert_binary_entropy_bound`: Gilbert-Varshamov
  distance-`d` packing inside arbitrary finite dictionaries and its binary-entropy size bound.
* `reduceWord`, `twoStageDecoder`, `twoStageDecoder_correct`: two-stage substitution-then-erasure
  decoder and its deterministic error-correction guarantee when `2 * T_f + T_e < d`.
-/

public section

namespace Papers.arxiv_2012_10897

open MeasureTheory Filter

/-! ### Binary channel with bit substitutions and erasures -/

section BinaryChannelModel

/-- Output of the binary channel with bit substitutions (`some 1`) and erasures (`none`)
when transmitting `x : Fin n → Fin 2` under noise pattern `w : Fin n → Option (Fin 2)`. -/
def binaryChannelCorrupt {n : ℕ} (x : Fin n → Fin 2)
    (w : Fin n → Option (Fin 2)) : Fin n → Option (Fin 2) :=
  fun i ↦ (w i).map fun a ↦ if a = 0 then x i else 1 - x i

/-- Definitional expansion of `binaryChannelCorrupt`. -/
theorem binaryChannelCorrupt_def {n : ℕ} (x : Fin n → Fin 2)
    (w : Fin n → Option (Fin 2)) :
    binaryChannelCorrupt x w =
      fun i ↦ (w i).map fun a ↦ if a = 0 then x i else 1 - x i := by rfl

/-- Coordinatewise evaluation of `binaryChannelCorrupt`. -/
@[simp] theorem binaryChannelCorrupt_apply {n : ℕ} (x : Fin n → Fin 2)
    (w : Fin n → Option (Fin 2)) (i : Fin n) :
    binaryChannelCorrupt x w i = (w i).map fun a ↦ if a = 0 then x i else 1 - x i := by rfl

/-- When the noise coordinate is `some 0`, the channel preserves the input bit. -/
theorem binaryChannelCorrupt_apply_zero {n : ℕ} (x : Fin n → Fin 2)
    {w : Fin n → Option (Fin 2)} {i : Fin n} (hw : w i = some 0) :
    binaryChannelCorrupt x w i = some (x i) := by
  simp [hw]

/-- When the noise coordinate is `some 1`, the channel flips the input bit. -/
theorem binaryChannelCorrupt_apply_one {n : ℕ} (x : Fin n → Fin 2)
    {w : Fin n → Option (Fin 2)} {i : Fin n} (hw : w i = some 1) :
    binaryChannelCorrupt x w i = some (1 - x i) := by
  simp [hw]

/-- When the noise coordinate is `none`, the channel outputs an erasure `none`. -/
theorem binaryChannelCorrupt_apply_none {n : ℕ} (x : Fin n → Fin 2)
    {w : Fin n → Option (Fin 2)} {i : Fin n} (hw : w i = none) :
    binaryChannelCorrupt x w i = none := by
  simp [hw]

/-- A coordinate of the channel output is non-erased if and only if the noise coordinate is
non-erased. -/
theorem isSome_binaryChannelCorrupt_apply {n : ℕ} (x : Fin n → Fin 2)
    (w : Fin n → Option (Fin 2)) (i : Fin n) :
    (binaryChannelCorrupt x w i).isSome = (w i).isSome := by
  simp

/-- A coordinate of the channel output is `none` if and only if the noise coordinate is `none`. -/
theorem binaryChannelCorrupt_apply_eq_none_iff {n : ℕ} (x : Fin n → Fin 2)
    (w : Fin n → Option (Fin 2)) (i : Fin n) :
    binaryChannelCorrupt x w i = none ↔ w i = none := by
  simp

/-- A binary channel output map is measurable in the noise sequence whenever each noise coordinate
is measurable. -/
@[fun_prop] theorem measurable_binaryChannelCorrupt {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (x : Fin n → Fin 2) {W : ℕ → Ω → Option (Fin 2)}
    (hW : ∀ i, Measurable (W i)) :
    Measurable fun ω ↦ binaryChannelCorrupt x (fun i : Fin n ↦ W i.1 ω) := by
  rw [measurable_pi_iff]
  intro i
  have hcoord :
      (fun ω ↦ binaryChannelCorrupt x (fun j : Fin n ↦ W j.1 ω) i) =
        (fun z : Option (Fin 2) ↦ z.map fun a ↦ if a = 0 then x i else 1 - x i) ∘
          W i.1 := by
    ext ω
    simp [Function.comp_apply]
  rw [hcoord]
  refine Measurable.comp ?_ (hW i.1)
  rw [Option.measurable_iff]
  exact measurable_from_top

/-- Number of bit substitutions (`some 1`) in a noise vector `w : Fin n → Option (Fin 2)`. -/
def substCount {n : ℕ} (w : Fin n → Option (Fin 2)) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = some 1).card

/-- Definitional expansion of `substCount`. -/
theorem substCount_def {n : ℕ} (w : Fin n → Option (Fin 2)) :
    substCount w = (Finset.univ.filter fun i ↦ w i = some 1).card := by rfl

/-- Expression of `substCount w` as a sum of `{0, 1}` indicators. -/
theorem substCount_eq_sum {n : ℕ} (w : Fin n → Option (Fin 2)) :
    substCount w = ∑ i : Fin n, if w i = some 1 then 1 else 0 := by
  rw [substCount_def, Finset.card_filter]

/-- Real-valued expression of `substCount w` as a sum of `{0, 1}` indicators. -/
theorem substCount_cast_eq_sum {n : ℕ} (w : Fin n → Option (Fin 2)) :
    (substCount w : ℝ) = ∑ i : Fin n, if w i = some 1 then (1 : ℝ) else 0 := by
  rw [substCount_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Number of erasures (`none`) in a noise vector `w : Fin n → Option (Fin 2)`. -/
def erasureCount {n : ℕ} (w : Fin n → Option (Fin 2)) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = none).card

/-- Definitional expansion of `erasureCount`. -/
theorem erasureCount_def {n : ℕ} (w : Fin n → Option (Fin 2)) :
    erasureCount w = (Finset.univ.filter fun i ↦ w i = none).card := by rfl

/-- Expression of `erasureCount w` as a sum of `{0, 1}` indicators. -/
theorem erasureCount_eq_sum {n : ℕ} (w : Fin n → Option (Fin 2)) :
    erasureCount w = ∑ i : Fin n, if w i = none then 1 else 0 := by
  rw [erasureCount_def, Finset.card_filter]

/-- Real-valued expression of `erasureCount w` as a sum of `{0, 1}` indicators. -/
theorem erasureCount_cast_eq_sum {n : ℕ} (w : Fin n → Option (Fin 2)) :
    (erasureCount w : ℝ) = ∑ i : Fin n, if w i = none then (1 : ℝ) else 0 := by
  rw [erasureCount_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Expected number of bit substitutions over the first `n` coordinates. -/
def expectedSubst (p_f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, p_f i

/-- Definitional expansion of `expectedSubst`. -/
theorem expectedSubst_def (p_f : ℕ → ℝ) (n : ℕ) :
    expectedSubst p_f n = ∑ i ∈ Finset.range n, p_f i := by rfl

/-- Expected substitutions over length `0` is `0`. -/
@[simp] theorem expectedSubst_zero (p_f : ℕ → ℝ) : expectedSubst p_f 0 = 0 := by
  simp [expectedSubst_def]

/-- Inductive recurrence for `expectedSubst`. -/
@[simp] theorem expectedSubst_succ (p_f : ℕ → ℝ) (n : ℕ) :
    expectedSubst p_f (n + 1) = expectedSubst p_f n + p_f n := by
  simp [expectedSubst_def, Finset.sum_range_succ]

/-- Expected substitutions are non-negative when coordinate substitution probabilities are
non-negative. -/
theorem expectedSubst_nonneg {p_f : ℕ → ℝ} (hp : ∀ i, 0 ≤ p_f i) (n : ℕ) :
    0 ≤ expectedSubst p_f n := by
  rw [expectedSubst_def]
  exact Finset.sum_nonneg fun i _ ↦ hp i

/-- Expected number of bit erasures over the first `n` coordinates. -/
def expectedErasures (p_e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, p_e i

/-- Definitional expansion of `expectedErasures`. -/
theorem expectedErasures_def (p_e : ℕ → ℝ) (n : ℕ) :
    expectedErasures p_e n = ∑ i ∈ Finset.range n, p_e i := by rfl

/-- Expected erasures over length `0` is `0`. -/
@[simp] theorem expectedErasures_zero (p_e : ℕ → ℝ) : expectedErasures p_e 0 = 0 := by
  simp [expectedErasures_def]

/-- Inductive recurrence for `expectedErasures`. -/
@[simp] theorem expectedErasures_succ (p_e : ℕ → ℝ) (n : ℕ) :
    expectedErasures p_e (n + 1) = expectedErasures p_e n + p_e n := by
  simp [expectedErasures_def, Finset.sum_range_succ]

/-- Expected erasures are non-negative when coordinate erasure probabilities are non-negative. -/
theorem expectedErasures_nonneg {p_e : ℕ → ℝ} (hp : ∀ i, 0 ≤ p_e i) (n : ℕ) :
    0 ≤ expectedErasures p_e n := by
  rw [expectedErasures_def]
  exact Finset.sum_nonneg fun i _ ↦ hp i

/-- Worst-case decoding error probability `q(C, g)` for a nonempty binary code `C` and decoder
`g : (Fin n → Option (Fin 2)) → C` over the channel `binaryChannelCorrupt`. -/
noncomputable def binaryChannelError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (n : ℕ) (C : Finset (Fin n → Fin 2))
    (hC : C.Nonempty) (g : (Fin n → Option (Fin 2)) → C) : ℝ :=
  C.sup' hC fun x ↦
    P.real {ω | (g (binaryChannelCorrupt x (fun i : Fin n ↦ W i.1 ω)) : Fin n → Fin 2) ≠ x}

/-- Definitional expansion of `binaryChannelError`. -/
theorem binaryChannelError_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (n : ℕ) (C : Finset (Fin n → Fin 2))
    (hC : C.Nonempty) (g : (Fin n → Option (Fin 2)) → C) :
    binaryChannelError P W n C hC g =
      C.sup' hC fun x ↦
        P.real {ω | (g (binaryChannelCorrupt x (fun i : Fin n ↦ W i.1 ω)) :
          Fin n → Fin 2) ≠ x} := by rfl

/-- The worst-case decoding error probability `binaryChannelError` is non-negative. -/
theorem binaryChannelError_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (n : ℕ) (C : Finset (Fin n → Fin 2))
    (hC : C.Nonempty) (g : (Fin n → Option (Fin 2)) → C) :
    0 ≤ binaryChannelError P W n C hC g := by
  rw [binaryChannelError_def]
  obtain ⟨x, hx⟩ := hC
  exact le_trans MeasureTheory.measureReal_nonneg
    (Finset.le_sup' (fun y ↦ P.real {ω |
      (g (binaryChannelCorrupt y (fun i : Fin n ↦ W i.1 ω)) : Fin n → Fin 2) ≠ y}) hx)

/-- Pointwise bound by `binaryChannelError` for every codeword in `C`. -/
theorem le_binaryChannelError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (n : ℕ) {C : Finset (Fin n → Fin 2)}
    (hC : C.Nonempty) (g : (Fin n → Option (Fin 2)) → C)
    {x : Fin n → Fin 2} (hx : x ∈ C) :
    P.real {ω | (g (binaryChannelCorrupt x (fun i : Fin n ↦ W i.1 ω)) : Fin n → Fin 2) ≠ x} ≤
      binaryChannelError P W n C hC g := by
  rw [binaryChannelError_def]
  exact Finset.le_sup' (fun y ↦ P.real {ω |
    (g (binaryChannelCorrupt y (fun i : Fin n ↦ W i.1 ω)) : Fin n → Fin 2) ≠ y}) hx

/-- Characterization of `binaryChannelError P W n C hC g ≤ r`. -/
theorem binaryChannelError_le_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (n : ℕ) (C : Finset (Fin n → Fin 2))
    (hC : C.Nonempty) (g : (Fin n → Option (Fin 2)) → C) {r : ℝ} :
    binaryChannelError P W n C hC g ≤ r ↔
      ∀ x ∈ C,
        P.real {ω | (g (binaryChannelCorrupt x (fun i : Fin n ↦ W i.1 ω)) :
          Fin n → Fin 2) ≠ x} ≤ r := by
  rw [binaryChannelError_def, Finset.sup'_le_iff]

/-- Characterization of `binaryChannelError P W n C hC g < r`. -/
theorem binaryChannelError_lt_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (n : ℕ) (C : Finset (Fin n → Fin 2))
    (hC : C.Nonempty) (g : (Fin n → Option (Fin 2)) → C) {r : ℝ} :
    binaryChannelError P W n C hC g < r ↔
      ∀ x ∈ C,
        P.real {ω | (g (binaryChannelCorrupt x (fun i : Fin n ↦ W i.1 ω)) :
          Fin n → Fin 2) ≠ x} < r := by
  rw [binaryChannelError_def, Finset.sup'_lt_iff]

/-- Rate `R > 0` is achievable using the sequence of predetermined dictionaries `D`:
each dictionary `D n` (`n ≥ 1`) has size at least `2 ^ (n * R)`, and for every `ε > 0` and all
sufficiently large `n` there is a code `C ⊆ D n` of size `⌈2 ^ (n * R)⌉` and a decoder `g`
with worst-case error probability strictly less than `ε`. -/
def IsDictionaryAchievableRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (D : ∀ n, Finset (Fin n → Fin 2)) (R : ℝ) : Prop :=
  0 < R ∧
    (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ ((n : ℝ) * R) ≤ ((D n).card : ℝ)) ∧
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      ∃ (C : Finset (Fin n → Fin 2)) (hC : C.Nonempty)
        (g : (Fin n → Option (Fin 2)) → C),
        C ⊆ D n ∧ C.card = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ∧
          binaryChannelError P W n C hC g < ε

/-- Definitional expansion of `IsDictionaryAchievableRate`. -/
theorem isDictionaryAchievableRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (D : ∀ n, Finset (Fin n → Fin 2)) (R : ℝ) :
    IsDictionaryAchievableRate P W D R =
      (0 < R ∧
        (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ ((n : ℝ) * R) ≤ ((D n).card : ℝ)) ∧
        ∀ ε > 0, ∀ᶠ n in Filter.atTop,
          ∃ (C : Finset (Fin n → Fin 2)) (hC : C.Nonempty)
            (g : (Fin n → Option (Fin 2)) → C),
            C ⊆ D n ∧ C.card = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ∧
              binaryChannelError P W n C hC g < ε) := by rfl

/-- Characterization of `IsDictionaryAchievableRate`. -/
@[simp] theorem isDictionaryAchievableRate_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (D : ∀ n, Finset (Fin n → Fin 2)) (R : ℝ) :
    IsDictionaryAchievableRate P W D R ↔
      0 < R ∧
        (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ ((n : ℝ) * R) ≤ ((D n).card : ℝ)) ∧
        ∀ ε > 0, ∀ᶠ n in Filter.atTop,
          ∃ (C : Finset (Fin n → Fin 2)) (hC : C.Nonempty)
            (g : (Fin n → Option (Fin 2)) → C),
            C ⊆ D n ∧ C.card = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ∧
              binaryChannelError P W n C hC g < ε := by rfl

/-- Unrestricted rate achievability on binary channels (`D n = Finset.univ` for every `n`,
Section 2). -/
def IsBinaryAchievableRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (R : ℝ) : Prop :=
  IsDictionaryAchievableRate P W (fun _ ↦ Finset.univ) R

/-- Definitional expansion of `IsBinaryAchievableRate`. -/
theorem isBinaryAchievableRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (R : ℝ) :
    IsBinaryAchievableRate P W R =
      IsDictionaryAchievableRate P W (fun _ ↦ Finset.univ) R := by rfl

/-- Characterization of `IsBinaryAchievableRate`. -/
@[simp] theorem isBinaryAchievableRate_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → Option (Fin 2)) (R : ℝ) :
    IsBinaryAchievableRate P W R ↔
      0 < R ∧
        ∀ ε > 0, ∀ᶠ n in Filter.atTop,
          ∃ (C : Finset (Fin n → Fin 2)) (hC : C.Nonempty)
            (g : (Fin n → Option (Fin 2)) → C),
            C.card = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ∧
              binaryChannelError P W n C hC g < ε := by
  rw [isBinaryAchievableRate_def, isDictionaryAchievableRate_iff]
  refine ⟨fun ⟨hR, _, hach⟩ ↦ ⟨hR, fun ε hε ↦ (hach ε hε).mono fun n ⟨C, hC, g, _, hcard, herr⟩ ↦
      ⟨C, hC, g, hcard, herr⟩⟩,
    fun ⟨hR, hach⟩ ↦ ⟨hR, fun n _ ↦ ?_, fun ε hε ↦ (hach ε hε).mono fun n ⟨C, hC, g, hcard, herr⟩ ↦
      ⟨C, hC, g, Finset.subset_univ C, hcard, herr⟩⟩⟩
  have hR_le : R ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨m, hm_ach, hm1⟩ := ((hach 1 zero_lt_one).and (Filter.eventually_ge_atTop 1)).exists
    rcases hm_ach with ⟨C, _, _, hcard, _⟩
    have hle_univ : C.card ≤ (Finset.univ : Finset (Fin m → Fin 2)).card :=
      Finset.card_le_univ C
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle_univ
    have hpow_gt : (2 : ℝ) ^ m < (2 : ℝ) ^ ((m : ℝ) * R) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    have hceil_gt : (2 : ℝ) ^ m < (C.card : ℝ) :=
      hpow_gt.trans_le (hcard ▸ Nat.le_ceil _)
    have hcard_le_real : (C.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hle_univ
    linarith
  calc (2 : ℝ) ^ ((n : ℝ) * R)
      ≤ (2 : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ = (2 : ℝ) ^ n := Real.rpow_natCast _ n
    _ = ((Finset.univ : Finset (Fin n → Fin 2)).card : ℝ) := by
        simp [Finset.card_univ, Fintype.card_fin]

end BinaryChannelModel

/-! ### Gilbert-Varshamov packing inside arbitrary finite dictionaries -/

section GilbertPacking

/-- **Gilbert-Varshamov packing on a finite dictionary**: every nonempty dictionary
`D ⊆ Fin n → α` contains a nonempty code `C ⊆ D` with pairwise Hamming distance at least `d`
whose cardinality satisfies `D.card ≤ C.card * hammingBallVolume (Fintype.card α) n (d - 1)`. -/
theorem exists_code_gilbert_subset {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (D : Finset (Fin n → α)) (hD : D.Nonempty) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C ⊆ D, C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      D.card ≤ C.card * TauCeti.hammingBallVolume (Fintype.card α) n (d - 1) := by
  classical
  let fam : Finset (Finset (Fin n → α)) :=
    D.powerset.filter fun S ↦ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y
  obtain ⟨x₀, hx₀⟩ := hD
  have hsing : ({x₀} : Finset (Fin n → α)) ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx₀),
      fun x hx y hy hne ↦ ?_⟩
    exact False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
  obtain ⟨C, hC_mem, hC_max⟩ := fam.exists_max_image Finset.card ⟨{x₀}, hsing⟩
  have hC_sub : C ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hC_mem).1
  have hC_dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y :=
    (Finset.mem_filter.mp hC_mem).2
  have hC_ne : C.Nonempty := by
    have hcard := hC_max {x₀} hsing
    rw [Finset.card_singleton] at hcard
    exact Finset.card_pos.mp hcard
  have hcover : D ⊆ C.biUnion fun x ↦ TauCeti.hammingBall x (d - 1) := by
    intro y hyD
    by_contra hy_not
    simp only [Finset.mem_biUnion, TauCeti.mem_hammingBall, not_exists, not_and, not_le] at hy_not
    have hyC : y ∉ C := fun hyC ↦ by
      have hlt := hy_not y hyC
      rw [hammingDist_self] at hlt
      omega
    have hins : insert y C ∈ fam := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hyD, hC_sub⟩),
          fun u hu v hv huv ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huC <;>
        rcases Finset.mem_insert.mp hv with rfl | hvC
      · exact False.elim (huv rfl)
      · have hlt := hy_not v hvC
        rw [hammingDist_comm] at hlt
        omega
      · have hlt := hy_not u huC
        omega
      · exact hC_dist u huC v hvC huv
    have hle := hC_max (insert y C) hins
    rw [Finset.card_insert_of_notMem hyC] at hle
    omega
  refine ⟨C, hC_sub, hC_ne, hC_dist, ?_⟩
  calc D.card
      ≤ (C.biUnion fun x ↦ TauCeti.hammingBall x (d - 1)).card := Finset.card_le_card hcover
    _ ≤ ∑ x ∈ C, (TauCeti.hammingBall x (d - 1)).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ C, TauCeti.hammingBallVolume (Fintype.card α) n (d - 1) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [TauCeti.card_hammingBall, Fintype.card_fin]
    _ = C.card * TauCeti.hammingBallVolume (Fintype.card α) n (d - 1) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **Binary-entropy Gilbert-Varshamov size bound on a finite binary dictionary**:
for a nonempty dictionary `D ⊆ Fin n → Fin 2` (`1 ≤ n`) and distance `d ≥ 1` with
`(d - 1) / n ≤ 1 / 2`, there exists a nonempty code `C ⊆ D` with pairwise Hamming distance
at least `d` satisfying `D.card ≤ C.card * 2 ^ (n * qaryEntropyBase 2 ((d - 1) / n))`. -/
theorem exists_code_gilbert_binary_entropy_bound {n : ℕ} (hn : 1 ≤ n)
    (D : Finset (Fin n → Fin 2)) (hD : D.Nonempty) {d : ℕ} (hd : 1 ≤ d)
    (hdr : ((d - 1 : ℕ) : ℝ) / n ≤ 1 / 2) :
    ∃ C ⊆ D, C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      (D.card : ℝ) ≤ (C.card : ℝ) *
        (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / n)) := by
  obtain ⟨C, hCD, hCne, hdist, hcard⟩ := exists_code_gilbert_subset D hD hd
  refine ⟨C, hCD, hCne, hdist, ?_⟩
  have hcardR : (D.card : ℝ) ≤
      (C.card : ℝ) * (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) := by
    have hcard' : D.card ≤ C.card * TauCeti.hammingBallVolume 2 n (d - 1) := by
      simpa [Fintype.card_fin] using hcard
    exact_mod_cast hcard'
  have hvol := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (n := n)
    (r := d - 1) (by decide) hn (by norm_num at hdr ⊢; exact hdr)
  exact hcardR.trans (mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg _))

end GilbertPacking

/-! ### Two-stage substitution-then-erasure decoder -/

section TwoStageDecoder

/-- Reduction of a binary codeword `x : Fin n → Fin 2` to the non-erased coordinates of a
received word `y : Fin n → Option (Fin 2)`. Erased coordinates (`y i = none`) map to `none`,
and non-erased coordinates map to `some (x i)`. -/
def reduceWord {n : ℕ} (x : Fin n → Fin 2) (y : Fin n → Option (Fin 2)) :
    Fin n → Option (Fin 2) :=
  fun i ↦ if (y i).isSome then some (x i) else none

/-- Definitional expansion of `reduceWord`. -/
theorem reduceWord_def {n : ℕ} (x : Fin n → Fin 2) (y : Fin n → Option (Fin 2)) :
    reduceWord x y = fun i ↦ if (y i).isSome then some (x i) else none := by rfl

/-- Coordinatewise evaluation of `reduceWord`. -/
@[simp] theorem reduceWord_apply {n : ℕ} (x : Fin n → Fin 2)
    (y : Fin n → Option (Fin 2)) (i : Fin n) :
    reduceWord x y i = if (y i).isSome then some (x i) else none := by rfl

/-- On an erased coordinate `y i = none`, `reduceWord x y` takes value `none`. -/
theorem reduceWord_apply_of_eq_none {n : ℕ} (x : Fin n → Fin 2)
    {y : Fin n → Option (Fin 2)} {i : Fin n} (hy : y i = none) :
    reduceWord x y i = none := by
  simp [hy]

/-- On a non-erased coordinate `(y i).isSome`, `reduceWord x y` takes value `some (x i)`. -/
theorem reduceWord_apply_of_isSome {n : ℕ} (x : Fin n → Fin 2)
    {y : Fin n → Option (Fin 2)} {i : Fin n} (hy : (y i).isSome) :
    reduceWord x y i = some (x i) := by
  simp [hy]

/-- Two-stage decoder for a nonempty binary code `C`:
stage 1 collects the reduced words in `{reduceWord c y | c ∈ C}` minimizing Hamming distance to
`y`, requiring a unique minimizer `z_red`; stage 2 collects all `c ∈ C` with
`reduceWord c y = z_red`, outputting the unique match when one exists and a fallback codeword in
`C` otherwise. -/
noncomputable def twoStageDecoder {n : ℕ} (C : Finset (Fin n → Fin 2)) (hC : C.Nonempty)
    (y : Fin n → Option (Fin 2)) : C :=
  let Cred : Finset (Fin n → Option (Fin 2)) := C.image fun c ↦ reduceWord c y
  let S : Finset (Fin n → Option (Fin 2)) :=
    Cred.filter fun z ↦ ∀ w ∈ Cred, hammingDist z y ≤ hammingDist w y
  if hS : S.card = 1 then
    let zred : Fin n → Option (Fin 2) := (Finset.card_pos.mp (by omega : 0 < S.card)).choose
    let Se : Finset (Fin n → Fin 2) := C.filter fun c ↦ reduceWord c y = zred
    if hSe : Se.card = 1 then
      let hSe_ne : Se.Nonempty := Finset.card_pos.mp (by omega : 0 < Se.card)
      ⟨hSe_ne.choose, (Finset.mem_filter.mp hSe_ne.choose_spec).1⟩
    else ⟨hC.choose, hC.choose_spec⟩
  else ⟨hC.choose, hC.choose_spec⟩

/-- Definitional expansion of `twoStageDecoder`. -/
theorem twoStageDecoder_def {n : ℕ} (C : Finset (Fin n → Fin 2)) (hC : C.Nonempty)
    (y : Fin n → Option (Fin 2)) :
    twoStageDecoder C hC y =
      (let Cred : Finset (Fin n → Option (Fin 2)) := C.image fun c ↦ reduceWord c y
      let S : Finset (Fin n → Option (Fin 2)) :=
        Cred.filter fun z ↦ ∀ w ∈ Cred, hammingDist z y ≤ hammingDist w y
      if hS : S.card = 1 then
        let zred : Fin n → Option (Fin 2) := (Finset.card_pos.mp (by omega : 0 < S.card)).choose
        let Se : Finset (Fin n → Fin 2) := C.filter fun c ↦ reduceWord c y = zred
        if hSe : Se.card = 1 then
          let hSe_ne : Se.Nonempty := Finset.card_pos.mp (by omega : 0 < Se.card)
          ⟨hSe_ne.choose, (Finset.mem_filter.mp hSe_ne.choose_spec).1⟩
        else ⟨hC.choose, hC.choose_spec⟩
      else ⟨hC.choose, hC.choose_spec⟩) := by rfl

private lemma hammingDist_reduceWord_corrupt {n : ℕ} (x : Fin n → Fin 2)
    (w : Fin n → Option (Fin 2)) :
    hammingDist (reduceWord x (binaryChannelCorrupt x w)) (binaryChannelCorrupt x w) =
      substCount w := by
  rw [hammingDist, substCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, reduceWord_apply,
    binaryChannelCorrupt_apply]
  rcases w i with _ | a
  · simp
  · fin_cases a
    · simp
    · simp only [Option.map_some, Option.isSome_some, ↓reduceIte, ne_eq, Option.some.injEq]
      have hne : ∀ b : Fin 2, b ≠ 1 - b := by decide
      simp [hne (x i)]

private lemma hammingDist_le_hammingDist_reduceWord_add_erasureCount {n : ℕ}
    (c x : Fin n → Fin 2) (w : Fin n → Option (Fin 2)) :
    hammingDist c x ≤
      hammingDist (reduceWord c (binaryChannelCorrupt x w))
        (reduceWord x (binaryChannelCorrupt x w)) + erasureCount w := by
  rw [hammingDist, hammingDist, erasureCount_def]
  refine le_trans (Finset.card_le_card (t :=
      (Finset.univ.filter fun i ↦
        reduceWord c (binaryChannelCorrupt x w) i ≠
          reduceWord x (binaryChannelCorrupt x w) i) ∪
        (Finset.univ.filter fun i ↦ w i = none)) ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    reduceWord_apply, isSome_binaryChannelCorrupt_apply, ne_eq] at hi ⊢
  rcases hwi : w i with _ | a
  · right; rfl
  · left; simp [hi]

/-- **Deterministic correctness of the two-stage decoder**: if a nonempty code `C` has pairwise
Hamming distance at least `d`, `x ∈ C`, and the noise pattern `w` satisfies
`2 * substCount w + erasureCount w < d`, then `twoStageDecoder` recovers `x` exactly from
`binaryChannelCorrupt x w`. -/
theorem twoStageDecoder_correct {n d : ℕ} {C : Finset (Fin n → Fin 2)} (hC : C.Nonempty)
    (hdist : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d ≤ hammingDist a b)
    {x : Fin n → Fin 2} (hx : x ∈ C) {w : Fin n → Option (Fin 2)}
    (hw : 2 * substCount w + erasureCount w < d) :
    (twoStageDecoder C hC (binaryChannelCorrupt x w) : Fin n → Fin 2) = x := by
  set y : Fin n → Option (Fin 2) := binaryChannelCorrupt x w
  set Cred : Finset (Fin n → Option (Fin 2)) := C.image fun c ↦ reduceWord c y
  set S : Finset (Fin n → Option (Fin 2)) :=
    Cred.filter fun z ↦ ∀ u ∈ Cred, hammingDist z y ≤ hammingDist u y
  have hxy : hammingDist (reduceWord x y) y = substCount w :=
    hammingDist_reduceWord_corrupt x w
  have hstrict : ∀ c ∈ C, c ≠ x →
      hammingDist (reduceWord x y) y < hammingDist (reduceWord c y) y := by
    intro c hc hne
    have hcx : d ≤ hammingDist c x := hdist c hc x hx hne
    have hle1 : hammingDist c x ≤
        hammingDist (reduceWord c y) (reduceWord x y) + erasureCount w :=
      hammingDist_le_hammingDist_reduceWord_add_erasureCount c x w
    have htri : hammingDist (reduceWord c y) (reduceWord x y) ≤
        hammingDist (reduceWord c y) y + hammingDist y (reduceWord x y) :=
      hammingDist_triangle _ _ _
    rw [hammingDist_comm y (reduceWord x y), hxy] at htri
    omega
  have hS_eq : S = {reduceWord x y} := by
    ext z
    simp only [Finset.mem_singleton, Finset.mem_filter, Cred, S, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, hmin⟩
      have hle := hmin (reduceWord x y) ⟨x, hx, rfl⟩
      by_contra hne
      have hcne : c ≠ x := fun h ↦ hne (by rw [h])
      exact (hstrict c hc hcne).not_ge hle
    · rintro rfl
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro u ⟨c, hc, rfl⟩
      by_cases hcx : c = x
      · rw [hcx]
      · exact (hstrict c hc hcx).le
  have hS_card : S.card = 1 := by
    rw [hS_eq, Finset.card_singleton]
  have hzred : ∀ hne : S.Nonempty, hne.choose = reduceWord x y := fun hne ↦
    Finset.mem_singleton.mp ((Finset.ext_iff.mp hS_eq _).mp hne.choose_spec)
  have hSe_eq : ∀ hne : S.Nonempty, (C.filter fun c ↦ reduceWord c y = hne.choose) = {x} := by
    intro hne
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton, hzred hne]
    constructor
    · rintro ⟨hc, hred⟩
      by_contra hne_c
      have hlt := hstrict c hc hne_c
      rw [hred] at hlt
      exact lt_irrefl _ hlt
    · rintro rfl
      exact ⟨hx, rfl⟩
  rw [twoStageDecoder_def]
  dsimp only
  split_ifs with hS hSe
  · exact Finset.mem_singleton.mp
      ((Finset.ext_iff.mp (hSe_eq _) _).mp (Finset.card_pos.mp (by omega)).choose_spec)
  · exfalso
    apply hSe
    rw [hSe_eq _, Finset.card_singleton]
  · exact False.elim (hS hS_card)
  · exact False.elim (hS hS_card)

end TwoStageDecoder

end Papers.arxiv_2012_10897
