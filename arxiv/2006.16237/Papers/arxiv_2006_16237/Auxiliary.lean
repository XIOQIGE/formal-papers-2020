module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomin Li, "Webster Sequences,
   Apportionment Problems, and Just-In-Time Sequencing", arXiv:2006.16237v4,
   https://arxiv.org/abs/2006.16237, DOI: https://doi.org/10.1016/j.dam.2021.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_16237.Defs
public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.Equidistribution.MultiDim

/-!
# Auxiliary Lemmas, Extremality, and Algorithm Equivalence

Formalizes Sections 3 and 4 (together with Section 1.1 discrepancy extremality and supplementary
floor/fractional-part arithmetic identities) of `main.tex`
(`arXiv:2006.16237v4`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Supplementary floor and fractional-part helpers: `floor_add_eq`, `floor_sub_eq`,
  `fract_add_eq`, `fract_sub_eq`, `not_forall_fract_neg_eq`, `not_forall_floor_neg_eq`,
  `fract_neg_iff`, `floor_neg_iff`, `fract_neg_of_ne_zero`, `floor_neg_of_ne_zero`.
- Section 3 equidistribution (Lemma 3.1, Corollary 3.2, Corollary 3.3): `weyl_general`,
  `isEquidistributedModOne_shiftFract`, `unif_shiftFract`, `exists_ge_shiftFract_mem_Ioo`,
  `exists_shiftFract_mem_Ioo`, `isEquidistributedModOneMulti_shiftFract_pair`,
  `tendsto_shiftFract_pair_mem_Ioo`, `exists_ge_shiftFract_pair_mem_Ioo`,
  `exists_shiftFract_pair_mem_Ioo`.
- Section 3 elementary Webster properties (Lemma 3.4): `countingFun_websterSet`,
  `mem_websterSet_iff_shiftFract`, `shiftFract_websterSeq_lt`,
  `websterSeq_succ_eq_add_floor_or_add_one`, `websterSet_gap_short_iff`, `websterSet_gap_long_iff`.
- Section 1.1 $1/2$-discrepancy extremality: `nonhomoBeattySeq`, `nonhomoBeattySet`,
  `nonhomoBeattySeq_webster_eq`, `nonhomoBeattySet_webster_eq`, `deviationDelta`,
  `bddAbove_abs_deviationDelta`, `abs_deviationDelta_webster_le_half`,
  `half_le_iSup_abs_deviationDelta`, `iSup_abs_deviationDelta_webster_eq_half`.
- Section 4 equivalence of Algorithms 2.3 and 2.4 (Proposition 2.5):
  `shiftFract_pred_eq`, `shiftFract_pred_of_gt`, `shiftFract_pred_of_lt`,
  `shiftFract_succ_eq`, `shiftFract_succ_of_gt`, `shiftFract_succ_of_lt`,
  `shiftFract_succ_lt_iff`, `shiftFract_pred_lt_iff`, `alg1BSeq_three_cases`,
  `websterSet_eq_alg2ASet`, `alg1BSet_eq_alg2BSet`, `alg1CSet_eq_alg2CSet`,
  `isNatPartition₃_alg1`, `alg1CSet_infinite`, `alg1CSeq_strictMono`, `alg1CSeq_mem`,
  `alg1CSeq_image_eq`.
-/

public section

namespace Papers.arxiv_2006_16237

/-! ### Supplementary floor and fractional-part identities -/

/-- Floor addition formula in terms of the fractional-part carry indicator `carryDelta`. -/
theorem floor_add_eq (x y : ℝ) :
    ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ + carryDelta (Int.fract x) (Int.fract y) := by
  have hxy : x + y = ((⌊x⌋ + ⌊y⌋ : ℤ) : ℝ) + (Int.fract x + Int.fract y) := by
    push_cast; linarith [Int.floor_add_fract x, Int.floor_add_fract y]
  rw [hxy, Int.floor_intCast_add]
  have hx0 := Int.fract_nonneg x; have hx1 := Int.fract_lt_one x
  have hy0 := Int.fract_nonneg y; have hy1 := Int.fract_lt_one y
  by_cases hsum : 1 ≤ Int.fract x + Int.fract y
  · have hfl : ⌊Int.fract x + Int.fract y⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hsum, by norm_num; linarith⟩
    rw [(carryDelta_eq_one_iff).mpr hsum, hfl]
  · have hlt : Int.fract x + Int.fract y < 1 := not_le.mp hsum
    have hfl : ⌊Int.fract x + Int.fract y⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [(carryDelta_eq_zero_iff).mpr hlt, hfl]

/-- Floor subtraction formula in terms of `carryDelta`. -/
theorem floor_sub_eq (x y : ℝ) :
    ⌊x - y⌋ = ⌊x⌋ - ⌊y⌋ - carryDelta (Int.fract (x - y)) (Int.fract y) := by
  have h := floor_add_eq (x - y) y
  rw [sub_add_cancel] at h
  omega

/-- Fractional-part addition formula in terms of `carryDelta`. -/
theorem fract_add_eq (x y : ℝ) :
    Int.fract (x + y) =
      Int.fract x + Int.fract y - (carryDelta (Int.fract x) (Int.fract y) : ℝ) := by
  have hfl : (⌊x + y⌋ : ℝ) = (⌊x⌋ : ℝ) + (⌊y⌋ : ℝ) +
      (carryDelta (Int.fract x) (Int.fract y) : ℝ) := by exact_mod_cast floor_add_eq x y
  linarith [Int.floor_add_fract x, Int.floor_add_fract y, Int.floor_add_fract (x + y)]

/-- Fractional-part subtraction formula in terms of `carryDelta`. -/
theorem fract_sub_eq (x y : ℝ) :
    Int.fract (x - y) =
      Int.fract x - Int.fract y + (carryDelta (Int.fract (x - y)) (Int.fract y) : ℝ) := by
  have hfl : (⌊x - y⌋ : ℝ) = (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) -
      (carryDelta (Int.fract (x - y)) (Int.fract y) : ℝ) := by exact_mod_cast floor_sub_eq x y
  linarith [Int.floor_add_fract x, Int.floor_add_fract y, Int.floor_add_fract (x - y)]

/-- The unguarded identity `Int.fract (-x) = 1 - Int.fract x` fails at integers such as `x = 0`. -/
theorem not_forall_fract_neg_eq : ¬ ∀ x : ℝ, Int.fract (-x) = 1 - Int.fract x := by
  intro h; have h0 := h 0; simp at h0

/-- The unguarded identity `(⌊-x⌋ : ℝ) = -x - 1 + Int.fract x` fails at integers such as `x = 0`. -/
theorem not_forall_floor_neg_eq : ¬ ∀ x : ℝ, (⌊-x⌋ : ℝ) = -x - 1 + Int.fract x := by
  intro h; have h0 := h 0; simp at h0

/-- Characterization of the fractional-part negation identity: `Int.fract (-x) = 1 - Int.fract x`
holds if and only if `Int.fract x ≠ 0`. -/
theorem fract_neg_iff (x : ℝ) : Int.fract (-x) = 1 - Int.fract x ↔ Int.fract x ≠ 0 := by
  constructor
  · intro heq h0
    have hx : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
    have hneg : Int.fract (-x) = 0 := by
      rw [hx, ← Int.cast_neg]; exact Int.fract_intCast (-⌊x⌋)
    linarith
  · intro hne
    have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) hne.symm
    have hlt : Int.fract x < 1 := Int.fract_lt_one x
    have hdecomp : -x = ((-⌊x⌋ - 1 : ℤ) : ℝ) + (1 - Int.fract x) := by
      push_cast; linarith [Int.floor_add_fract x]
    rw [hdecomp, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

/-- Characterization of the floor negation identity: `(⌊-x⌋ : ℝ) = -x - 1 + Int.fract x` holds
if and only if `Int.fract x ≠ 0`. -/
theorem floor_neg_iff (x : ℝ) :
    (⌊-x⌋ : ℝ) = -x - 1 + Int.fract x ↔ Int.fract x ≠ 0 := by
  have hfl : (⌊-x⌋ : ℝ) = -x - Int.fract (-x) := by linarith [Int.floor_add_fract (-x)]
  rw [hfl, ← fract_neg_iff x]
  constructor <;> intro h <;> linarith

/-- When `Int.fract x ≠ 0`, `Int.fract (-x) = 1 - Int.fract x`. -/
theorem fract_neg_of_ne_zero {x : ℝ} (hx : Int.fract x ≠ 0) :
    Int.fract (-x) = 1 - Int.fract x :=
  (fract_neg_iff x).mpr hx

/-- When `Int.fract x ≠ 0`, `⌊-x⌋ = -⌊x⌋ - 1`. -/
theorem floor_neg_of_ne_zero {x : ℝ} (hx : Int.fract x ≠ 0) : ⌊-x⌋ = -⌊x⌋ - 1 := by
  have hreal : (⌊-x⌋ : ℝ) = -x - 1 + Int.fract x := (floor_neg_iff x).mpr hx
  have hxfl : x - Int.fract x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
  exact Int.cast_injective (by push_cast; linarith : ((⌊-x⌋ : ℤ) : ℝ) = ((-⌊x⌋ - 1 : ℤ) : ℝ))

/-! ### Weyl equidistribution and box-hit corollaries -/

/-- Multidimensional Weyl equidistribution for `n ↦ (n * θᵢ + ηᵢ) mod 1` on anchored boxes. -/
theorem weyl_general {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (η t : Fin k → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          ∀ i : Fin k, Int.fract ((n : ℝ) * θ i + η i) < t i).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (∏ i : Fin k, t i)) :=
  Real.tendsto_card_filter_fract_nat_mul_add_Ico_zero hθ η t ht0 ht1

private lemma linearIndependent_cons_one_singleton {α : ℝ} (hα : Irrational α) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α]) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Rat.smul_def, mul_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra hne
    have hrat : α = (((-c 0 / c 1 : ℚ)) : ℝ) := by
      push_cast; rw [eq_div_iff (Rat.cast_ne_zero.mpr hne)]; linarith
    exact hα ⟨-c 0 / c 1, hrat.symm⟩
  have hc0 : c 0 = 0 := by
    have h0 : ((c 0 : ℚ) : ℝ) = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hc; exact hc
    exact_mod_cast h0
  intro i; fin_cases i <;> assumption

private lemma isEquidistributedModOne_nat_mul_add_of_irrational {α : ℝ} (hα : Irrational α)
    (η : ℝ) : Real.IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * α + η) := by
  have h := Real.isEquidistributedModOneMulti_nat_mul_add_of_linearIndependent
    (linearIndependent_cons_one_singleton hα) ![η]
  rw [← Real.isEquidistributedModOneMulti_finOne_iff]
  exact h.congr fun n i ↦ by fin_cases i; rfl

/-- For irrational $\alpha$, the shifted sequence $n \mapsto n\alpha + 1/2$ is equidistributed
modulo $1$. -/
theorem isEquidistributedModOne_shiftFract {α : ℝ} (hα : Irrational α) :
    Real.IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * α + 1 / 2) :=
  isEquidistributedModOne_nat_mul_add_of_irrational hα (1 / 2)

/-- Open-interval frequency limit for `shiftFract α n` when $\alpha$ is irrational. -/
theorem unif_shiftFract {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          a < shiftFract α n ∧ shiftFract α n < b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a)) := by
  have h1 := (Real.isEquidistributedModOneMulti_finOne_iff _).mpr
    (isEquidistributedModOne_shiftFract hα)
  simpa [shiftFract_def] using (Real.isEquidistributedModOneMulti_iff_Ioo _).mp h1
    (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hab.le) (fun _ ↦ hb)

private lemma exists_ge_of_tendsto_density_pos {P : ℕ → Prop} [DecidablePred P] {L : ℝ}
    (hT : Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds L)) (hL : 0 < L) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ P n := by
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hT.eventually (Ioi_mem_nhds (by linarith : L / 2 < L)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (M : ℝ) / L)
  set N : ℕ := max 1 (max N₀ N₁)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hratio : L / 2 < (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) :=
    hN₀ N (le_trans (le_max_left _ _) (le_max_right _ _))
  have hN_gt : 2 * (M : ℝ) / L < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
  have hMN : (M : ℝ) < (L / 2) * (N : ℝ) := by have := (div_lt_iff₀ hL).mp hN_gt; linarith
  have hcard_gt : M < ((Finset.Icc 1 N).filter P).card := by
    exact_mod_cast lt_trans hMN ((lt_div_iff₀ hN_pos).mp hratio)
  by_contra hnone; push Not at hnone
  have hsub : (Finset.Icc 1 N).filter P ⊆ Finset.range M := fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hnone n hge hn.1.1 hn.2)
  have hle : ((Finset.Icc 1 N).filter P).card ≤ M :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

/-- For irrational $\alpha$ and any nonempty open subinterval $(a, b) \subseteq (0, 1)$, there
exist arbitrarily large $n \ge M$ with $1 \le n$ and `shiftFract α n ∈ (a, b)`. -/
theorem exists_ge_shiftFract_mem_Ioo {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ a < shiftFract α n ∧ shiftFract α n < b := by
  classical
  exact exists_ge_of_tendsto_density_pos (unif_shiftFract hα ha hab hb) (sub_pos.mpr hab) M

/-- For irrational $\alpha$ and $0 \le a < b \le 1$, there exists $n \ge 1$ with
`a < shiftFract α n < b`. -/
theorem exists_shiftFract_mem_Ioo {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ a < shiftFract α n ∧ shiftFract α n < b := by
  obtain ⟨n, _, hn, h⟩ := exists_ge_shiftFract_mem_Ioo hα ha hab hb 1
  exact ⟨n, hn, h⟩

/-- Two-dimensional equidistribution modulo $1$ of `n ↦ (nα + 1/2, nβ + 1/2)` when $1, α, β$ are
$\mathbb{Q}$-linearly independent. -/
theorem isEquidistributedModOneMulti_shiftFract_pair {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    Real.IsEquidistributedModOneMulti
      (fun n : ℕ ↦ ![(n : ℝ) * α + 1 / 2, (n : ℝ) * β + 1 / 2]) := by
  have h := Real.isEquidistributedModOneMulti_nat_mul_add_of_linearIndependent hli ![1 / 2, 1 / 2]
  exact h.congr fun n i ↦ by fin_cases i <;> rfl

/-- Open-rectangle frequency limit for pairs `(shiftFract α n, shiftFract β n)` when
$1, α, β$ are $\mathbb{Q}$-linearly independent. -/
theorem tendsto_shiftFract_pair_mem_Ioo {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n : ℕ ↦
          a₁ < shiftFract α n ∧ shiftFract α n < b₁ ∧
          a₂ < shiftFract β n ∧ shiftFract β n < b₂).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((b₁ - a₁) * (b₂ - a₂))) := by
  have h := (Real.isEquidistributedModOneMulti_iff_Ioo _).mp
    (isEquidistributedModOneMulti_shiftFract_pair hli) ![a₁, a₂] ![b₁, b₂]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> exact le_of_lt ‹_›)
    (fun i ↦ by fin_cases i <;> assumption)
  have hlim : (∏ i : Fin 2, (![b₁, b₂] i - ![a₁, a₂] i)) = (b₁ - a₁) * (b₂ - a₂) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hlim] at h
  refine h.congr fun N ↦ ?_
  have hfilt :
      (Finset.Icc 1 N).filter (fun n : ℕ ↦ ∀ i : Fin 2,
        ![a₁, a₂] i < Int.fract (![(n : ℝ) * α + 1 / 2, (n : ℝ) * β + 1 / 2] i) ∧
        Int.fract (![(n : ℝ) * α + 1 / 2, (n : ℝ) * β + 1 / 2] i) < ![b₁, b₂] i) =
      (Finset.Icc 1 N).filter (fun n : ℕ ↦
        a₁ < shiftFract α n ∧ shiftFract α n < b₁ ∧
        a₂ < shiftFract β n ∧ shiftFract β n < b₂) := by
    ext n
    simp only [Finset.mem_filter, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, shiftFract_def, and_assoc]
  rw [hfilt]

/-- For $\mathbb{Q}$-linearly independent $1, \alpha, \beta$ and any open rectangle
$(a_1, b_1) \times (a_2, b_2) \subseteq (0, 1)^2$, there exist arbitrarily large $n \ge M$ with
$1 \le n$ hitting the rectangle. -/
theorem exists_ge_shiftFract_pair_mem_Ioo {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧
      a₁ < shiftFract α n ∧ shiftFract α n < b₁ ∧
      a₂ < shiftFract β n ∧ shiftFract β n < b₂ := by
  classical
  exact exists_ge_of_tendsto_density_pos
    (tendsto_shiftFract_pair_mem_Ioo hli ha₁ hab₁ hb₁ ha₂ hab₂ hb₂)
    (mul_pos (sub_pos.mpr hab₁) (sub_pos.mpr hab₂)) M

/-- Existence of $n \ge 1$ with `(shiftFract α n, shiftFract β n)` in a nonempty open rectangle
$(a_1, b_1) \times (a_2, b_2) \subseteq (0, 1)^2$. -/
theorem exists_shiftFract_pair_mem_Ioo {α β : ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧
      a₁ < shiftFract α n ∧ shiftFract α n < b₁ ∧
      a₂ < shiftFract β n ∧ shiftFract β n < b₂ := by
  obtain ⟨n, _, hn, h⟩ :=
    exists_ge_shiftFract_pair_mem_Ioo hli ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ 1
  exact ⟨n, hn, h⟩

/-! ### Elementary properties of Webster sequences (Lemma 3.4) -/

private lemma websterSeq_le_iff_le_floor {α : ℝ} (hα0 : 0 < α) (n m : ℕ) :
    websterSeq α n ≤ m ↔ n ≤ ⌊(m : ℝ) * α + 1 / 2⌋₊ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [websterSeq_zero]
  · rw [websterSeq_of_pos α hn, Nat.ceil_le, div_le_iff₀ hα0,
      Nat.le_floor_iff (by positivity)]
    constructor <;> intro h <;> linarith

/-- Counting function formula (Lemma 3.4(ii)) valid for all real $\alpha \in (0, 1)$,
without requiring irrationality. -/
theorem countingFun_websterSet {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    countingFun (websterSet α) m = ⌊(m : ℝ) * α + 1 / 2⌋₊ := by
  have hiff : ∀ n : ℕ, n ≤ countingFun (websterSet α) m ↔ n ≤ ⌊(m : ℝ) * α + 1 / 2⌋₊ := by
    intro n
    rw [← le_countingFun_iff_of_strictMono (websterSeq_strictMono hα0 hα1) (websterSeq_zero α)
      (websterSet_def α).symm n m]
    exact websterSeq_le_iff_le_floor hα0 n m
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Membership criterion (Lemma 3.4(i)) valid for all real $\alpha \in (0, 1)$,
without requiring irrationality. -/
theorem mem_websterSet_iff_shiftFract {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 0 < m) : m ∈ websterSet α ↔ shiftFract α m < α := by
  rw [mem_iff_countingFun_eq_succ_of_strictMono (websterSeq_strictMono hα0 hα1)
    (websterSeq_zero α) (websterSet_def α).symm m,
    countingFun_websterSet hα0 hα1 m, countingFun_websterSet hα0 hα1 (m - 1)]
  set x : ℝ := (m : ℝ) * α + 1 / 2
  have hm1 : ((m - 1 : ℕ) : ℝ) * α + 1 / 2 = x - α := by
    rw [Nat.cast_sub hm]; dsimp only [x]; push_cast; ring
  have hxa0 : 0 ≤ x - α := by rw [← hm1]; positivity
  rw [hm1]
  have hcast : ⌊x⌋₊ = ⌊x - α⌋₊ + 1 ↔ ⌊x⌋ = ⌊x - α⌋ + 1 := by
    have h1 := Int.natCast_floor_eq_floor (by positivity : 0 ≤ x)
    have h2 := Int.natCast_floor_eq_floor hxa0
    omega
  rw [hcast, shiftFract_def,
    show x - α = (⌊x⌋ : ℝ) + (Int.fract x - α) by linarith [Int.floor_add_fract x],
    Int.floor_intCast_add]
  have hfx0 := Int.fract_nonneg x; have hfx1 := Int.fract_lt_one x
  by_cases hlt : Int.fract x < α
  · have hfl : ⌊Int.fract x - α⌋ = -1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]
    exact iff_of_true (by omega) hlt
  · have hge := not_lt.mp hlt
    have hfl : ⌊Int.fract x - α⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]
    exact iff_of_false (by omega) hlt

/-- For $\alpha \in (0, 1)$ and $n > 0$, `shiftFract α (websterSeq α n) < α`. -/
theorem shiftFract_websterSeq_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 0 < n) : shiftFract α (websterSeq α n) < α :=
  (mem_websterSet_iff_shiftFract hα0 hα1 (websterSeq_pos hα0 hn)).mp
    ((mem_websterSet_iff).mpr ⟨n, hn, rfl⟩)

/-- Consecutive elements of `websterSeq α` differ by `⌊1 / α⌋₊` or `⌊1 / α⌋₊ + 1`. -/
theorem websterSeq_succ_eq_add_floor_or_add_one {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 0 < n) :
    websterSeq α (n + 1) = websterSeq α n + ⌊1 / α⌋₊ ∨
      websterSeq α (n + 1) = websterSeq α n + ⌊1 / α⌋₊ + 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos1 : 0 ≤ ((n : ℝ) - 1 / 2) / α := div_nonneg (by linarith) hα0.le
  have hpos2 : 0 ≤ 1 / α := div_nonneg zero_le_one hα0.le
  have hpos3 : 0 ≤ (((n + 1 : ℕ) : ℝ) - 1 / 2) / α := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact div_nonneg (by linarith) hα0.le
  have hfl := floor_add_eq (((n : ℝ) - 1 / 2) / α) (1 / α)
  rw [show ((n : ℝ) - 1 / 2) / α + 1 / α = (((n + 1 : ℕ) : ℝ) - 1 / 2) / α by
    push_cast; ring] at hfl
  rw [websterSeq_eq_floor_add_one hα hα0 (by omega : 0 < n + 1),
    websterSeq_eq_floor_add_one hα hα0 hn]
  set A : ℕ := ⌊(((n + 1 : ℕ) : ℝ) - 1 / 2) / α⌋₊
  set B : ℕ := ⌊((n : ℝ) - 1 / 2) / α⌋₊
  set C : ℕ := ⌊1 / α⌋₊
  have hfl_eq : (A : ℤ) =
      (B : ℤ) + (C : ℤ) + carryDelta (Int.fract (((n : ℝ) - 1 / 2) / α)) (Int.fract (1 / α)) := by
    dsimp only [A, B, C]
    rw [Int.natCast_floor_eq_floor hpos3, Int.natCast_floor_eq_floor hpos1,
      Int.natCast_floor_eq_floor hpos2, hfl]
  rcases carryDelta_zero_or_one (Int.fract (((n : ℝ) - 1 / 2) / α)) (Int.fract (1 / α)) with
    hd | hd <;> [left; right] <;> omega

private lemma webster_inv_gap_aux {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℕ) :
    1 ≤ ⌊1 / α⌋₊ ∧ 0 < Int.fract (1 / α) ∧ Int.fract (1 / α) < 1 ∧
      (⌊1 / α⌋₊ : ℝ) * α = 1 - Int.fract (1 / α) * α ∧
      shiftFract α m ≠ Int.fract (1 / α) * α := by
  set k : ℕ := ⌊1 / α⌋₊
  have hk_pos : 1 ≤ k := Nat.floor_pos.mpr ((one_le_div hα0).mpr hα1.le)
  have hirr_inv : Irrational (1 / α) := by rw [one_div]; exact hα.inv
  have hfr_pos : 0 < Int.fract (1 / α) := lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦
    hirr_inv.ne_int ⌊1 / α⌋ (by linarith [Int.floor_add_fract (1 / α)])
  have hk_mul : (k : ℝ) * α = 1 - Int.fract (1 / α) * α := by
    have hfl : (k : ℝ) = 1 / α - Int.fract (1 / α) := by
      have hc : (k : ℝ) = (⌊1 / α⌋ : ℝ) := by
        exact_mod_cast Int.natCast_floor_eq_floor (div_nonneg zero_le_one hα0.le)
      linarith [Int.floor_add_fract (1 / α)]
    rw [hfl, sub_mul, one_div_mul_cancel hα0.ne']
  have hne : shiftFract α m ≠ Int.fract (1 / α) * α := by
    rw [show Int.fract (1 / α) * α = ((-k : ℚ) : ℝ) * α + ((1 : ℤ) : ℝ) by
      push_cast; linarith [hk_mul]]
    exact shiftFract_ne_rat_mul_add_int hα m (-k) 1
  exact ⟨hk_pos, hfr_pos, Int.fract_lt_one _, hk_mul, hne⟩

/-- Short-gap characterization (Lemma 3.4(iii), first equivalence). -/
theorem websterSet_gap_short_iff {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 0 < m) :
    (m ∈ websterSet α ∧
      ∃ n : ℕ, 0 < n ∧ websterSeq α n = m ∧ websterSeq α (n + 1) = m + ⌊1 / α⌋₊) ↔
      Int.fract (1 / α) * α < shiftFract α m ∧ shiftFract α m < α := by
  obtain ⟨hk_pos, hfr_pos, hfr_lt, hk_mul, hne_c⟩ := webster_inv_gap_aux hα hα0 hα1 m
  set k : ℕ := ⌊1 / α⌋₊
  have hshift_mk : shiftFract α (m + k) =
      Int.fract (shiftFract α m - Int.fract (1 / α) * α) := by
    have heq : ((m + k : ℕ) : ℝ) * α + 1 / 2 =
        (⌊(m : ℝ) * α + 1 / 2⌋ + 1 : ℤ) + (shiftFract α m - Int.fract (1 / α) * α) := by
      have hfl := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
      rw [shiftFract_def α m]; push_cast; linarith [hk_mul]
    rw [shiftFract_def, heq, Int.fract_intCast_add]
  have hmem_mk : m + k ∈ websterSet α ↔ shiftFract α (m + k) < α :=
    mem_websterSet_iff_shiftFract hα0 hα1 (by omega)
  constructor
  · rintro ⟨hmW, n, hn, rfl, hsucc⟩
    have hum := (mem_websterSet_iff_shiftFract hα0 hα1 hm).mp hmW
    have humk := hmem_mk.mp (hsucc ▸ (mem_websterSet_iff).mpr ⟨n + 1, Nat.succ_pos n, rfl⟩)
    rw [hshift_mk] at humk
    refine ⟨lt_of_le_of_ne ?_ hne_c.symm, hum⟩
    by_contra hlt; push Not at hlt
    have hdecomp : shiftFract α (websterSeq α n) - Int.fract (1 / α) * α =
        ((-1 : ℤ) : ℝ) + (1 + shiftFract α (websterSeq α n) - Int.fract (1 / α) * α) := by
      push_cast; ring
    have hfr_eq : Int.fract (shiftFract α (websterSeq α n) - Int.fract (1 / α) * α) =
        1 + shiftFract α (websterSeq α n) - Int.fract (1 / α) * α := by
      have hmul : Int.fract (1 / α) * α < α := mul_lt_of_lt_one_left hα0 hfr_lt
      rw [hdecomp, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr
        ⟨by linarith [shiftFract_nonneg α (websterSeq α n), hα1], by linarith⟩
    rw [hfr_eq] at humk
    have hk1 : α ≤ (k : ℝ) * α := le_mul_of_one_le_left hα0.le (by exact_mod_cast hk_pos)
    linarith [shiftFract_pos_of_irrational hα (websterSeq α n), hk_mul]
  · rintro ⟨hc, ha⟩
    have hmW : m ∈ websterSet α := (mem_websterSet_iff_shiftFract hα0 hα1 hm).mpr ha
    obtain ⟨n, hn, hnm⟩ := (mem_websterSet_iff).mp hmW
    refine ⟨hmW, n, hn, hnm, ?_⟩
    have hfr_mk : shiftFract α (m + k) = shiftFract α m - Int.fract (1 / α) * α := by
      rw [hshift_mk]; exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [mul_pos hfr_pos hα0]⟩
    obtain ⟨j, hj, hjm⟩ := (mem_websterSet_iff).mp
      (hmem_mk.mpr (by rw [hfr_mk]; linarith [mul_pos hfr_pos hα0]))
    have hlt_nj : n < j := (websterSeq_strictMono hα0 hα1).lt_iff_lt.mp (by omega)
    rcases websterSeq_succ_eq_add_floor_or_add_one hα hα0 hα1 hn with hgap | hgap
    · exact hgap.trans (by omega)
    · have hj_le : j ≤ n + 1 := (websterSeq_strictMono hα0 hα1).le_iff_le.mp (by omega)
      have hj_eq : j = n + 1 := by omega
      subst hj_eq; exact hjm

/-- Long-gap characterization (Lemma 3.4(iii), second equivalence). -/
theorem websterSet_gap_long_iff {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 0 < m) :
    (m ∈ websterSet α ∧
      ∃ n : ℕ, 0 < n ∧ websterSeq α n = m ∧ websterSeq α (n + 1) = m + ⌊1 / α⌋₊ + 1) ↔
      shiftFract α m < Int.fract (1 / α) * α := by
  obtain ⟨_, _, hfr_lt, _, hne_c⟩ := webster_inv_gap_aux hα hα0 hα1 m
  constructor
  · rintro ⟨hmW, n, hn, hnm, hsucc⟩
    have hum := (mem_websterSet_iff_shiftFract hα0 hα1 hm).mp hmW
    have hnot_short : ¬ (Int.fract (1 / α) * α < shiftFract α m ∧ shiftFract α m < α) := by
      rw [← websterSet_gap_short_iff hα hα0 hα1 hm]
      rintro ⟨_, n', _, hn'm, hsucc'⟩
      have heq_n : n' = n := websterSeq_injective hα0 hα1 (hn'm.trans hnm.symm)
      subst heq_n; omega
    exact lt_of_le_of_ne (not_lt.mp fun hgt ↦ hnot_short ⟨hgt, hum⟩) hne_c
  · intro hlt
    have hmW : m ∈ websterSet α := (mem_websterSet_iff_shiftFract hα0 hα1 hm).mpr
      (hlt.trans (mul_lt_of_lt_one_left hα0 hfr_lt))
    obtain ⟨n, hn, hnm⟩ := (mem_websterSet_iff).mp hmW
    refine ⟨hmW, n, hn, hnm, ?_⟩
    rcases websterSeq_succ_eq_add_floor_or_add_one hα hα0 hα1 hn with hgap | hgap
    · have := (websterSet_gap_short_iff hα hα0 hα1 hm).mp ⟨hmW, n, hn, hnm, hnm ▸ hgap⟩
      linarith
    · exact hgap.trans (by omega)

/-! ### Non-homogeneous Beatty sequences and `1/2` discrepancy optimality -/

/-- The non-homogeneous Beatty sequence $B_{\alpha, \theta}(n) = \lfloor (n + \theta) / \alpha
\rfloor_+$ for $n \ge 1$ and $0$ at $n = 0$. -/
noncomputable def nonhomoBeattySeq (α θ : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ⌊((n : ℝ) + θ) / α⌋₊

/-- Definitional unfolding of `nonhomoBeattySeq`. -/
theorem nonhomoBeattySeq_def (α θ : ℝ) (n : ℕ) :
    nonhomoBeattySeq α θ n = if n = 0 then 0 else ⌊((n : ℝ) + θ) / α⌋₊ := by rfl

/-- At index $0$, `nonhomoBeattySeq` evaluates to $0$. -/
@[simp, grind =]
theorem nonhomoBeattySeq_zero (α θ : ℝ) : nonhomoBeattySeq α θ 0 = 0 := by
  simp [nonhomoBeattySeq_def]

/-- At positive indices $n > 0$, `nonhomoBeattySeq` equals $\lfloor (n + \theta) / \alpha
\rfloor_+$. -/
theorem nonhomoBeattySeq_of_pos (α θ : ℝ) {n : ℕ} (hn : 0 < n) :
    nonhomoBeattySeq α θ n = ⌊((n : ℝ) + θ) / α⌋₊ := by
  simp [nonhomoBeattySeq_def, hn.ne']

/-- The set of positive-indexed values of `nonhomoBeattySeq α θ`. -/
noncomputable def nonhomoBeattySet (α θ : ℝ) : Set ℕ := nonhomoBeattySeq α θ '' Set.Ioi 0

/-- Definitional unfolding of `nonhomoBeattySet`. -/
theorem nonhomoBeattySet_def (α θ : ℝ) :
    nonhomoBeattySet α θ = nonhomoBeattySeq α θ '' Set.Ioi 0 := by rfl

/-- Membership characterization for `nonhomoBeattySet`. -/
theorem mem_nonhomoBeattySet_iff {α θ : ℝ} {m : ℕ} :
    m ∈ nonhomoBeattySet α θ ↔ ∃ n : ℕ, 0 < n ∧ nonhomoBeattySeq α θ n = m := Iff.rfl

/-- For irrational $\alpha \in (0, 1)$, the phase $\theta = \alpha - 1/2$ recovers `websterSeq α`.
-/
theorem nonhomoBeattySeq_webster_eq {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 0 < n) :
    nonhomoBeattySeq α (α - 1 / 2) n = websterSeq α n := by
  rw [nonhomoBeattySeq_of_pos α (α - 1 / 2) hn, websterSeq_eq_floor_add_one hα hα0 hn,
    show ((n : ℝ) + (α - 1 / 2)) / α = ((n : ℝ) - 1 / 2) / α + 1 by field_simp; ring]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Nat.floor_add_one (div_nonneg (by linarith) hα0.le)

/-- For irrational $\alpha \in (0, 1)$, `nonhomoBeattySet α (α - 1 / 2) = websterSet α`. -/
theorem nonhomoBeattySet_webster_eq {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1) :
    nonhomoBeattySet α (α - 1 / 2) = websterSet α := by
  ext m
  simp only [mem_nonhomoBeattySet_iff, mem_websterSet_iff]
  constructor <;> rintro ⟨n, hn, rfl⟩
  · exact ⟨n, hn, (nonhomoBeattySeq_webster_eq hα hα0 hα1 hn).symm⟩
  · exact ⟨n, hn, nonhomoBeattySeq_webster_eq hα hα0 hα1 hn⟩

/-- Discrepancy
$\Delta_{\alpha, \theta}(n) = \#\{m \in \{1, \dots, n\} : m \in B_{\alpha,\theta}\} - n\alpha$. -/
noncomputable def deviationDelta (α θ : ℝ) (n : ℕ) : ℝ :=
  (countingFun (nonhomoBeattySet α θ) n : ℝ) - (n : ℝ) * α

/-- Definitional unfolding of `deviationDelta`. -/
theorem deviationDelta_def (α θ : ℝ) (n : ℕ) :
    deviationDelta α θ n =
      (countingFun (nonhomoBeattySet α θ) n : ℝ) - (n : ℝ) * α := by rfl

/-- At $n = 0$, `deviationDelta` evaluates to $0$. -/
@[simp, grind =]
theorem deviationDelta_zero (α θ : ℝ) : deviationDelta α θ 0 = 0 := by
  simp [deviationDelta_def]

private lemma le_of_max_one_ceil_le {x : ℝ} {k : ℕ} (hk : max 1 ⌈x⌉₊ ≤ k) :
    1 ≤ k ∧ x ≤ (k : ℝ) := by
  refine ⟨le_trans (le_max_left _ _) hk, ?_⟩
  by_cases hx : x ≤ 0
  · linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast le_trans (le_max_left _ _) hk]
  · exact (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)

private lemma countingFun_nonhomoBeattySet_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (θ : ℝ) (n : ℕ) :
    countingFun (nonhomoBeattySet α θ) n =
      ⌈((n + 1 : ℕ) : ℝ) * α - θ⌉₊ - max 1 ⌈α - θ⌉₊ := by
  classical
  set K₀ : ℕ := max 1 ⌈α - θ⌉₊
  set B : ℝ := ((n + 1 : ℕ) : ℝ) * α - θ
  rw [countingFun_eq_card_filter]
  have hcard : (Finset.Ico K₀ ⌈B⌉₊).card =
      ((Finset.Icc 1 n).filter (· ∈ nonhomoBeattySet α θ)).card := by
    refine Finset.card_bij (fun k _ ↦ nonhomoBeattySeq α θ k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      obtain ⟨hk1, hka⟩ := le_of_max_one_ceil_le hk.1
      have hkB : (k : ℝ) < B := Nat.lt_ceil.mp hk.2
      have hlo : 1 ≤ ((k : ℝ) + θ) / α := (one_le_div hα0).mpr (by linarith)
      have hhi : ((k : ℝ) + θ) / α < (n + 1 : ℝ) :=
        (div_lt_iff₀ hα0).mpr (by dsimp only [B] at hkB; push_cast at hkB; linarith)
      rw [Finset.mem_filter, Finset.mem_Icc, nonhomoBeattySeq_of_pos α θ hk1]
      refine ⟨⟨Nat.floor_pos.mpr hlo, ?_⟩,
        (mem_nonhomoBeattySet_iff).mpr ⟨k, hk1, nonhomoBeattySeq_of_pos α θ hk1⟩⟩
      have hlt : ⌊((k : ℝ) + θ) / α⌋₊ < n + 1 :=
        (Nat.floor_lt (le_trans zero_le_one hlo)).mpr (by exact_mod_cast hhi)
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      have hstrict : ∀ a b : ℕ, a ∈ Finset.Ico K₀ ⌈B⌉₊ → a < b →
          nonhomoBeattySeq α θ a < nonhomoBeattySeq α θ b := by
        intro a b ha hab
        obtain ⟨ha1, haa⟩ := le_of_max_one_ceil_le (Finset.mem_Ico.mp ha).1
        have hlo : 1 ≤ ((a : ℝ) + θ) / α := (one_le_div hα0).mpr (by linarith)
        have hgap : ((a : ℝ) + θ) / α + 1 < ((b : ℝ) + θ) / α := by
          have hb1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
          have h1div : 1 < 1 / α := (one_lt_div hα0).mpr hα1
          have hge : 1 / α ≤ ((b : ℝ) - (a : ℝ)) / α :=
            div_le_div_of_nonneg_right (by linarith) hα0.le
          have hsub : ((b : ℝ) + θ) / α - ((a : ℝ) + θ) / α = ((b : ℝ) - (a : ℝ)) / α := by ring
          linarith
        have hfl_lt : ⌊((a : ℝ) + θ) / α⌋₊ + 1 ≤ ⌊((b : ℝ) + θ) / α⌋₊ :=
          Nat.le_floor (by push_cast; linarith [Nat.floor_le (le_trans zero_le_one hlo)])
        rw [nonhomoBeattySeq_of_pos α θ ha1, nonhomoBeattySeq_of_pos α θ (by omega)]
        omega
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact absurd heq (hstrict k₁ k₂ hk₁ hlt).ne
      · rfl
      · exact absurd heq.symm (hstrict k₂ k₁ hk₂ hgt).ne
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨k, hk, hkm⟩ := (mem_nonhomoBeattySet_iff).mp hm.2
      rw [nonhomoBeattySeq_of_pos α θ hk] at hkm
      have hlo : 1 ≤ ((k : ℝ) + θ) / α := Nat.floor_pos.mp (by omega : 0 < ⌊((k : ℝ) + θ) / α⌋₊)
      have hka : α - θ ≤ (k : ℝ) := by linarith [(one_le_div hα0).mp hlo]
      have hk_ceil : ⌈α - θ⌉₊ ≤ k := by
        by_cases hneg : α - θ ≤ 0
        · rw [Nat.ceil_eq_zero.mpr hneg]; exact Nat.zero_le k
        · exact Nat.ceil_le.mpr hka
      have hk_lt_B : (k : ℝ) < B := by
        have hlt_fl : ((k : ℝ) + θ) / α < (n + 1 : ℝ) := by
          by_contra hge; push Not at hge
          have : n + 1 ≤ ⌊((k : ℝ) + θ) / α⌋₊ := Nat.le_floor (by push_cast; exact hge)
          omega
        dsimp only [B]; push_cast; linarith [(div_lt_iff₀ hα0).mp hlt_fl]
      exact ⟨k, Finset.mem_Ico.mpr ⟨max_le hk hk_ceil, Nat.lt_ceil.mpr hk_lt_B⟩,
        (nonhomoBeattySeq_of_pos α θ hk).trans hkm⟩
  rw [← hcard, Nat.card_Ico]

/-- For every $\alpha \in (0, 1)$ and every $\theta \in \mathbb{R}$, the sequence
$| \Delta_{\alpha, \theta}(n) |$ is bounded above. -/
theorem bddAbove_abs_deviationDelta {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) :
    BddAbove (Set.range fun n : ℕ ↦ |deviationDelta α θ n|) := by
  set K₀ : ℕ := max 1 ⌈α - θ⌉₊
  refine ⟨α + |θ| + (K₀ : ℝ) + 1, ?_⟩
  rintro _ ⟨n, rfl⟩; dsimp only
  rw [deviationDelta_def, countingFun_nonhomoBeattySet_eq hα0 hα1 θ n]
  set B : ℝ := ((n + 1 : ℕ) : ℝ) * α - θ
  have hB : B = (n : ℝ) * α + α - θ := by dsimp only [B]; push_cast; ring
  have hupper : ((⌈B⌉₊ - K₀ : ℕ) : ℝ) ≤ (n : ℝ) * α + α + |θ| + 1 := by
    have hle1 : ((⌈B⌉₊ - K₀ : ℕ) : ℝ) ≤ (⌈B⌉₊ : ℝ) := by exact_mod_cast Nat.sub_le ⌈B⌉₊ K₀
    by_cases hB0 : B ≤ 0
    · rw [Nat.ceil_eq_zero.mpr hB0, Nat.zero_sub, Nat.cast_zero]
      linarith [hα0, abs_nonneg θ, mul_nonneg (Nat.cast_nonneg n) hα0.le]
    · have hceil := Nat.ceil_lt_add_one (not_le.mp hB0).le
      linarith [neg_le_abs θ, le_abs_self θ]
  have hlower : (n : ℝ) * α - |θ| - (K₀ : ℝ) ≤ ((⌈B⌉₊ - K₀ : ℕ) : ℝ) := by
    have hsub : (⌈B⌉₊ : ℝ) - (K₀ : ℝ) ≤ ((⌈B⌉₊ - K₀ : ℕ) : ℝ) := by
      by_cases hle : K₀ ≤ ⌈B⌉₊
      · rw [Nat.cast_sub hle]
      · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero]
        have : (⌈B⌉₊ : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (not_le.mp hle).le
        linarith
    linarith [Nat.le_ceil B, le_abs_self θ]
  rw [abs_le]; exact ⟨by linarith [hα0], by linarith⟩

/-- For irrational $\alpha \in (0, 1)$, the Webster sequence discrepancy satisfies
$|\Delta_{\alpha, \alpha - 1/2}(n)| \le 1/2$ for all $n \in \mathbb{N}$. -/
theorem abs_deviationDelta_webster_le_half {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    |deviationDelta α (α - 1 / 2) n| ≤ 1 / 2 := by
  rw [deviationDelta_def, nonhomoBeattySet_webster_eq hα hα0 hα1,
    countingFun_websterSet hα0 hα1 n,
    show (⌊(n : ℝ) * α + 1 / 2⌋₊ : ℝ) = (⌊(n : ℝ) * α + 1 / 2⌋ : ℝ) from by
      exact_mod_cast Int.natCast_floor_eq_floor (by positivity)]
  have hfr : (⌊(n : ℝ) * α + 1 / 2⌋ : ℝ) - (n : ℝ) * α =
      1 / 2 - Int.fract ((n : ℝ) * α + 1 / 2) := by
    linarith [Int.floor_add_fract ((n : ℝ) * α + 1 / 2)]
  rw [hfr, abs_le]
  exact ⟨by linarith [Int.fract_lt_one ((n : ℝ) * α + 1 / 2)],
    by linarith [Int.fract_nonneg ((n : ℝ) * α + 1 / 2)]⟩

/-- For irrational $\alpha \in (0, 1)$ and every $\theta \in \mathbb{R}$,
$1 / 2 \le \sup_n |\Delta_{\alpha, \theta}(n)|$. -/
theorem half_le_iSup_abs_deviationDelta {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) (θ : ℝ) :
    1 / 2 ≤ ⨆ n : ℕ, |deviationDelta α θ n| := by
  set S : ℝ := ⨆ n : ℕ, |deviationDelta α θ n|
  have hbdd := bddAbove_abs_deviationDelta hα0 hα1 θ
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (le_ciSup hbdd 0)
  by_contra hlt; push Not at hlt
  set ε : ℝ := (1 / 2 - S) / 2
  have hε_eq : ε = (1 / 2 - S) / 2 := rfl
  have hε0 : 0 < ε := by linarith [hε_eq]
  have hε1 : ε < 1 / 2 := by linarith [hε_eq]
  set K₀ : ℕ := max 1 ⌈α - θ⌉₊
  set η : ℝ := α - θ
  set C : ℝ := α - θ + 1 - (K₀ : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((K₀ : ℝ) + θ) / α)
  have hbox : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
      ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧
        a < Int.fract ((n : ℝ) * α + η) ∧ Int.fract ((n : ℝ) * α + η) < b := by
    intro a b ha hab hb
    classical
    have hT := Real.tendsto_card_filter_fract_nat_mul_add_Ioo
      (linearIndependent_cons_one_singleton hα) (fun _ ↦ η) (fun _ ↦ a) (fun _ ↦ b)
      (fun _ ↦ ha) (fun _ ↦ hab.le) (fun _ ↦ hb)
    simp only [Fin.forall_fin_one, Fin.prod_univ_one] at hT
    exact exists_ge_of_tendsto_density_pos hT (sub_pos.mpr hab) N₀
  have hdelta_eq : ∀ n : ℕ, N₀ ≤ n → 0 < Int.fract ((n : ℝ) * α + η) →
      deviationDelta α θ n = C - Int.fract ((n : ℝ) * α + η) := by
    intro n hn hfr_pos
    have hn_ge : ((K₀ : ℝ) + θ) / α < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
    have hB_eq : ((n + 1 : ℕ) : ℝ) * α - θ = (n : ℝ) * α + η := by
      dsimp only [η]; push_cast; ring
    have hB_gt : (K₀ : ℝ) < (n : ℝ) * α + η := by
      have h1 := (div_lt_iff₀ hα0).mp hn_ge; dsimp only [η]; linarith
    have hK₀_le : K₀ ≤ ⌊(n : ℝ) * α + η⌋₊ := Nat.le_floor hB_gt.le
    have hpos_x : 0 ≤ (n : ℝ) * α + η := by
      linarith [show (1 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast le_max_left 1 ⌈α - θ⌉₊]
    have hnot_int : (n : ℝ) * α + η ≠ (⌊(n : ℝ) * α + η⌋ : ℝ) := by
      intro heq; have : Int.fract ((n : ℝ) * α + η) = 0 := by rw [Int.fract]; nth_rw 1 [heq]; ring
      linarith
    have hceil_eq : ⌈(n : ℝ) * α + η⌉₊ = ⌊(n : ℝ) * α + η⌋₊ + 1 := by
      have hfl_cast : (⌊(n : ℝ) * α + η⌋₊ : ℝ) = (⌊(n : ℝ) * α + η⌋ : ℝ) := by
        exact_mod_cast Int.natCast_floor_eq_floor hpos_x
      have h1 : ⌊(n : ℝ) * α + η⌋₊ < ⌈(n : ℝ) * α + η⌉₊ :=
        Nat.lt_ceil.mpr
          (lt_of_le_of_ne (Nat.floor_le hpos_x) (by rw [hfl_cast]; exact hnot_int.symm))
      have h2 : ⌈(n : ℝ) * α + η⌉₊ ≤ ⌊(n : ℝ) * α + η⌋₊ + 1 :=
        Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
      omega
    rw [deviationDelta_def, countingFun_nonhomoBeattySet_eq hα0 hα1 θ n, hB_eq, hceil_eq,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
      show (⌊(n : ℝ) * α + η⌋₊ : ℝ) = (⌊(n : ℝ) * α + η⌋ : ℝ) from by
        exact_mod_cast Int.natCast_floor_eq_floor hpos_x,
      show (⌊(n : ℝ) * α + η⌋ : ℝ) = (n : ℝ) * α + η - Int.fract ((n : ℝ) * α + η) by
        linarith [Int.floor_add_fract ((n : ℝ) * α + η)]]
    dsimp only [C, η]; ring
  obtain ⟨n₁, hn₁, _, hfr₁_pos, hfr₁_lt⟩ := hbox le_rfl hε0 (by linarith)
  obtain ⟨n₂, hn₂, _, hfr₂_gt, hfr₂_lt⟩ := hbox (show 0 ≤ 1 - ε by linarith) (by linarith) le_rfl
  have hd₁ := hdelta_eq n₁ hn₁ hfr₁_pos
  have hd₂ := hdelta_eq n₂ hn₂ (by linarith)
  have hdiff : 1 - 2 * ε < |deviationDelta α θ n₁| + |deviationDelta α θ n₂| := by
    have h1 : 1 - 2 * ε < deviationDelta α θ n₁ - deviationDelta α θ n₂ := by
      rw [hd₁, hd₂]; linarith
    linarith [le_abs_self (deviationDelta α θ n₁), neg_le_abs (deviationDelta α θ n₂)]
  have hle_S : |deviationDelta α θ n₁| + |deviationDelta α θ n₂| ≤ 2 * S := by
    linarith [le_ciSup hbdd n₁, le_ciSup hbdd n₂]
  linarith [hε_eq]

/-- For irrational $\alpha \in (0, 1)$, the supremum of $|\Delta_{\alpha, \alpha - 1/2}(n)|$
equals $1/2$. -/
theorem iSup_abs_deviationDelta_webster_eq_half {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (⨆ n : ℕ, |deviationDelta α (α - 1 / 2) n|) = 1 / 2 :=
  le_antisymm (ciSup_le fun n ↦ abs_deviationDelta_webster_le_half hα hα0 hα1 n)
    (half_le_iSup_abs_deviationDelta hα hα0 hα1 (α - 1 / 2))

/-! ### Shifted fractional-part recurrences and equivalence of Algorithms 1 and 2 -/

/-- Recurrence relating `shiftFract α (n - 1)` to `shiftFract α n` for $n \ge 1$. -/
theorem shiftFract_pred_eq {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftFract α (n - 1) =
      if α < shiftFract α n then shiftFract α n - α else 1 + shiftFract α n - α := by
  have heq : ((n - 1 : ℕ) : ℝ) * α + 1 / 2 =
      (⌊(n : ℝ) * α + 1 / 2⌋ : ℝ) + (shiftFract α n - α) := by
    rw [Nat.cast_sub hn]
    have hfl := Int.floor_add_fract ((n : ℝ) * α + 1 / 2)
    rw [← shiftFract_def α n] at hfl; push_cast; linarith
  rw [shiftFract_def, heq, Int.fract_intCast_add]
  split_ifs with hgt
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [shiftFract_lt_one α n]⟩
  · have hlt := lt_of_le_of_ne (not_lt.mp hgt) (shiftFract_ne_alpha hα n)
    rw [show shiftFract α n - α = ((-1 : ℤ) : ℝ) + (1 + shiftFract α n - α) by push_cast; ring,
      Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith [shiftFract_nonneg α n], by linarith⟩

/-- Predecessor formula when $\alpha < \{n\alpha + 1/2\}$. -/
theorem shiftFract_pred_of_gt {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) (hgt : α < shiftFract α n) :
    shiftFract α (n - 1) = shiftFract α n - α := by
  rw [shiftFract_pred_eq hα hα0 hα1 hn, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]

/-- Predecessor formula when $\{n\alpha + 1/2\} < \alpha$. -/
theorem shiftFract_pred_of_lt {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) (hlt : shiftFract α n < α) :
    shiftFract α (n - 1) = 1 + shiftFract α n - α := by
  rw [shiftFract_pred_eq hα hα0 hα1 hn, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hlt)]

/-- Recurrence relating `shiftFract α (n + 1)` to `shiftFract α n`. -/
theorem shiftFract_succ_eq {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (n : ℕ) :
    shiftFract α (n + 1) =
      if 1 - α < shiftFract α n then shiftFract α n + α - 1 else shiftFract α n + α := by
  have heq : ((n + 1 : ℕ) : ℝ) * α + 1 / 2 =
      (⌊(n : ℝ) * α + 1 / 2⌋ : ℝ) + (shiftFract α n + α) := by
    have hfl := Int.floor_add_fract ((n : ℝ) * α + 1 / 2)
    rw [← shiftFract_def α n] at hfl; push_cast; linarith
  rw [shiftFract_def, heq, Int.fract_intCast_add]
  split_ifs with hgt
  · have hdecomp : shiftFract α n + α = ((1 : ℤ) : ℝ) + (shiftFract α n + α - 1) := by
      push_cast; ring
    have hfr : Int.fract (shiftFract α n + α) = shiftFract α n + α - 1 := by
      nth_rw 1 [hdecomp]; rw [Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [shiftFract_lt_one α n, hα1]⟩
    exact hfr
  · have hlt := lt_of_le_of_ne (not_lt.mp hgt) (shiftFract_ne_one_sub_alpha hα n)
    exact Int.fract_eq_self.mpr ⟨by linarith [shiftFract_nonneg α n], by linarith⟩

/-- Successor formula when $1 - \alpha < \{n\alpha + 1/2\}$. -/
theorem shiftFract_succ_of_gt {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hgt : 1 - α < shiftFract α n) :
    shiftFract α (n + 1) = shiftFract α n + α - 1 := by
  rw [shiftFract_succ_eq hα hα0 hα1 n, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]

/-- Successor formula when $\{n\alpha + 1/2\} < 1 - \alpha$. -/
theorem shiftFract_succ_of_lt {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hlt : shiftFract α n < 1 - α) :
    shiftFract α (n + 1) = shiftFract α n + α := by
  rw [shiftFract_succ_eq hα hα0 hα1 n, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hlt)]

/-- Characterization `shiftFract α (n + 1) < α ↔ 1 - α < shiftFract α n`. -/
theorem shiftFract_succ_lt_iff {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (n : ℕ) : shiftFract α (n + 1) < α ↔ 1 - α < shiftFract α n := by
  rw [shiftFract_succ_eq hα hα0 hα1 n]
  split_ifs with hgt
  · exact iff_of_true (by linarith [shiftFract_lt_one α n]) hgt
  · exact iff_of_false (by linarith [shiftFract_nonneg α n]) hgt

/-- Characterization `shiftFract α (n - 1) < α ↔ α < shiftFract α n ∧ shiftFract α n < 2 * α` for
$\alpha < 1 / 2$ and $n \ge 1$. -/
theorem shiftFract_pred_lt_iff {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (hα2 : α < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    shiftFract α (n - 1) < α ↔ α < shiftFract α n ∧ shiftFract α n < 2 * α := by
  rw [shiftFract_pred_eq hα hα0 hα1 hn]
  split_ifs with hgt
  · exact ⟨fun h ↦ ⟨hgt, by linarith⟩, fun ⟨_, h⟩ ↦ by linarith⟩
  · exact iff_of_false (by linarith [shiftFract_nonneg α n]) fun ⟨h, _⟩ ↦ hgt h

/-- Explicit three-case expansion of `alg1BSeq α β n` matching Algorithm 2.3, including
`shiftFract β (websterSeq β n) < β` in the first two branches. -/
theorem alg1BSeq_three_cases {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 0 < n) :
    let m := websterSeq β n
    (α < shiftFract α m ∧ shiftFract β m < β ∧ alg1BSeq α β n = m) ∨
      (shiftFract α m < α ∧ β / 2 < shiftFract β m ∧ shiftFract β m < β ∧
        alg1BSeq α β n = m - 1) ∨
      (shiftFract α m < α ∧ shiftFract β m < β / 2 ∧ alg1BSeq α β n = m + 1) := by
  set m := websterSeq β n
  have hvm : shiftFract β m < β := shiftFract_websterSeq_lt hβ0 hβ1 hn
  rcases lt_or_gt_of_ne (shiftFract_ne_alpha hα m) with hum | hum
  · rcases lt_or_gt_of_ne (shiftFract_ne_half_alpha hβ m) with hvm2 | hvm2
    · exact Or.inr (Or.inr ⟨hum, hvm2, (alg1BSeq_eq_add_one hβ hβ0 hn).mpr ⟨hum, hvm2⟩⟩)
    · exact Or.inr (Or.inl ⟨hum, hvm2, hvm, (alg1BSeq_eq_sub_one hβ0 hn).mpr ⟨hum, hvm2⟩⟩)
  · exact Or.inl ⟨hum, hvm, (alg1BSeq_eq_self hα hβ0 hn).mpr hum⟩

/-- For $\alpha \in (0, 1)$, `websterSet α = alg2ASet α`. -/
theorem websterSet_eq_alg2ASet {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    websterSet α = alg2ASet α := by
  ext m; rw [mem_alg2ASet_iff]
  exact ⟨fun hm ↦ ⟨pos_of_mem_websterSet hα0 hm,
      (mem_websterSet_iff_shiftFract hα0 hα1 (pos_of_mem_websterSet hα0 hm)).mp hm⟩,
    fun ⟨hmpos, hum⟩ ↦ (mem_websterSet_iff_shiftFract hα0 hα1 hmpos).mpr hum⟩

/-- Equivalence of Algorithms 2.3 and 2.4 on the second part (Proposition 2.5):
`alg1BSet α β = alg2BSet α β` under `AbcCondition α β γ`. -/
theorem alg1BSet_eq_alg2BSet {α β γ : ℝ} (h : AbcCondition α β γ) :
    alg1BSet α β = alg2BSet α β := by
  ext k
  rw [mem_alg1BSet_iff, mem_alg2BSet_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨alg1BSeq_pos h.beta_pos h.beta_lt_half hn, ?_⟩
    rcases alg1BSeq_three_cases h.irrational_alpha h.irrational_beta h.beta_pos h.beta_lt_one
      hn with ⟨hum, hvm, heq⟩ | ⟨hum, hvm2, hvm, heq⟩ | ⟨hum, hvm2, heq⟩
    · left; rw [heq]; exact ⟨hum, hvm⟩
    · right; left; rw [heq]
      have hm2 := two_le_websterSeq_of_lt_half h.beta_pos h.beta_lt_half hn
      have hsucc : websterSeq β n - 1 + 1 = websterSeq β n := by omega
      have hu : 1 - α < shiftFract α (websterSeq β n - 1) := by
        rw [← shiftFract_succ_lt_iff h.irrational_alpha h.alpha_pos h.alpha_lt_one, hsucc]
        exact hum
      have hv_lt : 1 - β < shiftFract β (websterSeq β n - 1) := by
        rw [← shiftFract_succ_lt_iff h.irrational_beta h.beta_pos h.beta_lt_one, hsucc]; exact hvm
      have hv_eq := shiftFract_succ_of_gt h.irrational_beta h.beta_pos h.beta_lt_one hv_lt
      rw [hsucc] at hv_eq
      exact ⟨hu, by linarith⟩
    · right; right; rw [heq]
      have hpos : 1 ≤ websterSeq β n + 1 := Nat.le_add_left 1 _
      have hu := (shiftFract_pred_lt_iff h.irrational_alpha h.alpha_pos h.alpha_lt_one
        h.alpha_lt_half hpos).mp (by simpa using hum)
      have hv := (shiftFract_pred_lt_iff h.irrational_beta h.beta_pos h.beta_lt_one
        h.beta_lt_half hpos).mp (by simpa using hvm2.trans (by linarith [h.beta_pos]))
      have hv_eq := shiftFract_pred_of_gt h.irrational_beta h.beta_pos h.beta_lt_one hpos hv.1
      simp only [Nat.add_sub_cancel] at hv_eq
      exact ⟨hu.1, hu.2, hv.1, by linarith⟩
  · rintro ⟨hk, ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu1, hu2, hv1, hv2⟩⟩
    · obtain ⟨n, hn, hnm⟩ := (mem_websterSet_iff).mp
        ((mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one hk).mpr hv)
      refine ⟨n, hn, ?_⟩
      rw [(alg1BSeq_eq_self h.irrational_alpha h.beta_pos hn).mpr (hnm ▸ hu), hnm]
    · have hv_lt : 1 - β < shiftFract β k := by linarith [h.beta_pos]
      have hvb := (shiftFract_succ_lt_iff h.irrational_beta h.beta_pos h.beta_lt_one k).mpr hv_lt
      obtain ⟨n, hn, hnm⟩ := (mem_websterSet_iff).mp
        ((mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one (by omega : 0 < k + 1)).mpr hvb)
      have hua := (shiftFract_succ_lt_iff h.irrational_alpha h.alpha_pos h.alpha_lt_one k).mpr hu
      have hvb2 : β / 2 < shiftFract β (k + 1) := by
        rw [shiftFract_succ_of_gt h.irrational_beta h.beta_pos h.beta_lt_one hv_lt]; linarith
      have heq := (alg1BSeq_eq_sub_one h.beta_pos hn).mpr ⟨hnm ▸ hua, hnm ▸ hvb2⟩
      exact ⟨n, hn, by omega⟩
    · have hvb_pred := shiftFract_pred_of_gt h.irrational_beta h.beta_pos h.beta_lt_one hk hv1
      have hv_half : shiftFract β (k - 1) < β / 2 := by linarith
      have hk1_pos : 0 < k - 1 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, shiftFract_zero] at hv_half; linarith [h.beta_lt_half]
      obtain ⟨n, hn, hnm⟩ := (mem_websterSet_iff).mp
        ((mem_websterSet_iff_shiftFract h.beta_pos h.beta_lt_one hk1_pos).mpr
          (hv_half.trans (by linarith [h.beta_pos])))
      have hua := (shiftFract_pred_lt_iff h.irrational_alpha h.alpha_pos h.alpha_lt_one
        h.alpha_lt_half hk).mpr ⟨hu1, hu2⟩
      have heq := (alg1BSeq_eq_add_one h.irrational_beta h.beta_pos hn).mpr
        ⟨hnm ▸ hua, hnm ▸ hv_half⟩
      exact ⟨n, hn, by omega⟩

/-- Equivalence of Algorithms 1 and 2 on the third part: `alg1CSet α β = alg2CSet α β`. -/
theorem alg1CSet_eq_alg2CSet {α β γ : ℝ} (h : AbcCondition α β γ) :
    alg1CSet α β = alg2CSet α β := by
  rw [alg1CSet_def, alg2CSet_def, websterSet_eq_alg2ASet h.alpha_pos h.alpha_lt_one,
    alg1BSet_eq_alg2BSet h]

/-- Under `AbcCondition α β γ`, the three sets produced by Algorithm 1 partition
$\mathbb{N}_{>0}$. -/
theorem isNatPartition₃_alg1 {α β γ : ℝ} (h : AbcCondition α β γ) :
    IsNatPartition₃ (websterSet α) (alg1BSet α β) (alg1CSet α β) := by
  rw [websterSet_eq_alg2ASet h.alpha_pos h.alpha_lt_one, alg1BSet_eq_alg2BSet h,
    alg1CSet_eq_alg2CSet h]
  exact isNatPartition₃_alg2 h.alpha_lt_half

/-- Under `AbcCondition α β γ`, `alg1CSet α β` is infinite. -/
theorem alg1CSet_infinite {α β γ : ℝ} (h : AbcCondition α β γ) :
    (alg1CSet α β).Infinite := by
  classical
  intro hfin
  set M : ℕ := hfin.toFinset.card
  obtain ⟨n, hn⟩ := exists_nat_gt (((M : ℝ) + 2) / γ)
  have hsum := (isNatPartition₃_alg1 h).countingFun_add_eq n
  have ha_le : (countingFun (websterSet α) n : ℝ) ≤ (n : ℝ) * α + 1 / 2 := by
    rw [countingFun_websterSet h.alpha_pos h.alpha_lt_one n]
    exact Nat.floor_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.alpha_pos.le) (by norm_num))
  set k : ℕ := countingFun (alg1BSet α β) n
  have hbk_le : alg1BSeq α β k ≤ n :=
    (le_countingFun_iff_of_strictMono (alg1BSeq_strictMono α h.beta_pos h.beta_lt_half)
      (alg1BSeq_zero α β) (alg1BSet_def α β).symm k n).mpr le_rfl
  have hwb_le : websterSeq β k ≤ n + 1 := by
    have := abs_le.mp (alg1BSeq_abs_sub_le_one α β k); omega
  have hk_le : k ≤ countingFun (websterSet β) (n + 1) :=
    (le_countingFun_iff_of_strictMono (websterSeq_strictMono h.beta_pos h.beta_lt_one)
      (websterSeq_zero β) (websterSet_def β).symm k (n + 1)).mp hwb_le
  have hb_le : (k : ℝ) ≤ (n : ℝ) * β + 3 / 2 := by
    have h1 : (k : ℝ) ≤ (countingFun (websterSet β) (n + 1) : ℝ) := by exact_mod_cast hk_le
    rw [countingFun_websterSet h.beta_pos h.beta_lt_one (n + 1)] at h1
    have h2 : (⌊((n + 1 : ℕ) : ℝ) * β + 1 / 2⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * β + 1 / 2 :=
      Nat.floor_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.beta_pos.le) (by norm_num))
    push_cast at h1 h2; linarith [h.beta_lt_one]
  have hc_le : countingFun (alg1CSet α β) n ≤ M := by
    rw [countingFun_eq_card_filter]
    exact Finset.card_le_card fun x hx ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hsum_real : (countingFun (websterSet α) n : ℝ) + (k : ℝ) +
      (countingFun (alg1CSet α β) n : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hM_real : (countingFun (alg1CSet α β) n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hc_le
  have hngamma : (M : ℝ) + 2 < (n : ℝ) * γ := (div_lt_iff₀ h.gamma_pos).mp hn
  have hlin : (n : ℝ) * α + (n : ℝ) * β + (n : ℝ) * γ = (n : ℝ) := by
    linear_combination (n : ℝ) * h.sum_eq_one
  linarith

/-- Under `AbcCondition α β γ`, `alg1CSeq α β` is strictly increasing on $\mathbb{N}$. -/
theorem alg1CSeq_strictMono {α β γ : ℝ} (h : AbcCondition α β γ) :
    StrictMono (alg1CSeq α β) :=
  alg1CSeq_strictMono_of_infinite (alg1CSet_infinite h)

/-- Under `AbcCondition α β γ`, every positive-indexed term of `alg1CSeq α β` lies in
`alg1CSet α β`. -/
theorem alg1CSeq_mem {α β γ : ℝ} (h : AbcCondition α β γ) {n : ℕ} (hn : 0 < n) :
    alg1CSeq α β n ∈ alg1CSet α β :=
  alg1CSeq_mem_of_infinite (alg1CSet_infinite h) hn

/-- Under `AbcCondition α β γ`, the positive image of `alg1CSeq α β` equals `alg1CSet α β`. -/
theorem alg1CSeq_image_eq {α β γ : ℝ} (h : AbcCondition α β γ) :
    alg1CSeq α β '' Set.Ioi 0 = alg1CSet α β :=
  alg1CSeq_image_of_infinite (alg1CSet_infinite h)

end Papers.arxiv_2006_16237
