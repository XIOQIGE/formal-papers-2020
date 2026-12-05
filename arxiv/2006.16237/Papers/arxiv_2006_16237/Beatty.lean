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
public import Papers.arxiv_2006_16237.Auxiliary
public import PaperLib.NumberTheory.Beatty.Basic

/-!
# Two-Part Partitions and Three-Part Beatty Perturbation Partitions

Formalizes the Beatty and Webster partition theorems from Section 1 of
`main.tex` (`arXiv:2006.16237v4`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2006_16237.beattySeq`, `Papers.arxiv_2006_16237.beattySet`: the Beatty
  sequence $B_\alpha(n) = \lfloor n / \alpha \rfloor_+$ and its positive range.
- `Papers.arxiv_2006_16237.beatty_partition_two`,
  `Papers.arxiv_2006_16237.isNatPartition_beatty_two`: Rayleigh/Beatty's two-part partition
  theorem (Theorem 1.1).
- `Papers.arxiv_2006_16237.webster_partition_two`,
  `Papers.arxiv_2006_16237.isNatPartition_webster_two`: two-part partition of $\mathbb{N}_{>0}$
  into complementary Webster sequences (Theorem 1.2).
- `Papers.arxiv_2006_16237.beatty_partition_three`: three-part partition into one exact
  Beatty sequence and two bounded perturbations within $\pm 1$ and $\pm 2$ (Theorem 1.3).

## Source correspondence

- Section 1 (`Beatty sequences`): `beattySeq`, `beattySet`.
- Theorem 1.1: `beatty_partition_two`, `isNatPartition_beatty_two`.
- Theorem 1.2: `webster_partition_two`, `isNatPartition_webster_two`.
- Theorem 1.3: `beatty_partition_three`.
-/

public section

namespace Papers.arxiv_2006_16237

/-! ### Beatty sequences -/

/-- The Beatty sequence of density $\alpha$, sending $n \in \mathbb{N}$ to
$\lfloor n / \alpha \rfloor_+$, defined via `Beatty.natSeq (1 / α)`. -/
noncomputable def beattySeq (α : ℝ) (n : ℕ) : ℕ :=
  Beatty.natSeq (1 / α) n

/-- Definitional unfolding of `beattySeq`. -/
theorem beattySeq_def (α : ℝ) (n : ℕ) : beattySeq α n = Beatty.natSeq (1 / α) n := by rfl

/-- At index $0$, `beattySeq` evaluates to $0$. -/
@[simp, grind =]
theorem beattySeq_zero (α : ℝ) : beattySeq α 0 = 0 := by
  rw [beattySeq_def, Beatty.natSeq_zero]

/-- Explicit floor expression for `beattySeq α n`. -/
theorem beattySeq_eq_floor (α : ℝ) (n : ℕ) : beattySeq α n = ⌊(n : ℝ) / α⌋₊ := by
  rw [beattySeq_def, Beatty.natSeq_def, mul_one_div]

/-- For $0 < \alpha \le 1$ and $n > 0$, `beattySeq α n` is positive. -/
theorem beattySeq_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 0 < n) :
    0 < beattySeq α n := by
  rw [beattySeq_def]
  exact Beatty.natSeq_pos ((one_le_div hα0).mpr hα1) hn

/-- For $0 < \alpha < 1$, `beattySeq α` is strictly increasing on $\mathbb{N}$. -/
theorem beattySeq_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (beattySeq α) := by
  intro m n hmn
  rw [beattySeq_def, beattySeq_def]
  exact Beatty.natSeq_strictMono ((one_lt_div hα0).mpr hα1) hmn

/-- For $0 < \alpha < 1$, `beattySeq α` is injective. -/
theorem beattySeq_injective {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Injective (beattySeq α) :=
  (beattySeq_strictMono hα0 hα1).injective

/-- The set of positive-indexed values of the Beatty sequence of density $\alpha$. -/
noncomputable def beattySet (α : ℝ) : Set ℕ :=
  beattySeq α '' Set.Ioi 0

/-- Definitional unfolding of `beattySet`. -/
theorem beattySet_def (α : ℝ) : beattySet α = beattySeq α '' Set.Ioi 0 := by rfl

/-- Membership characterization for `beattySet`. -/
theorem mem_beattySet_iff {α : ℝ} {m : ℕ} :
    m ∈ beattySet α ↔ ∃ n : ℕ, 0 < n ∧ beattySeq α n = m :=
  Iff.rfl

/-- Every element of `beattySet α` is positive when $0 < \alpha \le 1$. -/
theorem pos_of_mem_beattySet {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    (hm : m ∈ beattySet α) : 0 < m := by
  obtain ⟨n, hn, rfl⟩ := hm
  exact beattySeq_pos hα0 hα1 hn

/-- For $0 < \alpha \le 1$, `beattySet α` is a subset of $\mathbb{N}_{>0}$. -/
theorem beattySet_subset_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    beattySet α ⊆ Set.Ioi 0 :=
  fun _ hm ↦ pos_of_mem_beattySet hα0 hα1 hm

private lemma beattySet_eq_natSeq_image (α : ℝ) :
    beattySet α = Beatty.natSeq (1 / α) '' Set.Ioi 0 := by
  ext m
  simp only [mem_beattySet_iff, Set.mem_image, Set.mem_Ioi, beattySeq_def]

/-! ### Two-part Beatty and Webster partitions -/

/-- Characterization of `IsNatPartition (Fin 2) ![A, B]`. -/
theorem isNatPartition_fin2_iff (A B : Set ℕ) :
    IsNatPartition (Fin 2) ![A, B] ↔
      A ⊆ Set.Ioi 0 ∧ B ⊆ Set.Ioi 0 ∧ Disjoint A B ∧ A ∪ B = Set.Ioi 0 := by
  rw [isNatPartition_def]
  have hsub : (∀ i : Fin 2, ![A, B] i ⊆ Set.Ioi 0) ↔ A ⊆ Set.Ioi 0 ∧ B ⊆ Set.Ioi 0 :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hA, hB⟩ i ↦ by fin_cases i <;> assumption⟩
  have hpair : Pairwise (fun i j : Fin 2 ↦ Disjoint (![A, B] i) (![A, B] j)) ↔
      Disjoint A B := by
    constructor
    · intro hp; exact @hp 0 1 (by decide)
    · intro hAB i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hAB
      · exact hAB.symm
      · exact absurd rfl hij
  have hunion : (⋃ i : Fin 2, ![A, B] i) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i <;> tauto
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  rw [hsub, hpair, hunion]
  tauto

private lemma holderConjugate_inv_of_add_eq_one {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hab : α + β = 1) : (1 / α).HolderConjugate (1 / β) := by
  refine ⟨?_, one_div_pos.mpr hα0, one_div_pos.mpr hβ0⟩
  rw [inv_one, one_div, inv_inv, one_div, inv_inv, hab]

/-- **Beatty's theorem (Theorem 1.1)**: positive irrational numbers $\alpha, \beta$ with
$\alpha + \beta = 1$ induce a partition of $\mathbb{N}_{>0}$ into $B_\alpha$ and $B_\beta$. -/
theorem beatty_partition_two {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hab : α + β = 1) :
    Disjoint (beattySet α) (beattySet β) ∧ beattySet α ∪ beattySet β = Set.Ioi 0 := by
  have hrs : (1 / α).HolderConjugate (1 / β) := holderConjugate_inv_of_add_eq_one hα0 hβ0 hab
  have hira : Irrational (1 / α) := by rw [one_div]; exact hα.inv
  have hirb : Irrational (1 / β) := by rw [one_div]; exact hβ.inv
  rw [beattySet_eq_natSeq_image α, beattySet_eq_natSeq_image β]
  refine ⟨Beatty.disjoint_natSeq_pos hrs hira, ?_⟩
  rw [Set.union_comm]
  exact Beatty.natSeq_pos_union hrs.symm hirb

/-- `IsNatPartition` formulation of `beatty_partition_two`. -/
theorem isNatPartition_beatty_two {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hab : α + β = 1) :
    IsNatPartition (Fin 2) ![beattySet α, beattySet β] := by
  have hpart := beatty_partition_two hα hβ hα0 hβ0 hab
  exact (isNatPartition_fin2_iff (beattySet α) (beattySet β)).mpr
    ⟨beattySet_subset_Ioi hα0 (by linarith), beattySet_subset_Ioi hβ0 (by linarith),
      hpart.1, hpart.2⟩

/-- For positive irrationals $\alpha, \beta$ summing to $1$, the shifted fractional parts satisfy
`shiftFract α m + shiftFract β m = 1` for every $m \in \mathbb{N}$. -/
theorem shiftFract_add_eq_one {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hab : α + β = 1) (m : ℕ) :
    shiftFract α m + shiftFract β m = 1 := by
  have hsum : ((m : ℝ) * α + 1 / 2) + ((m : ℝ) * β + 1 / 2) = (((m + 1 : ℤ) : ℝ)) := by
    push_cast
    linarith [show (m : ℝ) * α + (m : ℝ) * β = (m : ℝ) by linear_combination (m : ℝ) * hab]
  have hfr := fract_add_eq ((m : ℝ) * α + 1 / 2) ((m : ℝ) * β + 1 / 2)
  rw [hsum, Int.fract_intCast, ← shiftFract_def, ← shiftFract_def] at hfr
  have hposa : 0 < shiftFract α m := shiftFract_pos_of_irrational hα m
  have hposb : 0 < shiftFract β m := shiftFract_pos_of_irrational hβ m
  have hlt_a : shiftFract α m < 1 := shiftFract_lt_one α m
  have hlt_b : shiftFract β m < 1 := shiftFract_lt_one β m
  rcases carryDelta_zero_or_one (shiftFract α m) (shiftFract β m) with hd | hd
  · rw [hd, Int.cast_zero, sub_zero] at hfr; linarith
  · rw [hd, Int.cast_one] at hfr; linarith

/-- **Two-part Webster partition (Theorem 1.2)**: positive irrational numbers
$\alpha, \beta$ with $\alpha + \beta = 1$ induce a partition of $\mathbb{N}_{>0}$ into the
Webster sequences $W_\alpha$ and $W_\beta$. -/
theorem webster_partition_two {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hab : α + β = 1) :
    Disjoint (websterSet α) (websterSet β) ∧ websterSet α ∪ websterSet β = Set.Ioi 0 := by
  have hα1 : α < 1 := by linarith
  have hβ1 : β < 1 := by linarith
  constructor
  · rw [Set.disjoint_left]
    intro m hmA hmB
    have hmpos : 0 < m := pos_of_mem_websterSet hα0 hmA
    have hu := (mem_websterSet_iff_shiftFract hα0 hα1 hmpos).mp hmA
    have hv := (mem_websterSet_iff_shiftFract hβ0 hβ1 hmpos).mp hmB
    linarith [shiftFract_add_eq_one hα hβ hab m]
  · ext m
    simp only [Set.mem_union, Set.mem_Ioi]
    constructor
    · rintro (hm | hm)
      · exact pos_of_mem_websterSet hα0 hm
      · exact pos_of_mem_websterSet hβ0 hm
    · intro hmpos
      rcases lt_or_gt_of_ne (shiftFract_ne_alpha hα m) with hu | hu
      · exact Or.inl ((mem_websterSet_iff_shiftFract hα0 hα1 hmpos).mpr hu)
      · have hv : shiftFract β m < β := by
          linarith [shiftFract_add_eq_one hα hβ hab m]
        exact Or.inr ((mem_websterSet_iff_shiftFract hβ0 hβ1 hmpos).mpr hv)

/-- `IsNatPartition` formulation of `webster_partition_two`. -/
theorem isNatPartition_webster_two {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hab : α + β = 1) :
    IsNatPartition (Fin 2) ![websterSet α, websterSet β] := by
  have hpart := webster_partition_two hα hβ hα0 hβ0 hab
  exact (isNatPartition_fin2_iff (websterSet α) (websterSet β)).mpr
    ⟨websterSet_subset_Ioi hα0, websterSet_subset_Ioi hβ0, hpart.1, hpart.2⟩

/-! ### Three-part Beatty perturbation partition (Theorem 1.3) -/

/-- Counting function of `beattySet δ` at $m \in \mathbb{N}$ for irrational $\delta \in (0, 1)$:
$B_\delta(m) = \lfloor (m + 1) \delta \rfloor_+$. -/
theorem countingFun_beattySet {δ : ℝ} (hδ : Irrational δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (m : ℕ) : countingFun (beattySet δ) m = ⌊((m + 1 : ℕ) : ℝ) * δ⌋₊ := by
  have hiff : ∀ n : ℕ, n ≤ countingFun (beattySet δ) m ↔ n ≤ ⌊((m + 1 : ℕ) : ℝ) * δ⌋₊ := by
    intro n
    rw [← le_countingFun_iff_of_strictMono (beattySeq_strictMono hδ0 hδ1) (beattySeq_zero δ)
      (beattySet_def δ).symm n m, beattySeq_eq_floor δ n]
    have hnn_div : 0 ≤ (n : ℝ) / δ := div_nonneg (Nat.cast_nonneg n) hδ0.le
    have hnn_mul : 0 ≤ ((m + 1 : ℕ) : ℝ) * δ :=
      mul_nonneg (Nat.cast_nonneg (m + 1)) hδ0.le
    rw [← Nat.lt_succ_iff, Nat.floor_lt hnn_div, div_lt_iff₀ hδ0, Nat.le_floor_iff hnn_mul]
    have hirr : Irrational (((m + 1 : ℕ) : ℝ) * δ) := hδ.natCast_mul (Nat.succ_ne_zero m)
    exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h (hirr.ne_nat n).symm⟩
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Membership criterion for `beattySet δ` when $\delta \in (0, 1)$ is irrational: for $k > 0$,
$k \in B_\delta \iff 1 - \delta < \{k \delta\}$. -/
theorem mem_beattySet_iff_fract {δ : ℝ} (hδ : Irrational δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 0 < k) : k ∈ beattySet δ ↔ 1 - δ < Int.fract ((k : ℝ) * δ) := by
  rw [mem_iff_countingFun_eq_succ_of_subset_Ioi (beattySet_subset_Ioi hδ0 hδ1.le) k]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  rw [countingFun_beattySet hδ hδ0 hδ1 (m + 1), countingFun_beattySet hδ hδ0 hδ1 m]
  set x : ℝ := ((m + 1 : ℕ) : ℝ) * δ
  have hsucc : ((m + 2 : ℕ) : ℝ) * δ = x + δ := by dsimp only [x]; push_cast; ring
  have hcast : ⌊x + δ⌋₊ = ⌊x⌋₊ + 1 ↔ ⌊x + δ⌋ = ⌊x⌋ + 1 := by
    have h1 := Int.natCast_floor_eq_floor (by dsimp only [x]; positivity : 0 ≤ x + δ)
    have h2 := Int.natCast_floor_eq_floor (by dsimp only [x]; positivity : 0 ≤ x)
    omega
  rw [hsucc, hcast,
    show x + δ = (⌊x⌋ : ℝ) + (Int.fract x + δ) by linarith [Int.floor_add_fract x],
    Int.floor_intCast_add]
  have hfx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases hlt : 1 - δ < Int.fract x
  · have hfl : ⌊Int.fract x + δ⌋ = 1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]
    exact iff_of_true (by omega) hlt
  · have hle : Int.fract x + δ ≤ 1 := by linarith [not_lt.mp hlt]
    have hne : Int.fract x + δ ≠ 1 := by
      intro heq
      have hxd : ((m + 2 : ℕ) : ℝ) * δ = ((⌊x⌋ + 1 : ℤ) : ℝ) := by
        rw [hsucc]; push_cast; linarith [Int.floor_add_fract x]
      exact (hδ.natCast_mul (Nat.succ_ne_zero (m + 1))).ne_int (⌊x⌋ + 1) hxd
    have hfl : ⌊Int.fract x + δ⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by
        norm_num; exact lt_of_le_of_ne hle hne⟩
    rw [hfl]
    exact iff_of_false (by omega) hlt

private lemma beattySeq_succ_ge_add_two {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (n : ℕ) :
    beattySeq δ n + 2 ≤ beattySeq δ (n + 1) := by
  rw [beattySeq_eq_floor δ n, beattySeq_eq_floor δ (n + 1)]
  have hfl : (⌊(n : ℝ) / δ⌋₊ : ℝ) ≤ (n : ℝ) / δ :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hδ0.le)
  have h2inv : (2 : ℝ) < 1 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
  have hstep : ((n + 1 : ℕ) : ℝ) / δ = (n : ℝ) / δ + 1 / δ := by push_cast; ring
  have hle : ((⌊(n : ℝ) / δ⌋₊ + 2 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) / δ := by
    calc ((⌊(n : ℝ) / δ⌋₊ + 2 : ℕ) : ℝ)
        = (⌊(n : ℝ) / δ⌋₊ : ℝ) + 2 := by push_cast; rfl
      _ ≤ (n : ℝ) / δ + 2 := by linarith
      _ < (n : ℝ) / δ + 1 / δ := by linarith
      _ = ((n + 1 : ℕ) : ℝ) / δ := hstep.symm
  exact Nat.le_floor hle.le

private lemma two_le_beattySeq_of_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2)
    {n : ℕ} (hn : 0 < n) : 2 ≤ beattySeq δ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h0 : 2 ≤ beattySeq δ 1 := by
    simpa [beattySeq_zero] using beattySeq_succ_ge_add_two hδ0 hδ2 0
  exact h0.trans ((beattySeq_strictMono hδ0 (hδ2.trans (by norm_num))).monotone
    (Nat.succ_pos k))

private lemma sub_one_notMem_beattySet_of_mem {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2)
    {m : ℕ} (hm : m ∈ beattySet δ) : m - 1 ∉ beattySet δ := by
  rintro hsub
  obtain ⟨i, hi, rfl⟩ := hm
  obtain ⟨j, hj, hj_eq⟩ := hsub
  have h2 : 2 ≤ beattySeq δ i := two_le_beattySeq_of_lt_half hδ0 hδ2 hi
  have hlt : beattySeq δ j < beattySeq δ i := by omega
  have hji : j < i := (beattySeq_strictMono hδ0 (hδ2.trans (by norm_num))).lt_iff_lt.mp hlt
  have hmono := (beattySeq_strictMono hδ0 (hδ2.trans (by norm_num))).monotone
    (by omega : j + 1 ≤ i)
  have hgap := beattySeq_succ_ge_add_two hδ0 hδ2 j
  omega

private noncomputable def beattyPerturbB (α β : ℝ) (n : ℕ) : ℕ := by
  classical exact if beattySeq β n ∈ beattySet α then beattySeq β n - 1 else beattySeq β n

private lemma beattyPerturbB_def (α β : ℝ) (n : ℕ) :
    beattyPerturbB α β n =
      @ite ℕ (beattySeq β n ∈ beattySet α) (Classical.propDecidable _)
        (beattySeq β n - 1) (beattySeq β n) := by
  rfl

private lemma beattyPerturbB_zero (α β : ℝ) : beattyPerturbB α β 0 = 0 := by
  classical rw [beattyPerturbB_def]; simp

private lemma beattyPerturbB_strictMono {α β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 1 / 2) :
    StrictMono (beattyPerturbB α β) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  classical
  have hle : beattyPerturbB α β n ≤ beattySeq β n := by
    rw [beattyPerturbB_def]; split_ifs <;> omega
  have hge : beattySeq β (n + 1) - 1 ≤ beattyPerturbB α β (n + 1) := by
    rw [beattyPerturbB_def]; split_ifs <;> omega
  have hgap := beattySeq_succ_ge_add_two hβ0 hβ2 n
  omega

private lemma beattyPerturbB_abs_sub_le_one {α β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 1 / 2)
    (n : ℕ) : |(beattyPerturbB α β n : ℤ) - (beattySeq β n : ℤ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [beattyPerturbB_zero]
  · have h2 := two_le_beattySeq_of_lt_half hβ0 hβ2 hn
    classical
    rw [beattyPerturbB_def]
    split_ifs
    · rw [abs_le]; constructor <;> omega
    · simp

private lemma beattyPerturbB_pos {α β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 1 / 2)
    {n : ℕ} (hn : 0 < n) : 0 < beattyPerturbB α β n := by
  have h2 := two_le_beattySeq_of_lt_half hβ0 hβ2 hn
  classical
  rw [beattyPerturbB_def]; split_ifs <;> omega

private lemma disjoint_beattySet_beattyPerturbB {α β : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2) :
    Disjoint (beattySet α) (beattyPerturbB α β '' Set.Ioi 0) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨n, _, rfl⟩
  classical
  rw [beattyPerturbB_def] at hx
  split_ifs at hx with hmem
  · exact sub_one_notMem_beattySet_of_mem hα0 hα2 hmem hx
  · exact hmem hx

private lemma countingFun_beattyPerturbB {α β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 1 / 2) (m : ℕ)
    [Decidable (m + 1 ∈ beattySet α ∩ beattySet β)] :
    countingFun (beattyPerturbB α β '' Set.Ioi 0) m =
      countingFun (beattySet β) m + if m + 1 ∈ beattySet α ∩ beattySet β then 1 else 0 := by
  have hβ1 : β < 1 := hβ2.trans (by norm_num)
  set k : ℕ := countingFun (beattySet β) m
  set k' : ℕ := countingFun (beattyPerturbB α β '' Set.Ioi 0) m
  have hk_iff : ∀ n : ℕ, n ≤ k ↔ beattySeq β n ≤ m := fun n ↦
    (le_countingFun_iff_of_strictMono (beattySeq_strictMono hβ0 hβ1) (beattySeq_zero β)
      (beattySet_def β).symm n m).symm
  have hk'_iff : ∀ n : ℕ, n ≤ k' ↔ beattyPerturbB α β n ≤ m := fun n ↦
    (le_countingFun_iff_of_strictMono (beattyPerturbB_strictMono hβ0 hβ2)
      (beattyPerturbB_zero α β) rfl n m).symm
  have hk_le : k ≤ k' := by
    rw [hk'_iff]
    have hbk := (hk_iff k).mp le_rfl
    classical
    have hle : beattyPerturbB α β k ≤ beattySeq β k := by
      rw [beattyPerturbB_def]; split_ifs <;> omega
    exact hle.trans hbk
  have hk'_le : k' ≤ k + 1 := by
    by_contra hgt; push Not at hgt
    have hk2 : beattyPerturbB α β (k + 2) ≤ m := (hk'_iff (k + 2)).mp hgt
    have hm_lt : m < beattySeq β (k + 1) := by
      by_contra hle; push Not at hle
      have : k + 1 ≤ k := (hk_iff (k + 1)).mpr hle
      omega
    have hgap : beattySeq β (k + 1) + 2 ≤ beattySeq β (k + 2) := by
      simpa [Nat.add_assoc] using beattySeq_succ_ge_add_two hβ0 hβ2 (k + 1)
    classical
    have hge : beattySeq β (k + 2) - 1 ≤ beattyPerturbB α β (k + 2) := by
      rw [beattyPerturbB_def]; split_ifs <;> omega
    omega
  have hsucc_iff : k + 1 ≤ k' ↔ m + 1 ∈ beattySet α ∩ beattySet β := by
    rw [hk'_iff]
    have hm_lt : m < beattySeq β (k + 1) := by
      by_contra hle; push Not at hle
      have : k + 1 ≤ k := (hk_iff (k + 1)).mpr hle
      omega
    constructor
    · intro hbt
      classical
      rw [beattyPerturbB_def] at hbt
      split_ifs at hbt with hmemA
      · have heq : beattySeq β (k + 1) = m + 1 := by omega
        exact ⟨heq ▸ hmemA, (mem_beattySet_iff).mpr ⟨k + 1, Nat.succ_pos k, heq⟩⟩
      · omega
    · rintro ⟨hmemA, n, hn, hnm⟩
      have hn_le : n ≤ k + 1 := by
        by_contra hgt; push Not at hgt
        have hk1_le : k + 1 ≤ n - 1 := by omega
        have hlt_n := (beattySeq_strictMono hβ0 hβ1).monotone hk1_le
        have hgap := beattySeq_succ_ge_add_two hβ0 hβ2 (n - 1)
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
        rw [hsub] at hgap
        omega
      have hk1_le_n : k + 1 ≤ n := by
        by_contra hlt; push Not at hlt
        have hn_le_k : n ≤ k := by omega
        have := (hk_iff n).mp hn_le_k
        omega
      have heq : n = k + 1 := by omega
      subst heq
      classical
      rw [beattyPerturbB_def]
      split_ifs with hmem
      · omega
      · exact absurd (hnm.symm ▸ hmemA) hmem
  split_ifs with hmem
  · have := hsucc_iff.mpr hmem; omega
  · have : ¬ (k + 1 ≤ k') := fun h ↦ hmem (hsucc_iff.mp h)
    omega

private lemma beattyCt_diff_eq {α β γ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hγ : Irrational γ) (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) (hsum : α + β + γ = 1) (m : ℕ) :
    (countingFun (Set.Ioi 0 \ (beattySet α ∪ (beattyPerturbB α β '' Set.Ioi 0))) m : ℤ) -
        (countingFun (beattySet γ) m : ℤ) =
      carryDelta (Int.fract (((m + 1 : ℕ) : ℝ) * α)) (Int.fract (((m + 1 : ℕ) : ℝ) * β)) -
        by classical exact if m + 1 ∈ beattySet α ∩ beattySet β then 1 else 0 := by
  classical
  set BtSet : Set ℕ := beattyPerturbB α β '' Set.Ioi 0
  set CtSet : Set ℕ := Set.Ioi 0 \ (beattySet α ∪ BtSet)
  set x : ℝ := ((m + 1 : ℕ) : ℝ) * α
  set y : ℝ := ((m + 1 : ℕ) : ℝ) * β
  set z : ℝ := ((m + 1 : ℕ) : ℝ) * γ
  set e : ℤ := if m + 1 ∈ beattySet α ∩ beattySet β then 1 else 0
  have hα1 : α < 1 := hα2.trans (by norm_num)
  have hβ1 : β < 1 := hβ2.trans (by norm_num)
  have hγ1 : γ < 1 := by linarith
  have hsubA : beattySet α ⊆ Set.Ioi 0 := beattySet_subset_Ioi hα0 hα1.le
  have hsubB : BtSet ⊆ Set.Ioi 0 := by rintro _ ⟨n, hn, rfl⟩; exact beattyPerturbB_pos hβ0 hβ2 hn
  have hpart : IsNatPartition₃ (beattySet α) BtSet CtSet := by
    rw [isNatPartition₃_def]
    refine ⟨hsubA, hsubB, Set.sdiff_subset, disjoint_beattySet_beattyPerturbB hα0 hα2, ?_, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun _ hA hC ↦ hC.2 (Or.inl hA)
    · exact Set.disjoint_left.mpr fun _ hB hC ↦ hC.2 (Or.inr hB)
    · exact Set.union_sdiff_cancel (Set.union_subset hsubA hsubB)
  have hsum_cf : countingFun (beattySet α) m + countingFun BtSet m + countingFun CtSet m = m :=
    hpart.countingFun_add_eq m
  have hcfA : (countingFun (beattySet α) m : ℤ) = ⌊x⌋ := by
    rw [countingFun_beattySet hα hα0 hα1 m]
    exact_mod_cast Int.natCast_floor_eq_floor (by positivity)
  have hcfB : (countingFun BtSet m : ℤ) = ⌊y⌋ + e := by
    rw [countingFun_beattyPerturbB hβ0 hβ2 m, countingFun_beattySet hβ hβ0 hβ1 m]
    have hfy : (⌊((m + 1 : ℕ) : ℝ) * β⌋₊ : ℤ) = ⌊y⌋ := Int.natCast_floor_eq_floor (by positivity)
    dsimp only [e]; split_ifs <;> omega
  have hcfC : (countingFun (beattySet γ) m : ℤ) = ⌊z⌋ := by
    rw [countingFun_beattySet hγ hγ0 hγ1 m]
    exact_mod_cast Int.natCast_floor_eq_floor (by positivity)
  have hxyz : x + y + z = (((m + 1 : ℤ) : ℝ)) := by
    dsimp only [x, y, z]; push_cast; linear_combination ((m : ℝ) + 1) * hsum
  have hfl_sum := floor_add_eq (x + y) z
  have hfl_xy := floor_add_eq x y
  rw [hxyz, Int.floor_intCast] at hfl_sum
  have hirr_z : Irrational z := hγ.natCast_mul (Nat.succ_ne_zero m)
  have hirr_xy : Irrational (x + y) := by
    rw [show x + y = ((m + 1 : ℤ) : ℝ) - z by linarith [hxyz]]
    exact hirr_z.intCast_sub (m + 1)
  have hfz_pos : 0 < Int.fract z := lt_of_le_of_ne (Int.fract_nonneg z) fun h0 ↦
    hirr_z.ne_int ⌊z⌋ (by linarith [Int.floor_add_fract z])
  have hfxy_pos : 0 < Int.fract (x + y) := lt_of_le_of_ne (Int.fract_nonneg (x + y)) fun h0 ↦
    hirr_xy.ne_int ⌊x + y⌋ (by linarith [Int.floor_add_fract (x + y)])
  have hfr_add := fract_add_eq (x + y) z
  rw [hxyz, Int.fract_intCast] at hfr_add
  have hfz_lt : Int.fract z < 1 := Int.fract_lt_one z
  have hfxy_lt : Int.fract (x + y) < 1 := Int.fract_lt_one (x + y)
  have hcd_one : carryDelta (Int.fract (x + y)) (Int.fract z) = 1 := by
    rcases carryDelta_zero_or_one (Int.fract (x + y)) (Int.fract z) with hd | hd
    · rw [hd, Int.cast_zero, sub_zero] at hfr_add; linarith
    · exact hd
  omega

private lemma beattyCt_diff_bounds {α β γ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hγ : Irrational γ) (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) (hsum : α + β + γ = 1) (m : ℕ) :
    countingFun (beattySet γ) m ≤
        countingFun (Set.Ioi 0 \ (beattySet α ∪ (beattyPerturbB α β '' Set.Ioi 0))) m ∧
      countingFun (Set.Ioi 0 \ (beattySet α ∪ (beattyPerturbB α β '' Set.Ioi 0))) m ≤
        countingFun (beattySet γ) m + 1 := by
  classical
  set CtSet : Set ℕ := Set.Ioi 0 \ (beattySet α ∪ (beattyPerturbB α β '' Set.Ioi 0))
  set x : ℝ := ((m + 1 : ℕ) : ℝ) * α
  set y : ℝ := ((m + 1 : ℕ) : ℝ) * β
  set e : ℤ := if m + 1 ∈ beattySet α ∩ beattySet β then 1 else 0
  have heq := beattyCt_diff_eq hα hβ hγ hα0 hβ0 hγ0 hα2 hβ2 hsum m
  change (countingFun CtSet m : ℤ) - (countingFun (beattySet γ) m : ℤ) =
    carryDelta (Int.fract x) (Int.fract y) - e at heq
  have hα1 : α < 1 := hα2.trans (by norm_num)
  have hβ1 : β < 1 := hβ2.trans (by norm_num)
  have hcd_le : carryDelta (Int.fract x) (Int.fract y) ≤ 1 := by
    rcases carryDelta_zero_or_one (Int.fract x) (Int.fract y) with hd | hd <;> omega
  have he_nonneg : 0 ≤ e := by dsimp only [e]; split_ifs <;> omega
  have hge0 : 0 ≤ carryDelta (Int.fract x) (Int.fract y) - e := by
    dsimp only [e]
    split_ifs with hmem
    · have ha := (mem_beattySet_iff_fract hα hα0 hα1 (Nat.succ_pos m)).mp hmem.1
      have hb := (mem_beattySet_iff_fract hβ hβ0 hβ1 (Nat.succ_pos m)).mp hmem.2
      have hsum_gt : 1 ≤ Int.fract x + Int.fract y := by linarith
      rw [carryDelta_eq_one_iff.mpr hsum_gt]
      norm_num
    · rcases carryDelta_zero_or_one (Int.fract x) (Int.fract y) with hd | hd <;> omega
  constructor <;> omega

private lemma beattyCt_infinite {α β γ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hγ : Irrational γ) (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hα2 : α < 1 / 2) (hβ2 : β < 1 / 2) (hsum : α + β + γ = 1) :
    (Set.Ioi 0 \ (beattySet α ∪ (beattyPerturbB α β '' Set.Ioi 0))).Infinite := by
  classical
  set CtSet : Set ℕ := Set.Ioi 0 \ (beattySet α ∪ (beattyPerturbB α β '' Set.Ioi 0))
  intro hfin
  set M : ℕ := hfin.toFinset.card
  obtain ⟨m, hm⟩ := exists_nat_gt (((M : ℝ) + 1) / γ)
  have hγ1 : γ < 1 := by linarith
  have hle_M : countingFun CtSet m ≤ M := by
    rw [countingFun_eq_card_filter]
    exact Finset.card_le_card fun x hx ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hge_C : countingFun (beattySet γ) m ≤ countingFun CtSet m :=
    (beattyCt_diff_bounds hα hβ hγ hα0 hβ0 hγ0 hα2 hβ2 hsum m).1
  have hcf : countingFun (beattySet γ) m = ⌊((m + 1 : ℕ) : ℝ) * γ⌋₊ :=
    countingFun_beattySet hγ hγ0 hγ1 m
  have hmul : ((M + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * γ := by
    have h1 : (M : ℝ) + 1 < (m : ℝ) * γ := (div_lt_iff₀ hγ0).mp hm
    push_cast; linarith [hγ0]
  have hfl : M + 1 ≤ ⌊((m + 1 : ℕ) : ℝ) * γ⌋₊ := Nat.le_floor hmul
  omega

/-- **Three-part Beatty perturbation partition (Theorem 1.3)**: given positive
irrational densities $\alpha, \beta, \gamma$ with $\max(\alpha, \beta) < \gamma$ and
$\alpha + \beta + \gamma = 1$, there exist strictly increasing sequences $\widetilde{b},
\widetilde{c} : \mathbb{N} \to \mathbb{N}$ starting at $0$ such that $B_\alpha,
\widetilde{B_\beta}, \widetilde{B_\gamma}$ partition $\mathbb{N}_{>0}$ and
$|\widetilde{b}(n) - B_\beta(n)| \le 1$, $|\widetilde{c}(n) - B_\gamma(n)| \le 2$ for all
$n \ge 1$. -/
theorem beatty_partition_three {α β γ : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hγ : Irrational γ) (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hmax : max α β < γ) (hsum : α + β + γ = 1) :
    ∃ bt ct : ℕ → ℕ,
      IsNatPartition₃ (beattySet α) (bt '' Set.Ioi 0) (ct '' Set.Ioi 0) ∧
      (StrictMono bt ∧ bt 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n → |(bt n : ℤ) - (beattySeq β n : ℤ)| ≤ 1) ∧
      (StrictMono ct ∧ ct 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n → |(ct n : ℤ) - (beattySeq γ n : ℤ)| ≤ 2) := by
  have hαγ : α < γ := lt_of_le_of_lt (le_max_left α β) hmax
  have hβγ : β < γ := lt_of_le_of_lt (le_max_right α β) hmax
  have hα2 : α < 1 / 2 := by linarith
  have hβ2 : β < 1 / 2 := by linarith
  have hα1 : α < 1 := hα2.trans (by norm_num)
  have hβ1 : β < 1 := hβ2.trans (by norm_num)
  have hγ1 : γ < 1 := by linarith
  set bt : ℕ → ℕ := beattyPerturbB α β
  set CtSet : Set ℕ := Set.Ioi 0 \ (beattySet α ∪ (bt '' Set.Ioi 0))
  set ct : ℕ → ℕ := fun n ↦ if n = 0 then 0 else Nat.nth (· ∈ CtSet) (n - 1)
  have hinf : CtSet.Infinite := beattyCt_infinite hα hβ hγ hα0 hβ0 hγ0 hα2 hβ2 hsum
  have hct_mono : StrictMono ct := by
    intro i j hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [ct, ↓reduceIte, hij.ne']
      exact (Set.sdiff_subset (Nat.nth_mem_of_infinite hinf (j - 1)))
    · simp only [ct, hi.ne', (hi.trans hij).ne', ↓reduceIte]
      exact Nat.nth_strictMono hinf (by omega)
  have hct_zero : ct 0 = 0 := by simp [ct]
  have hct_img : ct '' Set.Ioi 0 = CtSet := by
    ext m
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn0 : n ≠ 0 := (Set.mem_Ioi.mp hn).ne'
      simp only [ct, hn0, ↓reduceIte]
      exact Nat.nth_mem_of_infinite hinf (n - 1)
    · intro hm
      classical
      refine ⟨Nat.count (· ∈ CtSet) m + 1, Nat.succ_pos _, ?_⟩
      simp only [ct, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact Nat.nth_count hm
  have hpart : IsNatPartition₃ (beattySet α) (bt '' Set.Ioi 0) (ct '' Set.Ioi 0) := by
    rw [isNatPartition₃_def, hct_img]
    have hsubA : beattySet α ⊆ Set.Ioi 0 := beattySet_subset_Ioi hα0 hα1.le
    have hsubB : bt '' Set.Ioi 0 ⊆ Set.Ioi 0 := by
      rintro _ ⟨n, hn, rfl⟩; exact beattyPerturbB_pos hβ0 hβ2 hn
    refine ⟨hsubA, hsubB, Set.sdiff_subset, disjoint_beattySet_beattyPerturbB hα0 hα2, ?_, ?_, ?_⟩
    · exact Set.disjoint_left.mpr fun _ hA hC ↦ hC.2 (Or.inl hA)
    · exact Set.disjoint_left.mpr fun _ hB hC ↦ hC.2 (Or.inr hB)
    · exact Set.union_sdiff_cancel (Set.union_subset hsubA hsubB)
  refine ⟨bt, ct, hpart, ⟨beattyPerturbB_strictMono hβ0 hβ2, beattyPerturbB_zero α β,
    fun n _ ↦ beattyPerturbB_abs_sub_le_one hβ0 hβ2 n⟩, hct_mono, hct_zero, fun n hn ↦ ?_⟩
  have hct_le : ct n ≤ beattySeq γ n := by
    rw [le_countingFun_iff_of_strictMono hct_mono hct_zero hct_img]
    have hge := (beattyCt_diff_bounds hα hβ hγ hα0 hβ0 hγ0 hα2 hβ2 hsum (beattySeq γ n)).1
    change countingFun (beattySet γ) (beattySeq γ n) ≤ countingFun CtSet (beattySeq γ n) at hge
    have hcf := countingFun_eq_of_strictMono (beattySeq_strictMono hγ0 hγ1) (beattySeq_zero γ)
      (beattySet_def γ).symm n
    omega
  have hle_ct : beattySeq γ n ≤ ct n + 2 := by
    by_contra hlt; push Not at hlt
    set m : ℕ := beattySeq γ n - 3
    have hm_ct : ct n ≤ m := by omega
    have hn_le_ct : n ≤ countingFun CtSet m :=
      (le_countingFun_iff_of_strictMono hct_mono hct_zero hct_img n m).mp hm_ct
    have hm_lt_cn : countingFun (beattySet γ) m < n :=
      (countingFun_lt_iff_of_strictMono (beattySeq_strictMono hγ0 hγ1) (beattySeq_zero γ)
        (beattySet_def γ).symm n m).mpr (by omega)
    have hm2_lt_cn : countingFun (beattySet γ) (m + 2) < n :=
      (countingFun_lt_iff_of_strictMono (beattySeq_strictMono hγ0 hγ1) (beattySeq_zero γ)
        (beattySet_def γ).symm n (m + 2)).mpr (by omega)
    have hbd := beattyCt_diff_bounds hα hβ hγ hα0 hβ0 hγ0 hα2 hβ2 hsum m
    change countingFun (beattySet γ) m ≤ countingFun CtSet m ∧
      countingFun CtSet m ≤ countingFun (beattySet γ) m + 1 at hbd
    have hcf_m : countingFun (beattySet γ) m = n - 1 := by omega
    have hcf_ct : countingFun CtSet m = n := by omega
    have hmono_c : countingFun (beattySet γ) m ≤ countingFun (beattySet γ) (m + 2) :=
      countingFun_mono (beattySet γ) (by omega)
    have hcf_m2 : countingFun (beattySet γ) (m + 2) = countingFun (beattySet γ) m := by omega
    rw [countingFun_beattySet hγ hγ0 hγ1 (m + 2), countingFun_beattySet hγ hγ0 hγ1 m] at hcf_m2
    set x : ℝ := ((m + 1 : ℕ) : ℝ) * α
    set y : ℝ := ((m + 1 : ℕ) : ℝ) * β
    set z : ℝ := ((m + 1 : ℕ) : ℝ) * γ
    have heq := beattyCt_diff_eq hα hβ hγ hα0 hβ0 hγ0 hα2 hβ2 hsum m
    classical
    change (countingFun CtSet m : ℤ) - (countingFun (beattySet γ) m : ℤ) =
      carryDelta (Int.fract x) (Int.fract y) -
        (if m + 1 ∈ beattySet α ∩ beattySet β then (1 : ℤ) else 0) at heq
    have hdiff_one : (countingFun CtSet m : ℤ) - (countingFun (beattySet γ) m : ℤ) = 1 := by
      omega
    have hcd_le : carryDelta (Int.fract x) (Int.fract y) ≤ 1 := by
      rcases carryDelta_zero_or_one (Int.fract x) (Int.fract y) with hd | hd <;> omega
    have he0 : m + 1 ∉ beattySet α ∩ beattySet β := by
      intro hmem
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at heq
      omega
    have hcd1 : carryDelta (Int.fract x) (Int.fract y) = 1 := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h he0] at heq
      omega
    have hsum_ge : 1 ≤ Int.fract x + Int.fract y := carryDelta_eq_one_iff.mp hcd1
    have hz2 : ((m + 3 : ℕ) : ℝ) * γ = z + 2 * γ := by dsimp only [z]; push_cast; ring
    have hfl_z : ⌊z + 2 * γ⌋ = ⌊z⌋ := by
      have h1 : (⌊z + 2 * γ⌋₊ : ℤ) = (⌊z⌋₊ : ℤ) := by
        rw [← hz2]; exact_mod_cast hcf_m2
      rw [← Int.natCast_floor_eq_floor (by dsimp only [z]; positivity),
        ← Int.natCast_floor_eq_floor (by dsimp only [z]; positivity), h1]
    have hfz_lt : Int.fract z < 1 - 2 * γ := by
      have hlt1 : z + 2 * γ < (⌊z⌋ : ℝ) + 1 := by
        rw [← hfl_z]; exact Int.lt_floor_add_one (z + 2 * γ)
      linarith [Int.floor_add_fract z]
    have hxyz : x + y + z = (m : ℝ) + 1 := by
      dsimp only [x, y, z]; push_cast; linear_combination ((m : ℝ) + 1) * hsum
    have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
    have hfy1 : Int.fract y < 1 := Int.fract_lt_one y
    have hirr_z : Irrational z := hγ.natCast_mul (Nat.succ_ne_zero m)
    have hfz_pos : 0 < Int.fract z := lt_of_le_of_ne (Int.fract_nonneg z) fun h0 ↦
      hirr_z.ne_int ⌊z⌋ (by linarith [Int.floor_add_fract z])
    have hfr_int : Int.fract x + Int.fract y + Int.fract z =
        (((m + 1 : ℤ) - (⌊x⌋ + ⌊y⌋ + ⌊z⌋) : ℤ) : ℝ) := by
      push_cast; linarith [Int.floor_add_fract x, Int.floor_add_fract y, Int.floor_add_fract z]
    set k : ℤ := (m + 1 : ℤ) - (⌊x⌋ + ⌊y⌋ + ⌊z⌋)
    have hk_gt : (1 : ℝ) < (k : ℝ) := by rw [← hfr_int]; linarith
    have hk_lt : (k : ℝ) < 3 := by rw [← hfr_int]; linarith
    have hk_eq : k = 2 := by
      have hk1 : (1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk3 : k < (3 : ℤ) := by exact_mod_cast hk_lt
      omega
    have hfr_sum2 : Int.fract x + Int.fract y + Int.fract z = 2 := by
      rw [hfr_int, hk_eq]; norm_num
    have hxy_gt : 1 + 2 * γ < Int.fract x + Int.fract y := by linarith
    rw [Set.mem_inter_iff, not_and_or] at he0
    rcases he0 with ha | hb
    · have hxa : Int.fract x ≤ 1 - α :=
        not_lt.mp fun hlt ↦ ha ((mem_beattySet_iff_fract hα hα0 hα1 (Nat.succ_pos m)).mpr hlt)
      linarith
    · have hyb : Int.fract y ≤ 1 - β :=
        not_lt.mp fun hlt ↦ hb ((mem_beattySet_iff_fract hβ hβ0 hβ1 (Nat.succ_pos m)).mpr hlt)
      linarith
  rw [abs_le]
  constructor <;> omega

end Papers.arxiv_2006_16237
