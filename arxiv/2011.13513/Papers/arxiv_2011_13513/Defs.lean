module
/- Source paper attribution (adapted work):
   Adapted from: Melvyn B. Nathanson, "Multiplicative representations of integers and
   Ramsey's theorem", arXiv:2011.13513 (v2), https://arxiv.org/abs/2011.13513
   (in: Combinatorial and Additive Number Theory IV, Springer, 2021, pp. 409-423,
   DOI: 10.1007/978-3-030-67996-5). Copyright (c) 2020 Melvyn B. Nathanson, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.PNat.Interval

/-!
# Additive, Multiplicative, and Set-Partition Representation Functions

Core definitions, finiteness guarantees, `ℕ∞`-valued `liminf`/`limsup` characterizations, the
prime-partition multiplicative system example, ordered finset-partition multinomial formulas, and
the squarefree–prime-finset correspondence for Melvyn B. Nathanson, *Multiplicative representations
of integers and Ramsey's theorem* (`arXiv:2011.13513v2`). Following the source conventions,
$\mathbf{N} = \{1, 2, \ldots\}$ is modeled by `ℕ+`, $\mathbf{N}_0 = \{0, 1, \ldots\}$ by `ℕ`, and
$\mathbf{N}_0 \cup \{\infty\}$ by `ℕ∞`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2011_13513`:

* **Additive bases**: `addRepSet`, `finite_addRepSet`, `addRepFunc`, `one_le_addRepFunc_iff`,
  `IsAddBasis`, `isAddBasis_iff_forall_one_le_addRepFunc`, `isAddBasis_univ`,
  `IsAsymptoticAddBasis`, `isAsymptoticAddBasis_iff_exists_n₀`,
  `isAsymptoticAddBasis_iff_one_le_liminf`, `IsAddBasis.isAsymptoticAddBasis`.
* **Multiplicative bases, systems, and `ℕ∞` limits**: `limsup_natCast_eq_top_iff`,
  `natCast_le_liminf_iff`, `liminf_natCast_le_iff`, `liminf_natCast_eq_iff`,
  `limsup_natCast_le_iff`, `natCast_le_limsup_iff`, `limsup_natCast_eq_iff`, `mulRepSet`,
  `finite_mulRepSet`, `mulRepFunc`, `one_le_mulRepFunc_iff`, `IsMulBasis`,
  `isMulBasis_iff_forall_exists_prod`, `IsAsymptoticMulBasis`,
  `isAsymptoticMulBasis_iff_exists_n₀`, `isAsymptoticMulBasis_iff_one_le_liminf`,
  `IsMulBasis.isAsymptoticMulBasis`, `mulSysRepSet`, `finite_mulSysRepSet`, `mulSysRepFunc`,
  `mulSysRepFunc_const`, `IsMulSystem`, `isMulSystem_iff_forall_exists_prod`,
  `IsAsymptoticMulSystem`, `isAsymptoticMulSystem_iff_exists_n₀`,
  `isAsymptoticMulSystem_iff_one_le_liminf`, `IsMulSystem.isAsymptoticMulSystem`,
  `mulSysLimitPairs`.
* **Prime-partition example**: `primePartMulSystem`, `mulSysRepFunc_primePartMulSystem`,
  `isMulSystem_primePartMulSystem`, `liminf_mulSysRepFunc_primePartMulSystem`,
  `limsup_mulSysRepFunc_primePartMulSystem`, `exists_prime_partition`,
  `one_one_mem_mulSysLimitPairs`.
* **Set partitions, multinomial bounds, and squarefree bridge**: `setSysRepSet`,
  `finite_setSysRepSet`, `setSysRepFunc`, `setSysRepFunc_const`, `one_le_setSysRepFunc_iff`,
  `two_le_setSysRepFunc_iff`, `setBasisRepSet`, `finite_setBasisRepSet`, `setBasisRepFunc`,
  `one_le_setBasisRepFunc_iff`, `ncard_orderedPartitions_eq_multinomial`,
  `multinomial_le_setSysRepFunc`, `multinomial_le_setBasisRepFunc`,
  `le_multinomial_of_sum_eq_of_forall_lt`, `lt_centralBinom_of_one_le`,
  `le_centralBinom_of_one_le`, `self_le_two_mul_choose`, `squarefreeEquivPrimeFinset`,
  `mulSysRepFunc_squarefree_eq_setSysRepFunc`, `mulRepFunc_squarefree_eq_setBasisRepFunc`,
  `finite_primeFinsets_card_prod_lt`.

## Source correspondence

* `arXiv:2011.13513v2`, Section 2: `addRepSet`, `addRepFunc`, `IsAddBasis`,
  `IsAsymptoticAddBasis`.
* `arXiv:2011.13513v2`, Section 3: `mulRepFunc`, `IsMulBasis`, `IsAsymptoticMulBasis`,
  `mulSysRepFunc`, `IsMulSystem`, `IsAsymptoticMulSystem`, `mulSysLimitPairs`,
  `primePartMulSystem`.
* `arXiv:2011.13513v2`, Sections 4–6 (Theorems 4, 5, 7, and 8): `setBasisRepFunc`,
  `setSysRepFunc`, ordered partition multinomial bounds, and `squarefreeEquivPrimeFinset`.
-/

public section

namespace Papers.arxiv_2011_13513

/-! ### Section 2: Additive Bases and Representation Functions -/

/-- The set of ordered `h`-tuples of elements of `A ⊆ ℕ` whose sum equals `n`. -/
@[expose] def addRepSet (A : Set ℕ) (h n : ℕ) : Set (Fin h → ℕ) :=
  {a : Fin h → ℕ | (∀ i, a i ∈ A) ∧ ∑ i, a i = n}
theorem addRepSet_def (A : Set ℕ) (h n : ℕ) :
    addRepSet A h n = {a : Fin h → ℕ | (∀ i, a i ∈ A) ∧ ∑ i, a i = n} := rfl

@[simp, grind =] theorem mem_addRepSet {A : Set ℕ} {h n : ℕ} {a : Fin h → ℕ} :
    a ∈ addRepSet A h n ↔ (∀ i, a i ∈ A) ∧ ∑ i, a i = n := Iff.rfl

/-- For any `A : Set ℕ` and `h, n : ℕ`, `addRepSet A h n` is finite. -/
theorem finite_addRepSet (A : Set ℕ) (h n : ℕ) : (addRepSet A h n).Finite :=
  (Set.Finite.pi fun _ : Fin h ↦ Set.finite_Iic n).subset fun _ ⟨_, hsum⟩ i _ ↦
    hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The additive representation function $r_{A, h}(n)$, counting ordered `h`-tuples in `A`
summing to `n`. -/
@[expose] noncomputable def addRepFunc (A : Set ℕ) (h n : ℕ) : ℕ := (addRepSet A h n).ncard
theorem addRepFunc_def (A : Set ℕ) (h n : ℕ) : addRepFunc A h n = (addRepSet A h n).ncard := rfl

/-- `1 ≤ addRepFunc A h n` iff `n` is a sum of `h` elements of `A`. -/
theorem one_le_addRepFunc_iff {A : Set ℕ} {h n : ℕ} :
    1 ≤ addRepFunc A h n ↔ ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n := by
  rw [addRepFunc_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (finite_addRepSet A h n)]
  rfl

/-- A set `A ⊆ ℕ` is an additive basis of order `h` if every natural number is a sum of `h`
elements of `A`. -/
@[expose] def IsAddBasis (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ n : ℕ, ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n
theorem isAddBasis_def (A : Set ℕ) (h : ℕ) :
    IsAddBasis A h = ∀ n : ℕ, ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n := rfl
theorem isAddBasis_iff {A : Set ℕ} {h : ℕ} :
    IsAddBasis A h ↔ ∀ n : ℕ, ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n := Iff.rfl

/-- `A` is an additive basis of order `h` iff `1 ≤ addRepFunc A h n` for all `n : ℕ`. -/
theorem isAddBasis_iff_forall_one_le_addRepFunc {A : Set ℕ} {h : ℕ} :
    IsAddBasis A h ↔ ∀ n : ℕ, 1 ≤ addRepFunc A h n := by
  simp_rw [isAddBasis_iff, one_le_addRepFunc_iff]

/-- A set `A ⊆ ℕ` is an asymptotic additive basis of order `h` if every sufficiently large natural
number is a sum of `h` elements of `A`. -/
@[expose] def IsAsymptoticAddBasis (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n
theorem isAsymptoticAddBasis_def (A : Set ℕ) (h : ℕ) :
    IsAsymptoticAddBasis A h =
      ∀ᶠ n : ℕ in Filter.atTop, ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n := rfl
theorem isAsymptoticAddBasis_iff {A : Set ℕ} {h : ℕ} :
    IsAsymptoticAddBasis A h ↔
      ∀ᶠ n : ℕ in Filter.atTop, ∃ a : Fin h → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, a i = n := Iff.rfl

/-- `A` is an asymptotic additive basis of order `h` iff `∃ n₀, ∀ n ≥ n₀, 1 ≤ addRepFunc A h n`. -/
theorem isAsymptoticAddBasis_iff_exists_n₀ {A : Set ℕ} {h : ℕ} :
    IsAsymptoticAddBasis A h ↔ ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ addRepFunc A h n := by
  simp_rw [isAsymptoticAddBasis_iff, Filter.eventually_atTop, one_le_addRepFunc_iff]

/-- `A` is an asymptotic additive basis of order `h` iff the `ℕ∞`-valued `liminf` of
`addRepFunc A h` as `n → ∞` is at least `1`. -/
theorem isAsymptoticAddBasis_iff_one_le_liminf {A : Set ℕ} {h : ℕ} :
    IsAsymptoticAddBasis A h ↔
      (1 : ℕ∞) ≤ Filter.liminf (fun n : ℕ ↦ (addRepFunc A h n : ℕ∞)) Filter.atTop := by
  rw [isAsymptoticAddBasis_iff]; simp_rw [← one_le_addRepFunc_iff]
  refine ⟨fun hev ↦ Filter.le_liminf_of_le (by isBoundedDefault)
    (hev.mono fun n hn ↦ by exact_mod_cast hn), fun hlim ↦ ?_⟩
  exact (Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le zero_lt_one hlim)).mono fun n hn ↦ by
    have hn' : 0 < addRepFunc A h n := by exact_mod_cast hn
    omega

/-- Every additive basis of order `h` is an asymptotic additive basis of order `h`. -/
theorem IsAddBasis.isAsymptoticAddBasis {A : Set ℕ} {h : ℕ} (hA : IsAddBasis A h) :
    IsAsymptoticAddBasis A h := Filter.Eventually.of_forall hA

/-- For every `h ≥ 1`, `Set.univ` is an additive basis of `ℕ` of order `h`. -/
theorem isAddBasis_univ {h : ℕ} (hh : 1 ≤ h) : IsAddBasis Set.univ h := fun n ↦ by
  classical exact ⟨Pi.single ⟨0, hh⟩ n, fun _ ↦ Set.mem_univ _, by simp⟩

/-! ### Section 3: Multiplicative Bases, Multiplicative Systems, and Prime Partitions -/

/-- An `ℕ`-valued sequence on `ℕ+` has `ℕ∞`-valued `limsup` equal to `⊤` iff it is unbounded. -/
theorem limsup_natCast_eq_top_iff {f : ℕ+ → ℕ} :
    Filter.limsup (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop = ⊤ ↔ ∀ M : ℕ, ∃ n : ℕ+, M ≤ f n := by
  constructor
  · intro htop M
    rcases M with _ | m
    · exact ⟨1, Nat.zero_le _⟩
    · have hlt : (m : ℕ∞) < Filter.limsup (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop :=
        htop ▸ WithTop.coe_lt_top m
      obtain ⟨n, hn⟩ := (Filter.frequently_lt_of_lt_limsup (hu := by isBoundedDefault) hlt).exists
      exact ⟨n, by exact_mod_cast hn⟩
  · intro hunb
    rw [eq_top_iff, Filter.le_limsup_iff]
    intro y hy
    rcases ENat.ne_top_iff_exists.mp hy.ne with ⟨m, rfl⟩
    rw [Filter.frequently_atTop]; intro n₀
    let B : ℕ := (Finset.Icc 1 n₀).sup f
    obtain ⟨n, hn⟩ := hunb (max (m + 1) (B + 1))
    refine ⟨n, by_contra fun hlt ↦ ?_, by exact_mod_cast (show m < f n by omega)⟩
    have hle : f n ≤ B := Finset.le_sup (Finset.mem_Icc.mpr ⟨n.pos, (not_le.mp hlt).le⟩)
    omega

/-- `(k : ℕ∞)` is at most the `ℕ∞`-valued `liminf` of `f : ℕ+ → ℕ` iff `k ≤ f n` eventually. -/
theorem natCast_le_liminf_iff {f : ℕ+ → ℕ} {k : ℕ} :
    (k : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop ↔
      ∀ᶠ n : ℕ+ in Filter.atTop, k ≤ f n := by
  refine ⟨fun hk ↦ ?_, fun hk ↦
    Filter.le_liminf_of_le (by isBoundedDefault) (hk.mono fun n hn ↦ by exact_mod_cast hn)⟩
  rcases k with _ | m
  · exact Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _
  · have hlt : (m : ℕ∞) < Filter.liminf (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hk
    exact (Filter.eventually_lt_of_lt_liminf hlt).mono fun n hn ↦ by exact_mod_cast hn

/-- The `ℕ∞`-valued `liminf` of `f : ℕ+ → ℕ` is at most `(s : ℕ∞)` iff `f n ≤ s` frequently. -/
theorem liminf_natCast_le_iff {f : ℕ+ → ℕ} {s : ℕ} :
    Filter.liminf (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop ≤ (s : ℕ∞) ↔
      ∃ᶠ n : ℕ+ in Filter.atTop, f n ≤ s := by
  refine ⟨fun hle ↦ ?_, fun hfreq ↦
    Filter.liminf_le_of_frequently_le' (hfreq.mono fun n hn ↦ by exact_mod_cast hn)⟩
  have hnot : ¬ ((s + 1 : ℕ) : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop := by
    intro hge
    have hlt : s + 1 ≤ s := by exact_mod_cast hge.trans hle
    omega
  rw [natCast_le_liminf_iff, Filter.not_eventually] at hnot
  exact hnot.mono fun n hn ↦ by omega

/-- The `ℕ∞`-valued `liminf` of `f : ℕ+ → ℕ` equals `(s : ℕ∞)` iff `s ≤ f n` eventually and
`f n ≤ s` frequently. -/
theorem liminf_natCast_eq_iff {f : ℕ+ → ℕ} {s : ℕ} :
    Filter.liminf (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop = (s : ℕ∞) ↔
      (∀ᶠ n : ℕ+ in Filter.atTop, s ≤ f n) ∧ (∃ᶠ n : ℕ+ in Filter.atTop, f n ≤ s) := by
  rw [le_antisymm_iff, and_comm, natCast_le_liminf_iff, liminf_natCast_le_iff]

/-- The `ℕ∞`-valued `limsup` of `f : ℕ+ → ℕ` is at most `(t : ℕ∞)` iff `f n ≤ t` eventually. -/
theorem limsup_natCast_le_iff {f : ℕ+ → ℕ} {t : ℕ} :
    Filter.limsup (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop ≤ (t : ℕ∞) ↔
      ∀ᶠ n : ℕ+ in Filter.atTop, f n ≤ t := by
  refine ⟨fun hle ↦ ?_, fun hev ↦
    Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ by exact_mod_cast hn)⟩
  have hlt : Filter.limsup (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop < ((t + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (by exact_mod_cast t.lt_succ_self)
  exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun n hn ↦ by
    have hn' : f n < t + 1 := by exact_mod_cast hn
    omega

/-- `(t : ℕ∞)` is at most the `ℕ∞`-valued `limsup` of `f : ℕ+ → ℕ` iff `t ≤ f n` frequently. -/
theorem natCast_le_limsup_iff {f : ℕ+ → ℕ} {t : ℕ} :
    (t : ℕ∞) ≤ Filter.limsup (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop ↔
      ∃ᶠ n : ℕ+ in Filter.atTop, t ≤ f n := by
  refine ⟨fun hle ↦ ?_, fun hfreq ↦
    Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ by exact_mod_cast hn)⟩
  rcases t with _ | m
  · exact (Filter.Eventually.of_forall fun _ : ℕ+ ↦ Nat.zero_le _).frequently
  · have hlt : (m : ℕ∞) < Filter.limsup (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop :=
      lt_of_lt_of_le (by exact_mod_cast m.lt_succ_self) hle
    exact (Filter.frequently_lt_of_lt_limsup (hu := by isBoundedDefault) hlt).mono fun n hn ↦ by
      exact_mod_cast hn

/-- The `ℕ∞`-valued `limsup` of `f : ℕ+ → ℕ` equals `(t : ℕ∞)` iff `f n ≤ t` eventually and
`t ≤ f n` frequently. -/
theorem limsup_natCast_eq_iff {f : ℕ+ → ℕ} {t : ℕ} :
    Filter.limsup (fun n : ℕ+ ↦ (f n : ℕ∞)) Filter.atTop = (t : ℕ∞) ↔
      (∀ᶠ n : ℕ+ in Filter.atTop, f n ≤ t) ∧ (∃ᶠ n : ℕ+ in Filter.atTop, t ≤ f n) := by
  rw [le_antisymm_iff, limsup_natCast_le_iff, natCast_le_limsup_iff]

/-- The set of ordered `h`-tuples of elements of `B ⊆ ℕ+` whose product equals `n`. -/
@[expose] def mulRepSet (B : Set ℕ+) (h : ℕ) (n : ℕ+) : Set (Fin h → ℕ+) :=
  {b : Fin h → ℕ+ | (∀ i, b i ∈ B) ∧ ∏ i, b i = n}
theorem mulRepSet_def (B : Set ℕ+) (h : ℕ) (n : ℕ+) :
    mulRepSet B h n = {b : Fin h → ℕ+ | (∀ i, b i ∈ B) ∧ ∏ i, b i = n} := rfl

@[simp, grind =] theorem mem_mulRepSet {B : Set ℕ+} {h : ℕ} {n : ℕ+} {b : Fin h → ℕ+} :
    b ∈ mulRepSet B h n ↔ (∀ i, b i ∈ B) ∧ ∏ i, b i = n := Iff.rfl

/-- For any `B : Set ℕ+`, `h : ℕ`, and `n : ℕ+`, `mulRepSet B h n` is finite. -/
theorem finite_mulRepSet (B : Set ℕ+) (h : ℕ) (n : ℕ+) : (mulRepSet B h n).Finite :=
  (Set.Finite.pi fun _ : Fin h ↦ Set.finite_Icc (1 : ℕ+) n).subset fun b ⟨_, hprod⟩ i _ ↦
    ⟨(b i).pos, PNat.le_of_dvd (hprod ▸ Finset.dvd_prod_of_mem b (Finset.mem_univ i))⟩

/-- The multiplicative representation function $g_{B, h}(n)$, counting ordered `h`-tuples in `B`
whose product equals `n`. -/
@[expose] noncomputable def mulRepFunc (B : Set ℕ+) (h : ℕ) (n : ℕ+) : ℕ := (mulRepSet B h n).ncard
theorem mulRepFunc_def (B : Set ℕ+) (h : ℕ) (n : ℕ+) :
    mulRepFunc B h n = (mulRepSet B h n).ncard := rfl

/-- `1 ≤ mulRepFunc B h n` iff `n` is a product of `h` elements of `B`. -/
theorem one_le_mulRepFunc_iff {B : Set ℕ+} {h : ℕ} {n : ℕ+} :
    1 ≤ mulRepFunc B h n ↔ ∃ b : Fin h → ℕ+, (∀ i, b i ∈ B) ∧ ∏ i, b i = n := by
  rw [mulRepFunc_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (finite_mulRepSet B h n)]
  rfl

/-- A set `B ⊆ ℕ+` is a multiplicative basis of order `h` if `1 ≤ mulRepFunc B h n` for all `n`. -/
@[expose] def IsMulBasis (B : Set ℕ+) (h : ℕ) : Prop := ∀ n : ℕ+, 1 ≤ mulRepFunc B h n
theorem isMulBasis_def (B : Set ℕ+) (h : ℕ) : IsMulBasis B h = ∀ n : ℕ+, 1 ≤ mulRepFunc B h n := rfl
theorem isMulBasis_iff {B : Set ℕ+} {h : ℕ} :
    IsMulBasis B h ↔ ∀ n : ℕ+, 1 ≤ mulRepFunc B h n := Iff.rfl

/-- `B` is a multiplicative basis of order `h` iff every `n : ℕ+` is a product of `h` elements of
`B`. -/
theorem isMulBasis_iff_forall_exists_prod {B : Set ℕ+} {h : ℕ} :
    IsMulBasis B h ↔ ∀ n : ℕ+, ∃ b : Fin h → ℕ+, (∀ i, b i ∈ B) ∧ ∏ i, b i = n := by
  simp_rw [isMulBasis_iff, one_le_mulRepFunc_iff]

/-- A set `B ⊆ ℕ+` is an asymptotic multiplicative basis of order `h` if `1 ≤ mulRepFunc B h n`
for all sufficiently large `n : ℕ+`. -/
@[expose] def IsAsymptoticMulBasis (B : Set ℕ+) (h : ℕ) : Prop :=
  ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ mulRepFunc B h n
theorem isAsymptoticMulBasis_def (B : Set ℕ+) (h : ℕ) :
    IsAsymptoticMulBasis B h = ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ mulRepFunc B h n := rfl
theorem isAsymptoticMulBasis_iff {B : Set ℕ+} {h : ℕ} :
    IsAsymptoticMulBasis B h ↔ ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ mulRepFunc B h n := Iff.rfl

/-- `B` is an asymptotic multiplicative basis of order `h` iff `∃ n₀, ∀ n ≥ n₀,
1 ≤ mulRepFunc B h n`. -/
theorem isAsymptoticMulBasis_iff_exists_n₀ {B : Set ℕ+} {h : ℕ} :
    IsAsymptoticMulBasis B h ↔ ∃ n₀ : ℕ+, ∀ n ≥ n₀, 1 ≤ mulRepFunc B h n := by
  rw [isAsymptoticMulBasis_iff, Filter.eventually_atTop]

/-- `B` is an asymptotic multiplicative basis of order `h` iff the `ℕ∞`-valued `liminf` of
`mulRepFunc B h` at infinity is at least `1`. -/
theorem isAsymptoticMulBasis_iff_one_le_liminf {B : Set ℕ+} {h : ℕ} :
    IsAsymptoticMulBasis B h ↔
      (1 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulRepFunc B h n : ℕ∞)) Filter.atTop := by
  rw [isAsymptoticMulBasis_iff]
  simpa only [Nat.cast_one] using (natCast_le_liminf_iff (f := mulRepFunc B h) (k := 1)).symm

/-- Every multiplicative basis of order `h` is an asymptotic multiplicative basis of order `h`. -/
theorem IsMulBasis.isAsymptoticMulBasis {B : Set ℕ+} {h : ℕ} (hB : IsMulBasis B h) :
    IsAsymptoticMulBasis B h := Filter.Eventually.of_forall hB

/-- The set of ordered representations `b : Fin h → ℕ+` with `b i ∈ ℬ i` and `∏ i, b i = n`. -/
@[expose] def mulSysRepSet {h : ℕ} (ℬ : Fin h → Set ℕ+) (n : ℕ+) : Set (Fin h → ℕ+) :=
  {b : Fin h → ℕ+ | (∀ i, b i ∈ ℬ i) ∧ ∏ i, b i = n}
theorem mulSysRepSet_def {h : ℕ} (ℬ : Fin h → Set ℕ+) (n : ℕ+) :
    mulSysRepSet ℬ n = {b : Fin h → ℕ+ | (∀ i, b i ∈ ℬ i) ∧ ∏ i, b i = n} := rfl

@[simp, grind =] theorem mem_mulSysRepSet {h : ℕ} {ℬ : Fin h → Set ℕ+} {n : ℕ+} {b : Fin h → ℕ+} :
    b ∈ mulSysRepSet ℬ n ↔ (∀ i, b i ∈ ℬ i) ∧ ∏ i, b i = n := Iff.rfl
@[simp] theorem mulSysRepSet_const (B : Set ℕ+) (h : ℕ) (n : ℕ+) :
    mulSysRepSet (fun _ : Fin h ↦ B) n = mulRepSet B h n := rfl

/-- For any family `ℬ : Fin h → Set ℕ+` and `n : ℕ+`, `mulSysRepSet ℬ n` is finite. -/
theorem finite_mulSysRepSet {h : ℕ} (ℬ : Fin h → Set ℕ+) (n : ℕ+) : (mulSysRepSet ℬ n).Finite :=
  (finite_mulRepSet Set.univ h n).subset fun _ ⟨_, hprod⟩ ↦ ⟨fun _ ↦ Set.mem_univ _, hprod⟩

/-- The multiplicative system representation function $g_{\mathcal{B}}(n)$, counting ordered
`h`-tuples `b ∈ ℬ 0 × ⋯ × ℬ (h - 1)` whose product equals `n`. -/
@[expose] noncomputable def mulSysRepFunc {h : ℕ} (ℬ : Fin h → Set ℕ+) (n : ℕ+) : ℕ :=
  (mulSysRepSet ℬ n).ncard
theorem mulSysRepFunc_def {h : ℕ} (ℬ : Fin h → Set ℕ+) (n : ℕ+) :
    mulSysRepFunc ℬ n = (mulSysRepSet ℬ n).ncard := rfl
@[simp] theorem mulSysRepFunc_const (B : Set ℕ+) (h : ℕ) (n : ℕ+) :
    mulSysRepFunc (fun _ : Fin h ↦ B) n = mulRepFunc B h n := rfl

/-- `1 ≤ mulSysRepFunc ℬ n` iff `n` admits a representation `∏ i, b i = n` with `b i ∈ ℬ i`. -/
theorem one_le_mulSysRepFunc_iff {h : ℕ} {ℬ : Fin h → Set ℕ+} {n : ℕ+} :
    1 ≤ mulSysRepFunc ℬ n ↔ ∃ b : Fin h → ℕ+, (∀ i, b i ∈ ℬ i) ∧ ∏ i, b i = n := by
  rw [mulSysRepFunc_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (finite_mulSysRepSet ℬ n)]
  rfl

/-- An `h`-tuple `ℬ : Fin h → Set ℕ+` is a multiplicative system of order `h` if
`1 ≤ mulSysRepFunc ℬ n` for all `n : ℕ+`. -/
@[expose] def IsMulSystem {h : ℕ} (ℬ : Fin h → Set ℕ+) : Prop := ∀ n : ℕ+, 1 ≤ mulSysRepFunc ℬ n
theorem isMulSystem_def {h : ℕ} (ℬ : Fin h → Set ℕ+) :
    IsMulSystem ℬ = ∀ n : ℕ+, 1 ≤ mulSysRepFunc ℬ n := rfl
theorem isMulSystem_iff {h : ℕ} {ℬ : Fin h → Set ℕ+} :
    IsMulSystem ℬ ↔ ∀ n : ℕ+, 1 ≤ mulSysRepFunc ℬ n := Iff.rfl

/-- `ℬ` is a multiplicative system iff every `n : ℕ+` is a product `∏ i, b i` with `b i ∈ ℬ i`. -/
theorem isMulSystem_iff_forall_exists_prod {h : ℕ} {ℬ : Fin h → Set ℕ+} :
    IsMulSystem ℬ ↔ ∀ n : ℕ+, ∃ b : Fin h → ℕ+, (∀ i, b i ∈ ℬ i) ∧ ∏ i, b i = n := by
  simp_rw [isMulSystem_iff, one_le_mulSysRepFunc_iff]

/-- An `h`-tuple `ℬ : Fin h → Set ℕ+` is an asymptotic multiplicative system of order `h` if
`1 ≤ mulSysRepFunc ℬ n` for all sufficiently large `n : ℕ+`. -/
@[expose] def IsAsymptoticMulSystem {h : ℕ} (ℬ : Fin h → Set ℕ+) : Prop :=
  ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ mulSysRepFunc ℬ n
theorem isAsymptoticMulSystem_def {h : ℕ} (ℬ : Fin h → Set ℕ+) :
    IsAsymptoticMulSystem ℬ = ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ mulSysRepFunc ℬ n := rfl
theorem isAsymptoticMulSystem_iff {h : ℕ} {ℬ : Fin h → Set ℕ+} :
    IsAsymptoticMulSystem ℬ ↔ ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ mulSysRepFunc ℬ n := Iff.rfl

/-- `ℬ` is an asymptotic multiplicative system iff `∃ n₀, ∀ n ≥ n₀, 1 ≤ mulSysRepFunc ℬ n`. -/
theorem isAsymptoticMulSystem_iff_exists_n₀ {h : ℕ} {ℬ : Fin h → Set ℕ+} :
    IsAsymptoticMulSystem ℬ ↔ ∃ n₀ : ℕ+, ∀ n ≥ n₀, 1 ≤ mulSysRepFunc ℬ n := by
  rw [isAsymptoticMulSystem_iff, Filter.eventually_atTop]

/-- `ℬ` is an asymptotic multiplicative system iff the `ℕ∞`-valued `liminf` of `mulSysRepFunc ℬ`
at infinity is at least `1`. -/
theorem isAsymptoticMulSystem_iff_one_le_liminf {h : ℕ} {ℬ : Fin h → Set ℕ+} :
    IsAsymptoticMulSystem ℬ ↔
      (1 : ℕ∞) ≤ Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop := by
  rw [isAsymptoticMulSystem_iff]
  simpa only [Nat.cast_one] using (natCast_le_liminf_iff (f := mulSysRepFunc ℬ) (k := 1)).symm

/-- Every multiplicative system of order `h` is an asymptotic multiplicative system of order `h`. -/
theorem IsMulSystem.isAsymptoticMulSystem {h : ℕ} {ℬ : Fin h → Set ℕ+} (hℬ : IsMulSystem ℬ) :
    IsAsymptoticMulSystem ℬ := Filter.Eventually.of_forall hℬ

/-- The set $M(h) \subseteq \mathbb{N}_\infty \times \mathbb{N}_\infty$ of all pairs
$(\liminf_{n \to \infty} g_{\mathcal{B}}(n), \limsup_{n \to \infty} g_{\mathcal{B}}(n))$ realized
by asymptotic multiplicative systems $\mathcal{B}$ of order `h`. -/
@[expose] def mulSysLimitPairs (h : ℕ) : Set (ℕ∞ × ℕ∞) :=
  {p : ℕ∞ × ℕ∞ | ∃ ℬ : Fin h → Set ℕ+, IsAsymptoticMulSystem ℬ ∧
    p.1 = Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop ∧
    p.2 = Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop}
theorem mulSysLimitPairs_def (h : ℕ) :
    mulSysLimitPairs h =
      {p : ℕ∞ × ℕ∞ | ∃ ℬ : Fin h → Set ℕ+, IsAsymptoticMulSystem ℬ ∧
        p.1 = Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop ∧
        p.2 = Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop} := rfl

theorem mem_mulSysLimitPairs {h : ℕ} {p : ℕ∞ × ℕ∞} :
    p ∈ mulSysLimitPairs h ↔ ∃ ℬ : Fin h → Set ℕ+, IsAsymptoticMulSystem ℬ ∧
      p.1 = Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop ∧
      p.2 = Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc ℬ n : ℕ∞)) Filter.atTop := Iff.rfl

/-! #### Prime-Partition Multiplicative System -/

/-- Given an `h`-tuple `P` of sets of prime numbers, `primePartMulSystem P i` is the set of
positive integers all of whose prime factors belong to `P i`. -/
@[expose] def primePartMulSystem {h : ℕ} (P : Fin h → Set {p : ℕ // p.Prime}) : Fin h → Set ℕ+ :=
  fun i ↦ {n : ℕ+ | ∀ p : {p : ℕ // p.Prime}, p.1 ∣ (n : ℕ) → p ∈ P i}
theorem primePartMulSystem_def {h : ℕ} (P : Fin h → Set {p : ℕ // p.Prime}) :
    primePartMulSystem P =
      fun i ↦ {n : ℕ+ | ∀ p : {p : ℕ // p.Prime}, p.1 ∣ (n : ℕ) → p ∈ P i} := rfl
@[simp, grind =]
theorem mem_primePartMulSystem {h : ℕ} {P : Fin h → Set {p : ℕ // p.Prime}} {i : Fin h} {n : ℕ+} :
    n ∈ primePartMulSystem P i ↔ ∀ p : {p : ℕ // p.Prime}, p.1 ∣ (n : ℕ) → p ∈ P i := Iff.rfl

/-- `1` belongs to every component `primePartMulSystem P i`. -/
theorem one_mem_primePartMulSystem {h : ℕ} (P : Fin h → Set {p : ℕ // p.Prime})
    (i : Fin h) : (1 : ℕ+) ∈ primePartMulSystem P i :=
  fun p hp ↦ False.elim (p.2.not_dvd_one hp)

private lemma coe_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, PNat.mul_coe, ih]

private lemma factorization_eq_of_mem_primePartMulSystem {h : ℕ}
    {P : Fin h → Set {p : ℕ // p.Prime}} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    {n : ℕ+} {b b' : Fin h → ℕ+} (hb : b ∈ mulSysRepSet (primePartMulSystem P) n)
    (hb' : b' ∈ mulSysRepSet (primePartMulSystem P) n) (i : Fin h) (p : ℕ) :
    (b i : ℕ).factorization p = (b' i : ℕ).factorization p := by
  by_cases hp : p.Prime
  · by_cases hpP : (⟨p, hp⟩ : {p : ℕ // p.Prime}) ∈ P i
    · have hsingle : ∀ {c : Fin h → ℕ+}, c ∈ mulSysRepSet (primePartMulSystem P) n →
          (c i : ℕ).factorization p = (n : ℕ).factorization p := fun {c} hc ↦ by
        have hprod : ∏ j : Fin h, (c j : ℕ) = (n : ℕ) := by rw [← coe_finset_prod, hc.2]
        rw [← hprod, Nat.factorization_prod_apply (fun j _ ↦ (c j).ne_zero),
          Finset.sum_eq_single i]
        · exact fun j _ hji ↦ Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
            Set.disjoint_left.mp (hdisj (Ne.symm hji)) hpP (hc.1 j ⟨p, hp⟩ hdvd)
        · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
      rw [hsingle hb, hsingle hb']
    · have hzero : ∀ {c : Fin h → ℕ+}, c ∈ mulSysRepSet (primePartMulSystem P) n →
          (c i : ℕ).factorization p = 0 := fun hc ↦
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hpP (hc.1 i ⟨p, hp⟩ hdvd)
      rw [hzero hb, hzero hb']
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- If `P` partitions the prime numbers into `h` pairwise-disjoint sets covering all primes, then
every positive integer has a unique multiplicative representation in `primePartMulSystem P`. -/
theorem mulSysRepFunc_primePartMulSystem {h : ℕ} {P : Fin h → Set {p : ℕ // p.Prime}}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hcov : (⋃ i, P i) = Set.univ) (n : ℕ+) :
    mulSysRepFunc (primePartMulSystem P) n = 1 := by
  classical
  let F : Fin h → Finset ℕ := fun i ↦
    {p ∈ (n : ℕ).primeFactors | ∃ hp : p.Prime, (⟨p, hp⟩ : {p : ℕ // p.Prime}) ∈ P i}
  let b₀ : Fin h → ℕ+ := fun i ↦
    ⟨∏ p ∈ F i, p ^ ((n : ℕ).factorization p), Finset.prod_pos fun p hp ↦
      pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _⟩
  have hb₀ : b₀ ∈ mulSysRepSet (primePartMulSystem P) n := by
    refine ⟨fun i q hq ↦ ?_, ?_⟩
    · change q.1 ∣ ∏ p ∈ F i, p ^ ((n : ℕ).factorization p) at hq
      obtain ⟨p, hpF, hqp⟩ := (q.2.prime.dvd_finsetProd_iff _).mp hq
      obtain ⟨-, hp, hpP⟩ := Finset.mem_filter.mp hpF
      have hsub : q = ⟨p, hp⟩ :=
        Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 hp).mp (q.2.dvd_of_dvd_pow hqp))
      exact hsub ▸ hpP
    · rw [← PNat.coe_inj, coe_finset_prod]
      have hFdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin h)) : Set (Fin h)) F :=
        fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦
          Set.disjoint_left.mp (hdisj hij) (Finset.mem_filter.mp hpi).2.2
            (Finset.mem_filter.mp hpj).2.2
      have hFbiUnion : Finset.univ.biUnion F = (n : ℕ).primeFactors := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_filter]
        refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hpn ↦ ?_⟩
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpn
        obtain ⟨i, hi⟩ :=
          Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ (⟨p, hp⟩ : {p : ℕ // p.Prime}))
        exact ⟨i, hpn, hp, hi⟩
      change ∏ i ∈ Finset.univ, ∏ p ∈ F i, p ^ ((n : ℕ).factorization p) = (n : ℕ)
      rw [← Finset.prod_biUnion hFdisj, hFbiUnion]
      exact (Nat.prod_primeFactors_pow_factorization n.ne_zero).symm
  have heq : mulSysRepSet (primePartMulSystem P) n = {b₀} := by
    refine Set.Subset.antisymm (fun b hb ↦ Set.mem_singleton_iff.mpr ?_)
      (Set.singleton_subset_iff.mpr hb₀)
    ext i : 1; rw [← PNat.coe_inj]
    exact Nat.eq_of_factorization_eq (b i).ne_zero (b₀ i).ne_zero
      (factorization_eq_of_mem_primePartMulSystem hdisj hb hb₀ i)
  rw [mulSysRepFunc_def, heq, Set.ncard_singleton]

/-- For any pairwise-disjoint prime partition `P` covering all primes, `primePartMulSystem P` is a
multiplicative system of order `h`. -/
theorem isMulSystem_primePartMulSystem {h : ℕ} {P : Fin h → Set {p : ℕ // p.Prime}}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hcov : (⋃ i, P i) = Set.univ) :
    IsMulSystem (primePartMulSystem P) :=
  fun n ↦ by rw [mulSysRepFunc_primePartMulSystem hdisj hcov n]

/-- For any pairwise-disjoint prime partition `P` covering all primes, the `ℕ∞`-valued `liminf`
of `mulSysRepFunc (primePartMulSystem P)` at infinity equals `1`. -/
theorem liminf_mulSysRepFunc_primePartMulSystem {h : ℕ} {P : Fin h → Set {p : ℕ // p.Prime}}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hcov : (⋃ i, P i) = Set.univ) :
    Filter.liminf (fun n : ℕ+ ↦ (mulSysRepFunc (primePartMulSystem P) n : ℕ∞)) Filter.atTop =
      1 := by
  simp_rw [mulSysRepFunc_primePartMulSystem hdisj hcov, Nat.cast_one]
  exact Filter.liminf_const (1 : ℕ∞)

/-- For any pairwise-disjoint prime partition `P` covering all primes, the `ℕ∞`-valued `limsup`
of `mulSysRepFunc (primePartMulSystem P)` at infinity equals `1`. -/
theorem limsup_mulSysRepFunc_primePartMulSystem {h : ℕ} {P : Fin h → Set {p : ℕ // p.Prime}}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hcov : (⋃ i, P i) = Set.univ) :
    Filter.limsup (fun n : ℕ+ ↦ (mulSysRepFunc (primePartMulSystem P) n : ℕ∞)) Filter.atTop =
      1 := by
  simp_rw [mulSysRepFunc_primePartMulSystem hdisj hcov, Nat.cast_one]
  exact Filter.limsup_const (1 : ℕ∞)

/-- For every `1 ≤ h`, the set of prime numbers admits a partition into `h` pairwise-disjoint
nonempty subsets. -/
theorem exists_prime_partition {h : ℕ} (hh : 1 ≤ h) :
    ∃ P : Fin h → Set {p : ℕ // p.Prime},
      (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ := by
  have hinf : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  let e : ℕ ↪ {p : ℕ // p.Prime} := Infinite.natEmbedding {p : ℕ // p.Prime}
  let P : Fin h → Set {p : ℕ // p.Prime} := fun i ↦
    if i.1 = 0 then {q | ∀ j : Fin h, j.1 ≠ 0 → q ≠ e j.1} else {e i.1}
  refine ⟨P, fun i ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr fun q hqi hqj ↦ ?_, ?_⟩
  · dsimp only [P]; split_ifs with hi
    · exact ⟨e 0, fun j hj hEq ↦ hj (e.injective hEq).symm⟩
    · exact Set.singleton_nonempty (e i.1)
  · dsimp only [P] at hqi hqj; split_ifs at hqi hqj with hi hj
    · exact hij (Fin.ext (hi.trans hj.symm))
    · exact hqi j hj hqj
    · exact hqj i hi hqi
    · exact hij (Fin.ext (e.injective (hqi.symm.trans hqj)))
  · ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    classical
    by_cases hq : ∃ j : Fin h, j.1 ≠ 0 ∧ q = e j.1
    · obtain ⟨j, hj0, rfl⟩ := hq; exact ⟨j, by simp [P, hj0]⟩
    · push Not at hq; exact ⟨⟨0, hh⟩, hq⟩

/-- For every `1 ≤ h`, `(1, 1) ∈ mulSysLimitPairs h` via the prime-partition system. -/
theorem one_one_mem_mulSysLimitPairs {h : ℕ} (hh : 1 ≤ h) :
    ((1 : ℕ∞), (1 : ℕ∞)) ∈ mulSysLimitPairs h := by
  obtain ⟨P, -, hdisj, hcov⟩ := exists_prime_partition hh
  exact ⟨primePartMulSystem P, (isMulSystem_primePartMulSystem hdisj hcov).isAsymptoticMulSystem,
    (liminf_mulSysRepFunc_primePartMulSystem hdisj hcov).symm,
    (limsup_mulSysRepFunc_primePartMulSystem hdisj hcov).symm⟩

/-! ### Sections 4–6: Set-Partition Representation Functions and Multinomial Bounds -/

/-- The set of ordered `h`-tuples `A : Fin h → Finset X` of pairwise-disjoint finite sets with
`A i ∈ 𝒜 i` whose union equals `S : Set X`. -/
@[expose] def setSysRepSet {X : Type*} {h : ℕ} (𝒜 : Fin h → Set (Finset X)) (S : Set X) :
    Set (Fin h → Finset X) :=
  {A : Fin h → Finset X | (∀ i, A i ∈ 𝒜 i) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (⋃ i, (A i : Set X)) = S}
theorem setSysRepSet_def {X : Type*} {h : ℕ} (𝒜 : Fin h → Set (Finset X)) (S : Set X) :
    setSysRepSet 𝒜 S =
      {A : Fin h → Finset X | (∀ i, A i ∈ 𝒜 i) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (⋃ i, (A i : Set X)) = S} := rfl
@[simp, grind =]
theorem mem_setSysRepSet {X : Type*} {h : ℕ} {𝒜 : Fin h → Set (Finset X)} {S : Set X}
    {A : Fin h → Finset X} :
    A ∈ setSysRepSet 𝒜 S ↔ (∀ i, A i ∈ 𝒜 i) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (⋃ i, (A i : Set X)) = S := Iff.rfl

/-- For every `S : Set X` (finite or infinite), `setSysRepSet 𝒜 S` is finite. -/
theorem finite_setSysRepSet {X : Type*} {h : ℕ} (𝒜 : Fin h → Set (Finset X)) (S : Set X) :
    (setSysRepSet 𝒜 S).Finite := by
  classical
  by_cases hS : S.Finite
  · refine (Set.Finite.pi fun _ : Fin h ↦ (hS.toFinset.powerset : Set (Finset X)).toFinite).subset
      fun A ⟨_, _, hunion⟩ i _ ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_powerset, ← Finset.coe_subset, Set.Finite.coe_toFinset,
      ← hunion]
    exact Set.subset_iUnion (fun j : Fin h ↦ (A j : Set X)) i
  · convert Set.finite_empty; ext A
    simp only [mem_setSysRepSet, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨_, _, hu⟩ ↦ hS (hu ▸ Set.finite_iUnion fun i : Fin h ↦ (A i).finite_toSet)

/-- The set-system representation function $g_{\mathcal{A}^*}(S)$, counting ordered pairwise
disjoint `h`-tuples in `𝒜 0 × ⋯ × 𝒜 (h - 1)` whose union equals `S`. -/
@[expose] noncomputable def setSysRepFunc {X : Type*} {h : ℕ} (𝒜 : Fin h → Set (Finset X))
    (S : Set X) : ℕ :=
  (setSysRepSet 𝒜 S).ncard
theorem setSysRepFunc_def {X : Type*} {h : ℕ} (𝒜 : Fin h → Set (Finset X)) (S : Set X) :
    setSysRepFunc 𝒜 S = (setSysRepSet 𝒜 S).ncard := rfl

/-- `1 ≤ setSysRepFunc 𝒜 S` iff `S` admits an ordered disjoint union representation from `𝒜`. -/
theorem one_le_setSysRepFunc_iff {X : Type*} {h : ℕ} {𝒜 : Fin h → Set (Finset X)} {S : Set X} :
    1 ≤ setSysRepFunc 𝒜 S ↔ ∃ A : Fin h → Finset X, (∀ i, A i ∈ 𝒜 i) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ i, (A i : Set X)) = S := by
  rw [setSysRepFunc_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (finite_setSysRepSet 𝒜 S)]
  rfl

/-- `2 ≤ setSysRepFunc 𝒜 S` iff `S` admits two distinct representations in `setSysRepSet 𝒜 S`. -/
theorem two_le_setSysRepFunc_iff {X : Type*} {h : ℕ} {𝒜 : Fin h → Set (Finset X)} {S : Set X} :
    2 ≤ setSysRepFunc 𝒜 S ↔ ∃ A ∈ setSysRepSet 𝒜 S, ∃ A' ∈ setSysRepSet 𝒜 S, A ≠ A' := by
  rw [setSysRepFunc_def, Nat.two_le_iff, ← Nat.one_lt_iff_ne_zero_and_ne_one,
    Set.one_lt_ncard_iff (finite_setSysRepSet 𝒜 S)]
  aesop

/-- The set of ordered `h`-tuples `A : Fin h → Finset X` of pairwise-disjoint finite sets in `𝒜`
whose union equals `S : Finset X`. -/
@[expose] def setBasisRepSet {X : Type*} (𝒜 : Set (Finset X)) (h : ℕ) (S : Finset X) :
    Set (Fin h → Finset X) :=
  {A : Fin h → Finset X | (∀ i, A i ∈ 𝒜) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (⋃ i, (A i : Set X)) = (S : Set X)}
theorem setBasisRepSet_def {X : Type*} (𝒜 : Set (Finset X)) (h : ℕ) (S : Finset X) :
    setBasisRepSet 𝒜 h S =
      {A : Fin h → Finset X | (∀ i, A i ∈ 𝒜) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        (⋃ i, (A i : Set X)) = (S : Set X)} := rfl
@[simp, grind =]
theorem mem_setBasisRepSet {X : Type*} {𝒜 : Set (Finset X)} {h : ℕ} {S : Finset X}
    {A : Fin h → Finset X} :
    A ∈ setBasisRepSet 𝒜 h S ↔ (∀ i, A i ∈ 𝒜) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (⋃ i, (A i : Set X)) = (S : Set X) := Iff.rfl

/-- For any `𝒜 : Set (Finset X)`, `h : ℕ`, and `S : Finset X`, `setBasisRepSet 𝒜 h S` is finite. -/
theorem finite_setBasisRepSet {X : Type*} (𝒜 : Set (Finset X)) (h : ℕ) (S : Finset X) :
    (setBasisRepSet 𝒜 h S).Finite := finite_setSysRepSet (fun _ : Fin h ↦ 𝒜) (S : Set X)

/-- The set-basis representation function $g_{\mathcal{A}, h}(S)$, counting ordered pairwise
disjoint `h`-tuples in `𝒜` whose union equals `S`. -/
@[expose] noncomputable def setBasisRepFunc {X : Type*} (𝒜 : Set (Finset X)) (h : ℕ)
    (S : Finset X) : ℕ :=
  (setBasisRepSet 𝒜 h S).ncard
theorem setBasisRepFunc_def {X : Type*} (𝒜 : Set (Finset X)) (h : ℕ) (S : Finset X) :
    setBasisRepFunc 𝒜 h S = (setBasisRepSet 𝒜 h S).ncard := rfl

/-- `1 ≤ setBasisRepFunc 𝒜 h S` iff `S` is a union of `h` pairwise-disjoint sets in `𝒜`. -/
theorem one_le_setBasisRepFunc_iff {X : Type*} {𝒜 : Set (Finset X)} {h : ℕ} {S : Finset X} :
    1 ≤ setBasisRepFunc 𝒜 h S ↔ ∃ A : Fin h → Finset X, (∀ i, A i ∈ 𝒜) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ i, (A i : Set X)) = (S : Set X) :=
  one_le_setSysRepFunc_iff

@[simp] theorem setSysRepSet_const {X : Type*} (𝒜 : Set (Finset X)) (h : ℕ) (S : Finset X) :
    setSysRepSet (fun _ : Fin h ↦ 𝒜) (S : Set X) = setBasisRepSet 𝒜 h S := rfl
@[simp] theorem setSysRepFunc_const {X : Type*} (𝒜 : Set (Finset X)) (h : ℕ) (S : Finset X) :
    setSysRepFunc (fun _ : Fin h ↦ 𝒜) (S : Set X) = setBasisRepFunc 𝒜 h S := rfl

private def orderedPartSet {X : Type*} {h : ℕ} (S : Finset X) (k : Fin h → ℕ) :
    Set (Fin h → Finset X) :=
  {A : Fin h → Finset X | Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
    (⋃ i, (A i : Set X)) = (S : Set X) ∧ ∀ i, (A i).card = k i}

private lemma finite_orderedPartSet {X : Type*} {h : ℕ} (S : Finset X) (k : Fin h → ℕ) :
    (orderedPartSet S k).Finite :=
  (finite_setSysRepSet (fun i ↦ {C : Finset X | C.card = k i}) (S : Set X)).subset
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩

/-- The number of ordered pairwise-disjoint `h`-partitions of a finite set `S : Finset X` with
prescribed part sizes `k : Fin h → ℕ` (where `∑ i, k i = S.card`) equals the multinomial
coefficient `Nat.multinomial Finset.univ k`. -/
theorem ncard_orderedPartitions_eq_multinomial {X : Type*} {h : ℕ} (S : Finset X)
    (k : Fin h → ℕ) (hk : ∑ i, k i = S.card) :
    {A : Fin h → Finset X | Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (⋃ i, (A i : Set X)) = (S : Set X) ∧ ∀ i, (A i).card = k i}.ncard =
      Nat.multinomial Finset.univ k := by
  change (orderedPartSet S k).ncard = Nat.multinomial Finset.univ k
  classical
  induction h generalizing S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hk.symm)
    subst hS0
    have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
    have hsing : orderedPartSet (∅ : Finset X) k = {Fin.elim0} := by
      ext A; simp only [orderedPartSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ Subsingleton.elim A Fin.elim0,
        fun h ↦ h ▸ ⟨Subsingleton.pairwise, by simp, fun i ↦ Fin.elim0 i⟩⟩
    rw [huniv, Nat.multinomial_empty, hsing, Set.ncard_singleton]
  | succ h ih =>
    have hiUnion_succ : ∀ (f : Fin (h + 1) → Set X),
        (⋃ i : Fin (h + 1), f i) = f 0 ∪ ⋃ j : Fin h, f j.succ := fun f ↦ by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    have hsum_succ : k 0 + ∑ j : Fin h, k j.succ = S.card := by simpa [Fin.sum_univ_succ] using hk
    let hequiv : orderedPartSet S k ≃
        Σ B : {B : Finset X // B ∈ S.powersetCard (k 0)},
          orderedPartSet (S \ B.1) (k ∘ Fin.succ) :=
      { toFun := fun x ↦
          ⟨⟨x.1 0, Finset.mem_powersetCard.mpr ⟨Finset.coe_subset.mp (x.property.2.1 ▸
              Set.subset_iUnion (fun i : Fin (h + 1) ↦ (x.1 i : Set X)) 0), x.property.2.2 0⟩⟩,
            ⟨x.1 ∘ Fin.succ, x.property.1.comp_of_injective (Fin.succ_injective h), by
              dsimp only [Function.comp_apply]
              have hdisj0 : Disjoint (x.1 0 : Set X) (⋃ j : Fin h, (x.1 j.succ : Set X)) :=
                Set.disjoint_iUnion_right.mpr fun j ↦
                  Finset.disjoint_coe.mpr (x.property.1 (Fin.succ_ne_zero j).symm)
              rw [Finset.coe_sdiff, ← x.property.2.1, hiUnion_succ]
              exact (Set.union_sdiff_cancel_left hdisj0.inter_eq.subset).symm,
              fun j ↦ x.property.2.2 j.succ⟩⟩
        invFun := fun y ↦
          have hdisj_head : ∀ j' : Fin h, Disjoint y.1.1 (y.2.1 j') := fun j' ↦
            Finset.disjoint_coe.mp (Set.disjoint_of_subset_right
              (by rw [← Finset.coe_sdiff, ← y.2.property.2.1]
                  exact Set.subset_iUnion (fun l : Fin h ↦ (y.2.1 l : Set X)) j')
              disjoint_sdiff_self_right)
          ⟨Fin.cons y.1.1 y.2.1, by
            intro i j; refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
            · exact fun hij ↦ False.elim (hij rfl)
            · exact fun j' _ ↦ by simpa only [Fin.cons_zero, Fin.cons_succ] using hdisj_head j'
            · exact fun i' _ ↦ by
                simpa only [Fin.cons_zero, Fin.cons_succ] using (hdisj_head i').symm
            · exact fun j' i' hij ↦ by
                simpa only [Fin.cons_succ] using
                  y.2.property.1 fun hEq ↦ hij (congrArg Fin.succ hEq),
          by rw [hiUnion_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
             rw [y.2.property.2.1, Finset.coe_sdiff,
               Set.union_sdiff_cancel (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp y.1.2).1)],
          fun i ↦ Fin.cases (Finset.mem_powersetCard.mp y.1.2).2
            (fun j ↦ by simpa only [Fin.cons_succ, Function.comp_apply] using y.2.property.2.2 j) i⟩
        left_inv := fun x ↦ Subtype.ext (Fin.cons_self_tail x.1)
        right_inv := fun y ↦ Sigma.ext
          (Subtype.ext (@Fin.cons_zero h (fun _ ↦ Finset X) y.1.1 y.2.1))
          (heq_of_eq (Subtype.ext (funext fun j ↦
            @Fin.cons_succ h (fun _ ↦ Finset X) y.1.1 y.2.1 j))) }
    have hfin_fib : ∀ B : {B : Finset X // B ∈ S.powersetCard (k 0)},
        Finite (orderedPartSet (S \ B.1) (k ∘ Fin.succ)) :=
      fun B ↦ (finite_orderedPartSet (S \ B.1) (k ∘ Fin.succ)).to_subtype
    have hcard_eq : (orderedPartSet S k).ncard =
        S.card.choose (k 0) * Nat.multinomial Finset.univ (k ∘ Fin.succ) := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr hequiv, Nat.card_sigma]
      have hfib : ∀ B : {B : Finset X // B ∈ S.powersetCard (k 0)},
          Nat.card (orderedPartSet (S \ B.1) (k ∘ Fin.succ)) =
            Nat.multinomial Finset.univ (k ∘ Fin.succ) := fun ⟨B, hB⟩ ↦ by
        obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
        rw [Nat.card_coe_set_eq]
        refine ih (S \ B) (k ∘ Fin.succ) ?_
        dsimp only [Function.comp_apply]; rw [Finset.card_sdiff_of_subset hBsub, hBcard]; omega
      simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard]
    rw [hcard_eq, Fin.univ_succ, Nat.multinomial_cons]
    simp only [Nat.multinomial, Finset.sum_map, Finset.prod_map, Function.Embedding.coeFn_mk,
      Function.comp_apply, hsum_succ]

/-- If every `k i`-element subset of `S` belongs to `𝒜 i` (with `∑ i, k i = S.card`), then
`setSysRepFunc 𝒜 S` is bounded below by `Nat.multinomial Finset.univ k`. -/
theorem multinomial_le_setSysRepFunc {X : Type*} {h : ℕ} {𝒜 : Fin h → Set (Finset X)}
    {S : Finset X} {k : Fin h → ℕ} (hk : ∑ i, k i = S.card)
    (hsub : ∀ i, ∀ B : Finset X, B ⊆ S → B.card = k i → B ∈ 𝒜 i) :
    Nat.multinomial Finset.univ k ≤ setSysRepFunc 𝒜 (S : Set X) := by
  rw [← ncard_orderedPartitions_eq_multinomial S k hk, setSysRepFunc_def]
  refine Set.ncard_le_ncard (fun A ⟨hdisj, hunion, hcard⟩ ↦ ?_) (finite_setSysRepSet 𝒜 (S : Set X))
  refine ⟨fun i ↦ hsub i (A i) ?_ (hcard i), hdisj, hunion⟩
  exact Finset.coe_subset.mp (hunion ▸ Set.subset_iUnion (fun j : Fin h ↦ (A j : Set X)) i)

/-- If every `k i`-element subset of `S` belongs to `𝒜` (with `∑ i, k i = S.card`), then
`setBasisRepFunc 𝒜 h S` is bounded below by `Nat.multinomial Finset.univ k`. -/
theorem multinomial_le_setBasisRepFunc {X : Type*} {h : ℕ} {𝒜 : Set (Finset X)}
    {S : Finset X} {k : Fin h → ℕ} (hk : ∑ i, k i = S.card)
    (hsub : ∀ i, ∀ B : Finset X, B ⊆ S → B.card = k i → B ∈ 𝒜) :
    Nat.multinomial Finset.univ k ≤ setBasisRepFunc 𝒜 h S := by
  rw [← setSysRepFunc_const]; exact multinomial_le_setSysRepFunc hk hsub

private lemma add_succ_le_choose_add_succ :
    ∀ a b : ℕ, a + 1 + (b + 1) ≤ (a + 1 + (b + 1)).choose (a + 1)
  | 0, b => by simp
  | a + 1, 0 => by simp [Nat.choose_succ_self_right]
  | a + 1, b + 1 => by
    have h1 := add_succ_le_choose_add_succ a (b + 1)
    have h2 := add_succ_le_choose_add_succ (a + 1) b
    have hEq : (a + 1 + 1 + (b + 1 + 1)).choose (a + 1 + 1) =
        (a + 1 + (b + 1 + 1)).choose (a + 1) + (a + 1 + 1 + (b + 1)).choose (a + 1 + 1) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Nat.choose_succ_succ (a + b + 3) (a + 1)
    omega

/-- If `∑ i : Fin h, k i = n`, `1 ≤ n`, and `k i < n` for every `i`, then
`n ≤ Nat.multinomial Finset.univ k`. -/
theorem le_multinomial_of_sum_eq_of_forall_lt {h n : ℕ} {k : Fin h → ℕ}
    (hsum : ∑ i, k i = n) (hn : 1 ≤ n) (hlt : ∀ i, k i < n) :
    n ≤ Nat.multinomial Finset.univ k := by
  obtain ⟨i₀, hi₀u, hi₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := k) (by omega)
  have hki₀_lt : k i₀ < n := hlt i₀
  obtain ⟨a, ha⟩ : ∃ a, k i₀ = a + 1 := Nat.exists_eq_succ_of_ne_zero hi₀
  obtain ⟨b, hb⟩ : ∃ b, n - k i₀ = b + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hchoose : n ≤ n.choose (k i₀) := by
    rw [show n = a + 1 + (b + 1) by omega, ha]; exact add_succ_le_choose_add_succ a b
  rw [← Finset.insert_erase hi₀u, Nat.multinomial_insert (Finset.notMem_erase i₀ Finset.univ),
    Finset.add_sum_erase _ _ hi₀u, hsum]
  exact hchoose.trans (Nat.le_mul_of_pos_right _ (Nat.multinomial_pos _ _))

/-- For every `1 ≤ n`, `(2 * n).choose n` is strictly greater than `n`. -/
theorem lt_centralBinom_of_one_le {n : ℕ} (hn : 1 ≤ n) : n < (2 * n).choose n := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hle := add_succ_le_choose_add_succ a a
  rw [show 2 * (a + 1) = a + 1 + (a + 1) by omega]; omega

/-- For every `1 ≤ n`, `n ≤ (2 * n).choose n`. -/
theorem le_centralBinom_of_one_le {n : ℕ} (hn : 1 ≤ n) : n ≤ (2 * n).choose n :=
  (lt_centralBinom_of_one_le hn).le

/-- For every `n : ℕ`, `n ≤ (2 * n).choose n`. -/
theorem self_le_two_mul_choose (n : ℕ) : n ≤ (2 * n).choose n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact le_centralBinom_of_one_le (Nat.one_le_iff_ne_zero.mpr hn)

/-! ### Squarefree–Prime-Finset Bijection $\Phi$ -/

/-- The canonical bijection $\Phi$ between squarefree positive integers and finite sets of prime
numbers, mapping `q` to its set of prime divisors and `S` to `∏ p ∈ S, p`. -/
@[expose] def squarefreeEquivPrimeFinset :
    {q : ℕ+ // Squarefree (q : ℕ)} ≃ Finset {p : ℕ // p.Prime} where
  toFun q := ((q.1 : ℕ).primeFactors).subtype Nat.Prime
  invFun S :=
    ⟨⟨∏ p ∈ S, p.1, Finset.prod_pos fun p _ ↦ p.2.pos⟩, by
      change Squarefree (∏ p ∈ S, p.1)
      have hT : ∀ x ∈ S.map (Function.Embedding.subtype Nat.Prime), x.Prime := by
        rintro x hx; rcases Finset.mem_map.mp hx with ⟨p, -, rfl⟩; exact p.2
      have hprod : ∏ x ∈ S.map (Function.Embedding.subtype Nat.Prime), x = ∏ p ∈ S, p.1 :=
        Finset.prod_map S (Function.Embedding.subtype Nat.Prime) id
      have hpf : (∏ p ∈ S, p.1).primeFactors = S.map (Function.Embedding.subtype Nat.Prime) := by
        rw [← hprod]; exact Nat.primeFactors_prod hT
      have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p.1)
      rwa [hpf, hprod] at hsq⟩
  left_inv q := by
    apply Subtype.ext; rw [← PNat.coe_inj]
    change ∏ p ∈ ((q.1 : ℕ).primeFactors).subtype Nat.Prime, p.1 = (q.1 : ℕ)
    have hmap : (((q.1 : ℕ).primeFactors).subtype Nat.Prime).map
        (Function.Embedding.subtype Nat.Prime) = (q.1 : ℕ).primeFactors := by
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨by rintro ⟨y, _, hy, rfl⟩; exact hy,
        fun hx ↦ ⟨x, Nat.prime_of_mem_primeFactors hx, hx, rfl⟩⟩
    have hprod : ∏ p ∈ ((q.1 : ℕ).primeFactors).subtype Nat.Prime, p.1 =
        ∏ x ∈ (((q.1 : ℕ).primeFactors).subtype Nat.Prime).map
          (Function.Embedding.subtype Nat.Prime), x :=
      (Finset.prod_map _ (Function.Embedding.subtype Nat.Prime) id).symm
    rw [hprod, hmap]; exact Nat.prod_primeFactors_of_squarefree q.2
  right_inv S := by
    ext p; rw [Finset.mem_subtype]
    change p.1 ∈ (∏ r ∈ S, r.1).primeFactors ↔ p ∈ S
    have hT : ∀ x ∈ S.map (Function.Embedding.subtype Nat.Prime), x.Prime := by
      rintro x hx; rcases Finset.mem_map.mp hx with ⟨r, -, rfl⟩; exact r.2
    have hprod : ∏ r ∈ S, r.1 = ∏ x ∈ S.map (Function.Embedding.subtype Nat.Prime), x :=
      (Finset.prod_map S (Function.Embedding.subtype Nat.Prime) id).symm
    have hpf : (∏ r ∈ S, r.1).primeFactors = S.map (Function.Embedding.subtype Nat.Prime) := by
      rw [hprod]; exact Nat.primeFactors_prod hT
    rw [hpf]; simp [p.2]
theorem squarefreeEquivPrimeFinset_def (q : {q : ℕ+ // Squarefree (q : ℕ)}) :
    squarefreeEquivPrimeFinset q = ((q.1 : ℕ).primeFactors).subtype Nat.Prime := rfl
@[simp, grind =]
theorem mem_squarefreeEquivPrimeFinset {q : {q : ℕ+ // Squarefree (q : ℕ)}}
    {p : {p : ℕ // p.Prime}} :
    p ∈ squarefreeEquivPrimeFinset q ↔ p.1 ∣ (q.1 : ℕ) := by
  rw [squarefreeEquivPrimeFinset_def, Finset.mem_subtype, Nat.mem_primeFactors]
  exact ⟨fun h ↦ h.2.1, fun hdvd ↦ ⟨p.2, hdvd, q.1.ne_zero⟩⟩
@[simp, grind =]
theorem coe_squarefreeEquivPrimeFinset_symm_apply (S : Finset {p : ℕ // p.Prime}) :
    ((squarefreeEquivPrimeFinset.symm S).1 : ℕ) = ∏ p ∈ S, p.1 := rfl

/-- For any `h`-tuple of sets `ℬ : Fin h → Set ℕ+` and any squarefree positive integer `q`,
`mulSysRepFunc ℬ q.1` equals `setSysRepFunc` on `squarefreeEquivPrimeFinset q`. -/
theorem mulSysRepFunc_squarefree_eq_setSysRepFunc {h : ℕ} (ℬ : Fin h → Set ℕ+)
    (q : {q : ℕ+ // Squarefree (q : ℕ)}) :
    mulSysRepFunc ℬ q.1 =
      setSysRepFunc (fun i ↦ squarefreeEquivPrimeFinset '' {b | b.1 ∈ ℬ i})
        (squarefreeEquivPrimeFinset q : Set {p : ℕ // p.Prime}) := by
  classical
  rw [mulSysRepFunc_def, setSysRepFunc_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun ⟨b, hb, hprod⟩ ↦
        have hsq : ∀ i, Squarefree (b i : ℕ) := fun i ↦ q.2.squarefree_of_dvd
          (by rw [← hprod, coe_finset_prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        ⟨fun i ↦ squarefreeEquivPrimeFinset ⟨b i, hsq i⟩, fun i ↦ ⟨⟨b i, hsq i⟩, hb i, rfl⟩,
          fun i j hij ↦ by
            dsimp only; refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
            rw [mem_squarefreeEquivPrimeFinset] at hpi hpj
            have hpair : (b i : ℕ) * (b j : ℕ) = ∏ k ∈ ({i, j} : Finset (Fin h)), (b k : ℕ) :=
              (Finset.prod_pair (f := fun k : Fin h ↦ (b k : ℕ)) hij).symm
            have hmul_dvd : (b i : ℕ) * (b j : ℕ) ∣ (q.1 : ℕ) := by
              rw [← hprod, coe_finset_prod, hpair]
              exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
            exact Nat.squarefree_iff_prime_squarefree.mp q.2 p.1 p.2
              ((mul_dvd_mul hpi hpj).trans hmul_dvd),
          by ext p; simp only [Set.mem_iUnion, Finset.mem_coe, mem_squarefreeEquivPrimeFinset]
             rw [← hprod, coe_finset_prod, p.2.prime.dvd_finsetProd_iff]; simp⟩
      invFun := fun ⟨A, hA, hdisj, hunion⟩ ↦
        ⟨fun i ↦ (squarefreeEquivPrimeFinset.symm (A i)).1,
          fun i ↦ by
            obtain ⟨x, hx, hxEq⟩ := hA i; dsimp only
            rwa [← hxEq, squarefreeEquivPrimeFinset.symm_apply_apply],
          by rw [← PNat.coe_inj, coe_finset_prod]
             simp_rw [coe_squarefreeEquivPrimeFinset_symm_apply]
             have hdisj' : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin h)) : Set (Fin h)) A :=
               fun i _ j _ hij ↦ hdisj hij
             have hbiUnion : Finset.univ.biUnion A = squarefreeEquivPrimeFinset q := by
               rw [← Finset.coe_inj, Finset.coe_biUnion]; simpa using hunion
             rw [← Finset.prod_biUnion hdisj', hbiUnion,
               ← coe_squarefreeEquivPrimeFinset_symm_apply,
               squarefreeEquivPrimeFinset.symm_apply_apply]⟩
      left_inv := fun ⟨b, _⟩ ↦ by
        ext i : 2; exact congrArg Subtype.val (squarefreeEquivPrimeFinset.symm_apply_apply ⟨b i, _⟩)
      right_inv := fun ⟨A, _⟩ ↦ by
        ext i : 2; exact squarefreeEquivPrimeFinset.apply_symm_apply (A i) }

/-- Specialization of `mulSysRepFunc_squarefree_eq_setSysRepFunc` to a single set `B ⊆ ℕ+`. -/
theorem mulRepFunc_squarefree_eq_setBasisRepFunc (B : Set ℕ+) (h : ℕ)
    (q : {q : ℕ+ // Squarefree (q : ℕ)}) :
    mulRepFunc B h q.1 =
      setBasisRepFunc (squarefreeEquivPrimeFinset '' {b | b.1 ∈ B}) h
        (squarefreeEquivPrimeFinset q) := by
  rw [← mulSysRepFunc_const, mulSysRepFunc_squarefree_eq_setSysRepFunc, setSysRepFunc_const]

/-- For any `d, N : ℕ`, there are only finitely many `d`-element sets of primes whose product is
strictly less than `N`. -/
theorem finite_primeFinsets_card_prod_lt (d N : ℕ) :
    {S : Finset {p : ℕ // p.Prime} |
      S.card = d ∧ ((squarefreeEquivPrimeFinset.symm S).1 : ℕ) < N}.Finite := by
  let f : Finset {p : ℕ // p.Prime} → ℕ := fun S ↦ ((squarefreeEquivPrimeFinset.symm S).1 : ℕ)
  have hf : Function.Injective f := fun S₁ S₂ hEq ↦
    squarefreeEquivPrimeFinset.symm.injective (Subtype.ext (PNat.coe_inj.mp hEq))
  exact ((Set.finite_Iio N).preimage hf.injOn).subset fun _ hS ↦ hS.2

end Papers.arxiv_2011_13513
