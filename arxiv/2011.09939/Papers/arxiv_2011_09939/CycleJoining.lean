module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "Further Results on Pure
   Summing Registers and Complementary Ones", arXiv:2011.09939 (v1),
   https://arxiv.org/abs/2011.09939v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2011_09939.PreferredState

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cycle-Joining Theory, Intra-Weight Main Cycles, and Bridging States for $\mathrm{CSR}_n$

This module formalizes the cycle-joining lemmas, general transposition-merge theorem for bijections,
intra-weight main-cycle construction $MC_k$, and inter-weight bridging state families for the
$n$-stage complementary summing register ($\mathrm{CSR}_n$), proved under standard Lean axioms:

1. **General cycle-joining for bijections**: composing a bijection `π` on a finite type with
   `Equiv.swap x y` across distinct periodic orbits merges them into a single orbit of period
   `l₁ + l₂` (`bijective_swap_comp`, `periodicOrbit_swap_comp_other`, `minimalPeriod_swap_comp_add`,
   `toFinset_periodicOrbit_swap_comp`, `swap_comp_periodicOrbit_merge`).
2. **$\mathrm{CSR}_n$ cycle-joining lemmas and source discrepancies**: Etzion–Lempel's
intra-weight step
   (`csr_lemma2`), the inter-weight companion step (`csr_lemma3`), the predecessor parity criterion
   (`csr_lemma4`), the sharp predecessor exclusion property for preferred states of non-run-cycles
   (`csrNext_ne_preferredState_of_stateParity_eq_add_one`), and counterexamples for the literal
   phrasing (`errata_lemma5_literal_nonRunCycle`, `errata_lemma5_predecessor_runCycle`).
3. **Intra-weight main cycles $MC_k$**: disjointness of preferred-companion pairs across
   non-run-cycles, intra-weight operators (`IsNonRunPreferredOrCompanion`, `csrIntraSwap`,
   `csrIntraNext`), the computable state-local test (`isNonRunPreferredOrCompanion_fsrNext_iff`),
   injectivity of `csrCycleRank`, and the main-cycle theorem (`csrIntraNext_mainCycle`).
4. **Inter-weight bridging states $U_{2k+1}$**: `IsBridgingState`, exact count `card_bridgingStates`
   equal to $\binom{n-1}{2k-1}$, `IsValidBridgingFamily`, and `canonicalBridgingFamily`.

## Main declarations

- `Papers.arxiv_2011_09939.swap_comp_periodicOrbit_merge`,
  `Papers.arxiv_2011_09939.minimalPeriod_swap_comp_add`,
  `Papers.arxiv_2011_09939.toFinset_periodicOrbit_swap_comp`
- `Papers.arxiv_2011_09939.csr_lemma2`, `Papers.arxiv_2011_09939.csr_lemma3`,
  `Papers.arxiv_2011_09939.csr_lemma4`,
  `Papers.arxiv_2011_09939.csrNext_ne_preferredState_of_stateParity_eq_add_one`
- `Papers.arxiv_2011_09939.errata_lemma5_literal_nonRunCycle`,
  `Papers.arxiv_2011_09939.errata_lemma5_predecessor_runCycle`
- `Papers.arxiv_2011_09939.isNonRunPreferredOrCompanion_fsrNext_iff`,
  `Papers.arxiv_2011_09939.csrIntraNext`, `Papers.arxiv_2011_09939.csrIntraNext_mainCycle`
- `Papers.arxiv_2011_09939.IsBridgingState`, `Papers.arxiv_2011_09939.card_bridgingStates`,
  `Papers.arxiv_2011_09939.IsValidBridgingFamily`,
  `Papers.arxiv_2011_09939.canonicalBridgingFamily`,
  `Papers.arxiv_2011_09939.isValidBridgingFamily_canonicalBridgingFamily`

## Source correspondence

- `20180512els.tex` (`arXiv:2011.09939v1`), Section 3 (lines
  218–295 and 367–400): Lemma 4, Lemma 5, Lemma 6, Lemma 7, main cycles $MC_k$ ($0 \le k \le
  \lfloor n/2
  \rfloor$), Algorithm 1's intra-weight test, and the $\binom{n-1}{2k-1}$ bridging-state count.

## Formalization Notes

- In `20180512els.tex` (`arXiv:2011.09939v1`), Section 3, Lemma 7
  (, lines 238–244), the text writes $S_i \notin \{P(C), P(C)'\}$ when
  $p_i = a_i \oplus 1$, while its proof assumes $S_{i+1} \in \{P(C), P(C)'\}$ in canonical
  non-run-cycle form. Taken literally on $S_i$, this fails at $n = 5$ on `S₅ = (0, 1, 1, 0, 1)`
  (`errata_lemma5_literal_nonRunCycle`); for $S_{i+1}$, excluding run-cycles is required as shown at
  $n = 3$ on `S₃ = (0, 1, 0)` (`errata_lemma5_predecessor_runCycle`). The sharp successor lemma for
  non-run-cycles is `csrNext_ne_preferredState_of_stateParity_eq_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09939

private lemma zmod2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
private lemma zmod2_ne_add_one_iff_eq : ∀ x y : ZMod 2, x ≠ y + 1 ↔ x = y := by decide

private lemma mem_cycle_toFinset_iff {α : Type*} [DecidableEq α] {C : Cycle α} {x : α} :
    x ∈ C.toFinset ↔ x ∈ C :=
  Quotient.inductionOn' C (by simp)

/-! ### 1. General Cycle-Joining Theorem for Bijections -/

/-- Under a bijection `π` on a finite type, if `z` belongs to the periodic orbit of `w`, then `z`
and `w` have the same periodic orbit. -/
theorem periodicOrbit_eq_of_mem {α : Type*} [Finite α] {π : α → α} (hπ : Function.Bijective π)
    {z w : α} (hz : z ∈ Function.periodicOrbit π w) :
    Function.periodicOrbit π z = Function.periodicOrbit π w := by
  have hw : w ∈ Function.periodicPts π := hπ.injective.mem_periodicPts w
  obtain ⟨k, rfl⟩ := (Function.mem_periodicOrbit_iff hw).mp hz
  exact Function.periodicOrbit_apply_iterate_eq hw k

/-- Under a bijection `π` on a finite type, two periodic orbits `periodicOrbit π x` and
`periodicOrbit π y` are distinct if and only if `y ∉ periodicOrbit π x`. -/
theorem periodicOrbit_ne_iff_notMem {α : Type*} [Finite α] {π : α → α} (hπ : Function.Bijective π)
    {x y : α} :
    Function.periodicOrbit π x ≠ Function.periodicOrbit π y ↔ y ∉ Function.periodicOrbit π x := by
  refine ⟨fun hne hy ↦ hne (periodicOrbit_eq_of_mem hπ hy).symm, fun hy heq ↦ hy ?_⟩
  rw [heq]
  exact Function.self_mem_periodicOrbit (hπ.injective.mem_periodicPts y)

/-- Composing a bijection `π` with `Equiv.swap x y` preserves bijectivity. -/
theorem bijective_swap_comp {α : Type*} [DecidableEq α] {π : α → α} (hπ : Function.Bijective π)
    (x y : α) : Function.Bijective (fun z ↦ Equiv.swap x y (π z)) :=
  (Equiv.swap x y).bijective.comp hπ

private lemma iterate_swap_comp_other {α : Type*} [Finite α] [DecidableEq α] {π : α → α}
    (hπ : Function.Bijective π) {x y z : α}
    (hzx : z ∉ Function.periodicOrbit π x) (hzy : z ∉ Function.periodicOrbit π y) :
    ∀ k : ℕ, ((fun w ↦ Equiv.swap x y (π w))^[k] z) = π^[k] z
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_swap_comp_other hπ hzx hzy k]
    have hmem : π (π^[k] z) ∈ Function.periodicOrbit π z := by
      rw [← Function.iterate_succ_apply' π k z]
      exact Function.iterate_mem_periodicOrbit (hπ.injective.mem_periodicPts z) (k + 1)
    have hnex : π (π^[k] z) ≠ x := fun heq ↦ hzx <| by
      rw [← heq, periodicOrbit_eq_of_mem hπ hmem]
      exact Function.self_mem_periodicOrbit (hπ.injective.mem_periodicPts z)
    have hney : π (π^[k] z) ≠ y := fun heq ↦ hzy <| by
      rw [← heq, periodicOrbit_eq_of_mem hπ hmem]
      exact Function.self_mem_periodicOrbit (hπ.injective.mem_periodicPts z)
    exact Equiv.swap_apply_of_ne_of_ne hnex hney

/-- Composing a bijection `π` with `Equiv.swap x y` leaves unchanged every periodic orbit disjoint
from those of `x` and `y`. -/
theorem periodicOrbit_swap_comp_other {α : Type*} [Finite α] [DecidableEq α] {π : α → α}
    (hπ : Function.Bijective π) {x y z : α}
    (hzx : z ∉ Function.periodicOrbit π x) (hzy : z ∉ Function.periodicOrbit π y) :
    Function.periodicOrbit (fun w ↦ Equiv.swap x y (π w)) z = Function.periodicOrbit π z := by
  let π' : α → α := fun w ↦ Equiv.swap x y (π w)
  have hiter : ∀ k : ℕ, π'^[k] z = π^[k] z := iterate_swap_comp_other hπ hzx hzy
  have hmin : Function.minimalPeriod π' z = Function.minimalPeriod π z := by
    rw [Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt,
      Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt]
    simp_rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
  rw [Function.periodicOrbit.eq_1, Function.periodicOrbit.eq_1, hmin]
  congr 1
  exact List.map_congr_left fun k _ ↦ hiter k

private lemma iterate_swap_comp_of_lt {α : Type*} [Finite α] [DecidableEq α] {π : α → α}
    (hπ : Function.Bijective π) {x y : α} (hyx : y ∉ Function.periodicOrbit π x) :
    ∀ {j : ℕ}, j < Function.minimalPeriod π x →
      ((fun w ↦ Equiv.swap x y (π w))^[j] x) = π^[j] x
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_swap_comp_of_lt hπ hyx (Nat.lt_of_succ_lt hj)]
    have hstep : π (π^[j] x) = π^[j + 1] x := (Function.iterate_succ_apply' π j x).symm
    have hnex : π (π^[j] x) ≠ x := fun heq ↦ by
      rw [hstep] at heq
      have hper : Function.IsPeriodicPt π (j + 1) x := heq
      exact not_le_of_gt hj (hper.minimalPeriod_le (Nat.succ_pos j))
    have hney : π (π^[j] x) ≠ y := fun heq ↦ hyx <| by
      rw [← heq, hstep]
      exact Function.iterate_mem_periodicOrbit (hπ.injective.mem_periodicPts x) (j + 1)
    exact Equiv.swap_apply_of_ne_of_ne hnex hney

private lemma iterate_swap_comp_minimalPeriod {α : Type*} [Finite α] [DecidableEq α] {π : α → α}
    (hπ : Function.Bijective π) {x y : α} (hyx : y ∉ Function.periodicOrbit π x) :
    ((fun w ↦ Equiv.swap x y (π w))^[Function.minimalPeriod π x] x) = y := by
  let l₁ := Function.minimalPeriod π x
  have hl₁ : 0 < l₁ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hπ.injective.mem_periodicPts x)
  have hsub : l₁ = (l₁ - 1) + 1 := (Nat.sub_add_cancel hl₁).symm
  change ((fun w ↦ Equiv.swap x y (π w))^[l₁] x) = y
  conv_lhs => rw [hsub]
  rw [Function.iterate_succ_apply',
    iterate_swap_comp_of_lt hπ hyx (show l₁ - 1 < l₁ by omega),
    ← Function.iterate_succ_apply' π (l₁ - 1) x, Nat.succ_eq_add_one, ← hsub,
    Function.iterate_minimalPeriod, Equiv.swap_apply_left]

/-- Composing a bijection `π` with `Equiv.swap x y` when `y ∉ periodicOrbit π x` produces a merged
orbit through `x` whose minimal period is `minimalPeriod π x + minimalPeriod π y`. -/
theorem minimalPeriod_swap_comp_add {α : Type*} [Finite α] [DecidableEq α] {π : α → α}
    (hπ : Function.Bijective π) {x y : α} (hyx : y ∉ Function.periodicOrbit π x) :
    Function.minimalPeriod (fun w ↦ Equiv.swap x y (π w)) x =
      Function.minimalPeriod π x + Function.minimalPeriod π y := by
  let π' : α → α := fun w ↦ Equiv.swap x y (π w)
  have hxy : x ∉ Function.periodicOrbit π y := by
    rw [← periodicOrbit_ne_iff_notMem hπ]
    exact ((periodicOrbit_ne_iff_notMem hπ).mpr hyx).symm
  let l₁ := Function.minimalPeriod π x
  let l₂ := Function.minimalPeriod π y
  have hl₁ : 0 < l₁ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hπ.injective.mem_periodicPts x)
  have hl₂ : 0 < l₂ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hπ.injective.mem_periodicPts y)
  have hx_to_y : π'^[l₁] x = y := iterate_swap_comp_minimalPeriod hπ hyx
  have hswap_symm : π' = fun w ↦ Equiv.swap y x (π w) := by
    ext w; dsimp only [π']; rw [Equiv.swap_comm]
  have hy_lt : ∀ r < l₂, π'^[r] y = π^[r] y := by
    intro r hr; rw [hswap_symm]; exact iterate_swap_comp_of_lt hπ hxy hr
  have hy_to_x : π'^[l₂] y = x := by
    rw [hswap_symm]; exact iterate_swap_comp_minimalPeriod hπ hxy
  have hper_sum : Function.IsPeriodicPt π' (l₁ + l₂) x := by
    change π'^[l₁ + l₂] x = x
    rw [add_comm, Function.iterate_add_apply, hx_to_y, hy_to_x]
  have hpos_sum : 0 < l₁ + l₂ := by omega
  have hle : Function.minimalPeriod π' x ≤ l₁ + l₂ := hper_sum.minimalPeriod_le hpos_sum
  have hpos : 0 < Function.minimalPeriod π' x := hper_sum.minimalPeriod_pos hpos_sum
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    let m := Function.minimalPeriod π' x
    have hm_eq : π'^[m] x = x := Function.iterate_minimalPeriod
    by_cases hm1 : m < l₁
    · rw [iterate_swap_comp_of_lt hπ hyx hm1] at hm_eq
      exact not_le_of_gt hm1 (Function.IsPeriodicPt.minimalPeriod_le hpos hm_eq)
    · have hm_split : m = (m - l₁) + l₁ := by omega
      rw [hm_split, Function.iterate_add_apply, hx_to_y, hy_lt (m - l₁) (by omega)] at hm_eq
      exact hxy (hm_eq ▸
        Function.iterate_mem_periodicOrbit (hπ.injective.mem_periodicPts y) (m - l₁))
  · exact heq

/-- Under `fun w ↦ Equiv.swap x y (π w)` (`y ∉ periodicOrbit π x`), `y` belongs to the periodic
orbit of `x` and the vertex set of the merged orbit is the union of the two original orbits. -/
theorem toFinset_periodicOrbit_swap_comp {α : Type*} [Finite α] [DecidableEq α] {π : α → α}
    (hπ : Function.Bijective π) {x y : α} (hyx : y ∉ Function.periodicOrbit π x) :
    y ∈ Function.periodicOrbit (fun w ↦ Equiv.swap x y (π w)) x ∧
      (Function.periodicOrbit (fun w ↦ Equiv.swap x y (π w)) x).toFinset =
        (Function.periodicOrbit π x).toFinset ∪ (Function.periodicOrbit π y).toFinset := by
  let π' : α → α := fun w ↦ Equiv.swap x y (π w)
  have hxy : x ∉ Function.periodicOrbit π y := by
    rw [← periodicOrbit_ne_iff_notMem hπ]
    exact ((periodicOrbit_ne_iff_notMem hπ).mpr hyx).symm
  have hπ' : Function.Bijective π' := bijective_swap_comp hπ x y
  have hx : x ∈ Function.periodicPts π := hπ.injective.mem_periodicPts x
  have hy : y ∈ Function.periodicPts π := hπ.injective.mem_periodicPts y
  have hx' : x ∈ Function.periodicPts π' := hπ'.injective.mem_periodicPts x
  let l₁ := Function.minimalPeriod π x
  let l₂ := Function.minimalPeriod π y
  have hl₁ : 0 < l₁ := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hl₂ : 0 < l₂ := Function.minimalPeriod_pos_of_mem_periodicPts hy
  have hx_to_y : π'^[l₁] x = y := iterate_swap_comp_minimalPeriod hπ hyx
  have hswap_symm : π' = fun w ↦ Equiv.swap y x (π w) := by
    ext w; dsimp only [π']; rw [Equiv.swap_comm]
  have hy_lt : ∀ r < l₂, π'^[r] y = π^[r] y := by
    intro r hr; rw [hswap_symm]; exact iterate_swap_comp_of_lt hπ hxy hr
  have hmin : Function.minimalPeriod π' x = l₁ + l₂ := minimalPeriod_swap_comp_add hπ hyx
  have hy_mem : y ∈ Function.periodicOrbit π' x := by
    rw [← hx_to_y]; exact Function.iterate_mem_periodicOrbit hx' l₁
  refine ⟨hy_mem, ?_⟩
  ext z
  rw [Finset.mem_union, mem_cycle_toFinset_iff, mem_cycle_toFinset_iff, mem_cycle_toFinset_iff]
  change z ∈ Function.periodicOrbit π' x ↔ _
  rw [Function.mem_periodicOrbit_iff hx', Function.mem_periodicOrbit_iff hx,
    Function.mem_periodicOrbit_iff hy]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · let r := k % (l₁ + l₂)
    have hr_lt : r < l₁ + l₂ := Nat.mod_lt k (by omega)
    have hr_eq : π'^[r] x = z := by
      dsimp only [r]; rw [← hmin, Function.iterate_mod_minimalPeriod_eq, hk]
    by_cases hr1 : r < l₁
    · rw [iterate_swap_comp_of_lt hπ hyx hr1] at hr_eq
      exact Or.inl ⟨r, hr_eq⟩
    · have hsplit : r = (r - l₁) + l₁ := by omega
      rw [hsplit, Function.iterate_add_apply, hx_to_y, hy_lt (r - l₁) (by omega)] at hr_eq
      exact Or.inr ⟨r - l₁, hr_eq⟩
  · rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k % l₁, ?_⟩
      rw [iterate_swap_comp_of_lt hπ hyx (Nat.mod_lt k hl₁), Function.iterate_mod_minimalPeriod_eq]
    · refine ⟨k % l₂ + l₁, ?_⟩
      rw [Function.iterate_add_apply, hx_to_y, hy_lt (k % l₂) (Nat.mod_lt k hl₂),
        Function.iterate_mod_minimalPeriod_eq]

/-- Combined cycle-joining theorem for bijections: composing `π` with `Equiv.swap x y` across two
distinct periodic orbits preserves bijectivity, merges those two orbits into one orbit of period
`minimalPeriod π x + minimalPeriod π y`, and preserves all other periodic orbits. -/
theorem swap_comp_periodicOrbit_merge {α : Type*} [Finite α] [DecidableEq α] {π : α → α}
    (hπ : Function.Bijective π) {x y : α}
    (horb : Function.periodicOrbit π x ≠ Function.periodicOrbit π y) :
    let π' : α → α := fun w ↦ Equiv.swap x y (π w)
    Function.Bijective π' ∧
      Function.minimalPeriod π' x = Function.minimalPeriod π x + Function.minimalPeriod π y ∧
      y ∈ Function.periodicOrbit π' x ∧
      (Function.periodicOrbit π' x).toFinset =
        (Function.periodicOrbit π x).toFinset ∪ (Function.periodicOrbit π y).toFinset ∧
      ∀ z : α, z ∉ Function.periodicOrbit π x → z ∉ Function.periodicOrbit π y →
        Function.periodicOrbit π' z = Function.periodicOrbit π z := by
  have hyx : y ∉ Function.periodicOrbit π x := (periodicOrbit_ne_iff_notMem hπ).mp horb
  obtain ⟨hy_mem, hfin⟩ := toFinset_periodicOrbit_swap_comp hπ hyx
  exact ⟨bijective_swap_comp hπ x y, minimalPeriod_swap_comp_add hπ hyx, hy_mem, hfin,
    fun z hzx hzy ↦ periodicOrbit_swap_comp_other hπ hzx hzy⟩

/-! ### 2. CSR Intra-Weight and Inter-Weight Cycle-Joining Lemmas and Source Discrepancies -/

private lemma hammingWeight_companionState_of_last_eq_one {n : ℕ} (hn : 1 ≤ n)
    {S : Fin n → ZMod 2} (hlast : S ⟨n - 1, by omega⟩ = 1) :
    hammingWeight S = hammingWeight (companionState S) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hlast' : S (Fin.last m) = 1 := hlast
  have hcomp_snoc : companionState S = Fin.snoc (Fin.init S) 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [hlast', zmod2_add_self]
    · simp [Fin.init, Fin.val_castSucc, ne_of_lt j.isLt]
  have hS_snoc : S = Fin.snoc (Fin.init S) 1 := by
    conv_lhs => rw [← Fin.snoc_init_self S]
    rw [hlast']
  conv_lhs => rw [hS_snoc]
  rw [hcomp_snoc, hammingWeight_snoc, hammingWeight_snoc]
  rfl

private lemma add_le_of_hasLeadingOnes_of_last_zero {n s k : ℕ} {u : Fin (n + 1) → ZMod 2}
    (hk : k < n + 1) (_hs1 : 1 ≤ s) (hun : u ⟨n, Nat.lt_succ_self n⟩ = 0)
    (hlead : HasLeadingOnes s (cyclicShiftVec k u)) :
    ∃ _ : k + s ≤ n, ∀ d : ℕ, (hd : d < s) → u ⟨k + d, by omega⟩ = 1 := by
  have hks : k + s ≤ n := by
    by_contra hgt
    have hjlt : n - k < s := by omega
    have hj_fin : n - k < n + 1 := lt_of_lt_of_le hjlt hlead.1
    have h1 := hlead.2 ⟨n - k, hj_fin⟩ hjlt
    rw [cyclicShiftVec_apply] at h1
    have hmod : (n - k + k) % (n + 1) = n := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
    have h0 : u ⟨(n - k + k) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ = 0 :=
      (congr_arg u (Fin.ext hmod)).trans hun
    rw [h0] at h1
    exact absurd h1 (by decide)
  refine ⟨hks, fun d hd ↦ ?_⟩
  have h1 := hlead.2 ⟨d, by omega⟩ hd
  rw [cyclicShiftVec_apply] at h1
  have hmod : (d + k) % (n + 1) = k + d := by
    rw [add_comm, Nat.mod_eq_of_lt (by omega)]
  exact (congr_arg u (Fin.ext hmod.symm)).trans h1

/-- Etzion–Lempel intra-weight step for $\mathrm{CSR}_n$: for any non-run-cycle `C₁` of
$\mathrm{CSR}_n$, let `P₁ := preferredState n C₁`, `B := (1, P₁_0, …, P₁_{n-2})`,
`P₁' := companionState P₁`, and `C₂` be the cycle of `P₁'`. Then `B` and `P₁'` lie on `C₂ ≠ C₁`,
`C₂` has the same extended weight as `C₁`, and either
`cycleMaxOnesRun n C₂ = cycleMaxOnesRun n C₁ + 1`, or
`cycleMaxOnesRun n C₂ = cycleMaxOnesRun n C₁` and `base2Val P₁ < base2Val (preferredState n C₂)`. -/
theorem csr_lemma2 {n : ℕ} {C₁ : Cycle (Fin n → ZMod 2)}
    (hC₁ : C₁ ∈ fsrCycles (csrFeedback n)) (hnrun₁ : ¬IsRunCycle n C₁) :
    let P₁ := preferredState n C₁
    let B : Fin n → ZMod 2 := fun i ↦
      if (i : ℕ) = 0 then 1 else P₁ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
    let P₁' := companionState P₁
    let C₂ := Function.periodicOrbit (fsrNext (csrFeedback n)) P₁'
    (C₂ ∈ fsrCycles (csrFeedback n) ∧ B ∈ C₂ ∧ P₁' ∈ C₂ ∧ C₂ ≠ C₁) ∧
      cycleExtendedWeight (csrFeedback n) C₂ = cycleExtendedWeight (csrFeedback n) C₁ ∧
      (cycleMaxOnesRun n C₂ = cycleMaxOnesRun n C₁ + 1 ∨
        (cycleMaxOnesRun n C₂ = cycleMaxOnesRun n C₁ ∧
          base2Val P₁ < base2Val (preferredState n C₂))) := by
  intro P₁ B P₁' C₂
  obtain ⟨hP₁C₁, hcan₁, _⟩ := extendedState_preferredState_of_not_isRunCycle hC₁ hnrun₁
  let e₁ := extendedState (csrFeedback n) P₁
  let e₂ := extendedState (csrFeedback n) P₁'
  let t₁ := cycleMaxOnesRun n C₁
  change IsCanonicalExtForm t₁ e₁ at hcan₁
  obtain ⟨r, hrt3, he₁_z, he₁_o, he₁_rt, he₁_n1, he₁_n0⟩ := hcan₁
  have hn : 1 ≤ n := by omega
  have hns := isNonsingular_csrFeedback hn
  have he₁_mem : e₁ ∈ extendedReps (csrFeedback n) C₁ := mem_extendedReps_iff.mpr ⟨P₁, hP₁C₁, rfl⟩
  have ht₁_eq : t₁ = maxCyclicOnesRun e₁ := cycleMaxOnesRun_eq_of_mem_extendedReps hC₁ he₁_mem
  have he₁_nrun : ¬IsCyclicRunVec e₁ := fun h ↦
    hnrun₁ ((isRunCycle_iff_exists hC₁).mpr ⟨e₁, he₁_mem, h⟩)
  obtain ⟨ht₁_pos, ht₁_bd, _⟩ :=
    exists_cyclicShift_isCanonicalExtForm (odd_stateExtendedWeight_csr P₁) he₁_nrun
  rw [← ht₁_eq] at ht₁_pos ht₁_bd
  have hP₁_last : P₁ ⟨n - 1, by omega⟩ = 1 :=
    (extendedState_castSucc (csrFeedback n) P₁ ⟨n - 1, by omega⟩).symm.trans he₁_n1
  have hfP₁ : csrFeedback n P₁ = 0 :=
    (extendedState_last (csrFeedback n) P₁).symm.trans he₁_n0
  have hpP₁ : stateParity P₁ = 1 := by
    have h := hfP₁; rw [csrFeedback_apply, ← stateParity_def] at h
    rcases zmod2_eq_zero_or_one (stateParity P₁) with h0 | h1
    · rw [h0] at h; exact absurd h (by decide)
    · exact h1
  have hpP₁' : stateParity P₁' = 0 := by
    dsimp only [P₁']
    rw [stateParity_companionState hn P₁, hpP₁, zmod2_add_self]
  have hfP₁' : csrFeedback n P₁' = 1 := by
    rw [csrFeedback_apply, ← stateParity_def, hpP₁', zero_add]
  have hC₂ : C₂ ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles P₁'
  have hP₁'C₂ : P₁' ∈ C₂ := Function.self_mem_periodicOrbit (hns.mem_periodicPts P₁')
  have hB_eq : B = csrPrev P₁' := by
    ext ⟨i, hi⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · change (1 : ZMod 2) = csrPrev P₁' ⟨0, hi⟩
      rw [csrPrev_apply, ← stateParity_def, hpP₁']; rfl
    · simp only [B, csrPrev_apply, hi0, ↓reduceIte, P₁', companionState_apply,
        show i - 1 + 1 ≠ n by omega]
  have hBC₂ : B ∈ C₂ := by
    rw [hns.mem_cycle_iff_fsrNext_mem hC₂ B, hB_eq, fsrNext_csrPrev]; exact hP₁'C₂
  have hw_eq : cycleExtendedWeight (csrFeedback n) C₂ = cycleExtendedWeight (csrFeedback n) C₁ := by
    rw [(csr_hasConstExtendedWeight hC₂).cycleExtendedWeight_eq hP₁'C₂,
      (csr_hasConstExtendedWeight hC₁).cycleExtendedWeight_eq hP₁C₁,
      stateExtendedWeight_eq, stateExtendedWeight_eq, hfP₁, hfP₁']
    dsimp only [P₁']
    rw [hammingWeight_companionState_of_last_eq_one hn hP₁_last]
    rfl
  have he₂_mem : e₂ ∈ extendedReps (csrFeedback n) C₂ :=
    mem_extendedReps_iff.mpr ⟨P₁', hP₁'C₂, rfl⟩
  have ht₂_eq : cycleMaxOnesRun n C₂ = maxCyclicOnesRun e₂ :=
    cycleMaxOnesRun_eq_of_mem_extendedReps hC₂ he₂_mem
  have he₂_agree : ∀ i : Fin (n + 1), (i : ℕ) < n - 1 → e₂ i = e₁ i := by
    intro i hi
    have hi_lt := i.isLt
    have h1 := extendedState_castSucc (csrFeedback n) P₁' ⟨i.val, by omega⟩
    have h2 := extendedState_castSucc (csrFeedback n) P₁ ⟨i.val, by omega⟩
    have hcast : (⟨i.val, by omega⟩ : Fin n).castSucc = i := Fin.ext rfl
    rw [hcast] at h1 h2
    dsimp only [e₁, e₂, P₁'] at h1 h2 ⊢
    rw [h1, h2, companionState_apply, ite_eq_right (show i.val + 1 ≠ n by omega)]
  have he₂_n1 : e₂ ⟨n - 1, by omega⟩ = 0 := by
    have h1 := extendedState_castSucc (csrFeedback n) P₁' ⟨n - 1, by omega⟩
    have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = ⟨n - 1, by omega⟩ := Fin.ext rfl
    rw [hcast] at h1
    dsimp only [e₂, P₁'] at h1 ⊢
    rw [h1, companionState_apply, ite_eq_left (by dsimp only; omega), hP₁_last, zmod2_add_self]
  have he₂_n0 : e₂ ⟨n, Nat.lt_succ_self n⟩ = 1 :=
    (extendedState_last (csrFeedback n) P₁').trans hfP₁'
  let u₁ := cyclicShiftVec n e₁
  let u₂ := cyclicShiftVec n e₂
  have hu₂_zero : u₂ ⟨0, Nat.succ_pos n⟩ = 1 := by
    simpa [u₂, Nat.mod_eq_of_lt (Nat.lt_succ_self n)] using he₂_n0
  have hu₂_last : u₂ ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    have hmod : (n + n) % (n + 1) = n - 1 := by
      rw [show n + n = (n - 1) + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact (congr_arg e₂ (Fin.ext hmod)).trans he₂_n1
  have hu_mid : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjn : j < n) →
      u₂ ⟨j, by omega⟩ = e₁ ⟨j - 1, by omega⟩ ∧
        u₂ ⟨j, by omega⟩ = u₁ ⟨j, by omega⟩ := by
    intro j hj1 hjn
    have hmod : (j + n) % (n + 1) = j - 1 := by
      rw [show j + n = (j - 1) + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h₂ : u₂ ⟨j, by omega⟩ = e₂ ⟨j - 1, by omega⟩ := congr_arg e₂ (Fin.ext hmod)
    have h₁ : u₁ ⟨j, by omega⟩ = e₁ ⟨j - 1, by omega⟩ := congr_arg e₁ (Fin.ext hmod)
    have hag := he₂_agree ⟨j - 1, by omega⟩ (by dsimp only; omega)
    exact ⟨h₂.trans hag, (h₂.trans hag).trans h₁.symm⟩
  have hrun_pos_le : ∀ k s : ℕ, k < n + 1 → 1 ≤ s →
      HasLeadingOnes s (cyclicShiftVec k u₂) →
      (k = 0 ∧ ∀ d : ℕ, (hd : d < s) → ∃ _ : d ≤ n - 1, u₂ ⟨d, by omega⟩ = 1) ∨
      (1 ≤ k ∧ s ≤ t₁) := by
    intro k s hk hs1 hlead
    obtain ⟨hks, hones⟩ := add_le_of_hasLeadingOnes_of_last_zero hk hs1 hu₂_last hlead
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Or.inl ⟨rfl, fun d hd ↦ ⟨by omega, by simpa using hones d hd⟩⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have hlead₁ : HasLeadingOnes s (cyclicShiftVec k u₁) := ⟨hlead.1, fun j hj ↦ by
        rw [cyclicShiftVec_apply]
        have hj_lt := j.isLt
        have hmod : ((j : ℕ) + k) % (n + 1) = k + (j : ℕ) := by
          rw [add_comm, Nat.mod_eq_of_lt (by omega)]
        have heq_u₁ : u₁ ⟨((j : ℕ) + k) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
            u₁ ⟨k + (j : ℕ), by omega⟩ := congr_arg u₁ (Fin.ext hmod)
        rw [heq_u₁, ← (hu_mid (k + (j : ℕ)) (by omega) (by omega)).2]
        exact hones (j : ℕ) hj⟩
      have hle := le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨k, hlead₁⟩
      rwa [maxCyclicOnesRun_cyclicShiftVec, ← ht₁_eq] at hle
  have hstep : cycleMaxOnesRun n C₂ = t₁ + 1 ∨
      (cycleMaxOnesRun n C₂ = t₁ ∧ base2Val P₁ < base2Val (preferredState n C₂)) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · left
      rw [ht₂_eq, ← maxCyclicOnesRun_cyclicShiftVec n e₂]
      change maxCyclicOnesRun u₂ = t₁ + 1
      refine le_antisymm ?_ ?_
      · obtain ⟨s₀, hlead⟩ := hasCyclicOnesRun_maxCyclicOnesRun u₂
        rcases eq_or_lt_of_le (Nat.zero_le (maxCyclicOnesRun u₂)) with hs0 | hs_pos
        · omega
        · have hlead' : HasLeadingOnes (maxCyclicOnesRun u₂)
              (cyclicShiftVec (s₀ % (n + 1)) u₂) := by rwa [cyclicShiftVec_mod]
          rcases hrun_pos_le (s₀ % (n + 1)) (maxCyclicOnesRun u₂)
            (Nat.mod_lt _ (Nat.succ_pos n)) hs_pos hlead' with ⟨_, hd_all⟩ | ⟨_, hle⟩
          · by_contra hgt
            obtain ⟨_, h1⟩ := hd_all (t₁ + 1) (by omega)
            have h0 : u₂ ⟨t₁ + 1, by omega⟩ = 0 :=
              (hu_mid (t₁ + 1) (by omega) (by omega)).1.trans (by simpa using he₁_rt)
            rw [h0] at h1; exact absurd h1 (by decide)
          · omega
      · refine le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨0, by omega, fun j hj ↦ ?_⟩
        rw [cyclicShiftVec_zero]
        rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
        · exact (congr_arg u₂ (Fin.ext hj0)).trans hu₂_zero
        · exact (hu_mid (j : ℕ) (by omega) (by omega)).1.trans
            (he₁_o ⟨(j : ℕ) - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
    · right
      have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have ht₂_val : cycleMaxOnesRun n C₂ = t₁ := by
        rw [ht₂_eq, ← maxCyclicOnesRun_cyclicShiftVec n e₂]
        change maxCyclicOnesRun u₂ = t₁
        refine le_antisymm ?_ ?_
        · obtain ⟨s₀, hlead⟩ := hasCyclicOnesRun_maxCyclicOnesRun u₂
          rcases eq_or_lt_of_le (Nat.zero_le (maxCyclicOnesRun u₂)) with hs0 | hs_pos
          · omega
          · have hlead' : HasLeadingOnes (maxCyclicOnesRun u₂)
                (cyclicShiftVec (s₀ % (n + 1)) u₂) := by rwa [cyclicShiftVec_mod]
            rcases hrun_pos_le (s₀ % (n + 1)) (maxCyclicOnesRun u₂)
              (Nat.mod_lt _ (Nat.succ_pos n)) hs_pos hlead' with ⟨_, hd_all⟩ | ⟨_, hle⟩
            · by_contra hgt
              obtain ⟨_, h1⟩ := hd_all 1 (by omega)
              have h0 : u₂ ⟨1, by omega⟩ = 0 :=
                (hu_mid 1 le_rfl (by omega)).1.trans (he₁_z ⟨0, Nat.succ_pos n⟩ hr1)
              rw [h0] at h1; exact absurd h1 (by decide)
            · exact hle
        · refine le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨r + 1, by omega, fun j hj ↦ ?_⟩
          rw [cyclicShiftVec_apply]
          have hmod : ((j : ℕ) + (r + 1)) % (n + 1) = r + 1 + (j : ℕ) := by
            rw [add_comm, Nat.mod_eq_of_lt (by omega)]
          have hidx : (⟨r + 1 + (j : ℕ) - 1, by omega⟩ : Fin (n + 1)) =
              ⟨r + (j : ℕ), by omega⟩ := Fin.ext (by dsimp only; omega)
          exact (congr_arg u₂ (Fin.ext hmod)).trans
            ((hu_mid (r + 1 + (j : ℕ)) (by omega) (by omega)).1.trans
              ((congr_arg e₁ hidx).trans
                (he₁_o ⟨r + (j : ℕ), by omega⟩ (by dsimp only; omega) (by dsimp only; omega))))
      refine ⟨ht₂_val, ?_⟩
      have hnrun₂ : ¬IsRunCycle n C₂ := by
        intro hrun₂
        have hmax_w := maxCyclicOnesRun_eq_hammingWeight_of_isCyclicRunVec (hrun₂ e₂ he₂_mem)
        have hw_same : hammingWeight e₂ = hammingWeight e₁ := by
          dsimp only [e₁, e₂]
          rw [← stateExtendedWeight_def, ← stateExtendedWeight_def,
            ← (csr_hasConstExtendedWeight hC₂).cycleExtendedWeight_eq hP₁'C₂,
            ← (csr_hasConstExtendedWeight hC₁).cycleExtendedWeight_eq hP₁C₁, hw_eq]
        obtain ⟨r₀, htle₀, hones₀⟩ := hasCyclicOnesRun_maxCyclicOnesRun e₁
        have hle_w := le_hammingWeight_of_hasLeadingOnes ⟨htle₀, hones₀⟩
        rw [hammingWeight_cyclicShiftVec, ← ht₁_eq] at hle_w
        rw [← ht₁_eq] at htle₀ hones₀
        have hne_w : t₁ ≠ hammingWeight e₁ := fun heq_tw ↦ he₁_nrun ⟨r₀, by
          have hlead₀ : HasLeadingOnes (hammingWeight (cyclicShiftVec r₀ e₁))
              (cyclicShiftVec r₀ e₁) := by
            rw [hammingWeight_cyclicShiftVec, ← heq_tw]; exact ⟨htle₀, hones₀⟩
          have hc := eq_canonicalWeightVec_of_hasLeadingOnes_hammingWeight hlead₀
          rwa [hammingWeight_cyclicShiftVec] at hc⟩
        omega
      let ecand := cyclicShiftVec 1 e₂
      have hecand_mem : ecand ∈ extendedReps (csrFeedback n) C₂ :=
        (mem_csr_extendedReps_iff_exists_cyclicShift hC₂ hP₁'C₂).mpr ⟨1, rfl⟩
      have hecand_at : ∀ (i : Fin (n + 1)) (hi : (i : ℕ) + 1 < n - 1),
          ecand i = e₁ ⟨(i : ℕ) + 1, by omega⟩ := fun i hi ↦ by
        dsimp only [ecand]; rw [cyclicShiftVec_apply]
        have hmod : ((i : ℕ) + 1) % (n + 1) = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
        exact (congr_arg e₂ (Fin.ext hmod)).trans (he₂_agree ⟨(i : ℕ) + 1, by omega⟩ hi)
      have hecand_can : IsCanonicalExtForm t₁ ecand := by
        refine ⟨r - 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun i hi ↦ (hecand_at i (by omega)).trans (he₁_z _ (by dsimp only; omega))
        · exact fun i hlo hhi ↦ (hecand_at i (by omega)).trans
            (he₁_o _ (by dsimp only; omega) (by dsimp only; omega))
        · rw [hecand_at _ (by dsimp only; omega)]
          exact (congr_arg e₁ (Fin.ext (show r - 1 + t₁ + 1 = r + t₁ by omega))).trans he₁_rt
        · dsimp only [ecand]; rw [cyclicShiftVec_apply]
          have hmod : (n - 1 + 1) % (n + 1) = n := by
            rw [show n - 1 + 1 = n by omega, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
          exact (congr_arg e₂ (Fin.ext hmod)).trans he₂_n0
        · dsimp only [ecand]; rw [cyclicShiftVec_apply]
          exact (congr_arg e₂ (Fin.ext (Nat.mod_self (n + 1)))).trans
            ((he₂_agree ⟨0, Nat.succ_pos n⟩ (by dsimp only; omega)).trans
              (he₁_z ⟨0, Nat.succ_pos n⟩ hr1))
      have hlt_cand : base2Val e₁ < base2Val ecand := by
        refine base2Val_lt_of_lt_at_first_diff ⟨r - 1, by omega⟩ (fun i hi ↦ ?_) ?_
        · have hi_lt : (i : ℕ) < r - 1 := hi
          rw [he₁_z i (by omega), hecand_at i (by omega), he₁_z _ (by dsimp only; omega)]
        · rw [he₁_z ⟨r - 1, by omega⟩ (by dsimp only; omega),
            hecand_at ⟨r - 1, by omega⟩ (by dsimp only; omega),
            show (⟨r - 1 + 1, _⟩ : Fin (n + 1)) = ⟨r, by omega⟩ from
              Fin.ext (show r - 1 + 1 = r by omega),
            he₁_o ⟨r, by omega⟩ le_rfl (by dsimp only; omega)]
          decide
      obtain ⟨_, hcan₂, hmax₂⟩ := extendedState_preferredState_of_not_isRunCycle hC₂ hnrun₂
      have hle_P₂ : base2Val ecand ≤
          base2Val (extendedState (csrFeedback n) (preferredState n C₂)) :=
        hmax₂ ecand hecand_mem (ht₂_val.symm ▸ hecand_can)
      obtain ⟨_, _, _, _, _, _, he₂Star_n0⟩ := hcan₂
      have hfP₂ : csrFeedback n (preferredState n C₂) = 0 :=
        (extendedState_last (csrFeedback n) (preferredState n C₂)).symm.trans he₂Star_n0
      have hb₁ : base2Val e₁ = 2 * base2Val P₁ := by
        dsimp only [e₁]; rw [extendedState_def, hfP₁, base2Val_snoc]; rfl
      have hb₂ : base2Val (extendedState (csrFeedback n) (preferredState n C₂)) =
          2 * base2Val (preferredState n C₂) := by
        rw [extendedState_def, hfP₂, base2Val_snoc]; rfl
      omega
  have hne : C₂ ≠ C₁ := by
    intro heq
    rcases hstep with h1 | ⟨_, hlt⟩
    · rw [heq] at h1; dsimp only [t₁] at h1; omega
    · rw [heq] at hlt; exact lt_irrefl _ hlt
  exact ⟨⟨hC₂, hBC₂, hP₁'C₂, hne⟩, hw_eq, hstep⟩

/-- Etzion–Lempel inter-weight step for $\mathrm{CSR}_n$: if `U ∈ C₁` (`1 ≤ n`, `1 ≤ k`) ends with
`1` and has even Hamming weight `2 * k`, then `C₁` has extended weight `2 * k + 1` and
`companionState U` lies on a distinct cycle `C₂` of extended weight `2 * k - 1`. -/
theorem csr_lemma3 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {C₁ : Cycle (Fin n → ZMod 2)} (hC₁ : C₁ ∈ fsrCycles (csrFeedback n))
    {U : Fin n → ZMod 2} (hU : U ∈ C₁)
    (hUlast : U ⟨n - 1, by omega⟩ = 1) (hUw : hammingWeight U = 2 * k) :
    hammingWeight U + 1 = cycleExtendedWeight (csrFeedback n) C₁ ∧
      cycleExtendedWeight (csrFeedback n) C₁ = 2 * k + 1 ∧
      let C₂ := Function.periodicOrbit (fsrNext (csrFeedback n)) (companionState U)
      C₂ ∈ fsrCycles (csrFeedback n) ∧ C₂ ≠ C₁ ∧
        cycleExtendedWeight (csrFeedback n) C₂ = 2 * k - 1 := by
  have hns := isNonsingular_csrFeedback hn
  have hpU : stateParity U = 0 :=
    (even_hammingWeight_iff_stateParity_eq_zero U).mp ⟨k, by omega⟩
  have hfU : csrFeedback n U = 1 := by
    rw [csrFeedback_apply, ← stateParity_def, hpU, zero_add]
  have hwC₁ : cycleExtendedWeight (csrFeedback n) C₁ = 2 * k + 1 := by
    rw [(csr_hasConstExtendedWeight hC₁).cycleExtendedWeight_eq hU, stateExtendedWeight_eq,
      hUw, hfU]; rfl
  let U' := companionState U
  have hwU' : hammingWeight U' = 2 * k - 1 := by
    have := hammingWeight_companionState_of_last_eq_one hn hUlast
    dsimp only [U']; omega
  have hpU' : stateParity U' = 1 := by
    dsimp only [U']; rw [stateParity_companionState hn U, hpU, zero_add]
  have hfU' : csrFeedback n U' = 0 := by
    rw [csrFeedback_apply, ← stateParity_def, hpU', zmod2_add_self]
  let C₂ := Function.periodicOrbit (fsrNext (csrFeedback n)) U'
  have hC₂ : C₂ ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles U'
  have hU'C₂ : U' ∈ C₂ := Function.self_mem_periodicOrbit (hns.mem_periodicPts U')
  have hwC₂ : cycleExtendedWeight (csrFeedback n) C₂ = 2 * k - 1 := by
    rw [(csr_hasConstExtendedWeight hC₂).cycleExtendedWeight_eq hU'C₂, stateExtendedWeight_eq,
      hwU', hfU']; rfl
  have hne : C₂ ≠ C₁ := fun heq ↦ by rw [heq, hwC₁] at hwC₂; omega
  exact ⟨by omega, hwC₁, hC₂, hne, hwC₂⟩

/-- Predecessor parity criterion in $\mathrm{CSR}_n$: if `U` (`1 ≤ n`) ends with `1` and has even
Hamming weight `2 * k`, then any predecessor `S` of `U` or `companionState U` under
`fsrNext (csrFeedback n)` satisfies `stateParity S = S ⟨0, hn⟩ + 1`. -/
theorem csr_lemma4 {n k : ℕ} (hn : 1 ≤ n) {U : Fin n → ZMod 2}
    (hUlast : U ⟨n - 1, by omega⟩ = 1) (hUw : hammingWeight U = 2 * k)
    {S : Fin n → ZMod 2}
    (hnext : fsrNext (csrFeedback n) S = U ∨ fsrNext (csrFeedback n) S = companionState U) :
    stateParity S = S ⟨0, hn⟩ + 1 := by
  have hpU : stateParity U = 0 :=
    (even_hammingWeight_iff_stateParity_eq_zero U).mp ⟨k, by omega⟩
  have hlast_next : fsrNext (csrFeedback n) S ⟨n - 1, by omega⟩ = stateParity S + 1 := by
    rw [fsrNext_apply, dite_eq_right (show ¬(n - 1 + 1 < n) by omega), csrFeedback_apply,
      ← stateParity_def]
  have hS0 := csrFeedback_fsrNext hn S
  rcases hnext with hSU | hSU'
  · rw [hSU, hUlast] at hlast_next
    rw [hSU, csrFeedback_apply, ← stateParity_def, hpU, zero_add] at hS0
    rw [← hS0]
    rcases zmod2_eq_zero_or_one (stateParity S) with h0 | h1
    · rw [h0]; decide
    · rw [h1] at hlast_next; exact absurd hlast_next (by decide)
  · have hU'last : companionState U ⟨n - 1, by omega⟩ = 0 := by
      rw [companionState_apply, ite_eq_left (by dsimp only; omega), hUlast, zmod2_add_self]
    rw [hSU', hU'last] at hlast_next
    rw [hSU', csrFeedback_apply, ← stateParity_def, stateParity_companionState hn U, hpU,
      zero_add, zmod2_add_self] at hS0
    rw [← hS0, zero_add]
    rcases zmod2_eq_zero_or_one (stateParity S) with h0 | h1
    · rw [h0] at hlast_next; exact absurd hlast_next (by decide)
    · exact h1

/-- Predecessor exclusion for preferred states of non-run-cycles: if `S` (`1 ≤ n`) satisfies
`stateParity S = S ⟨0, hn⟩ + 1`, then for every non-run-cycle `C` of $\mathrm{CSR}_n$, the
successor `fsrNext (csrFeedback n) S` is neither `preferredState n C` nor
`companionState (preferredState n C)`. -/
theorem csrNext_ne_preferredState_of_stateParity_eq_add_one {n : ℕ} (hn : 1 ≤ n)
    {S : Fin n → ZMod 2} (hp : stateParity S = S ⟨0, hn⟩ + 1)
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n))
    (hnrun : ¬IsRunCycle n C) :
    fsrNext (csrFeedback n) S ≠ preferredState n C ∧
      fsrNext (csrFeedback n) S ≠ companionState (preferredState n C) := by
  let P := preferredState n C
  obtain ⟨_, ⟨r, hrt3, _, _, _, he_n1, he_n0⟩, _⟩ :=
    extendedState_preferredState_of_not_isRunCycle hC hnrun
  have hPlast : P ⟨n - 1, by omega⟩ = 1 :=
    (extendedState_castSucc (csrFeedback n) P ⟨n - 1, by omega⟩).symm.trans he_n1
  have hfP : csrFeedback n P = 0 :=
    (extendedState_last (csrFeedback n) P).symm.trans he_n0
  let T := fsrNext (csrFeedback n) S
  have hTlast : T ⟨n - 1, by omega⟩ = S ⟨0, hn⟩ := by
    dsimp only [T]
    rw [fsrNext_apply, dite_eq_right (show ¬(n - 1 + 1 < n) by omega), csrFeedback_apply,
      ← stateParity_def, hp, add_assoc, zmod2_add_self, add_zero]
  have hfT : csrFeedback n T = S ⟨0, hn⟩ := csrFeedback_fsrNext hn S
  have hTrel : T ⟨n - 1, by omega⟩ = csrFeedback n T := hTlast.trans hfT.symm
  refine ⟨fun hTP ↦ ?_, fun hTP' ↦ ?_⟩
  · change T = P at hTP
    rw [hTP, hPlast, hfP] at hTrel
    exact absurd hTrel (by decide)
  · change T = companionState P at hTP'
    have hP'last : companionState P ⟨n - 1, by omega⟩ = 0 := by
      rw [companionState_apply, ite_eq_left (by dsimp only; omega), hPlast, zmod2_add_self]
    have hfP' : csrFeedback n (companionState P) = 1 := by
      have hpP : stateParity P = 1 := by
        have h := hfP; rw [csrFeedback_apply, ← stateParity_def] at h
        rcases zmod2_eq_zero_or_one (stateParity P) with h0 | h1
        · rw [h0] at h; exact absurd h (by decide)
        · exact h1
      rw [csrFeedback_apply, ← stateParity_def, stateParity_companionState hn P, hpP,
        zmod2_add_self, zero_add]
    rw [hTP', hP'last, hfP'] at hTrel
    exact absurd hTrel (by decide)

/-- Counterexample to the literal non-shifted statement $S_i \notin \{P(C), P(C)'\}$ on a
non-run-cycle ($n = 5$): `S₅ = (0, 1, 1, 0, 1)` lies on a non-run-cycle `C₅` of $\mathrm{CSR}_5$,
satisfies `stateParity S₅ = S₅ 0 + 1`, and equals `preferredState 5 C₅`. -/
theorem errata_lemma5_literal_nonRunCycle :
    let S₅ : Fin 5 → ZMod 2 := ![0, 1, 1, 0, 1]
    let C₅ := Function.periodicOrbit (fsrNext (csrFeedback 5)) S₅
    C₅ ∈ fsrCycles (csrFeedback 5) ∧
      ¬IsRunCycle 5 C₅ ∧
      S₅ ∈ C₅ ∧
      stateParity S₅ = S₅ 0 + 1 ∧
      S₅ = preferredState 5 C₅ := by
  intro S₅ C₅
  have hns := isNonsingular_csrFeedback (by omega : 1 ≤ 5)
  have hC₅ : C₅ ∈ fsrCycles (csrFeedback 5) := hns.periodicOrbit_mem_fsrCycles S₅
  have hS₅ : S₅ ∈ C₅ := Function.self_mem_periodicOrbit (hns.mem_periodicPts S₅)
  have hnrun : ¬IsRunCycle 5 C₅ := by
    intro hrun
    have he : extendedState (csrFeedback 5) S₅ ∈ extendedReps (csrFeedback 5) C₅ :=
      mem_extendedReps_iff.mpr ⟨S₅, hS₅, rfl⟩
    have hcyc : IsCyclicRunVec (extendedState (csrFeedback 5) S₅) := hrun _ he
    revert hcyc; change ¬IsCyclicRunVec (extendedState (csrFeedback 5) ![0, 1, 1, 0, 1])
    decide
  have hp : stateParity S₅ = S₅ 0 + 1 := by dsimp only [S₅]; decide
  have hpref : S₅ = preferredState 5 C₅ := by
    rw [preferredState_eq_preferredStateFromExtVec hC₅ hS₅]
    dsimp only [S₅]; decide
  exact ⟨hC₅, hnrun, hS₅, hp, hpref⟩

/-- Sharpness of `¬IsRunCycle n C` in `csrNext_ne_preferredState_of_stateParity_eq_add_one`
($n = 3$): `S₃ = (0, 1, 0)` lies on the run-cycle `C₃` of extended weight `1` in $\mathrm{CSR}_3$,
satisfies `stateParity S₃ = S₃ 0 + 1`, and has `fsrNext (csrFeedback 3) S₃ = preferredState 3 C₃`.
-/
theorem errata_lemma5_predecessor_runCycle :
    let S₃ : Fin 3 → ZMod 2 := ![0, 1, 0]
    let C₃ := Function.periodicOrbit (fsrNext (csrFeedback 3)) S₃
    C₃ ∈ fsrCycles (csrFeedback 3) ∧
      IsRunCycle 3 C₃ ∧
      S₃ ∈ C₃ ∧
      stateParity S₃ = S₃ 0 + 1 ∧
      fsrNext (csrFeedback 3) S₃ = preferredState 3 C₃ := by
  intro S₃ C₃
  have hns := isNonsingular_csrFeedback (by omega : 1 ≤ 3)
  have hC₃ : C₃ ∈ fsrCycles (csrFeedback 3) := hns.periodicOrbit_mem_fsrCycles S₃
  have hS₃ : S₃ ∈ C₃ := Function.self_mem_periodicOrbit (hns.mem_periodicPts S₃)
  have hrun : IsRunCycle 3 C₃ := by
    rw [isRunCycle_iff_exists hC₃]
    refine ⟨extendedState (csrFeedback 3) S₃, mem_extendedReps_iff.mpr ⟨S₃, hS₃, rfl⟩, ?_⟩
    change IsCyclicRunVec (extendedState (csrFeedback 3) ![0, 1, 0])
    decide
  have hp : stateParity S₃ = S₃ 0 + 1 := by dsimp only [S₃]; decide
  have hpref : fsrNext (csrFeedback 3) S₃ = preferredState 3 C₃ := by
    rw [preferredState_eq_preferredStateFromExtVec hC₃ hS₃]
    dsimp only [S₃]; decide
  exact ⟨hC₃, hrun, hS₃, hp, hpref⟩

/-! ### 3. Intra-Weight Cycle-Joining of $\mathrm{CSR}_n$ into Main Cycles $MC_k$ -/

private lemma nonRun_preferredState_props {n : ℕ} {C : Cycle (Fin n → ZMod 2)}
    (hC : C ∈ fsrCycles (csrFeedback n)) (hnrun : ¬IsRunCycle n C) :
    ∃ hn : 1 ≤ n,
      preferredState n C ∈ C ∧
      preferredState n C ⟨n - 1, by omega⟩ = 1 ∧
      companionState (preferredState n C) ⟨n - 1, by omega⟩ = 0 ∧
      csrFeedback n (preferredState n C) = 0 := by
  obtain ⟨hmem, ⟨r, hrt3, _, _, _, he_n1, he_n0⟩, _⟩ :=
    extendedState_preferredState_of_not_isRunCycle hC hnrun
  have hn : 1 ≤ n := by omega
  have hlast : preferredState n C ⟨n - 1, by omega⟩ = 1 :=
    (extendedState_castSucc (csrFeedback n) (preferredState n C) ⟨n - 1, by omega⟩).symm.trans
      he_n1
  have hcomp_last : companionState (preferredState n C) ⟨n - 1, by omega⟩ = 0 := by
    rw [companionState_apply, ite_eq_left (by dsimp only; omega), hlast, zmod2_add_self]
  have hf0 : csrFeedback n (preferredState n C) = 0 :=
    (extendedState_last (csrFeedback n) (preferredState n C)).symm.trans he_n0
  exact ⟨hn, hmem, hlast, hcomp_last, hf0⟩

/-- Distinct non-run-cycles of $\mathrm{CSR}_n$ have disjoint preferred-companion pairs
`{preferredState n C, companionState (preferredState n C)}`. -/
theorem eq_of_nonRun_preferred_or_companion_overlap {n : ℕ}
    {C₁ C₂ : Cycle (Fin n → ZMod 2)}
    (hC₁ : C₁ ∈ fsrCycles (csrFeedback n)) (hnrun₁ : ¬IsRunCycle n C₁)
    (hC₂ : C₂ ∈ fsrCycles (csrFeedback n)) (hnrun₂ : ¬IsRunCycle n C₂)
    {T : Fin n → ZMod 2}
    (h₁ : T = preferredState n C₁ ∨ T = companionState (preferredState n C₁))
    (h₂ : T = preferredState n C₂ ∨ T = companionState (preferredState n C₂)) :
    C₁ = C₂ := by
  obtain ⟨hn, hmem₁, hlast₁, hclast₁, _⟩ := nonRun_preferredState_props hC₁ hnrun₁
  obtain ⟨_, hmem₂, hlast₂, hclast₂, _⟩ := nonRun_preferredState_props hC₂ hnrun₂
  have hPeq : preferredState n C₁ = preferredState n C₂ := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with h2 | h2
    · exact h2
    · have hbit := congr_fun h2 ⟨n - 1, by omega⟩
      rw [hlast₁, hclast₂] at hbit
      exact absurd hbit (by decide)
    · have hbit := congr_fun h2 ⟨n - 1, by omega⟩
      rw [hclast₁, hlast₂] at hbit
      exact absurd hbit (by decide)
    · have := congr_arg companionState h2
      simpa using this
  have hOrb₁ := (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC₁ hmem₁).2.1
  have hOrb₂ := (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC₂ hmem₂).2.1
  rw [← hOrb₁, ← hOrb₂, hPeq]

/-- Predicate asserting that `T` is `preferredState n C` or `companionState (preferredState n C)`
for some non-run-cycle `C ∈ fsrCycles (csrFeedback n)`. -/
def IsNonRunPreferredOrCompanion (n : ℕ) (T : Fin n → ZMod 2) : Prop :=
  ∃ C ∈ fsrCycles (csrFeedback n), ¬IsRunCycle n C ∧
    (T = preferredState n C ∨ T = companionState (preferredState n C))

theorem isNonRunPreferredOrCompanion_def (n : ℕ) (T : Fin n → ZMod 2) :
    IsNonRunPreferredOrCompanion n T ↔
      ∃ C ∈ fsrCycles (csrFeedback n), ¬IsRunCycle n C ∧
        (T = preferredState n C ∨ T = companionState (preferredState n C)) := Iff.rfl

@[simp, grind =] theorem isNonRunPreferredOrCompanion_companionState (n : ℕ)
    (T : Fin n → ZMod 2) :
    IsNonRunPreferredOrCompanion n (companionState T) ↔ IsNonRunPreferredOrCompanion n T := by
  refine ⟨fun ⟨C, hC, hnrun, h⟩ ↦ ⟨C, hC, hnrun, ?_⟩,
    fun ⟨C, hC, hnrun, h⟩ ↦ ⟨C, hC, hnrun, ?_⟩⟩
  · rcases h with h1 | h2
    · exact Or.inr (by simpa using congr_arg companionState h1)
    · exact Or.inl (by simpa using congr_arg companionState h2)
  · rcases h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (companionState_companionState _)

/-- Computable state-local characterization of when `fsrNext (csrFeedback n) S` (`1 ≤ n`) is the
preferred state or companion of a non-run-cycle of $\mathrm{CSR}_n$: putting
`T₁ := fsrNext (fun _ ↦ 1) S = (S_1, …, S_{n-1}, 1)`, this holds if and only if
`stateParity S = S ⟨0, hn⟩`, `Fin.snoc T₁ 0` is not a cyclic run vector, and
`preferredStateFromExtVec (Fin.snoc T₁ 0) = T₁`. -/
theorem isNonRunPreferredOrCompanion_fsrNext_iff {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    let T₁ : Fin n → ZMod 2 := fsrNext (fun _ ↦ 1) S
    IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S) ↔
      stateParity S = S ⟨0, hn⟩ ∧
        ¬IsCyclicRunVec (Fin.snoc T₁ 0) ∧
        preferredStateFromExtVec (Fin.snoc T₁ 0) = T₁ := by
  intro T₁
  let T := fsrNext (csrFeedback n) S
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hT₁_last : T₁ iLast = 1 := by
    simp [T₁, iLast, show ¬(n - 1 + 1 < n) by omega]
  have hagree : ∀ i : Fin n, (i : ℕ) + 1 < n → T i = T₁ i := fun i hi ↦ by
    simp [T, T₁, hi]
  have hT_cases : (T iLast = 1 → T = T₁) ∧ (T iLast = 0 → companionState T = T₁) := by
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · ext i
      by_cases hi : (i : ℕ) + 1 < n
      · exact hagree i hi
      · have heq : i = iLast := Fin.ext (by have := i.isLt; dsimp only [iLast]; omega)
        rw [heq, h1, hT₁_last]
    · ext i
      by_cases hi : (i : ℕ) + 1 < n
      · rw [companionState_apply, ite_eq_right (by omega)]; exact hagree i hi
      · have heq : i = iLast := Fin.ext (by have := i.isLt; dsimp only [iLast]; omega)
        rw [heq, companionState_apply, ite_eq_left (by dsimp only [iLast]; omega), h0, zero_add,
          hT₁_last]
  refine ⟨fun ⟨C, hC, hnrun, hTP⟩ ↦ ?_, fun ⟨hp, hnrun_vec, hpref_vec⟩ ↦ ?_⟩
  · have hp_ne : stateParity S ≠ S ⟨0, hn⟩ + 1 := fun hp1 ↦ by
      have hne := csrNext_ne_preferredState_of_stateParity_eq_add_one hn hp1 hC hnrun
      rcases hTP with h1 | h2
      · exact hne.1 h1
      · exact hne.2 h2
    have hp : stateParity S = S ⟨0, hn⟩ := (zmod2_ne_add_one_iff_eq _ _).mp hp_ne
    obtain ⟨_, hPC, hPlast, hP'last, hfP⟩ := nonRun_preferredState_props hC hnrun
    have hT₁_eq_P : T₁ = preferredState n C := by
      rcases hTP with h1 | h2
      · exact (hT_cases.1 ((congr_fun h1 iLast).trans hPlast)).symm.trans h1
      · have hcomp := hT_cases.2 ((congr_fun h2 iLast).trans hP'last)
        dsimp only [T] at hcomp
        rw [← hcomp, h2, companionState_companionState]
    have hsnoc : Fin.snoc T₁ 0 = extendedState (csrFeedback n) (preferredState n C) := by
      rw [hT₁_eq_P, extendedState_def, hfP]
    have he_mem : extendedState (csrFeedback n) (preferredState n C) ∈
        extendedReps (csrFeedback n) C :=
      mem_extendedReps_iff.mpr ⟨preferredState n C, hPC, rfl⟩
    have hnrun_e : ¬IsCyclicRunVec (Fin.snoc T₁ 0) := by
      rw [hsnoc]; exact fun hr ↦ hnrun ((isRunCycle_iff_exists hC).mpr ⟨_, he_mem, hr⟩)
    have hpref_e : preferredStateFromExtVec (Fin.snoc T₁ 0) = T₁ := by
      rw [hsnoc, ← preferredState_eq_preferredStateFromExtVec hC hPC, hT₁_eq_P]
    exact ⟨hp, hnrun_e, hpref_e⟩
  · have hpT₁ : stateParity T₁ = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hpS : stateParity S = S 0 + ∑ j : Fin m, S j.succ := Fin.sum_univ_succ S
      have hsumT₁ : stateParity T₁ = (∑ j : Fin m, T₁ j.castSucc) + T₁ (Fin.last m) :=
        Fin.sum_univ_castSucc T₁
      have hmid : (∑ j : Fin m, T₁ j.castSucc) = ∑ j : Fin m, S j.succ :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp [T₁, Fin.val_castSucc, show (j : ℕ) + 1 < m + 1 by omega]; rfl
      have hlast1 : T₁ (Fin.last m) = 1 := hT₁_last
      have hp0 : S 0 = stateParity S := hp.symm
      rw [hsumT₁, hmid, hlast1]
      have htail0 : (∑ j : Fin m, S j.succ) = 0 := by
        have h := hpS; rw [hp0] at h
        have hcancel : ∀ a b : ZMod 2, a = a + b → b = 0 := by decide
        exact hcancel (stateParity S) _ h
      rw [htail0, zero_add]
    have hfT₁ : csrFeedback n T₁ = 0 := by
      rw [csrFeedback_apply, ← stateParity_def, hpT₁, zmod2_add_self]
    have hsnoc : Fin.snoc T₁ 0 = extendedState (csrFeedback n) T₁ := by
      rw [extendedState_def, hfT₁]
    have hns := isNonsingular_csrFeedback hn
    let C := Function.periodicOrbit (fsrNext (csrFeedback n)) T₁
    have hC : C ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles T₁
    have hT₁C : T₁ ∈ C := Function.self_mem_periodicOrbit (hns.mem_periodicPts T₁)
    have hnrun : ¬IsRunCycle n C := fun hrun ↦ hnrun_vec <| by
      rw [hsnoc]
      exact hrun _ (mem_extendedReps_iff.mpr ⟨T₁, hT₁C, rfl⟩)
    have hPC : preferredState n C = T₁ := by
      rw [preferredState_eq_preferredStateFromExtVec hC hT₁C, ← hsnoc, hpref_vec]
    refine ⟨C, hC, hnrun, ?_⟩
    rcases zmod2_eq_zero_or_one (T iLast) with h0 | h1
    · right
      have hc := hT_cases.2 h0; dsimp only [T] at hc
      rw [hPC, ← hc, companionState_companionState]
    · left
      have hc := hT_cases.1 h1; dsimp only [T] at hc
      rw [hPC, hc]

/-- Intra-weight swap operator on `Fin n → ZMod 2` transposing `(preferredState n C,
companionState (preferredState n C))` simultaneously across all non-run-cycles `C` of
$\mathrm{CSR}_n$. -/
noncomputable def csrIntraSwap (n : ℕ) (T : Fin n → ZMod 2) : Fin n → ZMod 2 := by
  classical
  exact if IsNonRunPreferredOrCompanion n T then companionState T else T

theorem csrIntraSwap_def (n : ℕ) (T : Fin n → ZMod 2) :
    csrIntraSwap n T =
      have _ := Classical.propDecidable (IsNonRunPreferredOrCompanion n T)
      if IsNonRunPreferredOrCompanion n T then companionState T else T := rfl

/-- Evaluation of `csrIntraSwap n` when `IsNonRunPreferredOrCompanion n T` holds. -/
theorem csrIntraSwap_of_isNonRunPreferredOrCompanion {n : ℕ} {T : Fin n → ZMod 2}
    (h : IsNonRunPreferredOrCompanion n T) : csrIntraSwap n T = companionState T := by
  classical simp [csrIntraSwap, h]

/-- Evaluation of `csrIntraSwap n` when `¬IsNonRunPreferredOrCompanion n T` holds. -/
theorem csrIntraSwap_of_not_isNonRunPreferredOrCompanion {n : ℕ} {T : Fin n → ZMod 2}
    (h : ¬IsNonRunPreferredOrCompanion n T) : csrIntraSwap n T = T := by
  classical simp [csrIntraSwap, h]

@[simp, grind =] theorem csrIntraSwap_csrIntraSwap (n : ℕ) (T : Fin n → ZMod 2) :
    csrIntraSwap n (csrIntraSwap n T) = T := by
  by_cases h : IsNonRunPreferredOrCompanion n T
  · rw [csrIntraSwap_of_isNonRunPreferredOrCompanion h,
      csrIntraSwap_of_isNonRunPreferredOrCompanion
        ((isNonRunPreferredOrCompanion_companionState n T).mpr h),
      companionState_companionState]
  · rw [csrIntraSwap_of_not_isNonRunPreferredOrCompanion h,
      csrIntraSwap_of_not_isNonRunPreferredOrCompanion h]

/-- Etzion–Lempel intra-weight transition map on `Fin n → ZMod 2`, obtained by applying
`csrIntraSwap n` after `fsrNext (csrFeedback n)`. -/
noncomputable def csrIntraNext (n : ℕ) (S : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  csrIntraSwap n (fsrNext (csrFeedback n) S)

theorem csrIntraNext_def (n : ℕ) (S : Fin n → ZMod 2) :
    csrIntraNext n S = csrIntraSwap n (fsrNext (csrFeedback n) S) := rfl

/-- Pointwise formula for `csrIntraNext n S`: it equals `companionState (fsrNext (csrFeedback n) S)`
when `IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S)` holds, and
`fsrNext (csrFeedback n) S` otherwise. -/
theorem csrIntraNext_eq_ite (n : ℕ) (S : Fin n → ZMod 2)
    [Decidable (IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S))] :
    csrIntraNext n S =
      if IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S) then
        companionState (fsrNext (csrFeedback n) S)
      else
        fsrNext (csrFeedback n) S := by
  by_cases h : IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S)
  · rw [ite_eq_left h, csrIntraNext_def, csrIntraSwap_of_isNonRunPreferredOrCompanion h]
  · rw [ite_eq_right h, csrIntraNext_def, csrIntraSwap_of_not_isNonRunPreferredOrCompanion h]

/-- Shift compatibility of `csrIntraNext n`: for `(i : ℕ) + 1 < n`, coordinate `i` of
`csrIntraNext n S` equals `S ⟨(i : ℕ) + 1, hi⟩`. -/
@[simp, grind =] theorem csrIntraNext_apply_of_lt {n : ℕ} (S : Fin n → ZMod 2) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    csrIntraNext n S i = S ⟨(i : ℕ) + 1, hi⟩ := by
  by_cases h : IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S)
  · rw [csrIntraNext_def, csrIntraSwap_of_isNonRunPreferredOrCompanion h, companionState_apply,
      ite_eq_right (by omega), fsrNext_apply, dite_eq_left hi]
  · rw [csrIntraNext_def, csrIntraSwap_of_not_isNonRunPreferredOrCompanion h, fsrNext_apply,
      dite_eq_left hi]

/-- Lexicographic integer rank `cycleMaxOnesRun n C * 2 ^ n + base2Val (preferredState n C)`
ordering $\mathrm{CSR}_n$ cycles by longest cyclic run of ones and then by preferred-state base-$2$
value. -/
noncomputable def csrCycleRank (n : ℕ) (C : Cycle (Fin n → ZMod 2)) : ℕ :=
  cycleMaxOnesRun n C * 2 ^ n + base2Val (preferredState n C)

theorem csrCycleRank_def (n : ℕ) (C : Cycle (Fin n → ZMod 2)) :
    csrCycleRank n C = cycleMaxOnesRun n C * 2 ^ n + base2Val (preferredState n C) := rfl

/-- `csrCycleRank n` is injective on `fsrCycles (csrFeedback n)`. -/
theorem csrCycleRank_injective_on_fsrCycles {n : ℕ} {C₁ C₂ : Cycle (Fin n → ZMod 2)}
    (hC₁ : C₁ ∈ fsrCycles (csrFeedback n)) (hC₂ : C₂ ∈ fsrCycles (csrFeedback n))
    (hrank : csrCycleRank n C₁ = csrCycleRank n C₂) : C₁ = C₂ := by
  have hb₁ : base2Val (preferredState n C₁) < 2 ^ n := base2Val_lt_two_pow _
  have hb₂ : base2Val (preferredState n C₂) < 2 ^ n := base2Val_lt_two_pow _
  have hmod : base2Val (preferredState n C₁) = base2Val (preferredState n C₂) := by
    have h := congr_arg (· % 2 ^ n) hrank
    simpa [csrCycleRank_def, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb₁,
      Nat.mod_eq_of_lt hb₂] using h
  have hP : preferredState n C₁ = preferredState n C₂ := base2Val_injective hmod
  have hm₁ := preferredState_mem hC₁
  have hm₂ := preferredState_mem hC₂
  rw [← (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC₁ hm₁).2.1,
    ← (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC₂ hm₂).2.1, hP]

/-- Every cycle in `fsrCycles (csrFeedback n)` satisfies `csrCycleRank n C < (n + 2) * 2 ^ n`. -/
theorem csrCycleRank_lt {n : ℕ} {C : Cycle (Fin n → ZMod 2)}
    (hC : C ∈ fsrCycles (csrFeedback n)) :
    csrCycleRank n C < (n + 2) * 2 ^ n := by
  have ht : cycleMaxOnesRun n C ≤ n + 1 :=
    Finset.sup_le fun e _ ↦ maxCyclicOnesRun_le e
  have hb : base2Val (preferredState n C) < 2 ^ n := base2Val_lt_two_pow _
  have hmul : cycleMaxOnesRun n C * 2 ^ n ≤ (n + 1) * 2 ^ n :=
    Nat.mul_le_mul_right (2 ^ n) ht
  have hexp : (n + 2) * 2 ^ n = (n + 1) * 2 ^ n + 2 ^ n := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.add_one_mul]
  rw [csrCycleRank_def, hexp]
  have _ := hC
  omega

/-- Strict rank increase along Etzion–Lempel's intra-weight companion step: for any non-run-cycle
`C₁ ∈ fsrCycles (csrFeedback n)`, the cycle `C₂` of `companionState (preferredState n C₁)` satisfies
`csrCycleRank n C₁ < csrCycleRank n C₂`. -/
theorem csrCycleRank_lt_of_not_isRunCycle {n : ℕ} {C₁ : Cycle (Fin n → ZMod 2)}
    (hC₁ : C₁ ∈ fsrCycles (csrFeedback n)) (hnrun₁ : ¬IsRunCycle n C₁) :
    csrCycleRank n C₁ <
      csrCycleRank n (Function.periodicOrbit (fsrNext (csrFeedback n))
        (companionState (preferredState n C₁))) := by
  obtain ⟨_, _, hstep⟩ := csr_lemma2 hC₁ hnrun₁
  have hb₁ : base2Val (preferredState n C₁) < 2 ^ n := base2Val_lt_two_pow _
  rw [csrCycleRank_def, csrCycleRank_def]
  rcases hstep with ht | ⟨ht, hlt⟩
  · rw [ht, Nat.add_one_mul]
    omega
  · rw [ht]
    omega

private noncomputable def csrUpperNonRun (n M : ℕ) : Finset (Cycle (Fin n → ZMod 2)) := by
  classical
  exact (fsrCycles (csrFeedback n)).filter fun C ↦ ¬IsRunCycle n C ∧ M ≤ csrCycleRank n C

private noncomputable def csrIntraNextFrom (n M : ℕ) (S : Fin n → ZMod 2) : Fin n → ZMod 2 := by
  classical
  exact if ∃ C ∈ csrUpperNonRun n M,
      fsrNext (csrFeedback n) S = preferredState n C ∨
        fsrNext (csrFeedback n) S = companionState (preferredState n C)
    then companionState (fsrNext (csrFeedback n) S)
    else fsrNext (csrFeedback n) S

private lemma csrIntraNextFrom_top (n : ℕ) :
    csrIntraNextFrom n ((n + 2) * 2 ^ n) = fsrNext (csrFeedback n) := by
  classical
  funext S
  dsimp only [csrIntraNextFrom]
  rw [ite_eq_right]
  rintro ⟨C, hC, _⟩
  simp only [csrUpperNonRun, Finset.mem_filter] at hC
  exact not_lt_of_ge hC.2.2 (csrCycleRank_lt hC.1)

private lemma csrIntraNextFrom_zero (n : ℕ) :
    csrIntraNextFrom n 0 = csrIntraNext n := by
  classical
  funext S
  have hiff : (∃ C ∈ csrUpperNonRun n 0,
      fsrNext (csrFeedback n) S = preferredState n C ∨
        fsrNext (csrFeedback n) S = companionState (preferredState n C)) ↔
      IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S) := by
    simp [csrUpperNonRun, IsNonRunPreferredOrCompanion, and_assoc]
  dsimp only [csrIntraNextFrom]
  rw [csrIntraNext_eq_ite]
  by_cases h : IsNonRunPreferredOrCompanion n (fsrNext (csrFeedback n) S)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma csrIntraNextFrom_step_of_none {n M : ℕ}
    (hnone : ∀ C ∈ fsrCycles (csrFeedback n), ¬IsRunCycle n C → csrCycleRank n C ≠ M) :
    csrIntraNextFrom n M = csrIntraNextFrom n (M + 1) := by
  classical
  have hset : csrUpperNonRun n M = csrUpperNonRun n (M + 1) := by
    ext C
    simp only [csrUpperNonRun, Finset.mem_filter]
    refine and_congr_right fun hC ↦ and_congr_right fun hnrun ↦ ?_
    have hne := hnone C hC hnrun
    omega
  funext S
  simp only [csrIntraNextFrom, hset]

private lemma csrIntraNextFrom_step_of_eq {n M : ℕ} {C₀ : Cycle (Fin n → ZMod 2)}
    (hC₀ : C₀ ∈ fsrCycles (csrFeedback n)) (hnrun₀ : ¬IsRunCycle n C₀)
    (hrank₀ : csrCycleRank n C₀ = M) :
    csrIntraNextFrom n M = fun S ↦
      Equiv.swap (preferredState n C₀) (companionState (preferredState n C₀))
        (csrIntraNextFrom n (M + 1) S) := by
  classical
  obtain ⟨hn, _, _, _, _⟩ := nonRun_preferredState_props hC₀ hnrun₀
  let P₀ := preferredState n C₀
  let P₀' := companionState P₀
  have hset : csrUpperNonRun n M = insert C₀ (csrUpperNonRun n (M + 1)) := by
    ext C
    simp only [csrUpperNonRun, Finset.mem_insert, Finset.mem_filter]
    refine ⟨fun ⟨hC, hnr, hle⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl (csrCycleRank_injective_on_fsrCycles hC hC₀ (heq.symm.trans hrank₀.symm))
      · exact Or.inr ⟨hC, hnr, hlt⟩
    · rcases h with rfl | ⟨hC, hnr, hlt⟩
      · exact ⟨hC₀, hnrun₀, by omega⟩
      · exact ⟨hC, hnr, by omega⟩
  funext S
  dsimp only [csrIntraNextFrom]
  rw [hset]
  let T := fsrNext (csrFeedback n) S
  by_cases hT₀ : T = P₀ ∨ T = P₀'
  · have hex : ∃ C ∈ insert C₀ (csrUpperNonRun n (M + 1)),
        fsrNext (csrFeedback n) S = preferredState n C ∨
          fsrNext (csrFeedback n) S = companionState (preferredState n C) :=
      ⟨C₀, Finset.mem_insert_self _ _, hT₀⟩
    have hnot : ¬∃ C ∈ csrUpperNonRun n (M + 1),
        fsrNext (csrFeedback n) S = preferredState n C ∨
          fsrNext (csrFeedback n) S = companionState (preferredState n C) := by
      rintro ⟨C, hC, hTC⟩
      simp only [csrUpperNonRun, Finset.mem_filter] at hC
      have heq : C₀ = C := eq_of_nonRun_preferred_or_companion_overlap
        hC₀ hnrun₀ hC.1 hC.2.1 hT₀ hTC
      rw [← heq, hrank₀] at hC
      omega
    rw [ite_eq_left hex, ite_eq_right hnot]
    rcases hT₀ with h1 | h2
    · change companionState T = Equiv.swap P₀ P₀' T; rw [h1, Equiv.swap_apply_left]
    · change companionState T = Equiv.swap P₀ P₀' T
      rw [h2, Equiv.swap_apply_right]; exact companionState_companionState P₀
  · push Not at hT₀
    by_cases hex' : ∃ C ∈ csrUpperNonRun n (M + 1),
        fsrNext (csrFeedback n) S = preferredState n C ∨
          fsrNext (csrFeedback n) S = companionState (preferredState n C)
    · obtain ⟨C, hC, hTC⟩ := hex'
      have hex : ∃ C ∈ insert C₀ (csrUpperNonRun n (M + 1)),
          fsrNext (csrFeedback n) S = preferredState n C ∨
            fsrNext (csrFeedback n) S = companionState (preferredState n C) :=
        ⟨C, Finset.mem_insert_of_mem hC, hTC⟩
      rw [ite_eq_left hex, ite_eq_left ⟨C, hC, hTC⟩]
      have hc1 : companionState T ≠ P₀ := fun h ↦
        hT₀.2 (by simpa using congr_arg companionState h)
      have hc2 : companionState T ≠ P₀' := fun h ↦
        hT₀.1 (by simpa [P₀'] using congr_arg companionState h)
      exact (Equiv.swap_apply_of_ne_of_ne hc1 hc2).symm
    · have hnot : ¬∃ C ∈ insert C₀ (csrUpperNonRun n (M + 1)),
          fsrNext (csrFeedback n) S = preferredState n C ∨
            fsrNext (csrFeedback n) S = companionState (preferredState n C) := by
        rintro ⟨C, hC, hTC⟩
        rcases Finset.mem_insert.mp hC with rfl | hCm
        · rcases hTC with h1 | h2
          · exact hT₀.1 h1
          · exact hT₀.2 h2
        · exact hex' ⟨C, hCm, hTC⟩
      rw [ite_eq_right hnot, ite_eq_right hex']
      exact (Equiv.swap_apply_of_ne_of_ne hT₀.1 hT₀.2).symm

private def csrIntraInv (n M : ℕ) : Prop :=
  Function.Bijective (csrIntraNextFrom n M) ∧
    (∀ C ∈ fsrCycles (csrFeedback n), ¬IsRunCycle n C → csrCycleRank n C < M →
      ∀ S ∈ C, Function.periodicOrbit (csrIntraNextFrom n M) S = C) ∧
    (∀ k ≤ n / 2, ∀ S : Fin n → ZMod 2,
      S ∈ Function.periodicOrbit (csrIntraNextFrom n M) (canonicalWeightVec n (2 * k + 1)) ↔
        stateExtendedWeight (csrFeedback n) S = 2 * k + 1 ∧
          (IsRunCycle n (Function.periodicOrbit (fsrNext (csrFeedback n)) S) ∨
            M ≤ csrCycleRank n (Function.periodicOrbit (fsrNext (csrFeedback n)) S)))

private lemma csrIntraInv_top (n : ℕ) : csrIntraInv n ((n + 2) * 2 ^ n) := by
  have hns := isNonsingular_csrFeedback_all n
  let B := (n + 2) * 2 ^ n
  unfold csrIntraInv
  rw [csrIntraNextFrom_top n]
  refine ⟨hns, fun C hC _ _ S hS ↦ (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS).2.1,
    fun k hk S ↦ ?_⟩
  let R := canonicalWeightVec n (2 * k + 1)
  let C_run := Function.periodicOrbit (fsrNext (csrFeedback n)) R
  have hC_run : C_run ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles R
  have hR_mem : R ∈ C_run := Function.self_mem_periodicOrbit (hns.mem_periodicPts R)
  have hrun_R : IsRunCycle n C_run := (isRunCycle_iff_exists hC_run).mpr
    ⟨_, mem_extendedReps_iff.mpr ⟨R, hR_mem, rfl⟩,
      extendedState_csr_canonicalWeightVec_odd hk ▸
        isCyclicRunVec_canonicalWeightVec (n + 1) (2 * k + 1)⟩
  have hw_R : cycleExtendedWeight (csrFeedback n) C_run = 2 * k + 1 := by
    rw [(csr_hasConstExtendedWeight hC_run).cycleExtendedWeight_eq hR_mem,
      stateExtendedWeight_def, extendedState_csr_canonicalWeightVec_odd hk,
      hammingWeight_canonicalWeightVec_of_le (by omega)]
  obtain ⟨_, _, huniq⟩ := existsUnique_csrRunCycle (n := n) hk
  let CS := Function.periodicOrbit (fsrNext (csrFeedback n)) S
  have hCS : CS ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles S
  have hSCS : S ∈ CS := Function.self_mem_periodicOrbit (hns.mem_periodicPts S)
  change S ∈ C_run ↔ stateExtendedWeight (csrFeedback n) S = 2 * k + 1 ∧
    (IsRunCycle n CS ∨ B ≤ csrCycleRank n CS)
  refine ⟨fun hSR ↦ ?_, fun ⟨hwS, hrun_or⟩ ↦ ?_⟩
  · have hCSR : CS = C_run := (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC_run hSR).2.1
    refine ⟨?_, Or.inl (by rw [hCSR]; exact hrun_R)⟩
    rw [← (csr_hasConstExtendedWeight hC_run).cycleExtendedWeight_eq hSR, hw_R]
  · have hrunS : IsRunCycle n CS := hrun_or.resolve_right (not_le_of_gt (csrCycleRank_lt hCS))
    have hwCS : cycleExtendedWeight (csrFeedback n) CS = 2 * k + 1 := by
      rw [(csr_hasConstExtendedWeight hCS).cycleExtendedWeight_eq hSCS, hwS]
    have hCSR : CS = C_run :=
      (huniq CS ⟨hCS, hrunS, hwCS⟩).trans (huniq C_run ⟨hC_run, hrun_R, hw_R⟩).symm
    rw [← hCSR]; exact hSCS

private lemma csrIntraInv_step {n M : ℕ} (ih : csrIntraInv n (M + 1)) : csrIntraInv n M := by
  classical
  have hns := isNonsingular_csrFeedback_all n
  obtain ⟨hbij1, huntouched1, hmain1⟩ := ih
  by_cases hexC₀ : ∃ C₀ ∈ fsrCycles (csrFeedback n), ¬IsRunCycle n C₀ ∧ csrCycleRank n C₀ = M
  · obtain ⟨C₀, hC₀, hnrun₀, hrank₀⟩ := hexC₀
    have hstep_fn := csrIntraNextFrom_step_of_eq hC₀ hnrun₀ hrank₀
    let P₀ := preferredState n C₀
    let P₀' := companionState P₀
    have horb_P₀ : Function.periodicOrbit (csrIntraNextFrom n (M + 1)) P₀ = C₀ :=
      huntouched1 C₀ hC₀ hnrun₀ (by omega) P₀ (preferredState_mem hC₀)
    obtain ⟨⟨hC₂, _, hP₀'C₂, hC₂_ne⟩, hw₂_eq, _⟩ := csr_lemma2 hC₀ hnrun₀
    let C₂ := Function.periodicOrbit (fsrNext (csrFeedback n)) P₀'
    have hrank₂ : M + 1 ≤ csrCycleRank n C₂ := by
      have hlt := csrCycleRank_lt_of_not_isRunCycle hC₀ hnrun₀
      change csrCycleRank n C₀ < csrCycleRank n C₂ at hlt
      omega
    obtain ⟨_, ⟨k₀, hk₀, hwk₀⟩, _⟩ := csr_lemma1 hC₀
    let R₀ := canonicalWeightVec n (2 * k₀ + 1)
    have hwP₀' : stateExtendedWeight (csrFeedback n) P₀' = 2 * k₀ + 1 := by
      rw [← (csr_hasConstExtendedWeight hC₂).cycleExtendedWeight_eq hP₀'C₂, hw₂_eq, hwk₀]
    have hP₀'_in_main : P₀' ∈ Function.periodicOrbit (csrIntraNextFrom n (M + 1)) R₀ :=
      (hmain1 k₀ hk₀ P₀').mpr ⟨hwP₀', Or.inr hrank₂⟩
    have horb_P₀' : Function.periodicOrbit (csrIntraNextFrom n (M + 1)) P₀' =
        Function.periodicOrbit (csrIntraNextFrom n (M + 1)) R₀ :=
      periodicOrbit_eq_of_mem hbij1 hP₀'_in_main
    have hP₀'_not_C₀ : P₀' ∉ Function.periodicOrbit (csrIntraNextFrom n (M + 1)) P₀ := by
      rw [horb_P₀]
      exact fun hmem ↦ hC₂_ne (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC₀ hmem).2.1
    have hbijM : Function.Bijective (csrIntraNextFrom n M) := by
      rw [hstep_fn]; exact bijective_swap_comp hbij1 P₀ P₀'
    refine ⟨hbijM, fun C hC hnrun hlt S hS ↦ ?_, fun k hk S ↦ ?_⟩
    · have horbS1 : Function.periodicOrbit (csrIntraNextFrom n (M + 1)) S = C :=
        huntouched1 C hC hnrun (by omega) S hS
      have hCS : Function.periodicOrbit (fsrNext (csrFeedback n)) S = C :=
        (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS).2.1
      have hS_not_P₀ : S ∉ Function.periodicOrbit (csrIntraNextFrom n (M + 1)) P₀ := by
        rw [horb_P₀]; intro hSC₀
        have hCC₀ := hCS.symm.trans (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC₀ hSC₀).2.1
        rw [hCC₀, hrank₀] at hlt; omega
      have hS_not_P₀' : S ∉ Function.periodicOrbit (csrIntraNextFrom n (M + 1)) P₀' := by
        rw [horb_P₀', hmain1 k₀ hk₀ S, hCS]
        rintro ⟨_, hrun | hge⟩
        · exact hnrun hrun
        · omega
      rw [hstep_fn, periodicOrbit_swap_comp_other hbij1 hS_not_P₀ hS_not_P₀', horbS1]
    · let Rk := canonicalWeightVec n (2 * k + 1)
      let CS := Function.periodicOrbit (fsrNext (csrFeedback n)) S
      have hCS : CS ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles S
      have hSCS : S ∈ CS := Function.self_mem_periodicOrbit (hns.mem_periodicPts S)
      rcases eq_or_ne k k₀ with rfl | hkne
      · obtain ⟨_, hfin_merged⟩ := toFinset_periodicOrbit_swap_comp hbij1 hP₀'_not_C₀
        have hmerged_iff : ∀ w : Fin n → ZMod 2,
            w ∈ Function.periodicOrbit (csrIntraNextFrom n M) P₀ ↔
              w ∈ C₀ ∨ w ∈ Function.periodicOrbit (csrIntraNextFrom n (M + 1)) R₀ := by
          intro w
          rw [← mem_cycle_toFinset_iff, hstep_fn, hfin_merged, Finset.mem_union, horb_P₀,
            horb_P₀', mem_cycle_toFinset_iff, mem_cycle_toFinset_iff]
        have hR₀_in_merged : R₀ ∈ Function.periodicOrbit (csrIntraNextFrom n M) P₀ :=
          (hmerged_iff R₀).mpr
            (Or.inr (Function.self_mem_periodicOrbit (hbij1.injective.mem_periodicPts R₀)))
        change S ∈ Function.periodicOrbit (csrIntraNextFrom n M) R₀ ↔ _
        rw [periodicOrbit_eq_of_mem hbijM hR₀_in_merged, hmerged_iff S, hmain1 k hk S]
        refine ⟨fun h ↦ ?_, fun ⟨hwS, hcond⟩ ↦ ?_⟩
        · rcases h with hSC₀ | ⟨hwS, hrun | hge⟩
          · have hCSC₀ : CS = C₀ := (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC₀ hSC₀).2.1
            refine ⟨?_, Or.inr (by change M ≤ csrCycleRank n CS; rw [hCSC₀, hrank₀])⟩
            rw [← (csr_hasConstExtendedWeight hC₀).cycleExtendedWeight_eq hSC₀, hwk₀]
          · exact ⟨hwS, Or.inl hrun⟩
          · exact ⟨hwS, Or.inr (by omega)⟩
        · rcases hcond with hrun | hge
          · exact Or.inr ⟨hwS, Or.inl hrun⟩
          · rcases eq_or_lt_of_le hge with heq | hlt
            · by_cases hrunCS : IsRunCycle n CS
              · exact Or.inr ⟨hwS, Or.inl hrunCS⟩
              · have hCSC₀ := csrCycleRank_injective_on_fsrCycles hCS hC₀
                  (heq.symm.trans hrank₀.symm)
                exact Or.inl (hCSC₀ ▸ hSCS)
            · exact Or.inr ⟨hwS, Or.inr hlt⟩
      · have hwRk : stateExtendedWeight (csrFeedback n) Rk = 2 * k + 1 := by
          rw [stateExtendedWeight_def, extendedState_csr_canonicalWeightVec_odd hk,
            hammingWeight_canonicalWeightVec_of_le (by omega)]
        have hRk_not_P₀ : Rk ∉ Function.periodicOrbit (csrIntraNextFrom n (M + 1)) P₀ := by
          rw [horb_P₀]; intro hmem
          have hw := (csr_hasConstExtendedWeight hC₀).cycleExtendedWeight_eq hmem
          rw [hwRk, hwk₀] at hw; omega
        have hRk_not_P₀' : Rk ∉ Function.periodicOrbit (csrIntraNextFrom n (M + 1)) P₀' := by
          rw [horb_P₀', hmain1 k₀ hk₀ Rk, hwRk]
          rintro ⟨heq, _⟩; omega
        have horb_eq : Function.periodicOrbit (csrIntraNextFrom n M) Rk =
            Function.periodicOrbit (csrIntraNextFrom n (M + 1)) Rk := by
          rw [hstep_fn]; exact periodicOrbit_swap_comp_other hbij1 hRk_not_P₀ hRk_not_P₀'
        change S ∈ Function.periodicOrbit (csrIntraNextFrom n M) Rk ↔ _
        rw [horb_eq, hmain1 k hk S]
        refine and_congr_right fun hwS ↦ ⟨fun h ↦ h.imp id fun _ ↦ by omega, fun h ↦ ?_⟩
        rcases h with hrun | hge
        · exact Or.inl hrun
        · by_cases hrunCS : IsRunCycle n CS
          · exact Or.inl hrunCS
          · rcases eq_or_lt_of_le hge with heq | hlt
            · exfalso
              have hCSC₀ := csrCycleRank_injective_on_fsrCycles hCS hC₀
                (heq.symm.trans hrank₀.symm)
              have hwCS : cycleExtendedWeight (csrFeedback n) CS = 2 * k + 1 := by
                rw [(csr_hasConstExtendedWeight hCS).cycleExtendedWeight_eq hSCS, hwS]
              rw [hCSC₀, hwk₀] at hwCS; omega
            · exact Or.inr hlt
  · push Not at hexC₀
    unfold csrIntraInv
    rw [csrIntraNextFrom_step_of_none hexC₀]
    refine ⟨hbij1, fun C hC hnrun hlt S hS ↦ huntouched1 C hC hnrun (by omega) S hS,
      fun k hk S ↦ ?_⟩
    rw [hmain1 k hk S]
    refine and_congr_right fun _ ↦ ?_
    let CS := Function.periodicOrbit (fsrNext (csrFeedback n)) S
    have hCS : CS ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles S
    change IsRunCycle n CS ∨ M + 1 ≤ csrCycleRank n CS ↔
      IsRunCycle n CS ∨ M ≤ csrCycleRank n CS
    by_cases hrunCS : IsRunCycle n CS
    · simp [hrunCS]
    · have hne := hexC₀ CS hCS hrunCS
      exact or_congr_right ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private lemma csrIntraInv_zero (n : ℕ) : csrIntraInv n 0 := by
  let B := (n + 2) * 2 ^ n
  suffices ∀ d ≤ B, csrIntraInv n (B - d) by simpa using this B le_rfl
  intro d hd
  induction d with
  | zero => exact csrIntraInv_top n
  | succ d ih =>
    have hstep : B - d = (B - (d + 1)) + 1 := by omega
    exact csrIntraInv_step (hstep ▸ ih (by omega))

/-- Main-cycle theorem for $\mathrm{CSR}_n$ (`MC_k`): `csrIntraNext n` is bijective on
`Fin n → ZMod 2`, and for every `0 ≤ k ≤ n / 2`, the periodic orbit of
`canonicalWeightVec n (2 * k + 1)` under `csrIntraNext n` consists of all states of extended weight
`2 * k + 1` in $\mathrm{CSR}_n$. -/
theorem csrIntraNext_mainCycle (n : ℕ) :
    Function.Bijective (csrIntraNext n) ∧
      ∀ k ≤ n / 2,
        (Function.periodicOrbit (csrIntraNext n) (canonicalWeightVec n (2 * k + 1))).toFinset =
          Finset.univ.filter fun S : Fin n → ZMod 2 ↦
            stateExtendedWeight (csrFeedback n) S = 2 * k + 1 := by
  obtain ⟨hbij, _, hmain⟩ := csrIntraInv_zero n
  rw [csrIntraNextFrom_zero n] at hbij hmain
  refine ⟨hbij, fun k hk ↦ ?_⟩
  ext S
  rw [Finset.mem_filter, mem_cycle_toFinset_iff, hmain k hk S]
  simp only [Finset.mem_univ, true_and, Nat.zero_le, or_true, and_true]

/-! ### 4. Inter-Weight Bridging States $U_{2k+1}$ and Binomial Count -/

/-- An $n$-bit state `U` is a bridging state for extended weight `2 * k + 1` ($U_{2k+1}$) if
`1 ≤ n`, its last coordinate `U ⟨n - 1, _⟩` equals `1`, and `hammingWeight U = 2 * k`. -/
def IsBridgingState {n : ℕ} (k : ℕ) (U : Fin n → ZMod 2) : Prop :=
  (∃ _ : 1 ≤ n, U ⟨n - 1, by omega⟩ = 1) ∧ hammingWeight U = 2 * k

theorem isBridgingState_def {n : ℕ} (k : ℕ) (U : Fin n → ZMod 2) :
    IsBridgingState k U ↔
      (∃ _ : 1 ≤ n, U ⟨n - 1, by omega⟩ = 1) ∧ hammingWeight U = 2 * k := Iff.rfl

@[simp, grind =] theorem isBridgingState_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (U : Fin n → ZMod 2) :
    IsBridgingState k U ↔ U ⟨n - 1, by omega⟩ = 1 ∧ hammingWeight U = 2 * k :=
  ⟨fun ⟨⟨_, hlast⟩, hw⟩ ↦ ⟨hlast, hw⟩, fun ⟨hlast, hw⟩ ↦ ⟨⟨hn, hlast⟩, hw⟩⟩

/-- Computable decidability instance for `IsBridgingState`. -/
instance instDecidablePredIsBridgingState {n : ℕ} (k : ℕ) :
    DecidablePred (IsBridgingState (n := n) k) := fun U ↦
  if hn : 1 ≤ n then
    decidable_of_iff (U ⟨n - 1, by omega⟩ = 1 ∧ hammingWeight U = 2 * k)
      (isBridgingState_iff_of_one_le hn k U).symm
  else
    isFalse fun ⟨⟨h, _⟩, _⟩ ↦ hn h

/-- For `1 ≤ n` and `1 ≤ k`, there are $\binom{n-1}{2k-1}$ bridging states `U : Fin n → ZMod 2`
satisfying `IsBridgingState k U`. -/
theorem card_bridgingStates {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Finset.univ.filter (IsBridgingState (n := n) k)).card = (n - 1).choose (2 * k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hbij : (Finset.univ.filter (IsBridgingState (n := m + 1) k)).card =
      ((Finset.univ : Finset (Fin m)).powersetCard (2 * k - 1)).card := by
    refine Finset.card_bij (fun U _ ↦ Finset.univ.filter fun i : Fin m ↦ Fin.init U i = 1)
      ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        isBridgingState_iff_of_one_le (Nat.succ_pos m)] at hU
      have hlast : U (Fin.last m) = 1 := hU.1
      have hU_snoc : U = Fin.snoc (Fin.init U) 1 :=
        (Fin.snoc_init_self U).symm.trans (congr_arg (Fin.snoc (Fin.init U)) hlast)
      have hw := hU.2; rw [hU_snoc, hammingWeight_snoc] at hw
      change hammingWeight (Fin.init U) + 1 = 2 * k at hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (hammingWeight_eq_card_support (Fin.init U)).symm.trans (by omega)⟩
    · intro U₁ hU₁ U₂ hU₂ hsupp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        isBridgingState_iff_of_one_le (Nat.succ_pos m)] at hU₁ hU₂
      have hinit : Fin.init U₁ = Fin.init U₂ := by
        ext i
        have hmem := Finset.ext_iff.mp hsupp i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases zmod2_eq_zero_or_one (Fin.init U₁ i) with h10 | h11 <;>
          rcases zmod2_eq_zero_or_one (Fin.init U₂ i) with h20 | h21
        · rw [h10, h20]
        · exact absurd (hmem.mpr h21) (by rw [h10]; decide)
        · exact absurd (hmem.mp h11) (by rw [h20]; decide)
        · rw [h11, h21]
      have hl1 : U₁ (Fin.last m) = 1 := hU₁.1
      have hl2 : U₂ (Fin.last m) = 1 := hU₂.1
      rw [← Fin.snoc_init_self U₁, ← Fin.snoc_init_self U₂, hinit, hl1, hl2]
    · intro s hs
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
      let u : Fin m → ZMod 2 := fun i ↦ if i ∈ s then 1 else 0
      have hsupp : (Finset.univ.filter fun i : Fin m ↦ u i = 1) = s := by ext i; simp [u]
      refine ⟨Fin.snoc u 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isBridgingState_iff_of_one_le (Nat.succ_pos m) _ _).mpr
          ⟨by rw [show (⟨m + 1 - 1, _⟩ : Fin (m + 1)) = Fin.last m from
            Fin.ext (Nat.add_sub_cancel m 1)]; simp, ?_⟩⟩, by simp [hsupp]⟩
      rw [hammingWeight_snoc, hammingWeight_eq_card_support, hsupp, hcard]
      change 2 * k - 1 + 1 = 2 * k; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Predicate asserting that `U : ℕ → Fin n → ZMod 2` supplies a valid bridging state
`U (2 * k + 1)` satisfying `IsBridgingState k (U (2 * k + 1))` for every `1 ≤ k ≤ n / 2`. -/
def IsValidBridgingFamily {n : ℕ} (U : ℕ → Fin n → ZMod 2) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n / 2 → IsBridgingState k (U (2 * k + 1))

theorem isValidBridgingFamily_def {n : ℕ} (U : ℕ → Fin n → ZMod 2) :
    IsValidBridgingFamily U ↔ ∀ k, 1 ≤ k → k ≤ n / 2 → IsBridgingState k (U (2 * k + 1)) :=
  Iff.rfl

/-- Canonical family of bridging states $U_{2k+1} = (1^{2k-1} 0^{n-2k} 1)$ indexed by
`m = 2 * k + 1`. -/
def canonicalBridgingFamily (n : ℕ) (m : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if (i : ℕ) + 1 = n ∨ (i : ℕ) + 3 ≤ m then 1 else 0

theorem canonicalBridgingFamily_def (n : ℕ) (m : ℕ) :
    canonicalBridgingFamily n m =
      fun i : Fin n ↦ if (i : ℕ) + 1 = n ∨ (i : ℕ) + 3 ≤ m then 1 else 0 := rfl

@[simp, grind =] theorem canonicalBridgingFamily_apply (n : ℕ) (m : ℕ) (i : Fin n) :
    canonicalBridgingFamily n m i = if (i : ℕ) + 1 = n ∨ (i : ℕ) + 3 ≤ m then 1 else 0 := rfl

/-- For every `n : ℕ`, `canonicalBridgingFamily n` is a valid bridging family. -/
theorem isValidBridgingFamily_canonicalBridgingFamily (n : ℕ) :
    IsValidBridgingFamily (canonicalBridgingFamily n) := by
  intro k hk1 hkn
  have hn : 1 ≤ n := by omega
  rw [isBridgingState_iff_of_one_le hn]
  refine ⟨by simp [show n - 1 + 1 = n by omega], ?_⟩
  rw [hammingWeight_eq_card_support]
  let iLast : Fin n := ⟨n - 1, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < 2 * k - 1
  have hsupp : (Finset.univ.filter fun i : Fin n ↦
      canonicalBridgingFamily n (2 * k + 1) i = 1) = insert iLast A := by
    ext i
    rw [Finset.mem_filter, Finset.mem_insert]; dsimp only [A]; rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, canonicalBridgingFamily_apply]
    have hi_lt := i.isLt
    have hlast_iff : (i : ℕ) + 1 = n ↔ i = iLast := by rw [Fin.ext_iff]; dsimp only [iLast]; omega
    have hpre_iff : (i : ℕ) + 3 ≤ 2 * k + 1 ↔ (i : ℕ) < 2 * k - 1 := by omega
    by_cases hc : (i : ℕ) + 1 = n ∨ (i : ℕ) + 3 ≤ 2 * k + 1
    · rw [ite_eq_left hc]; simp only [true_iff]; rwa [← hlast_iff, ← hpre_iff]
    · rw [ite_eq_right hc]; simp only [zero_ne_one, false_iff]; rwa [← hlast_iff, ← hpre_iff]
  have hnotMem : iLast ∉ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, iLast]; omega
  have hcardA : A.card = 2 * k - 1 := by
    rw [Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩,
      Finset.card_range]
  rw [hsupp, Finset.card_insert_of_notMem hnotMem, hcardA]
  omega

end Papers.arxiv_2011_09939
