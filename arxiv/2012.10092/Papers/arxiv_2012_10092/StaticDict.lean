module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noriki Fujisato, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "The Parameterized Suffix Tray", arXiv:2012.10092,
   https://arxiv.org/abs/2012.10092. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10092.CostModel
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table
import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Construction
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FKS Static Alphabet Dictionary and `O(m)` Pattern Encoders (`arXiv:2012.10092`, Section 4)

This module provides two `O(n)`-space query components used in Section 4 of Fujisato et al.,
*"The Parameterized Suffix Tray"* (`arXiv:2012.10092`):

1. `StaticRankDict`: an `O(σ)`-space, `O(1)` worst-case lookup static dictionary for static
   alphabet characters `Σ = Fin U`, built directly via `CslibFrontier`'s Fredman–Komlós–Szemerédi
   two-level perfect hashing (`Cslib.DataStructure.Dictionary.PerfectHashing`) instantiated with
   a Carter–Wegman prime-modulus universal hash family.
2. `computePrevM` and `computeSpeM`: `O(m)`-time pattern encoders using a reusable zeroed
   `O(|Π|)` bucket array (`main.tex:448-454`).

## Main definitions

* `Papers.arxiv_2012_10092.StaticRankDict`, `StaticRankDict.lookupM`: FKS static dictionary
  mapping `Fin U → Option (Fin σ)` in `O(1)` time and `O(σ)` words.
* `Papers.arxiv_2012_10092.computePrevM`, `computeSpeM`: `O(m)` bucket-based pattern encoders.

## Main results

* `Papers.arxiv_2012_10092.exists_staticRankDict_of_nodup`: existence of an `O(σ)`-word,
  `≤ 6`-step worst-case `StaticRankDict` for any duplicate-free key list in `Fin U`.
* `Papers.arxiv_2012_10092.computePrevM_spec`, `computeSpeM_spec`: exact `O(m)` pattern
  encoding with bucket reset.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Section 3: FKS Static Perfect Hash Dictionary (`StaticRankDict`) via `CslibFrontier` -/

section StaticPerfectHashing

open Cslib.DataStructure.Dictionary.PerfectHashing
open Cslib.Probability
open scoped ENNReal

/-- A fixed prime `p ≥ max U 2` chosen for Carter–Wegman universal hashing over `Fin U`. -/
private noncomputable def cwPrime (U : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (max U 2))

private theorem cwPrime_spec (U : ℕ) : max U 2 ≤ cwPrime U ∧ (cwPrime U).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes (max U 2))

private theorem cwPrime_prime (U : ℕ) : (cwPrime U).Prime := (cwPrime_spec U).2
private theorem cwPrime_ge_U (U : ℕ) : U ≤ cwPrime U :=
  le_trans (le_max_left U 2) (cwPrime_spec U).1
private theorem cwPrime_ge_two (U : ℕ) : 2 ≤ cwPrime U :=
  le_trans (le_max_right U 2) (cwPrime_spec U).1

/-- Carter–Wegman prime-modulus affine hash family over `Fin U`:
`Seed r = (ZMod p)ˣ × ZMod p`, `hash r (a, b) x = ((a * x + b) mod p) mod (r + 1)`. -/
private noncomputable def cwFamily (U : ℕ) : Family (Fin U) where
  Seed _ := (ZMod (cwPrime U))ˣ × ZMod (cwPrime U)
  seed _ :=
    let _ : Fact (cwPrime U).Prime := ⟨cwPrime_prime U⟩
    let _ : NeZero (cwPrime U) := ⟨(cwPrime_prime U).ne_zero⟩
    PMF.uniformOfFintype ((ZMod (cwPrime U))ˣ × ZMod (cwPrime U))
  hash r s x :=
    let _ : NeZero (cwPrime U) := ⟨(cwPrime_prime U).ne_zero⟩
    let v : ZMod (cwPrime U) := (s.1 : ZMod (cwPrime U)) * (x.val : ZMod (cwPrime U)) + s.2
    ⟨v.val % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩

/-- Helper: for a prime `p`, the affine map `(a, b) ↦ (a * x + b, a * y + b)` is a bijection
from `(ZMod p)ˣ × ZMod p` onto distinct pairs `{(u, v) : ZMod p × ZMod p | u ≠ v}` when
`x ≠ y`. -/
private theorem cw_collision_count {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hxy : x ≠ y)
    (m : ℕ) (hm : 0 < m) :
    ((Finset.univ.filter fun s : (ZMod p)ˣ × ZMod p =>
      (((s.1 : ZMod p) * x + s.2).val % m = ((s.1 : ZMod p) * y + s.2).val % m)).card : ℝ) ≤
      (p * (p - 1) : ℝ) / (m : ℝ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let S := Finset.univ.filter fun s : (ZMod p)ˣ × ZMod p =>
    ((s.1 : ZMod p) * x + s.2).val % m = ((s.1 : ZMod p) * y + s.2).val % m
  let T := Finset.univ.filter fun uv : ZMod p × ZMod p =>
    uv.1 ≠ uv.2 ∧ uv.1.val % m = uv.2.val % m
  let φ : (ZMod p)ˣ × ZMod p → ZMod p × ZMod p := fun s =>
    ((s.1 : ZMod p) * x + s.2, (s.1 : ZMod p) * y + s.2)
  have hmaps : Set.MapsTo φ (S : Set _) (T : Set _) := by
    intro s hs
    simp only [Finset.mem_coe, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨?_, hs⟩
    intro heq
    have hdiff : (s.1 : ZMod p) * (x - y) = 0 := by
      have : (s.1 : ZMod p) * x + s.2 - ((s.1 : ZMod p) * y + s.2) = 0 := sub_eq_zero.mpr heq
      linear_combination this
    have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have ha0 : (s.1 : ZMod p) ≠ 0 := Units.ne_zero s.1
    exact mul_ne_zero ha0 hxy0 hdiff
  have hinj : Set.InjOn φ (S : Set _) := by
    intro s₁ _ s₂ _ heq
    have h1 : (s₁.1 : ZMod p) * x + s₁.2 = (s₂.1 : ZMod p) * x + s₂.2 := congrArg Prod.fst heq
    have h2 : (s₁.1 : ZMod p) * y + s₁.2 = (s₂.1 : ZMod p) * y + s₂.2 := congrArg Prod.snd heq
    have ha : ((s₁.1 : ZMod p) - (s₂.1 : ZMod p)) * (x - y) = 0 := by
      linear_combination h1 - h2
    have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have ha_eq : (s₁.1 : ZMod p) = (s₂.1 : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hxy0)
    have hb_eq : s₁.2 = s₂.2 := by linear_combination h1 - ha_eq * x
    exact Prod.ext (Units.ext ha_eq) hb_eq
  have hcard_ST : S.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
  -- Count `T` fiber-by-fiber over `u : ZMod p`: each fiber has size `≤ (p - 1) / m`.
  have hT_le : T.card ≤ p * ((p - 1) / m) := by
    have hT_eq : T.card = ∑ u : ZMod p,
        (Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m).card := by
      have hpart : T = Finset.univ.biUnion fun u : ZMod p =>
          (Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m).map
            ⟨fun v => (u, v), fun _ _ h => congrArg Prod.snd h⟩ := by
        ext ⟨u, v⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro h
          exact ⟨u, v, h, rfl⟩
        · rintro ⟨a, b, h, hab⟩
          have ha : a = u := congrArg Prod.fst hab
          have hb : b = v := congrArg Prod.snd hab
          subst ha; subst hb; exact h
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => by simp
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨_, _, h1eq⟩ := h1
        obtain ⟨_, _, h2eq⟩ := h2
        exact hne ((congrArg Prod.fst h1eq).trans (congrArg Prod.fst h2eq).symm)
    rw [hT_eq]
    have hfib : ∀ u : ZMod p,
        (Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m).card ≤
          (p - 1) / m := by
      intro u
      let F := Finset.univ.filter fun v : ZMod p => u.val % m = v.val % m
      let F' := Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m
      have hu_mem : u ∈ F := by simp [F]
      have hF'_eq : F' = F.erase u := by
        ext v; simp [F', F, eq_comm]
      have hcard_F : F.card ≤ (p - 1) / m + 1 := by
        let q : ZMod p → ℕ := fun v => v.val / m
        have hq_maps : Set.MapsTo q (F : Set _) (Finset.range ((p - 1) / m + 1) : Set ℕ) := by
          intro v _
          simp only [Finset.mem_coe, Finset.mem_range, q]
          have hv : v.val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt v)
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hv)
        have hq_inj : Set.InjOn q (F : Set _) := by
          intro v₁ hv₁ v₂ hv₂ hqeq
          simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          have hval : v₁.val = v₂.val := by
            have h1 := Nat.div_add_mod v₁.val m
            have h2 := Nat.div_add_mod v₂.val m
            dsimp only [q] at hqeq
            rw [hqeq] at h1
            omega
          exact (ZMod.val_injective p) hval
        simpa using Finset.card_le_card_of_injOn q hq_maps hq_inj
      change F'.card ≤ (p - 1) / m
      rw [hF'_eq, Finset.card_erase_of_mem hu_mem]
      exact Nat.sub_le_of_le_add hcard_F
    calc ∑ u : ZMod p, (Finset.univ.filter fun v : ZMod p => u ≠ v ∧ u.val % m = v.val % m).card
        ≤ ∑ _u : ZMod p, (p - 1) / m := Finset.sum_le_sum fun u _ => hfib u
      _ = p * ((p - 1) / m) := by simp [ZMod.card]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv_le : ((p - 1) / m : ℕ) * m ≤ p - 1 := Nat.div_mul_le_self (p - 1) m
  have hnat : S.card * m ≤ p * (p - 1) := by
    calc S.card * m ≤ T.card * m := Nat.mul_le_mul_right m hcard_ST
      _ ≤ (p * ((p - 1) / m)) * m := Nat.mul_le_mul_right m hT_le
      _ = p * (((p - 1) / m) * m) := by ring
      _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hdiv_le
  have hreal : (S.card : ℝ) * (m : ℝ) ≤ (p * (p - 1) : ℝ) := by
    have : ((S.card * m : ℕ) : ℝ) ≤ ((p * (p - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this
    exact this
  exact (le_div_iff₀ hm_pos_r).mpr hreal

/-- The Carter–Wegman prime-modulus family `cwFamily U` is two-universal for every range `r`. -/
private theorem cwFamily_isTwoUniversal (U r : ℕ) :
    IsTwoUniversal ((cwFamily U).seed r) ((cwFamily U).hash r) := by
  let : Fact (cwPrime U).Prime := ⟨cwPrime_prime U⟩
  let : NeZero (cwPrime U) := ⟨(cwPrime_prime U).ne_zero⟩
  have hp_ge2 : 2 ≤ cwPrime U := cwPrime_ge_two U
  have hU_le : U ≤ cwPrime U := cwPrime_ge_U U
  have hcard_seed : Fintype.card ((ZMod (cwPrime U))ˣ × ZMod (cwPrime U)) =
      cwPrime U * (cwPrime U - 1) := by
    rw [Fintype.card_prod, ZMod.card_units (cwPrime U), ZMod.card (cwPrime U), Nat.mul_comm]
  have : Nonempty ((ZMod (cwPrime U))ˣ × ZMod (cwPrime U)) := ⟨(1, 0)⟩
  dsimp only [cwFamily]
  rw [isTwoUniversal_iff_sum_ite_le]
  intro x y hxy
  have hxy_z : (x.val : ZMod (cwPrime U)) ≠ (y.val : ZMod (cwPrime U)) := by
    intro heq
    have hxlt : x.val < cwPrime U := lt_of_lt_of_le x.isLt hU_le
    have hylt : y.val < cwPrime U := lt_of_lt_of_le y.isLt hU_le
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at this
    exact hxy (Fin.ext this)
  simp only [Fin.mk.injEq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    hcard_seed, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← div_eq_mul_inv, Fintype.card_fin]
  have hcnt := cw_collision_count hxy_z (r + 1) (Nat.succ_pos r)
  have hp_pos : (0 : ℝ) < ((cwPrime U * (cwPrime U - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hp_cast : ((cwPrime U * (cwPrime U - 1) : ℕ) : ℝ) = (cwPrime U * (cwPrime U - 1) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ cwPrime U)]; rfl
  rw [hp_cast] at hp_pos ⊢
  calc ((Finset.univ.filter _).card : ℝ) / (cwPrime U * (cwPrime U - 1) : ℝ)
      ≤ ((cwPrime U * (cwPrime U - 1) : ℝ) / ((r + 1 : ℕ) : ℝ)) /
          (cwPrime U * (cwPrime U - 1) : ℝ) :=
        div_le_div_of_nonneg_right hcnt (le_of_lt hp_pos)
    _ = ((r + 1 : ℕ) : ℝ)⁻¹ := by
        rw [div_div, mul_comm ((r + 1 : ℕ) : ℝ), ← div_div, div_self (ne_of_gt hp_pos), one_div]

/-- Flat RAM representation of an FKS two-level static perfect hash dictionary mapping
`Fin U → Option (Fin σ)` in `O(σ)` words and `≤ 6` worst-case RAM steps. -/
structure StaticRankDict (U σ : ℕ) where
  /-- Prime modulus `p ≥ max U 2`. -/
  prime : ℕ
  /-- Top-level affine hash parameters `(a, b, mod)` with `mod ≥ 1`. -/
  topA : ℕ
  /-- Top-level affine shift. -/
  topB : ℕ
  /-- Number of top-level buckets. -/
  topMod : ℕ
  /-- Bucket headers: `some (offset, secA, secB, secMod)` for nonempty buckets. -/
  headers : Array (Option (ℕ × ℕ × ℕ × ℕ))
  /-- Flat slot table storing `(key, rank)` pairs at FKS slots. -/
  slots : Array (Option (Fin U × Fin σ))

/-- Explicit word-space accounting of `StaticRankDict`: `4` scalar words + `4` words per header
+ `2` words per slot. -/
def StaticRankDict.spaceWords {U σ : ℕ} (d : StaticRankDict U σ) : ℕ :=
  4 + 4 * d.headers.size + 2 * d.slots.size

/-- Worst-case `O(1)`-time FKS dictionary lookup (`≤ 6` elementary RAM steps). -/
def StaticRankDict.lookupM {U σ : ℕ} (d : StaticRankDict U σ) (x : Fin U) :
    CostM (Option (Fin σ)) := do
  tick 1
  let h0 := ((d.topA * x.val + d.topB) % d.prime) % d.topMod
  let hdr ← arrRead d.headers h0
  match hdr with
  | none => pure none
  | some (off, sA, sB, sMod) => do
    tick 1
    let idx := off + ((sA * x.val + sB) % d.prime) % sMod
    let cell ← arrRead d.slots idx
    tick 1
    match cell with
    | none => pure none
    | some (y, rk) => if y == x then pure (some rk) else pure none

theorem StaticRankDict.lookupM_cost_le {U σ : ℕ} (d : StaticRankDict U σ) (x : Fin U) :
    (d.lookupM x).cost ≤ 6 := by
  unfold lookupM
  simp only [CostM.cost_bind, cost_tick, cost_arrRead, val_arrRead]
  cases d.headers[((d.topA * x.val + d.topB) % d.prime) % d.topMod]! with
  | none => simp
  | some hdr =>
    rcases hdr with ⟨off, sA, sB, sMod⟩
    simp only [CostM.cost_bind, cost_tick, cost_arrRead, val_arrRead]
    cases d.slots[off + ((sA * x.val + sB) % d.prime) % sMod]! with
    | none => simp
    | some p =>
      rcases p with ⟨y, rk⟩
      simp only
      split_ifs <;> simp

/-- Helper: modular arithmetic matches `(cwFamily U).hash`. -/
private theorem cwHash_eq_mod (U r : ℕ) (s : (cwFamily U).Seed r) (x : Fin U) :
    ((cwFamily U).hash r s x).val =
      ((s.1.val.val * x.val + s.2.val) % cwPrime U) % (r + 1) := by
  let : NeZero (cwPrime U) := ⟨(cwPrime_prime U).ne_zero⟩
  dsimp only [cwFamily]
  congr 1
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.add_mod, Nat.mul_mod]
  simp

/-- **Existence of an `O(σ)`-space, `O(1)`-lookup `StaticRankDict`** for any duplicate-free list
`keys : List (Fin U)` (in particular `sortedStatics T`), proved directly via `CslibFrontier`'s
FKS perfect hashing construction `PerfectHashing.build`. -/
theorem exists_staticRankDict_of_nodup (U : ℕ) (keys : List (Fin U)) (hkeys : keys.Nodup) :
    ∃ d : StaticRankDict U keys.length,
      d.spaceWords ≤ 14 * keys.length + 12 ∧
      (∀ x : Fin U, (d.lookupM x).cost ≤ 6) ∧
      (∀ (i : ℕ) (hi : i < keys.length), (d.lookupM keys[i]).val = some ⟨i, hi⟩) ∧
      (∀ x : Fin U, x ∉ keys → (d.lookupM x).val = none) := by
  let F := cwFamily U
  have hF : ∀ r, IsTwoUniversal (F.seed r) (F.hash r) := cwFamily_isTwoUniversal U
  -- Choose fuel large enough so `evalWith_build_none_le` strictly forces `< 1`.
  let fuel := keys.length + 3
  have hnone_lt : Cslib.OracleComp.evalWith (answer F) (build F fuel keys) none < 1 := by
    have hle := evalWith_build_none_le hF fuel hkeys
    have hlt_pow : keys.length - 1 + 2 < 2 ^ fuel := by
      have h2 : fuel < 2 ^ fuel := Nat.lt_two_pow_self
      omega
    have hbound : (((keys.length - 1 + 2 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ fuel) < 1 := by
      rw [← ENNReal.inv_pow, ← div_eq_mul_inv]
      have hpos : (2 : ℝ≥0∞) ^ fuel ≠ 0 := by positivity
      have htop : (2 : ℝ≥0∞) ^ fuel ≠ ⊤ := ENNReal.pow_ne_top (by simp)
      rw [ENNReal.div_lt_iff (Or.inl hpos) (Or.inl htop), one_mul]
      exact_mod_cast hlt_pow
    exact lt_of_le_of_lt hle hbound
  -- Since `PMF` sums to `1`, some `some D` lies in the support of `build F fuel keys`.
  have hexD : ∃ D : Description F,
      some D ∈ (Cslib.OracleComp.evalWith (answer F) (build F fuel keys)).support := by
    by_contra hall
    push Not at hall
    have hsum := (Cslib.OracleComp.evalWith (answer F) (build F fuel keys)).tsum_coe
    have htsum_eq : ∑' o : Option (Description F),
        Cslib.OracleComp.evalWith (answer F) (build F fuel keys) o =
        Cslib.OracleComp.evalWith (answer F) (build F fuel keys) none := by
      rw [tsum_eq_single none]
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some D =>
        by_contra hne
        exact hall D ((PMF.mem_support_iff _ _).mpr hne)
    rw [htsum_eq] at hsum
    exact ne_of_lt hnone_lt hsum
  obtain ⟨D, hD_supp⟩ := hexD
  have hD : Valid D keys := valid_of_mem_support_build hkeys hD_supp
  have hsize : size D keys ≤ 5 * keys.length + 2 := size_le hD
  have hinj := slot_injOn hD.secondaryInjective
  -- Build flat RAM arrays `headers` and `slots` from `D`.
  let p := cwPrime U
  let topMod := D.top.range + 1
  let headers : Array (Option (ℕ × ℕ × ℕ × ℕ)) :=
    Array.ofFn fun j : Fin topMod =>
      if (bucket D keys j).card = 0 then none
      else some (offset D keys j,
        (D.secondary j).seed.1.val.val,
        (D.secondary j).seed.2.val,
        (D.secondary j).range + 1)
  let slots : Array (Option (Fin U × Fin keys.length)) :=
    Array.ofFn fun a : Fin (size D keys) =>
      match keys.findIdx? fun x => decide (slot D keys x = a.val) with
      | none => none
      | some idx =>
        if h : idx < keys.length then some (keys[idx], ⟨idx, h⟩) else none
  let d : StaticRankDict U keys.length := {
    prime := p
    topA := D.top.seed.1.val.val
    topB := D.top.seed.2.val
    topMod := topMod
    headers := headers
    slots := slots
  }
  refine ⟨d, ?_, fun x => d.lookupM_cost_le x, ?_, ?_⟩
  · -- Space bound: `4 + 4 * topMod + 2 * size D keys ≤ 14 * keys.length + 12`.
    have htop : topMod ≤ keys.length + 1 := by
      dsimp only [topMod]; rw [hD.top_range]; omega
    simp only [StaticRankDict.spaceWords, d, headers, slots, Array.size_ofFn]
    omega
  · -- Key lookup returns exact rank `⟨i, hi⟩`.
    intro i hi
    set x := keys[i]
    have hx_mem : x ∈ keys := List.getElem_mem hi
    have h0_eq : ((d.topA * x.val + d.topB) % d.prime) % d.topMod = (D.top.apply x).val := by
      simpa [d, p, topMod, Member.apply, F] using (cwHash_eq_mod U D.top.range D.top.seed x).symm
    have h0_lt : (D.top.apply x).val < headers.size := by
      simp only [headers, topMod, Array.size_ofFn]
      exact (D.top.apply x).isLt
    have hne_bk : bucket D keys (D.top.apply x) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨x, mem_bucket.mpr ⟨hx_mem, rfl⟩⟩
    have hhdr : d.headers[((d.topA * x.val + d.topB) % d.prime) % d.topMod]! =
        some (offset D keys (D.top.apply x),
          (D.secondary (D.top.apply x)).seed.1.val.val,
          (D.secondary (D.top.apply x)).seed.2.val,
          (D.secondary (D.top.apply x)).range + 1) := by
      rw [h0_eq, getElem!_pos headers _ h0_lt]
      simp [headers, hne_bk]
    have hsl_eq :
        offset D keys (D.top.apply x) +
          (((D.secondary (D.top.apply x)).seed.1.val.val * x.val +
            (D.secondary (D.top.apply x)).seed.2.val) % d.prime) %
            ((D.secondary (D.top.apply x)).range + 1) =
        slot D keys x := by
      dsimp only [slot]
      congr 1
      simpa [d, p, Member.apply, F] using
        (cwHash_eq_mod U (D.secondary (D.top.apply x)).range
          (D.secondary (D.top.apply x)).seed x).symm
    have hsl_lt : slot D keys x < slots.size := by
      simp [slots, slot_lt_size hx_mem]
    have hfind : keys.findIdx? (fun y => decide (slot D keys y = slot D keys x)) = some i := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨hi, by simp [x], fun j hj => ?_⟩
      intro hcol
      have hcol' : slot D keys keys[j] = slot D keys x := of_decide_eq_true hcol
      have heq_xy : keys[j]'(by omega) = x := hinj (List.getElem_mem _) hx_mem hcol'
      have := hkeys.getElem_inj_iff.mp heq_xy
      omega
    have hcell : d.slots[slot D keys x]! = some (x, ⟨i, hi⟩) := by
      rw [getElem!_pos slots _ hsl_lt]
      simp [slots, hfind, hi, x]
    simp only [StaticRankDict.lookupM, CostM.val_bind, val_arrRead, CostM.val_pure,
      hhdr, hsl_eq, hcell, beq_self_eq_true, ↓reduceIte]
  · -- Non-key lookup returns `none`.
    intro x hx_notin
    have h0_eq : ((d.topA * x.val + d.topB) % d.prime) % d.topMod = (D.top.apply x).val := by
      simpa [d, p, topMod, Member.apply, F] using (cwHash_eq_mod U D.top.range D.top.seed x).symm
    have h0_lt : (D.top.apply x).val < headers.size := by
      simp only [headers, topMod, Array.size_ofFn]
      exact (D.top.apply x).isLt
    simp only [StaticRankDict.lookupM, CostM.val_bind, val_arrRead, h0_eq]
    rw [getElem!_pos headers _ h0_lt]
    simp only [headers, Array.getElem_ofFn, Fin.eta]
    split_ifs with hempty
    · rfl
    · simp only [CostM.val_bind, val_arrRead]
      set idx := offset D keys (D.top.apply x) +
        (((D.secondary (D.top.apply x)).seed.1.val.val * x.val +
          (D.secondary (D.top.apply x)).seed.2.val) % p) %
          ((D.secondary (D.top.apply x)).range + 1)
      by_cases hidx : idx < slots.size
      · rw [getElem!_pos slots idx hidx]
        simp only [slots, Array.getElem_ofFn]
        cases hf : keys.findIdx? fun z => decide (slot D keys z = idx) with
        | none => rfl
        | some j =>
          dsimp only
          split_ifs with hj
          · have hne : keys[j] ≠ x := fun h => hx_notin (h ▸ List.getElem_mem hj)
            simp [hne]
          · rfl
      · rw [getElem!_neg slots idx hidx]
        rfl

end StaticPerfectHashing

/-! ## Section 4: `O(m)` Bucket-Based Pattern Encoders `computePrevM` and `computeSpeM` -/

section PatternEncoders

variable {β : Type*}

/-- Reset every index in `touched` back to `0` in `bucket` (`2` steps per entry). -/
def resetBucketM (bucket : Array ℕ) : List ℕ → CostM (Array ℕ)
  | [] => tick 1 >>= fun _ => pure bucket
  | x :: xs => do
    let b' ← arrWrite bucket x 0
    tick 1
    resetBucketM b' xs

theorem resetBucketM_spec (bucket : Array ℕ) (touched : List ℕ) :
    let res := resetBucketM bucket touched
    res.val.size = bucket.size ∧
    (∀ i, i < bucket.size → i ∈ touched → res.val[i]! = 0) ∧
    (∀ i, i < bucket.size → i ∉ touched → res.val[i]! = bucket[i]!) ∧
    res.cost = 2 * touched.length + 1 := by
  induction touched generalizing bucket with
  | nil =>
    simp [resetBucketM]
  | cons x xs ih =>
    have hrec := ih (bucket.setIfInBounds x 0)
    simp only [resetBucketM, CostM.val_bind, CostM.cost_bind, val_arrWrite, cost_arrWrite,
      cost_tick, List.length_cons] at hrec ⊢
    refine ⟨by simpa using hrec.1, ?_, ?_, by omega⟩
    · intro i hi hmem
      rcases List.mem_cons.mp hmem with rfl | hxs
      · by_cases hmem2 : i ∈ xs
        · exact hrec.2.1 i (by simpa using hi) hmem2
        · rw [hrec.2.2.1 i (by simpa using hi) hmem2,
            getElem!_pos _ i (by simpa using hi),
            Array.getElem_setIfInBounds_self (by simpa using hi)]
      · exact hrec.2.1 i (by simpa using hi) hxs
    · intro i hi hnot
      have hne : i ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot2 : i ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
      rw [hrec.2.2.1 i (by simpa using hi) hnot2,
        getElem!_pos _ i (by simpa using hi),
        Array.getElem_setIfInBounds_ne (by simpa using hi) (Ne.symm hne),
        getElem!_pos bucket i hi]

/-- Forward pass for `computePrevM` maintaining `bucket[x] = lastPos + 1` (or `0` if unseen). -/
private def computePrevLoopM (K : ℕ) (P : Array (PSym (Fin K) β)) :
    ℕ → ℕ → Array (PrevSym β) → Array ℕ → List ℕ →
    CostM (Array (PrevSym β) × Array ℕ × List ℕ)
  | _, 0, out, bucket, touched => tick 1 >>= fun _ => pure (out, bucket, touched)
  | pos, rem + 1, out, bucket, touched =>
    if hpos : pos < P.size then do
      tick 2
      match P[pos] with
      | .static c =>
        let out' ← arrPush out (.static c)
        computePrevLoopM K P (pos + 1) rem out' bucket touched
      | .param x =>
        let ⟨prev1⟩ ← (arrRead bucket x.val).ulift
        tick 1
        let d := if prev1 = 0 then 0 else pos + 1 - prev1
        let out' ← arrPush out (.dist d)
        let ⟨bucket'⟩ ← (arrWrite bucket x.val (pos + 1)).ulift
        let touched' := if prev1 = 0 then x.val :: touched else touched
        computePrevLoopM K P (pos + 1) rem out' bucket' touched'
    else tick 1 >>= fun _ => pure (out, bucket, touched)

/-- Compute `prev(P)` in `O(m)` RAM steps using a reusable zeroed `K`-entry bucket array
(`main.tex:448-451`), restoring the bucket to all zeros before returning. -/
def computePrevM (K : ℕ) (P : Array (PSym (Fin K) β)) (bucket : Array ℕ) :
    CostM (Array (PrevSym β) × Array ℕ) := do
  let (out, b1, touched) ← computePrevLoopM K P 0 P.size #[] bucket []
  let ⟨b2⟩ ← (resetBucketM b1 touched).ulift
  pure (out, b2)

private theorem computePrevLoopM_spec [DecidableEq β] (K : ℕ) (P : Array (PSym (Fin K) β)) :
    ∀ (rem pos : ℕ) (out : Array (PrevSym β)) (bucket : Array ℕ) (touched : List ℕ),
      pos + rem = P.size →
      out.toList = prevEncode (P.toList.take pos) →
      bucket.size = K →
      (∀ x : Fin K, bucket[x.val]! = match lastParamPosBefore P.toList x pos with
        | none => 0 | some j => j + 1) →
      (∀ x : Fin K, bucket[x.val]! ≠ 0 → x.val ∈ touched) →
      touched.length ≤ pos →
      let res := computePrevLoopM K P pos rem out bucket touched
      res.val.1.toList = prevEncode P.toList ∧
      res.val.2.1.size = K ∧
      (∀ i, i < K → res.val.2.1[i]! ≠ 0 → i ∈ res.val.2.2) ∧
      res.val.2.2.length ≤ P.size ∧
      res.cost ≤ 6 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro pos out bucket touched hlen hout hsz _ htouch htl
    have hpos : pos = P.size := by omega
    subst hpos
    simp only [computePrevLoopM, CostM.val_bind, CostM.cost_bind, cost_tick,
      CostM.val_pure, CostM.cost_pure]
    have htk : P.toList.take P.size = P.toList := by simp
    refine ⟨by rwa [htk] at hout, hsz, fun i hi hne => htouch ⟨i, hi⟩ hne, htl, by omega⟩
  | succ rem ih =>
    intro pos out bucket touched hlen hout hsz hbk htouch htl
    have hpos_lt : pos < P.size := by omega
    have hpos_list : pos < P.toList.length := by simpa using hpos_lt
    have htake_succ : prevEncode (P.toList.take (pos + 1)) =
        prevEncode (P.toList.take pos) ++ [prevSymAt P.toList pos hpos_list] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [List.length_append, length_prevEncode, List.length_take] at hi2
        have hlen_t : (prevEncode (P.toList.take pos)).length = pos := by
          rw [length_prevEncode, List.length_take]; omega
        rcases Nat.lt_or_eq_of_le (show i ≤ pos by
            rw [length_prevEncode, List.length_take] at hi1; omega) with hilt | rfl
        · rw [List.getElem_append_left (by omega)]
          have htk := congrArg (fun l => l[i]?) (prevEncode_take (P.toList.take (pos + 1)) pos)
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ pos)] at htk
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_take_of_lt hilt,
            List.getElem?_eq_getElem hi1] at htk
          exact (Option.some.inj htk).symm
        · have hsub : i - (prevEncode (P.toList.take i)).length = 0 := by omega
          have hle_i : (prevEncode (P.toList.take i)).length ≤ i := by omega
          simp only [List.getElem_append_right hle_i, hsub, List.getElem_singleton]
          have htk := congrArg (fun l => l[i]?) (prevEncode_take P.toList (i + 1))
          rw [List.getElem?_eq_getElem hi1, List.getElem?_take_of_lt (Nat.lt_succ_self i),
            List.getElem?_eq_getElem (by rw [length_prevEncode]; exact hpos_list)] at htk
          rw [Option.some.inj htk, getElem_prevEncode]
    rw [computePrevLoopM, dite_eq_left_of_eq_true (eq_true hpos_lt)]
    have hread : P[pos] = P.toList[pos]'hpos_list := rfl
    cases hsym : P.toList[pos]'hpos_list with
    | static c =>
      have hread' : P[pos] = .static c := hread.trans hsym
      simp only [CostM.val_bind, CostM.cost_bind, cost_tick, hread', val_arrPush, cost_arrPush]
      have hout' : (out.push (.static c)).toList = prevEncode (P.toList.take (pos + 1)) := by
        rw [Array.toList_push, hout, htake_succ, prevSymAt_static _ _ hsym]
      have hbk' : ∀ y : Fin K, bucket[y.val]! =
          match lastParamPosBefore P.toList y (pos + 1) with
          | none => 0 | some j => j + 1 := by
        intro y
        rw [lastParamPosBefore_succ_of_ne hpos_list (by rw [hsym]; intro h; cases h)]
        exact hbk y
      have hrec := ih (pos + 1) (out.push (.static c)) bucket touched (by omega)
        hout' hsz hbk' htouch (by omega)
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
    | param x =>
      have hread' : P[pos] = .param x := hread.trans hsym
      have hrv : (arrRead bucket x.val).ulift.val.down = bucket[x.val]! := by
        rw [CostM.val_ulift, val_arrRead]
      have hwv : (arrWrite bucket x.val (pos + 1)).ulift.val.down =
          bucket.setIfInBounds x.val (pos + 1) := by
        rw [CostM.val_ulift, val_arrWrite]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.cost_ulift, cost_tick,
        cost_arrRead, val_arrPush, cost_arrPush, cost_arrWrite, hread']
      rw [hrv, hwv]
      set prev1 := bucket[x.val]!
      have hd_eq : (if prev1 = 0 then 0 else pos + 1 - prev1) =
          match lastParamPosBefore P.toList x pos with | none => 0 | some j => pos - j := by
        have hx := hbk x
        simp only [prev1, hx]
        cases lastParamPosBefore P.toList x pos with
        | none => simp
        | some j => simp
      have hout' : (out.push (.dist (if prev1 = 0 then 0 else pos + 1 - prev1))).toList =
          prevEncode (P.toList.take (pos + 1)) := by
        rw [Array.toList_push, hout, htake_succ, hd_eq]
        cases hlp : lastParamPosBefore P.toList x pos with
        | none => rw [prevSymAt_param_none _ _ hsym hlp]
        | some j => rw [prevSymAt_param_some _ _ hsym hlp]
      have hbk' : ∀ y : Fin K, (bucket.setIfInBounds x.val (pos + 1))[y.val]! =
          match lastParamPosBefore P.toList y (pos + 1) with
          | none => 0 | some j => j + 1 := by
        intro y
        have hy_lt : y.val < bucket.size := by omega
        rw [getElem!_pos _ _ (by simp [hsz])]
        by_cases hxy : y = x
        · subst hxy
          rw [Array.getElem_setIfInBounds_self (by simp [hsz]),
            lastParamPosBefore_succ_of_eq hpos_list hsym]
        · have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h.symm)
          rw [Array.getElem_setIfInBounds_ne (by simp [hsz]) hne]
          have hne_p : P.toList[pos]'hpos_list ≠ .param y := by
            rw [hsym]; intro h; cases h; exact hxy rfl
          rw [lastParamPosBefore_succ_of_ne hpos_list hne_p]
          simpa [getElem!_pos bucket y.val hy_lt] using hbk y
      have htouch' : ∀ y : Fin K, (bucket.setIfInBounds x.val (pos + 1))[y.val]! ≠ 0 →
          y.val ∈ (if prev1 = 0 then x.val :: touched else touched) := by
        intro y hne0
        by_cases hxy : y = x
        · subst hxy
          by_cases hp0 : prev1 = 0
          · simp [hp0]
          · simp only [hp0, ↓reduceIte]
            exact htouch y hp0
        · have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h.symm)
          have hy_lt : y.val < bucket.size := by omega
          rw [getElem!_pos _ _ (by simp [hsz]),
            Array.getElem_setIfInBounds_ne (by simp [hsz]) hne] at hne0
          have hmem := htouch y (by rwa [getElem!_pos bucket y.val hy_lt])
          split_ifs
          · exact List.mem_cons_of_mem _ hmem
          · exact hmem
      have htl' : (if prev1 = 0 then x.val :: touched else touched).length ≤ pos + 1 := by
        split_ifs
        · simp only [List.length_cons]; omega
        · omega
      have hrec := ih (pos + 1) _ (bucket.setIfInBounds x.val (pos + 1)) _ (by omega)
        hout' (by simp [hsz]) hbk' htouch' htl'
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      have hcost := hrec.2.2.2.2
      dsimp only [prev1] at hcost ⊢
      omega

/-- Exact specification of `computePrevM`: computes `prev(P)` in `≤ 8 * m + 2` steps and restores
the `O(|Π|)` bucket array to all zeros. -/
theorem computePrevM_spec [DecidableEq β] (K : ℕ) (P : Array (PSym (Fin K) β)) (bucket : Array ℕ)
    (hsz : bucket.size = K) (hzero : ∀ i, i < K → bucket[i]! = 0) :
    let res := computePrevM K P bucket
    res.val.1.toList = prevEncode P.toList ∧
    res.val.2.size = K ∧
    (∀ i, i < K → res.val.2[i]! = 0) ∧
    res.cost ≤ 8 * P.size + 2 := by
  have hloop := computePrevLoopM_spec K P P.size 0 #[] bucket [] (Nat.zero_add _)
    (by simp) hsz (fun x => by simp [lastParamPosBefore_zero, hzero x.val x.isLt])
    (fun x hne => absurd (hzero x.val x.isLt) hne) (le_refl 0)
  obtain ⟨hout, hb1_sz, hb1_touch, htl, hcost1⟩ := hloop
  have hres := resetBucketM_spec
    (computePrevLoopM K P 0 P.size #[] bucket []).val.2.1
    (computePrevLoopM K P 0 P.size #[] bucket []).val.2.2
  refine ⟨hout, ?_, ?_, ?_⟩
  · simp only [computePrevM, CostM.val_bind, CostM.val_ulift, CostM.val_pure]
    rw [hres.1, hb1_sz]
  · intro i hi
    simp only [computePrevM, CostM.val_bind, CostM.val_ulift, CostM.val_pure]
    by_cases hmem : i ∈ (computePrevLoopM K P 0 P.size #[] bucket []).val.2.2
    · exact hres.2.1 i (by omega) hmem
    · rw [hres.2.2.1 i (by omega) hmem]
      by_contra hne0
      exact hmem (hb1_touch i hi hne0)
  · simp only [computePrevM, CostM.cost_bind, CostM.cost_ulift, CostM.cost_pure]
    rw [hres.2.2.2]
    omega

/-- Forward pass for `computeSpeM` assigning `0, 1, ...` to distinct parameters in order of first
appearance (`bucket[x] = rank + 1`, or `0` if unseen). -/
private def computeSpeLoopM (K : ℕ) (P : Array (PSym (Fin K) β)) :
    ℕ → ℕ → ℕ → Array (PSym (Fin K) β) → Array ℕ → List ℕ →
    CostM (Array (PSym (Fin K) β) × Array ℕ × List ℕ)
  | _, 0, _, out, bucket, touched => tick 1 >>= fun _ => pure (out, bucket, touched)
  | pos, rem + 1, nextRk, out, bucket, touched =>
    if hpos : pos < P.size then do
      tick 2
      match P[pos] with
      | .static c =>
        let out' ← arrPush out (.static c)
        computeSpeLoopM K P (pos + 1) rem nextRk out' bucket touched
      | .param x =>
        let ⟨rk1⟩ ← (arrRead bucket x.val).ulift
        tick 1
        if rk1 = 0 then
          let out' ← arrPush out (.param ⟨nextRk % K, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
            intro h0; exact absurd x.isLt (by omega)))⟩)
          let ⟨bucket'⟩ ← (arrWrite bucket x.val (nextRk + 1)).ulift
          computeSpeLoopM K P (pos + 1) rem (nextRk + 1) out' bucket' (x.val :: touched)
        else
          let out' ← arrPush out (.param ⟨(rk1 - 1) % K, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
            intro h0; exact absurd x.isLt (by omega)))⟩)
          computeSpeLoopM K P (pos + 1) rem nextRk out' bucket touched
    else tick 1 >>= fun _ => pure (out, bucket, touched)

/-- Compute `spe(P)` in `O(m)` RAM steps using a reusable zeroed `K`-entry bucket array
(`main.tex:452-454`), restoring the bucket to all zeros before returning. -/
def computeSpeM (K : ℕ) (P : Array (PSym (Fin K) β)) (bucket : Array ℕ) :
    CostM (Array (PSym (Fin K) β) × Array ℕ) := do
  let (out, b1, touched) ← computeSpeLoopM K P 0 P.size 0 #[] bucket []
  let ⟨b2⟩ ← (resetBucketM b1 touched).ulift
  pure (out, b2)

private theorem idxOf_append_singleton_of_not_mem {γ : Type*} [DecidableEq γ]
    {l : List γ} {x : γ} (hx : x ∉ l) : (l ++ [x]).idxOf x = l.length := by
  induction l with
  | nil => simp
  | cons a as iha =>
    have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
    have hxas : x ∉ as := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr hax,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, iha hxas]

private theorem idxOf_append_of_mem {γ : Type*} [DecidableEq γ]
    {l r : List γ} {y : γ} (hy : y ∈ l) : (l ++ r).idxOf y = l.idxOf y := by
  induction l with
  | nil => cases hy
  | cons a as iha =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hay : a == y
    · simp [hay]
    · have hyas : y ∈ as := by
        rcases List.mem_cons.mp hy with rfl | h
        · simp at hay
        · exact h
      simp [hay, iha hyas]

private theorem distinctParamsInOrder_nil (K : ℕ) :
    distinctParamsInOrder (α := Fin K) (β := β) [] = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hx => by cases mem_distinctParamsInOrder_iff.mp hx

private theorem speEncode_take_succ (K : ℕ) (P : List (PSym (Fin K) β))
    {pos : ℕ} (hpos : pos < P.length) :
    speEncode (P.take (pos + 1)) =
      speEncode (P.take pos) ++
        [match P[pos] with
         | .static c => .static c
         | .param x =>
           let ord := distinctParamsInOrder (P.take pos)
           if h : x ∈ ord then
             .param ⟨ord.idxOf x, lt_of_lt_of_le (List.idxOf_lt_length_of_mem h)
               (by simpa using distinctParamsInOrder_length_le_card (P.take pos))⟩
           else
             .param ⟨ord.length, by
               have hnd : (x :: ord).Nodup := List.nodup_cons.mpr ⟨h, nodup_distinctParamsInOrder _⟩
               have hle : (x :: ord).length ≤ Fintype.card (Fin K) := by
                 rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
               simp at hle; omega⟩] := by
  have hlen_l : (speEncode (P.take (pos + 1))).length = pos + 1 := by
    rw [length_speEncode, List.length_take]; omega
  have hlen_r : (speEncode (P.take pos)).length = pos := by
    rw [length_speEncode, List.length_take]; omega
  apply List.ext_getElem
  · simp [hlen_l, hlen_r]
  · intro i hi1 hi2
    rcases Nat.lt_or_eq_of_le (show i ≤ pos by omega) with hilt | rfl
    · rw [List.getElem_append_left (by omega)]
      have htk := congrArg (fun l => l[i]?) (speEncode_take (P.take (pos + 1)) pos)
      rw [List.take_take, Nat.min_eq_left (Nat.le_succ pos)] at htk
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_take_of_lt hilt,
        List.getElem?_eq_getElem hi1] at htk
      exact (Option.some.inj htk).symm
    · have hsub : i - (speEncode (P.take i)).length = 0 := by omega
      simp only [List.getElem_append_right (by omega : (speEncode (P.take i)).length ≤ i),
        hsub, List.getElem_singleton]
      have htk_len : i < (P.take (i + 1)).length := by rw [List.length_take]; omega
      have hget : (P.take (i + 1))[i]'htk_len = P[i]'hpos := by rw [List.getElem_take]
      cases hsym : P[i]'hpos with
      | static c =>
        exact getElem_speEncode_static (P.take (i + 1)) htk_len (hget.trans hsym)
      | param x =>
        obtain ⟨hidx_lt, hspe⟩ := getElem_speEncode_param (P.take (i + 1)) htk_len (hget.trans hsym)
        rw [hspe, nthParam_fin]
        have hord_eq : distinctParamsInOrder (P.take (i + 1)) =
            let ord := distinctParamsInOrder (P.take i)
            if x ∈ ord then ord else ord ++ [x] := by
          rw [List.take_succ_eq_append_getElem hpos, hsym]
          exact distinctParamsInOrder_append_param (P.take i) x
        set ord := distinctParamsInOrder (P.take i)
        by_cases hx : x ∈ ord
        · have hord' : distinctParamsInOrder (P.take (i + 1)) = ord := by
            simpa [ord, hx] using hord_eq
          dsimp only [ord] at hx hord' ⊢
          simp only [hx, ↓reduceDIte, hord']
        · have hord' : distinctParamsInOrder (P.take (i + 1)) = ord ++ [x] := by
            simpa [ord, hx] using hord_eq
          have hidx_eq : (ord ++ [x]).idxOf x = ord.length :=
            idxOf_append_singleton_of_not_mem hx
          dsimp only [ord] at hx hord' hidx_eq ⊢
          simp only [hx, ↓reduceDIte, hord', hidx_eq]

private theorem computeSpeLoopM_spec (K : ℕ) (P : Array (PSym (Fin K) β)) :
    ∀ (rem pos nextRk : ℕ) (out : Array (PSym (Fin K) β)) (bucket : Array ℕ)
      (touched : List ℕ),
      pos + rem = P.size →
      out.toList = speEncode (P.toList.take pos) →
      nextRk = (distinctParamsInOrder (P.toList.take pos)).length →
      bucket.size = K →
      (∀ x : Fin K, bucket[x.val]! =
        if x ∈ distinctParamsInOrder (P.toList.take pos) then
          (distinctParamsInOrder (P.toList.take pos)).idxOf x + 1
        else 0) →
      (∀ x : Fin K, bucket[x.val]! ≠ 0 → x.val ∈ touched) →
      touched.length ≤ pos →
      let res := computeSpeLoopM K P pos rem nextRk out bucket touched
      res.val.1.toList = speEncode P.toList ∧
      res.val.2.1.size = K ∧
      (∀ i, i < K → res.val.2.1[i]! ≠ 0 → i ∈ res.val.2.2) ∧
      res.val.2.2.length ≤ P.size ∧
      res.cost ≤ 6 * rem + 1 := by
  intro rem
  induction rem with
  | zero =>
    intro pos nextRk out bucket touched hlen hout _ hsz _ htouch htl
    have hpos : pos = P.size := by omega
    subst hpos
    simp only [computeSpeLoopM, CostM.val_bind, CostM.cost_bind, cost_tick,
      CostM.val_pure, CostM.cost_pure]
    have htk : P.toList.take P.size = P.toList := by simp
    refine ⟨by rwa [htk] at hout, hsz, fun i hi hne => htouch ⟨i, hi⟩ hne, htl, by omega⟩
  | succ rem ih =>
    intro pos nextRk out bucket touched hlen hout hnr hsz hbk htouch htl
    have hpos_lt : pos < P.size := by omega
    have hpos_list : pos < P.toList.length := by simpa using hpos_lt
    have hread : P[pos] = P.toList[pos]'hpos_list := rfl
    rw [computeSpeLoopM, dite_eq_left_of_eq_true (eq_true hpos_lt)]
    set ord := distinctParamsInOrder (P.toList.take pos)
    have hord_succ : distinctParamsInOrder (P.toList.take (pos + 1)) =
        match P.toList[pos]'hpos_list with
        | .static _ => ord
        | .param x => if x ∈ ord then ord else ord ++ [x] := by
      rw [List.take_succ_eq_append_getElem hpos_list]
      cases P.toList[pos]'hpos_list with
      | static c => exact distinctParamsInOrder_append_static _ c
      | param x => exact distinctParamsInOrder_append_param _ x
    cases hsym : P.toList[pos]'hpos_list with
    | static c =>
      have hread' : P[pos] = .static c := hread.trans hsym
      rw [hsym] at hord_succ
      simp only [CostM.val_bind, CostM.cost_bind, cost_tick, hread', val_arrPush, cost_arrPush]
      have hout' : (out.push (.static c)).toList = speEncode (P.toList.take (pos + 1)) := by
        rw [Array.toList_push, hout, speEncode_take_succ K P.toList hpos_list, hsym]
      have hrec := ih (pos + 1) nextRk (out.push (.static c)) bucket touched (by omega)
        hout' (by rw [hord_succ]; exact hnr) hsz (by rw [hord_succ]; exact hbk) htouch (by omega)
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
    | param x =>
      have hread' : P[pos] = .param x := hread.trans hsym
      rw [hsym] at hord_succ
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_ulift, CostM.cost_ulift, cost_tick,
        val_arrRead, cost_arrRead, hread']
      by_cases hx : x ∈ ord
      · have hbk_x : bucket[x.val]! = ord.idxOf x + 1 := by simpa [ord, hx] using hbk x
        have hidx_lt : ord.idxOf x < K := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hx)
          (by simpa using distinctParamsInOrder_length_le_card (P.toList.take pos))
        simp only [hbk_x, Nat.add_one_ne_zero, ↓reduceIte, CostM.val_bind, CostM.cost_bind,
          val_arrPush, cost_arrPush, Nat.add_sub_cancel, Nat.mod_eq_of_lt hidx_lt]
        have hout' : (out.push (.param ⟨ord.idxOf x, hidx_lt⟩)).toList =
            speEncode (P.toList.take (pos + 1)) := by
          rw [Array.toList_push, hout, speEncode_take_succ K P.toList hpos_list, hsym]
          simp [ord, hx]
        have hord' : distinctParamsInOrder (P.toList.take (pos + 1)) = ord := by
          simpa [hx] using hord_succ
        have hrec := ih (pos + 1) nextRk _ bucket touched (by omega)
          hout' (by rw [hord']; exact hnr) hsz (by rw [hord']; exact hbk) htouch (by omega)
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩
      · have hbk_x : bucket[x.val]! = 0 := by simpa [ord, hx] using hbk x
        have hnr_lt : nextRk < K := by
          have hnd : (x :: ord).Nodup := List.nodup_cons.mpr ⟨hx, nodup_distinctParamsInOrder _⟩
          have hle : (x :: ord).length ≤ Fintype.card (Fin K) := by
            rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
          simp at hle; omega
        simp only [hbk_x, ↓reduceIte, CostM.val_bind, CostM.cost_bind, CostM.val_ulift,
          CostM.cost_ulift, val_arrPush, cost_arrPush, val_arrWrite, cost_arrWrite,
          Nat.mod_eq_of_lt hnr_lt]
        have hout' : (out.push (.param ⟨nextRk, hnr_lt⟩)).toList =
            speEncode (P.toList.take (pos + 1)) := by
          rw [Array.toList_push, hout, speEncode_take_succ K P.toList hpos_list, hsym]
          simp [ord, hx, hnr]
        have hord' : distinctParamsInOrder (P.toList.take (pos + 1)) = ord ++ [x] := by
          simpa [hx] using hord_succ
        have hbk' : ∀ y : Fin K, (bucket.setIfInBounds x.val (nextRk + 1))[y.val]! =
            if y ∈ distinctParamsInOrder (P.toList.take (pos + 1)) then
              (distinctParamsInOrder (P.toList.take (pos + 1))).idxOf y + 1
            else 0 := by
          intro y
          rw [hord']
          have hy_lt : y.val < bucket.size := by omega
          rw [getElem!_pos _ _ (by simp [hsz])]
          by_cases hxy : y = x
          · subst hxy
            rw [Array.getElem_setIfInBounds_self (by simp [hsz])]
            simp [idxOf_append_singleton_of_not_mem hx, hnr]
          · have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h.symm)
            rw [Array.getElem_setIfInBounds_ne (by simp [hsz]) hne]
            have hby := hbk y
            rw [getElem!_pos bucket y.val hy_lt] at hby
            rw [hby]
            by_cases hy : y ∈ ord
            · simp [hy, idxOf_append_of_mem hy]
            · have hynot : y ∉ ord ++ [x] := by simp [hy, hxy]
              simp [hy, hynot]
        have htouch' : ∀ y : Fin K, (bucket.setIfInBounds x.val (nextRk + 1))[y.val]! ≠ 0 →
            y.val ∈ x.val :: touched := by
          intro y hne0
          by_cases hxy : y = x
          · subst hxy; exact List.mem_cons_self
          · have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h.symm)
            have hy_lt : y.val < bucket.size := by omega
            rw [getElem!_pos _ _ (by simp [hsz]),
              Array.getElem_setIfInBounds_ne (by simp [hsz]) hne] at hne0
            exact List.mem_cons_of_mem _ (htouch y (by rwa [getElem!_pos bucket y.val hy_lt]))
        have hrec := ih (pos + 1) (nextRk + 1) _ (bucket.setIfInBounds x.val (nextRk + 1))
          (x.val :: touched) (by omega) hout' (by simp [hord', hnr]) (by simp [hsz])
          hbk' htouch' (by simp; omega)
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by have := hrec.2.2.2.2; omega⟩

/-- Exact specification of `computeSpeM`: computes `spe(P)` in `≤ 8 * m + 2` steps and restores
the `O(|Π|)` bucket array to all zeros. -/
theorem computeSpeM_spec (K : ℕ) (P : Array (PSym (Fin K) β)) (bucket : Array ℕ)
    (hsz : bucket.size = K) (hzero : ∀ i, i < K → bucket[i]! = 0) :
    let res := computeSpeM K P bucket
    res.val.1.toList = speEncode P.toList ∧
    res.val.2.size = K ∧
    (∀ i, i < K → res.val.2[i]! = 0) ∧
    res.cost ≤ 8 * P.size + 2 := by
  have hloop := computeSpeLoopM_spec K P P.size 0 0 #[] bucket [] (Nat.zero_add _)
    (by simp) (by simp [distinctParamsInOrder_nil]) hsz
    (fun x => by simp [distinctParamsInOrder_nil, hzero x.val x.isLt])
    (fun x hne => absurd (hzero x.val x.isLt) hne) (le_refl 0)
  obtain ⟨hout, hb1_sz, hb1_touch, htl, hcost1⟩ := hloop
  have hres := resetBucketM_spec
    (computeSpeLoopM K P 0 P.size 0 #[] bucket []).val.2.1
    (computeSpeLoopM K P 0 P.size 0 #[] bucket []).val.2.2
  refine ⟨hout, ?_, ?_, ?_⟩
  · simp only [computeSpeM, CostM.val_bind, CostM.val_ulift, CostM.val_pure]
    rw [hres.1, hb1_sz]
  · intro i hi
    simp only [computeSpeM, CostM.val_bind, CostM.val_ulift, CostM.val_pure]
    by_cases hmem : i ∈ (computeSpeLoopM K P 0 P.size 0 #[] bucket []).val.2.2
    · exact hres.2.1 i (by omega) hmem
    · rw [hres.2.2.1 i (by omega) hmem]
      by_contra hne0
      exact hmem (hb1_touch i hi hne0)
  · simp only [computeSpeM, CostM.cost_bind, CostM.cost_ulift, CostM.cost_pure]
    rw [hres.2.2.2]
    omega

end PatternEncoders

end Papers.arxiv_2012_10092
