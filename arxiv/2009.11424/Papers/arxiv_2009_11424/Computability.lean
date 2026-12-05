module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anggha Nugraha, Maarten McKubre-Jordens,
   Hannes Diener, "Na\"ive Infinitesimal Analysis: Its Construction and Its Properties",
   arXiv:2009.11424, https://arxiv.org/abs/2009.11424. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11424.ComputabilityRzl
import Mathlib.Data.List.GetD

/-!
# Non-Continuity and Non-Computability in $\mathbb{R}^{Z_<}$

This module formalizes the non-computability results from Section 6.1 of the paper on top of the
canonical Type-2 representations `Computability.cauchyRepReal` and `rzlRep`:

- General discontinuity criteria at `0` for real-valued and Boolean-valued maps on
  `Computability.cauchyRepReal`.
- Type-2 computability of coordinate projection `coeff · z`, real embedding `ofReal`, and real
  absolute value `abs : ℝ → ℝ`.
- Non-continuity and non-computability of multiplicative inversion on nonzero elements, absolute
  value, and strict order comparison on distinct pairs in $\mathbb{R}^{Z_<}$ (Remarks 6.11–6.14).
- Contrast with the Type-2 computability of strict order comparison on distinct real numbers.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_11424

open Computability Weihrauch

/-! ### Private Combinators for Rational Encoding and Bounded Search -/

private abbrev encodeRatNC (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRatNC (q : ℚ) : Denumerable.ofNat ℚ (encodeRatNC q) = q :=
  Denumerable.ofNat_encode q

private def ratLtBoolNC (p : ℚ × ℚ) : Bool := decide (p.1 < p.2)

private theorem computable_ratLtBoolNC : Computable ratLtBoolNC := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  refine hf.of_eq fun p ↦ ?_
  have h : (p.1 < p.2) = (f p = true) := congrFun hfeq p
  cases hfp : f p <;> simp [ratLtBoolNC, h, hfp]

private theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.lt_two_pow_self.le

private theorem mem_cauchyRepReal_of_abs_sub_le {p : ℕ → ℕ} {a : ℝ}
    (h : ∀ m : ℕ, |a - (Denumerable.ofNat ℚ (p m) : ℝ)| ≤ (2 : ℝ) ^ (-(m + 1 : ℤ))) :
    a ∈ Computability.cauchyRepReal p := by
  rw [mem_cauchyRepReal_iff]
  refine ⟨isRapidCauchyRat_iff.mpr fun m n hmn ↦ ?_, ?_⟩
  · have hm := h m
    have hn := h n
    have hpow : (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have htri : |(Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p n) : ℝ)| ≤
        |a - (Denumerable.ofNat ℚ (p m) : ℝ)| + |a - (Denumerable.ofNat ℚ (p n) : ℝ)| := by
      calc |(Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p n) : ℝ)|
          = |(a - (Denumerable.ofNat ℚ (p n) : ℝ)) - (a - (Denumerable.ofNat ℚ (p m) : ℝ))| := by
            ring_nf
        _ ≤ _ := abs_sub _ _
        _ = _ := add_comm _ _
    have hsum : (2 : ℝ) ^ (-(m + 1 : ℤ)) + (2 : ℝ) ^ (-(m + 1 : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [← two_mul, show (-(m + 1 : ℤ)) = -(m : ℤ) + (-1) by omega,
        zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := h n
    have h2 : (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
      rw [zpow_neg, zpow_natCast, ← one_div, div_lt_iff₀ (by positivity)]
      have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hpow := nat_le_two_pow n
      nlinarith
    linarith

private def firstSat {α : Type*} (p : α → ℕ → Bool) (a : α) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match firstSat p a n with
    | some j => some j
    | none => if p a n then some n else none

private theorem computable_firstSat {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) : Computable₂ (firstSat p) := by
  have hsome : Computable₂ fun (_ : (α × ℕ) × (ℕ × Option ℕ)) (j : ℕ) ↦ some j :=
    Computable₂.mk <| Computable.option_some.comp Computable.snd
  have hstep := Computable.option_casesOn (Computable.snd.comp Computable.snd)
    (Computable.cond (hp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))
      (Computable.option_some.comp (Computable.fst.comp Computable.snd))
      (Computable.const none))
    hsome
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const none) hstep.to₂
  refine Computable₂.mk <| hrec.of_eq fun ⟨a, n⟩ ↦ ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [firstSat, ih]
    cases firstSat p a n <;> simp

private theorem firstSat_eq_some_spec {α : Type*} {p : α → ℕ → Bool} {a : α} {n j : ℕ}
    (h : firstSat p a n = some j) : j < n ∧ p a j = true := by
  induction n with
  | zero => simp [firstSat] at h
  | succ n ih =>
    simp only [firstSat] at h
    cases hprev : firstSat p a n with
    | some j' =>
      rw [hprev] at h
      obtain rfl := Option.some.inj h
      obtain ⟨hlt, hp⟩ := ih hprev
      exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
    | none =>
      rw [hprev] at h
      split_ifs at h with hpn
      · obtain rfl := Option.some.inj h
        exact ⟨Nat.lt_succ_self n, hpn⟩

private theorem firstSat_isSome_of_exists {α : Type*} {p : α → ℕ → Bool} {a : α} {n j : ℕ}
    (hj : j < n) (hp : p a j = true) : ∃ i : ℕ, firstSat p a n = some i := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases hprev : firstSat p a n with
    | some i => exact ⟨i, by simp [firstSat, hprev]⟩
    | none =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · obtain ⟨i, hi⟩ := ih hlt
        rw [hprev] at hi; simp at hi
      · exact ⟨j, by simp [firstSat, hprev, hp]⟩

private theorem firstSat_mono {α : Type*} {p : α → ℕ → Bool} {a b : α} {m n j : ℕ}
    (hmn : m ≤ n) (heq : ∀ i < m, p b i = p a i) (h : firstSat p a m = some j) :
    firstSat p b n = some j := by
  have hsame : firstSat p b m = some j := by
    suffices ∀ k ≤ m, firstSat p b k = firstSat p a k from (this m le_rfl).trans h
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [firstSat, ih (Nat.le_of_succ_le hk), heq k (Nat.lt_of_succ_le hk)]
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact hsame
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hmn with hle | rfl
    · simp [firstSat, ih hle]
    · exact hsame

/-! ### Non-Continuity and Non-Computability in `Rzl` -/

private theorem exists_perturbed_zero_name (m : ℕ) :
    ∃ (a : ℝ) (p' : ℕ → ℕ), 0 < a ∧
      p' ∈ PiNat.cylinder (fun _ ↦ encodeRatNC (0 : ℚ)) m ∧
      a ∈ Computability.cauchyRepReal p' := by
  set a : ℝ := (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ))
  have ha_pos : 0 < a := zpow_pos (by norm_num) _
  let p' : ℕ → ℕ := fun i ↦
    if i < m then encodeRatNC (0 : ℚ) else encodeRatNC ((2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ)))
  refine ⟨a, p', ha_pos, fun i hi ↦ by simp [p', hi], ?_⟩
  apply mem_cauchyRepReal_of_abs_sub_le
  intro i
  by_cases hi : i < m
  · simp only [p', hi, ↓reduceIte, ofNat_encodeRatNC, Rat.cast_zero, sub_zero, abs_of_pos ha_pos]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · simp only [p', hi, ↓reduceIte, ofNat_encodeRatNC, Rat.cast_zpow, Rat.cast_ofNat]
    have ha_eq : a = (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) := rfl
    rw [ha_eq, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num) _

/-- A real function with a jump discontinuity at `0` is not Type-2 continuous on `cauchyRepReal`.
-/
theorem not_isContinuousMap_real_step_at_zero {f : ℝ → ℝ} {y₀ y₁ : ℝ}
    (hne : y₀ ≠ y₁) (h0 : f 0 = y₀) (hpos : ∀ a : ℝ, 0 < a → f a = y₁) :
    ¬ Computability.IsContinuousMap
      Computability.cauchyRepReal Computability.cauchyRepReal (f : ℝ →. ℝ) := by
  rw [isContinuousMap_iff]
  rintro ⟨F, hF_cont, hF_real⟩
  let p : ℕ → ℕ := fun _ ↦ encodeRatNC (0 : ℚ)
  have hp0 : (0 : ℝ) ∈ cauchyRepReal p := mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
    simp only [p, ofNat_encodeRatNC, Rat.cast_zero, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num) _
  obtain ⟨q, hqF, hqy₀⟩ := isRealizer_lift_iff.mp hF_real hp0
  rw [h0] at hqy₀
  have hdist : 0 < |y₀ - y₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / |y₀ - y₁|)
  have h2k : (2 : ℝ) ^ (-(k : ℤ)) < |y₀ - y₁| / 2 := by
    rw [zpow_neg, zpow_natCast, ← one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hk' : 4 < (k : ℝ) * |y₀ - y₁| := (div_lt_iff₀ hdist).mp hk
    have hle := nat_le_two_pow k
    nlinarith
  obtain ⟨m, hm⟩ := hF_cont.exists_cylinder_eq_of_mem hqF (k + 1)
  obtain ⟨a, p', ha_pos, hp'_cyl, hp'_mem⟩ := exists_perturbed_zero_name m
  obtain ⟨q', hq'F, hq'y₁⟩ := isRealizer_lift_iff.mp hF_real hp'_mem
  rw [hpos a ha_pos] at hq'y₁
  have hqk : q' k = q k := hm p' hp'_cyl q' hq'F k (Nat.lt_succ_self k)
  have h1 := abs_sub_ofNat_le_of_mem_cauchyRepReal hqy₀ k
  have h2 := abs_sub_ofNat_le_of_mem_cauchyRepReal hq'y₁ k
  rw [hqk] at h2
  have htri : |y₀ - y₁| ≤ |y₀ - (Denumerable.ofNat ℚ (q k) : ℝ)| +
      |y₁ - (Denumerable.ofNat ℚ (q k) : ℝ)| := by
    calc |y₀ - y₁| = |(y₀ - (Denumerable.ofNat ℚ (q k) : ℝ)) -
            (y₁ - (Denumerable.ofNat ℚ (q k) : ℝ))| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

private theorem not_isContinuousMap_real_bool_at_zero_gen {f : ℝ → Bool} {b₀ b₁ : Bool}
    (hne : b₀ ≠ b₁) (h0 : f 0 = b₀) (hpos : ∀ a : ℝ, 0 < a → f a = b₁) :
    ¬ Computability.IsContinuousMap
      Computability.cauchyRepReal Weihrauch.Representation.bool (f : ℝ →. Bool) := by
  rw [isContinuousMap_iff]
  rintro ⟨F, hF_cont, hF_real⟩
  let p : ℕ → ℕ := fun _ ↦ encodeRatNC (0 : ℚ)
  have hp0 : (0 : ℝ) ∈ cauchyRepReal p := mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
    simp only [p, ofNat_encodeRatNC, Rat.cast_zero, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num) _
  obtain ⟨q, hqF, hqb₀⟩ := isRealizer_lift_iff.mp hF_real hp0
  rw [h0] at hqb₀
  obtain ⟨m, hm⟩ := hF_cont.exists_cylinder_eq_of_mem hqF 1
  obtain ⟨a, p', ha_pos, hp'_cyl, hp'_mem⟩ := exists_perturbed_zero_name m
  obtain ⟨q', hq'F, hq'b₁⟩ := isRealizer_lift_iff.mp hF_real hp'_mem
  rw [hpos a ha_pos] at hq'b₁
  have hq0 : q' 0 = q 0 := hm p' hp'_cyl q' hq'F 0 Nat.one_pos
  rw [Representation.mem_bool_iff] at hqb₀ hq'b₁
  rw [hq0] at hq'b₁
  rcases hqb₀ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases hq'b₁ with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
    simp_all

/-- A Boolean-valued function on `ℝ` sending `0 ↦ false` and positive reals to `true` is not
Type-2 continuous. -/
theorem not_isContinuousMap_real_bool_at_zero {f : ℝ → Bool}
    (h0 : f 0 = false) (hpos : ∀ a : ℝ, 0 < a → f a = true) :
    ¬ Computability.IsContinuousMap
      Computability.cauchyRepReal Weihrauch.Representation.bool (f : ℝ →. Bool) :=
  not_isContinuousMap_real_bool_at_zero_gen Bool.false_ne_true h0 hpos

/-- A Boolean-valued function on `ℝ` sending `0 ↦ true` and positive reals to `false` is not
Type-2 continuous. -/
theorem not_isContinuousMap_real_bool_at_zero' {f : ℝ → Bool}
    (h0 : f 0 = true) (hpos : ∀ a : ℝ, 0 < a → f a = false) :
    ¬ Computability.IsContinuousMap
      Computability.cauchyRepReal Weihrauch.Representation.bool (f : ℝ →. Bool) :=
  not_isContinuousMap_real_bool_at_zero_gen (by decide : true ≠ false) h0 hpos

/-- Coordinate projection `x ↦ coeff x z` is `(rzlRep, cauchyRepReal)`-computable for every `z`.
-/
theorem isComputableMap_coeff (z : ℤ) :
    Computability.IsComputableMap rzlRep Computability.cauchyRepReal
      (((fun x : Rzl ↦ coeff x z) : Rzl → ℝ) : _ →. _) := by
  let req : List ℕ → ℕ → ℕ := fun w m ↦
    let k := w.getD 0 0
    if z < -(k : ℤ) then 1 else Nat.pair (z + (k : ℤ)).toNat m + 2
  let out : List ℕ → ℕ → ℕ := fun w m ↦
    let k := w.getD 0 0
    if z < -(k : ℤ) then encodeRatNC (0 : ℚ)
    else w.getD (Nat.pair (z + (k : ℤ)).toNat m + 1) 0
  let F : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦
    let k := p 0
    if z < -(k : ℤ) then encodeRatNC (0 : ℚ)
    else p (Nat.pair (z + (k : ℤ)).toNat m + 1)
  have hk : Computable fun q : List ℕ × ℕ ↦ q.1.getD 0 0 :=
    (Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0)
  have hcond : Computable fun q : List ℕ × ℕ ↦ decide (z < -(q.1.getD 0 0 : ℤ)) := by
    have hnat : Computable fun q : List ℕ × ℕ ↦ decide (q.1.getD 0 0 < (-z).toNat) :=
      Primrec.nat_lt.decide.to_comp.comp hk (Computable.const (-z).toNat)
    refine hnat.of_eq fun q ↦ ?_
    simp only [decide_eq_decide]; omega
  have htoNat : Computable fun q : List ℕ × ℕ ↦ (z + (q.1.getD 0 0 : ℤ)).toNat := by
    cases z with
    | ofNat a =>
      exact (Primrec.nat_add.to_comp.comp (Computable.const a) hk).of_eq fun q ↦ by
        simp; omega
    | negSucc a =>
      exact (Primrec.nat_sub.to_comp.comp hk (Computable.const (a + 1))).of_eq fun q ↦ by
        omega
  have hidx : Computable fun q : List ℕ × ℕ ↦
      Nat.pair (z + (q.1.getD 0 0 : ℤ)).toNat q.2 + 1 :=
    Computable.succ.comp (Primrec₂.natPair.to_comp.comp htoNat Computable.snd)
  have hreq_comp : Computable₂ req :=
    Computable₂.mk <| (Computable.cond hcond (Computable.const 1)
      (Computable.succ.comp hidx)).of_eq fun ⟨w, m⟩ ↦ by simp [req, Bool.cond_eq_ite]
  have hout_comp : Computable₂ out :=
    Computable₂.mk <| (Computable.cond hcond (Computable.const (encodeRatNC (0 : ℚ)))
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hidx)).of_eq
      fun ⟨w, m⟩ ↦ by simp [out, Bool.cond_eq_ite]
  have hgetD_pref : ∀ ⦃u v : List ℕ⦄ ⦃i : ℕ⦄, u <+: v → i < u.length →
      v.getD i 0 = u.getD i 0 := fun u v i huv hi ↦ by
    have hlen := huv.length_le
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega), huv.getElem hi]
  have hF_comp : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) := by
    refine IsType2Computable.of_req_out hreq_comp hout_comp ?_ ?_ ?_
    · intro u v m huv hle
      have h1 : 0 < u.length := by dsimp only [req] at hle; split_ifs at hle <;> omega
      simp only [req, hgetD_pref huv h1]
    · intro u v m huv hle
      have h1 : 0 < u.length := by dsimp only [req] at hle; split_ifs at hle <;> omega
      have h0 := hgetD_pref huv h1
      dsimp only [req] at hle
      simp only [out, h0]
      split_ifs with hz
      · rfl
      · simp only [hz, ↓reduceIte] at hle
        exact hgetD_pref huv (by omega)
    · intro p m
      by_cases hz : z < -(p 0 : ℤ)
      · refine ⟨1, ?_, ?_⟩
        · simp only [req, getD_prefixWord p (show 0 < 1 by omega) 0, hz, ↓reduceIte, le_refl]
        · simp only [out, F, getD_prefixWord p (show 0 < 1 by omega) 0, hz, ↓reduceIte]
      · set N := Nat.pair (z + (p 0 : ℤ)).toNat m + 2
        refine ⟨N, ?_, ?_⟩
        · simp only [req, getD_prefixWord p (show 0 < N by omega) 0, hz, ↓reduceIte, N, le_refl]
        · simp only [out, F, getD_prefixWord p (show 0 < N by omega) 0,
            getD_prefixWord p (show Nat.pair (z + (p 0 : ℤ)).toNat m + 1 < N by omega) 0, hz,
            ↓reduceIte]
  rw [isComputableMap_iff]
  refine ⟨fun p ↦ Part.some (F p), hF_comp, isRealizer_lift_iff.mpr fun p x hx ↦ ?_⟩
  refine ⟨F p, Part.mem_some (F p), ?_⟩
  rw [mem_rzlRep_iff] at hx
  by_cases hz : z < -(p 0 : ℤ)
  · rw [hx.1 z hz]
    apply mem_cauchyRepReal_of_abs_sub_le
    intro m
    simp only [F, hz, ↓reduceIte, ofNat_encodeRatNC, Rat.cast_zero, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num) _
  · have heq : F p = unpairSeq (tailSeq p) (z + (p 0 : ℤ)).toNat := by
      funext m; simp [F, hz, unpairSeq_apply, tailSeq_apply]
    rw [heq]
    have hz_eq : ((z + (p 0 : ℤ)).toNat : ℤ) - (p 0 : ℤ) = z := by omega
    have h := hx.2 (z + (p 0 : ℤ)).toNat
    rwa [hz_eq] at h

/-- Embedding `ofReal : ℝ → Rzl` is `(cauchyRepReal, rzlRep)`-computable. -/
theorem isComputableMap_ofReal :
    Computability.IsComputableMap Computability.cauchyRepReal rzlRep
      ((ofReal : ℝ → Rzl) : _ →. _) := by
  let req : List ℕ → ℕ → ℕ := fun _ j ↦
    match j with
    | 0 => 0
    | t + 1 => if t.unpair.1 = 0 then t.unpair.2 + 1 else 0
  let out : List ℕ → ℕ → ℕ := fun w j ↦
    match j with
    | 0 => 0
    | t + 1 => if t.unpair.1 = 0 then w.getD t.unpair.2 0 else encodeRatNC (0 : ℚ)
  let F : (ℕ → ℕ) → ℕ → ℕ := fun p j ↦
    match j with
    | 0 => 0
    | t + 1 => if t.unpair.1 = 0 then p t.unpair.2 else encodeRatNC (0 : ℚ)
  have hzero : Computable fun q : List ℕ × ℕ ↦ decide (q.2 = 0) :=
    Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0)
  have ht : Computable fun q : List ℕ × ℕ ↦ q.2 - 1 :=
    Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)
  have ht1 : Computable fun q : List ℕ × ℕ ↦ (q.2 - 1).unpair.1 :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp ht)
  have ht2 : Computable fun q : List ℕ × ℕ ↦ (q.2 - 1).unpair.2 :=
    Computable.snd.comp (Primrec.unpair.to_comp.comp ht)
  have ht1z : Computable fun q : List ℕ × ℕ ↦ decide ((q.2 - 1).unpair.1 = 0) :=
    Primrec.eq.decide.to_comp.comp ht1 (Computable.const 0)
  have hreq_comp : Computable₂ req := by
    have hsucc : Computable fun q : List ℕ × ℕ ↦
        if (q.2 - 1).unpair.1 = 0 then (q.2 - 1).unpair.2 + 1 else 0 :=
      (Computable.cond ht1z (Computable.succ.comp ht2) (Computable.const 0)).of_eq fun _ ↦ by
        simp [Bool.cond_eq_ite]
    exact Computable₂.mk <| (Computable.cond hzero (Computable.const 0) hsucc).of_eq
      fun ⟨w, j⟩ ↦ by cases j <;> simp [req]
  have hout_comp : Computable₂ out := by
    have hsucc : Computable fun q : List ℕ × ℕ ↦
        if (q.2 - 1).unpair.1 = 0 then q.1.getD (q.2 - 1).unpair.2 0 else encodeRatNC (0 : ℚ) :=
      (Computable.cond ht1z
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst ht2)
        (Computable.const (encodeRatNC (0 : ℚ)))).of_eq fun _ ↦ by simp [Bool.cond_eq_ite]
    exact Computable₂.mk <| (Computable.cond hzero (Computable.const 0) hsucc).of_eq
      fun ⟨w, j⟩ ↦ by cases j <;> simp [out]
  have hF_comp : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) := by
    refine IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl) ?_ ?_
    · intro u v j huv hle
      cases j with
      | zero => rfl
      | succ t =>
        dsimp only [req] at hle
        simp only [out]
        split_ifs with h0
        · simp only [h0, ↓reduceIte] at hle
          have hlen := huv.length_le
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
            huv.getElem (by omega)]
        · rfl
    · intro p j
      cases j with
      | zero => exact ⟨0, le_rfl, rfl⟩
      | succ t =>
        by_cases h0 : t.unpair.1 = 0
        · refine ⟨t.unpair.2 + 1, by simp [req, h0], ?_⟩
          simp only [out, F, h0, ↓reduceIte, getD_prefixWord p (Nat.lt_succ_self _) 0]
        · exact ⟨0, by simp [req, h0], by simp [out, F, h0]⟩
  rw [isComputableMap_iff]
  refine ⟨fun p ↦ Part.some (F p), hF_comp, isRealizer_lift_iff.mpr fun p a ha ↦ ?_⟩
  refine ⟨F p, Part.mem_some (F p), mem_rzlRep_iff.mpr ⟨fun z hz ↦ by simp [show z ≠ 0 by omega],
    fun n ↦ ?_⟩⟩
  by_cases hn : n = 0
  · subst hn
    have heq : unpairSeq (tailSeq (F p)) 0 = p := by
      funext m; simp [unpairSeq_apply, tailSeq_apply, F]
    simpa [F, heq] using ha
  · have hne : (n : ℤ) - (F p 0 : ℤ) ≠ 0 := by simp [F, hn]
    rw [coeff_ofReal, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    apply mem_cauchyRepReal_of_abs_sub_le
    intro m
    simp only [unpairSeq_apply, tailSeq_apply, F, Nat.unpair_pair, hn, ↓reduceIte,
      ofNat_encodeRatNC, Rat.cast_zero, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num) _

/-- Real absolute value `abs : ℝ → ℝ` is `(cauchyRepReal, cauchyRepReal)`-computable. -/
theorem isComputableMap_realAbs :
    Computability.IsComputableMap Computability.cauchyRepReal Computability.cauchyRepReal
      ((abs : ℝ → ℝ) : _ →. _) := by
  let req : List ℕ → ℕ → ℕ := fun _ m ↦ m + 1
  let out : List ℕ → ℕ → ℕ := fun w m ↦ encodeRatNC |Denumerable.ofNat ℚ (w.getD m 0)|
  let F : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦ encodeRatNC |Denumerable.ofNat ℚ (p m)|
  have hreq_comp : Computable₂ req := Computable₂.mk <| Computable.succ.comp Computable.snd
  have hout_comp : Computable₂ out :=
    Computable₂.mk <| Computable.encode.comp (computable_rat_abs.comp ((Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst Computable.snd)))
  have hF_comp : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) := by
    refine IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl) ?_ ?_
    · intro u v m huv hle
      dsimp only [req] at hle
      have hlen := huv.length_le
      have hmu : m < u.length := by omega
      simp only [out, List.getD_eq_getElem _ _ hmu,
        List.getD_eq_getElem _ _ (show m < v.length by omega)]
      rw [huv.getElem hmu]
    · intro p m
      exact ⟨m + 1, le_rfl, by simp only [out, F, getD_prefixWord p (Nat.lt_succ_self m) 0]⟩
  rw [isComputableMap_iff]
  refine ⟨fun p ↦ Part.some (F p), hF_comp, isRealizer_lift_iff.mpr fun p a ha ↦ ?_⟩
  refine ⟨F p, Part.mem_some (F p), mem_cauchyRepReal_iff.mpr ?_⟩
  obtain ⟨hrap, htend⟩ := mem_cauchyRepReal_iff.mp ha
  refine ⟨isRapidCauchyRat_iff.mpr fun m n hmn ↦ ?_, ?_⟩
  · simp only [F, ofNat_encodeRatNC, Rat.cast_abs]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (isRapidCauchyRat_iff.mp hrap hmn)
  · simp only [F, ofNat_encodeRatNC, Rat.cast_abs]
    exact htend.abs

/-- The map `a ↦ ofReal a + eps` is `(cauchyRepReal, rzlRep)`-computable. -/
theorem isComputableMap_ofReal_add_eps :
    Computability.IsComputableMap Computability.cauchyRepReal rzlRep
      (((fun a : ℝ ↦ ofReal a + eps) : ℝ → Rzl) : _ →. _) :=
  isComputableMap_rzlAdd.comp_total
    (IsComputableMap.prodMk_total isComputableMap_ofReal
      (IsComputableMap.const cauchyRepReal (isComputableRzl_def eps ▸ isComputableRzl_eps)))

/-- The map `a ↦ ofReal |a| - eps` is `(cauchyRepReal, rzlRep)`-computable. -/
theorem isComputableMap_ofReal_abs_sub_eps :
    Computability.IsComputableMap Computability.cauchyRepReal rzlRep
      (((fun a : ℝ ↦ ofReal |a| - eps) : ℝ → Rzl) : _ →. _) :=
  isComputableMap_rzlSub.comp_total
    (IsComputableMap.prodMk_total (isComputableMap_ofReal.comp_total isComputableMap_realAbs)
      (IsComputableMap.const cauchyRepReal (isComputableRzl_def eps ▸ isComputableRzl_eps)))

/-- The map `a ↦ (ofReal |a| + eps, ofReal (2 * |a|))` is
`(cauchyRepReal, rzlRep.prod rzlRep)`-computable. -/
theorem isComputableMap_ofReal_abs_pair :
    Computability.IsComputableMap Computability.cauchyRepReal (rzlRep.prod rzlRep)
      (((fun a : ℝ ↦ (ofReal |a| + eps, ofReal (2 * |a|))) : ℝ → Rzl × Rzl) : _ →. _) := by
  have h1 : IsComputableMap cauchyRepReal rzlRep
      (((fun a : ℝ ↦ ofReal |a| + eps) : ℝ → Rzl) : _ →. _) :=
    isComputableMap_ofReal_add_eps.comp_total isComputableMap_realAbs
  have h2 : IsComputableMap cauchyRepReal rzlRep
      (((fun a : ℝ ↦ ofReal (2 * |a|)) : ℝ → Rzl) : _ →. _) :=
    isComputableMap_ofReal.comp_total
      ((isComputableMap_constMul (isComputablePoint_cauchyRepReal_rat 2)).comp_total
        isComputableMap_realAbs)
  exact IsComputableMap.prodMk_total h1 h2

private theorem isContinuousMap_to_subtype {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {P : Y → Prop} {f : X → Y}
    (hf : IsContinuousMap δX δY (f : X →. Y)) (hP : ∀ x : X, P (f x)) :
    IsContinuousMap δX (δY.subtype P)
      (((fun x : X ↦ (⟨f x, hP x⟩ : {y : Y // P y})) : X → {y : Y // P y}) : _ →. _) := by
  rw [isContinuousMap_iff] at hf ⊢
  rcases hf with ⟨F, hF_cont, hF_real⟩
  refine ⟨F, hF_cont, isRealizer_lift_iff.mpr fun p x hx ↦ ?_⟩
  obtain ⟨q, hqF, hqY⟩ := isRealizer_lift_iff.mp hF_real hx
  exact ⟨q, hqF, Representation.mem_subtype_iff.mpr hqY⟩

/-- Multiplicative inversion on nonzero elements of `Rzl` is not Type-2 continuous. -/
theorem not_isContinuousMap_rzlInv :
    ¬ Computability.IsContinuousMap (rzlRep.subtype (· ≠ 0)) rzlRep
      (((fun x : {z : Rzl // z ≠ 0} ↦ x.1⁻¹) : {z : Rzl // z ≠ 0} → Rzl) : _ →. _) := by
  intro hinv
  have hne : ∀ a : ℝ, ofReal a + eps ≠ 0 := fun a h ↦ by
    have := congrArg (fun x ↦ coeff x 1) h
    simp at this
  have hsub : IsContinuousMap cauchyRepReal (rzlRep.subtype (· ≠ 0))
      (((fun a : ℝ ↦ (⟨ofReal a + eps, hne a⟩ : {z : Rzl // z ≠ 0})) :
        ℝ → {z : Rzl // z ≠ 0}) : _ →. _) :=
    isContinuousMap_to_subtype (P := (· ≠ 0))
      isComputableMap_ofReal_add_eps.isContinuousMap hne
  have hinv_sub : IsContinuousMap cauchyRepReal rzlRep
      (((fun a : ℝ ↦ (ofReal a + eps)⁻¹) : ℝ → Rzl) : _ →. _) :=
    @IsContinuousMap.comp_total ℝ {z : Rzl // z ≠ 0} Rzl _ _ _
      (fun x : {z : Rzl // z ≠ 0} ↦ x.1⁻¹) (fun a : ℝ ↦ ⟨ofReal a + eps, hne a⟩) hinv hsub
  have hcont : IsContinuousMap cauchyRepReal cauchyRepReal
      (((fun a : ℝ ↦ coeff (ofReal a + eps)⁻¹ (-1)) : ℝ → ℝ) : _ →. _) :=
    @IsContinuousMap.comp_total ℝ Rzl ℝ _ _ _
      (fun x : Rzl ↦ coeff x (-1)) (fun a : ℝ ↦ (ofReal a + eps)⁻¹)
      (isComputableMap_coeff (-1)).isContinuousMap hinv_sub
  refine not_isContinuousMap_real_step_at_zero (y₀ := 1) (y₁ := 0) one_ne_zero ?_ ?_ hcont
  · simp [inv_eps]
  · intro a ha
    have happ : IsAppreciable (ofReal a + eps) := isAppreciable_iff_coeff.mpr
      ⟨fun z hz ↦ by simp [show z ≠ 0 by omega, show z ≠ 1 by omega], by simp [ha.ne']⟩
    exact isFinite_iff_coeff.mp (isFinite_inv_of_isAppreciable happ).1 (-1) (by omega)

/-- Multiplicative inversion on nonzero elements of `Rzl` is not Type-2 computable. -/
theorem not_isComputableMap_rzlInv :
    ¬ Computability.IsComputableMap (rzlRep.subtype (· ≠ 0)) rzlRep
      (((fun x : {z : Rzl // z ≠ 0} ↦ x.1⁻¹) : {z : Rzl // z ≠ 0} → Rzl) : _ →. _) :=
  fun h ↦ not_isContinuousMap_rzlInv h.isContinuousMap

/-- Absolute value on `Rzl` is not Type-2 continuous. -/
theorem not_isContinuousMap_rzlAbs :
    ¬ Computability.IsContinuousMap rzlRep rzlRep ((abs : Rzl → Rzl) : _ →. _) := by
  intro habs
  have hcont : IsContinuousMap cauchyRepReal cauchyRepReal
      (((fun a : ℝ ↦ coeff |ofReal |a| - eps| 1) : ℝ → ℝ) : _ →. _) :=
    (isComputableMap_coeff 1).isContinuousMap.comp_total
      (habs.comp_total isComputableMap_ofReal_abs_sub_eps.isContinuousMap)
  refine not_isContinuousMap_real_step_at_zero (y₀ := 1) (y₁ := -1) (by norm_num) ?_ ?_ hcont
  · simp [abs_neg, abs_of_pos eps_pos]
  · intro a ha
    rw [abs_of_pos ha]
    have hpos : 0 < ofReal a - eps := (pos_iff_lex _).mpr
      ⟨0, fun j hj ↦ by simp [show j ≠ 0 by omega, show j ≠ 1 by omega], by simp [ha]⟩
    rw [abs_of_pos hpos]; simp

/-- Absolute value on `Rzl` is not Type-2 computable. -/
theorem not_isComputableMap_rzlAbs :
    ¬ Computability.IsComputableMap rzlRep rzlRep ((abs : Rzl → Rzl) : _ →. _) :=
  fun h ↦ not_isContinuousMap_rzlAbs h.isContinuousMap

/-- Strict order comparison on distinct pairs in `Rzl` is not Type-2 continuous. -/
theorem not_isContinuousMap_rzlLt :
    ¬ Computability.IsContinuousMap ((rzlRep.prod rzlRep).subtype (fun p ↦ p.1 ≠ p.2))
      Weihrauch.Representation.bool
      (((fun p : {p : Rzl × Rzl // p.1 ≠ p.2} ↦ decide (p.1.1 < p.1.2)) :
        {p : Rzl × Rzl // p.1 ≠ p.2} → Bool) : _ →. _) := by
  intro hlt
  have hne : ∀ a : ℝ, ofReal |a| + eps ≠ ofReal (2 * |a|) := fun a h ↦ by
    have h1 := congrArg (fun x ↦ coeff x 1) h
    simp only [coeff_add, coeff_ofReal, coeff_eps, show (1 : ℤ) ≠ 0 by omega, ↓reduceIte] at h1
    norm_num at h1
  have hcont : IsContinuousMap cauchyRepReal Weihrauch.Representation.bool
      (((fun a : ℝ ↦ decide (ofReal |a| + eps < ofReal (2 * |a|))) : ℝ → Bool) : _ →. _) :=
    hlt.comp_total (isContinuousMap_to_subtype
      isComputableMap_ofReal_abs_pair.isContinuousMap hne)
  refine not_isContinuousMap_real_bool_at_zero ?_ ?_ hcont
  · simp [not_lt_of_gt eps_pos]
  · intro a ha
    rw [abs_of_pos ha]
    have hsub : 0 < ofReal (2 * a) - (ofReal a + eps) := (pos_iff_lex _).mpr
      ⟨0, fun j hj ↦ by simp [show j ≠ 0 by omega, show j ≠ 1 by omega],
        by simp; linarith⟩
    exact decide_eq_true (sub_pos.mp hsub)

/-- Strict order comparison on distinct pairs in `Rzl` is not Type-2 computable. -/
theorem not_isComputableMap_rzlLt :
    ¬ Computability.IsComputableMap ((rzlRep.prod rzlRep).subtype (fun p ↦ p.1 ≠ p.2))
      Weihrauch.Representation.bool
      (((fun p : {p : Rzl × Rzl // p.1 ≠ p.2} ↦ decide (p.1.1 < p.1.2)) :
        {p : Rzl × Rzl // p.1 ≠ p.2} → Bool) : _ →. _) :=
  fun h ↦ not_isContinuousMap_rzlLt h.isContinuousMap

/-- By contrast, strict order comparison on distinct real numbers is Type-2 computable. -/
theorem isComputableMap_realLt_ne :
    Computability.IsComputableMap
      ((Computability.cauchyRepReal.prod Computability.cauchyRepReal).subtype (fun p ↦ p.1 ≠ p.2))
      Weihrauch.Representation.bool
      (((fun p : {p : ℝ × ℝ // p.1 ≠ p.2} ↦ decide (p.1.1 < p.1.2)) :
        {p : ℝ × ℝ // p.1 ≠ p.2} → Bool) : _ →. _) := by
  let sep : List ℕ → ℕ → Bool := fun w j ↦
    let q1 := Denumerable.ofNat ℚ (w.getD (2 * j) 0)
    let q2 := Denumerable.ofNat ℚ (w.getD (2 * j + 1) 0)
    decide ((2 : ℚ) < |q1 - q2| * (2 : ℚ) ^ j)
  let step : List ℕ → ℕ → Option ℕ := fun w _ ↦
    match firstSat sep w (w.length / 2) with
    | none => none
    | some j =>
      let q1 := Denumerable.ofNat ℚ (w.getD (2 * j) 0)
      let q2 := Denumerable.ofNat ℚ (w.getD (2 * j + 1) 0)
      some (if q1 < q2 then 1 else 0)
  have hsep_comp : Computable₂ sep := by
    have hq1 : Computable fun q : List ℕ × ℕ ↦ Denumerable.ofNat ℚ (q.1.getD (2 * q.2) 0) :=
      (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd))
    have hq2 : Computable fun q : List ℕ × ℕ ↦ Denumerable.ofNat ℚ (q.1.getD (2 * q.2 + 1) 0) :=
      (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
        (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)))
    have hpow : Computable fun q : List ℕ × ℕ ↦ (2 : ℚ) ^ q.2 :=
      computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd
    exact Computable₂.mk <| (computable_ratLtBoolNC.comp ((Computable.const (2 : ℚ)).pair
      (computable_rat_mul.comp (computable_rat_abs.comp (computable_rat_sub.comp hq1 hq2))
        hpow))).of_eq fun _ ↦ rfl
  have hstep_comp : Computable₂ step := by
    have hfind : Computable fun q : List ℕ × ℕ ↦ firstSat sep q.1 (q.1.length / 2) :=
      (computable_firstSat hsep_comp).comp Computable.fst
        (Primrec.nat_div.to_comp.comp (Computable.list_length.comp Computable.fst)
          (Computable.const 2))
    have hsome : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        some (if Denumerable.ofNat ℚ (q.1.1.getD (2 * q.2) 0) <
            Denumerable.ofNat ℚ (q.1.1.getD (2 * q.2 + 1) 0) then 1 else 0) := by
      have hq1 : Computable fun q : (List ℕ × ℕ) × ℕ ↦
          Denumerable.ofNat ℚ (q.1.1.getD (2 * q.2) 0) :=
        (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp
          (Computable.fst.comp Computable.fst)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd))
      have hq2 : Computable fun q : (List ℕ × ℕ) × ℕ ↦
          Denumerable.ofNat ℚ (q.1.1.getD (2 * q.2 + 1) 0) :=
        (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp
          (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)))
      exact Computable.option_some.comp ((Computable.cond
        (computable_ratLtBoolNC.comp (hq1.pair hq2))
        (Computable.const 1) (Computable.const 0)).of_eq fun _ ↦ by
          simp [ratLtBoolNC, Bool.cond_eq_ite])
    exact Computable₂.mk <|
      (Computable.option_casesOn hfind (Computable.const none) hsome.to₂).of_eq fun ⟨w, k⟩ ↦ by
        dsimp only [step]
        cases firstSat sep w (w.length / 2) <;> rfl
  have hcons : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv k b hb
    dsimp only [step] at hb ⊢
    cases hf : firstSat sep u (u.length / 2) with
    | none => simp [hf] at hb
    | some j =>
      rw [hf] at hb
      have hlen := huv.length_le
      have hsep_eq : ∀ i < u.length / 2, sep v i = sep u i := fun i hi ↦ by
        simp only [sep,
          List.getD_eq_getElem _ _ (show 2 * i < u.length by omega),
          List.getD_eq_getElem _ _ (show 2 * i < v.length by omega),
          List.getD_eq_getElem _ _ (show 2 * i + 1 < u.length by omega),
          List.getD_eq_getElem _ _ (show 2 * i + 1 < v.length by omega),
          huv.getElem (show 2 * i < u.length by omega),
          huv.getElem (show 2 * i + 1 < u.length by omega)]
      have hfv := firstSat_mono (Nat.div_le_div_right hlen) hsep_eq hf
      have hj := (firstSat_eq_some_spec hf).1
      rw [hfv]
      simpa only [
        List.getD_eq_getElem _ _ (show 2 * j < u.length by omega),
        List.getD_eq_getElem _ _ (show 2 * j < v.length by omega),
        List.getD_eq_getElem _ _ (show 2 * j + 1 < u.length by omega),
        List.getD_eq_getElem _ _ (show 2 * j + 1 < v.length by omega),
        huv.getElem (show 2 * j < u.length by omega),
        huv.getElem (show 2 * j + 1 < u.length by omega)] using hb
  rw [isComputableMap_iff]
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hstep_comp,
      hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    isRealizer_lift_iff.mpr fun p xy hxy ↦ ?_⟩
  rw [Representation.mem_subtype_iff, Representation.mem_prod_iff] at hxy
  obtain ⟨hx, hy⟩ := hxy
  have hdist : 0 < |xy.1.1 - xy.1.2| := abs_pos.mpr (sub_ne_zero.mpr xy.2)
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (4 / |xy.1.1 - xy.1.2|)
  have hsep_j₀ : sep (prefixWord p (2 * j₀ + 2)) j₀ = true := by
    simp only [sep,
      getD_prefixWord p (show 2 * j₀ < 2 * j₀ + 2 by omega) 0,
      getD_prefixWord p (show 2 * j₀ + 1 < 2 * j₀ + 2 by omega) 0, decide_eq_true_eq]
    set q1 : ℚ := Denumerable.ofNat ℚ (p (2 * j₀))
    set q2 : ℚ := Denumerable.ofNat ℚ (p (2 * j₀ + 1))
    have h1 : |xy.1.1 - (q1 : ℝ)| ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) := by
      simpa [evenSubseq_apply, q1] using abs_sub_ofNat_le_of_mem_cauchyRepReal hx j₀
    have h2 : |xy.1.2 - (q2 : ℝ)| ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) := by
      simpa [oddSubseq_apply, q2] using abs_sub_ofNat_le_of_mem_cauchyRepReal hy j₀
    have htri : |xy.1.1 - xy.1.2| - 2 * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ |(q1 : ℝ) - (q2 : ℝ)| := by
      have : |xy.1.1 - xy.1.2| ≤ |xy.1.1 - (q1 : ℝ)| + |(q1 : ℝ) - (q2 : ℝ)| +
          |xy.1.2 - (q2 : ℝ)| := by
        calc |xy.1.1 - xy.1.2|
            = |(xy.1.1 - (q1 : ℝ)) + ((q1 : ℝ) - (q2 : ℝ)) - (xy.1.2 - (q2 : ℝ))| := by ring_nf
          _ ≤ |(xy.1.1 - (q1 : ℝ)) + ((q1 : ℝ) - (q2 : ℝ))| + |xy.1.2 - (q2 : ℝ)| := abs_sub _ _
          _ ≤ |xy.1.1 - (q1 : ℝ)| + |(q1 : ℝ) - (q2 : ℝ)| + |xy.1.2 - (q2 : ℝ)| := by
              linarith [abs_add_le (xy.1.1 - (q1 : ℝ)) ((q1 : ℝ) - (q2 : ℝ))]
      linarith
    have h2j : 4 < |xy.1.1 - xy.1.2| * (2 : ℝ) ^ j₀ := by
      have h4 : 4 < (j₀ : ℝ) * |xy.1.1 - xy.1.2| := (div_lt_iff₀ hdist).mp hj₀
      have := mul_le_mul_of_nonneg_right (nat_le_two_pow j₀) hdist.le
      linarith
    have hmul : (2 : ℝ) < |(q1 : ℝ) - (q2 : ℝ)| * (2 : ℝ) ^ j₀ := by
      have hpow : (2 : ℝ) ^ (-(j₀ : ℤ)) * (2 : ℝ) ^ j₀ = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j₀)
      rw [sub_mul, mul_assoc, hpow, mul_one] at this
      linarith
    exact_mod_cast hmul
  obtain ⟨j, hj⟩ := firstSat_isSome_of_exists
    (show j₀ < (prefixWord p (2 * j₀ + 2)).length / 2 by rw [length_prefixWord]; omega) hsep_j₀
  set q1 : ℚ := Denumerable.ofNat ℚ (p (2 * j))
  set q2 : ℚ := Denumerable.ofNat ℚ (p (2 * j + 1))
  have hj_lt : j < j₀ + 1 := by
    have := (firstSat_eq_some_spec hj).1; rw [length_prefixWord] at this; omega
  have hstep_val : ∀ k : ℕ, step (prefixWord p (2 * j₀ + 2)) k =
      some (if q1 < q2 then 1 else 0) := fun k ↦ by
    simp only [step, hj,
      getD_prefixWord p (show 2 * j < 2 * j₀ + 2 by omega) 0,
      getD_prefixWord p (show 2 * j + 1 < 2 * j₀ + 2 by omega) 0, q1, q2]
  have hsep_j : (2 : ℝ) < |(q1 : ℝ) - (q2 : ℝ)| * (2 : ℝ) ^ j := by
    have hspec := (firstSat_eq_some_spec hj).2
    simp only [sep,
      getD_prefixWord p (show 2 * j < 2 * j₀ + 2 by omega) 0,
      getD_prefixWord p (show 2 * j + 1 < 2 * j₀ + 2 by omega) 0, decide_eq_true_eq] at hspec
    exact_mod_cast hspec
  have h1 : |xy.1.1 - (q1 : ℝ)| ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
    simpa [evenSubseq_apply, q1] using abs_sub_ofNat_le_of_mem_cauchyRepReal hx j
  have h2 : |xy.1.2 - (q2 : ℝ)| ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
    simpa [oddSubseq_apply, q2] using abs_sub_ofNat_le_of_mem_cauchyRepReal hy j
  have h2_lt : 2 * (2 : ℝ) ^ (-(j : ℤ)) < |(q1 : ℝ) - (q2 : ℝ)| := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨fun _ ↦ if q1 < q2 then 1 else 0,
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun k ↦ ⟨2 * j₀ + 2, hstep_val k⟩, ?_⟩
  rw [Representation.mem_bool_iff]
  by_cases hq : q1 < q2
  · right
    have hqR : (q1 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq
    have hlt_xy : xy.1.1 < xy.1.2 := by
      rw [abs_of_neg (sub_neg.mpr hqR), neg_sub] at h2_lt
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    simp [hq, hlt_xy]
  · left
    have hqR : (q2 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast not_lt.mp hq
    have hgt_xy : xy.1.2 < xy.1.1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hqR)] at h2_lt
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    simp [hq, not_lt_of_gt hgt_xy]

end Papers.arxiv_2009_11424
