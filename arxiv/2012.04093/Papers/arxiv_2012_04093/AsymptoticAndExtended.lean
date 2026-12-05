module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Diego Jaramillo, "Hyperoperations in
   exponential fields", arXiv:2012.04093, https://arxiv.org/abs/2012.04093. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04093.Defs
public import Papers.arxiv_2012_04093.Integers
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.PNat.Defs
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Tactic.Positivity

/-!
# Extended Constructions and Asymptotic Limit Semirings

Formalizes `9-embedding.tex` (lines 167–302) of `arXiv:2012.04093`:
1. Extended naturals (`ℕ∞`, `NatLevelExt w₀ n`, `expExt w₀ ⊤ = ⊤`) and extended integers
   `ZSquareExt w₀ n` from `ValidExtPair w₀ n`, partial addition `addExt?`, the `AddCommMonoid`
   cones `ZSquareExtNonpos`/`ZSquareExtNonneg`, and `curlyTSquare` (`\mathcal{T}_{n,□}`).
2. Extended `EReal` embedding (`expEReal`, `psiSquareExt`), equations `eq:baki1`–`eq:baki4` and
   `eq:enzo`, image identities, `bulletEReal` (`\bullet_n`), and `curlyTReal` (`\mathcal{T}_n`).
3. Asymptotic `\omega \to \infty` tower `AsympNat := Option (ℕ × ℕ+)`, `AsympPairLevel n`
   (`R_n ∪ R_{n+1}`), **Erratum #4** (`litFMul n 0 b = b ≠ 0` failing `zero_mul`), and the
   repaired `CommSemiring (AsympPairLevel n)` with `CommSemigroup (R_{n+1}^*, +)` and
   `asympIdeal n` on `R_{n+1}^* ∪ {0}`.

All results use standard Lean axioms (`9-embedding.tex` L167–302, `[BO07]`, `[GO99]`).
-/

public section

namespace Papers.arxiv_2012_04093

section ExtendedNaturals

/-- Level-`n` extended naturals `\stackrel{n}{\mathbb{N}} ∪ {∞}`. -/
abbrev NatLevelExt (w₀ n : ℕ) : Type := WithTop (NatLevel w₀ n)

/-- Extended addition `F_0(a, ∞) = ∞` on `ℕ∞` (`9-embedding.tex` L169). -/
theorem enat_add_top (a : ℕ∞) : a + ⊤ = ⊤ := add_top a
theorem enat_top_add (a : ℕ∞) : ⊤ + a = ⊤ := top_add a
theorem natLevelExt_add_top {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevelExt w₀ n) :
    a + ⊤ = ⊤ := WithTop.add_top a
theorem natLevelExt_top_add {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevelExt w₀ n) :
    ⊤ + a = ⊤ := WithTop.top_add a

/-- Extended exponential `E : ℕ∞ → ℕ∞` satisfying `E(∞) = ∞` (`9-embedding.tex` L188). -/
def expExt (w₀ : ℕ) : ℕ∞ → ℕ∞ := ENat.recTopCoe (⊤ : ℕ∞) (fun k ↦ (E w₀ k : ℕ∞))
@[simp] theorem expExt_coe (w₀ k : ℕ) : expExt w₀ (k : ℕ∞) = (E w₀ k : ℕ∞) := by rfl
@[simp] theorem expExt_top (w₀ : ℕ) : expExt w₀ ⊤ = ⊤ := by rfl
theorem expExt_strictMono {w₀ : ℕ} (hw : 2 ≤ w₀) : StrictMono (expExt w₀) := by
  intro a b hab; rcases eq_or_ne b ⊤ with rfl | hb
  · obtain ⟨_, rfl⟩ := ENat.ne_top_iff_exists.mp hab.ne_top; simp [ENat.natCast_lt_top]
  · obtain ⟨_, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    obtain ⟨_, rfl⟩ := ENat.ne_top_iff_exists.mp (hab.trans_le le_top).ne_top
    simp only [expExt_coe, ENat.natCast_lt_natCast] at hab ⊢; exact E_strictMono hw hab
theorem expExt_injective {w₀ : ℕ} (hw : 2 ≤ w₀) : Function.Injective (expExt w₀) :=
  (expExt_strictMono hw).injective

/-- Step map `NatLevelExt w₀ n → NatLevelExt w₀ (n + 1)` extending `NatLevel.stepE`. -/
def natLevelExtStepE {w₀ n : ℕ} : NatLevelExt w₀ n → NatLevelExt w₀ (n + 1) :=
  WithTop.map NatLevel.stepE
@[simp] theorem natLevelExtStepE_coe {w₀ n : ℕ} (x : NatLevel w₀ n) :
    natLevelExtStepE (x : NatLevelExt w₀ n) = (x.stepE : NatLevelExt w₀ (n + 1)) := by rfl
@[simp] theorem natLevelExtStepE_top (w₀ n : ℕ) :
    natLevelExtStepE (⊤ : NatLevelExt w₀ n) = ⊤ := by rfl

/-- Additive isomorphism `ℕ∞ ≃+ NatLevelExt w₀ n`. -/
def natLevelExtAddEquivENat (w₀ n : ℕ) [Fact (2 ≤ w₀)] : ℕ∞ ≃+ NatLevelExt w₀ n where
  toFun := ENat.recTopCoe ⊤ (fun k ↦ (toNatLevel w₀ n k : NatLevelExt w₀ n))
  invFun := WithTop.recTopCoe ⊤ (fun x ↦ (ofNatLevel w₀ n x : ℕ∞))
  left_inv := ENat.recTopCoe rfl fun _ ↦ by simp [ofNatLevel_toNatLevel Fact.out]
  right_inv := WithTop.recTopCoe rfl fun _ ↦ by simp [toNatLevel_ofNatLevel Fact.out]
  map_add' a b := by
    rcases eq_or_ne a ⊤ with rfl | ha; · simp [top_add, WithTop.top_add]
    rcases eq_or_ne b ⊤ with rfl | hb; · simp [add_top, WithTop.add_top]
    obtain ⟨x, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    exact congrArg WithTop.some (toNatLevel_add x y)
end ExtendedNaturals

section ExtendedIntegers
/-- Valid pairs of extended level-`n` naturals excluding `(∞, ∞)`. -/
@[ext]
structure ValidExtPair (w₀ n : ℕ) : Type where
  /-- First coordinate in `\stackrel{n}{\mathbb{N}} ∪ {∞}`. -/ fst : NatLevelExt w₀ n
  /-- Second coordinate in `\stackrel{n}{\mathbb{N}} ∪ {∞}`. -/ snd : NatLevelExt w₀ n
  /-- Exclusion of `(∞, ∞)`. -/ not_both_top : ¬ (fst = ⊤ ∧ snd = ⊤)

/-- Canonical inductive representation of extended level-`n` integers
`\mathbb{Z}_{n,\square} ∪ {[[(0_n, ∞)]]_{n,□}, [[(∞, 0_n)]]_{n,□}}`. -/
inductive ZSquareExt (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type
  | negInf : ZSquareExt w₀ n | fin : ZSquare w₀ n → ZSquareExt w₀ n | posInf : ZSquareExt w₀ n
  deriving DecidableEq

/-- Canonical class map `ValidExtPair w₀ n → ZSquareExt w₀ n`. -/
def mkZExt {w₀ n : ℕ} [Fact (2 ≤ w₀)] (p : ValidExtPair w₀ n) : ZSquareExt w₀ n :=
  match p.fst, p.snd, p.not_both_top with
  | none, none, h => False.elim (h ⟨rfl, rfl⟩)
  | none, some _, _ => .posInf | some _, none, _ => .negInf | some x, some y, _ => .fin (mkZ x y)
@[simp] theorem mkZExt_top_coe {w₀ n : ℕ} [Fact (2 ≤ w₀)] (y : NatLevel w₀ n) (h) :
    mkZExt ⟨⊤, (y : NatLevelExt w₀ n), h⟩ = .posInf := by rfl
@[simp] theorem mkZExt_coe_top {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x : NatLevel w₀ n) (h) :
    mkZExt ⟨(x : NatLevelExt w₀ n), ⊤, h⟩ = .negInf := by rfl
@[simp] theorem mkZExt_coe_coe {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x y : NatLevel w₀ n) (h) :
    mkZExt ⟨(x : NatLevelExt w₀ n), (y : NatLevelExt w₀ n), h⟩ = .fin (mkZ x y) := by rfl
theorem mkZExt_eq_iff {w₀ n : ℕ} [Fact (2 ≤ w₀)] (p q : ValidExtPair w₀ n) :
    mkZExt p = mkZExt q ↔ p.fst + q.snd = p.snd + q.fst := by
  rcases p with ⟨p1, p2, hp⟩; rcases q with ⟨q1, q2, hq⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp only [WithTop.none_eq_top, WithTop.some_eq_coe, mkZExt_top_coe, mkZExt_coe_top,
      mkZExt_coe_coe, WithTop.top_add, WithTop.add_top] <;> first
    | exact (hp ⟨rfl, rfl⟩).elim | exact (hq ⟨rfl, rfl⟩).elim
    | simp [← WithTop.coe_add, WithTop.top_ne_coe, WithTop.coe_ne_top, ZSquareExt.fin.injEq,
        mkZ_eq_iff]

/-- Inverse-completion setoid on `ValidExtPair w₀ n`. -/
def validExtSetoid (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Setoid (ValidExtPair w₀ n) where
  r p q := p.fst + q.snd = p.snd + q.fst
  iseqv := ⟨fun p ↦ add_comm p.fst p.snd,
    fun {p q} h ↦ by rw [add_comm q.fst p.snd, ← h, add_comm p.fst q.snd],
    fun {p q r} h₁ h₂ ↦ (mkZExt_eq_iff p r).mp
      (((mkZExt_eq_iff p q).mpr h₁).trans ((mkZExt_eq_iff q r).mpr h₂))⟩
/-- Quotient realization of extended level-`n` integers from `ValidExtPair w₀ n`. -/
abbrev ZSquareExtQuot (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type := Quotient (validExtSetoid w₀ n)
/-- Canonical bijection `ZSquareExtQuot w₀ n ≃ ZSquareExt w₀ n`. -/
def zSquareExtQuotEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] : ZSquareExtQuot w₀ n ≃ ZSquareExt w₀ n where
  toFun := Quotient.lift mkZExt fun p q h ↦ (mkZExt_eq_iff p q).mpr h
  invFun
    | .negInf => Quotient.mk'' ⟨0, ⊤, fun ⟨h, _⟩ ↦ WithTop.coe_ne_top h⟩
    | .fin z => ZSquare.lift (fun p ↦ Quotient.mk'' ⟨p.1, p.2, fun ⟨h, _⟩ ↦
        WithTop.coe_ne_top h⟩) (fun a b hab ↦ Quotient.sound (by
        change (a.1 : NatLevelExt w₀ n) + b.2 = a.2 + b.1
        rw [← WithTop.coe_add, ← WithTop.coe_add, (zCongr_apply a b).mp hab])) z
    | .posInf => Quotient.mk'' ⟨⊤, 0, fun ⟨_, h⟩ ↦ WithTop.coe_ne_top h⟩
  left_inv := Quotient.ind' fun ⟨p1, p2, hp⟩ ↦ by
    induction p1 using WithTop.recTopCoe <;> induction p2 using WithTop.recTopCoe
    · exact (hp ⟨rfl, rfl⟩).elim
    · exact Quotient.sound (by change ⊤ + (0 : NatLevelExt w₀ n) = _ + ⊤; simp)
    · exact Quotient.sound (by change (_ : NatLevelExt w₀ n) + ⊤ = ⊤ + 0; simp)
    · change ZSquare.lift _ _ (mkZ _ _) = _; rw [ZSquare.lift_mkZ]
  right_inv a := by
    cases a with | negInf => rfl | posInf => rfl | fin z =>
      induction z using ZSquare.induction_on with | _ x y =>
        change Quotient.lift mkZExt _ (ZSquare.lift _ _ (mkZ x y)) = _; rw [ZSquare.lift_mkZ]; rfl

/-- Partial addition `\oplus_{n,\square}` on `ZSquareExt w₀ n`, undefined (`none`) on
`(-∞) + (+∞)` and `(+∞) + (-∞)` (`9-embedding.tex` L171–174). -/
def addExt? {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    ZSquareExt w₀ n → ZSquareExt w₀ n → Option (ZSquareExt w₀ n)
  | .negInf, .posInf => none | .posInf, .negInf => none
  | .negInf, _ => some .negInf | _, .negInf => some .negInf
  | .posInf, _ => some .posInf | _, .posInf => some .posInf
  | .fin a, .fin b => some (.fin (a + b))

section ZSquareExtAPI
variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]
@[simp] theorem addExt?_fin_fin (a b : ZSquare w₀ n) :
    addExt? (.fin a) (.fin b) = some (.fin (a + b)) := by rfl
@[simp] theorem addExt?_negInf_posInf :
    addExt? (.negInf : ZSquareExt w₀ n) .posInf = none := by rfl
@[simp] theorem addExt?_posInf_negInf :
    addExt? (.posInf : ZSquareExt w₀ n) .negInf = none := by rfl
theorem addExt?_comm (a b : ZSquareExt w₀ n) : addExt? a b = addExt? b a := by
  cases a <;> cases b <;> simp [addExt?, add_comm]
theorem addExt?_zero_left (a : ZSquareExt w₀ n) : addExt? (.fin 0) a = some a := by
  cases a <;> simp [addExt?]
theorem addExt?_zero_right (a : ZSquareExt w₀ n) : addExt? a (.fin 0) = some a := by
  cases a <;> simp [addExt?]
theorem addExt?_assoc_bind (a b c : ZSquareExt w₀ n) :
    (addExt? a b).bind (addExt? · c) = (addExt? b c).bind (addExt? a ·) := by
  cases a <;> cases b <;> cases c <;> simp [addExt?, add_assoc]
theorem no_add_inverse_negInf (b : ZSquareExt w₀ n) : addExt? .negInf b ≠ some (.fin 0) := by
  cases b <;> simp [addExt?]
theorem no_add_inverse_posInf (b : ZSquareExt w₀ n) : addExt? .posInf b ≠ some (.fin 0) := by
  cases b <;> simp [addExt?]
/-- Order-embedding map from `ZSquareExt w₀ n` into `WithBot (WithTop ℤ)`. -/
def zSquareExtToWithBot : ZSquareExt w₀ n → WithBot (WithTop ℤ)
  | .negInf => ⊥
  | .fin z => ((zSquareRingEquivInt w₀ n z : WithTop ℤ) : WithBot (WithTop ℤ))
  | .posInf => ((⊤ : WithTop ℤ) : WithBot (WithTop ℤ))
theorem zSquareExtToWithBot_injective :
    Function.Injective (zSquareExtToWithBot (w₀ := w₀) (n := n)) := by
  intro a b h; cases a <;> cases b <;> simp only [zSquareExtToWithBot] at h <;> first
    | rfl | exact (WithBot.bot_ne_coe h).elim | exact (WithBot.coe_ne_bot h).elim
    | exact (WithTop.coe_ne_top (WithBot.coe_injective h)).elim
    | exact (WithTop.top_ne_coe (WithBot.coe_injective h)).elim
    | exact congrArg ZSquareExt.fin ((zSquareRingEquivInt w₀ n).injective
        (WithTop.coe_injective (WithBot.coe_injective h)))
instance instLinearOrderZSquareExt : LinearOrder (ZSquareExt w₀ n) :=
  LinearOrder.lift' zSquareExtToWithBot zSquareExtToWithBot_injective
@[simp] theorem zSquareExt_negInf_le (a : ZSquareExt w₀ n) : .negInf ≤ a :=
  (bot_le : ⊥ ≤ zSquareExtToWithBot a)
@[simp] theorem zSquareExt_le_posInf (a : ZSquareExt w₀ n) : a ≤ .posInf := by
  change _ ≤ zSquareExtToWithBot .posInf; cases a <;> simp [zSquareExtToWithBot]
@[simp] theorem zSquareExt_fin_le_fin {a b : ZSquare w₀ n} :
    ZSquareExt.fin a ≤ ZSquareExt.fin b ↔ a ≤ b := by
  change zSquareExtToWithBot (.fin a) ≤ _ ↔ _; simp [zSquareExtToWithBot, ← zSquare_le_iff_int]
@[simp] theorem zSquareExt_fin_lt_fin {a b : ZSquare w₀ n} :
    ZSquareExt.fin a < ZSquareExt.fin b ↔ a < b := by
  change zSquareExtToWithBot (.fin a) < _ ↔ _; simp [zSquareExtToWithBot, ← zSquare_lt_iff_int]
theorem zSquareExt_not_posInf_le_fin (z : ZSquare w₀ n) : ¬ (.posInf ≤ ZSquareExt.fin z) := by
  change ¬ (zSquareExtToWithBot .posInf ≤ _); simp [zSquareExtToWithBot]
theorem zSquareExt_not_fin_le_negInf (z : ZSquare w₀ n) : ¬ (ZSquareExt.fin z ≤ .negInf) := by
  change ¬ (_ ≤ zSquareExtToWithBot .negInf); simp [zSquareExtToWithBot]
end ZSquareExtAPI

/-- Negative-cone submonoid `{[[(0_n, ∞)]]_{n,□}} ∪ T_{n,□} \mathbb{N}_{n,□}`. -/
@[ext]
structure ZSquareExtNonpos (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type where
  /-- Underlying extended integer. -/ val : ZSquareExt w₀ n
  /-- Witness that `val ≤ .fin 0`. -/ mem : val ≤ .fin 0

/-- Nonnegative-cone submonoid `\mathbb{N}_{n,□} ∪ {[[(∞, 0_n)]]_{n,□}}`. -/
@[ext]
structure ZSquareExtNonneg (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type where
  /-- Underlying extended integer. -/ val : ZSquareExt w₀ n
  /-- Witness that `.fin 0 ≤ val`. -/ mem : .fin 0 ≤ val

section Cones
variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]
private lemma mkZ_sub_of_le {x y : NatLevel w₀ n} (h : x ≤ y) :
    ∃ d : NatLevel w₀ n, mkZ y x = mkZ d 0 := by
  refine ⟨toNatLevel w₀ n (ofNatLevel w₀ n y - ofNatLevel w₀ n x), ?_⟩
  rw [mkZ_eq_iff]; apply ofNatLevel_injective; have h' := (ofNatLevel_le_iff x y).mpr h
  simp only [ofNatLevel_add, ofNatLevel_zero, ofNatLevel_toNatLevel Fact.out]; omega
private lemma le_of_mkZ_sub {x y d : NatLevel w₀ n} (hd : y + 0 = x + d) : x ≤ y := by
  have hd' := congrArg (ofNatLevel w₀ n) hd
  simp only [ofNatLevel_add, ofNatLevel_zero] at hd'; rw [← ofNatLevel_le_iff]; omega
theorem mem_zSquareExtNonpos_iff (a : ZSquareExt w₀ n) :
    a ≤ .fin 0 ↔ a = .negInf ∨ ∃ x : NatLevel w₀ n, a = .fin (invT (mkZ x 0)) := by
  cases a with
  | negInf => simp | posInf => simp [zSquareExt_not_posInf_le_fin]
  | fin z => induction z using ZSquare.induction_on with | _ x y =>
    simp only [zSquareExt_fin_le_fin, reduceCtorEq, ZSquareExt.fin.injEq, false_or]
    rw [← mkZ_zero, mkZ_le_iff, add_zero, add_zero]
    exact ⟨fun h ↦ let ⟨d, hd⟩ := mkZ_sub_of_le h
      ⟨d, by rw [invT_mkZ, mkZ_eq_iff] at *; exact hd.symm⟩,
      fun ⟨_, hd⟩ ↦ le_of_mkZ_sub (by rw [invT_mkZ, mkZ_eq_iff] at hd; exact hd.symm)⟩
theorem mem_zSquareExtNonneg_iff (a : ZSquareExt w₀ n) :
    .fin 0 ≤ a ↔ a = .posInf ∨ ∃ x : NatLevel w₀ n, a = .fin (mkZ x 0) := by
  cases a with
  | posInf => simp | negInf => simp [zSquareExt_not_fin_le_negInf]
  | fin z => induction z using ZSquare.induction_on with | _ x y =>
    simp only [zSquareExt_fin_le_fin, reduceCtorEq, ZSquareExt.fin.injEq, false_or]
    rw [← mkZ_zero, mkZ_le_iff, zero_add, zero_add]
    exact ⟨mkZ_sub_of_le, fun ⟨_, hd⟩ ↦ le_of_mkZ_sub (by rw [mkZ_eq_iff] at hd; exact hd)⟩
/-- Totalized addition helper on the disjoint cones `ZSquareExtNonpos` and `ZSquareExtNonneg`. -/
def addExtTrunc : ZSquareExt w₀ n → ZSquareExt w₀ n → ZSquareExt w₀ n
  | .negInf, _ => .negInf | _, .negInf => .negInf
  | .posInf, _ => .posInf | _, .posInf => .posInf | .fin x, .fin y => .fin (x + y)
theorem addExtTrunc_nonpos {a b : ZSquareExt w₀ n} (ha : a ≤ .fin 0) (hb : b ≤ .fin 0) :
    addExtTrunc a b ≤ .fin 0 := by
  cases a <;> cases b <;> first
    | exact (zSquareExt_not_posInf_le_fin 0 ha).elim
    | exact (zSquareExt_not_posInf_le_fin 0 hb).elim | exact zSquareExt_negInf_le _
    | exact zSquareExt_fin_le_fin.mpr (add_nonpos (zSquareExt_fin_le_fin.mp ha)
        (zSquareExt_fin_le_fin.mp hb))
theorem addExtTrunc_nonneg {a b : ZSquareExt w₀ n} (ha : .fin 0 ≤ a) (hb : .fin 0 ≤ b) :
    .fin 0 ≤ addExtTrunc a b := by
  cases a <;> cases b <;> first
    | exact (zSquareExt_not_fin_le_negInf 0 ha).elim
    | exact (zSquareExt_not_fin_le_negInf 0 hb).elim | exact zSquareExt_le_posInf _
    | exact zSquareExt_fin_le_fin.mpr (add_nonneg (zSquareExt_fin_le_fin.mp ha)
        (zSquareExt_fin_le_fin.mp hb))
private lemma addExtTrunc_comm (a b : ZSquareExt w₀ n) : addExtTrunc a b = addExtTrunc b a := by
  cases a <;> cases b <;> simp [addExtTrunc, add_comm]
private lemma addExtTrunc_assoc (a b c : ZSquareExt w₀ n) :
    addExtTrunc (addExtTrunc a b) c = addExtTrunc a (addExtTrunc b c) := by
  cases a <;> cases b <;> cases c <;> simp [addExtTrunc, add_assoc]
private lemma addExtTrunc_zero_left (a : ZSquareExt w₀ n) : addExtTrunc (.fin 0) a = a := by
  cases a <;> simp [addExtTrunc]
private lemma addExtTrunc_zero_right (a : ZSquareExt w₀ n) : addExtTrunc a (.fin 0) = a := by
  cases a <;> simp [addExtTrunc]
instance instAddCommMonoidZSquareExtNonpos : AddCommMonoid (ZSquareExtNonpos w₀ n) where
  add a b := ⟨addExtTrunc a.val b.val, addExtTrunc_nonpos a.mem b.mem⟩
  add_assoc a b c := by exact ZSquareExtNonpos.ext (addExtTrunc_assoc a.val b.val c.val)
  zero := ⟨.fin 0, le_rfl⟩
  zero_add a := by exact ZSquareExtNonpos.ext (addExtTrunc_zero_left a.val)
  add_zero a := by exact ZSquareExtNonpos.ext (addExtTrunc_zero_right a.val)
  nsmul := @nsmulRec _ ⟨⟨.fin 0, le_rfl⟩⟩
    ⟨fun a b ↦ ⟨addExtTrunc a.val b.val, addExtTrunc_nonpos a.mem b.mem⟩⟩
  add_comm a b := by exact ZSquareExtNonpos.ext (addExtTrunc_comm a.val b.val)
theorem zSquareExtNonpos_add_eq (a b : ZSquareExtNonpos w₀ n) :
    addExt? a.val b.val = some (a + b).val := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; cases a <;> cases b <;> first
    | exact (zSquareExt_not_posInf_le_fin 0 ha).elim
    | exact (zSquareExt_not_posInf_le_fin 0 hb).elim | rfl
instance instAddCommMonoidZSquareExtNonneg : AddCommMonoid (ZSquareExtNonneg w₀ n) where
  add a b := ⟨addExtTrunc a.val b.val, addExtTrunc_nonneg a.mem b.mem⟩
  add_assoc a b c := by exact ZSquareExtNonneg.ext (addExtTrunc_assoc a.val b.val c.val)
  zero := ⟨.fin 0, le_rfl⟩
  zero_add a := by exact ZSquareExtNonneg.ext (addExtTrunc_zero_left a.val)
  add_zero a := by exact ZSquareExtNonneg.ext (addExtTrunc_zero_right a.val)
  nsmul := @nsmulRec _ ⟨⟨.fin 0, le_rfl⟩⟩
    ⟨fun a b ↦ ⟨addExtTrunc a.val b.val, addExtTrunc_nonneg a.mem b.mem⟩⟩
  add_comm a b := by exact ZSquareExtNonneg.ext (addExtTrunc_comm a.val b.val)
theorem zSquareExtNonneg_add_eq (a b : ZSquareExtNonneg w₀ n) :
    addExt? a.val b.val = some (a + b).val := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; cases a <;> cases b <;> first
    | exact (zSquareExt_not_fin_le_negInf 0 ha).elim
    | exact (zSquareExt_not_fin_le_negInf 0 hb).elim | rfl
/-- Involution `\mathcal{T}_{n,\square}` on `ZSquareExt w₀ n` (`9-embedding.tex` L175–190). -/
def curlyTSquare : ZSquareExt w₀ n → ZSquareExt w₀ n
  | .negInf => .posInf | .fin z => .fin (invT z) | .posInf => .negInf
@[simp] theorem curlyTSquare_fin (z : ZSquare w₀ n) :
    curlyTSquare (.fin z) = .fin (invT z) := by rfl
@[simp] theorem curlyTSquare_negInf : curlyTSquare (.negInf : ZSquareExt w₀ n) = .posInf := by rfl
@[simp] theorem curlyTSquare_posInf : curlyTSquare (.posInf : ZSquareExt w₀ n) = .negInf := by rfl
@[simp] theorem curlyTSquare_curlyTSquare (a : ZSquareExt w₀ n) :
    curlyTSquare (curlyTSquare a) = a := by cases a <;> simp
theorem curlyTSquare_addExt? (a b : ZSquareExt w₀ n) :
    addExt? (curlyTSquare a) (curlyTSquare b) = Option.map curlyTSquare (addExt? a b) := by
  cases a <;> cases b <;> simp [addExt?, ← neg_eq_invT, add_comm]
theorem zSquareExt_fin_zero_le_curlyTSquare {a : ZSquareExt w₀ n} (ha : a ≤ .fin 0) :
    .fin 0 ≤ curlyTSquare a := by
  cases a with
  | negInf => simp | posInf => exact (zSquareExt_not_posInf_le_fin 0 ha).elim
  | fin _ => simp [← neg_eq_invT, zSquareExt_fin_le_fin.mp ha]
theorem zSquareExt_curlyTSquare_le_zero {a : ZSquareExt w₀ n} (ha : .fin 0 ≤ a) :
    curlyTSquare a ≤ .fin 0 := by
  cases a with
  | negInf => exact (zSquareExt_not_fin_le_negInf 0 ha).elim | posInf => simp
  | fin _ => simp [← neg_eq_invT, zSquareExt_fin_le_fin.mp ha]
/-- Extended level-raising map `E_□ : ZSquareExt w₀ n → ZSquareExt w₀ (n + 1)` (L190). -/
def stepESquareExt : ZSquareExt w₀ n → ZSquareExt w₀ (n + 1)
  | .negInf => .negInf | .fin z => .fin (stepESquare z) | .posInf => .posInf
/-- Extended level-lowering map `L_□ : ZSquareExt w₀ (n + 1) → ZSquareExt w₀ n`. -/
def stepLSquareExt : ZSquareExt w₀ (n + 1) → ZSquareExt w₀ n
  | .negInf => .negInf | .fin z => .fin (stepLSquare z) | .posInf => .posInf
@[simp] theorem stepESquareExt_fin (z : ZSquare w₀ n) :
    stepESquareExt (.fin z) = .fin (stepESquare z) := by rfl
@[simp] theorem stepESquareExt_negInf :
    stepESquareExt (.negInf : ZSquareExt w₀ n) = .negInf := by rfl
@[simp] theorem stepESquareExt_posInf :
    stepESquareExt (.posInf : ZSquareExt w₀ n) = .posInf := by rfl
@[simp] theorem stepLSquareExt_stepESquareExt (a : ZSquareExt w₀ n) :
    stepLSquareExt (stepESquareExt a) = a := by cases a <;> simp [stepLSquareExt]
@[simp] theorem stepESquareExt_stepLSquareExt (a : ZSquareExt w₀ (n + 1)) :
    stepESquareExt (stepLSquareExt a) = a := by cases a <;> simp [stepLSquareExt]
end Cones
/-- `\mathcal{T}_{n,\square}` induces `ZSquareExtNonpos w₀ n ≃+ ZSquareExtNonneg w₀ n`. -/
def curlyTSquareAddEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquareExtNonpos w₀ n ≃+ ZSquareExtNonneg w₀ n where
  toFun a := ⟨curlyTSquare a.val, zSquareExt_fin_zero_le_curlyTSquare a.mem⟩
  invFun b := ⟨curlyTSquare b.val, zSquareExt_curlyTSquare_le_zero b.mem⟩
  left_inv _ := ZSquareExtNonpos.ext (curlyTSquare_curlyTSquare _)
  right_inv _ := ZSquareExtNonneg.ext (curlyTSquare_curlyTSquare _)
  map_add' a b := ZSquareExtNonneg.ext (by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    change curlyTSquare (addExtTrunc a b) = addExtTrunc (curlyTSquare a) (curlyTSquare b)
    cases a <;> cases b <;> first
      | exact (zSquareExt_not_posInf_le_fin 0 ha).elim
      | exact (zSquareExt_not_posInf_le_fin 0 hb).elim
      | simp [addExtTrunc, ← neg_eq_invT, add_comm])
end ExtendedIntegers

section ExtendedRealEmbedding
/-- Base-`ω` exponential extended to `EReal`: `⊥ ↦ 0`, `x ↦ exp (x * ln ω)`, `⊤ ↦ ⊤`. -/
noncomputable def expEReal (ω : ℝ) : EReal → EReal :=
  EReal.rec (0 : EReal) (fun x ↦ ((Real.exp (x * Real.log ω) : ℝ) : EReal)) (⊤ : EReal)
@[simp] theorem expEReal_bot (ω : ℝ) : expEReal ω ⊥ = 0 := by rfl
@[simp] theorem expEReal_coe (ω x : ℝ) :
    expEReal ω (x : EReal) = ((Real.exp (x * Real.log ω) : ℝ) : EReal) := by rfl
@[simp] theorem expEReal_top (ω : ℝ) : expEReal ω ⊤ = ⊤ := by rfl
@[simp] theorem expEReal_zero (ω : ℝ) : expEReal ω (0 : EReal) = 1 := by
  rw [← EReal.coe_zero, expEReal_coe, zero_mul, Real.exp_zero, EReal.coe_one]
theorem expEReal_coe_natCast {ω : ℝ} (hω : 0 < ω) (k : ℕ) :
    expEReal ω ((k : ℕ) : EReal) = ((ω ^ k : ℝ) : EReal) := by
  rw [← EReal.coe_natCast, expEReal_coe]; congr 1; induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, Real.exp_log hω, pow_succ]
theorem expEReal_strictMono {ω : ℝ} (hω : 1 < ω) : StrictMono (expEReal ω) := by
  have hlog := Real.log_pos hω
  intro a b hab; induction a using EReal.rec <;> induction b using EReal.rec <;> first
    | exact (not_top_lt hab).elim | exact (lt_irrefl _ hab).elim | exact (not_lt_bot hab).elim
    | (simp; done) | (simp only [expEReal_bot, expEReal_coe, EReal.coe_pos]; exact Real.exp_pos _)
    | (simp only [expEReal_coe, EReal.coe_lt_coe_iff] at hab ⊢
       exact Real.exp_strictMono (mul_lt_mul_of_pos_right hab hlog))
theorem expEReal_injective {ω : ℝ} (hω : 1 < ω) : Function.Injective (expEReal ω) :=
  (expEReal_strictMono hω).injective

/-- Base-`ω` logarithm on `EReal`, left-inverse to `expEReal ω` for `1 < ω`. -/
noncomputable def logEReal (ω : ℝ) : EReal → EReal :=
  EReal.rec ⊥ (fun x ↦ if 0 < x then ((Real.log x / Real.log ω : ℝ) : EReal) else ⊥) ⊤
@[simp] theorem logEReal_bot (ω : ℝ) : logEReal ω ⊥ = ⊥ := by rfl
@[simp] theorem logEReal_top (ω : ℝ) : logEReal ω ⊤ = ⊤ := by rfl
theorem logEReal_coe (ω x : ℝ) : logEReal ω (x : EReal) =
    if 0 < x then ((Real.log x / Real.log ω : ℝ) : EReal) else ⊥ := by rfl
@[simp] theorem logEReal_zero (ω : ℝ) : logEReal ω 0 = ⊥ := by
  rw [← EReal.coe_zero, logEReal_coe]; simp
theorem logEReal_coe_pos (ω : ℝ) {x : ℝ} (hx : 0 < x) :
    logEReal ω (x : EReal) = ((Real.log x / Real.log ω : ℝ) : EReal) := by simp [logEReal_coe, hx]
@[simp] theorem logEReal_expEReal {ω : ℝ} (hω : 1 < ω) (x : EReal) :
    logEReal ω (expEReal ω x) = x := by
  have hlog := (Real.log_pos hω).ne'; induction x using EReal.rec with
  | bot => simp | top => simp
  | coe _ => rw [expEReal_coe, logEReal_coe_pos ω (Real.exp_pos _), Real.log_exp,
      mul_div_cancel_right₀ _ hlog]
@[simp] theorem iterate_logEReal_iterate_expEReal {ω : ℝ} (hω : 1 < ω) (n : ℕ) (x : EReal) :
    (logEReal ω)^[n] ((expEReal ω)^[n] x) = x := by
  induction n generalizing x with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', logEReal_expEReal hω, ih]
private lemma iterate_logEReal_top (ω : ℝ) (n : ℕ) : (logEReal ω)^[n] ⊤ = ⊤ :=
  Function.iterate_fixed (logEReal_top ω) n
private lemma iterate_expEReal_top (ω : ℝ) (n : ℕ) : (expEReal ω)^[n] ⊤ = ⊤ :=
  Function.iterate_fixed (expEReal_top ω) n

/-- Level-`n` additive zero `0_n = exp_ω^[n](0)` in `EReal`. -/
noncomputable def zeroEReal (ω : ℝ) (n : ℕ) : EReal := (expEReal ω)^[n] (0 : EReal)
/-- Predecessor zero `0_{n-1} = exp_ω^[n](⊥)` in `EReal`. -/
noncomputable def zeroPredEReal (ω : ℝ) (n : ℕ) : EReal := (expEReal ω)^[n] ⊥
@[simp] theorem zeroPredEReal_zero (ω : ℝ) : zeroPredEReal ω 0 = ⊥ := by rfl
@[simp] theorem zeroPredEReal_succ (ω : ℝ) (n : ℕ) : zeroPredEReal ω (n + 1) = zeroEReal ω n := by
  rw [zeroPredEReal, Function.iterate_succ_apply, expEReal_bot, zeroEReal]
@[simp] theorem expEReal_zeroPredEReal (ω : ℝ) (n : ℕ) :
    expEReal ω (zeroPredEReal ω n) = zeroPredEReal ω (n + 1) :=
  (Function.iterate_succ_apply' (expEReal ω) n ⊥).symm

/-- Extended embedding `ψ : ℕ∞ → EReal` sending `k ↦ k` and `∞ ↦ ⊤`. -/
noncomputable def psiExt : ℕ∞ → EReal := ENat.recTopCoe (⊤ : EReal) (fun k : ℕ ↦ (k : EReal))
@[simp] theorem psiExt_coe (k : ℕ) : psiExt (k : ℕ∞) = (k : EReal) := by rfl
@[simp] theorem psiExt_top : psiExt ⊤ = ⊤ := by rfl
theorem psiExt_expExt {w₀ : ℕ} (hw : 2 ≤ w₀) (a : ℕ∞) :
    expEReal (w₀ : ℝ) (psiExt a) = psiExt (expExt w₀ a) := by
  have hw0 : (0 : ℝ) < (w₀ : ℝ) := by positivity
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    rw [psiExt_coe, expExt_coe, psiExt_coe, expEReal_coe_natCast hw0 k, E_eq_pow]; norm_cast

/-- Equation `eq:baki1` (`9-embedding.tex` L184): `exp_ω(ψ(∞)) = ψ(∞)`. -/
theorem eq_baki1 (w₀ : ℕ) : expEReal (w₀ : ℝ) (psiExt ⊤) = psiExt ⊤ := by simp

private theorem zSquareRingEquivInt_stepESquare {w₀ n : ℕ} [Fact (2 ≤ w₀)] (z : ZSquare w₀ n) :
    zSquareRingEquivInt w₀ (n + 1) (stepESquare z) = zSquareRingEquivInt w₀ n z := by
  induction z using ZSquare.induction_on with | _ x y =>
    simp only [stepESquare_mkZ, zSquareRingEquivInt_mkZ, ofNatLevel_def,
      NatLevel.stepE_val, Function.iterate_succ_apply, L_E Fact.out]

/-- Extended embedding `\psi_\square` mapping `(n, ZSquareExt w₀ n)` into `EReal`. -/
noncomputable def psiSquareExt (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    (n : ℕ) × ZSquareExt w₀ n → EReal
  | ⟨n, .negInf⟩ => zeroPredEReal (w₀ : ℝ) n
  | ⟨n, .fin z⟩ => (expEReal (w₀ : ℝ))^[n] ((zSquareRingEquivInt w₀ n z : ℝ) : EReal)
  | ⟨_, .posInf⟩ => ⊤
@[simp] theorem psiSquareExt_negInf (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    psiSquareExt w₀ ⟨n, .negInf⟩ = zeroPredEReal (w₀ : ℝ) n := by rfl
@[simp] theorem psiSquareExt_fin (w₀ n : ℕ) [Fact (2 ≤ w₀)] (z : ZSquare w₀ n) :
    psiSquareExt w₀ ⟨n, .fin z⟩ =
      (expEReal (w₀ : ℝ))^[n] ((zSquareRingEquivInt w₀ n z : ℝ) : EReal) := by rfl
@[simp] theorem psiSquareExt_posInf (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    psiSquareExt w₀ ⟨n, .posInf⟩ = ⊤ := by rfl
theorem expEReal_psiSquareExt {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquareExt w₀ n) :
    expEReal (w₀ : ℝ) (psiSquareExt w₀ ⟨n, a⟩) = psiSquareExt w₀ ⟨n + 1, stepESquareExt a⟩ := by
  cases a with | negInf => simp [expEReal_zeroPredEReal] | posInf => simp | fin _ =>
    simp only [psiSquareExt_fin, stepESquareExt_fin, zSquareRingEquivInt_stepESquare]
    rw [← Function.iterate_succ_apply' (expEReal (w₀ : ℝ))]

/-- Equation `eq:baki2` (`9-embedding.tex` L192). -/
theorem eq_baki2 (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    expEReal (w₀ : ℝ) (psiSquareExt w₀ ⟨0, .posInf⟩) = psiSquareExt w₀ ⟨0, .posInf⟩ := by simp
/-- Equation `9-embedding.tex` L196. -/
theorem expEReal_psiSquareExt_posInf_zero (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    expEReal (w₀ : ℝ) (psiSquareExt w₀ ⟨0, .posInf⟩) = psiSquareExt w₀ ⟨1, .posInf⟩ := by simp
/-- Equation `eq:baki3` (`9-embedding.tex` L200). -/
theorem eq_baki3 (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    psiSquareExt w₀ ⟨1, .posInf⟩ = psiSquareExt w₀ ⟨0, .posInf⟩ := by rfl
/-- Equation `eq:baki4` (`9-embedding.tex` L204). -/
theorem eq_baki4 (w₀ : ℕ) [Fact (2 ≤ w₀)] (n : ℕ) :
    psiSquareExt w₀ ⟨n + 1, .posInf⟩ = psiSquareExt w₀ ⟨n, .posInf⟩ := by rfl
/-- Equation `eq:enzo` (`9-embedding.tex` L208). -/
theorem eq_enzo (w₀ : ℕ) [Fact (2 ≤ w₀)] : zeroEReal (w₀ : ℝ) 0 = psiSquareExt w₀ ⟨0, .fin 0⟩ ∧
    psiSquareExt w₀ ⟨0, .fin 0⟩ = psiSquareExt w₀ ⟨1, .negInf⟩ := by simp [zeroEReal]
/-- Higher-level `eq:enzo` identity (`9-embedding.tex` L212). -/
theorem eq_enzo_level (w₀ : ℕ) [Fact (2 ≤ w₀)] (n : ℕ) :
    zeroEReal (w₀ : ℝ) n = psiSquareExt w₀ ⟨n, .fin 0⟩ ∧
      psiSquareExt w₀ ⟨n, .fin 0⟩ = psiSquareExt w₀ ⟨n + 1, .negInf⟩ := by simp [zeroEReal]
/-- Level `-1` identity (`9-embedding.tex` L216). -/
theorem eq_enzo_neg_one (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    zeroPredEReal (w₀ : ℝ) 0 = ⊥ ∧ ⊥ = psiSquareExt w₀ ⟨0, .negInf⟩ ∧
      logEReal (w₀ : ℝ) (psiSquareExt w₀ ⟨0, .fin 0⟩) = psiSquareExt w₀ ⟨0, .negInf⟩ := by simp

private lemma one_lt_cast_w0 (w₀ : ℕ) [Fact (2 ≤ w₀)] : (1 : ℝ) < (w₀ : ℝ) := by
  have hw : 2 ≤ w₀ := Fact.out; exact_mod_cast (by omega : 1 < w₀)
theorem psiSquareExt_level_injective (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Function.Injective (fun a : ZSquareExt w₀ n ↦ psiSquareExt w₀ ⟨n, a⟩) := by
  have hω := one_lt_cast_w0 w₀; intro a b hab
  have hlog := congrArg ((logEReal (w₀ : ℝ))^[n]) hab
  cases a <;> cases b <;>
    simp only [psiSquareExt_negInf, psiSquareExt_fin, psiSquareExt_posInf, zeroPredEReal,
      iterate_logEReal_iterate_expEReal hω, iterate_logEReal_top] at hlog <;> first
    | rfl | exact (EReal.bot_ne_coe _ hlog).elim | exact (EReal.coe_ne_bot _ hlog).elim
    | exact (EReal.coe_ne_top _ hlog).elim | exact (EReal.top_ne_coe _ hlog).elim
    | exact (ne_of_lt (bot_lt_top : (⊥ : EReal) < ⊤) hlog).elim
    | exact (ne_of_lt (bot_lt_top : (⊥ : EReal) < ⊤) hlog.symm).elim
    | (simp only [EReal.coe_eq_coe_iff, Int.cast_inj] at hlog
       exact congrArg ZSquareExt.fin ((zSquareRingEquivInt w₀ n).injective hlog))

/-- Embedded integer level set `\mathbb{Z}_n = \exp_ω^n(ℤ) ⊆ EReal`. -/
noncomputable def intRealSet (ω : ℝ) (n : ℕ) : Set EReal :=
  (expEReal ω)^[n] '' Set.range (fun k : ℤ ↦ ((k : ℝ) : EReal))
/-- Embedded natural level set `\mathbb{N}_n = \exp_ω^n(ℕ) ⊆ EReal`. -/
noncomputable def natRealSet (ω : ℝ) (n : ℕ) : Set EReal :=
  (expEReal ω)^[n] '' Set.range (fun k : ℕ ↦ ((k : ℝ) : EReal))
/-- Union `U_{\mathbb{Z}} = \bigcup_{n \in \mathbb{N}} \mathbb{Z}_n ⊆ EReal`. -/
noncomputable def unionIntRealSet (ω : ℝ) : Set EReal := ⋃ n : ℕ, intRealSet ω n
/-- Embedded real level set `\mathbb{R}_n = \exp_ω^n(ℝ) ⊆ EReal`. -/
noncomputable def realRealSet (ω : ℝ) (n : ℕ) : Set EReal :=
  (expEReal ω)^[n] '' Set.range Real.toEReal
@[simp] theorem mem_realRealSet_iff {ω : ℝ} {n : ℕ} {y : EReal} :
    y ∈ realRealSet ω n ↔ ∃ x : ℝ, (expEReal ω)^[n] (x : EReal) = y := by
  simp [realRealSet]
@[simp] theorem mem_intRealSet_iff {ω : ℝ} {n : ℕ} {y : EReal} :
    y ∈ intRealSet ω n ↔ ∃ k : ℤ, (expEReal ω)^[n] ((k : ℝ) : EReal) = y := by simp [intRealSet]
@[simp] theorem mem_natRealSet_iff {ω : ℝ} {n : ℕ} {y : EReal} :
    y ∈ natRealSet ω n ↔ ∃ k : ℕ, (expEReal ω)^[n] ((k : ℝ) : EReal) = y := by simp [natRealSet]

/-- Level-`n` image identity (`9-embedding.tex` L226). -/
theorem range_psiSquareExt_level (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Set.range (fun a : ZSquareExt w₀ n ↦ psiSquareExt w₀ ⟨n, a⟩) =
      intRealSet (w₀ : ℝ) n ∪ {zeroPredEReal (w₀ : ℝ) n, ⊤} := by
  ext y; simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_intRealSet_iff]; constructor
  · rintro ⟨_ | z | _, rfl⟩
    exacts [Or.inr (Or.inl rfl), Or.inl ⟨zSquareRingEquivInt w₀ n z, rfl⟩, Or.inr (Or.inr rfl)]
  · rintro (⟨k, rfl⟩ | rfl | rfl)
    exacts [⟨.fin ((zSquareRingEquivInt w₀ n).symm k), by simp⟩, ⟨.negInf, rfl⟩, ⟨.posInf, rfl⟩]

/-- Global image identity (`9-embedding.tex` L220–222). -/
theorem range_psiSquareExt (w₀ : ℕ) [Fact (2 ≤ w₀)] :
    Set.range (psiSquareExt w₀) = unionIntRealSet (w₀ : ℝ) ∪ {⊥, ⊤} := by
  ext y; simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    unionIntRealSet, Set.mem_iUnion, mem_intRealSet_iff]; constructor
  · rintro ⟨⟨n, _ | z | _⟩, rfl⟩
    · cases n with
      | zero => exact Or.inr (Or.inl rfl) | succ m => exact Or.inl ⟨m, 0, by simp [zeroEReal]⟩
    · exact Or.inl ⟨n, zSquareRingEquivInt w₀ n z, rfl⟩
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨n, k, rfl⟩ | rfl | rfl)
    exacts [⟨⟨n, .fin ((zSquareRingEquivInt w₀ n).symm k)⟩, by simp⟩,
      ⟨⟨0, .negInf⟩, rfl⟩, ⟨⟨0, .posInf⟩, rfl⟩]

/-- Partial addition on `EReal`, undefined (`none`) on `(⊥, ⊤)` and `(⊤, ⊥)`. -/
noncomputable def addEReal? (a b : EReal) : Option EReal :=
  if (a = ⊥ ∧ b = ⊤) ∨ (a = ⊤ ∧ b = ⊥) then none else some (a + b)
@[simp] theorem addEReal?_coe_coe (x y : ℝ) :
    addEReal? (x : EReal) (y : EReal) = some ((x + y : ℝ) : EReal) := by
  simp [addEReal?, EReal.coe_add]
@[simp] theorem addEReal?_bot_top : addEReal? (⊥ : EReal) ⊤ = none := by simp [addEReal?]
@[simp] theorem addEReal?_top_bot : addEReal? (⊤ : EReal) ⊥ = none := by simp [addEReal?]
/-- Extended operation `\bullet_n` on `\mathbb{R}_n ∪ {0_{n-1}, ψ(∞)}` (L232–236). -/
noncomputable def bulletEReal (ω : ℝ) (n : ℕ) (a b : EReal) : Option EReal :=
  (addEReal? ((logEReal ω)^[n] a) ((logEReal ω)^[n] b)).map ((expEReal ω)^[n])
/-- Involution `\mathcal{T}_n` on `\mathbb{R}_n ∪ {0_{n-1}, ψ(∞)}` (L228–239). -/
noncomputable def curlyTReal (ω : ℝ) (n : ℕ) (a : EReal) : EReal :=
  (expEReal ω)^[n] (-((logEReal ω)^[n] a))
theorem bulletEReal_comm (ω : ℝ) (n : ℕ) (a b : EReal) :
    bulletEReal ω n a b = bulletEReal ω n b a := by
  simp [bulletEReal, addEReal?, or_comm, and_comm, add_comm]
theorem curlyTReal_psiSquareExt {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquareExt w₀ n) :
    curlyTReal (w₀ : ℝ) n (psiSquareExt w₀ ⟨n, a⟩) = psiSquareExt w₀ ⟨n, curlyTSquare a⟩ := by
  have hω := one_lt_cast_w0 w₀; cases a with
  | negInf => simp [curlyTReal, zeroPredEReal, iterate_logEReal_iterate_expEReal hω,
      iterate_expEReal_top]
  | posInf => simp [curlyTReal, zeroPredEReal, iterate_logEReal_top]
  | fin _ => simp only [curlyTReal, psiSquareExt_fin, iterate_logEReal_iterate_expEReal hω,
      curlyTSquare_fin, ← EReal.coe_neg, ← Int.cast_neg, ← neg_eq_invT, map_neg]
/-- Equation `9-embedding.tex` L239: `\mathcal{T}_n ψ(∞) = 0_{n-1}`. -/
theorem curlyTReal_top (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    curlyTReal (w₀ : ℝ) n ⊤ = zeroPredEReal (w₀ : ℝ) n := by
  simpa using curlyTReal_psiSquareExt (w₀ := w₀) (n := n) .posInf
theorem bulletEReal_zeroPred_right {w₀ n : ℕ} [Fact (2 ≤ w₀)] {a : EReal}
    (ha : a ∈ intRealSet (w₀ : ℝ) n ∪ {zeroPredEReal (w₀ : ℝ) n}) :
    bulletEReal (w₀ : ℝ) n a (zeroPredEReal (w₀ : ℝ) n) = some (zeroPredEReal (w₀ : ℝ) n) := by
  have hω := one_lt_cast_w0 w₀; rcases ha with ⟨_, ⟨_, rfl⟩, rfl⟩ | rfl <;>
    simp [bulletEReal, addEReal?, zeroPredEReal, iterate_logEReal_iterate_expEReal hω]
theorem bulletEReal_top_right {w₀ n : ℕ} [Fact (2 ≤ w₀)] {a : EReal}
    (ha : a ∈ intRealSet (w₀ : ℝ) n ∪ {⊤}) : bulletEReal (w₀ : ℝ) n a ⊤ = some ⊤ := by
  have hω := one_lt_cast_w0 w₀; rcases ha with ⟨_, ⟨_, rfl⟩, rfl⟩ | rfl <;> simp [bulletEReal,
    addEReal?, iterate_logEReal_top, iterate_expEReal_top, iterate_logEReal_iterate_expEReal hω]
theorem bulletEReal_zeroPred_right_real {w₀ n : ℕ} [Fact (2 ≤ w₀)] {a : EReal}
    (ha : a ∈ realRealSet (w₀ : ℝ) n ∪ {zeroPredEReal (w₀ : ℝ) n}) :
    bulletEReal (w₀ : ℝ) n a (zeroPredEReal (w₀ : ℝ) n) =
      some (zeroPredEReal (w₀ : ℝ) n) := by
  have hω := one_lt_cast_w0 w₀
  rcases ha with ⟨_, ⟨_, rfl⟩, rfl⟩ | rfl <;>
    simp [bulletEReal, addEReal?, zeroPredEReal, iterate_logEReal_iterate_expEReal hω]

theorem bulletEReal_top_right_real {w₀ n : ℕ} [Fact (2 ≤ w₀)] {a : EReal}
    (ha : a ∈ realRealSet (w₀ : ℝ) n ∪ {⊤}) :
    bulletEReal (w₀ : ℝ) n a ⊤ = some ⊤ := by
  have hω := one_lt_cast_w0 w₀
  rcases ha with ⟨_, ⟨_, rfl⟩, rfl⟩ | rfl <;> simp [bulletEReal, addEReal?,
    iterate_logEReal_top, iterate_expEReal_top, iterate_logEReal_iterate_expEReal hω]
theorem bulletEReal_psiSquareExt {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquareExt w₀ n) :
    bulletEReal (w₀ : ℝ) n (psiSquareExt w₀ ⟨n, a⟩) (psiSquareExt w₀ ⟨n, b⟩) =
      Option.map (fun s ↦ psiSquareExt w₀ ⟨n, s⟩) (addExt? a b) := by
  have hω := one_lt_cast_w0 w₀; cases a <;> cases b <;>
    simp [bulletEReal, addExt?, addEReal?, zeroPredEReal, iterate_logEReal_top,
      iterate_expEReal_top, iterate_logEReal_iterate_expEReal hω]

/-- Submonoid `{0_{n-1}} ∪ \mathcal{T}_n \mathbb{N}_n ⊆ EReal` under `\bullet_n` (L237). -/
@[ext]
structure NegNatRealExt (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type where
  /-- Underlying extended real number. -/ val : EReal
  /-- Witness in `{0_{n-1}} ∪ \mathcal{T}_n \mathbb{N}_n`. -/ mem : val ∈
    insert (zeroPredEReal (w₀ : ℝ) n) (curlyTReal (w₀ : ℝ) n '' natRealSet (w₀ : ℝ) n)
/-- Submonoid `\mathbb{N}_n ∪ {ψ(∞)} ⊆ EReal` under `\bullet_n` (L237). -/
@[ext]
structure NatRealExt (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type where
  /-- Underlying extended real number. -/ val : EReal
  /-- Witness in `\mathbb{N}_n ∪ {⊤}`. -/ mem : val ∈ insert (⊤ : EReal) (natRealSet (w₀ : ℝ) n)

/-- Canonical bijection `ZSquareExtNonneg w₀ n ≃ NatRealExt w₀ n`. -/
noncomputable def zSquareNonnegEquivNatRealExt (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquareExtNonneg w₀ n ≃ NatRealExt w₀ n :=
  Equiv.ofBijective (fun a ↦ ⟨psiSquareExt w₀ ⟨n, a.val⟩, by
    rcases (mem_zSquareExtNonneg_iff a.val).mp a.mem with ha | ⟨x, ha⟩; · rw [ha]; simp
    · refine Set.mem_insert_of_mem _ (mem_natRealSet_iff.mpr ⟨ofNatLevel w₀ n x, ?_⟩)
      simp [ha, ofNatLevel_zero]⟩)
    ⟨fun _ _ h ↦ ZSquareExtNonneg.ext
      (psiSquareExt_level_injective w₀ n (congrArg NatRealExt.val h)), fun ⟨y, hy⟩ ↦ by
        rcases hy with rfl | hmem; · exact ⟨⟨.posInf, by simp⟩, rfl⟩
        obtain ⟨k, rfl⟩ := mem_natRealSet_iff.mp hmem
        exact ⟨⟨.fin (natCastSquare w₀ n k), (mem_zSquareExtNonneg_iff _).mpr
          (Or.inr ⟨toNatLevel w₀ n k, by rw [natCastSquare_def]⟩)⟩, NatRealExt.ext
          (by simp [natCastSquare_def, ofNatLevel_toNatLevel Fact.out, ofNatLevel_zero])⟩⟩
/-- Canonical bijection `ZSquareExtNonpos w₀ n ≃ NegNatRealExt w₀ n`. -/
noncomputable def zSquareNonposEquivNegNatRealExt (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquareExtNonpos w₀ n ≃ NegNatRealExt w₀ n :=
  Equiv.ofBijective (fun a ↦ ⟨psiSquareExt w₀ ⟨n, a.val⟩, by
    rcases (mem_zSquareExtNonpos_iff a.val).mp a.mem with ha | ⟨x, ha⟩; · rw [ha]; simp
    · refine Set.mem_insert_of_mem _ ⟨(expEReal (w₀ : ℝ))^[n] ((ofNatLevel w₀ n x : ℕ) : ℝ),
        mem_natRealSet_iff.mpr ⟨ofNatLevel w₀ n x, rfl⟩, ?_⟩
      simp [curlyTReal, ha, iterate_logEReal_iterate_expEReal (one_lt_cast_w0 w₀),
        ofNatLevel_zero]⟩)
    ⟨fun _ _ h ↦ ZSquareExtNonpos.ext
      (psiSquareExt_level_injective w₀ n (congrArg NegNatRealExt.val h)), fun ⟨y, hy⟩ ↦ by
        rcases hy with rfl | ⟨u, hmem, rfl⟩; · exact ⟨⟨.negInf, by simp⟩, rfl⟩
        obtain ⟨k, rfl⟩ := mem_natRealSet_iff.mp hmem
        exact ⟨⟨.fin (invT (natCastSquare w₀ n k)), (mem_zSquareExtNonpos_iff _).mpr
          (Or.inr ⟨toNatLevel w₀ n k, by rw [natCastSquare_def]⟩)⟩, NegNatRealExt.ext (by
          simp [natCastSquare_def, ofNatLevel_zero, ofNatLevel_toNatLevel Fact.out, curlyTReal,
            iterate_logEReal_iterate_expEReal (one_lt_cast_w0 w₀)])⟩⟩

noncomputable instance instAddCommMonoidNatRealExt {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    AddCommMonoid (NatRealExt w₀ n) :=
  let e := zSquareNonnegEquivNatRealExt w₀ n; let : Zero (NatRealExt w₀ n) := ⟨e 0⟩
  let : Add (NatRealExt w₀ n) := ⟨fun a b ↦ e (e.symm a + e.symm b)⟩
  let : SMul ℕ (NatRealExt w₀ n) := ⟨fun k a ↦ e (k • e.symm a)⟩
  e.symm.injective.addCommMonoid _ (e.symm_apply_apply 0)
    (fun _ _ ↦ e.symm_apply_apply _) (fun _ _ ↦ e.symm_apply_apply _)
noncomputable instance instAddCommMonoidNegNatRealExt {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    AddCommMonoid (NegNatRealExt w₀ n) :=
  let e := zSquareNonposEquivNegNatRealExt w₀ n; let : Zero (NegNatRealExt w₀ n) := ⟨e 0⟩
  let : Add (NegNatRealExt w₀ n) := ⟨fun a b ↦ e (e.symm a + e.symm b)⟩
  let : SMul ℕ (NegNatRealExt w₀ n) := ⟨fun k a ↦ e (k • e.symm a)⟩
  e.symm.injective.addCommMonoid _ (e.symm_apply_apply 0)
    (fun _ _ ↦ e.symm_apply_apply _) (fun _ _ ↦ e.symm_apply_apply _)

/-- Additive monoid isomorphism `ZSquareExtNonneg w₀ n ≃+ NatRealExt w₀ n`. -/
noncomputable def psiSquareExtNonnegEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquareExtNonneg w₀ n ≃+ NatRealExt w₀ n where
  toEquiv := zSquareNonnegEquivNatRealExt w₀ n
  map_add' a b := by
    let e := zSquareNonnegEquivNatRealExt w₀ n
    change e (a + b) = e (e.symm (e a) + e.symm (e b)); simp
/-- Additive monoid isomorphism `ZSquareExtNonpos w₀ n ≃+ NegNatRealExt w₀ n`. -/
noncomputable def psiSquareExtNonposEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquareExtNonpos w₀ n ≃+ NegNatRealExt w₀ n where
  toEquiv := zSquareNonposEquivNegNatRealExt w₀ n
  map_add' a b := by
    let e := zSquareNonposEquivNegNatRealExt w₀ n
    change e (a + b) = e (e.symm (e a) + e.symm (e b)); simp
theorem natRealExt_add_eq_bulletEReal {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatRealExt w₀ n) :
    bulletEReal (w₀ : ℝ) n a.val b.val = some (a + b).val := by
  let e := psiSquareExtNonnegEquiv w₀ n; rw [← e.apply_symm_apply a, ← e.apply_symm_apply b,
    ← map_add]; exact (bulletEReal_psiSquareExt _ _).trans (by rw [zSquareExtNonneg_add_eq]; rfl)
theorem negNatRealExt_add_eq_bulletEReal {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NegNatRealExt w₀ n) :
    bulletEReal (w₀ : ℝ) n a.val b.val = some (a + b).val := by
  let e := psiSquareExtNonposEquiv w₀ n; rw [← e.apply_symm_apply a, ← e.apply_symm_apply b,
    ← map_add]; exact (bulletEReal_psiSquareExt _ _).trans (by rw [zSquareExtNonpos_add_eq]; rfl)

/-- Monoid isomorphism `\mathcal{T}_n : ({0_{n-1}} ∪ \mathcal{T}_n \mathbb{N}_n, •_n) ≃+
(\mathbb{N}_n ∪ {ψ(∞)}, •_n)` (`9-embedding.tex` L237). -/
noncomputable def curlyTRealAddEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    NegNatRealExt w₀ n ≃+ NatRealExt w₀ n :=
  (psiSquareExtNonposEquiv w₀ n).symm.trans
    ((curlyTSquareAddEquiv w₀ n).trans (psiSquareExtNonnegEquiv w₀ n))
theorem curlyTRealAddEquiv_val {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NegNatRealExt w₀ n) :
    (curlyTRealAddEquiv w₀ n a).val = curlyTReal (w₀ : ℝ) n a.val := by
  rw [congrArg NegNatRealExt.val ((psiSquareExtNonposEquiv w₀ n).apply_symm_apply a).symm]
  exact (curlyTReal_psiSquareExt _).symm
end ExtendedRealEmbedding

section AsymptoticTowerAndErratum4

/-- Asymptotic `ω → ∞` tower carrier wrapping `Option (ℕ × ℕ+)`: `none` represents `0_{R_0}`
and `some (n, k)` represents `\mathcal{E}^n(k)` (`9-embedding.tex` L245, L272). -/
@[ext]
structure AsympNat : Type where
  /-- Underlying `Option (ℕ × ℕ+)` representation. -/ val : Option (ℕ × ℕ+)
  deriving DecidableEq

/-- Base zero `0 ∈ R_0 \ R_1`. -/ def asympZero : AsympNat := ⟨none⟩
/-- Tower element `\mathcal{E}^n(k)` (`k ≥ 1`). -/ def asympTerm (n : ℕ) (k : ℕ+) : AsympNat :=
  ⟨some (n, k)⟩
@[simp] theorem asympZero_ne_term (n : ℕ) (k : ℕ+) : asympZero ≠ asympTerm n k :=
  fun h ↦ by cases congrArg AsympNat.val h
@[simp] theorem asympTerm_ne_zero (n : ℕ) (k : ℕ+) : asympTerm n k ≠ asympZero :=
  (asympZero_ne_term n k).symm
@[simp] theorem asympTerm_inj {n₁ n₂ : ℕ} {k₁ k₂ : ℕ+} :
    asympTerm n₁ k₁ = asympTerm n₂ k₂ ↔ n₁ = n₂ ∧ k₁ = k₂ := by simp [asympTerm, AsympNat.ext_iff]

/-- Asymptotic exponential `\mathcal{E} : AsympNat → AsympNat`. -/
def asympE (a : AsympNat) : AsympNat :=
  match a.val with | none => asympTerm 0 1 | some (n, k) => asympTerm (n + 1) k
/-- Asymptotic logarithm `\mathcal{L} : AsympNat → AsympNat`, left-inverse to `asympE`. -/
def asympL (a : AsympNat) : AsympNat :=
  match a.val with
  | none => asympZero | some (0, _) => asympZero | some (n + 1, k) => asympTerm n k
@[simp] theorem asympE_zero : asympE asympZero = asympTerm 0 1 := by rfl
@[simp] theorem asympE_term (n : ℕ) (k : ℕ+) :
    asympE (asympTerm n k) = asympTerm (n + 1) k := by rfl
@[simp] theorem asympL_zero : asympL asympZero = asympZero := by rfl
@[simp] theorem asympL_term_zero (k : ℕ+) : asympL (asympTerm 0 k) = asympZero := by rfl
@[simp] theorem asympL_term_succ (n : ℕ) (k : ℕ+) :
    asympL (asympTerm (n + 1) k) = asympTerm n k := by rfl
@[simp] theorem asympL_asympE (a : AsympNat) : asympL (asympE a) = a := by
  rcases a with ⟨_ | ⟨_, _⟩⟩ <;> rfl
theorem asympE_injective : Function.Injective asympE :=
  Function.LeftInverse.injective asympL_asympE
theorem asympE_eq_iff (a b : AsympNat) : asympE a = asympE b ↔ a = b := asympE_injective.eq_iff
@[simp] theorem asympE_iterate_zero (n : ℕ) :
    asympE^[n] asympZero = match n with | 0 => asympZero | m + 1 => asympTerm m 1 := by
  induction n with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; cases n <;> rfl
@[simp] theorem asympE_iterate_term (n m : ℕ) (k : ℕ+) :
    asympE^[n] (asympTerm m k) = asympTerm (n + m) k := by
  induction n with | zero => simp | succ _ ih =>
    simp [Function.iterate_succ_apply', ih, Nat.succ_add]
theorem asympE_iterate_succ_zero (n : ℕ) :
    asympE^[n + 1] asympZero = asympE^[n] (asympTerm 0 1) := by simp

/-- Order-embedding from `AsympNat` into `WithBot (Lex (ℕ × ℕ+))`. -/
def asympToWithBot (a : AsympNat) : WithBot (Lex (ℕ × ℕ+)) :=
  Option.elim a.val ⊥ fun p ↦ ((toLex p : Lex (ℕ × ℕ+)) : WithBot (Lex (ℕ × ℕ+)))
theorem asympToWithBot_injective : Function.Injective asympToWithBot := by
  rintro ⟨a⟩ ⟨b⟩ h; cases a <;> cases b <;> simp only [asympToWithBot, Option.elim] at h <;> first
    | rfl | exact (WithBot.bot_ne_coe h).elim | exact (WithBot.coe_ne_bot h).elim
    | exact congrArg (fun p ↦ AsympNat.mk (some p)) (WithBot.coe_injective h)
instance instLinearOrderAsympNat : LinearOrder AsympNat :=
  LinearOrder.lift' asympToWithBot asympToWithBot_injective
theorem asympE_strictMono : StrictMono asympE := by
  rintro ⟨a⟩ ⟨b⟩ hab; change asympToWithBot ⟨a⟩ < asympToWithBot ⟨b⟩ at hab
  change asympToWithBot (asympE ⟨a⟩) < asympToWithBot (asympE ⟨b⟩)
  rcases a with _ | ⟨n₁, k₁⟩ <;> rcases b with _ | ⟨n₂, k₂⟩ <;>
    simp only [asympE, asympTerm, asympToWithBot, Option.elim, WithBot.coe_lt_coe,
      Prod.Lex.lt_iff] at hab ⊢ <;> first
    | exact (lt_irrefl _ hab).elim | exact Or.inl (Nat.zero_lt_succ n₂)
    | exact (not_lt_bot hab).elim
    | exact hab.elim (fun h ↦ Or.inl (Nat.succ_lt_succ h))
        fun ⟨h, hk⟩ ↦ Or.inr ⟨congrArg Nat.succ h, hk⟩
theorem asympE_le_iff (a b : AsympNat) : asympE a ≤ asympE b ↔ a ≤ b :=
  asympE_strictMono.le_iff_le

/-- Level sets `R_n = \mathcal{E}^n(R_0)` (`9-embedding.tex` L245, L272). -/
def asympLevelSet : ℕ → Set AsympNat
  | 0 => {x | x = asympZero ∨ ∃ k : ℕ+, x = asympTerm 0 k} | n + 1 => asympE '' asympLevelSet n
/-- Nonzero level sets `R_n^* = R_n \ {\mathcal{E}^n(0)}`. -/
def asympStarSet (n : ℕ) : Set AsympNat := asympLevelSet n \ {asympE^[n] asympZero}
theorem mem_asympLevelSet_iff {n : ℕ} {x : AsympNat} :
    x ∈ asympLevelSet n ↔ x = asympE^[n] asympZero ∨ ∃ k : ℕ+, x = asympTerm n k := by
  induction n generalizing x with | zero => rfl | succ n ih =>
    simp only [asympLevelSet, Set.mem_image, ih]; constructor
    · rintro ⟨_, rfl | ⟨k, rfl⟩, rfl⟩
      exacts [Or.inl (Function.iterate_succ_apply' _ _ _).symm, Or.inr ⟨k, rfl⟩]
    · rintro (rfl | ⟨k, rfl⟩)
      exacts [⟨asympE^[n] asympZero, Or.inl rfl, (Function.iterate_succ_apply' _ _ _).symm⟩,
        ⟨asympTerm n k, Or.inr ⟨k, rfl⟩, rfl⟩]
theorem mem_asympStarSet_iff {n : ℕ} {x : AsympNat} :
    x ∈ asympStarSet n ↔ ∃ k : ℕ+, x = asympTerm n k := by
  rw [asympStarSet, Set.mem_sdiff, mem_asympLevelSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨h | h, hne⟩; exacts [(hne h).elim, h]
  · rintro ⟨k, rfl⟩; exact ⟨Or.inr ⟨k, rfl⟩, by cases n <;> simp [asympE_iterate_zero]⟩
private lemma asympTerm_succ_notMem_level (n : ℕ) (k : ℕ+) :
    asympTerm (n + 1) k ∉ asympLevelSet n := by
  rw [mem_asympLevelSet_iff]; rintro (h | ⟨_, h⟩)
  · cases n <;> simp [asympE_iterate_zero] at h; omega
  · simp only [asympTerm_inj] at h; omega
theorem asympLevelSet_inter_succ (n : ℕ) :
    asympLevelSet n ∩ asympLevelSet (n + 1) = {asympE^[n + 1] asympZero} := by
  ext x; simp only [Set.mem_inter_iff, mem_asympLevelSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hx1, rfl | ⟨k, rfl⟩⟩; · rfl
    exact (asympTerm_succ_notMem_level n k (mem_asympLevelSet_iff.mpr hx1)).elim
  · rintro rfl; exact ⟨Or.inr ⟨1, by simp⟩, Or.inl rfl⟩
theorem disjoint_asympLevelSet_succ_star (n : ℕ) :
    Disjoint (asympLevelSet n) (asympStarSet (n + 1)) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    let ⟨k, hk⟩ := mem_asympStarSet_iff.mp hx2; asympTerm_succ_notMem_level n k (hk ▸ hx1)

/-- Carrier `R_n ∪ R_{n+1}` of the asymptotic level-`(n, n+1)` semiring. -/
@[ext]
structure AsympPairLevel (n : ℕ) : Type where
  /-- Underlying asymptotic tower element. -/ val : AsympNat
  /-- Membership in `R_n ∪ R_{n+1}`. -/ mem : val ∈ asympLevelSet n ∪ asympLevelSet (n + 1)
instance instDecidableEqAsympPairLevel (n : ℕ) : DecidableEq (AsympPairLevel n) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) AsympPairLevel.ext_iff.symm
instance instLinearOrderAsympPairLevel (n : ℕ) : LinearOrder (AsympPairLevel n) :=
  LinearOrder.lift' AsympPairLevel.val fun _ _ ↦ AsympPairLevel.ext
/-- Additive identity `0_{R_n} = \mathcal{E}^n(0)` in `AsympPairLevel n`. -/
def asympPairZero (n : ℕ) : AsympPairLevel n :=
  ⟨asympE^[n] asympZero, Or.inl (mem_asympLevelSet_iff.mpr (Or.inl rfl))⟩
/-- Multiplicative identity `1_{R_n} = \mathcal{E}^n(1)` in `AsympPairLevel n`. -/
def asympPairOne (n : ℕ) : AsympPairLevel n :=
  ⟨asympTerm n 1, Or.inl (mem_asympLevelSet_iff.mpr (Or.inr ⟨1, rfl⟩))⟩
/-- Canonical encoding `ℕ ⊕ ℕ+ → AsympNat` at level `n`. -/
def sumToAsymp (n : ℕ) : ℕ ⊕ ℕ+ → AsympNat
  | .inl 0 => asympE^[n] asympZero
  | .inl (k + 1) => asympTerm n ⟨k + 1, Nat.succ_pos k⟩ | .inr k => asympTerm (n + 1) k
/-- Canonical decoding `AsympNat → ℕ ⊕ ℕ+` at level `n`. -/
def asympToSum (n : ℕ) (a : AsympNat) : ℕ ⊕ ℕ+ := match a.val with
  | none => .inl 0
  | some (m, k) => if m = n then .inl k.1 else if m = n + 1 then .inr k else .inl 0
private lemma sumToAsymp_mem (n : ℕ) (s : ℕ ⊕ ℕ+) :
    sumToAsymp n s ∈ asympLevelSet n ∪ asympLevelSet (n + 1) := by
  rcases s with (_ | k) | k <;> simp only [sumToAsymp, Set.mem_union]
  exacts [Or.inl (mem_asympLevelSet_iff.mpr (Or.inl rfl)),
    Or.inl (mem_asympLevelSet_iff.mpr (Or.inr ⟨_, rfl⟩)),
    Or.inr (mem_asympLevelSet_iff.mpr (Or.inr ⟨_, rfl⟩))]
private lemma exists_sumToAsymp {n : ℕ} {x : AsympNat}
    (hx : x ∈ asympLevelSet n ∪ asympLevelSet (n + 1)) : ∃ s, sumToAsymp n s = x := by
  rcases hx with hx | hx <;> rcases mem_asympLevelSet_iff.mp hx with rfl | ⟨⟨_ | k, hk⟩, rfl⟩
  exacts [⟨.inl 0, rfl⟩, by omega, ⟨.inl (k + 1), rfl⟩,
    ⟨.inl 1, by simp [sumToAsymp]⟩, by omega, ⟨.inr ⟨k + 1, hk⟩, rfl⟩]
private lemma asympToSum_sumToAsymp (n : ℕ) (s : ℕ ⊕ ℕ+) : asympToSum n (sumToAsymp n s) = s := by
  rcases s with (_ | _) | _
  · cases n with | zero => rfl | succ _ =>
    simp only [asympToSum, sumToAsymp, asympE_iterate_zero, asympTerm]
    split_ifs <;> first | omega | rfl
  · simp [asympToSum, sumToAsymp, asympTerm]
  · simp only [asympToSum, sumToAsymp, asympTerm]; split_ifs <;> first | omega | rfl
/-- Canonical bijection `AsympPairLevel n ≃ ℕ ⊕ ℕ+` separating `R_n` and `R_{n+1}^*`. -/
def asympPairEquivSum (n : ℕ) : AsympPairLevel n ≃ ℕ ⊕ ℕ+ where
  toFun x := asympToSum n x.val
  invFun s := ⟨sumToAsymp n s, sumToAsymp_mem n s⟩
  left_inv x := let ⟨s, hs⟩ := exists_sumToAsymp x.mem
    AsympPairLevel.ext (by dsimp only; rw [← hs, asympToSum_sumToAsymp])
  right_inv := asympToSum_sumToAsymp n

/-- Boolean membership test for `asympStarSet n`. -/
def isStarSet (n : ℕ) (x : AsympNat) : Bool :=
  match x.val with | none => false | some (m, _) => decide (m = n)
/-- Boolean membership test for `asympLevelSet n`. -/
def isLevelSet (n : ℕ) (x : AsympNat) : Bool := decide (x = asympE^[n] asympZero) || isStarSet n x
@[simp] theorem isStarSet_eq_true (n : ℕ) (x : AsympNat) :
    isStarSet n x = true ↔ x ∈ asympStarSet n := by
  rcases x with ⟨_ | ⟨_, k⟩⟩
  · simp [isStarSet, mem_asympStarSet_iff, asympTerm]
  · simp only [isStarSet, decide_eq_true_eq, mem_asympStarSet_iff, asympTerm, AsympNat.ext_iff,
      Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun hm ↦ ⟨k, hm, rfl⟩, fun ⟨_, hm, _⟩ ↦ hm⟩
@[simp] theorem isLevelSet_eq_true (n : ℕ) (x : AsympNat) :
    isLevelSet n x = true ↔ x ∈ asympLevelSet n := by
  rw [isLevelSet, Bool.or_eq_true, decide_eq_true_eq, isStarSet_eq_true,
    mem_asympStarSet_iff, mem_asympLevelSet_iff]
/-- Natural-number value of elements in `R_0`. -/
def asympZeroNatVal (a : AsympNat) : ℕ := match a.val with | none => 0 | some (_, k) => k.1
/-- Embedding `ℕ → R_0 ⊆ AsympNat`. -/
def ofNatAsympZero : ℕ → AsympNat
  | 0 => asympZero | k + 1 => asympTerm 0 ⟨k + 1, Nat.succ_pos k⟩

/-- Literal paper addition `\mathcal{F}_n` (`9-embedding.tex` L249–293, symmetrized in item 3).
-/
def litFAdd : ℕ → AsympNat → AsympNat → AsympNat
  | 0, a, b => if isLevelSet 0 a && isLevelSet 0 b then
      ofNatAsympZero (asympZeroNatVal a + asympZeroNatVal b)
    else if isStarSet 1 a && isStarSet 1 b then max a b
    else if isLevelSet 0 a && isStarSet 1 b then b
    else if isStarSet 1 a && isLevelSet 0 b then a else a
  | n + 1, a, b =>
    if isLevelSet (n + 1) a && isLevelSet (n + 1) b then asympE (litFAdd n (asympL a) (asympL b))
    else if isStarSet (n + 2) a && isStarSet (n + 2) b then max a b
    else if isLevelSet (n + 1) a && isStarSet (n + 2) b then b
    else if isStarSet (n + 2) a && isLevelSet (n + 1) b then a else a
/-- Literal paper multiplication `\mathcal{F}_{n+1}` (`9-embedding.tex` L249–293, symmetrized in
item 6). Fails `zero_mul` on `0_{R_n} * b` for `b ∈ R_{n+1}^*` (**Erratum #4**). -/
def litFMul : ℕ → AsympNat → AsympNat → AsympNat
  | 0, a, b => if isLevelSet 0 a && isLevelSet 0 b then
      ofNatAsympZero (asympZeroNatVal a * asympZeroNatVal b)
    else if isStarSet 1 a && isStarSet 1 b then asympE (litFAdd 0 (asympL a) (asympL b))
    else if isLevelSet 0 a && isStarSet 1 b then b
    else if isStarSet 1 a && isLevelSet 0 b then a else a
  | n + 1, a, b =>
    if isLevelSet (n + 1) a && isLevelSet (n + 1) b then asympE (litFMul n (asympL a) (asympL b))
    else if isStarSet (n + 2) a && isStarSet (n + 2) b then
      asympE (litFAdd (n + 1) (asympL a) (asympL b))
    else if isLevelSet (n + 1) a && isStarSet (n + 2) b then b
    else if isStarSet (n + 2) a && isLevelSet (n + 1) b then a else a
/-- **Erratum #4**: For every `n` and `b ∈ R_{n+1}^*`, literal `\mathcal{F}_{n+1}` gives
`0_{R_n} * b = b ≠ 0_{R_n}`. -/
theorem erratum4_litFMul_zero_star (n : ℕ) {b : AsympNat} (hb : b ∈ asympStarSet (n + 1)) :
    litFMul n (asympE^[n] asympZero) b = b ∧ b ≠ asympE^[n] asympZero := by
  have h0 : asympE^[n] asympZero ∈ asympLevelSet n := mem_asympLevelSet_iff.mpr (Or.inl rfl)
  have h0not := Set.disjoint_left.mp (disjoint_asympLevelSet_succ_star n) h0
  have hbnot := Set.disjoint_right.mp (disjoint_asympLevelSet_succ_star n) hb
  refine ⟨?_, fun h ↦ hbnot (h ▸ h0)⟩
  have h1 := (isLevelSet_eq_true _ _).mpr h0; have h2 := (isStarSet_eq_true _ b).mpr hb
  have h3 : isLevelSet n b = false := by rw [← Bool.not_eq_true, isLevelSet_eq_true]; exact hbnot
  have h4 : isStarSet (n + 1) (asympE^[n] asympZero) = false := by
    rw [← Bool.not_eq_true, isStarSet_eq_true]; exact h0not
  cases n <;> simp only [litFMul, h1, h2, h3, h4, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ite_true, ite_false]
/-- **Erratum #4**: Explicit counterexample to `zero_mul` in `AsympPairLevel n`. -/
theorem erratum4_not_zero_mul (n : ℕ) :
    litFMul n (asympPairZero n).val (asympTerm (n + 1) 1) ≠ (asympPairZero n).val := by
  have h := erratum4_litFMul_zero_star n (mem_asympStarSet_iff.mpr ⟨1, rfl⟩)
  change litFMul n (asympE^[n] asympZero) (asympTerm (n + 1) 1) ≠ asympE^[n] asympZero
  rw [h.1]; exact h.2
/-- **Erratum #4**: No `Semiring` structure on `AsympPairLevel n` with `0 = asympPairZero n` can
realize the literal multiplication `litFMul n`. -/
theorem erratum4_no_semiring_structure (n : ℕ) (S : Semiring (AsympPairLevel n))
    (h0 : @Zero.zero _ S.toMonoidWithZero.toZero = asympPairZero n)
    (hmul : ∀ a b : AsympPairLevel n,
      (@HMul.hMul _ _ _ (@instHMul _ S.toMul) a b).val = litFMul n a.val b.val) : False := by
  have hz := congrArg AsympPairLevel.val (@zero_mul _ S.toMonoidWithZero.toMulZeroClass
    ⟨asympTerm (n + 1) 1, Or.inr (mem_asympLevelSet_iff.mpr (Or.inr ⟨1, rfl⟩))⟩)
  change (@HMul.hMul _ _ _ (@instHMul _ S.toMul)
    (@Zero.zero _ S.toMonoidWithZero.toZero) _).val =
    (@Zero.zero _ S.toMonoidWithZero.toZero).val at hz
  rw [hmul, h0] at hz; exact erratum4_not_zero_mul n hz
/-- Repaired absorbing-zero multiplication `\mathcal{F}_{n+1}` on `AsympNat` (**Erratum #4**),
restricting item 6 to `R_n^*` and setting `0_{R_n} * b = b * 0_{R_n} = 0_{R_n}`. -/
def repFMul : ℕ → AsympNat → AsympNat → AsympNat
  | 0, a, b => if isLevelSet 0 a && isLevelSet 0 b then
      ofNatAsympZero (asympZeroNatVal a * asympZeroNatVal b)
    else if isStarSet 1 a && isStarSet 1 b then asympE (litFAdd 0 (asympL a) (asympL b))
    else if isStarSet 0 a && isStarSet 1 b then b
    else if isStarSet 1 a && isStarSet 0 b then a
    else if (decide (a = asympZero) && isStarSet 1 b) ||
            (isStarSet 1 a && decide (b = asympZero)) then asympZero else a
  | n + 1, a, b =>
    if isLevelSet (n + 1) a && isLevelSet (n + 1) b then asympE (repFMul n (asympL a) (asympL b))
    else if isStarSet (n + 2) a && isStarSet (n + 2) b then
      asympE (litFAdd (n + 1) (asympL a) (asympL b))
    else if isStarSet (n + 1) a && isStarSet (n + 2) b then b
    else if isStarSet (n + 2) a && isStarSet (n + 1) b then a
    else if (decide (a = asympE^[n + 1] asympZero) && isStarSet (n + 2) b) ||
            (isStarSet (n + 2) a && decide (b = asympE^[n + 1] asympZero)) then
      asympE^[n + 1] asympZero else a

/-- Model addition on `ℕ ⊕ ℕ+` corresponding to `\mathcal{F}_n`. -/
def sumAdd : ℕ ⊕ ℕ+ → ℕ ⊕ ℕ+ → ℕ ⊕ ℕ+
  | .inl x, .inl y => .inl (x + y) | .inr p, .inr q => .inr (max p q)
  | .inl _, .inr q => .inr q | .inr p, .inl _ => .inr p
/-- Model multiplication on `ℕ ⊕ ℕ+` corresponding to repaired `\mathcal{F}_{n+1}`. -/
def sumMul : ℕ ⊕ ℕ+ → ℕ ⊕ ℕ+ → ℕ ⊕ ℕ+
  | .inl x, .inl y => .inl (x * y) | .inr p, .inr q => .inr (p + q)
  | .inl x, .inr q => if x = 0 then .inl 0 else .inr q
  | .inr p, .inl y => if y = 0 then .inl 0 else .inr p
private lemma pnat_add_max (p q r : ℕ+) : p + max q r = max (p + q) (p + r) := by
  rcases le_total q r with h | h
  · rw [max_eq_right h, max_eq_right]; exact Nat.add_le_add_left h p.1
  · rw [max_eq_left h, max_eq_left]; exact Nat.add_le_add_left h p.1
private lemma sumAdd_zero_left (s) : sumAdd (.inl 0) s = s := by cases s <;> simp [sumAdd]
private lemma sumMul_zero_left (s) : sumMul (.inl 0) s = .inl 0 := by cases s <;> simp [sumMul]
private lemma sumMul_one_left (s) : sumMul (.inl 1) s = s := by cases s <;> simp [sumMul]
private lemma sumAdd_comm (a b) : sumAdd a b = sumAdd b a := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> simp [sumAdd, add_comm, max_comm]
private lemma sumAdd_assoc (a b c) : sumAdd (sumAdd a b) c = sumAdd a (sumAdd b c) := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
    simp [sumAdd, add_assoc, max_assoc]
private lemma sumMul_comm (a b) : sumMul a b = sumMul b a := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> simp [sumMul, mul_comm, add_comm]
private lemma sumMul_assoc (a b c) : sumMul (sumMul a b) c = sumMul a (sumMul b c) := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
    simp [sumMul, mul_assoc, add_assoc] <;> split_ifs <;> simp_all
private lemma sumMul_left_distrib (a b c) :
    sumMul a (sumAdd b c) = sumAdd (sumMul a b) (sumMul a c) := by
  have hp : ∀ p q : ℕ+, p ≤ p + q := fun p q ↦ Nat.le_add_right p.1 q.1
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
    simp [sumAdd, sumMul, mul_add, pnat_add_max] <;> split_ifs <;> simp_all
private lemma asympE_sumToAsymp (n : ℕ) (s : ℕ ⊕ ℕ+) :
    asympE (sumToAsymp n s) = sumToAsymp (n + 1) s := by
  rcases s with (_ | _) | _ <;> simp [sumToAsymp, asympE, asympTerm, Function.iterate_succ_apply']
private lemma asympL_sumToAsymp (n : ℕ) (s : ℕ ⊕ ℕ+) :
    asympL (sumToAsymp (n + 1) s) = sumToAsymp n s := by rw [← asympE_sumToAsymp, asympL_asympE]
private lemma sumToAsymp_inl_pnat (n : ℕ) (p : ℕ+) : sumToAsymp n (.inl p.1) = asympTerm n p := by
  rcases p with ⟨_ | _, _⟩; exacts [by omega, rfl]
private lemma max_asympTerm (n : ℕ) (p q : ℕ+) :
    max (asympTerm n p) (asympTerm n q) = asympTerm n (max p q) := by
  have hle (a b : ℕ+) : asympTerm n a ≤ asympTerm n b ↔ a ≤ b := by
    change asympToWithBot (asympTerm n a) ≤ asympToWithBot (asympTerm n b) ↔ a ≤ b
    simp [asympToWithBot, asympTerm, Prod.Lex.le_iff]
  rcases le_total p q with h | h <;> simp [hle, h]
@[simp] private lemma isLevelSet_sumToAsymp_inl (n x : ℕ) :
    isLevelSet n (sumToAsymp n (.inl x)) = true := by
  rw [isLevelSet_eq_true, mem_asympLevelSet_iff]
  cases x with | zero => exact Or.inl rfl | succ _ => exact Or.inr ⟨_, rfl⟩
@[simp] private lemma isLevelSet_sumToAsymp_inr (n : ℕ) (q : ℕ+) :
    isLevelSet n (sumToAsymp n (.inr q)) = false :=
  Bool.eq_false_iff.mpr fun h ↦ Set.disjoint_right.mp (disjoint_asympLevelSet_succ_star n)
    (mem_asympStarSet_iff.mpr ⟨q, rfl⟩) ((isLevelSet_eq_true _ _).mp h)
@[simp] private lemma isStarSet_succ_sumToAsymp_inl (n x : ℕ) :
    isStarSet (n + 1) (sumToAsymp n (.inl x)) = false :=
  Bool.eq_false_iff.mpr fun h ↦ Set.disjoint_left.mp (disjoint_asympLevelSet_succ_star n)
    ((isLevelSet_eq_true n _).mp (isLevelSet_sumToAsymp_inl n x)) ((isStarSet_eq_true _ _).mp h)
@[simp] private lemma isStarSet_succ_sumToAsymp_inr (n : ℕ) (q : ℕ+) :
    isStarSet (n + 1) (sumToAsymp n (.inr q)) = true :=
  (isStarSet_eq_true _ _).mpr (mem_asympStarSet_iff.mpr ⟨q, rfl⟩)
@[simp] private lemma isStarSet_self_sumToAsymp_inl_succ (n k : ℕ) :
    isStarSet n (sumToAsymp n (.inl (k + 1))) = true :=
  (isStarSet_eq_true _ _).mpr (mem_asympStarSet_iff.mpr ⟨⟨k + 1, Nat.succ_pos k⟩, rfl⟩)
@[simp] private lemma isStarSet_self_sumToAsymp_inl_zero (n : ℕ) :
    isStarSet n (sumToAsymp n (.inl 0)) = false :=
  Bool.eq_false_iff.mpr fun h ↦ ((isStarSet_eq_true _ _).mp h).2 rfl
private lemma ofNatAsympZero_eq_sumToAsymp (x : ℕ) :
    ofNatAsympZero x = sumToAsymp 0 (.inl x) := by cases x <;> rfl
private lemma asympZeroNatVal_sumToAsymp (x : ℕ) :
    asympZeroNatVal (sumToAsymp 0 (.inl x)) = x := by cases x <;> rfl

theorem litFAdd_sumToAsymp (n : ℕ) (s t : ℕ ⊕ ℕ+) :
    litFAdd n (sumToAsymp n s) (sumToAsymp n t) = sumToAsymp n (sumAdd s t) := by
  induction n with
  | zero =>
    rcases s with _ | _ <;> rcases t with _ | _ <;> simp only [litFAdd, sumAdd,
      isLevelSet_sumToAsymp_inl, isLevelSet_sumToAsymp_inr, isStarSet_succ_sumToAsymp_inl,
      isStarSet_succ_sumToAsymp_inr, asympZeroNatVal_sumToAsymp, ofNatAsympZero_eq_sumToAsymp,
      Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
    exact max_asympTerm 1 _ _
  | succ n ih =>
    rcases s with _ | _ <;> rcases t with _ | _ <;> simp only [litFAdd, sumAdd,
      isLevelSet_sumToAsymp_inl, isLevelSet_sumToAsymp_inr, isStarSet_succ_sumToAsymp_inl,
      isStarSet_succ_sumToAsymp_inr, asympL_sumToAsymp, ih, asympE_sumToAsymp,
      Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
    exact max_asympTerm (n + 2) _ _

private lemma asympE_litFAdd_term (n : ℕ) (p q : ℕ+) :
    asympE (litFAdd n (asympTerm n p) (asympTerm n q)) = sumToAsymp n (.inr (p + q)) := by
  rw [← sumToAsymp_inl_pnat n p, ← sumToAsymp_inl_pnat n q, litFAdd_sumToAsymp, sumAdd,
    asympE_sumToAsymp]
  change sumToAsymp (n + 1) (.inl (p + q).1) = _; rw [sumToAsymp_inl_pnat]; rfl
private lemma asympE_litFAdd_zero (p q : ℕ+) :
    asympE (litFAdd 0 (asympL (sumToAsymp 0 (.inr p))) (asympL (sumToAsymp 0 (.inr q)))) =
      sumToAsymp 0 (.inr (p + q)) := asympE_litFAdd_term 0 p q
private lemma asympE_litFAdd_succ (n : ℕ) (p q : ℕ+) :
    asympE (litFAdd (n + 1) (sumToAsymp n (.inr p)) (sumToAsymp n (.inr q))) =
      sumToAsymp (n + 1) (.inr (p + q)) := asympE_litFAdd_term (n + 1) p q
private lemma decide_sumToAsymp_inl_zero (n : ℕ) :
    decide (sumToAsymp n (.inl 0) = asympE^[n] asympZero) = true := decide_eq_true rfl
private lemma decide_sumToAsymp_inr_eq_zero (n : ℕ) (p : ℕ+) :
    decide (sumToAsymp n (.inr p) = asympE^[n] asympZero) = false := by
  rw [decide_eq_false_iff_not]; intro h; change asympTerm (n + 1) p = _ at h
  exact Set.disjoint_right.mp (disjoint_asympLevelSet_succ_star n)
    (mem_asympStarSet_iff.mpr ⟨p, rfl⟩) (h ▸ mem_asympLevelSet_iff.mpr (Or.inl rfl))

theorem repFMul_sumToAsymp (n : ℕ) (s t : ℕ ⊕ ℕ+) :
    repFMul n (sumToAsymp n s) (sumToAsymp n t) = sumToAsymp n (sumMul s t) := by
  induction n with
  | zero => rcases s with (_ | _) | _ <;> rcases t with (_ | _) | _ <;> simp only [repFMul,
      sumMul, isLevelSet_sumToAsymp_inl, isLevelSet_sumToAsymp_inr, isStarSet_succ_sumToAsymp_inl,
      isStarSet_succ_sumToAsymp_inr, isStarSet_self_sumToAsymp_inl_succ,
      isStarSet_self_sumToAsymp_inl_zero, asympZeroNatVal_sumToAsymp,
      ofNatAsympZero_eq_sumToAsymp, asympE_litFAdd_zero, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_true, ite_false, Nat.zero_mul,
      Nat.mul_zero, Nat.add_one_ne_zero] <;> rfl
  | succ n ih => rcases s with (_ | _) | _ <;> rcases t with (_ | _) | _ <;> simp only [repFMul,
      sumMul, isLevelSet_sumToAsymp_inl, isLevelSet_sumToAsymp_inr, isStarSet_succ_sumToAsymp_inl,
      isStarSet_succ_sumToAsymp_inr, isStarSet_self_sumToAsymp_inl_succ,
      isStarSet_self_sumToAsymp_inl_zero, asympL_sumToAsymp, ih, asympE_sumToAsymp,
      decide_sumToAsymp_inl_zero, decide_sumToAsymp_inr_eq_zero, asympE_litFAdd_succ,
      Bool.and_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_true,
      ite_false, Nat.zero_mul, Nat.mul_zero, Nat.add_one_ne_zero] <;> rfl
theorem repFMul_star_left {n : ℕ} {a b : AsympNat}
    (ha : a ∈ asympStarSet n) (hb : b ∈ asympStarSet (n + 1)) : repFMul n a b = b := by
  obtain ⟨⟨_ | k, hk⟩, rfl⟩ := mem_asympStarSet_iff.mp ha; · omega
  obtain ⟨m, rfl⟩ := mem_asympStarSet_iff.mp hb
  change repFMul n (sumToAsymp n (.inl (k + 1))) (sumToAsymp n (.inr m)) = _
  rw [repFMul_sumToAsymp]; simp [sumMul, sumToAsymp]

instance instZeroAsympPairLevel (n : ℕ) : Zero (AsympPairLevel n) := ⟨asympPairZero n⟩
instance instOneAsympPairLevel (n : ℕ) : One (AsympPairLevel n) := ⟨asympPairOne n⟩
instance instAddAsympPairLevel (n : ℕ) : Add (AsympPairLevel n) :=
  ⟨fun a b ↦ (asympPairEquivSum n).symm (sumAdd (asympPairEquivSum n a) (asympPairEquivSum n b))⟩
instance instMulAsympPairLevel (n : ℕ) : Mul (AsympPairLevel n) :=
  ⟨fun a b ↦ (asympPairEquivSum n).symm (sumMul (asympPairEquivSum n a) (asympPairEquivSum n b))⟩
@[simp] theorem asympPairEquivSum_zero (n : ℕ) : asympPairEquivSum n 0 = .inl 0 :=
  (asympPairEquivSum n).apply_symm_apply (.inl 0)
@[simp] theorem asympPairEquivSum_one (n : ℕ) : asympPairEquivSum n 1 = .inl 1 :=
  (asympPairEquivSum n).apply_symm_apply (.inl 1)
@[simp] theorem asympPairEquivSum_add (n : ℕ) (a b : AsympPairLevel n) :
    asympPairEquivSum n (a + b) = sumAdd (asympPairEquivSum n a) (asympPairEquivSum n b) :=
  (asympPairEquivSum n).apply_symm_apply _
@[simp] theorem asympPairEquivSum_mul (n : ℕ) (a b : AsympPairLevel n) :
    asympPairEquivSum n (a * b) = sumMul (asympPairEquivSum n a) (asympPairEquivSum n b) :=
  (asympPairEquivSum n).apply_symm_apply _

/-- Commutative semiring structure on `AsympPairLevel n` (`R_n ∪ R_{n+1}`) under `\mathcal{F}_n`
and the repaired absorbing-zero `\mathcal{F}_{n+1}` (**Erratum #4**). -/
instance instCommSemiringAsympPairLevel (n : ℕ) : CommSemiring (AsympPairLevel n) where
  add_assoc _ _ _ := (asympPairEquivSum n).injective (by simp [sumAdd_assoc])
  zero_add _ := (asympPairEquivSum n).injective (by simp [sumAdd_zero_left])
  add_zero _ := (asympPairEquivSum n).injective (by simp [sumAdd_comm, sumAdd_zero_left])
  nsmul := nsmulRec
  add_comm _ _ := (asympPairEquivSum n).injective (by simp [sumAdd_comm])
  left_distrib _ _ _ := (asympPairEquivSum n).injective (by simp [sumMul_left_distrib])
  right_distrib a b c := (asympPairEquivSum n).injective (by
    simp [sumMul_comm _ (asympPairEquivSum n c), sumMul_left_distrib])
  zero_mul _ := (asympPairEquivSum n).injective (by simp [sumMul_zero_left])
  mul_zero _ := (asympPairEquivSum n).injective (by simp [sumMul_comm, sumMul_zero_left])
  mul_assoc _ _ _ := (asympPairEquivSum n).injective (by simp [sumMul_assoc])
  one_mul _ := (asympPairEquivSum n).injective (by simp [sumMul_one_left])
  mul_one _ := (asympPairEquivSum n).injective (by simp [sumMul_comm, sumMul_one_left])
  mul_comm _ _ := (asympPairEquivSum n).injective (by simp [sumMul_comm])
  natCast k := (asympPairEquivSum n).symm (.inl k)
  natCast_zero := (asympPairEquivSum n).injective (by simp)
  natCast_succ k := (asympPairEquivSum n).injective (by simp [sumAdd])
  npow := npowRec
private lemma sumToAsymp_asympPairEquivSum (n : ℕ) (x : AsympPairLevel n) :
    sumToAsymp n (asympPairEquivSum n x) = x.val :=
  congrArg AsympPairLevel.val ((asympPairEquivSum n).symm_apply_apply x)
theorem asympPairLevel_add_val (n : ℕ) (a b : AsympPairLevel n) :
    (a + b).val = litFAdd n a.val b.val := by
  change sumToAsymp n (sumAdd (asympPairEquivSum n a) (asympPairEquivSum n b)) = _
  rw [← litFAdd_sumToAsymp, sumToAsymp_asympPairEquivSum, sumToAsymp_asympPairEquivSum]
theorem asympPairLevel_mul_val (n : ℕ) (a b : AsympPairLevel n) :
    (a * b).val = repFMul n a.val b.val := by
  change sumToAsymp n (sumMul (asympPairEquivSum n a) (asympPairEquivSum n b)) = _
  rw [← repFMul_sumToAsymp, sumToAsymp_asympPairEquivSum, sumToAsymp_asympPairEquivSum]

/-- Carrier `R_{n+1}^*` under `\mathcal{F}_n`, forming a `CommSemigroup` (L296). -/
@[ext]
structure AsympStarLevel (n : ℕ) : Type where
  /-- Underlying tower element in `R_{n+1}^*`. -/ val : AsympNat
  /-- Membership witness in `asympStarSet (n + 1)`. -/ mem : val ∈ asympStarSet (n + 1)
instance instAddCommSemigroupAsympStarLevel (n : ℕ) : AddCommSemigroup (AsympStarLevel n) where
  add a b := ⟨max a.val b.val, by
    rcases le_total a.val b.val with h | h
    exacts [by simpa [max_eq_right h] using b.mem, by simpa [max_eq_left h] using a.mem]⟩
  add_assoc a b c := AsympStarLevel.ext (max_assoc a.val b.val c.val)
  add_comm a b := AsympStarLevel.ext (max_comm a.val b.val)
theorem asympStarLevel_add_val (n : ℕ) (a b : AsympStarLevel n) :
    (a + b).val = litFAdd n a.val b.val := by
  obtain ⟨k, hk⟩ := mem_asympStarSet_iff.mp a.mem; obtain ⟨m, hm⟩ := mem_asympStarSet_iff.mp b.mem
  change max a.val b.val = _; rw [hk, hm]
  exact (max_asympTerm (n + 1) k m).trans (litFAdd_sumToAsymp n (.inr k) (.inr m)).symm
/-- Repaired absorbing zero sends `R_{n+1}^*` out of `R_{n+1}^*` to `0_{R_n}`. -/
theorem zero_mul_notMem_asympStarSet (n : ℕ) {b : AsympNat} (hb : b ∈ asympStarSet (n + 1)) :
    repFMul n (asympE^[n] asympZero) b ∉ asympStarSet (n + 1) := by
  obtain ⟨k, rfl⟩ := mem_asympStarSet_iff.mp hb
  have h := repFMul_sumToAsymp n (.inl 0) (.inr k); simp only [sumToAsymp, sumMul, ite_true] at h
  rw [h]; exact Set.disjoint_left.mp (disjoint_asympLevelSet_succ_star n)
    (mem_asympLevelSet_iff.mpr (Or.inl rfl))
private lemma asympPairEquivSum_eq_iff (n : ℕ) (x : AsympPairLevel n) (s : ℕ ⊕ ℕ+) :
    asympPairEquivSum n x = s ↔ x.val = sumToAsymp n s := by
  rw [← Equiv.eq_symm_apply, AsympPairLevel.ext_iff]; rfl
private lemma asympPairLevel_mem_ideal_iff (n : ℕ) (x : AsympPairLevel n) :
    x.val ∈ asympStarSet (n + 1) ∪ {asympE^[n] asympZero} ↔
      (∃ k, asympPairEquivSum n x = .inr k) ∨ asympPairEquivSum n x = .inl 0 := by
  simp only [Set.mem_union, mem_asympStarSet_iff, Set.mem_singleton_iff,
    asympPairEquivSum_eq_iff]; rfl

/-- Repaired Mathlib `Ideal (AsympPairLevel n)` with carrier `R_{n+1}^* ∪ {0_{R_n}}`. -/
def asympIdeal (n : ℕ) : Ideal (AsympPairLevel n) where
  carrier := {x | x.val ∈ asympStarSet (n + 1) ∪ {asympE^[n] asympZero}}
  zero_mem' := Or.inr rfl
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, asympPairLevel_mem_ideal_iff] at ha hb ⊢; rw [asympPairEquivSum_add]
    rcases ha with ⟨k, ha⟩ | ha <;> rcases hb with ⟨m, hb⟩ | hb <;> simp [ha, hb, sumAdd]
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, asympPairLevel_mem_ideal_iff] at hx ⊢
    rw [smul_eq_mul, asympPairEquivSum_mul]
    rcases hx with ⟨k, hx⟩ | hx <;> rcases asympPairEquivSum n c with (_ | m) | m <;>
      simp [hx, sumMul]
theorem mul_mem_asympStarSet_of_ne_zero {n : ℕ} {a b : AsympPairLevel n}
    (ha : a ≠ 0) (hb : b.val ∈ asympStarSet (n + 1)) :
    (a * b).val ∈ asympStarSet (n + 1) := by
  obtain ⟨k, hk⟩ := mem_asympStarSet_iff.mp hb
  rw [asympPairLevel_mul_val, hk, ← sumToAsymp_asympPairEquivSum n a]
  change repFMul n _ (sumToAsymp n (.inr k)) ∈ _; rw [repFMul_sumToAsymp]
  rcases hca : asympPairEquivSum n a with (_ | m) | m
  exacts [(ha ((asympPairEquivSum n).injective (by simp [hca]))).elim,
    mem_asympStarSet_iff.mpr ⟨k, rfl⟩, mem_asympStarSet_iff.mpr ⟨m + k, rfl⟩]

/-- Non-vacuity and proper-ideal witness for `AsympPairLevel n` and `asympIdeal n`. -/
theorem asympPairLevel_nontrivial_and_proper_ideal (n : ℕ) :
    (0 : AsympPairLevel n) ≠ 1 ∧
      (⟨asympTerm (n + 1) 1,
        Or.inr (mem_asympLevelSet_iff.mpr (Or.inr ⟨1, rfl⟩))⟩ : AsympPairLevel n) ∈
          asympIdeal n ∧
      (1 : AsympPairLevel n) ∉ asympIdeal n := by
  refine ⟨fun h ↦ ?_, Or.inl (mem_asympStarSet_iff.mpr ⟨1, rfl⟩), fun h1 ↦ ?_⟩
  · have hv := congrArg AsympPairLevel.val h
    change asympE^[n] asympZero = asympTerm n 1 at hv
    cases n <;> simp [asympE_iterate_zero] at hv
  · change (asympPairOne n).val ∈ asympStarSet (n + 1) ∪ {asympE^[n] asympZero} at h1
    rcases h1 with h1 | h1
    · exact Set.disjoint_left.mp (disjoint_asympLevelSet_succ_star n)
        (mem_asympLevelSet_iff.mpr (Or.inr ⟨1, rfl⟩)) h1
    · rw [Set.mem_singleton_iff] at h1
      change asympTerm n 1 = asympE^[n] asympZero at h1
      cases n <;> simp [asympE_iterate_zero] at h1
/-- `R_{n+1}^*` alone cannot form a semiring `Ideal` of `AsympPairLevel n` because
`0 ∉ R_{n+1}^*`. -/
theorem asympStarSet_not_ideal (n : ℕ) :
    ¬ ∃ I : Ideal (AsympPairLevel n),
      (I : Set (AsympPairLevel n)) = {x | x.val ∈ asympStarSet (n + 1)} := by
  rintro ⟨I, hI⟩
  have hz : (0 : AsympPairLevel n) ∈ (I : Set (AsympPairLevel n)) := I.zero_mem
  rw [hI] at hz
  exact Set.disjoint_left.mp (disjoint_asympLevelSet_succ_star n)
    (mem_asympLevelSet_iff.mpr (Or.inl rfl)) hz
end AsymptoticTowerAndErratum4
end Papers.arxiv_2012_04093
