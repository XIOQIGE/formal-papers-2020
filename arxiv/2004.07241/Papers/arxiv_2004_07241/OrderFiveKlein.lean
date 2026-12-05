module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Finite Hyperfields of Order
   $n\leq 5$", arXiv:2004.07241 (v1), https://arxiv.org/abs/2004.07241v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07241.GroupIsomorphisms

import Mathlib.Data.ZMod.Basic

/-!
# Order-5 Hyperfields on $C_{2,2} \cup \{0\}$ (Section 2.4)

Formalization of Section 2.4 of Ziqi Liu's *Finite Hyperfields of Order $n \le 5$*
(`arXiv:2004.07241v1`), under standard Lean axioms: Propositions `\ref{F5,3}` (`ab = -1`, `6`
classes) and `\ref{F5,4}` (`1 = -1`, `5` classes), Remark L1191–1194, invalidity of all
non-hyperfield cases, literal-table errata disproofs (L1120, L1153/L1155, L1243/L1245,
L1280/L1282), and Commutative Diagrams 5 (L1186) and 6 (L1310).
-/

public section

namespace Papers.arxiv_2004_07241

/-! ### Section 1: Klein Four-Group Setup, Automorphisms, and 5-Bit Helpers -/

/-- The Klein four-group `C₂ × C₂ = Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
abbrev V4 : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
/-- First canonical generator `a` of `V4`. -/
@[expose] def v4_a : V4 := (Multiplicative.ofAdd 1, 1)
/-- Second canonical generator `b` of `V4`. -/
@[expose] def v4_b : V4 := (1, Multiplicative.ofAdd 1)
/-- Product generator `ab` of `V4`. -/
@[expose] def v4_ab : V4 := v4_a * v4_b
/-- Exhaustive list of elements of `V4`. -/
@[expose] def v4_xs : List V4 := [1, v4_a, v4_b, v4_ab]

/-- Every element of `V4` squares to `1`. -/
@[simp] theorem v4_mul_self (x : V4) : x * x = 1 := by revert x; decide
/-- Membership of every element of `V4` in `v4_xs`. -/
theorem mem_v4_xs : ∀ x : V4, x ∈ v4_xs := by decide

private lemma v4_cases (x : V4) : x = 1 ∨ x = v4_a ∨ x = v4_b ∨ x = v4_ab := by revert x; decide
private lemma v4_muls : (∀ x : V4, x⁻¹ = x) ∧ (∀ x : V4, x * x = 1) ∧ v4_a * v4_b = v4_ab ∧
    v4_b * v4_a = v4_ab ∧ v4_a * v4_ab = v4_b ∧ v4_ab * v4_a = v4_b ∧
    v4_b * v4_ab = v4_a ∧ v4_ab * v4_b = v4_a := by decide
private lemma v4_ne :
    v4_a ≠ 1 ∧ v4_b ≠ 1 ∧ v4_b ≠ v4_a ∧ v4_ab ≠ 1 ∧ v4_ab ≠ v4_a ∧ v4_ab ≠ v4_b := by decide

/-- Case dispatch on the four elements `{1, a, b, ab}` of `V4`. -/
@[expose] def v4Pick {α : Type*} (x : V4) (c1 ca cb cab : α) : α :=
  if x = 1 then c1 else if x = v4_a then ca else if x = v4_b then cb else cab

/-- Construct a `V4 → WithZero V4 → Bool` table from the four `1 ⊞ g` rows. -/
@[expose] def mkV4Table (s1 sa sb sab : List (WithZero V4)) : V4 → WithZero V4 → Bool :=
  fun x z ↦ (v4Pick x s1 sa sb sab).elem z

/-- Automorphism `f : (1, a, b, ab) ↦ (1, b, a, ab)` of `V4` (Remark L1192). -/
@[expose] def v4SwapAB : V4 ≃* V4 where
  toFun x := (x.2, x.1); invFun x := (x.2, x.1)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Automorphism `g : (1, a, b, ab) ↦ (1, ab, b, a)` of `V4` (Remark L1192). -/
@[expose] def v4SwapAC : V4 ≃* V4 where
  toFun x := (x.1, x.1 * x.2); invFun x := (x.1, x.1 * x.2)
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_mul' x y := by revert x y; decide

/-- Automorphism `(1, a, b, ab) ↦ (1, a, ab, b)` of `V4`. -/
@[expose] def v4SwapBC : V4 ≃* V4 := (v4SwapAB.trans v4SwapAC).trans v4SwapAB

/-- `v4SwapAB` sends `b ↦ a`. -/
@[simp] theorem v4SwapAB_b : v4SwapAB v4_b = v4_a := by decide
/-- `v4SwapAC` sends `a ↦ ab`. -/
@[simp] theorem v4SwapAC_a : v4SwapAC v4_a = v4_ab := by decide
/-- `v4SwapBC` sends `b ↦ ab`. -/
@[simp] theorem v4SwapBC_b : v4SwapBC v4_b = v4_ab := by decide

private def all5Bools : List (Bool × Bool × Bool × Bool × Bool) :=
  let bs := [false, true]
  bs.flatMap fun a ↦ bs.flatMap fun b ↦ bs.flatMap fun c ↦
    bs.flatMap fun d ↦ bs.map (a, b, c, d, ·)
private lemma mem_all5Bools (b1 b2 b3 b4 b5 : Bool) : (b1, b2, b3, b4, b5) ∈ all5Bools := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
private lemma validTableBool_of_validTableOnePlus (e : V4) (t : V4 → WithZero V4 → Bool)
    (hv : ValidOnePlus e (tableOnePlus t)) : validTableBool v4_xs e t = true := by
  have h1 : onePlusToBool (tableOnePlus t) = t := by
    ext g z; exact Bool.eq_iff_iff.mpr
      (by rw [← mem_tableOnePlus _, tableOnePlus_onePlusToBool, mem_tableOnePlus])
  rw [← h1]; exact validTableBool_onePlusToBool v4_xs mem_v4_xs e (tableOnePlus t) hv
private lemma v4_valid {e : V4} {t : V4 → WithZero V4 → Bool}
    (hb : validTableBool v4_xs e t = true) : ValidOnePlus e (tableOnePlus t) :=
  validOnePlus_of_validTableBool v4_xs mem_v4_xs e t hb
private lemma v4_invalid (e : V4) (t : V4 → WithZero V4 → Bool)
    (hf : validTableBool v4_xs e t = false) : ¬ ValidOnePlus e (tableOnePlus t) := fun hv ↦
  Bool.false_ne_true (hf ▸ validTableBool_of_validTableOnePlus e t hv)
private lemma withZeroMap_coe_eq {G : Type*} [CommGroup G] (ψ : G ≃* G) {w : WithZero G}
    {y : G} (h : WithZero.map' ψ.toMonoidHom w = y) : w = (ψ.symm y : WithZero G) :=
  WithZero.map'_injective ψ.injective (h.trans (by rw [WithZero.map'_coe]; simp))
private def tableIsoCheckBool (σ : V4 → V4) (t₁ t₂ : V4 → WithZero V4 → Bool) : Bool :=
  let wzs : List (WithZero V4) := (0 : WithZero V4) :: v4_xs.map WithZero.coe
  v4_xs.all fun x ↦ wzs.all fun z ↦
    t₁ x z == t₂ (σ x) (WithZero.recZeroCoe 0 (fun w ↦ (σ w : WithZero V4)) z)
private def equiv_of_tableIsoCheckBool {e₁ e₂ : V4} (ψ : V4 ≃* V4)
    {t₁ t₂ : V4 → WithZero V4 → Bool} (hb : tableIsoCheckBool ψ t₁ t₂ = true) :
    KrasnerEquiv (WithZeroGroupHyper V4 e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper V4 e₂ (tableOnePlus t₂)) := by
  simp only [tableIsoCheckBool, List.all_eq_true, beq_iff_eq] at hb
  refine WithZeroGroupHyper.equivOfMulEquiv ψ fun g ↦ Set.ext fun w ↦ ?_
  simp only [Set.mem_image, mem_tableOnePlus]
  induction w using WithZero.recZeroCoe with
  | zero =>
    have h0 := hb g (mem_v4_xs g) 0 (mem_wzs v4_xs mem_v4_xs 0)
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ by
      obtain rfl := WithZero.map'_injective ψ.injective (hzw.trans (WithZero.map'_zero _).symm)
      exact h0.symm.trans hz, fun hw ↦ ⟨0, h0.trans hw, WithZero.map'_zero _⟩⟩
  | coe u =>
    have hm := hb g (mem_v4_xs g) _ (mem_wzs v4_xs mem_v4_xs (ψ.symm u : WithZero V4))
    change t₁ g (ψ.symm u : WithZero V4) = t₂ (ψ g) (ψ (ψ.symm u) : WithZero V4) at hm
    rw [ψ.apply_symm_apply] at hm
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ hm.symm.trans (withZeroMap_coe_eq ψ hzw ▸ hz),
      fun hw ↦ ⟨_, hm.trans hw, by simp [WithZero.map'_coe]⟩⟩
private lemma v4_comm_iff {e : V4} {op : V4 → Set (WithZero V4)} (hv : ValidOnePlus e op)
    (x y : V4) : (y : WithZero V4) ∈ op x ↔ ((x * y : V4) : WithZero V4) ∈ op x :=
  ⟨fun h ↦ by simpa [v4_muls.1] using hv.comm x y h,
   fun h ↦ by simpa [v4_muls.1, ← mul_assoc, v4_muls.2.1] using hv.comm x (x * y) h⟩
private lemma v4_rev_iff {e : V4} (he : e * e = 1) {op : V4 → Set (WithZero V4)}
    (hv : ValidOnePlus e op) (x y : V4) :
    (y : WithZero V4) ∈ op x ↔ (y : WithZero V4) ∈ op (e * x * y) := by
  refine ⟨fun h ↦ by simpa [v4_muls.1] using hv.rev x y h, fun h ↦ ?_⟩
  have hr := hv.rev (e * x * y) y h; rw [v4_muls.1] at hr
  rwa [show e * (e * x * y) * y = x by calc
    e * (e * x * y) * y = (e * e) * x * (y * y) := by ac_rfl
    _ = x := by rw [he, v4_muls.2.1, one_mul, mul_one]] at hr
private lemma krasnerEquiv_haddRL {A B : Type*} [HyperAdd A] [Zero A] [Mul A] [HyperAdd B]
    [Zero B] [Mul B] (e : KrasnerEquiv A B) (a b : A) (S : Set A) :
    e '' haddRight S b = haddRight (e '' S) (e b) ∧
    e '' haddLeft a S = haddLeft (e a) (e '' S) := by
  refine ⟨Set.ext fun z ↦ ?_, Set.ext fun z ↦ ?_⟩ <;>
    simp only [Set.mem_image, mem_haddRight_iff, mem_haddLeft_iff] <;>
    exact ⟨fun ⟨w, ⟨u, hu, hwu⟩, hzw⟩ ↦ ⟨e u, ⟨u, hu, rfl⟩, hzw ▸ e.image_hadd _ _ ▸
      ⟨w, hwu, rfl⟩⟩, fun ⟨_, ⟨u, hu, rfl⟩, hzu⟩ ↦ let ⟨w, hwu, h⟩ :=
      (e.image_hadd _ _).symm ▸ hzu; ⟨w, ⟨u, hu, hwu⟩, h⟩⟩
private lemma validOnePlus_pushforward_v4 {e : V4} (he : e * e = 1)
    {op : V4 → Set (WithZero V4)} (hv : ValidOnePlus e op) (ψ : V4 ≃* V4) :
    let op' : V4 → Set (WithZero V4) := fun g ↦ (WithZero.map' ψ.toMonoidHom) '' op (ψ.symm g)
    ValidOnePlus (ψ e) op' ∧ Nonempty
      (KrasnerEquiv (WithZeroGroupHyper V4 e op) (WithZeroGroupHyper V4 (ψ e) op')) := by
  intro op'; let _ := WithZeroGroupHyper.krasnerHyperfield he hv
  let f : KrasnerEquiv (WithZeroGroupHyper V4 e op) (WithZeroGroupHyper V4 (ψ e) op') :=
    WithZeroGroupHyper.equivOfMulEquiv ψ fun g ↦ by simp [op']
  refine ⟨⟨fun g ↦ ⟨fun ⟨w, hw, hw0⟩ ↦ ?_, fun h ↦ ⟨0, (hv.zero_mem_iff _).mpr
      (h ▸ ψ.symm_apply_apply e), WithZero.map'_zero _⟩⟩,
    fun g ↦ let ⟨w, hw⟩ := hv.nonempty (ψ.symm g); ⟨_, w, hw, rfl⟩,
    fun x y ⟨w, hw, hwy⟩ ↦ ?_, fun x y ⟨w, hw, hwy⟩ ↦ ?_, fun x y ↦ ?_⟩, ⟨f⟩⟩
  · obtain rfl := WithZero.map'_injective ψ.injective (hw0.trans (WithZero.map'_zero _).symm)
    rw [← (hv.zero_mem_iff _).mp hw, ψ.apply_symm_apply]
  · obtain rfl := withZeroMap_coe_eq ψ hwy; exact ⟨(((ψ.symm x)⁻¹ * ψ.symm y : V4) : WithZero V4),
      by rw [map_inv]; exact hv.comm _ _ hw,
      by simp [WithZero.map'_coe, map_mul, ψ.apply_symm_apply]⟩
  · obtain rfl := withZeroMap_coe_eq ψ hwy; exact ⟨(((ψ.symm y)⁻¹ : V4) : WithZero V4),
      by simpa [map_mul, map_inv] using hv.rev (ψ.symm x) (ψ.symm y) hw,
      by simp [WithZero.map'_coe, ψ.apply_symm_apply]⟩
  · have himg := congrArg (f '' ·) (Polygroup.hadd_assoc (1 : WithZeroGroupHyper V4 e op)
      (f.symm ⟨(x : WithZero V4)⟩) (f.symm ⟨(y : WithZero V4)⟩))
    rw [(krasnerEquiv_haddRL f 1 _ _).1, (krasnerEquiv_haddRL f 1 1 _).2, f.image_hadd,
      f.image_hadd, f.map_one, f.apply_symm_apply, f.apply_symm_apply] at himg
    ext w; have hw := Set.ext_iff.mp himg ⟨w⟩
    simp only [mem_haddRight_iff, mem_haddLeft_iff, WithZeroGroupHyper.mem_hadd_iff,
      WithZeroGroupHyper.val_one, Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff,
      WithZeroGroupHyper.wzHadd_one_coe] at hw ⊢
    exact ⟨fun ⟨u, hu, hwu⟩ ↦ let ⟨v, hv0, hwv⟩ := hw.mp ⟨⟨u⟩, hu, hwu⟩; ⟨v.val, hv0, hwv⟩,
      fun ⟨v, hv0, hwv⟩ ↦ let ⟨u, hu, hwu⟩ := hw.mpr ⟨⟨v⟩, hv0, hwv⟩; ⟨u.val, hu, hwu⟩⟩

/-! ### Section 2: Proposition `\ref{F5,3}` (`V4 ∪ {0}`, `ab = -1`) and Remark L1191 -/

/-- 5-bit parametrization of every valid `1 ⊞ g` table on `V4` with `ab = -1`. -/
@[expose] def v4_eAB_table (b1 b2 b3 b4 b5 : Bool) (x : V4) (z : WithZero V4) : Bool :=
  WithZero.recZeroCoe (x == v4_ab) (fun w ↦
    v4Pick x (v4Pick w b1 b2 b3 b4) (v4Pick w b5 b5 b3 b3)
      (v4Pick w b5 b2 b5 b2) (v4Pick w b1 b5 b5 b1)) z

/-- Table for `HyperSUpV5` (`F5,3` Case 1). -/
@[expose] def tSUpV5 : V4 → WithZero V4 → Bool :=
  mkV4Table [1] [1, v4_a] [1, v4_b] [0, 1, v4_a, v4_b, v4_ab]
/-- Table for `HyperWUpV5` (`F5,3` Case 5). -/
@[expose] def tWUpV5 : V4 → WithZero V4 → Bool :=
  mkV4Table [1, v4_ab] [1, v4_a] [1, v4_b] [0, 1, v4_a, v4_b, v4_ab]
/-- Table for `HyperSUpV5Arrow` (`F5,3` Case 9). -/
@[expose] def tSUpV5Arrow : V4 → WithZero V4 → Bool :=
  mkV4Table [1, v4_a] [1, v4_a] [1, v4_a, v4_b, v4_ab] [0, 1, v4_a, v4_b, v4_ab]
/-- Table for `F5,3` Case 10 (isomorphic to Case 9 via `a ↔ b`). -/
@[expose] def tF53Case10 : V4 → WithZero V4 → Bool :=
  mkV4Table [1, v4_b] [1, v4_a, v4_b, v4_ab] [1, v4_b] [0, 1, v4_a, v4_b, v4_ab]
/-- Table for `HyperSUpV5Arrow2` (repaired `F5,3` Case 11.2). -/
@[expose] def tSUpV5Arrow2 : V4 → WithZero V4 → Bool :=
  mkV4Table [1, v4_a, v4_b] [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab] [0, 1, v4_a, v4_b, v4_ab]
/-- Table for `HyperX` (repaired `F5,3` Case 14.2). -/
@[expose] def tX : V4 → WithZero V4 → Bool :=
  mkV4Table [v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab] [0, v4_a, v4_b]
/-- Table for `HyperWUpV5Arrow` (`F5,3` Case 15.2). -/
@[expose] def tWUpV5Arrow : V4 → WithZero V4 → Bool :=
  mkV4Table [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab]
    [1, v4_a, v4_b, v4_ab] [0, 1, v4_a, v4_b, v4_ab]
/-- The `6` canonical boolean tables of Proposition `\ref{F5,3}`. -/
@[expose] def f53Tables : Fin 6 → V4 → WithZero V4 → Bool
  | 0 => tSUpV5 | 1 => tWUpV5 | 2 => tSUpV5Arrow | 3 => tSUpV5Arrow2 | 4 => tX | 5 => tWUpV5Arrow

/-- The hyperfield `𝕊^{⇑5}` (`F5,3` Case 1). -/
abbrev HyperSUpV5 : Type := WithZeroGroupHyper V4 v4_ab (tableOnePlus tSUpV5)
/-- The hyperfield `𝕎^{⇑5}` (`F5,3` Case 5). -/
abbrev HyperWUpV5 : Type := WithZeroGroupHyper V4 v4_ab (tableOnePlus tWUpV5)
/-- The hyperfield `𝕊^{⇑5}_→` (`F5,3` Case 9). -/
abbrev HyperSUpV5Arrow : Type := WithZeroGroupHyper V4 v4_ab (tableOnePlus tSUpV5Arrow)
/-- The hyperfield `𝕊^{⇑5}_{→^2}` (repaired `F5,3` Case 11.2). -/
abbrev HyperSUpV5Arrow2 : Type := WithZeroGroupHyper V4 v4_ab (tableOnePlus tSUpV5Arrow2)
/-- The hyperfield `𝕏` (repaired `F5,3` Case 14.2). -/
abbrev HyperX : Type := WithZeroGroupHyper V4 v4_ab (tableOnePlus tX)
/-- The hyperfield `𝕎^{⇑5}_→` (`F5,3` Case 15.2). -/
abbrev HyperWUpV5Arrow : Type := WithZeroGroupHyper V4 v4_ab (tableOnePlus tWUpV5Arrow)
/-- The `6` canonical hyperfields of Proposition `\ref{F5,3}`. -/
abbrev f53Hyperfields (i : Fin 6) : Type :=
  WithZeroGroupHyper V4 v4_ab (tableOnePlus (f53Tables i))

/-- Validity of all `6` canonical `F5,3` tables. -/
theorem f53Tables_valid (i : Fin 6) : ValidOnePlus v4_ab (tableOnePlus (f53Tables i)) := by
  fin_cases i <;> exact v4_valid (by decide)
/-- Validity of `tF53Case10`. -/
theorem tF53Case10_valid : ValidOnePlus v4_ab (tableOnePlus tF53Case10) := v4_valid (by decide)

/-- `KrasnerHyperfield` instance on `HyperSUpV5`. -/
instance instKrasnerHyperfieldHyperSUpV5 : KrasnerHyperfield HyperSUpV5 :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self v4_ab) (f53Tables_valid 0)
/-- `KrasnerHyperfield` instance on `HyperWUpV5`. -/
instance instKrasnerHyperfieldHyperWUpV5 : KrasnerHyperfield HyperWUpV5 :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self v4_ab) (f53Tables_valid 1)
/-- `KrasnerHyperfield` instance on `HyperSUpV5Arrow`. -/
instance instKrasnerHyperfieldHyperSUpV5Arrow : KrasnerHyperfield HyperSUpV5Arrow :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self v4_ab) (f53Tables_valid 2)
/-- `KrasnerHyperfield` instance on `HyperSUpV5Arrow2`. -/
instance instKrasnerHyperfieldHyperSUpV5Arrow2 : KrasnerHyperfield HyperSUpV5Arrow2 :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self v4_ab) (f53Tables_valid 3)
/-- `KrasnerHyperfield` instance on `HyperX`. -/
instance instKrasnerHyperfieldHyperX : KrasnerHyperfield HyperX :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self v4_ab) (f53Tables_valid 4)
/-- `KrasnerHyperfield` instance on `HyperWUpV5Arrow`. -/
instance instKrasnerHyperfieldHyperWUpV5Arrow : KrasnerHyperfield HyperWUpV5Arrow :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self v4_ab) (f53Tables_valid 5)
/-- `KrasnerHyperfield` instance on `f53Hyperfields i`. -/
instance instKrasnerHyperfieldF53 (i : Fin 6) : KrasnerHyperfield (f53Hyperfields i) :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self v4_ab) (f53Tables_valid i)

/-- `F5,3` Case 10 (`1 ⊞ 1 = {1, b}`) is isomorphic to Case 9 (`HyperSUpV5Arrow`). -/
def equiv_f53Case10_sUpV5Arrow :
    KrasnerEquiv (WithZeroGroupHyper V4 v4_ab (tableOnePlus tF53Case10)) HyperSUpV5Arrow :=
  equiv_of_tableIsoCheckBool v4SwapAB (by decide)

/-- Invalidity of `F5,3` Cases `2, 3, 4, 6, 7, 8, 11.1, 12, 13, 14.1, 15.1`. -/
theorem f53_invalid_cases :
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table false true false false true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table false false true false true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table false false false true true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table false true false true true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table false false true true true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table false true true false true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table true true true false false)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table true true false true true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table true false true true true)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table false true true true false)) ∧
    ¬ ValidOnePlus v4_ab (tableOnePlus (v4_eAB_table true true true true false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact v4_invalid _ _ (by decide)

private lemma v4_pairwise_noniso {n : ℕ} {e : V4} (he : e * e = 1)
    (T : Fin n → V4 → WithZero V4 → Bool) (hT : ∀ i, ValidOnePlus e (tableOnePlus (T i)))
    (hall : (List.finRange n).all (fun i ↦ (List.finRange n).all fun j ↦
      (i == j) || !autTableIsoBool v4_xs v4AutMaps e e (T i) (T j)) = true) (i j : Fin n)
    (hij : i ≠ j) : IsEmpty (KrasnerEquiv (WithZeroGroupHyper V4 e (tableOnePlus (T i)))
      (WithZeroGroupHyper V4 e (tableOnePlus (T j)))) := by
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, forall_true_left] at hall
  exact isEmpty_krasnerEquiv_of_autTableIsoBool_false v4_xs v4AutMaps mem_v4AutMaps he he
    (hT i) (hT j) ((hall i j).resolve_left hij)

/-- All `6` canonical hyperfields of Proposition `\ref{F5,3}` are pairwise non-isomorphic. -/
theorem f53_pairwise_noniso (i j : Fin 6) (hij : i ≠ j) :
    IsEmpty (KrasnerEquiv (f53Hyperfields i) (f53Hyperfields j)) :=
  v4_pairwise_noniso (v4_mul_self v4_ab) f53Tables f53Tables_valid (by decide) i j hij

private lemma eq_v4_eAB_table_of_validOnePlus (op : V4 → Set (WithZero V4))
    (hv : ValidOnePlus v4_ab op) :
    ∃ b1 b2 b3 b4 b5 : Bool, op = tableOnePlus (v4_eAB_table b1 b2 b3 b4 b5) := by
  classical
  refine ⟨decide ((1 : WithZero V4) ∈ op 1), decide ((v4_a : WithZero V4) ∈ op 1),
    decide ((v4_b : WithZero V4) ∈ op 1), decide ((v4_ab : WithZero V4) ∈ op 1),
    decide ((v4_a : WithZero V4) ∈ op v4_a), ?_⟩
  have hc := v4_comm_iff hv; have hr := v4_rev_iff (v4_mul_self v4_ab) hv
  have h1 := hc v4_a 1; have h2 := (hr v4_a 1).symm; have h3 := (hc v4_b 1).symm
  have h4 := (hr v4_a v4_a).symm; have h5 := (hc v4_ab v4_a).symm; have h6 := (hr 1 v4_b).symm
  have h7 := (hc v4_a v4_b).symm; have h8 := (hr 1 v4_a).symm; have h9 := (hc v4_b v4_a).symm
  have h10 := (hr 1 1).symm; have h11 := (hc v4_ab 1).symm
  simp only [v4_muls, mul_one, WithZero.coe_one] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  funext g; ext z; rw [mem_tableOnePlus]; induction z using WithZero.recZeroCoe with
  | zero => rcases v4_cases g with rfl | rfl | rfl | rfl <;> simp [hv.zero_mem_iff, v4_eAB_table]
  | coe w => rcases v4_cases g with rfl | rfl | rfl | rfl <;> rcases v4_cases w with
      rfl | rfl | rfl | rfl <;> simp [v4_eAB_table, v4Pick, v4_ne, WithZero.coe_one,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private lemma f53_valid_5bit_cases : all5Bools.all (fun p ↦
    !(validTableBool v4_xs v4_ab (v4_eAB_table p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) ||
    (p == (true, false, false, false, true) || p == (true, false, false, true, true) ||
     p == (true, true, false, false, true) || p == (true, false, true, false, true) ||
     p == (true, true, true, false, true) || p == (false, true, true, true, true) ||
     p == (true, true, true, true, true))) = true := by decide
private lemma v4_iso_id {e : V4} {t₁ t₂ : V4 → WithZero V4 → Bool}
    (hb : tableIsoCheckBool (MulEquiv.refl V4) t₁ t₂ = true) : Nonempty (KrasnerEquiv
      (WithZeroGroupHyper V4 e (tableOnePlus t₁)) (WithZeroGroupHyper V4 e (tableOnePlus t₂))) :=
  ⟨equiv_of_tableIsoCheckBool (MulEquiv.refl V4) hb⟩

/-- Every valid `WithZeroGroupHyper V4 v4_ab op` is `KrasnerEquiv` to some `f53Hyperfields i`. -/
theorem f53_exhausts_all (op : V4 → Set (WithZero V4)) (hv : ValidOnePlus v4_ab op) :
    ∃ i : Fin 6, Nonempty (KrasnerEquiv (WithZeroGroupHyper V4 v4_ab op) (f53Hyperfields i)) := by
  rcases eq_v4_eAB_table_of_validOnePlus op hv with ⟨b1, b2, b3, b4, b5, rfl⟩
  have hmem := (List.all_eq_true.mp f53_valid_5bit_cases) _ (mem_all5Bools b1 b2 b3 b4 b5)
  simp only [validTableBool_of_validTableOnePlus v4_ab _ hv, Bool.or_eq_true, Bool.not_eq_true',
    Bool.true_eq_false, false_or, beq_iff_eq, Prod.mk.injEq, or_assoc] at hmem
  rcases hmem with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exacts [⟨0, v4_iso_id (by decide)⟩, ⟨1, v4_iso_id (by decide)⟩, ⟨2, v4_iso_id (by decide)⟩,
    ⟨2, ⟨equiv_of_tableIsoCheckBool v4SwapAB (by decide)⟩⟩,
    ⟨3, v4_iso_id (by decide)⟩, ⟨4, v4_iso_id (by decide)⟩, ⟨5, v4_iso_id (by decide)⟩]

/-- **Remark (L1191–1194)**: every `V4` hyperfield with `b = -1` pushes forward to `a = -1`. -/
theorem f53_remark_v4_b_equiv_a (op : V4 → Set (WithZero V4)) (hv : ValidOnePlus v4_b op) :
    ∃ op' : V4 → Set (WithZero V4), ValidOnePlus v4_a op' ∧
      Nonempty (KrasnerEquiv (WithZeroGroupHyper V4 v4_b op) (WithZeroGroupHyper V4 v4_a op')) := by
  obtain ⟨hv', heq⟩ := validOnePlus_pushforward_v4 (v4_mul_self v4_b) hv v4SwapAB
  rw [v4SwapAB_b] at hv' heq; exact ⟨_, hv', heq⟩
private lemma f53_remark_swap {e : V4} (he : e * e = 1) (ψ : V4 ≃* V4) (hψ : ψ e = v4_ab)
    (op : V4 → Set (WithZero V4)) (hv : ValidOnePlus e op) :
    ∃ i : Fin 6, Nonempty (KrasnerEquiv (WithZeroGroupHyper V4 e op) (f53Hyperfields i)) := by
  obtain ⟨hv', ⟨e1⟩⟩ := validOnePlus_pushforward_v4 he hv ψ
  rw [hψ] at hv' e1; obtain ⟨i, ⟨e2⟩⟩ := f53_exhausts_all _ hv'; exact ⟨i, ⟨e1.trans e2⟩⟩

/-- **Remark (L1191–1194)**: any valid `a = -1` `V4` hyperfield is `KrasnerEquiv` to `F5,3`. -/
theorem f53_remark_v4_a (op : V4 → Set (WithZero V4)) (hv : ValidOnePlus v4_a op) :
    ∃ i : Fin 6, Nonempty (KrasnerEquiv (WithZeroGroupHyper V4 v4_a op) (f53Hyperfields i)) :=
  f53_remark_swap (v4_mul_self v4_a) v4SwapAC v4SwapAC_a op hv

/-- **Remark (L1191–1194)**: any valid `b = -1` `V4` hyperfield is `KrasnerEquiv` to `F5,3`. -/
theorem f53_remark_v4_b (op : V4 → Set (WithZero V4)) (hv : ValidOnePlus v4_b op) :
    ∃ i : Fin 6, Nonempty (KrasnerEquiv (WithZeroGroupHyper V4 v4_b op) (f53Hyperfields i)) :=
  f53_remark_swap (v4_mul_self v4_b) v4SwapBC v4SwapBC_b op hv

private lemma negOneImg_eq_one_iff {K : Type*} [KrasnerHyperfield K] {G : Type*} [CommGroup G]
    (φ : Kˣ ≃* G) : negOneImg K φ = 1 ↔ (1 : K) = -1 := by
  let _ := WithZeroGroupHyper.krasnerHyperfield (negOneImg_mul_self K φ)
    (validOnePlus_inducedOnePlus K φ)
  rw [krasnerEquiv_one_eq_neg_one_iff (equivWithZeroGroupHyper K φ), WithZeroGroupHyper.ext_iff,
    WithZeroGroupHyper.val_neg, WithZeroGroupHyper.val_one, mul_one, ← WithZero.coe_one,
    WithZero.coe_inj, eq_comm]

/-- **Proposition `\ref{F5,3}` + Remark L1191**: any Krasner hyperfield `K` with `Kˣ ≃* V4` and
`1 ≠ -1` is `KrasnerEquiv` to one of the `6` classes in `f53Hyperfields`. -/
theorem f53_classification_of_one_ne_neg_one (K : Type*) [KrasnerHyperfield K] (φ : Kˣ ≃* V4)
    (hne : (1 : K) ≠ -1) : ∃ i : Fin 6, Nonempty (KrasnerEquiv K (f53Hyperfields i)) := by
  have hv := validOnePlus_inducedOnePlus K φ; let eRep := equivWithZeroGroupHyper K φ
  rcases v4_cases (negOneImg K φ) with hg | hg | hg | hg
  · exact absurd hg (mt (negOneImg_eq_one_iff φ).mp hne)
  · rw [hg] at hv eRep; obtain ⟨i, ⟨e⟩⟩ := f53_remark_v4_a _ hv; exact ⟨i, ⟨eRep.trans e⟩⟩
  · rw [hg] at hv eRep; obtain ⟨i, ⟨e⟩⟩ := f53_remark_v4_b _ hv; exact ⟨i, ⟨eRep.trans e⟩⟩
  · rw [hg] at hv eRep; obtain ⟨i, ⟨e⟩⟩ := f53_exhausts_all _ hv; exact ⟨i, ⟨eRep.trans e⟩⟩

/-! ### Section 3: Proposition `\ref{F5,4}` (`V4 ∪ {0}`, `1 = -1`) -/

/-- 5-bit parametrization of every valid `1 ⊞ g` table on `V4` with `1 = -1`. -/
@[expose] def v4_e1_table (b1 b2 b3 b4 b5 : Bool) (x : V4) (z : WithZero V4) : Bool :=
  WithZero.recZeroCoe (x == 1) (fun w ↦
    v4Pick x (v4Pick w b1 b2 b3 b4) (v4Pick w b2 b2 b5 b5)
      (v4Pick w b3 b5 b3 b5) (v4Pick w b4 b5 b5 b4)) z

/-- Table for `HyperKUpV5` (`F5,4` Case 2). -/
@[expose] def tKUpV5 : V4 → WithZero V4 → Bool :=
  mkV4Table [0, 1] [v4_b, v4_ab] [v4_a, v4_ab] [v4_a, v4_b]
/-- Table for `HyperF2UpV5` (repaired `F5,4` Case 7.1). -/
@[expose] def tF2UpV5 : V4 → WithZero V4 → Bool :=
  mkV4Table [0, v4_a, v4_b, v4_ab] [1, v4_a] [1, v4_b] [1, v4_ab]
/-- Table for `HyperF2UpV5Arrow` (`F5,4` Case 7.2). -/
@[expose] def tF2UpV5Arrow : V4 → WithZero V4 → Bool :=
  mkV4Table [0, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab]
    [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab]
/-- Table for `HyperKRsh5` (repaired `F5,4` Case 8.1). -/
@[expose] def tKRsh5 : V4 → WithZero V4 → Bool :=
  mkV4Table [0, 1, v4_a, v4_b, v4_ab] [1, v4_a] [1, v4_b] [1, v4_ab]
/-- Table for `HyperKUpV5Arrow` (`F5,4` Case 8.2; denoted `𝕂^{⇑5}` with missing subscript at
L1304). -/
@[expose] def tKUpV5Arrow : V4 → WithZero V4 → Bool :=
  mkV4Table [0, 1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab]
    [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab]
/-- The `5` canonical boolean tables of Proposition `\ref{F5,4}`. -/
@[expose] def f54Tables : Fin 5 → V4 → WithZero V4 → Bool
  | 0 => tKUpV5 | 1 => tF2UpV5 | 2 => tF2UpV5Arrow | 3 => tKRsh5 | 4 => tKUpV5Arrow

/-- The hyperfield `𝕂^{⇑5}` (`F5,4` Case 2). -/
abbrev HyperKUpV5 : Type := WithZeroGroupHyper V4 1 (tableOnePlus tKUpV5)
/-- The hyperfield `(𝔽₂)^{⇑5}` (repaired `F5,4` Case 7.1). -/
abbrev HyperF2UpV5 : Type := WithZeroGroupHyper V4 1 (tableOnePlus tF2UpV5)
/-- The hyperfield `(𝔽₂)^{⇑5}_→` (`F5,4` Case 7.2). -/
abbrev HyperF2UpV5Arrow : Type := WithZeroGroupHyper V4 1 (tableOnePlus tF2UpV5Arrow)
/-- The hyperfield `(𝕂)^{\Rsh 5}` (repaired `F5,4` Case 8.1). -/
abbrev HyperKRsh5 : Type := WithZeroGroupHyper V4 1 (tableOnePlus tKRsh5)
/-- The hyperfield `𝕂^{⇑5}_→` (`F5,4` Case 8.2; `W(V4, 1)`). -/
abbrev HyperKUpV5Arrow : Type := WithZeroGroupHyper V4 1 (tableOnePlus tKUpV5Arrow)
/-- The `5` canonical hyperfields of Proposition `\ref{F5,4}`. -/
abbrev f54Hyperfields (i : Fin 5) : Type :=
  WithZeroGroupHyper V4 1 (tableOnePlus (f54Tables i))

/-- Validity of all `5` canonical `F5,4` tables. -/
theorem f54Tables_valid (i : Fin 5) : ValidOnePlus 1 (tableOnePlus (f54Tables i)) := by
  fin_cases i <;> exact v4_valid (by decide)

/-- `KrasnerHyperfield` instance on `HyperKUpV5`. -/
instance instKrasnerHyperfieldHyperKUpV5 : KrasnerHyperfield HyperKUpV5 :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self 1) (f54Tables_valid 0)
/-- `KrasnerHyperfield` instance on `HyperF2UpV5`. -/
instance instKrasnerHyperfieldHyperF2UpV5 : KrasnerHyperfield HyperF2UpV5 :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self 1) (f54Tables_valid 1)
/-- `KrasnerHyperfield` instance on `HyperF2UpV5Arrow`. -/
instance instKrasnerHyperfieldHyperF2UpV5Arrow : KrasnerHyperfield HyperF2UpV5Arrow :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self 1) (f54Tables_valid 2)
/-- `KrasnerHyperfield` instance on `HyperKRsh5`. -/
instance instKrasnerHyperfieldHyperKRsh5 : KrasnerHyperfield HyperKRsh5 :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self 1) (f54Tables_valid 3)
/-- `KrasnerHyperfield` instance on `HyperKUpV5Arrow`. -/
instance instKrasnerHyperfieldHyperKUpV5Arrow : KrasnerHyperfield HyperKUpV5Arrow :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self 1) (f54Tables_valid 4)
/-- `KrasnerHyperfield` instance on `f54Hyperfields i`. -/
instance instKrasnerHyperfieldF54 (i : Fin 5) : KrasnerHyperfield (f54Hyperfields i) :=
  WithZeroGroupHyper.krasnerHyperfield (v4_mul_self 1) (f54Tables_valid i)

/-- `HyperKUpV5Arrow` (`F5,4` Case 8.2) is isomorphic to `WeakHyperfieldWithInv V4 1`. -/
def equiv_kUpV5Arrow_weakHyperfield :
    KrasnerEquiv HyperKUpV5Arrow (WeakHyperfieldWithInv V4 1) where
  toFun x := ⟨x.val⟩; invFun y := ⟨y.val⟩
  left_inv _ := rfl; right_inv _ := rfl; map_zero' := rfl; map_mul' _ _ := rfl
  image_hadd' := by
    rintro ⟨x⟩ ⟨y⟩; ext ⟨w⟩
    have hm (a b c : WithZero V4) : (⟨c⟩ : HyperKUpV5Arrow) ∈ HyperAdd.hadd ⟨a⟩ ⟨b⟩ ↔
        (⟨c⟩ : WeakHyperfieldWithInv V4 1) ∈ HyperAdd.hadd ⟨a⟩ ⟨b⟩ := by
      induction a using WithZero.recZeroCoe with
      | zero => rw [WithZeroGroupHyper.mem_hadd_iff, WithZeroGroupHyper.wzHadd_zero_left,
          Set.mem_singleton_iff, WeakHyperfieldWithInv.mk_zero, WeakHyperfieldWithInv.zero_hadd,
          Set.mem_singleton_iff, WeakHyperfieldWithInv.ext_iff]
      | coe g₁ => induction b using WithZero.recZeroCoe with
        | zero => rw [WithZeroGroupHyper.mem_hadd_iff, WithZeroGroupHyper.wzHadd_zero_right,
            Set.mem_singleton_iff, WeakHyperfieldWithInv.mk_zero, WeakHyperfieldWithInv.hadd_zero,
            Set.mem_singleton_iff, WeakHyperfieldWithInv.ext_iff]
        | coe g₂ =>
          have ht : ∀ g z, tKUpV5Arrow g z = true ↔ (g = 1 ∨ z ≠ 0) :=
            fun g z ↦ WithZero.recZeroCoe (by revert g; decide) (fun u ↦ by revert g u; decide) z
          rw [WithZeroGroupHyper.mem_hadd_iff, WithZeroGroupHyper.mem_wzHadd_coe,
            mem_tableOnePlus, ht, WeakHyperfieldWithInv.mem_hadd_iff]
          simp [WeakHyperfieldWithInv.ext_iff, WithZero.coe_ne_zero,
            show g₁⁻¹ * g₂ = 1 ↔ (g₂ : WithZero V4) = g₁ by
              rw [inv_mul_eq_one, eq_comm, WithZero.coe_inj]]; tauto
    exact ⟨fun ⟨⟨z⟩, hz, hzw⟩ ↦ by cases hzw; exact (hm x y z).mp hz,
      fun hw ↦ ⟨⟨w⟩, (hm x y w).mpr hw, rfl⟩⟩

/-- Invalidity of `F5,4` Cases `1, 3, 4, 5, 6`. -/
theorem f54_invalid_cases :
    ¬ ValidOnePlus 1 (tableOnePlus (v4_e1_table false false false false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (v4_e1_table false true false false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (v4_e1_table true true false false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (v4_e1_table false true true false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (v4_e1_table true true true false true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact v4_invalid _ _ (by decide)

/-- All `5` canonical hyperfields of Proposition `\ref{F5,4}` are pairwise non-isomorphic. -/
theorem f54_pairwise_noniso (i j : Fin 5) (hij : i ≠ j) :
    IsEmpty (KrasnerEquiv (f54Hyperfields i) (f54Hyperfields j)) :=
  v4_pairwise_noniso (v4_mul_self 1) f54Tables f54Tables_valid (by decide) i j hij

/-- Cross-block separation: no `F5,3` hyperfield is isomorphic to any `F5,4` hyperfield. -/
theorem f53_f54_noniso (i : Fin 6) (j : Fin 5) :
    IsEmpty (KrasnerEquiv (f53Hyperfields i) (f54Hyperfields j)) := ⟨fun e ↦ by
  have h1 : (1 : f54Hyperfields j) = -1 := WithZeroGroupHyper.ext (by simp [WithZero.coe_one])
  have h2 := congrArg WithZeroGroupHyper.val ((krasnerEquiv_one_eq_neg_one_iff e).mpr h1)
  exact (by decide : (1 : V4) ≠ v4_ab)
    (WithZero.coe_injective (by simpa [WithZero.coe_one] using h2))⟩

private lemma eq_v4_e1_table_of_validOnePlus (op : V4 → Set (WithZero V4))
    (hv : ValidOnePlus 1 op) :
    ∃ b1 b2 b3 b4 b5 : Bool, op = tableOnePlus (v4_e1_table b1 b2 b3 b4 b5) := by
  classical
  refine ⟨decide ((1 : WithZero V4) ∈ op 1), decide ((v4_a : WithZero V4) ∈ op 1),
    decide ((v4_b : WithZero V4) ∈ op 1), decide ((v4_ab : WithZero V4) ∈ op 1),
    decide ((v4_b : WithZero V4) ∈ op v4_a), ?_⟩
  have hc := v4_comm_iff hv; have hr := v4_rev_iff (v4_mul_self 1) hv
  have h1 := hc v4_a 1; have h2 := (hr 1 v4_a).symm; have h3 := hc v4_b 1
  have h4 := (hr 1 v4_b).symm; have h5 := hc v4_ab 1; have h6 := (hr 1 v4_ab).symm
  have h7 := (hc v4_a v4_b).symm; have h8 := (hr v4_a v4_ab).symm; have h9 := hc v4_b v4_a
  have h10 := (hr v4_b v4_a).symm; have h11 := (hc v4_ab v4_a).symm
  simp only [v4_muls, mul_one, one_mul, WithZero.coe_one] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  funext g; ext z; rw [mem_tableOnePlus]; induction z using WithZero.recZeroCoe with
  | zero => rcases v4_cases g with rfl | rfl | rfl | rfl <;> simp [hv.zero_mem_iff, v4_e1_table]
  | coe w => rcases v4_cases g with rfl | rfl | rfl | rfl <;> rcases v4_cases w with
      rfl | rfl | rfl | rfl <;> simp [v4_e1_table, v4Pick, v4_ne, WithZero.coe_one,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private lemma f54_valid_5bit_cases : all5Bools.all (fun p ↦
    !(validTableBool v4_xs 1 (v4_e1_table p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) ||
    (p == (true, false, false, false, true) || p == (false, true, true, true, false) ||
     p == (false, true, true, true, true) || p == (true, true, true, true, false) ||
     p == (true, true, true, true, true))) = true := by decide

/-- Every valid `WithZeroGroupHyper V4 1 op` is `KrasnerEquiv` to some `f54Hyperfields i`. -/
theorem f54_exhausts_all (op : V4 → Set (WithZero V4)) (hv : ValidOnePlus 1 op) :
    ∃ i : Fin 5, Nonempty (KrasnerEquiv (WithZeroGroupHyper V4 1 op) (f54Hyperfields i)) := by
  rcases eq_v4_e1_table_of_validOnePlus op hv with ⟨b1, b2, b3, b4, b5, rfl⟩
  have hmem := (List.all_eq_true.mp f54_valid_5bit_cases) _ (mem_all5Bools b1 b2 b3 b4 b5)
  simp only [validTableBool_of_validTableOnePlus 1 _ hv, Bool.or_eq_true, Bool.not_eq_true',
    Bool.true_eq_false, false_or, beq_iff_eq, Prod.mk.injEq, or_assoc] at hmem
  rcases hmem with h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exacts [⟨0, v4_iso_id (by decide)⟩, ⟨1, v4_iso_id (by decide)⟩, ⟨2, v4_iso_id (by decide)⟩,
    ⟨3, v4_iso_id (by decide)⟩, ⟨4, v4_iso_id (by decide)⟩]

/-- **Proposition `\ref{F5,4}`**: any Krasner hyperfield `K` with `Kˣ ≃* V4` and `1 = -1` is
`KrasnerEquiv` to one of the `5` classes in `f54Hyperfields`. -/
theorem f54_classification_of_one_eq_neg_one (K : Type*) [KrasnerHyperfield K] (φ : Kˣ ≃* V4)
    (heq : (1 : K) = -1) : ∃ i : Fin 5, Nonempty (KrasnerEquiv K (f54Hyperfields i)) := by
  have hv := validOnePlus_inducedOnePlus K φ; let eRep := equivWithZeroGroupHyper K φ
  rw [(negOneImg_eq_one_iff φ).mpr heq] at hv eRep
  obtain ⟨i, ⟨e2⟩⟩ := f54_exhausts_all _ hv; exact ⟨i, ⟨eRep.trans e2⟩⟩

/-! ### Section 4: Literal-Table Errata Disproofs (L1120, L1153/L1155, L1243/L1245, L1280/L1282) -/

/-- Full symmetric `5 × 5` table builder on `WithZero V4` from explicit upper-triangular cells. -/
@[expose] def mkV4FullTable (s11 s1a s1b s1ab saa sab sa_ab sbb sb_ab sab_ab : List (WithZero V4))
    (x y : WithZero V4) : Set (WithZero V4) :=
  WithZero.recZeroCoe {y} (fun g₁ ↦ WithZero.recZeroCoe {x} (fun g₂ ↦ {z | z ∈
    v4Pick g₁ (v4Pick g₂ s11 s1a s1b s1ab) (v4Pick g₂ s1a saa sab sa_ab)
      (v4Pick g₂ s1b sab sbb sb_ab) (v4Pick g₂ s1ab sa_ab sb_ab sab_ab)}) y) x
/-- Literal `5 × 5` table at L1108–1122 (`F5,3` Case `11.2`, `(ab, ab) = {1, a, ab}`). -/
@[expose] def litF53Case11_2 : WithZero V4 → WithZero V4 → Set (WithZero V4) :=
  mkV4FullTable [1, v4_a, v4_b] [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab]
    [0, 1, v4_a, v4_b, v4_ab] [1, v4_a, v4_ab] [0, 1, v4_a, v4_b, v4_ab]
    [1, v4_a, v4_b, v4_ab] [1, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_ab]
/-- Literal `5 × 5` table at L1143–1157 (`F5,3` Case `14.2`, `(b, b)` and `(ab, ab)`). -/
@[expose] def litF53Case14_2 : WithZero V4 → WithZero V4 → Set (WithZero V4) :=
  mkV4FullTable [v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab] [1, v4_a, v4_b, v4_ab] [0, v4_a, v4_b]
    [1, v4_b, v4_ab] [0, 1, v4_ab] [1, v4_a, v4_b, v4_ab] [v4_a, v4_b, v4_ab]
    [1, v4_a, v4_b, v4_ab] [1, v4_b, v4_ab]
/-- Literal `5 × 5` table at L1235–1249 (`F5,4` Case `7.1`, `(a, b) = (b, a) = {1, ab}`). -/
@[expose] def litF54Case7_1 : WithZero V4 → WithZero V4 → Set (WithZero V4) :=
  mkV4FullTable [0, v4_a, v4_b, v4_ab] [1, v4_a] [1, v4_b] [1, v4_ab] [0, 1, v4_b, v4_ab]
    [1, v4_ab] [v4_a, v4_ab] [0, 1, v4_a, v4_ab] [v4_b, v4_ab] [0, 1, v4_a, v4_b]
/-- Literal `5 × 5` table at L1272–1286 (`F5,4` Case `8.1`, `(a, b) = (b, a) = {1, ab}`). -/
@[expose] def litF54Case8_1 : WithZero V4 → WithZero V4 → Set (WithZero V4) :=
  mkV4FullTable [0, 1, v4_a, v4_b, v4_ab] [1, v4_a] [1, v4_b] [1, v4_ab] [0, 1, v4_a, v4_b, v4_ab]
    [1, v4_ab] [v4_a, v4_ab] [0, 1, v4_a, v4_b, v4_ab] [v4_b, v4_ab] [0, 1, v4_a, v4_b, v4_ab]

private lemma erratum_of_mul_hadd_witness (T : WithZero V4 → WithZero V4 → Set (WithZero V4))
    (x y z w : V4) (xs : List (WithZero V4)) (hw : (w : WithZero V4) ∈ T ↑(x * y) ↑(x * z))
    (hT : T y z = {u | u ∈ xs}) (hnot : xs.all (fun u ↦ decide (↑x * u ≠ ↑w)) = true) :
    ¬ ∃ K : KrasnerHyperfield (WithZero V4),
      (∀ a b : WithZero V4, @HyperAdd.hadd _ K.toHyperAdd a b = T a b) ∧
      (∀ a b : WithZero V4, @Mul.mul _ K.toMul a b = a * b) := by
  rintro ⟨K, hh, hm⟩
  have hd := @NonUnitalKrasnerHyperring.mul_hadd (WithZero V4) K.toNonUnitalKrasnerHyperring x y z
  change (fun u ↦ @Mul.mul _ K.toMul x u) '' @HyperAdd.hadd _ K.toHyperAdd y z =
    @HyperAdd.hadd _ K.toHyperAdd (@Mul.mul _ K.toMul x y) (@Mul.mul _ K.toMul x z) at hd
  simp only [hm, hh, ← WithZero.coe_mul] at hd; rw [← hd, hT, Set.mem_image] at hw
  rcases hw with ⟨u, hu, he⟩; exact absurd he (of_decide_eq_true (List.all_eq_true.mp hnot u hu))

/-- **Erratum 1 (L1120)**: `litF53Case11_2` fails `mul_hadd` at `(ab, 1, 1)`. -/
theorem erratum_F5_3_case11_2_L1120 : ¬ ∃ K : KrasnerHyperfield (WithZero V4),
    (∀ x y : WithZero V4, @HyperAdd.hadd _ K.toHyperAdd x y = litF53Case11_2 x y) ∧
    (∀ x y : WithZero V4, @Mul.mul _ K.toMul x y = x * y) :=
  erratum_of_mul_hadd_witness litF53Case11_2 v4_ab 1 1 1 [1, v4_a, v4_b]
    (by simp [litF53Case11_2, mkV4FullTable, v4Pick, v4_ne])
    (by simp [litF53Case11_2, mkV4FullTable, v4Pick, ← WithZero.coe_one]) (by decide)
/-- **Erratum 2 (L1153/L1155)**: `litF53Case14_2` fails `mul_hadd` at `(b, 1, 1)`/`(ab, 1, 1)`. -/
theorem erratum_F5_3_case14_2_L1153 : ¬ ∃ K : KrasnerHyperfield (WithZero V4),
    (∀ x y : WithZero V4, @HyperAdd.hadd _ K.toHyperAdd x y = litF53Case14_2 x y) ∧
    (∀ x y : WithZero V4, @Mul.mul _ K.toMul x y = x * y) :=
  erratum_of_mul_hadd_witness litF53Case14_2 v4_b 1 1 v4_b [v4_a, v4_b, v4_ab]
    (by simp [litF53Case14_2, mkV4FullTable, v4Pick, v4_ne])
    (by simp [litF53Case14_2, mkV4FullTable, v4Pick, ← WithZero.coe_one]) (by decide)
/-- **Erratum 3 (L1243/L1245)**: `litF54Case7_1` fails `mul_hadd` at `(a, 1, ab)`. -/
theorem erratum_F5_4_case7_1_L1243 : ¬ ∃ K : KrasnerHyperfield (WithZero V4),
    (∀ x y : WithZero V4, @HyperAdd.hadd _ K.toHyperAdd x y = litF54Case7_1 x y) ∧
    (∀ x y : WithZero V4, @Mul.mul _ K.toMul x y = x * y) :=
  erratum_of_mul_hadd_witness litF54Case7_1 v4_a 1 v4_ab 1 [1, v4_ab]
    (by simp [litF54Case7_1, mkV4FullTable, v4Pick, v4_ne, v4_muls])
    (by simp [litF54Case7_1, mkV4FullTable, v4Pick, v4_ne, ← WithZero.coe_one]) (by decide)
/-- **Erratum 4 (L1280/L1282)**: `litF54Case8_1` fails `mul_hadd` at `(a, 1, ab)`. -/
theorem erratum_F5_4_case8_1_L1280 : ¬ ∃ K : KrasnerHyperfield (WithZero V4),
    (∀ x y : WithZero V4, @HyperAdd.hadd _ K.toHyperAdd x y = litF54Case8_1 x y) ∧
    (∀ x y : WithZero V4, @Mul.mul _ K.toMul x y = x * y) :=
  erratum_of_mul_hadd_witness litF54Case8_1 v4_a 1 v4_ab 1 [1, v4_ab]
    (by simp [litF54Case8_1, mkV4FullTable, v4Pick, v4_ne, v4_muls])
    (by simp [litF54Case8_1, mkV4FullTable, v4Pick, v4_ne, ← WithZero.coe_one]) (by decide)

/-! ### Section 5: Commutative Diagrams 5 (L1186) and 6 (L1310) -/

private lemma c2_cases (u : Multiplicative (ZMod 2)) : u = 1 ∨ u = Multiplicative.ofAdd 1 := by
  revert u; decide
private def c2ToV4Hom (g : V4) (hg : g * g = 1) : Multiplicative (ZMod 2) →* V4 where
  toFun u := if u = 1 then 1 else g
  map_one' := by simp
  map_mul' u₁ u₂ := by
    rcases c2_cases u₁ with rfl | rfl <;> rcases c2_cases u₂ with rfl | rfl <;> simp [hg,
      show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide,
      show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide]
private lemma c2ToV4Hom_inj (g : V4) (hg : g * g = 1) (hg1 : g ≠ 1) :
    Function.Injective (c2ToV4Hom g hg) := fun u v huv ↦ by
  have ha : c2ToV4Hom g hg (Multiplicative.ofAdd 1) = g := by dsimp [c2ToV4Hom]
  rcases c2_cases u with rfl | rfl <;> rcases c2_cases v with rfl | rfl <;>
    first | rfl | exact absurd (by simpa [ha, eq_comm] using huv) hg1
private def mkV4IdHom {e₁ e₂ : V4} {t₁ t₂ : V4 → WithZero V4 → Bool}
    (hb : tableHomSubsetBool v4_xs (MonoidHom.id V4) t₁ t₂ = true) :
    HyperfieldHom (WithZeroGroupHyper V4 e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper V4 e₂ (tableOnePlus t₂)) :=
  WithZeroGroupHyper.mkHom (MonoidHom.id V4) (tableHomSubset_of_bool v4_xs mem_v4_xs _ _ _ hb)
@[simp] private lemma mkV4IdHom_val {e₁ e₂ : V4} {t₁ t₂ : V4 → WithZero V4 → Bool}
    (hb : tableHomSubsetBool v4_xs (MonoidHom.id V4) t₁ t₂ = true)
    (x : WithZeroGroupHyper V4 e₁ (tableOnePlus t₁)) : (mkV4IdHom (e₂ := e₂) hb x).val = x.val := by
  simp only [mkV4IdHom, WithZeroGroupHyper.mkHom_apply]
  induction x.val using WithZero.recZeroCoe <;> simp [WithZero.map'_zero]
private lemma mkIdInj {e₁ e₂ : V4} {t₁ t₂ : V4 → WithZero V4 → Bool}
    (hb : tableHomSubsetBool v4_xs (MonoidHom.id V4) t₁ t₂ = true) :
    IsWeakExtension (WithZeroGroupHyper V4 e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper V4 e₂ (tableOnePlus t₂)) :=
  isWeakExtension_iff.mpr
    ⟨mkV4IdHom hb, WithZeroGroupHyper.mkHom_injective _ _ Function.injective_id⟩
private def weakC2SubsetBool (e₀ : Multiplicative (ZMod 2)) (g : V4)
    (t : V4 → WithZero V4 → Bool) : Bool :=
  (if e₀ == 1 then t 1 0 else t g 0) && t 1 1 && t 1 (g : WithZero V4) && t g 1 && t g ↑g
private def mkC2ToV4WeakHom {e₀ : Multiplicative (ZMod 2)} {g e₂ : V4} (hg : g * g = 1)
    {t : V4 → WithZero V4 → Bool} (hb : weakC2SubsetBool e₀ g t = true) :
    HyperfieldHom (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) e₀)
      (WithZeroGroupHyper V4 e₂ (tableOnePlus t)) where
  toFun x := ⟨WithZero.map' (c2ToV4Hom g hg) x.val⟩
  map_zero' := by simp [WithZero.map'_zero]
  map_one' := by simp
  map_mul' x y := by ext; simp [map_mul]
  image_hadd_subset' x y := by
    rintro _ ⟨⟨z⟩, hz, rfl⟩; rcases x with ⟨x⟩; rcases y with ⟨y⟩; dsimp only
    induction x using WithZero.recZeroCoe with
    | zero => rw [WeakHyperfieldWithInv.mk_zero, WeakHyperfieldWithInv.zero_hadd,
        Set.mem_singleton_iff] at hz; cases hz; rw [WithZeroGroupHyper.mem_hadd_iff,
        WithZero.map'_zero, WithZeroGroupHyper.wzHadd_zero_left]; rfl
    | coe g₁ => induction y using WithZero.recZeroCoe with
      | zero => rw [WeakHyperfieldWithInv.mk_zero, WeakHyperfieldWithInv.hadd_zero,
          Set.mem_singleton_iff] at hz; cases hz; rw [WithZeroGroupHyper.mem_hadd_iff,
          WithZero.map'_zero, WithZeroGroupHyper.wzHadd_zero_right]; rfl
      | coe g₂ =>
        simp only [weakC2SubsetBool, Bool.and_eq_true] at hb
        rcases hb with ⟨⟨⟨⟨hb0, hb11⟩, hb1g⟩, hbg1⟩, hbgg⟩
        rw [WithZeroGroupHyper.mem_hadd_iff]
        simp only [WithZero.map'_coe, WithZeroGroupHyper.mem_wzHadd_coe, mem_tableOnePlus]
        induction z using WithZero.recZeroCoe with
        | zero =>
          have hz' : g₂ = e₀ * g₁ := WithZero.coe_injective
            (by simpa [WeakHyperfieldWithInv.ext_iff, WithZero.coe_ne_zero, ← WithZero.coe_mul]
              using hz)
          rw [WithZero.map'_zero, mul_zero, ← map_inv, ← map_mul, show g₁⁻¹ * g₂ = e₀ by
            rw [hz', mul_comm e₀ g₁, ← mul_assoc, inv_mul_cancel, one_mul]]
          rcases c2_cases e₀ with rfl | rfl <;> simpa [c2ToV4Hom] using hb0
        | coe g₃ =>
          rw [WithZero.map'_coe, ← WithZero.coe_inv, ← WithZero.coe_mul, ← map_inv, ← map_mul,
            ← map_mul]
          have hc (u) : c2ToV4Hom g hg u = 1 ∨ c2ToV4Hom g hg u = g := by
            by_cases hu : u = 1 <;> simp [c2ToV4Hom, hu]
          rcases hc (g₁⁻¹ * g₂) with h1 | h1 <;> rcases hc (g₁⁻¹ * g₃) with h2 | h2 <;>
            rw [h1, h2] <;> first | exact hb1g | exact hbgg |
              (rw [WithZero.coe_one]; first | exact hb11 | exact hbg1)
@[simp] private lemma mkC2ToV4WeakHom_val {e₀ : Multiplicative (ZMod 2)} {g e₂ : V4}
    (hg : g * g = 1) {t : V4 → WithZero V4 → Bool} (hb : weakC2SubsetBool e₀ g t = true)
    (x : WeakHyperfieldWithInv (Multiplicative (ZMod 2)) e₀) :
    (mkC2ToV4WeakHom (e₂ := e₂) hg hb x).val = WithZero.map' (c2ToV4Hom g hg) x.val := rfl
private lemma mkC2ToV4WeakHom_inj {e₀ : Multiplicative (ZMod 2)} {g e₂ : V4} (hg : g * g = 1)
    (hg1 : g ≠ 1) {t : V4 → WithZero V4 → Bool} (hb : weakC2SubsetBool e₀ g t = true) :
    ∃ f : HyperfieldHom (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) e₀)
        (WithZeroGroupHyper V4 e₂ (tableOnePlus t)), Function.Injective f :=
  ⟨mkC2ToV4WeakHom hg hb, fun _ _ h ↦ WeakHyperfieldWithInv.ext
    (WithZero.map'_injective (c2ToV4Hom_inj g hg hg1) (congrArg WithZeroGroupHyper.val h))⟩
private lemma k2_inj {L : Type*} [HyperAdd L] [Zero L] [One L] [Mul L] (h01 : (0 : L) ≠ 1)
    (f : HyperfieldHom KrasnerTwo L) : Function.Injective f := fun x y h ↦ by
  cases x <;> cases y <;> try rfl
  · exact absurd (f.map_zero.symm.trans (h.trans f.map_one)) h01
  · exact absurd (f.map_one.symm.trans (h.trans f.map_zero)) h01.symm
private def mkK2Hom {L : Type*} [HyperAdd L] [MulZeroOneClass L]
    (hz : ∀ x : L, x ∈ HyperAdd.hadd (0 : L) x ∧ x ∈ HyperAdd.hadd x 0)
    (h10 : (0 : L) ∈ HyperAdd.hadd (1 : L) 1) (h11 : (1 : L) ∈ HyperAdd.hadd (1 : L) 1) :
    HyperfieldHom KrasnerTwo L where
  toFun | .zero => 0 | .one => 1
  map_zero' := rfl; map_one' := rfl; map_mul' x y := by cases x <;> cases y <;> simp
  image_hadd_subset' x y := by
    rintro _ ⟨z, hz', rfl⟩; cases x <;> cases y <;> cases z <;> simp only [HyperAdd.hadd,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz' <;> try contradiction
    exacts [(hz _).1, (hz _).1, (hz _).2, h10, h11]

/-- Morphism `𝕊 → 𝕎 = W(C₂, -1)` in Diagram 5. -/
def diag5_sign_weakSign : HyperfieldHom SignHyperfield
    (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) where
  toFun | .zero => 0 | .one => 1 | .negOne => ⟨WithZero.coe (Multiplicative.ofAdd (1 : ZMod 2))⟩
  map_zero' := rfl; map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> apply WeakHyperfieldWithInv.ext <;> decide
  image_hadd_subset' x y := by
    rintro _ ⟨z, hz, rfl⟩; cases x <;> cases y <;> cases z <;> simp only [HyperAdd.hadd,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz <;> try contradiction
    all_goals simp only [WeakHyperfieldWithInv.mem_hadd_iff, ne_eq,
      WeakHyperfieldWithInv.ext_iff, WeakHyperfieldWithInv.val_zero,
      WeakHyperfieldWithInv.val_one, WeakHyperfieldWithInv.val_neg]
    all_goals decide
/-- Morphism `𝕊 → 𝕊^{⇑5}` in Diagram 5 (`-1 ↦ ab`). -/
def diag5_sign_sUpV5 : HyperfieldHom SignHyperfield HyperSUpV5 where
  toFun | .zero => 0 | .one => 1 | .negOne => ⟨(v4_ab : WithZero V4)⟩
  map_zero' := rfl; map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> apply WithZeroGroupHyper.ext <;> decide
  image_hadd_subset' x y := by
    rintro _ ⟨z, hz, rfl⟩; cases x <;> cases y <;> cases z <;> simp only [HyperAdd.hadd,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz <;> try contradiction
    all_goals rw [WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff]; decide
/-- Morphism `𝕎 → 𝕎^{⇑5}` in Diagram 5 (`a_{C₂} ↦ ab`). -/
def diag5_weakSign_wUpV5 : HyperfieldHom
    (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) HyperWUpV5 :=
  mkC2ToV4WeakHom (v4_mul_self v4_ab) (by decide)
/-- Morphism `𝕊^{⇑5} → 𝕎^{⇑5}` in Diagram 5. -/
def diag5_sUpV5_wUpV5 : HyperfieldHom HyperSUpV5 HyperWUpV5 := mkV4IdHom (by decide)
/-- Morphism `𝕊^{⇑5} → 𝕊^{⇑5}_→` in Diagram 5. -/
def diag5_sUpV5_sUpV5Arrow : HyperfieldHom HyperSUpV5 HyperSUpV5Arrow := mkV4IdHom (by decide)
/-- Morphism `𝕊^{⇑5}_→ → 𝕊^{⇑5}_{→^2}` in Diagram 5. -/
def diag5_sUpV5Arrow_sUpV5Arrow2 : HyperfieldHom HyperSUpV5Arrow HyperSUpV5Arrow2 :=
  mkV4IdHom (by decide)
/-- Morphism `𝕊^{⇑5}_{→^2} → 𝕎^{⇑5}_→` in Diagram 5. -/
def diag5_sUpV5Arrow2_wUpV5Arrow : HyperfieldHom HyperSUpV5Arrow2 HyperWUpV5Arrow :=
  mkV4IdHom (by decide)
/-- Morphism `𝕎^{⇑5} → 𝕎^{⇑5}_→` in Diagram 5. -/
def diag5_wUpV5_wUpV5Arrow : HyperfieldHom HyperWUpV5 HyperWUpV5Arrow := mkV4IdHom (by decide)
/-- Morphism `𝕏 → 𝕎^{⇑5}_→` in Diagram 5. -/
def diag5_x_wUpV5Arrow : HyperfieldHom HyperX HyperWUpV5Arrow := mkV4IdHom (by decide)

/-- Injectivity (`IsWeakExtension`) of all `9` morphisms in Diagram 5. -/
theorem diag5_injective_all :
    IsWeakExtension SignHyperfield
      (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) ∧
    IsWeakExtension SignHyperfield HyperSUpV5 ∧ IsWeakExtension
      (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) HyperWUpV5 ∧
    IsWeakExtension HyperSUpV5 HyperWUpV5 ∧ IsWeakExtension HyperSUpV5 HyperSUpV5Arrow ∧
    IsWeakExtension HyperSUpV5Arrow HyperSUpV5Arrow2 ∧ IsWeakExtension HyperSUpV5Arrow2
      HyperWUpV5Arrow ∧ IsWeakExtension HyperWUpV5 HyperWUpV5Arrow ∧
    IsWeakExtension HyperX HyperWUpV5Arrow := by
  refine ⟨isWeakExtension_iff.mpr ⟨diag5_sign_weakSign, fun x y h ↦ ?_⟩,
    isWeakExtension_iff.mpr ⟨diag5_sign_sUpV5, fun x y h ↦ ?_⟩, isWeakExtension_iff.mpr
      (mkC2ToV4WeakHom_inj (v4_mul_self v4_ab) (by decide) (by decide)), mkIdInj (by decide),
    mkIdInj (by decide), mkIdInj (by decide), mkIdInj (by decide), mkIdInj (by decide),
    mkIdInj (by decide)⟩
  · have hv := congrArg WeakHyperfieldWithInv.val h; cases x <;> cases y <;>
      first | rfl | exact absurd (by simpa [diag5_sign_weakSign] using hv) (by decide)
  · have hv := congrArg WithZeroGroupHyper.val h; cases x <;> cases y <;>
      first | rfl | exact absurd (by simpa [diag5_sign_sUpV5] using hv) (by decide)

/-- All commuting squares/faces of Diagram 5 (L1186). -/
theorem diag5_commutes :
    diag5_sUpV5_wUpV5.comp diag5_sign_sUpV5 = diag5_weakSign_wUpV5.comp diag5_sign_weakSign ∧
    diag5_sUpV5Arrow2_wUpV5Arrow.comp (diag5_sUpV5Arrow_sUpV5Arrow2.comp diag5_sUpV5_sUpV5Arrow) =
      diag5_wUpV5_wUpV5Arrow.comp diag5_sUpV5_wUpV5 := by
  refine ⟨HyperfieldHom.ext fun x ↦ WithZeroGroupHyper.ext ?_, HyperfieldHom.ext fun x ↦
    WithZeroGroupHyper.ext (by simp [diag5_sUpV5Arrow2_wUpV5Arrow, diag5_sUpV5Arrow_sUpV5Arrow2,
      diag5_sUpV5_sUpV5Arrow, diag5_wUpV5_wUpV5Arrow, diag5_sUpV5_wUpV5])⟩
  simp only [HyperfieldHom.comp_apply, diag5_sUpV5_wUpV5, diag5_weakSign_wUpV5, mkV4IdHom_val,
    mkC2ToV4WeakHom_val]
  cases x <;> rfl

/-- Morphism `𝔽₂ → (𝔽₂)^{⇑5}` in Diagram 6. -/
def diag6_f2_f2UpV5 : HyperfieldHom (DiscreteHyper (ZMod 2)) HyperF2UpV5 where
  toFun x := if x.val = 0 then 0 else 1
  map_zero' := (by simp); map_one' := by simp
  map_mul' x y := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
  image_hadd_subset' x y := by
    rw [DiscreteHyper.hadd_def, Set.image_singleton, Set.singleton_subset_iff,
      WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff]
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; fin_cases x <;> fin_cases y <;> decide
/-- Evaluation of `diag6_f2_f2UpV5`. -/
@[simp] theorem diag6_f2_f2UpV5_apply (x : DiscreteHyper (ZMod 2)) :
    diag6_f2_f2UpV5 x = if x.val = 0 then 0 else 1 := by rfl
/-- Morphism `𝕂 → 𝕂^{⇑5}` in Diagram 6. -/
def diag6_krasnerTwo_kUpV5 : HyperfieldHom KrasnerTwo HyperKUpV5 := mkK2Hom (fun _ ↦ by simp)
  (by rw [WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff]; decide)
  (by rw [WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff]; decide)
/-- Morphism `𝕂 → 𝕂^{↑3} = W(C₂, 1)` in Diagram 6. -/
def diag6_krasnerTwo_weakC2One :
    HyperfieldHom KrasnerTwo (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1) :=
  mkK2Hom (fun _ ↦ by simp)
    (by simp [WeakHyperfieldWithInv.ext_iff]) (by simp [WeakHyperfieldWithInv.ext_iff])
/-- Morphism `𝕂^{↑3} = W(C₂, 1) → (𝕂)^{\Rsh 5}` in Diagram 6 (`a_{C₂} ↦ v4_a`). -/
def diag6_weakC2One_kRsh5 :
    HyperfieldHom (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1) HyperKRsh5 :=
  mkC2ToV4WeakHom (v4_mul_self v4_a) (by decide)
/-- Morphism `(𝔽₂)^{⇑5} → (𝔽₂)^{⇑5}_→` in Diagram 6. -/
def diag6_f2UpV5_f2UpV5Arrow : HyperfieldHom HyperF2UpV5 HyperF2UpV5Arrow := mkV4IdHom (by decide)
/-- Evaluation of `diag6_f2UpV5_f2UpV5Arrow`. -/
@[simp] theorem diag6_f2UpV5_f2UpV5Arrow_apply (x : HyperF2UpV5) :
    diag6_f2UpV5_f2UpV5Arrow x = ⟨x.val⟩ := WithZeroGroupHyper.ext (mkV4IdHom_val _ x)
/-- Morphism `(𝔽₂)^{⇑5}_→ → 𝕂^{⇑5}_→` in Diagram 6. -/
def diag6_f2UpV5Arrow_kUpV5Arrow : HyperfieldHom HyperF2UpV5Arrow HyperKUpV5Arrow :=
  mkV4IdHom (by decide)
/-- Evaluation of `diag6_f2UpV5Arrow_kUpV5Arrow`. -/
@[simp] theorem diag6_f2UpV5Arrow_kUpV5Arrow_apply (x : HyperF2UpV5Arrow) :
    diag6_f2UpV5Arrow_kUpV5Arrow x = ⟨x.val⟩ := WithZeroGroupHyper.ext (mkV4IdHom_val _ x)
/-- Morphism `𝕂^{⇑5} → 𝕂^{⇑5}_→` in Diagram 6. -/
def diag6_kUpV5_kUpV5Arrow : HyperfieldHom HyperKUpV5 HyperKUpV5Arrow := mkV4IdHom (by decide)
/-- Evaluation of `diag6_kUpV5_kUpV5Arrow`. -/
@[simp] theorem diag6_kUpV5_kUpV5Arrow_apply (x : HyperKUpV5) :
    diag6_kUpV5_kUpV5Arrow x = ⟨x.val⟩ := WithZeroGroupHyper.ext (mkV4IdHom_val _ x)
/-- Morphism `(𝕂)^{\Rsh 5} → 𝕂^{⇑5}_→` in Diagram 6. -/
def diag6_kRsh5_kUpV5Arrow : HyperfieldHom HyperKRsh5 HyperKUpV5Arrow := mkV4IdHom (by decide)
/-- Evaluation of `diag6_kRsh5_kUpV5Arrow`. -/
@[simp] theorem diag6_kRsh5_kUpV5Arrow_apply (x : HyperKRsh5) :
    diag6_kRsh5_kUpV5Arrow x = ⟨x.val⟩ := WithZeroGroupHyper.ext (mkV4IdHom_val _ x)

/-- Injectivity (`IsWeakExtension`) of all order-2/order-3/order-5 morphisms in Diagram 6. -/
theorem diag6_injective_all :
    IsWeakExtension (DiscreteHyper (ZMod 2)) HyperF2UpV5 ∧ IsWeakExtension KrasnerTwo HyperKUpV5 ∧
    IsWeakExtension KrasnerTwo (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1) ∧
    IsWeakExtension (WeakHyperfieldWithInv (Multiplicative (ZMod 2)) 1) HyperKRsh5 ∧
    IsWeakExtension HyperF2UpV5 HyperF2UpV5Arrow ∧ IsWeakExtension HyperF2UpV5Arrow
      HyperKUpV5Arrow ∧ IsWeakExtension HyperKUpV5 HyperKUpV5Arrow ∧
    IsWeakExtension HyperKRsh5 HyperKUpV5Arrow := by
  refine ⟨isWeakExtension_iff.mpr ⟨diag6_f2_f2UpV5, fun x y h ↦ ?_⟩, isWeakExtension_iff.mpr
      ⟨_, k2_inj zero_ne_one diag6_krasnerTwo_kUpV5⟩, isWeakExtension_iff.mpr ⟨_, k2_inj
      zero_ne_one diag6_krasnerTwo_weakC2One⟩, isWeakExtension_iff.mpr (mkC2ToV4WeakHom_inj
      (v4_mul_self v4_a) (by decide) (by decide)), mkIdInj (by decide), mkIdInj (by decide),
    mkIdInj (by decide), mkIdInj (by decide)⟩
  have hv := congrArg WithZeroGroupHyper.val h; rcases x with ⟨x⟩; rcases y with ⟨y⟩
  fin_cases x <;> fin_cases y <;> first | rfl |
    (exact absurd (by simpa [diag6_f2_f2UpV5] using hv) (by decide))

/-- Commuting faces among the order-2/order-3/order-5 arrows of Diagram 6 (L1310). -/
theorem diag6_commutes :
    diag6_f2UpV5Arrow_kUpV5Arrow.comp (diag6_f2UpV5_f2UpV5Arrow.comp diag6_f2_f2UpV5) =
      diag6_kUpV5_kUpV5Arrow.comp (diag6_krasnerTwo_kUpV5.comp f2ToKrasnerTwo) ∧
    diag6_kUpV5_kUpV5Arrow.comp diag6_krasnerTwo_kUpV5 =
      diag6_kRsh5_kUpV5Arrow.comp (diag6_weakC2One_kRsh5.comp diag6_krasnerTwo_weakC2One) := by
  refine ⟨HyperfieldHom.ext fun x ↦ WithZeroGroupHyper.ext ?_,
    HyperfieldHom.ext fun x ↦ WithZeroGroupHyper.ext ?_⟩
  · simp only [HyperfieldHom.comp_apply, f2ToKrasnerTwo_apply, diag6_f2UpV5Arrow_kUpV5Arrow,
      diag6_f2UpV5_f2UpV5Arrow, diag6_kUpV5_kUpV5Arrow, mkV4IdHom_val]
    rcases x with ⟨x⟩; fin_cases x <;> rfl
  · simp only [HyperfieldHom.comp_apply, diag6_kUpV5_kUpV5Arrow, diag6_kRsh5_kUpV5Arrow,
      diag6_weakC2One_kRsh5, mkV4IdHom_val, mkC2ToV4WeakHom_val]
    cases x <;> rfl

end Papers.arxiv_2004_07241

end
