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
public import Mathlib.Data.ZMod.Basic

/-!
# Hyperfields of Order 5 with Cyclic Unit Group `C₄` (Section 2.4)

Formalizes Section 2.4 (`\ref{F5,1}`, Diagram 3, `\ref{F5,2}`, Diagram 4) under standard Lean
axioms: `9` `F5,1` classes + `13` valid `5`-bit tables + Diagram 3 (`14` arrows, `3` squares);
`7` `F5,2` classes + `9` valid `5`-bit tables + literal errata (`L853`, `L905`) + Diagram 4.
-/

public section

namespace Papers.arxiv_2004_07241

/-! ### Section 1: Cyclic Group `C₄`, Table Helpers, and 5-Bit Parameterizations -/

/-- Cyclic group `C₄` of order `4`. -/
abbrev C4 : Type := Multiplicative (ZMod 4)
/-- Boolean hyperaddition table type `C₄ → WithZero C₄ → Bool`. -/
abbrev C4Tab : Type := C4 → WithZero C4 → Bool
/-- Generator `a` of `C₄`. -/
@[expose] def c4_a : C4 := Multiplicative.ofAdd 1
/-- Element `a²` of `C₄`. -/
@[expose] def c4_a2 : C4 := c4_a * c4_a
/-- Element `a³` of `C₄`. -/
@[expose] def c4_a3 : C4 := c4_a⁻¹
/-- Exhaustive list of all elements of `C₄`. -/
@[expose] def c4_xs : List C4 := [1, c4_a, c4_a2, c4_a3]

local notation "wz1" => (1 : WithZero C4)
local notation "wza" => (c4_a : WithZero C4)
local notation "wza2" => (c4_a2 : WithZero C4)
local notation "wza3" => (c4_a3 : WithZero C4)
local notation "wzAll" => [wz1, wza, wza2, wza3]
local notation "wzAll0" => [0, wz1, wza, wza2, wza3]

/-- Every element of `C₄` lies in `c4_xs`. -/
theorem mem_c4_xs (g : C4) : g ∈ c4_xs := by revert g; decide
/-- `c4_a2 * c4_a2 = 1` in `C₄`. -/
theorem c4_a2_mul_self : c4_a2 * c4_a2 = 1 := by decide
/-- `c2_a * c2_a = 1` in `C₂`. -/
theorem c2_a_mul_self : c2_a * c2_a = 1 := by decide
/-- Only `1` and `c4_a2` satisfy `e * e = 1` in `C₄`. -/
theorem c4_eq_one_or_a2_of_mul_self {e : C4} (he : e * e = 1) : e = 1 ∨ e = c4_a2 := by
  revert e he; decide
/-- Construct a `C₄ → WithZero C₄ → Bool` table from lists for `1 ⊞ {1, a, a², a³}`. -/
@[expose] def mkC4Table (s1 sa sa2 sa3 : List (WithZero C4)) : C4Tab
  | x, z => if x == 1 then s1.contains z else if x == c4_a then sa.contains z
            else if x == c4_a2 then sa2.contains z else sa3.contains z
/-- All `32` boolean `5`-tuples `(b₁, b₂, b₃, b₄, b₅)`. -/
@[expose] def all5Bools : List (Bool × Bool × Bool × Bool × Bool) :=
  let bs := [false, true]; bs.flatMap fun b1 ↦ bs.flatMap fun b2 ↦
    bs.flatMap fun b3 ↦ bs.flatMap fun b4 ↦ bs.map fun b5 ↦ (b1, b2, b3, b4, b5)
/-- Every `5`-tuple of booleans lies in `all5Bools`. -/
theorem mem_all5Bools (b1 b2 b3 b4 b5 : Bool) : (b1, b2, b3, b4, b5) ∈ all5Bools := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
/-- General `5`-bit table for `C₄` with `-1 = a²` (`F5,1`). -/
@[expose] def c4_e2_table (b1 b2 b3 b4 b5 : Bool) : C4Tab :=
  let o (b : Bool) (l : List (WithZero C4)) := if b then l else []
  mkC4Table (o b1 [wz1] ++ o b3 [wza] ++ o b2 [wza2] ++ o b4 [wza3])
    (o b5 [wz1, wza] ++ o b4 [wza2] ++ o b3 [wza3]) (0 :: (o b1 [wz1, wza2] ++ o b5 [wza, wza3]))
    (o b5 [wz1, wza3] ++ o b4 [wza] ++ o b3 [wza2])
/-- General `5`-bit table for `C₄` with `-1 = 1` (`F5,2`). -/
@[expose] def c4_e1_table (b1 b2 b3 b4 b5 : Bool) : C4Tab :=
  let o (b : Bool) (l : List (WithZero C4)) := if b then l else []
  mkC4Table (0 :: (o b1 [wz1] ++ o b2 [wza] ++ o b3 [wza2] ++ o b4 [wza3]))
    (o b2 [wz1] ++ o b4 [wza] ++ o b5 [wza2, wza3]) (o b3 [wz1, wza2] ++ o b5 [wza, wza3])
    (o b4 [wz1] ++ o b5 [wza, wza2] ++ o b2 [wza3])

private def c4InvEquiv : C4 ≃* C4 := ⟨⟨(·⁻¹), (·⁻¹), inv_inv, inv_inv⟩, mul_inv⟩
private lemma mem_wzAll0 (z : WithZero C4) : z ∈ wzAll0 := by
  induction z using WithZero.recZeroCoe with | zero => decide | coe g => revert g; decide
private lemma onePlusToBool_tableOnePlus {G : Type*} (t : G → WithZero G → Bool) :
    onePlusToBool (tableOnePlus t) = t := by
  ext g z; refine Bool.eq_iff_iff.mpr ?_
  simpa [mem_tableOnePlus] using
    Set.ext_iff.mp (congrFun (tableOnePlus_onePlusToBool (tableOnePlus t)) g) z
private lemma notValid (e : C4) (t : C4Tab) (hf : validTableBool c4_xs e t = false) :
    ¬ ValidOnePlus e (tableOnePlus t) := fun hv ↦ Bool.false_ne_true <|
  hf ▸ onePlusToBool_tableOnePlus t ▸ validTableBool_onePlusToBool c4_xs mem_c4_xs e _ hv
private lemma isoOfAut {e₁ e₂ : C4} {t₁ t₂ : C4Tab}
    (ht : autTableIsoBool c4_xs zmod4AutMaps e₁ e₂ t₁ t₂ = true) :
    Nonempty (KrasnerEquiv (WithZeroGroupHyper C4 e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper C4 e₂ (tableOnePlus t₂))) := by
  let ok (σ : C4 → C4) := (σ e₁ == e₂) && c4_xs.all fun x ↦ (wzAll0).all fun z ↦
    t₁ x z == t₂ (σ x) (WithZero.recZeroCoe 0 (fun w ↦ (σ w : WithZero C4)) z)
  have ht' : (ok id || (ok (·⁻¹) || false)) = true := ht
  simp only [ok, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq] at ht'
  suffices ∀ ψ : C4 ≃* C4, (∀ g ∈ c4_xs, ∀ z ∈ wzAll0,
      t₁ g z = t₂ (ψ g) (WithZero.recZeroCoe 0 (fun w ↦ (ψ w : WithZero C4)) z)) → _ by
    rcases ht' with ⟨_, h⟩ | ⟨_, h⟩; exacts [this (MulEquiv.refl C4) h, this c4InvEquiv h]
  intro ψ hψ; refine ⟨WithZeroGroupHyper.equivOfMulEquiv ψ fun g ↦ ?_⟩
  ext z; simp only [Set.mem_image, mem_tableOnePlus]; refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst h; have hm := hψ g (mem_c4_xs g) u (mem_wzAll0 u)
    induction u using WithZero.recZeroCoe <;> simpa [WithZero.map'_coe, hu] using hm.symm
  · induction z using WithZero.recZeroCoe with
    | zero => exact ⟨0, by simpa using (hψ g (mem_c4_xs g) 0 (mem_wzAll0 0)).trans h, rfl⟩
    | coe y => exact ⟨↑(ψ.symm y), by
        simpa [hψ g (mem_c4_xs g) (↑(ψ.symm y)) (mem_wzAll0 _)] using h, by simp⟩
private noncomputable def c4IsoOfBool (e : C4) (t₁ t₂ : C4Tab)
    (h : autTableIsoBool c4_xs zmod4AutMaps e e t₁ t₂ = true) :
    KrasnerEquiv (WithZeroGroupHyper C4 e (tableOnePlus t₁))
      (WithZeroGroupHyper C4 e (tableOnePlus t₂)) := (isoOfAut h).some
private lemma castE {G : Type*} [CommGroup G] {e₁ e₂ : G} (he : e₁ = e₂)
    (op : G → Set (WithZero G)) :
    Nonempty (KrasnerEquiv (WithZeroGroupHyper G e₁ op) (WithZeroGroupHyper G e₂ op)) := by
  subst he; exact ⟨KrasnerEquiv.refl _⟩
private def c4Units (e : C4) (op : C4 → Set (WithZero C4)) :
    (WithZeroGroupHyper C4 e op)ˣ ≃* C4 where
  toFun u := WithZero.unzero fun h ↦ u.ne_zero (WithZeroGroupHyper.ext h)
  invFun g := Units.mk0 ⟨g⟩ fun h ↦ WithZero.coe_ne_zero (congrArg WithZeroGroupHyper.val h)
  left_inv _ := Units.ext (WithZeroGroupHyper.ext (WithZero.coe_unzero _))
  right_inv _ := WithZero.coe_injective (WithZero.coe_unzero _)
  map_mul' _ _ := WithZero.coe_injective (by simp [WithZero.coe_mul, WithZero.coe_unzero])
private lemma c4_cases (g : C4) : g = 1 ∨ g = c4_a ∨ g = c4_a2 ∨ g = c4_a3 := by revert g; decide
private lemma c4_ne : (1 : C4) ≠ c4_a ∧ 1 ≠ c4_a2 ∧ 1 ≠ c4_a3 ∧ c4_a ≠ 1 ∧ c4_a ≠ c4_a2 ∧
    c4_a ≠ c4_a3 ∧ c4_a2 ≠ 1 ∧ c4_a2 ≠ c4_a ∧ c4_a2 ≠ c4_a3 ∧ c4_a3 ≠ 1 ∧ c4_a3 ≠ c4_a ∧
    c4_a3 ≠ c4_a2 := by decide
private lemma wz_ne : wz1 ≠ wza ∧ wza ≠ wz1 ∧ wz1 ≠ wza2 ∧ wza2 ≠ wz1 ∧ wz1 ≠ wza3 ∧
    wza3 ≠ wz1 ∧ wza ≠ wza2 ∧ wza2 ≠ wza ∧ wza ≠ wza3 ∧ wza3 ≠ wza ∧ wza2 ≠ wza3 ∧
    wza3 ≠ wza2 := by decide
private lemma c4C {op : C4 → Set (WithZero C4)} {e : C4} (hv : ValidOnePlus e op)
    (x y x' y' : C4) (hx : x⁻¹ = x' := by decide) (hy : x⁻¹ * y = y' := by decide) :
    (y : WithZero C4) ∈ op x ↔ (y' : WithZero C4) ∈ op x' := by
  subst hx hy; exact ⟨hv.comm x y, fun h ↦ by
    simpa [inv_inv, inv_mul_cancel_left] using hv.comm x⁻¹ (x⁻¹ * y) h⟩
private lemma c4R {op : C4 → Set (WithZero C4)} {e : C4} (hv : ValidOnePlus e op)
    (x y x' y' : C4) (he : e * e = 1 := by decide) (hx : e * x * y⁻¹ = x' := by decide)
    (hy : y⁻¹ = y' := by decide) : (y : WithZero C4) ∈ op x ↔ (y' : WithZero C4) ∈ op x' := by
  subst hx hy; refine ⟨hv.rev x y, fun h ↦ ?_⟩; have h1 := hv.rev (e * x * y⁻¹) y⁻¹ h
  rw [inv_inv] at h1; rwa [show e * (e * x * y⁻¹) * y = x by rw [mul_assoc e _ y,
    mul_assoc (e * x), inv_mul_cancel, mul_one, ← mul_assoc, he, one_mul]] at h1
private def mkIdHom {e₁ e₂ : C4} {t₁ t₂ : C4Tab}
    (hb : tableHomSubsetBool c4_xs (MonoidHom.id C4) t₁ t₂ = true) :
    HyperfieldHom (WithZeroGroupHyper C4 e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper C4 e₂ (tableOnePlus t₂)) :=
  WithZeroGroupHyper.mkHom (MonoidHom.id C4) (tableHomSubset_of_bool c4_xs mem_c4_xs _ t₁ t₂ hb)
private lemma mkIdHom_inj {e₁ e₂ : C4} {t₁ t₂ : C4Tab}
    (hb : tableHomSubsetBool c4_xs (MonoidHom.id C4) t₁ t₂ = true) :
    Function.Injective (mkIdHom (e₁ := e₁) (e₂ := e₂) (t₁ := t₁) (t₂ := t₂) hb) :=
  WithZeroGroupHyper.mkHom_injective _ _ Function.injective_id
private lemma mkIdHom_apply {e₁ e₂ : C4} {t₁ t₂ : C4Tab}
    (hb : tableHomSubsetBool c4_xs (MonoidHom.id C4) t₁ t₂ = true) (x) :
    (mkIdHom (e₁ := e₁) (e₂ := e₂) (t₁ := t₁) (t₂ := t₂) hb) x = ⟨x.val⟩ := by
  cases x with | mk v => induction v using WithZero.recZeroCoe <;> simp [mkIdHom]
private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma wz1_neg (op : C4 → Set (WithZero C4)) : (1 : WithZeroGroupHyper C4 1 op) = -1 := by
  ext; simp
private lemma wza2_neg_ne (op : C4 → Set (WithZero C4)) :
    (1 : WithZeroGroupHyper C4 c4_a2 op) ≠ -1 := fun h ↦
  (by decide : (1 : WithZero C4) ≠ wza2) (by simpa using congrArg WithZeroGroupHyper.val h)
private lemma negOne_eq1_iff (K : Type*) [KrasnerHyperfield K] (φ : Kˣ ≃* C4) :
    negOneImg K φ = 1 ↔ (1 : K) = -1 := by
  let _ := WithZeroGroupHyper.krasnerHyperfield (negOneImg_mul_self K φ)
    (validOnePlus_inducedOnePlus K φ)
  rw [krasnerEquiv_one_eq_neg_one_iff (equivWithZeroGroupHyper K φ), WithZeroGroupHyper.ext_iff]
  simp [← WithZero.coe_one, eq_comm]
private lemma exhaustBits (e : C4) {n : ℕ}
    (bitsTab : Bool → Bool → Bool → Bool → Bool → C4Tab) (repTabs : Fin n → C4Tab)
    (hbits : ∀ op, ValidOnePlus e op →
      ∃ b₁ b₂ b₃ b₄ b₅, op = tableOnePlus (bitsTab b₁ b₂ b₃ b₄ b₅))
    (hall : all5Bools.all (fun b ↦
      !(validTableBool c4_xs e (bitsTab b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)) ||
      (List.finRange n).any (fun i ↦ autTableIsoBool c4_xs zmod4AutMaps e e
        (bitsTab b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) (repTabs i))) = true)
    (op : C4 → Set (WithZero C4)) (hv : ValidOnePlus e op) :
    ∃ i : Fin n, Nonempty (KrasnerEquiv (WithZeroGroupHyper C4 e op)
      (WithZeroGroupHyper C4 e (tableOnePlus (repTabs i)))) := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, rfl⟩ := hbits op hv
  have hv' := (onePlusToBool_tableOnePlus _) ▸ validTableBool_onePlusToBool c4_xs mem_c4_xs e _ hv
  have hb := List.all_eq_true.mp hall _ (mem_all5Bools b₁ b₂ b₃ b₄ b₅)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_finRange,
    true_and] at hb
  exact hb.elim (fun hf ↦ absurd (hf.symm.trans hv') Bool.false_ne_true)
    fun ⟨i, hi⟩ ↦ ⟨i, isoOfAut hi⟩

/-! ### Section 2: Proposition `\ref{F5,1}` (`C₄ ∪ {0}`, `a² = -1`, L541–772) -/

section F5_1

/-- `1 ⊞ g` table for `HyperF5` (Case `1.1a`, `c4_a ↦ 2` in `ZMod 5`). -/
@[expose] def tF5 : C4Tab := mkC4Table [wza] [wza3] [0] [wza2]
/-- `1 ⊞ g` table for Case `1.1b` (`c4_a ↦ 3` in `ZMod 5`). -/
@[expose] def tF5_b : C4Tab := mkC4Table [wza3] [wza2] [0] [wza]
/-- `1 ⊞ g` table for `HyperY` (Case `3.3a`). -/
@[expose] def tY : C4Tab := mkC4Table [wza, wza2] [wz1, wza, wza3] [0, wza, wza3] [wz1, wza2, wza3]
/-- `1 ⊞ g` table for Case `3.3b` (isomorphic to `HyperY`). -/
@[expose] def tY_b : C4Tab :=
  mkC4Table [wza2, wza3] [wz1, wza, wza2] [0, wza, wza3] [wz1, wza, wza3]
/-- `1 ⊞ g` table for `HyperYArrow` (Case `3.4b`, `𝕐_→`). -/
@[expose] def tYArrow : C4Tab := mkC4Table [wza, wza2, wza3] wzAll [0, wza, wza3] wzAll
/-- `1 ⊞ g` table for `HyperSUp5` (Case `4.1a`, `𝕊^{↑5}`). -/
@[expose] def tSUp5 : C4Tab := mkC4Table [wz1] [wz1, wza] wzAll0 [wz1, wza3]
/-- `1 ⊞ g` table for `HyperWUp5` (Case `4.1b`, `𝕎^{↑5}`). -/
@[expose] def tWUp5 : C4Tab := mkC4Table [wz1, wza2] [wz1, wza] wzAll0 [wz1, wza3]
/-- `1 ⊞ g` table for `HyperSUp5Arrow` (Case `4.2a`, `𝕊^{↑5}_→`). -/
@[expose] def tSUp5Arrow : C4Tab := mkC4Table [wz1, wza3] [wz1, wza, wza2] wzAll0 [wz1, wza, wza3]
/-- `1 ⊞ g` table for Case `4.3a` (isomorphic to `HyperSUp5Arrow`). -/
@[expose] def tSUp5Arrow_b : C4Tab := mkC4Table [wz1, wza] [wz1, wza, wza3] wzAll0 [wz1, wza2, wza3]
/-- `1 ⊞ g` table for `HyperWUp5Arrow` (Case `4.2b`, `𝕎^{↑5}_→`). -/
@[expose] def tWUp5Arrow : C4Tab :=
  mkC4Table [wz1, wza2, wza3] [wz1, wza, wza2] wzAll0 [wz1, wza, wza3]
/-- `1 ⊞ g` table for Case `4.3b` (isomorphic to `HyperWUp5Arrow`). -/
@[expose] def tWUp5Arrow_b : C4Tab :=
  mkC4Table [wz1, wza, wza2] [wz1, wza, wza3] wzAll0 [wz1, wza2, wza3]
/-- `1 ⊞ g` table for `HyperSUp5Arrow2` (Case `4.4a`, `𝕊^{↑5}_{→^2}`). -/
@[expose] def tSUp5Arrow2 : C4Tab := mkC4Table [wz1, wza, wza3] wzAll wzAll0 wzAll
/-- `1 ⊞ g` table for `HyperWUp5Arrow2` (Case `4.4b`, `𝕎^{↑5}_{→^2}`). -/
@[expose] def tWUp5Arrow2 : C4Tab := mkC4Table wzAll wzAll wzAll0 wzAll
/-- Table family of the `9` canonical isomorphism classes in `F5,1`. -/
@[expose] def f51Tables : Fin 9 → C4Tab
  | ⟨0, _⟩ => tF5 | ⟨1, _⟩ => tY | ⟨2, _⟩ => tYArrow | ⟨3, _⟩ => tSUp5 | ⟨4, _⟩ => tWUp5
  | ⟨5, _⟩ => tSUp5Arrow | ⟨6, _⟩ => tWUp5Arrow | ⟨7, _⟩ => tSUp5Arrow2 | ⟨8, _⟩ => tWUp5Arrow2

/-- Canonical `HyperF5` (`𝔽₅` on `C₄ ∪ {0}`, Case `1.1a`). -/
abbrev HyperF5 : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tF5)
/-- Canonical `HyperY` (`𝕐`, Case `3.3a`). -/
abbrev HyperY : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tY)
/-- Canonical `HyperYArrow` (`𝕐_→`, Case `3.4b`). -/
abbrev HyperYArrow : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tYArrow)
/-- Canonical `HyperSUp5` (`𝕊^{↑5}`, Case `4.1a`). -/
abbrev HyperSUp5 : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tSUp5)
/-- Canonical `HyperWUp5` (`𝕎^{↑5}`, Case `4.1b`). -/
abbrev HyperWUp5 : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tWUp5)
/-- Canonical `HyperSUp5Arrow` (`𝕊^{↑5}_→`, Case `4.2a`). -/
abbrev HyperSUp5Arrow : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tSUp5Arrow)
/-- Canonical `HyperWUp5Arrow` (`𝕎^{↑5}_→`, Case `4.2b`). -/
abbrev HyperWUp5Arrow : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tWUp5Arrow)
/-- Canonical `HyperSUp5Arrow2` (`𝕊^{↑5}_{→^2}`, Case `4.4a`). -/
abbrev HyperSUp5Arrow2 : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tSUp5Arrow2)
/-- Canonical `HyperWUp5Arrow2` (`𝕎^{↑5}_{→^2}`, Case `4.4b`). -/
abbrev HyperWUp5Arrow2 : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus tWUp5Arrow2)
/-- Indexed family of the `9` canonical `F5,1` hyperfield types. -/
abbrev f51Hyperfields (i : Fin 9) : Type := WithZeroGroupHyper C4 c4_a2 (tableOnePlus (f51Tables i))

/-- All `9` canonical `F5,1` tables satisfy `ValidOnePlus`. -/
theorem validOnePlus_f51Tables (i : Fin 9) : ValidOnePlus c4_a2 (tableOnePlus (f51Tables i)) :=
  validOnePlus_of_validTableBool c4_xs mem_c4_xs c4_a2 (f51Tables i) (by revert i; decide)
/-- `ValidOnePlus` for duplicate `F5,1` representatives (`1.1b`, `3.3b`, `4.3a`, `4.3b`). -/
theorem validOnePlus_f51_dups : ValidOnePlus c4_a2 (tableOnePlus tF5_b) ∧
    ValidOnePlus c4_a2 (tableOnePlus tY_b) ∧ ValidOnePlus c4_a2 (tableOnePlus tSUp5Arrow_b) ∧
    ValidOnePlus c4_a2 (tableOnePlus tWUp5Arrow_b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply validOnePlus_of_validTableBool c4_xs mem_c4_xs; decide)
/-- `KrasnerHyperfield` instance across `f51Hyperfields`. -/
instance instKrasnerHyperfieldF51 (i : Fin 9) : KrasnerHyperfield (f51Hyperfields i) :=
  WithZeroGroupHyper.krasnerHyperfield c4_a2_mul_self (validOnePlus_f51Tables i)
instance instHF5 : KrasnerHyperfield HyperF5 := instKrasnerHyperfieldF51 0
instance instHY : KrasnerHyperfield HyperY := instKrasnerHyperfieldF51 1
instance instHYArrow : KrasnerHyperfield HyperYArrow := instKrasnerHyperfieldF51 2
instance instHSUp5 : KrasnerHyperfield HyperSUp5 := instKrasnerHyperfieldF51 3
instance instHWUp5 : KrasnerHyperfield HyperWUp5 := instKrasnerHyperfieldF51 4
instance instHSUp5Arrow : KrasnerHyperfield HyperSUp5Arrow := instKrasnerHyperfieldF51 5
instance instHWUp5Arrow : KrasnerHyperfield HyperWUp5Arrow := instKrasnerHyperfieldF51 6
instance instHSUp5Arrow2 : KrasnerHyperfield HyperSUp5Arrow2 := instKrasnerHyperfieldF51 7
instance instHWUp5Arrow2 : KrasnerHyperfield HyperWUp5Arrow2 := instKrasnerHyperfieldF51 8

private def zmod5List : List (ZMod 5) := [0, 1, 2, 3, 4]
private lemma mem_zmod5List (x : ZMod 5) : x ∈ zmod5List := by revert x; decide
private def natToC4 (r x : ZMod 5) : WithZero C4 :=
  if x = 0 then 0 else if x = 1 then wz1 else if x = r then wza
  else if x = r * r then wza2 else wza3
private def c4ToZMod5 (r : ZMod 5) : WithZero C4 → ZMod 5 | 0 => 0 | (g : C4) => r ^ g.toAdd.val
private def zmod5TableOk (r : ZMod 5) (t : C4Tab) : Bool :=
  zmod5List.all (fun x ↦ c4ToZMod5 r (natToC4 r x) == x) &&
  (wzAll0).all (fun y ↦ natToC4 r (c4ToZMod5 r y) == y) &&
  zmod5List.all (fun x ↦ zmod5List.all fun y ↦ natToC4 r (x * y) == natToC4 r x * natToC4 r y) &&
  zmod5List.all (fun x ↦ zmod5List.all fun y ↦ (wzAll0).all fun z ↦
    (z == natToC4 r (x + y)) == wzHaddBool t (natToC4 r x) (natToC4 r y) z)
private def zmod5Equiv (r : ZMod 5) (t : C4Tab) (hok : zmod5TableOk r t = true := by decide) :
    KrasnerEquiv (DiscreteHyper (ZMod 5)) (WithZeroGroupHyper C4 c4_a2 (tableOnePlus t)) :=
  have hs : (∀ x ∈ zmod5List, c4ToZMod5 r (natToC4 r x) = x) ∧
      (∀ y ∈ wzAll0, natToC4 r (c4ToZMod5 r y) = y) ∧
      (∀ x ∈ zmod5List, ∀ y ∈ zmod5List, natToC4 r (x * y) = natToC4 r x * natToC4 r y) ∧
      (∀ x ∈ zmod5List, ∀ y ∈ zmod5List, ∀ z ∈ wzAll0,
        (z == natToC4 r (x + y)) = wzHaddBool t (natToC4 r x) (natToC4 r y) z) := by
    simpa only [zmod5TableOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, and_assoc] using hok
  { toFun := fun x ↦ ⟨natToC4 r x.val⟩, invFun := fun y ↦ ⟨c4ToZMod5 r y.val⟩
    left_inv := fun x ↦ DiscreteHyper.ext (hs.1 _ (mem_zmod5List _))
    right_inv := fun y ↦ WithZeroGroupHyper.ext (hs.2.1 _ (mem_wzAll0 _)), map_zero' := rfl
    map_mul' := fun x y ↦ WithZeroGroupHyper.ext (hs.2.2.1 _ (mem_zmod5List _) _ (mem_zmod5List _))
    image_hadd' := fun x y ↦ by
      rw [DiscreteHyper.hadd_def, Set.image_singleton]; ext z
      rw [Set.mem_singleton_iff, WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff,
        WithZeroGroupHyper.ext_iff, ← beq_iff_eq (a := z.val),
        hs.2.2.2 _ (mem_zmod5List _) _ (mem_zmod5List _) _ (mem_wzAll0 _)] }

/-- `DiscreteHyper (ZMod 5)` is isomorphic (`KrasnerEquiv`) to `HyperF5` via `a ↦ 2`. -/
def discreteZMod5EquivHyperF5 : KrasnerEquiv (DiscreteHyper (ZMod 5)) HyperF5 := zmod5Equiv 2 tF5
/-- `DiscreteHyper (ZMod 5)` is isomorphic to Case `1.1b` via `a ↦ 3`. -/
def discreteZMod5EquivCase1_1b :
    KrasnerEquiv (DiscreteHyper (ZMod 5)) (WithZeroGroupHyper C4 c4_a2 (tableOnePlus tF5_b)) :=
  zmod5Equiv 3 tF5_b
/-- Case `3.3a` (`HyperY`) and Case `3.3b` are isomorphic (`KrasnerEquiv`) via `x ↦ x⁻¹`. -/
noncomputable def hyperYEquivCase3_3b :
    KrasnerEquiv HyperY (WithZeroGroupHyper C4 c4_a2 (tableOnePlus tY_b)) :=
  c4IsoOfBool c4_a2 tY tY_b (by decide)
/-- Case `4.2a` (`HyperSUp5Arrow`) and Case `4.3a` are isomorphic via `x ↦ x⁻¹`. -/
noncomputable def hyperSUp5ArrowEquivCase4_3a :
    KrasnerEquiv HyperSUp5Arrow (WithZeroGroupHyper C4 c4_a2 (tableOnePlus tSUp5Arrow_b)) :=
  c4IsoOfBool c4_a2 tSUp5Arrow tSUp5Arrow_b (by decide)
/-- Case `4.2b` (`HyperWUp5Arrow`) and Case `4.3b` are isomorphic via `x ↦ x⁻¹`. -/
noncomputable def hyperWUp5ArrowEquivCase4_3b :
    KrasnerEquiv HyperWUp5Arrow (WithZeroGroupHyper C4 c4_a2 (tableOnePlus tWUp5Arrow_b)) :=
  c4IsoOfBool c4_a2 tWUp5Arrow tWUp5Arrow_b (by decide)

/-- Invalid cases of Proposition `\ref{F5,1}`: Cases `1.2`, `2.1`–`2.3`, `3.1`, `3.2`, `3.4a`. -/
theorem f51_invalid_cases :
    (∀ b2, ¬ ValidOnePlus c4_a2 (tableOnePlus (c4_e2_table false b2 true true false))) ∧
    (∀ b2, ¬ ValidOnePlus c4_a2 (tableOnePlus (c4_e2_table true b2 false true false))) ∧
    (∀ b2, ¬ ValidOnePlus c4_a2 (tableOnePlus (c4_e2_table true b2 true false false))) ∧
    (∀ b2, ¬ ValidOnePlus c4_a2 (tableOnePlus (c4_e2_table true b2 true true false))) ∧
    ¬ ValidOnePlus c4_a2 (tableOnePlus (c4_e2_table false true false false true)) ∧
    ¬ ValidOnePlus c4_a2 (tableOnePlus (c4_e2_table false false false true true)) ∧
    ¬ ValidOnePlus c4_a2 (tableOnePlus (c4_e2_table false false true true true)) := by
  refine ⟨?_, ?_, ?_, ?_, notValid _ _ (by decide), notValid _ _ (by decide),
    notValid _ _ (by decide)⟩ <;> exact fun b2 ↦ notValid c4_a2 _ (by revert b2; decide)
/-- All `9` canonical `F5,1` hyperfields are pairwise non-isomorphic. -/
theorem f51_pairwise_not_iso (i j : Fin 9) (hne : i ≠ j) :
    IsEmpty (KrasnerEquiv (f51Hyperfields i) (f51Hyperfields j)) :=
  isEmpty_krasnerEquiv_of_autTableIsoBool_false c4_xs zmod4AutMaps mem_zmod4AutMaps
    c4_a2_mul_self c4_a2_mul_self (validOnePlus_f51Tables i) (validOnePlus_f51Tables j)
    (by revert i j hne; decide)
/-- Exact count of valid `5`-bit tables for `C₄` with `-1 = a²` is `13` out of `32`. -/
theorem f51_valid_table_count : all5Bools.countP (fun b ↦ validTableBool c4_xs c4_a2
    (c4_e2_table b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)) = 13 := by
  decide

private lemma e2_eq_bits {op : C4 → Set (WithZero C4)} (hv : ValidOnePlus c4_a2 op) :
    ∃ b1 b2 b3 b4 b5 : Bool, op = tableOnePlus (c4_e2_table b1 b2 b3 b4 b5) := by
  classical
  let a := c4_a; let a2 := c4_a2; let a3 := c4_a3
  let b1 := decide (wz1 ∈ op 1); let b2 := decide (wza2 ∈ op 1); let b3 := decide (wza ∈ op 1)
  let b4 := decide (wza3 ∈ op 1); let b5 := decide (wz1 ∈ op c4_a)
  have ha1 := (c4C hv a a a3 1).trans (c4R hv a3 1 a 1); have ha3 := c4R hv a a3 1 a
  have ha2 := (c4C hv a a2 a3 a).trans (c4R hv a3 a 1 a3); have h12 := c4R hv a2 1 1 1
  have ha_2 := (c4R hv a2 a a3 a3).trans (c4C hv a3 a3 a 1); have h33 := c4C hv a3 a3 a 1
  have h22 := (c4C hv a2 a2 a2 1).trans h12; have h32 := (c4R hv a2 a3 a a).trans ha1
  have h13 := c4R hv a3 1 a 1; have h31 := c4R hv a3 a 1 a3
  have h23 := (c4C hv a3 a2 a a3).trans ha3; dsimp only [a, a2, a3] at *
  simp only [WithZero.coe_one] at h12 h13; refine ⟨b1, b2, b3, b4, b5, ?_⟩; ext g z
  induction z using WithZero.recZeroCoe with
  | zero => rw [hv.zero_mem_iff g, mem_tableOnePlus]
            rcases c4_cases g with rfl | rfl | rfl | rfl <;> simp [c4_e2_table, mkC4Table, c4_ne]
  | coe y => rw [mem_tableOnePlus]; rcases c4_cases g with rfl | rfl | rfl | rfl <;>
      rcases c4_cases y with rfl | rfl | rfl | rfl <;> simp [b1, b2, b3, b4, b5, ha1, ha2, ha3,
        h12, ha_2, h22, h32, h13, h31, h23, h33, c4_e2_table, mkC4Table, c4_ne, wz_ne]

/-- Every valid `WithZeroGroupHyper C4 c4_a2 op` is isomorphic to one of `f51Hyperfields`. -/
theorem f51_exhaust_withZero (op : C4 → Set (WithZero C4)) (hv : ValidOnePlus c4_a2 op) :
    ∃ i : Fin 9, Nonempty (KrasnerEquiv (WithZeroGroupHyper C4 c4_a2 op) (f51Hyperfields i)) :=
  exhaustBits c4_a2 c4_e2_table f51Tables (fun _ ↦ e2_eq_bits) (by decide) op hv
/-- Every `K` with `φ : Kˣ ≃* C4` and `1 ≠ -1` is isomorphic to some `f51Hyperfields i`. -/
theorem f51_classification (K : Type*) [KrasnerHyperfield K] (φ : Kˣ ≃* C4)
    (hne : (1 : K) ≠ -1) : ∃ i : Fin 9, Nonempty (KrasnerEquiv K (f51Hyperfields i)) := by
  have he : negOneImg K φ = c4_a2 := (c4_eq_one_or_a2_of_mul_self
    (negOneImg_mul_self K φ)).resolve_left fun h ↦ hne ((negOne_eq1_iff K φ).mp h)
  obtain ⟨i, ⟨hi⟩⟩ := f51_exhaust_withZero _ (he ▸ validOnePlus_inducedOnePlus K φ)
  exact ⟨i, ⟨((equivWithZeroGroupHyper K φ).trans (castE he _).some).trans hi⟩⟩
/-- Exact cardinality `9` of isomorphism classes in `F5,1` on `Option C4`. -/
theorem f51_quotient_card : Nat.card (Quotient (Setoid.comap Subtype.val
    (krasnerEquivSetoid (Option C4)) : Setoid {s : KrasnerHyperfield (Option C4) //
      let _ := s; Nonempty ((Option C4)ˣ ≃* C4) ∧ (1 : Option C4) ≠ -1})) = 9 := by
  refine quotient_subtype_card_eq_of_classification _ (m := 5) (by decide) f51Hyperfields
    (fun i ↦ by revert i; decide) (fun i e ↦ let _ := e.krasnerHyperfield;
      ⟨⟨(krasnerEquiv_to_unitsMulEquiv e.krasnerEquiv).symm.trans (c4Units _ _)⟩,
       fun h1 ↦ wza2_neg_ne _ ((krasnerEquiv_one_eq_neg_one_iff e.krasnerEquiv).mpr h1)⟩)
    f51_pairwise_not_iso (fun s ⟨⟨φ⟩, hne⟩ ↦ let _ := s; f51_classification (Option C4) φ hne)

end F5_1

/-! ### Section 3: Diagram 3 (L773–782) -/

section Diagram3

/-- Group embedding `C₂ →* C₄` sending `c2_a ↦ c4_a2`. -/
@[expose] def c2ToC4 : C2 →* C4 where
  toFun x := if x = 1 then 1 else c4_a2
  map_one' := rfl; map_mul' x y := by revert x y; decide
/-- `c2ToC4` is injective. -/
theorem c2ToC4_injective : Function.Injective c2ToC4 := fun x y h ↦ by revert x y h; decide

private lemma c2Hadd (e2 : C2) (x y z : WithZero C2) :
    (⟨z⟩ : WeakHyperfieldWithInv C2 e2) ∈ HyperAdd.hadd ⟨x⟩ ⟨y⟩ ↔
      (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = (e2 : WithZero C2) * x) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ (e2 : WithZero C2) * x ∧ z ≠ 0) := by
  rw [WeakHyperfieldWithInv.mem_hadd_iff]; simp only [ne_eq, WeakHyperfieldWithInv.ext_iff,
    WeakHyperfieldWithInv.val_zero, WeakHyperfieldWithInv.val_neg]
private def c2Sub (e2 : C2) (t : C4Tab) : Bool :=
  let wz2 : List (WithZero C2) := (0 : WithZero C2) :: c2_xs.map WithZero.coe
  wz2.all fun x ↦ wz2.all fun y ↦ wz2.all fun u ↦
    !decide ((x = 0 ∧ u = y) ∨ (y = 0 ∧ u = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = (e2 : WithZero C2) * x) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ (e2 : WithZero C2) * x ∧ u ≠ 0)) ||
    wzHaddBool t (WithZero.map' c2ToC4 x) (WithZero.map' c2ToC4 y) (WithZero.map' c2ToC4 u)
private def mkC2Hom (e2 : C2) (e4 : C4) (t : C4Tab) (h : c2Sub e2 t = true) :
    HyperfieldHom (WeakHyperfieldWithInv C2 e2) (WithZeroGroupHyper C4 e4 (tableOnePlus t)) where
  toFun x := ⟨WithZero.map' c2ToC4 x.val⟩
  map_zero' := rfl; map_one' := rfl
  map_mul' _ _ := by ext; simp [map_mul]
  image_hadd_subset' x y := by
    rintro _ ⟨u, hu, rfl⟩; rw [WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff]
    dsimp only [c2Sub] at h
    let m := mem_wzs c2_xs mem_c2_xs; have hxu := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h x.val (m _)) y.val (m _)) u.val (m _)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hxu
    exact hxu.resolve_left (not_not.mpr ((c2Hadd e2 x.val y.val u.val).mp hu))
private lemma mkC2Hom_inj {e2 : C2} {e4 : C4} {t : C4Tab} (h : c2Sub e2 t = true) :
    Function.Injective (mkC2Hom e2 e4 t h) := fun _ _ hxy ↦ WeakHyperfieldWithInv.ext
  (WithZero.map'_injective c2ToC4_injective (congrArg WithZeroGroupHyper.val hxy))

/-- `𝔽₃ → 𝕎` (`DiscreteHyper (ZMod 3) → WeakHyperfieldWithInv C2 c2_a`). -/
def hom_F3_W : HyperfieldHom (DiscreteHyper (ZMod 3)) (WeakHyperfieldWithInv C2 c2_a) where
  toFun x := if x.val = 0 then 0 else if x.val = 1 then 1 else ⟨(c2_a : WithZero C2)⟩
  map_zero' := rfl; map_one' := rfl
  map_mul' x y := by
    have h2 : (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 ∧ (2 : ZMod 3) * 2 = 1 := by decide
    rcases zmod3_cases x.val with hx | hx | hx <;> rcases zmod3_cases y.val with hy | hy | hy <;>
      simp [DiscreteHyper.val_mul, hx, hy, h2, WeakHyperfieldWithInv.ext_iff,
        ← WithZero.coe_mul, c2_a_mul_self]
  image_hadd_subset' x y := by
    rw [DiscreteHyper.hadd_def, Set.image_singleton, Set.singleton_subset_iff]
    rcases zmod3_cases x.val with hx | hx | hx <;> rcases zmod3_cases y.val with hy | hy | hy <;>
      · simp only [hx, hy, ↓reduceIte, zero_add, add_zero]
        exact (c2Hadd c2_a _ _ _).mpr (by decide)
/-- `hom_F3_W` is injective (`IsWeakExtension`). -/
theorem hom_F3_W_injective : Function.Injective hom_F3_W := fun ⟨xv⟩ ⟨yv⟩ h ↦ by
  rcases zmod3_cases xv with rfl | rfl | rfl <;> rcases zmod3_cases yv with rfl | rfl | rfl <;>
    first | rfl | exact absurd (congrArg WeakHyperfieldWithInv.val h) (by decide)
/-- `𝕊 → 𝕎` (`SignHyperfield → WeakHyperfieldWithInv C2 c2_a`). -/
def hom_S_W : HyperfieldHom SignHyperfield (WeakHyperfieldWithInv C2 c2_a) where
  toFun | .zero => 0 | .one => 1 | .negOne => ⟨(c2_a : WithZero C2)⟩
  map_zero' := rfl; map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> exact WeakHyperfieldWithInv.ext (by decide)
  image_hadd_subset' x y := by rintro _ ⟨u, hu, rfl⟩; cases x <;> cases y <;> cases u <;>
    simp only [HyperAdd.hadd, Set.mem_singleton_iff, Set.mem_insert_iff] at hu <;>
    first | contradiction | (rw [c2Hadd]; decide)
/-- `hom_S_W` is injective. -/
theorem hom_S_W_injective : Function.Injective hom_S_W := fun x y h ↦ by cases x <;> cases y <;>
  first | rfl | exact absurd (congrArg WeakHyperfieldWithInv.val h) (by decide)
/-- `𝕊 → 𝕊^{↑5}` (`SignHyperfield → HyperSUp5`). -/
def hom_S_SUp5 : HyperfieldHom SignHyperfield HyperSUp5 where
  toFun | .zero => 0 | .one => 1 | .negOne => ⟨wza2⟩
  map_zero' := rfl; map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> exact WithZeroGroupHyper.ext (by decide)
  image_hadd_subset' x y := by
    rintro _ ⟨u, hu, rfl⟩; rw [WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff]
    cases x <;> cases y <;> cases u <;> simp only [HyperAdd.hadd, Set.mem_singleton_iff,
      Set.mem_insert_iff] at hu <;> first | contradiction | decide
/-- `hom_S_SUp5` is injective. -/
theorem hom_S_SUp5_injective : Function.Injective hom_S_SUp5 := fun x y h ↦ by
  cases x <;> cases y <;> first | rfl | exact absurd (congrArg (·.val) h) (by decide)
/-- `𝕎 → 𝕎^{↑5}` (`WeakHyperfieldWithInv C2 c2_a → HyperWUp5`). -/
def hom_W_WUp5 : HyperfieldHom (WeakHyperfieldWithInv C2 c2_a) HyperWUp5 :=
  mkC2Hom c2_a c4_a2 tWUp5 (by decide)
/-- `hom_W_WUp5` is injective. -/
theorem hom_W_WUp5_injective : Function.Injective hom_W_WUp5 := mkC2Hom_inj _
/-- `𝕊^{↑5} → 𝕎^{↑5}`. -/
def hom_SUp5_WUp5 : HyperfieldHom HyperSUp5 HyperWUp5 := mkIdHom (by decide)
/-- `𝕊^{↑5} → 𝕊^{↑5}_→`. -/
def hom_SUp5_SUp5Arrow : HyperfieldHom HyperSUp5 HyperSUp5Arrow := mkIdHom (by decide)
/-- `𝕊^{↑5}_→ → 𝕊^{↑5}_{→^2}`. -/
def hom_SUp5Arrow_SUp5Arrow2 : HyperfieldHom HyperSUp5Arrow HyperSUp5Arrow2 := mkIdHom (by decide)
/-- `𝕎^{↑5} → 𝕎^{↑5}_→`. -/
def hom_WUp5_WUp5Arrow : HyperfieldHom HyperWUp5 HyperWUp5Arrow := mkIdHom (by decide)
/-- `𝕎^{↑5}_→ → 𝕎^{↑5}_{→^2}`. -/
def hom_WUp5Arrow_WUp5Arrow2 : HyperfieldHom HyperWUp5Arrow HyperWUp5Arrow2 := mkIdHom (by decide)
/-- `𝕊^{↑5}_→ → 𝕎^{↑5}_→`. -/
def hom_SUp5Arrow_WUp5Arrow : HyperfieldHom HyperSUp5Arrow HyperWUp5Arrow := mkIdHom (by decide)
/-- `𝕊^{↑5}_{→^2} → 𝕎^{↑5}_{→^2}`. -/
def hom_SUp5Arrow2_WUp5Arrow2 : HyperfieldHom HyperSUp5Arrow2 HyperWUp5Arrow2 := mkIdHom (by decide)
/-- `𝔽₅ → 𝕊^{↑5}_→` via `a ↦ 3` in `(ZMod 5)ˣ`. -/
def hom_F5_SUp5Arrow : HyperfieldHom (DiscreteHyper (ZMod 5)) HyperSUp5Arrow :=
  (mkIdHom (by decide)).comp
    (HyperfieldHom.ofUnitalKrasnerHom discreteZMod5EquivCase1_1b.toUnitalKrasnerHom)
/-- `𝕐 → 𝕐_→`. -/
def hom_Y_YArrow : HyperfieldHom HyperY HyperYArrow := mkIdHom (by decide)
/-- `𝕐_→ → 𝕎^{↑5}_{→^2}`. -/
def hom_YArrow_WUp5Arrow2 : HyperfieldHom HyperYArrow HyperWUp5Arrow2 := mkIdHom (by decide)

/-- Injectivity (`IsWeakExtension`) of the remaining Diagram 3 arrows. -/
theorem diagram3_arrows_injective :
    Function.Injective hom_SUp5_WUp5 ∧ Function.Injective hom_SUp5_SUp5Arrow ∧
    Function.Injective hom_SUp5Arrow_SUp5Arrow2 ∧ Function.Injective hom_WUp5_WUp5Arrow ∧
    Function.Injective hom_WUp5Arrow_WUp5Arrow2 ∧ Function.Injective hom_SUp5Arrow_WUp5Arrow ∧
    Function.Injective hom_SUp5Arrow2_WUp5Arrow2 ∧ Function.Injective hom_F5_SUp5Arrow ∧
    Function.Injective hom_Y_YArrow ∧ Function.Injective hom_YArrow_WUp5Arrow2 :=
  ⟨mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _,
   mkIdHom_inj _, fun _ _ h ↦ EquivLike.injective discreteZMod5EquivCase1_1b (mkIdHom_inj _ (by
     simpa only [hom_F5_SUp5Arrow, HyperfieldHom.comp_apply, HyperfieldHom.coe_ofUnitalKrasnerHom,
       KrasnerEquiv.coe_toUnitalKrasnerHom] using h)), mkIdHom_inj _, mkIdHom_inj _⟩
/-- Commutativity of all three internal squares of Diagram 3 (`L776`). -/
theorem diagram3_commutes :
    hom_W_WUp5.comp hom_S_W = hom_SUp5_WUp5.comp hom_S_SUp5 ∧
    hom_SUp5Arrow_WUp5Arrow.comp hom_SUp5_SUp5Arrow = hom_WUp5_WUp5Arrow.comp hom_SUp5_WUp5 ∧
    hom_SUp5Arrow2_WUp5Arrow2.comp hom_SUp5Arrow_SUp5Arrow2 =
      hom_WUp5Arrow_WUp5Arrow2.comp hom_SUp5Arrow_WUp5Arrow := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x
  · rw [HyperfieldHom.comp_apply, HyperfieldHom.comp_apply, hom_SUp5_WUp5, mkIdHom_apply]
    cases x <;> rfl
  · simp [hom_SUp5Arrow_WUp5Arrow, hom_SUp5_SUp5Arrow, hom_WUp5_WUp5Arrow, hom_SUp5_WUp5,
      mkIdHom_apply]
  · simp [hom_SUp5Arrow2_WUp5Arrow2, hom_SUp5Arrow_SUp5Arrow2, hom_WUp5Arrow_WUp5Arrow2,
      hom_SUp5Arrow_WUp5Arrow, mkIdHom_apply]

end Diagram3

/-! ### Section 4: Proposition `\ref{F5,2}` (`C₄ ∪ {0}`, `1 = -1`, L784–976) -/

section F5_2

/-- `1 ⊞ g` table for `HyperKUp5` (Case `2`, `𝕂^{↑5}`). -/
@[expose] def tKUp5 : C4Tab := mkC4Table [0, wz1] [wza2, wza3] [wza, wza3] [wza, wza2]
/-- `1 ⊞ g` table for `HyperF2Up25` (Case `9`, `(𝔽₂)^{↑^2 5}`). -/
@[expose] def tF2Up25 : C4Tab := mkC4Table [0, wza, wza2] [wz1, wza2, wza3] wzAll [wza, wza2, wza3]
/-- `1 ⊞ g` table for repaired Case `11` (`1 ⊞ 1 = {a², a³, 0}`, isomorphic to Case `9`). -/
@[expose] def tCase11Repaired : C4Tab :=
  mkC4Table [0, wza2, wza3] [wza, wza2, wza3] wzAll [wz1, wza, wza2]
/-- `1 ⊞ g` table for `HyperKUp25` (Case `13`, `𝕂^{↑^2 5}`). -/
@[expose] def tKUp25 : C4Tab :=
  mkC4Table [0, wz1, wza, wza2] [wz1, wza2, wza3] wzAll [wza, wza2, wza3]
/-- `1 ⊞ g` table for repaired Case `14` (`1 ⊞ 1 = {1, a², a³, 0}`, isomorphic to Case `13`). -/
@[expose] def tCase14Repaired : C4Tab :=
  mkC4Table [0, wz1, wza2, wza3] [wza, wza2, wza3] wzAll [wz1, wza, wza2]
/-- `1 ⊞ g` table for `HyperM` (Case `15a`, `𝕄`). -/
@[expose] def tM : C4Tab := mkC4Table [0, wza, wza2, wza3] [wz1, wza] [wz1, wza2] [wz1, wza3]
/-- `1 ⊞ g` table for `HyperF2Up25Arrow` (Case `15b`, `(𝔽₂)^{↑^2 5}_→`). -/
@[expose] def tF2Up25Arrow : C4Tab := mkC4Table [0, wza, wza2, wza3] wzAll wzAll wzAll
/-- `1 ⊞ g` table for `HyperMPlus` (Case `16a`, `𝕄₊`). -/
@[expose] def tMPlus : C4Tab := mkC4Table wzAll0 [wz1, wza] [wz1, wza2] [wz1, wza3]
/-- `1 ⊞ g` table for `HyperKUp25Arrow` (Case `16b`, `𝕂^{↑^2 5}_→`). -/
@[expose] def tKUp25Arrow : C4Tab := mkC4Table wzAll0 wzAll wzAll wzAll
/-- Table family of the `7` canonical isomorphism classes in `F5,2`. -/
@[expose] def f52Tables : Fin 7 → C4Tab
  | ⟨0, _⟩ => tKUp5 | ⟨1, _⟩ => tF2Up25 | ⟨2, _⟩ => tKUp25 | ⟨3, _⟩ => tM
  | ⟨4, _⟩ => tF2Up25Arrow | ⟨5, _⟩ => tMPlus | ⟨6, _⟩ => tKUp25Arrow

/-- Canonical `HyperKUp5` (`𝕂^{↑5}`, Case `2`). -/
abbrev HyperKUp5 : Type := WithZeroGroupHyper C4 1 (tableOnePlus tKUp5)
/-- Canonical `HyperF2Up25` (`(𝔽₂)^{↑^2 5}`, Case `9`). -/
abbrev HyperF2Up25 : Type := WithZeroGroupHyper C4 1 (tableOnePlus tF2Up25)
/-- Canonical `HyperKUp25` (`𝕂^{↑^2 5}`, Case `13`). -/
abbrev HyperKUp25 : Type := WithZeroGroupHyper C4 1 (tableOnePlus tKUp25)
/-- Canonical `HyperM` (`𝕄`, Case `15a`). -/
abbrev HyperM : Type := WithZeroGroupHyper C4 1 (tableOnePlus tM)
/-- Canonical `HyperF2Up25Arrow` (`(𝔽₂)^{↑^2 5}_→`, Case `15b`). -/
abbrev HyperF2Up25Arrow : Type := WithZeroGroupHyper C4 1 (tableOnePlus tF2Up25Arrow)
/-- Canonical `HyperMPlus` (`𝕄₊`, Case `16a`). -/
abbrev HyperMPlus : Type := WithZeroGroupHyper C4 1 (tableOnePlus tMPlus)
/-- Canonical `HyperKUp25Arrow` (`𝕂^{↑^2 5}_→`, Case `16b`). -/
abbrev HyperKUp25Arrow : Type := WithZeroGroupHyper C4 1 (tableOnePlus tKUp25Arrow)
/-- Indexed family of the `7` canonical `F5,2` hyperfield types. -/
abbrev f52Hyperfields (j : Fin 7) : Type := WithZeroGroupHyper C4 1 (tableOnePlus (f52Tables j))

/-- All `7` canonical `F5,2` tables satisfy `ValidOnePlus`. -/
theorem validOnePlus_f52Tables (j : Fin 7) : ValidOnePlus 1 (tableOnePlus (f52Tables j)) :=
  validOnePlus_of_validTableBool c4_xs mem_c4_xs 1 (f52Tables j) (by revert j; decide)
/-- `ValidOnePlus` for repaired Cases `11` and `14`. -/
theorem validOnePlus_f52_dups : ValidOnePlus 1 (tableOnePlus tCase11Repaired) ∧
    ValidOnePlus 1 (tableOnePlus tCase14Repaired) := by
  refine ⟨?_, ?_⟩ <;> exact validOnePlus_of_validTableBool c4_xs mem_c4_xs 1 _ (by decide)
/-- `KrasnerHyperfield` instance across `f52Hyperfields`. -/
instance instKrasnerHyperfieldF52 (j : Fin 7) : KrasnerHyperfield (f52Hyperfields j) :=
  WithZeroGroupHyper.krasnerHyperfield (one_mul 1) (validOnePlus_f52Tables j)
instance instHKUp5 : KrasnerHyperfield HyperKUp5 := instKrasnerHyperfieldF52 0
instance instHF2Up25 : KrasnerHyperfield HyperF2Up25 := instKrasnerHyperfieldF52 1
instance instHKUp25 : KrasnerHyperfield HyperKUp25 := instKrasnerHyperfieldF52 2
instance instHM : KrasnerHyperfield HyperM := instKrasnerHyperfieldF52 3
instance instHF2Up25Arrow : KrasnerHyperfield HyperF2Up25Arrow := instKrasnerHyperfieldF52 4
instance instHMPlus : KrasnerHyperfield HyperMPlus := instKrasnerHyperfieldF52 5
instance instHKUp25Arrow : KrasnerHyperfield HyperKUp25Arrow := instKrasnerHyperfieldF52 6

/-- Case `9` (`HyperF2Up25`) and repaired Case `11` are isomorphic via `x ↦ x⁻¹`. -/
noncomputable def hyperF2Up25EquivCase11 :
    KrasnerEquiv HyperF2Up25 (WithZeroGroupHyper C4 1 (tableOnePlus tCase11Repaired)) :=
  c4IsoOfBool 1 tF2Up25 tCase11Repaired (by decide)
/-- Case `13` (`HyperKUp25`) and repaired Case `14` are isomorphic via `x ↦ x⁻¹`. -/
noncomputable def hyperKUp25EquivCase14 :
    KrasnerEquiv HyperKUp25 (WithZeroGroupHyper C4 1 (tableOnePlus tCase14Repaired)) :=
  c4IsoOfBool 1 tKUp25 tCase14Repaired (by decide)
/-- `HyperKUp25Arrow` (`𝕂^{↑^2 5}_→`, Case `16b`) is isomorphic to `WeakHyperfieldWithInv C4 1`. -/
def hyperKUp25ArrowEquivWeak : KrasnerEquiv HyperKUp25Arrow (WeakHyperfieldWithInv C4 1) where
  toFun x := ⟨x.val⟩; invFun y := ⟨y.val⟩
  left_inv _ := rfl; right_inv _ := rfl; map_zero' := rfl; map_mul' _ _ := rfl
  image_hadd' x y := by
    have hb : (wzAll0).all (fun a ↦ (wzAll0).all fun b ↦ (wzAll0).all fun c ↦
        wzHaddBool tKUp25Arrow a b c == decide ((a = 0 ∧ c = b) ∨ (b = 0 ∧ c = a) ∨
          (a ≠ 0 ∧ b ≠ 0 ∧ b = a) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ b ≠ a ∧ c ≠ 0))) = true := by decide
    ext ⟨w⟩; simp only [Set.mem_image, WithZeroGroupHyper.mem_hadd_iff,
      ← wzHaddBool_eq_true_iff, WeakHyperfieldWithInv.mem_hadd_iff, ne_eq,
      WeakHyperfieldWithInv.ext_iff, WeakHyperfieldWithInv.val_zero,
      WeakHyperfieldWithInv.val_neg, WithZero.coe_one, one_mul]
    have hc := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb
      x.val (mem_wzAll0 _)) y.val (mem_wzAll0 _)) w (mem_wzAll0 _))
    exact ⟨fun ⟨_, hz, h⟩ ↦ decide_eq_true_eq.mp (hc ▸ h ▸ hz),
      fun hw ↦ ⟨⟨w⟩, hc.symm ▸ decide_eq_true_eq.mpr hw, rfl⟩⟩

/-- Invalid `F5,2` cases (`1`, `3`–`8`, `10`, `12`) fail `ValidOnePlus`. -/
theorem f52_invalid_cases :
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table false false false false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table false true false false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table false false true false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table false false false true true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table true true false false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table true false true false true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table true false false true true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table false true false true true)) ∧
    ¬ ValidOnePlus 1 (tableOnePlus (c4_e1_table true true false true true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact notValid 1 _ (by decide)

/-- Literal `1 ⊞ g` table of Case `11` at L853–867 (copy-pasted from Case `9`). -/
@[expose] def tCase11Literal : C4Tab := tF2Up25
/-- **Erratum (`F5,2` Case `11`, L853–867)**: literal `1 ⊞ 1 = {0, a, a²} ≠ {0, a², a³}`. -/
theorem erratum_F5_2_case11_L853 : tableOnePlus tCase11Literal 1 ≠ {0, wza2, wza3} := by
  intro h; have hm : wza ∈ tableOnePlus tCase11Literal 1 := by rw [mem_tableOnePlus]; decide
  rw [h] at hm; revert hm; decide
/-- Literal `5 × 5` hyperaddition table of Case `14` at L893–907, with `(a³, a) = {1, a, a³}`. -/
@[expose] def case14LiteralHadd (x y : WithZero C4) : Set (WithZero C4) :=
  if x = wza3 ∧ y = wza then {wz1, wza, wza3}
  else WithZeroGroupHyper.wzHadd (tableOnePlus tCase14Repaired) x y
/-- In Case `14`'s literal table (L905), `case14LiteralHadd a a³ ≠ case14LiteralHadd a³ a`. -/
theorem erratum_F5_2_case14_L905_not_comm :
    case14LiteralHadd wza wza3 ≠ case14LiteralHadd wza3 wza := fun h ↦ by
  have hm : wza2 ∈ case14LiteralHadd wza3 wza := h ▸ by
    rw [case14LiteralHadd, ite_eq_right_iff.mpr (by decide), ← wzHaddBool_eq_true_iff]; decide
  rw [case14LiteralHadd, ite_eq_left_iff.mpr (by decide)] at hm; revert hm; decide
/-- In Case `14`'s literal table (L905), left distributivity `a³ * (1 ⊞ a²) = a³ ⊞ a` fails. -/
theorem erratum_F5_2_case14_L905_not_mul_hadd :
    (wza3 * ·) '' case14LiteralHadd 1 wza2 ≠ case14LiteralHadd (wza3 * 1) (wza3 * wza2) :=
  fun h ↦ by
  have hm : wza2 ∈ (wza3 * ·) '' case14LiteralHadd 1 wza2 := ⟨wza3, by
    rw [case14LiteralHadd, ite_eq_right_iff.mpr (by decide), ← wzHaddBool_eq_true_iff]; decide,
    by decide⟩
  rw [h, mul_one, show wza3 * wza2 = wza by decide, case14LiteralHadd,
    ite_eq_left_iff.mpr (by decide)] at hm; revert hm; decide
/-- **Erratum (`F5,2` Case `14`, L905)**: no `KrasnerHyperfield` realizes the literal table. -/
theorem erratum_F5_2_case14_L905 : ¬ ∃ h : KrasnerHyperfield (WithZero C4),
    ∀ x y : WithZero C4, @HyperAdd.hadd _ h.toHyperAdd x y = case14LiteralHadd x y := by
  rintro ⟨h, hh⟩; apply erratum_F5_2_case14_L905_not_comm
  rw [← hh wza wza3, ← hh wza3 wza]; exact h.hadd_comm wza wza3

/-- All `7` canonical `F5,2` hyperfields are pairwise non-isomorphic. -/
theorem f52_pairwise_not_iso (j₁ j₂ : Fin 7) (hne : j₁ ≠ j₂) :
    IsEmpty (KrasnerEquiv (f52Hyperfields j₁) (f52Hyperfields j₂)) :=
  isEmpty_krasnerEquiv_of_autTableIsoBool_false c4_xs zmod4AutMaps mem_zmod4AutMaps
    (one_mul 1) (one_mul 1) (validOnePlus_f52Tables j₁) (validOnePlus_f52Tables j₂)
    (by revert j₁ j₂ hne; decide)
/-- Cross-block non-isomorphism: no `F5,1` hyperfield is isomorphic to any `F5,2` hyperfield. -/
theorem f51_f52_not_iso (i : Fin 9) (j : Fin 7) :
    IsEmpty (KrasnerEquiv (f51Hyperfields i) (f52Hyperfields j)) :=
  ⟨fun e ↦ wza2_neg_ne _ ((krasnerEquiv_one_eq_neg_one_iff e).mpr (wz1_neg _))⟩
/-- Exact count of valid `5`-bit tables for `C₄` with `-1 = 1` is `9` out of `32`. -/
theorem f52_valid_table_count : all5Bools.countP (fun b ↦
    validTableBool c4_xs 1 (c4_e1_table b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)) = 9 := by decide

private lemma e1_eq_bits {op : C4 → Set (WithZero C4)} (hv : ValidOnePlus 1 op) :
    ∃ b1 b2 b3 b4 b5 : Bool, op = tableOnePlus (c4_e1_table b1 b2 b3 b4 b5) := by
  classical
  let a := c4_a; let a2 := c4_a2; let a3 := c4_a3
  let b1 := decide (wz1 ∈ op 1); let b2 := decide (wza ∈ op 1); let b3 := decide (wza2 ∈ op 1)
  let b4 := decide (wza3 ∈ op 1); let b5 := decide (wza2 ∈ op c4_a)
  have h1a := (c4C hv a 1 a3 a3).trans (c4R hv a3 a3 1 a); have haa := c4R hv a a 1 a3
  have ha3 := c4C hv a3 a a a2; have h12 := (c4C hv a2 1 a2 a2).trans (c4R hv a2 a2 1 a2)
  have h3a := (c4C hv a a3 a3 a2).trans (c4R hv a3 a2 a a2)
  have ha2 := (c4R hv a2 a a a3).trans h3a; have h22 := (c4C hv a2 a2 a2 1).trans h12
  have h32 := (c4C hv a2 a3 a2 a).trans ha2; have h13 := (c4C hv a3 1 a a).trans haa
  have h23 := (c4C hv a3 a2 a a3).trans h3a; have h33 := (c4C hv a3 a3 a 1).trans h1a
  dsimp only [a, a2, a3] at *; simp only [WithZero.coe_one] at h1a h12 h13
  refine ⟨b1, b2, b3, b4, b5, ?_⟩; ext g z
  induction z using WithZero.recZeroCoe with
  | zero => rw [hv.zero_mem_iff g, mem_tableOnePlus]
            rcases c4_cases g with rfl | rfl | rfl | rfl <;> simp [c4_e1_table, mkC4Table, c4_ne]
  | coe y => rw [mem_tableOnePlus]; rcases c4_cases g with rfl | rfl | rfl | rfl <;>
      rcases c4_cases y with rfl | rfl | rfl | rfl <;> simp [b1, b2, b3, b4, b5, h1a, haa, h3a,
        h12, ha2, h22, h32, h13, ha3, h23, h33, c4_e1_table, mkC4Table, c4_ne, wz_ne]

/-- Every valid `WithZeroGroupHyper C4 1 op` is isomorphic to one of `f52Hyperfields`. -/
theorem f52_exhaust_withZero (op : C4 → Set (WithZero C4)) (hv : ValidOnePlus 1 op) :
    ∃ j : Fin 7, Nonempty (KrasnerEquiv (WithZeroGroupHyper C4 1 op) (f52Hyperfields j)) :=
  exhaustBits 1 c4_e1_table f52Tables (fun _ ↦ e1_eq_bits) (by decide) op hv
/-- Every `K` with `φ : Kˣ ≃* C4` and `1 = -1` is isomorphic to some `f52Hyperfields j`. -/
theorem f52_classification (K : Type*) [KrasnerHyperfield K] (φ : Kˣ ≃* C4)
    (heq : (1 : K) = -1) : ∃ j : Fin 7, Nonempty (KrasnerEquiv K (f52Hyperfields j)) := by
  have he1 : negOneImg K φ = 1 := (negOne_eq1_iff K φ).mpr heq
  obtain ⟨j, ⟨hj⟩⟩ := f52_exhaust_withZero _ (he1 ▸ validOnePlus_inducedOnePlus K φ)
  exact ⟨j, ⟨((equivWithZeroGroupHyper K φ).trans (castE he1 _).some).trans hj⟩⟩
/-- Exact cardinality `7` of isomorphism classes in `F5,2` on `Option C4`. -/
theorem f52_quotient_card : Nat.card (Quotient (Setoid.comap Subtype.val
    (krasnerEquivSetoid (Option C4)) : Setoid {s : KrasnerHyperfield (Option C4) //
      let _ := s; Nonempty ((Option C4)ˣ ≃* C4) ∧ (1 : Option C4) = -1})) = 7 := by
  refine quotient_subtype_card_eq_of_classification _ (m := 5) (by decide) f52Hyperfields
    (fun j ↦ by revert j; decide) (fun j e ↦ let _ := e.krasnerHyperfield;
      ⟨⟨(krasnerEquiv_to_unitsMulEquiv e.krasnerEquiv).symm.trans (c4Units _ _)⟩,
       (krasnerEquiv_one_eq_neg_one_iff e.krasnerEquiv).mp (wz1_neg _)⟩)
    f52_pairwise_not_iso (fun s ⟨⟨φ⟩, heq⟩ ↦ let _ := s; f52_classification (Option C4) φ heq)

end F5_2

/-! ### Section 5: Diagram 4 Order-5/Order-2 Arrows & Commuting Faces (L977–988) -/

section Diagram4

private def mkF2Hom (t : C4Tab) (h01 : wzHaddBool t 1 1 0 = true) :
    HyperfieldHom (DiscreteHyper (ZMod 2)) (WithZeroGroupHyper C4 1 (tableOnePlus t)) where
  toFun x := if x.val = 0 then 0 else 1
  map_zero' := rfl; map_one' := rfl
  map_mul' x y := by rcases zmod2_cases x.val with hx | hx <;>
    rcases zmod2_cases y.val with hy | hy <;> simp [hx, hy]
  image_hadd_subset' x y := by
    rw [DiscreteHyper.hadd_def, Set.image_singleton, Set.singleton_subset_iff,
      WithZeroGroupHyper.mem_hadd_iff]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases x.val with hx | hx <;> rcases zmod2_cases y.val with hy | hy <;>
      first | (simp [hx, hy]; done) | simpa [hx, hy, h2, ← wzHaddBool_eq_true_iff] using h01
private lemma mkF2Hom_inj (t : C4Tab) (h01 : wzHaddBool t 1 1 0 = true) :
    Function.Injective (mkF2Hom t h01) := fun ⟨x⟩ ⟨y⟩ h ↦ by
  have hv := congrArg WithZeroGroupHyper.val h
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> simp at hv ⊢

/-- `𝔽₂ → 𝕄`. -/
def hom_F2_M : HyperfieldHom (DiscreteHyper (ZMod 2)) HyperM := mkF2Hom tM (by decide)
/-- Evaluation of `hom_F2_M`. -/
@[simp] theorem hom_F2_M_apply (x) : hom_F2_M x = if x.val = 0 then 0 else 1 := by rfl
/-- `𝔽₂ → (𝔽₂)^{↑^2 5}`. -/
def hom_F2_F2Up25 : HyperfieldHom (DiscreteHyper (ZMod 2)) HyperF2Up25 :=
  mkF2Hom tF2Up25 (by decide)
/-- Evaluation of `hom_F2_F2Up25`. -/
@[simp] theorem hom_F2_F2Up25_apply (x) : hom_F2_F2Up25 x = if x.val = 0 then 0 else 1 := by rfl
/-- `𝕂 → W(C₂, 1)`. -/
def hom_K_K3 : HyperfieldHom KrasnerTwo (WeakHyperfieldWithInv C2 1) where
  toFun | .zero => 0 | .one => 1
  map_zero' := rfl; map_one' := rfl; map_mul' x y := by cases x <;> cases y <;> rfl
  image_hadd_subset' x y := by rintro _ ⟨u, hu, rfl⟩; cases x <;> cases y <;> cases u <;>
    simp only [HyperAdd.hadd, Set.mem_singleton_iff, Set.mem_insert_iff] at hu <;>
    first | contradiction | (rw [c2Hadd]; decide)
/-- Evaluation of `hom_K_K3`. -/
@[simp] theorem hom_K_K3_apply (x) : hom_K_K3 x = match x with | .zero => 0 | .one => 1 := by rfl
/-- `𝕂 → 𝕂^{↑5}`. -/
def hom_K_KUp5 : HyperfieldHom KrasnerTwo HyperKUp5 where
  toFun | .zero => 0 | .one => 1
  map_zero' := rfl; map_one' := rfl; map_mul' x y := by cases x <;> cases y <;> rfl
  image_hadd_subset' x y := by
    rintro _ ⟨u, hu, rfl⟩; rw [WithZeroGroupHyper.mem_hadd_iff, ← wzHaddBool_eq_true_iff]
    cases x <;> cases y <;> cases u <;> simp only [HyperAdd.hadd, Set.mem_singleton_iff,
      Set.mem_insert_iff] at hu <;> first | contradiction | decide
/-- Evaluation of `hom_K_KUp5`. -/
@[simp] theorem hom_K_KUp5_apply (x) :
    hom_K_KUp5 x = match x with | .zero => 0 | .one => 1 := by rfl
/-- `W(C₂, 1) → 𝕂^{↑^2 5}` via `c2_a ↦ c4_a2`. -/
def hom_K3_KUp25 : HyperfieldHom (WeakHyperfieldWithInv C2 1) HyperKUp25 :=
  mkC2Hom 1 1 tKUp25 (by decide)
/-- Evaluation of `hom_K3_KUp25`. -/
@[simp] theorem hom_K3_KUp25_apply (x) : hom_K3_KUp25 x = ⟨WithZero.map' c2ToC4 x.val⟩ := by rfl
/-- `W(C₂, 1) → 𝕂^{↑^2 5}_→` via `c2_a ↦ c4_a2`. -/
def hom_K3_KUp25Arrow : HyperfieldHom (WeakHyperfieldWithInv C2 1) HyperKUp25Arrow :=
  mkC2Hom 1 1 tKUp25Arrow (by decide)
/-- Evaluation of `hom_K3_KUp25Arrow`. -/
@[simp] theorem hom_K3_KUp25Arrow_apply (x : WeakHyperfieldWithInv C2 1) :
    hom_K3_KUp25Arrow x = ⟨WithZero.map' c2ToC4 x.val⟩ := by rfl
/-- `𝕄 → 𝕄₊`. -/
def hom_M_MPlus : HyperfieldHom HyperM HyperMPlus := mkIdHom (by decide)
/-- `𝕄 → (𝔽₂)^{↑^2 5}_→`. -/
def hom_M_F2Up25Arrow : HyperfieldHom HyperM HyperF2Up25Arrow := mkIdHom (by decide)
/-- `𝕄₊ → 𝕂^{↑^2 5}_→`. -/
def hom_MPlus_KUp25Arrow : HyperfieldHom HyperMPlus HyperKUp25Arrow := mkIdHom (by decide)
/-- `(𝔽₂)^{↑^2 5} → (𝔽₂)^{↑^2 5}_→`. -/
def hom_F2Up25_F2Up25Arrow : HyperfieldHom HyperF2Up25 HyperF2Up25Arrow := mkIdHom (by decide)
/-- Evaluation of `hom_F2Up25_F2Up25Arrow`. -/
@[simp] theorem hom_F2Up25_F2Up25Arrow_apply (x : HyperF2Up25) :
    hom_F2Up25_F2Up25Arrow x = ⟨x.val⟩ := mkIdHom_apply _ x
/-- `(𝔽₂)^{↑^2 5} → 𝕂^{↑^2 5}`. -/
def hom_F2Up25_KUp25 : HyperfieldHom HyperF2Up25 HyperKUp25 := mkIdHom (by decide)
/-- Evaluation of `hom_F2Up25_KUp25`. -/
@[simp] theorem hom_F2Up25_KUp25_apply (x) : hom_F2Up25_KUp25 x = ⟨x.val⟩ := mkIdHom_apply _ x
/-- `(𝔽₂)^{↑^2 5}_→ → 𝕂^{↑^2 5}_→`. -/
def hom_F2Up25Arrow_KUp25Arrow : HyperfieldHom HyperF2Up25Arrow HyperKUp25Arrow :=
  mkIdHom (by decide)
/-- Evaluation of `hom_F2Up25Arrow_KUp25Arrow`. -/
@[simp] theorem hom_F2Up25Arrow_KUp25Arrow_apply (x : HyperF2Up25Arrow) :
    hom_F2Up25Arrow_KUp25Arrow x = ⟨x.val⟩ := mkIdHom_apply _ x
/-- `𝕂^{↑^2 5} → 𝕂^{↑^2 5}_→`. -/
def hom_KUp25_KUp25Arrow : HyperfieldHom HyperKUp25 HyperKUp25Arrow := mkIdHom (by decide)
/-- Evaluation of `hom_KUp25_KUp25Arrow`. -/
@[simp] theorem hom_KUp25_KUp25Arrow_apply (x : HyperKUp25) :
    hom_KUp25_KUp25Arrow x = ⟨x.val⟩ := mkIdHom_apply _ x
/-- `𝕂^{↑5} → 𝕂^{↑^2 5}`. -/
def hom_KUp5_KUp25 : HyperfieldHom HyperKUp5 HyperKUp25 := mkIdHom (by decide)
/-- Evaluation of `hom_KUp5_KUp25`. -/
@[simp] theorem hom_KUp5_KUp25_apply (x) : hom_KUp5_KUp25 x = ⟨x.val⟩ := mkIdHom_apply _ x
/-- `𝕂^{↑5} → 𝕂^{↑^2 5}_→`. -/
def hom_KUp5_KUp25Arrow : HyperfieldHom HyperKUp5 HyperKUp25Arrow := mkIdHom (by decide)
/-- Evaluation of `hom_KUp5_KUp25Arrow`. -/
@[simp] theorem hom_KUp5_KUp25Arrow_apply (x : HyperKUp5) :
    hom_KUp5_KUp25Arrow x = ⟨x.val⟩ := mkIdHom_apply _ x

/-- Injectivity (`IsWeakExtension`) of the Diagram 4 arrows. -/
theorem diagram4_arrows_injective :
    Function.Injective hom_F2_M ∧ Function.Injective hom_F2_F2Up25 ∧ Function.Injective hom_K_K3 ∧
    Function.Injective hom_K_KUp5 ∧ Function.Injective hom_K3_KUp25 ∧
    Function.Injective hom_K3_KUp25Arrow ∧ Function.Injective hom_M_MPlus ∧
    Function.Injective hom_M_F2Up25Arrow ∧ Function.Injective hom_MPlus_KUp25Arrow ∧
    Function.Injective hom_F2Up25_F2Up25Arrow ∧ Function.Injective hom_F2Up25_KUp25 ∧
    Function.Injective hom_F2Up25Arrow_KUp25Arrow ∧ Function.Injective hom_KUp25_KUp25Arrow ∧
    Function.Injective hom_KUp5_KUp25 ∧ Function.Injective hom_KUp5_KUp25Arrow := by
  refine ⟨mkF2Hom_inj _ _, mkF2Hom_inj _ _, fun x y h ↦ ?_, fun x y h ↦ ?_, mkC2Hom_inj _,
    mkC2Hom_inj _, mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _,
    mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _, mkIdHom_inj _⟩ <;>
  (cases x <;> cases y <;> first | rfl | exact absurd (congrArg (·.val) h) (by decide))
/-- Commutativity of all internal order-`5`/order-`2` faces in Diagram 4 (`L980`). -/
theorem diagram4_commutes :
    hom_M_F2Up25Arrow.comp hom_F2_M = hom_F2Up25_F2Up25Arrow.comp hom_F2_F2Up25 ∧
    hom_MPlus_KUp25Arrow.comp hom_M_MPlus = hom_F2Up25Arrow_KUp25Arrow.comp hom_M_F2Up25Arrow ∧
    hom_F2Up25Arrow_KUp25Arrow.comp hom_F2Up25_F2Up25Arrow =
      hom_KUp25_KUp25Arrow.comp hom_F2Up25_KUp25 ∧
    hom_KUp25_KUp25Arrow.comp hom_K3_KUp25 = hom_K3_KUp25Arrow ∧
    hom_KUp25_KUp25Arrow.comp hom_KUp5_KUp25 = hom_KUp5_KUp25Arrow ∧
    hom_K3_KUp25.comp hom_K_K3 = hom_KUp5_KUp25.comp hom_K_KUp5 ∧
    hom_F2Up25_KUp25.comp hom_F2_F2Up25 = (hom_K3_KUp25.comp hom_K_K3).comp f2ToKrasnerTwo ∧
    hom_F2Up25_KUp25.comp hom_F2_F2Up25 =
      (hom_KUp5_KUp25.comp hom_K_KUp5).comp f2ToKrasnerTwo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext x
  · simp only [HyperfieldHom.comp_apply, hom_M_F2Up25Arrow, hom_F2Up25_F2Up25Arrow,
      mkIdHom_apply, hom_F2_M_apply, hom_F2_F2Up25_apply]; split_ifs <;> rfl
  · simp [hom_MPlus_KUp25Arrow, hom_F2Up25Arrow_KUp25Arrow, hom_M_MPlus, hom_M_F2Up25Arrow,
      mkIdHom_apply]
  · simp [hom_F2Up25Arrow_KUp25Arrow, hom_F2Up25_F2Up25Arrow, mkIdHom_apply]
  · simp
  · simp [hom_KUp5_KUp25Arrow, mkIdHom_apply]
  · cases x <;> simp
  all_goals (rcases zmod2_cases x.val with h | h <;> simp [h])

end Diagram4

end Papers.arxiv_2004_07241

end
