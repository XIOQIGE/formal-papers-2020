module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Examples on the sharpness of an
   inequality about multiplicities over hyperfields", arXiv:2010.09492 (v1),
   https://arxiv.org/abs/2010.09492, DOI: https://doi.org/10.13140/RG.2.2.22666.70089. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_09492.Defs

/-!
# Natural Hyperfield Homomorphisms, Polynomial Evaluation, and Root Factorization

This module develops the natural hyperfield homomorphisms from Section 1.1 and the evaluation,
polynomial hyperoperations, and root characterization from Section 1.2 of Ziqi Liu's preprint
*Examples on the sharpness of an inequality about multiplicities over hyperfields*
(`arXiv:2010.09492v1`):

1. **Natural hyperfield homomorphisms**: `realSignHom : ℝ → 𝕊` (Example 1.1.14) and
   `complexViroHom : ℂ → 𝕍` (Example 1.1.15).
2. **Finite-list hypersum calculus**: permutation invariance (`haddList_perm`), concatenation
   associativity (`haddList_append`), nonemptiness, leading-zero elimination, and bilateral
   distributivity of scalar multiplication over `haddList`.
3. **Polynomial evaluation and hyperoperations**: `HyperPoly.eval` (Definition 1.2.1), tropical
   evaluation example (Example 1.2.2), and polynomial hypermultiplication `HyperPoly.hmul` and
   hyperaddition `HyperPoly.hadd` (Proposition 1.2.3).
4. **Root equivalence**: `HyperPoly.zero_mem_eval_iff_exists_hmul` establishing `0 ∈ p(a)` if and
   only if `p ∈ (T - a) ⊞_mul q` for some `q ∈ Poly(F)` (Definition 1.2.5).

## Main declarations

- `Papers.arxiv_2010_09492.realSignHom`: natural sign homomorphism `ℝ → 𝕊`.
- `Papers.arxiv_2010_09492.complexViroHom`: natural modulus homomorphism `ℂ → 𝕍`.
- `Papers.arxiv_2010_09492.HyperPoly.eval`: polynomial evaluation over a Krasner hyperfield.
- `Papers.arxiv_2010_09492.HyperPoly.hmul`,
  `Papers.arxiv_2010_09492.HyperPoly.hadd`: polynomial hypermultiplication and hyperaddition.
- `Papers.arxiv_2010_09492.HyperPoly.zero_mem_eval_iff_exists_hmul`: root factorization theorem.

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`):
  - Section 1.1: `realSignHom` (Example 1.1.14), `complexViroHom` (Example 1.1.15).
  - Section 1.2: `HyperPoly.eval` (Definition 1.2.1), `HyperPoly.example_1_2_2` (Example 1.2.2),
    `HyperPoly.hmul` and `HyperPoly.hadd` (Proposition 1.2.3),
    `HyperPoly.zero_mem_eval_iff_exists_hmul` (Definition 1.2.5).
-/

@[expose] public section

namespace Papers.arxiv_2010_09492

/-! ### 1. Natural Hyperfield Homomorphisms (Examples 1.1.14 and 1.1.15) -/

/-- Underlying sign function `ℝ → 𝕊` sending `x < 0 ↦ -1`, `0 ↦ 0`, and `x > 0 ↦ 1`. -/
noncomputable def realSignFun (x : ℝ) : SignHyperfield :=
  if x < 0 then .negOne else if x = 0 then .zero else .one

/-- Evaluation of `realSignFun` on negative reals. -/
theorem realSignFun_of_neg {x : ℝ} (hx : x < 0) : realSignFun x = .negOne := by
  unfold realSignFun; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx hn)]

/-- Evaluation of `realSignFun` at zero. -/
theorem realSignFun_zero : realSignFun 0 = .zero := by
  unfold realSignFun
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `realSignFun` on positive reals. -/
theorem realSignFun_of_pos {x : ℝ} (hx : 0 < x) : realSignFun x = .one := by
  unfold realSignFun
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hx (not_lt_of_gt h)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hx.ne')]

/-- The natural sign hyperfield homomorphism `ℝ → 𝕊` sending `x < 0 ↦ -1`, `0 ↦ 0`, and
`x > 0 ↦ 1`. -/
noncomputable def realSignHom : HyperfieldHom (DiscreteHyper ℝ) SignHyperfield where
  toFun x := realSignFun x.val
  map_zero' := realSignFun_zero
  map_one' := realSignFun_of_pos zero_lt_one
  map_mul' x y := by
    change realSignFun (x.val * y.val) = realSignFun x.val * realSignFun y.val
    rcases lt_trichotomy x.val 0 with hx | hx | hx <;>
      rcases lt_trichotomy y.val 0 with hy | hy | hy
    · rw [realSignFun_of_neg hx, realSignFun_of_neg hy,
        realSignFun_of_pos (mul_pos_of_neg_of_neg hx hy)]
      rfl
    · rw [hy, MulZeroClass.mul_zero, realSignFun_zero]
      change (0 : SignHyperfield) = realSignFun x.val * 0
      rw [MulZeroClass.mul_zero]
    · rw [realSignFun_of_neg hx, realSignFun_of_pos hy,
        realSignFun_of_neg (mul_neg_of_neg_of_pos hx hy)]
      rfl
    · rw [hx, MulZeroClass.zero_mul, realSignFun_zero]
      change (0 : SignHyperfield) = 0 * realSignFun y.val
      rw [MulZeroClass.zero_mul]
    · rw [hx, MulZeroClass.zero_mul, realSignFun_zero]
      change (0 : SignHyperfield) = 0 * realSignFun y.val
      rw [MulZeroClass.zero_mul]
    · rw [hx, MulZeroClass.zero_mul, realSignFun_zero]
      change (0 : SignHyperfield) = 0 * realSignFun y.val
      rw [MulZeroClass.zero_mul]
    · rw [realSignFun_of_pos hx, realSignFun_of_neg hy,
        realSignFun_of_neg (mul_neg_of_pos_of_neg hx hy)]
      rfl
    · rw [hy, MulZeroClass.mul_zero, realSignFun_zero]
      change (0 : SignHyperfield) = realSignFun x.val * 0
      rw [MulZeroClass.mul_zero]
    · rw [realSignFun_of_pos hx, realSignFun_of_pos hy,
        realSignFun_of_pos (mul_pos hx hy)]
      rfl
  image_hadd_subset' x y := by
    rintro _ ⟨w, hw, rfl⟩
    rw [DiscreteHyper.hadd_def, Set.mem_singleton_iff] at hw
    subst hw
    change realSignFun (x.val + y.val) ∈
      HyperAdd.hadd (realSignFun x.val) (realSignFun y.val)
    rcases lt_trichotomy x.val 0 with hx | hx | hx <;>
      rcases lt_trichotomy y.val 0 with hy | hy | hy
    · rw [realSignFun_of_neg hx, realSignFun_of_neg hy,
        realSignFun_of_neg (add_neg hx hy)]
      exact Set.mem_singleton _
    · rw [hy, add_zero, realSignFun_zero]
      change realSignFun x.val ∈ HyperAdd.hadd (realSignFun x.val) (0 : SignHyperfield)
      rw [Polygroup.hadd_zero]; exact Set.mem_singleton _
    · rw [realSignFun_of_neg hx, realSignFun_of_pos hy]
      change realSignFun (x.val + y.val) ∈ HyperAdd.hadd (-1 : SignHyperfield) 1
      rw [SignHyperfield.hadd_negOne_one]
      cases realSignFun (x.val + y.val) <;> decide
    · rw [hx, zero_add, realSignFun_zero]
      change realSignFun y.val ∈ HyperAdd.hadd (0 : SignHyperfield) (realSignFun y.val)
      rw [Polygroup.zero_hadd]; exact Set.mem_singleton _
    · rw [hx, hy, add_zero, realSignFun_zero]
      change (0 : SignHyperfield) ∈ HyperAdd.hadd (0 : SignHyperfield) 0
      rw [Polygroup.zero_hadd]; exact Set.mem_singleton _
    · rw [hx, zero_add, realSignFun_zero]
      change realSignFun y.val ∈ HyperAdd.hadd (0 : SignHyperfield) (realSignFun y.val)
      rw [Polygroup.zero_hadd]; exact Set.mem_singleton _
    · rw [realSignFun_of_pos hx, realSignFun_of_neg hy]
      change realSignFun (x.val + y.val) ∈ HyperAdd.hadd (1 : SignHyperfield) (-1)
      rw [SignHyperfield.hadd_one_negOne]
      cases realSignFun (x.val + y.val) <;> decide
    · rw [hy, add_zero, realSignFun_zero]
      change realSignFun x.val ∈ HyperAdd.hadd (realSignFun x.val) (0 : SignHyperfield)
      rw [Polygroup.hadd_zero]; exact Set.mem_singleton _
    · rw [realSignFun_of_pos hx, realSignFun_of_pos hy,
        realSignFun_of_pos (add_pos hx hy)]
      exact Set.mem_singleton _

/-- Evaluation of `realSignHom` on negative reals. -/
@[simp] theorem realSignHom_of_neg {x : ℝ} (hx : x < 0) : realSignHom ⟨x⟩ = .negOne :=
  realSignFun_of_neg hx

/-- Evaluation of `realSignHom` at zero. -/
theorem realSignHom_zero : realSignHom ⟨(0 : ℝ)⟩ = .zero :=
  realSignFun_zero

/-- Evaluation of `realSignHom` on positive reals. -/
@[simp] theorem realSignHom_of_pos {x : ℝ} (hx : 0 < x) : realSignHom ⟨x⟩ = .one :=
  realSignFun_of_pos hx

/-- Characterization of the preimage of `1` under `realSignHom`. -/
@[simp] theorem realSignHom_eq_one_iff {x : DiscreteHyper ℝ} :
    realSignHom x = .one ↔ 0 < x.val := by
  rcases lt_trichotomy x.val 0 with hx | hx | hx
  · have h : realSignHom ⟨x.val⟩ = .negOne := realSignHom_of_neg hx
    rw [h]; exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd hx (not_lt_of_gt h')⟩
  · have h : realSignHom ⟨x.val⟩ = .zero := by rw [hx]; exact realSignHom_zero
    rw [h]; exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd hx h'.ne'⟩
  · have h : realSignHom ⟨x.val⟩ = .one := realSignHom_of_pos hx
    rw [h]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩

/-- Characterization of the preimage of `-1` under `realSignHom`. -/
@[simp] theorem realSignHom_eq_negOne_iff {x : DiscreteHyper ℝ} :
    realSignHom x = .negOne ↔ x.val < 0 := by
  rcases lt_trichotomy x.val 0 with hx | hx | hx
  · have h : realSignHom ⟨x.val⟩ = .negOne := realSignHom_of_neg hx
    rw [h]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
  · have h : realSignHom ⟨x.val⟩ = .zero := by rw [hx]; exact realSignHom_zero
    rw [h]; exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd hx (ne_of_lt h')⟩
  · have h : realSignHom ⟨x.val⟩ = .one := realSignHom_of_pos hx
    rw [h]; exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd hx (not_lt_of_gt h')⟩

/-- The natural modulus hyperfield homomorphism `ℂ → 𝕍` sending `z ↦ |z|`. -/
noncomputable def complexViroHom : HyperfieldHom (DiscreteHyper ℂ) ViroHyperfield where
  toFun z := ⟨‖z.val‖₊⟩
  map_zero' := ViroHyperfield.ext nnNorm_zero
  map_one' := ViroHyperfield.ext nnNorm_one
  map_mul' z w := ViroHyperfield.ext (nnNorm_mul z.val w.val)
  image_hadd_subset' z w := by
    rintro _ ⟨u, hu, rfl⟩
    rw [DiscreteHyper.hadd_def, Set.mem_singleton_iff] at hu
    subst hu
    rw [ViroHyperfield.mem_hadd_iff]
    change |(‖z.val‖₊ : ℝ) - (‖w.val‖₊ : ℝ)| ≤ (‖z.val + w.val‖₊ : ℝ) ∧
      (‖z.val + w.val‖₊ : ℝ) ≤ (‖z.val‖₊ : ℝ) + (‖w.val‖₊ : ℝ)
    simp only [coe_nnNorm]
    have hlow : |‖z.val‖ - ‖w.val‖| ≤ ‖z.val + w.val‖ := by
      simpa only [norm_neg, sub_neg_eq_add] using abs_norm_sub_norm_le z.val (-w.val)
    exact ⟨hlow, norm_add_le z.val w.val⟩

/-- Underlying nonnegative real value of `complexViroHom z`. -/
@[simp, grind =] theorem val_complexViroHom (z : DiscreteHyper ℂ) :
    (complexViroHom z).val = ‖z.val‖₊ := rfl

/-! ### 2. Finite-List Hypersum Helpers and Polynomial Evaluation (Definition 1.2.1) -/

section HaddListCalculus
variable {F : Type*}

/-- Permutation invariance of `haddList` in any canonical hypergroup. -/
theorem haddList_perm [AddCanonicalHypergroup F] {l₁ l₂ : List F} (h : l₁.Perm l₂) :
    haddList l₁ = haddList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap x y l =>
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons,
      Polygroup.haddList_cons, Polygroup.haddList_cons,
      ← haddSet_singleton_left, ← haddSet_singleton_left (x := x),
      ← haddSet_singleton_left (x := y), ← haddSet_singleton_left (x := x),
      ← AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc]
    congr 1
    rw [haddSet_singleton_singleton, haddSet_singleton_singleton, AddCanonicalHypergroup.hadd_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Associativity of `haddList` over list concatenation in a polygroup. -/
theorem haddList_append [Polygroup F] (l₁ l₂ : List F) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil =>
    rw [List.nil_append, haddList_nil, haddSet_singleton_left]
    ext z; simp [Polygroup.zero_hadd]
  | cons x xs ih =>
    rw [List.cons_append, Polygroup.haddList_cons, ih, Polygroup.haddList_cons,
      ← haddSet_singleton_left, ← haddSet_singleton_left (x := x),
      AddMartyHypergroup.haddSet_assoc]

/-- Nonemptiness of `haddList` in a polygroup. -/
theorem haddList_nonempty [Polygroup F] (l : List F) : (haddList l).Nonempty := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    rw [Polygroup.haddList_cons]
    obtain ⟨u, hu⟩ := ih
    obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x u
    exact ⟨z, mem_haddLeft_iff.mpr ⟨u, hu, hz⟩⟩

/-- Leading zeros do not change `haddList` in a polygroup. -/
@[simp] theorem haddList_cons_zero [Polygroup F] (l : List F) :
    haddList ((0 : F) :: l) = haddList l := by
  rw [Polygroup.haddList_cons, ← haddSet_singleton_left]
  ext z; simp [Polygroup.zero_hadd]

/-- A list of zeros has `haddList` equal to `{0}`. -/
@[simp] theorem haddList_replicate_zero [Polygroup F] (n : ℕ) :
    haddList (List.replicate n (0 : F)) = {0} := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, haddList_cons_zero, ih]

/-- Left multiplication distributes over `haddList` in a Krasner hyperring. -/
theorem image_mul_left_haddList [NonUnitalKrasnerHyperring F] (a : F) (l : List F) :
    (a * ·) '' haddList l = haddList (l.map (a * ·)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Polygroup.haddList_cons, List.map_cons, Polygroup.haddList_cons, ← ih]
    ext z; simp only [Set.mem_image, mem_haddLeft_iff]
    constructor
    · rintro ⟨w, ⟨u, hu, hwu⟩, rfl⟩
      refine ⟨a * u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← NonUnitalKrasnerHyperring.mul_hadd]
      exact ⟨w, hwu, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hzu⟩
      rw [← NonUnitalKrasnerHyperring.mul_hadd] at hzu
      rcases hzu with ⟨w, hwu, rfl⟩
      exact ⟨w, ⟨u, hu, hwu⟩, rfl⟩

/-- Right multiplication distributes over `haddList` in a Krasner hyperring. -/
theorem image_mul_right_haddList [NonUnitalKrasnerHyperring F] (l : List F) (a : F) :
    (· * a) '' haddList l = haddList (l.map (· * a)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Polygroup.haddList_cons, List.map_cons, Polygroup.haddList_cons, ← ih]
    ext z; simp only [Set.mem_image, mem_haddLeft_iff]
    constructor
    · rintro ⟨w, ⟨u, hu, hwu⟩, rfl⟩
      refine ⟨u * a, ⟨u, hu, rfl⟩, ?_⟩
      rw [← NonUnitalKrasnerHyperring.hadd_mul]
      exact ⟨w, hwu, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hzu⟩
      rw [← NonUnitalKrasnerHyperring.hadd_mul] at hzu
      rcases hzu with ⟨w, hwu, rfl⟩
      exact ⟨w, ⟨u, hu, hwu⟩, rfl⟩

end HaddListCalculus

namespace HyperPoly

/-- Evaluation `p(a) = c_n a^n ⊞ c_{n-1} a^{n-1} ⊞ ⋯ ⊞ c_1 a ⊞ c_0` of a polynomial over a
Krasner hyperfield. -/
def eval {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) (a : F) : Set F :=
  haddList ((List.range (p.deg + 1)).reverse.map (fun i ↦ p.coeff i * a ^ i))

/-- Definitional unfolding of `HyperPoly.eval`. -/
lemma eval_def {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) (a : F) :
    p.eval a = haddList ((List.range (p.deg + 1)).reverse.map (fun i ↦ p.coeff i * a ^ i)) := rfl

/-- Evaluation in ascending index order `c_0 ⊞ c_1 a ⊞ ⋯ ⊞ c_n a^n`. -/
theorem eval_eq_haddList_range {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) (a : F) :
    p.eval a = haddList ((List.range (p.deg + 1)).map (fun i ↦ p.coeff i * a ^ i)) := by
  rw [eval_def]
  exact haddList_perm ((List.reverse_perm _).map _)

/-- Evaluation of any hyperfield polynomial at `0` is `{c_0}`. -/
@[simp] theorem eval_zero {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) :
    p.eval 0 = {p.coeff 0} := by
  rw [eval_eq_haddList_range, List.range_succ_eq_map, List.map_cons, pow_zero, mul_one,
    Polygroup.haddList_cons]
  have hzero : (List.map (fun i ↦ p.coeff i * (0 : F) ^ i) (List.map (· + 1) (List.range p.deg))) =
      List.replicate p.deg 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [pow_succ, MulZeroClass.mul_zero]
  rw [hzero, haddList_replicate_zero, haddLeft_singleton, Polygroup.hadd_zero]

/-- Evaluation of `p(T) = 1 ⊙ T^3 ⊞ (-2)` over the tropical hyperfield `𝕋` across the three
regions `r < -1`, `r = -1`, and `r > -1`. -/
theorem example_1_2_2 :
    ∃ p : HyperPoly TropicalHyperfield,
      p.deg = 3 ∧
      p.coeff 3 = ValuativeHyperfield.ofCoe 1 ∧
      p.coeff 2 = 0 ∧
      p.coeff 1 = 0 ∧
      p.coeff 0 = ValuativeHyperfield.ofCoe (-2) ∧
      (∀ r : ℝ, r < -1 → p.eval (ValuativeHyperfield.ofCoe r) = {ValuativeHyperfield.ofCoe (-2)}) ∧
      p.eval (ValuativeHyperfield.ofCoe (-1)) = {z | z ≤ ValuativeHyperfield.ofCoe (-2)} ∧
      (∀ r : ℝ, -1 < r →
        p.eval (ValuativeHyperfield.ofCoe r) =
          {ValuativeHyperfield.ofCoe 1 * (ValuativeHyperfield.ofCoe r) ^ 3}) := by
  let c : Fin 4 → TropicalHyperfield := ![ValuativeHyperfield.ofCoe (-2), 0, 0,
    ValuativeHyperfield.ofCoe 1]
  have hc : c (Fin.last 3) ≠ 0 := ValuativeHyperfield.ofCoe_ne_zero 1
  let p := ofFn 3 c hc
  have hc0 : p.coeff 0 = ValuativeHyperfield.ofCoe (-2) := by
    dsimp [p]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  have hc1 : p.coeff 1 = 0 := by
    dsimp [p]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  have hc2 : p.coeff 2 = 0 := by
    dsimp [p]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  have hc3 : p.coeff 3 = ValuativeHyperfield.ofCoe 1 := by
    dsimp [p]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  have heval : ∀ a : TropicalHyperfield,
      p.eval a = HyperAdd.hadd (ValuativeHyperfield.ofCoe 1 * a ^ 3)
        (ValuativeHyperfield.ofCoe (-2)) := by
    intro a
    rw [eval_def]
    have hrange : (List.range 4).reverse = [3, 2, 1, 0] := rfl
    change haddList ((List.range 4).reverse.map (fun i ↦ p.coeff i * a ^ i)) = _
    rw [hrange]
    simp only [List.map_cons, List.map_nil, hc3, hc2, hc1, hc0,
      MulZeroClass.zero_mul, pow_zero, mul_one]
    have hperm : [ValuativeHyperfield.ofCoe 1 * a ^ 3, (0 : TropicalHyperfield), 0,
        ValuativeHyperfield.ofCoe (-2)].Perm
        [0, 0, ValuativeHyperfield.ofCoe 1 * a ^ 3, ValuativeHyperfield.ofCoe (-2)] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    rw [haddList_perm hperm, haddList_cons_zero, haddList_cons_zero,
      haddList_cons_cons, haddList_singleton, haddLeft_singleton]
  have hpow3 : ∀ r : ℝ, ValuativeHyperfield.ofCoe (1 : ℝ) * (ValuativeHyperfield.ofCoe r) ^ 3 =
      ValuativeHyperfield.ofCoe (1 + 3 * r) := by
    intro r
    rw [pow_succ, pow_succ, pow_one, ← ValuativeHyperfield.ofCoe_add,
      ← ValuativeHyperfield.ofCoe_add, ← ValuativeHyperfield.ofCoe_add]
    congr 1; ring
  refine ⟨p, rfl, hc3, hc2, hc1, hc0, ?_, ?_, ?_⟩
  · intro r hr
    rw [heval, hpow3]
    have hne : ValuativeHyperfield.ofCoe (1 + 3 * r) ≠ ValuativeHyperfield.ofCoe (-2) := by
      intro h; linarith [ValuativeHyperfield.ofCoe_inj.mp h]
    rw [ValuativeHyperfield.hadd_of_ne hne, max_eq_right]
    exact ValuativeHyperfield.ofCoe_le_ofCoe.mpr (by linarith)
  · rw [heval, hpow3]
    have heq : (1 : ℝ) + 3 * (-1) = -2 := by ring
    rw [heq, ValuativeHyperfield.hadd_self]
  · intro r hr
    rw [heval, hpow3]
    have hne : ValuativeHyperfield.ofCoe (1 + 3 * r) ≠ ValuativeHyperfield.ofCoe (-2) := by
      intro h; linarith [ValuativeHyperfield.ofCoe_inj.mp h]
    rw [ValuativeHyperfield.hadd_of_ne hne, max_eq_left]
    exact ValuativeHyperfield.ofCoe_le_ofCoe.mpr (by linarith)

/-! ### 3. Polynomial Hyperoperations (Proposition 1.2.3) -/

/-- Hypermultiplication `p ⊞_mul q` of polynomials over a Krasner hyperfield. -/
def hmul {F : Type*} [KrasnerHyperfield F] (p q : HyperPoly F) : Set (HyperPoly F) :=
  {r : HyperPoly F | r.deg = p.deg + q.deg ∧
    ∀ i : ℕ, r.coeff i ∈ haddList ((List.range (i + 1)).map (fun k ↦ p.coeff k * q.coeff (i - k)))}

/-- Membership characterization for `HyperPoly.hmul`. -/
@[simp] theorem mem_hmul_iff {F : Type*} [KrasnerHyperfield F] {p q r : HyperPoly F} :
    r ∈ p.hmul q ↔ r.deg = p.deg + q.deg ∧
      ∀ i : ℕ, r.coeff i ∈
        haddList ((List.range (i + 1)).map (fun k ↦ p.coeff k * q.coeff (i - k))) :=
  Iff.rfl

/-- Hyperaddition `p ⊞_add q` of polynomials over a Krasner hyperfield. -/
def hadd {F : Type*} [KrasnerHyperfield F] (p q : HyperPoly F) : Set (HyperPoly F) :=
  {r : HyperPoly F | r.deg = max p.deg q.deg ∧
    ∀ i ≤ max p.deg q.deg, r.coeff i ∈ HyperAdd.hadd (p.coeff i) (q.coeff i)}

/-- Piecewise coefficient characterization for `HyperPoly.hadd` when `q.deg ≤ p.deg`. -/
theorem mem_hadd_iff_of_ge {F : Type*} [KrasnerHyperfield F] {p q r : HyperPoly F}
    (hdeg : q.deg ≤ p.deg) :
    r ∈ p.hadd q ↔ r.deg = p.deg ∧
      (∀ i ≤ q.deg, r.coeff i ∈ HyperAdd.hadd (p.coeff i) (q.coeff i)) ∧
      (∀ i : ℕ, q.deg < i → i ≤ p.deg → r.coeff i = p.coeff i) := by
  simp only [hadd, Set.mem_ofPred_eq, max_eq_left hdeg]
  refine ⟨fun ⟨hd, hc⟩ ↦ ⟨hd, fun i hi ↦ hc i (hi.trans hdeg), fun i hgt hle ↦ ?_⟩,
    fun ⟨hd, hc1, hc2⟩ ↦ ⟨hd, fun i hi ↦ ?_⟩⟩
  · have hmem := hc i hle
    rwa [q.coeff_eq_zero_of_gt hgt, Polygroup.hadd_zero, Set.mem_singleton_iff] at hmem
  · by_cases hiq : i ≤ q.deg
    · exact hc1 i hiq
    · push Not at hiq
      rw [q.coeff_eq_zero_of_gt hiq, Polygroup.hadd_zero, Set.mem_singleton_iff]
      exact hc2 i hiq hi

/-- Coefficient characterization of `p ∈ (X_sub_C a).hmul q`. -/
theorem mem_hmul_X_sub_C_iff {F : Type*} [KrasnerHyperfield F] (a : F) (p q : HyperPoly F) :
    p ∈ (X_sub_C a).hmul q ↔ p.deg = q.deg + 1 ∧
      p.coeff 0 = -a * q.coeff 0 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ q.deg →
        p.coeff i ∈ HyperAdd.hadd (-a * q.coeff i) (q.coeff (i - 1))) ∧
      p.coeff (q.deg + 1) = q.coeff q.deg := by
  have hterm : ∀ i : ℕ,
      haddList ((List.range (i + 1)).map (fun k ↦ (X_sub_C a).coeff k * q.coeff (i - k))) =
        if i = 0 then {-a * q.coeff 0}
        else HyperAdd.hadd (-a * q.coeff i) (q.coeff (i - 1)) := by
    intro i
    cases i with
    | zero =>
      simp [List.range_one]
    | succ m =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      have hsplit : List.range (m + 2) = 0 :: 1 :: (List.range m).map (· + 2) := by
        rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hsplit, List.map_cons, List.map_cons]
      have h0 : (X_sub_C a).coeff 0 * q.coeff (m + 1 - 0) = -a * q.coeff (m + 1) := by simp
      have h1 : (X_sub_C a).coeff 1 * q.coeff (m + 1 - 1) = q.coeff m := by simp
      have hrest : List.map (fun k ↦ (X_sub_C a).coeff k * q.coeff (m + 1 - k))
          (List.map (· + 2) (List.range m)) = List.replicate m 0 := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          have hgt : 1 < j + 2 := by omega
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
            coeff_X_sub_C_of_gt a hgt, MulZeroClass.zero_mul]
      rw [h0, h1, hrest]
      have hperm : (-a * q.coeff (m + 1) :: q.coeff m :: List.replicate m (0 : F)).Perm
          (List.replicate m 0 ++ [-a * q.coeff (m + 1), q.coeff m]) := by
        simpa using (List.perm_append_comm (l₁ := [-a * q.coeff (m + 1), q.coeff m])
          (l₂ := List.replicate m (0 : F)))
      rw [haddList_perm hperm, haddList_append, haddList_replicate_zero,
        haddSet_singleton_left]
      ext z; simp [Polygroup.zero_hadd]
  simp only [mem_hmul_iff, deg_X_sub_C]
  constructor
  · rintro ⟨hdeg, hcoeff⟩
    have hdeg' : p.deg = q.deg + 1 := by omega
    refine ⟨hdeg', ?_, ?_, ?_⟩
    · have h0 := hcoeff 0
      rw [hterm 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Set.mem_singleton_iff] at h0
      exact h0
    · intro i hi1 hi2
      have hi := hcoeff i
      rw [hterm i, ite_eq_right_iff.mpr (fun h ↦ by omega)] at hi
      exact hi
    · have htop := hcoeff (q.deg + 1)
      rw [hterm (q.deg + 1), ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)),
        q.coeff_eq_zero_of_gt (Nat.lt_succ_self q.deg), MulZeroClass.mul_zero,
        Polygroup.zero_hadd, Nat.add_sub_cancel, Set.mem_singleton_iff] at htop
      exact htop
  · rintro ⟨hdeg, h0, hmid, htop⟩
    refine ⟨by omega, fun i ↦ ?_⟩
    rw [hterm i]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Set.mem_singleton_iff]
      exact h0
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
      rcases lt_trichotomy i (q.deg + 1) with hilt | rfl | higt
      · exact hmid i (Nat.pos_of_ne_zero hi0) (by omega)
      · rw [q.coeff_eq_zero_of_gt (Nat.lt_succ_self q.deg), MulZeroClass.mul_zero,
          Polygroup.zero_hadd, Nat.add_sub_cancel, Set.mem_singleton_iff]
        exact htop
      · rw [p.coeff_eq_zero_of_gt (by omega), q.coeff_eq_zero_of_gt (by omega),
          q.coeff_eq_zero_of_gt (by omega), MulZeroClass.mul_zero, Polygroup.zero_hadd]
        exact Set.mem_singleton 0

/-! ### 4. Equivalence of Root Conditions (Definition 1.2.5) -/

private theorem haddList_range_succ_eq_cons_append {F : Type*} [KrasnerHyperfield F]
    (f : ℕ → F) (n : ℕ) :
    haddList ((List.range (n + 1)).map f) =
      haddSet {f 0} (haddList ((List.range n).map (fun k ↦ f (k + 1)))) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Polygroup.haddList_cons,
    ← haddSet_singleton_left]
  rfl

private theorem haddList_range_snoc {F : Type*} [KrasnerHyperfield F] (f : ℕ → F) (n : ℕ) :
    haddList ((List.range (n + 1)).map f) =
      haddSet (haddList ((List.range n).map f)) {f n} := by
  rw [List.range_succ, List.map_append, List.map_singleton, haddList_append, haddList_singleton]

/-- Equivalence of the evaluation and factorization root conditions: `0 ∈ p(a)` if and only if
`p ∈ (T - a) ⊞_mul q` for some `q ∈ Poly(F)`. -/
theorem zero_mem_eval_iff_exists_hmul {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) (a : F) :
    (0 : F) ∈ p.eval a ↔ ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q := by
  constructor
  · intro heval
    cases hdeg : p.deg with
    | zero =>
      rw [eval_def, hdeg] at heval
      simp only [Nat.zero_add, List.range_one, List.reverse_singleton, List.map_singleton,
        pow_zero, mul_one, haddList_singleton, Set.mem_singleton_iff] at heval
      exact absurd heval.symm (hdeg ▸ p.leading_ne_zero)
    | succ n =>
      by_cases ha : a = 0
      · subst ha
        rw [eval_zero, Set.mem_singleton_iff] at heval
        let d : Fin (n + 1) → F := fun j ↦ p.coeff (j.1 + 1)
        have hd : d (Fin.last n) ≠ 0 := by
          dsimp [d]; rw [← hdeg]; exact p.leading_ne_zero
        refine ⟨ofFn n d hd, (mem_hmul_X_sub_C_iff 0 p (ofFn n d hd)).mpr ?_⟩
        refine ⟨by simp [hdeg], ?_, ?_, ?_⟩
        · simp [heval.symm, MulZeroClass.zero_mul]
        · intro i hi1 hi2
          rw [deg_ofFn] at hi2
          rw [coeff_ofFn_of_le n d hd (by omega), coeff_ofFn_of_le n d hd (by omega)]
          dsimp [d]
          rw [Nat.sub_add_cancel hi1, _root_.neg_zero, MulZeroClass.zero_mul, Polygroup.zero_hadd]
          exact Set.mem_singleton _
        · rw [deg_ofFn, coeff_ofFn_of_le n d hd le_rfl]
      · rw [eval_eq_haddList_range, hdeg, haddList_range_succ_eq_cons_append] at heval
        simp only [pow_zero, mul_one, mem_haddSet_iff, Set.mem_singleton_iff] at heval
        rcases heval with ⟨_, rfl, s, hs, h0s⟩
        have hs_eq : s = -p.coeff 0 := Polygroup.zero_mem_hadd_iff.mp h0s
        have hex : ∀ k : ℕ, k ≤ n →
            ∃ d : ℕ → F,
              d k * a ^ (k + 1) ∈
                haddList ((List.range (n + 1 - k)).map
                  (fun j ↦ p.coeff (j + k + 1) * a ^ (j + k + 1))) ∧
              (∀ i : ℕ, 1 ≤ i → i ≤ k →
                p.coeff i ∈ HyperAdd.hadd (-a * d i) (d (i - 1))) ∧
              d 0 = -p.coeff 0 * a⁻¹ := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨fun _ ↦ -p.coeff 0 * a⁻¹, ?_, fun i hi1 hi2 ↦ by omega, rfl⟩
            simp only [zero_add, pow_one, Nat.sub_zero]
            have hmul : (-p.coeff 0 * a⁻¹) * a = s := by
              rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, hs_eq]
            rw [hmul]
            convert hs using 2
          | succ k ih =>
            obtain ⟨d, hd_mem, hd_mid, hd0⟩ := ih (Nat.le_of_succ_le hk)
            have hnk : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
            rw [hnk, haddList_range_succ_eq_cons_append] at hd_mem
            simp only [zero_add, mem_haddSet_iff, Set.mem_singleton_iff] at hd_mem
            rcases hd_mem with ⟨_, rfl, t, ht, hdt⟩
            let d' : ℕ → F := fun j ↦ if j = k + 1 then t * (a ^ (k + 2))⁻¹ else d j
            have ha_pow : a ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ha
            have ha_pow2 : a ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) ha
            refine ⟨d', ?_, ?_, ?_⟩
            · dsimp [d']
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_assoc,
                inv_mul_cancel₀ ha_pow2, mul_one]
              convert ht using 2
              apply List.map_congr_left
              intro j _
              have hexp : j + (k + 1) + 1 = j + 1 + k + 1 := by omega
              simp only [hexp]
            · intro i hi1 hi2
              rcases eq_or_lt_of_le hi2 with rfl | hilt
              · dsimp [d']
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
                have hmul_eq : (t * (a ^ (k + 2))⁻¹) * a ^ (k + 2) = t := by
                  rw [mul_assoc, inv_mul_cancel₀ ha_pow2, mul_one]
                have hdt' : d k * a ^ (k + 1) ∈
                    HyperAdd.hadd (p.coeff (k + 1) * a ^ (k + 1))
                      (a * (t * (a ^ (k + 2))⁻¹) * a ^ (k + 1)) := by
                  have hpow_eq : a * (t * (a ^ (k + 2))⁻¹) * a ^ (k + 1) =
                      (t * (a ^ (k + 2))⁻¹) * a ^ (k + 2) := by
                    calc a * (t * (a ^ (k + 2))⁻¹) * a ^ (k + 1)
                        = t * (a ^ (k + 2))⁻¹ * (a ^ (k + 1) * a) := by
                          rw [mul_comm a (t * _), mul_assoc, mul_comm a (a ^ (k + 1))]
                      _ = t * (a ^ (k + 2))⁻¹ * a ^ (k + 2) := by rw [← pow_succ]
                  rwa [hpow_eq, hmul_eq]
                have hdiv : d k ∈
                    HyperAdd.hadd (p.coeff (k + 1)) (a * (t * (a ^ (k + 2))⁻¹)) := by
                  have himg : d k * a ^ (k + 1) ∈ (· * a ^ (k + 1)) ''
                      HyperAdd.hadd (p.coeff (k + 1)) (a * (t * (a ^ (k + 2))⁻¹)) := by
                    rw [NonUnitalKrasnerHyperring.hadd_mul]
                    exact hdt'
                  rcases himg with ⟨w, hw, hw_eq⟩
                  have hweq : w = d k := mul_right_cancel₀ ha_pow hw_eq
                  rwa [hweq] at hw
                have hrev := (Polygroup.mem_hadd_rev hdiv).1
                rwa [AddCanonicalHypergroup.hadd_comm, ← NonUnitalKrasnerHyperring.neg_mul] at hrev
              · dsimp [d']
                rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
                exact hd_mid i hi1 (by omega)
            · dsimp [d']
              exact hd0
        obtain ⟨d, hd_top, hd_mid, hd0⟩ := hex n le_rfl
        have hn1 : n + 1 - n = 1 := by omega
        rw [hn1, List.range_one, List.map_singleton, zero_add, haddList_singleton,
          Set.mem_singleton_iff] at hd_top
        have hdn : d n = p.coeff (n + 1) :=
          mul_right_cancel₀ (pow_ne_zero (n + 1) ha) hd_top
        let c : Fin (n + 1) → F := fun j ↦ d j.1
        have hc : c (Fin.last n) ≠ 0 := by
          dsimp [c]; rw [hdn, ← hdeg]; exact p.leading_ne_zero
        refine ⟨ofFn n c hc, (mem_hmul_X_sub_C_iff a p (ofFn n c hc)).mpr ?_⟩
        refine ⟨by simp [hdeg], ?_, ?_, ?_⟩
        · rw [coeff_ofFn_of_le n c hc (Nat.zero_le n)]
          dsimp [c]
          rw [hd0, NonUnitalKrasnerHyperring.neg_mul, NonUnitalKrasnerHyperring.neg_mul,
            NonUnitalKrasnerHyperring.mul_neg, neg_neg, mul_comm a, mul_assoc,
            inv_mul_cancel₀ ha, mul_one]
        · intro i hi1 hi2
          rw [deg_ofFn] at hi2
          rw [coeff_ofFn_of_le n c hc hi2, coeff_ofFn_of_le n c hc (by omega)]
          exact hd_mid i hi1 hi2
        · rw [deg_ofFn, coeff_ofFn_of_le n c hc le_rfl]
          dsimp [c]; rw [hdn]
  · rintro ⟨q, hq⟩
    rcases (mem_hmul_X_sub_C_iff a p q).mp hq with ⟨hdeg, h0, hmid, htop⟩
    have hstep : ∀ k : ℕ, k ≤ q.deg →
        q.coeff (q.deg - k) * a ^ (q.deg - k) ∈
          haddList ((List.range (k + 1)).map
            (fun j ↦ p.coeff (q.deg + 1 - j) * a ^ (q.deg - j))) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.sub_zero, zero_add, List.range_one, List.map_singleton, htop]
        exact Set.mem_singleton _
      | succ k ih =>
        have hk' : k ≤ q.deg := Nat.le_of_succ_le hk
        have hmid_k := hmid (q.deg - k) (by omega) (Nat.sub_le q.deg k)
        have hsub : q.deg - k - 1 = q.deg - (k + 1) := by omega
        rw [hsub] at hmid_k
        have hrev : q.coeff (q.deg - (k + 1)) ∈
            HyperAdd.hadd (p.coeff (q.deg - k)) (a * q.coeff (q.deg - k)) := by
          have hr := (Polygroup.mem_hadd_rev hmid_k).2
          rwa [AddCanonicalHypergroup.hadd_comm, NonUnitalKrasnerHyperring.neg_mul,
            neg_neg] at hr
        have hmul_mem : q.coeff (q.deg - (k + 1)) * a ^ (q.deg - (k + 1)) ∈
            (· * a ^ (q.deg - (k + 1))) ''
              HyperAdd.hadd (p.coeff (q.deg - k)) (a * q.coeff (q.deg - k)) :=
          ⟨q.coeff (q.deg - (k + 1)), hrev, rfl⟩
        rw [NonUnitalKrasnerHyperring.hadd_mul] at hmul_mem
        have hpow_eq : (a * q.coeff (q.deg - k)) * a ^ (q.deg - (k + 1)) =
            q.coeff (q.deg - k) * a ^ (q.deg - k) := by
          have hexp : q.deg - k = (q.deg - (k + 1)) + 1 := by omega
          calc a * q.coeff (q.deg - k) * a ^ (q.deg - (k + 1))
              = q.coeff (q.deg - k) * (a ^ (q.deg - (k + 1)) * a) := by
                rw [mul_comm a (q.coeff _), mul_assoc, mul_comm a (a ^ _)]
            _ = q.coeff (q.deg - k) * a ^ (q.deg - (k + 1) + 1) := by rw [← pow_succ]
            _ = q.coeff (q.deg - k) * a ^ (q.deg - k) := by rw [← hexp]
        rw [hpow_eq, AddCanonicalHypergroup.hadd_comm] at hmul_mem
        rw [haddList_range_snoc, haddSet_singleton_right]
        refine mem_haddRight_iff.mpr ⟨q.coeff (q.deg - k) * a ^ (q.deg - k), ih hk', ?_⟩
        have hidx : q.deg + 1 - (k + 1) = q.deg - k := by omega
        rw [hidx]
        exact hmul_mem
    have hq_all := hstep q.deg le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at hq_all
    have hmul_a : q.coeff 0 * a ∈
        haddList ((List.range (q.deg + 1)).map
          (fun j ↦ p.coeff (q.deg + 1 - j) * a ^ (q.deg + 1 - j))) := by
      have hm : q.coeff 0 * a ∈ (· * a) ''
          haddList ((List.range (q.deg + 1)).map
            (fun j ↦ p.coeff (q.deg + 1 - j) * a ^ (q.deg - j))) :=
        ⟨q.coeff 0, hq_all, rfl⟩
      rw [image_mul_right_haddList, List.map_map] at hm
      convert hm using 2
      apply List.map_congr_left
      intro j hj
      have hj_le : j ≤ q.deg := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      have hexp : q.deg + 1 - j = (q.deg - j) + 1 := by omega
      dsimp [Function.comp]
      rw [mul_assoc, ← pow_succ, ← hexp]
    have h0_mem : (0 : F) ∈ HyperAdd.hadd (p.coeff 0) (q.coeff 0 * a) := by
      rw [h0, NonUnitalKrasnerHyperring.neg_mul, mul_comm a (q.coeff 0)]
      exact Polygroup.zero_mem_neg_hadd (q.coeff 0 * a)
    have hrev_eq :
        ((List.range (q.deg + 1)).map
          (fun j ↦ p.coeff (q.deg + 1 - j) * a ^ (q.deg + 1 - j))).reverse =
        (List.range (q.deg + 1)).map (fun k ↦ p.coeff (k + 1) * a ^ (k + 1)) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_reverse, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range]
        have hk_le : k ≤ q.deg := by simp at hk2; omega
        have hidx : q.deg + 1 - (q.deg + 1 - 1 - k) = k + 1 := by omega
        rw [hidx]
    have hmul_a' : q.coeff 0 * a ∈
        haddList ((List.range (q.deg + 1)).map (fun k ↦ p.coeff (k + 1) * a ^ (k + 1))) := by
      rw [← hrev_eq, haddList_perm (List.reverse_perm _)]
      exact hmul_a
    rw [eval_eq_haddList_range, hdeg, haddList_range_succ_eq_cons_append]
    simp only [pow_zero, mul_one, mem_haddSet_iff, Set.mem_singleton_iff]
    exact ⟨p.coeff 0, rfl, q.coeff 0 * a, hmul_a', h0_mem⟩

end HyperPoly
end Papers.arxiv_2010_09492
