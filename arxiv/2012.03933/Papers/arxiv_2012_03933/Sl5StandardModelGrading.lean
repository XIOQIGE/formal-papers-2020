module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovGrading
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2012_03933.LieAlgebras
public import Papers.arxiv_2012_03933.LieThreeGradings
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.RootSystem.Base
import Papers.arxiv_2012_03933.HighestRootMarks
import Papers.arxiv_2012_03933.ThreeGradings
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

/-!
# The `sl₅` 3-Grading and Standard Model Reduction `sl₅(0) ≃ₗ⁅ℂ⁆ ℂ × sl₂ × sl₃`

Formalizes the `A₄ → A₁ × A₂` Standard Model Lie algebra `3`-grading reduction from Section 5–6
of Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model Particles*
(`arXiv:2012.03933`):

* Canonical `A₄` Levi and derived subalgebras (`a4Levi`, `a4Derived`) at Bourbaki node `2`;
* Explicit `2 + 3` block `3`-grading `sl5Grade` on `sl (Fin 5) ℂ` (`sl5Grade_isInternal`,
  `sl5ZeroSubalgebra`, `map_gradeSubmodule_A4_eq_sl5Grade`,
  `map_leviSubalgebra_A4_eq_sl5ZeroSubalgebra`);
* Explicit complex Lie algebra isomorphisms `sl5ZeroSubalgebra_equiv_sm`,
  `sl5_threeGrading_zero_equiv_sm : a4Levi ≃ₗ⁅ℂ⁆ ℂ × sl (Fin 2) ℂ × sl (Fin 3) ℂ`, and
  `sl5_threeGrading_derived_equiv_sl2_prod_sl3 : a4Derived ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ × sl (Fin 3) ℂ`;
* Dimension verification `sl5_threeGrading_dims` (`24 = 6 + 12 + 6`, `12 = 1 + 11`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open LieAlgebra

/-- Canonical degree-`0` Levi subalgebra of `A₄` at Bourbaki node `2`. -/
noncomputable abbrev a4Levi :
    LieSubalgebra ℂ (simpleLieAlgebra (.A 4) (TauCeti.DynkinType.valid_A.mpr (by decide))) :=
  TauCeti.PopovProof.leviSubalgebra (.A 4) (TauCeti.DynkinType.valid_A.mpr (by decide))
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ ℂ

/-- Derived subalgebra `[a4Levi, a4Levi]`. -/
noncomputable abbrev a4Derived : Type := LieAlgebra.derivedSeries ℂ a4Levi 1

section Sl5StandardModel

open LieAlgebra.SpecialLinear

/-- Grade weight on `Fin 5` cutting out the `2 + 3` block partition (`{0, 1}` vs `{2, 3, 4}`). -/
def sl5Wt (p : Fin 5) : ℤ := if p.1 < 2 then 1 else 0

/-- The `a`-th graded piece `sl₅(a)` on `sl (Fin 5) ℂ`. -/
def sl5Grade (a : ℤ) : Submodule ℂ (sl (Fin 5) ℂ) where
  carrier := {X | ∀ p q : Fin 5, sl5Wt p - sl5Wt q ≠ a → X.val p q = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy p q hpq := by simp [hx p q hpq, hy p q hpq]
  smul_mem' c x hx p q hpq := by simp [hx p q hpq]

theorem sl5Grade_def (a : ℤ) :
    sl5Grade a =
      { carrier := {X : sl (Fin 5) ℂ | ∀ p q : Fin 5, sl5Wt p - sl5Wt q ≠ a → X.val p q = 0}
        zero_mem' := fun _ _ _ ↦ rfl
        add_mem' := fun hx hy p q hpq ↦ by simp [hx p q hpq, hy p q hpq]
        smul_mem' := fun c x hx p q hpq ↦ by simp [hx p q hpq] } := (rfl)

@[simp] theorem mem_sl5Grade_iff (a : ℤ) (X : sl (Fin 5) ℂ) :
    X ∈ sl5Grade a ↔ ∀ p q : Fin 5, sl5Wt p - sl5Wt q ≠ a → X.val p q = 0 := Iff.rfl

theorem sl5Grade_eq_bot {a : ℤ} (ha : a ∉ ({-1, 0, 1} : Set ℤ)) : sl5Grade a = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
  apply Subtype.ext; ext p q; refine hX p q fun heq ↦ ha ?_
  have hp : sl5Wt p = 1 ∨ sl5Wt p = 0 := by unfold sl5Wt; split_ifs <;> simp
  have hq : sl5Wt q = 1 ∨ sl5Wt q = 0 := by unfold sl5Wt; split_ifs <;> simp
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [← heq, hp, hq]

theorem lie_sl5Grade_mem {a b : ℤ} {X Y : sl (Fin 5) ℂ}
    (hX : X ∈ sl5Grade a) (hY : Y ∈ sl5Grade b) : ⁅X, Y⁆ ∈ sl5Grade (a + b) := by
  intro p q hpq
  rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have h1 : sl5Wt p - sl5Wt r ≠ a ∨ sl5Wt r - sl5Wt q ≠ b := by by_contra! h; exact hpq (by omega)
  have h2 : sl5Wt p - sl5Wt r ≠ b ∨ sl5Wt r - sl5Wt q ≠ a := by by_contra! h; exact hpq (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [hX p r, hY p r, hX r q, hY r q, h1, h2]

/-- The degree-`0` Lie subalgebra `sl₅(0) ≤ sl (Fin 5) ℂ`. -/
def sl5ZeroSubalgebra : LieSubalgebra ℂ (sl (Fin 5) ℂ) where
  __ := sl5Grade 0
  lie_mem' hX hY := by
    change ⁅_, _⁆ ∈ sl5Grade 0; simpa only [add_zero] using lie_sl5Grade_mem hX hY

@[simp] theorem mem_sl5ZeroSubalgebra_iff (X : sl (Fin 5) ℂ) :
    X ∈ sl5ZeroSubalgebra ↔ ∀ p q : Fin 5, sl5Wt p - sl5Wt q ≠ 0 → X.val p q = 0 := Iff.rfl

private noncomputable def sl5ZMat : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal ![(3 / 5 : ℂ), 3 / 5, -(2 / 5), -(2 / 5), -(2 / 5)]

private lemma sl5ZMat_trace : Matrix.trace sl5ZMat = 0 := by
  simp only [sl5ZMat, Matrix.trace_diagonal, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private noncomputable def sl5Z : sl (Fin 5) ℂ := ⟨sl5ZMat, sl5ZMat_trace⟩

private lemma sl5Z_bracket_apply (X : sl (Fin 5) ℂ) (p q : Fin 5) :
    ⁅sl5Z, X⁆.val p q = ((sl5Wt p - sl5Wt q : ℤ) : ℂ) * X.val p q := by
  rw [sl_bracket, Matrix.sub_apply]
  change (sl5ZMat * X.val) p q - (X.val * sl5ZMat) p q = _
  rw [sl5ZMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases p <;> fin_cases q <;> simp [sl5Wt] <;> ring

private lemma mem_sl5Grade_iff_bracket_sl5Z (a : ℤ) (X : sl (Fin 5) ℂ) :
    X ∈ sl5Grade a ↔ ⁅sl5Z, X⁆ = (a : ℂ) • X := by
  constructor
  · intro hX; apply Subtype.ext; ext p q
    rw [sl5Z_bracket_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    by_cases hpq : sl5Wt p - sl5Wt q = a
    · rw [hpq]
    · rw [hX p q hpq, mul_zero, mul_zero]
  · intro hbr p q hpq
    have hv := congrArg (fun M : sl (Fin 5) ℂ ↦ M.val p q) hbr
    rw [sl5Z_bracket_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hv
    have hsub : (((sl5Wt p - sl5Wt q : ℤ) : ℂ) - (a : ℂ)) * X.val p q = 0 := by
      linear_combination hv
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hpq))

private lemma lieEquiv_A4_sl5_leviCentralElement (hn : 1 ≤ 4) :
    lieEquiv_A_sl 4 hn
        (leviCentralElement (.A 4) (TauCeti.DynkinType.valid_A.mpr hn)
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩) =
      sl5Z := by
  let htA4 : (TauCeti.DynkinType.A 4).Valid := TauCeti.DynkinType.valid_A.mpr hn
  let b := (TauCeti.DynkinType.A 4).rationalBase htA4
  let PR := (TauCeti.DynkinType.A 4).rationalRootSystem htA4
  let kA4 : Fin (TauCeti.DynkinType.A 4).rank := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  let q := fundamentalCoweight b ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4 kA4)
  let q0 : Fin (TauCeti.DynkinType.A 4).rank → ℚ := fun x ↦
    (![(3 / 5 : ℚ), 6 / 5, 4 / 5, 2 / 5] : Fin 4 → ℚ) (finCongr (TauCeti.DynkinType.rank_A 4) x)
  have hq : q = q0 := by
    apply PR.toLinearMap.flip.toPerfPair.injective
    apply b.toWeightBasis.ext; intro s
    obtain ⟨i, rfl⟩ := ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4).surjective s
    rw [b.toWeightBasis_apply, TauCeti.DynkinType.coe_simpleSupportEquiv]
    change PR.toLinearMap (PR.root ((TauCeti.DynkinType.A 4).simpleIndex htA4 i)) q =
      PR.toLinearMap (PR.root ((TauCeti.DynkinType.A 4).simpleIndex htA4 i)) q0
    have hL : PR.toLinearMap (PR.root ((TauCeti.DynkinType.A 4).simpleIndex htA4 i)) q =
        if i = kA4 then (1 : ℚ) else 0 := by
      rw [← TauCeti.DynkinType.coe_simpleSupportEquiv (.A 4) htA4 i]
      split_ifs with hik
      · subst hik
        exact toLinearMap_root_fundamentalCoweight_self b
          ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4 kA4)
      · exact toLinearMap_root_fundamentalCoweight_of_ne b
          (fun h ↦ hik ((TauCeti.DynkinType.A 4).simpleSupportEquiv htA4 |>.injective h))
    dsimp only [PR] at hL ⊢
    rw [hL, TauCeti.DynkinType.toLinearMap_rationalRootSystem, dotProduct]
    simp only [TauCeti.DynkinType.root_rationalRootSystem,
      TauCeti.DynkinType.root_simpleIndex, TauCeti.DynkinType.cartanMatrix_A]
    rw [Fintype.sum_equiv (finCongr (TauCeti.DynkinType.rank_A 4)) _
      (fun x : Fin 4 ↦ (CartanMatrix.A 4 (finCongr (TauCeti.DynkinType.rank_A 4) i) x : ℚ) *
        ![(3 / 5 : ℚ), 6 / 5, 4 / 5, 2 / 5] x)
      (fun c ↦ by simp only [q0]; rfl)]
    have hij : (i = kA4) ↔ (finCongr (TauCeti.DynkinType.rank_A 4) i = 1) := by
      rw [← (finCongr (TauCeti.DynkinType.rank_A 4)).apply_eq_iff_eq]; rfl
    have hite : (if i = kA4 then (1 : ℚ) else 0) =
        if finCongr (TauCeti.DynkinType.rank_A 4) i = 1 then 1 else 0 :=
      if_congr hij rfl rfl
    rw [hite, Fin.sum_univ_four]
    generalize finCongr (TauCeti.DynkinType.rank_A 4) i = m
    fin_cases m <;> simp [CartanMatrix.A] <;> norm_num
  rw [leviCentralElement_def, map_sum]
  simp only [map_smul, lieEquiv_A_sl_chevalleyH]
  apply Subtype.ext; ext p q'
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  change (∑ c : Fin (TauCeti.DynkinType.A 4).rank,
    ((q c : ℂ) • singleSubSingle (Fin.cast (TauCeti.DynkinType.rank_A 4) c).castSucc
      (Fin.cast (TauCeti.DynkinType.rank_A 4) c).succ (1 : ℂ)).val p q') = sl5Z.val p q'
  rw [Fintype.sum_equiv (finCongr (TauCeti.DynkinType.rank_A 4)) _
    (fun i : Fin 4 ↦ ((![(3 / 5 : ℚ), 6 / 5, 4 / 5, 2 / 5] : Fin 4 → ℚ) i : ℂ) *
      (Matrix.single i.castSucc i.castSucc (1 : ℂ) - Matrix.single i.succ i.succ (1 : ℂ)) p q')
    (fun c ↦ by
      have hc : (q c : ℂ) = ((q0 c : ℚ) : ℂ) := congrArg Rat.cast (congrFun hq c)
      rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, hc, val_singleSubSingle]
      rfl)]
  rw [Fin.sum_univ_four]
  simp only [Matrix.sub_apply, Matrix.single_apply, sl5Z, sl5ZMat, Matrix.diagonal_apply]
  fin_cases p <;> fin_cases q' <;> simp <;> norm_num

/-- Under `lieEquiv_A_sl 4`, the canonical `A₄` grading at Bourbaki node `2` (`k = 1`) maps to
`sl5Grade`. -/
theorem map_gradeSubmodule_A4_eq_sl5Grade (a : ℤ) :
    (TauCeti.PopovProof.gradeSubmodule (.A 4) (TauCeti.DynkinType.valid_A.mpr (by decide))
        ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ a ℂ).map
      (lieEquiv_A_sl 4 (by decide)).toLieHom.toLinearMap = sl5Grade a := by
  let hn : 1 ≤ 4 := by decide
  let e := lieEquiv_A_sl 4 hn
  let k1 : Fin (TauCeti.DynkinType.A 4).rank := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  ext X
  simp only [Submodule.mem_map, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_gradeSubmodule_iff_bracket_leviCentralElement] at hx
    rw [mem_sl5Grade_iff_bracket_sl5Z, ← lieEquiv_A4_sl5_leviCentralElement hn]
    change ⁅e (leviCentralElement (.A 4) (TauCeti.DynkinType.valid_A.mpr hn) k1), e x⁆ =
      (a : ℂ) • e x
    rw [← e.map_lie, hx, map_smul]
  · intro hX
    refine ⟨e.symm X, ?_, e.apply_symm_apply X⟩
    rw [mem_gradeSubmodule_iff_bracket_leviCentralElement]
    apply e.injective
    change e ⁅leviCentralElement (.A 4) (TauCeti.DynkinType.valid_A.mpr hn) k1, e.symm X⁆ =
      e ((a : ℂ) • e.symm X)
    rw [e.map_lie, lieEquiv_A4_sl5_leviCentralElement hn, e.apply_symm_apply, map_smul,
      e.apply_symm_apply]
    exact (mem_sl5Grade_iff_bracket_sl5Z a X).mp hX

theorem map_leviSubalgebra_A4_eq_sl5ZeroSubalgebra :
    a4Levi.map (lieEquiv_A_sl 4 (by decide)).toLieHom = sl5ZeroSubalgebra := by
  ext X
  simp only [LieSubalgebra.mem_map,
    TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero]
  have h0 := map_gradeSubmodule_A4_eq_sl5Grade 0
  have hiff : X ∈ sl5ZeroSubalgebra ↔ X ∈ sl5Grade 0 := Iff.rfl
  rw [hiff, ← h0, Submodule.mem_map]; rfl

/-- The `3`-grading `sl₅ = sl₅(-1) ⊕ sl₅(0) ⊕ sl₅(1)`. -/
theorem sl5Grade_isInternal :
    DirectSum.IsInternal (fun i : Fin 3 ↦ sl5Grade (![-1, 0, 1] i)) := by
  have hcom : IsCominusculeNode (.A 4) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ :=
    isCominusculeNode_A _
  have h := (threeGrading_isInternal hcom).map_linearEquiv
    (lieEquiv_A_sl 4 (by decide)).toLinearEquiv
  convert h using 1
  ext i X
  rw [← map_gradeSubmodule_A4_eq_sl5Grade (![-1, 0, 1] i)]
  rfl

private def bdm (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun p q ↦
    if hp : p.1 < 2 then if hq : q.1 < 2 then X ⟨p.1, hp⟩ ⟨q.1, hq⟩ else 0
    else if hq : 2 ≤ q.1 then Y ⟨p.1 - 2, by omega⟩ ⟨q.1 - 2, by omega⟩ else 0

private lemma bdm_lt_lt (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ)
    {p q : Fin 5} (hp : p.1 < 2) (hq : q.1 < 2) :
    bdm X Y p q = X ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
  dsimp only [bdm]; rw [Matrix.of_apply]; split_ifs; rfl

private lemma bdm_ge_ge (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ)
    {p q : Fin 5} (hp : 2 ≤ p.1) (hq : 2 ≤ q.1) :
    bdm X Y p q = Y ⟨p.1 - 2, by omega⟩ ⟨q.1 - 2, by omega⟩ := by
  dsimp only [bdm]; rw [Matrix.of_apply]; split_ifs <;> try omega
  rfl

private lemma bdm_lt_ge (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ)
    {p q : Fin 5} (hp : p.1 < 2) (hq : 2 ≤ q.1) : bdm X Y p q = 0 := by
  dsimp only [bdm]; rw [Matrix.of_apply]; split_ifs; all_goals first | rfl | omega

private lemma bdm_ge_lt (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ)
    {p q : Fin 5} (hp : 2 ≤ p.1) (hq : q.1 < 2) : bdm X Y p q = 0 := by
  dsimp only [bdm]; rw [Matrix.of_apply]; split_ifs; all_goals first | rfl | omega

private lemma bdm_trace (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (bdm X Y) = Matrix.trace X + Matrix.trace Y := by
  simp only [Matrix.trace, Fin.sum_univ_five, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.diag_apply]
  rw [bdm_lt_lt X Y (by decide) (by decide), bdm_lt_lt X Y (by decide) (by decide),
    bdm_ge_ge X Y (by decide) (by decide), bdm_ge_ge X Y (by decide) (by decide),
    bdm_ge_ge X Y (by decide) (by decide)]
  norm_num; ring

private lemma sum_fin5_split (f : Fin 5 → ℂ) :
    ∑ r : Fin 5, f r =
      (∑ i : Fin 2, f ⟨i.1, by omega⟩) + (∑ j : Fin 3, f ⟨j.1 + 2, by omega⟩) := by
  simp only [Fin.sum_univ_five, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num; abel

private lemma bdm_mul (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    bdm X₁ Y₁ * bdm X₂ Y₂ = bdm (X₁ * X₂) (Y₁ * Y₂) := by
  ext p q; rw [Matrix.mul_apply, sum_fin5_split]
  by_cases hp : p.1 < 2 <;> by_cases hq : q.1 < 2
  · have hsum2 : ∑ j : Fin 3,
        bdm X₁ Y₁ p ⟨j.1 + 2, by omega⟩ * bdm X₂ Y₂ ⟨j.1 + 2, by omega⟩ q = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [bdm_lt_ge X₁ Y₁ hp (show 2 ≤ (⟨j.1 + 2, by omega⟩ : Fin 5).1 from by dsimp; omega),
          zero_mul]
    rw [hsum2, add_zero, bdm_lt_lt _ _ hp hq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bdm_lt_lt X₁ Y₁ hp i.isLt, bdm_lt_lt X₂ Y₂ i.isLt hq]
  · have hq2 : 2 ≤ q.1 := by omega
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [bdm_lt_ge X₂ Y₂ i.isLt hq2, mul_zero],
      Finset.sum_eq_zero fun j _ ↦ by
        rw [bdm_lt_ge X₁ Y₁ hp (show 2 ≤ (⟨j.1 + 2, by omega⟩ : Fin 5).1 from by dsimp; omega),
          zero_mul],
      add_zero, bdm_lt_ge _ _ hp hq2]
  · have hp2 : 2 ≤ p.1 := by omega
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [bdm_ge_lt X₁ Y₁ hp2 i.isLt, zero_mul],
      Finset.sum_eq_zero fun j _ ↦ by
        rw [bdm_ge_lt X₂ Y₂ (show 2 ≤ (⟨j.1 + 2, by omega⟩ : Fin 5).1 from by dsimp; omega) hq,
          mul_zero],
      add_zero, bdm_ge_lt _ _ hp2 hq]
  · have hp2 : 2 ≤ p.1 := by omega
    have hq2 : 2 ≤ q.1 := by omega
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [bdm_ge_lt X₁ Y₁ hp2 i.isLt, zero_mul],
      zero_add, bdm_ge_ge _ _ hp2 hq2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (⟨(⟨j.1 + 2, by omega⟩ : Fin 5).1 - 2, by omega⟩ : Fin 3) = j :=
      Fin.ext (by dsimp; omega)
    rw [bdm_ge_ge X₁ Y₁ hp2 (show 2 ≤ (⟨j.1 + 2, by omega⟩ : Fin 5).1 from by dsimp; omega),
      bdm_ge_ge X₂ Y₂ (show 2 ≤ (⟨j.1 + 2, by omega⟩ : Fin 5).1 from by dsimp; omega) hq2, hj]

private noncomputable def blockDiagMat (c : ℂ) (X : sl (Fin 2) ℂ) (Y : sl (Fin 3) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  bdm (X.val + (3 * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (Y.val - (2 * c) • (1 : Matrix (Fin 3) (Fin 3) ℂ))

private lemma blockDiagMat_trace (c : ℂ) (X : sl (Fin 2) ℂ) (Y : sl (Fin 3) ℂ) :
    Matrix.trace (blockDiagMat c X Y) = 0 := by
  have hX : Matrix.trace X.val = 0 := X.prop
  have hY : Matrix.trace Y.val = 0 := Y.prop
  rw [blockDiagMat, bdm_trace, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one, hX, hY]
  simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]; ring

private lemma blockDiagMat_mem_zero (c : ℂ) (X : sl (Fin 2) ℂ) (Y : sl (Fin 3) ℂ) :
    (⟨blockDiagMat c X Y, blockDiagMat_trace c X Y⟩ : sl (Fin 5) ℂ) ∈ sl5ZeroSubalgebra := by
  intro p q hpq; change blockDiagMat c X Y p q = 0
  by_cases hp : p.1 < 2 <;> by_cases hq : q.1 < 2
  · exact False.elim (hpq (by simp [sl5Wt, hp, hq]))
  · exact bdm_lt_ge _ _ hp (by omega)
  · exact bdm_ge_lt _ _ (by omega) hq
  · exact False.elim (hpq (by simp [sl5Wt, hp, hq]))

private lemma blockDiagMat_bracket (c₁ c₂ : ℂ) (X₁ X₂ : sl (Fin 2) ℂ) (Y₁ Y₂ : sl (Fin 3) ℂ) :
    blockDiagMat c₁ X₁ Y₁ * blockDiagMat c₂ X₂ Y₂ -
        blockDiagMat c₂ X₂ Y₂ * blockDiagMat c₁ X₁ Y₁ =
      blockDiagMat 0 ⁅X₁, X₂⁆ ⁅Y₁, Y₂⁆ := by
  rw [blockDiagMat, blockDiagMat, blockDiagMat, bdm_mul, bdm_mul]
  simp only [mul_zero, zero_smul, add_zero, sub_zero]
  have hX : (X₁.val + (3 * c₁) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (X₂.val + (3 * c₂) • 1) -
      (X₂.val + (3 * c₂) • 1) * (X₁.val + (3 * c₁) • 1) = ⁅X₁, X₂⁆.val := by
    rw [sl_bracket]
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, smul_smul]
    rw [show 3 * c₁ * (3 * c₂) = 3 * c₂ * (3 * c₁) by ring]; abel
  have hY : (Y₁.val - (2 * c₁) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        (Y₂.val - (2 * c₂) • 1) -
      (Y₂.val - (2 * c₂) • 1) * (Y₁.val - (2 * c₁) • 1) = ⁅Y₁, Y₂⁆.val := by
    rw [sl_bracket]
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, smul_smul]
    rw [show 2 * c₁ * (2 * c₂) = 2 * c₂ * (2 * c₁) by ring]; abel
  rw [← hX, ← hY]; ext p q; simp only [bdm, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> simp

/-- Explicit isomorphism `sl₅(0) ≃ₗ⁅ℂ⁆ ℂ × sl₂ × sl₃`. -/
noncomputable def sl5ZeroSubalgebra_equiv_sm :
    sl5ZeroSubalgebra ≃ₗ⁅ℂ⁆ ℂ × sl (Fin 2) ℂ × sl (Fin 3) ℂ := by
  let invX (A : sl5ZeroSubalgebra) : sl (Fin 2) ℂ :=
    let c := (1 / 6 : ℂ) * (A.1.val 0 0 + A.1.val 1 1)
    ⟨Matrix.of (fun i j ↦ A.1.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) -
        (3 * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      by
        suffices h : Matrix.trace (Matrix.of (fun i j ↦
            A.1.val ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) -
            (3 * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 from h
        rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [Matrix.trace, Fin.sum_univ_two, Matrix.of_apply, Matrix.diag_apply, smul_eq_mul,
          Nat.cast_ofNat]; dsimp [c]; ring⟩
  let invY (A : sl5ZeroSubalgebra) : sl (Fin 3) ℂ :=
    let c := (1 / 6 : ℂ) * (A.1.val 0 0 + A.1.val 1 1)
    ⟨Matrix.of (fun i j ↦ A.1.val ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩) +
        (2 * c) • (1 : Matrix (Fin 3) (Fin 3) ℂ),
      by
        have htr : Matrix.trace A.1.val = 0 := A.1.prop
        suffices h : Matrix.trace (Matrix.of (fun i j ↦
            A.1.val ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩) +
            (2 * c) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 from h
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_five, Matrix.of_apply,
          Matrix.diag_apply, smul_eq_mul, Nat.cast_ofNat] at htr ⊢
        dsimp [c]; linear_combination htr⟩
  let toFun : ℂ × sl (Fin 2) ℂ × sl (Fin 3) ℂ →ₗ⁅ℂ⁆ sl5ZeroSubalgebra :=
    { toFun := fun p ↦ ⟨⟨blockDiagMat p.1 p.2.1 p.2.2, blockDiagMat_trace p.1 p.2.1 p.2.2⟩,
        blockDiagMat_mem_zero p.1 p.2.1 p.2.2⟩
      map_add' := fun p₁ p₂ ↦ Subtype.ext <| Subtype.ext <| by
        ext p q
        change blockDiagMat (p₁.1 + p₂.1) (p₁.2.1 + p₂.2.1) (p₁.2.2 + p₂.2.2) p q =
          blockDiagMat p₁.1 p₁.2.1 p₁.2.2 p q + blockDiagMat p₂.1 p₂.2.1 p₂.2.2 p q
        simp only [blockDiagMat, bdm, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp <;> ring
      map_smul' := fun r p ↦ Subtype.ext <| Subtype.ext <| by
        ext a b
        change blockDiagMat (r * p.1) (r • p.2.1) (r • p.2.2) a b =
          r * blockDiagMat p.1 p.2.1 p.2.2 a b
        simp only [blockDiagMat, bdm, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, SetLike.val_smul, smul_eq_mul]
        split_ifs <;> simp <;> ring
      map_lie' := fun {p₁ p₂} ↦ Subtype.ext <| by
        rw [LieSubalgebra.coe_bracket]; apply Subtype.ext; rw [sl_bracket]; dsimp only
        rw [LieAlgebra.Prod.bracket_apply, LieAlgebra.Prod.bracket_apply, blockDiagMat_bracket,
          show ⁅p₁.1, p₂.1⁆ = 0 from
            by rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]] }
  refine LieEquiv.symm
    { toLieHom := toFun
      invFun := fun A ↦ ((1 / 6 : ℂ) * (A.1.val 0 0 + A.1.val 1 1), invX A, invY A)
      left_inv := fun ⟨c, X, Y⟩ ↦ by
        have hX : Matrix.trace X.val = 0 := X.prop
        simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hX
        have hc : (1 / 6 : ℂ) * (blockDiagMat c X Y 0 0 + blockDiagMat c X Y 1 1) = c := by
          change (1 / 6 : ℂ) * (bdm (X.val + (3 * c) • 1) (Y.val - (2 * c) • 1) 0 0 +
            bdm (X.val + (3 * c) • 1) (Y.val - (2 * c) • 1) 1 1) = c
          rw [bdm_lt_lt _ _ (by decide) (by decide), bdm_lt_lt _ _ (by decide) (by decide)]
          have h0 : (⟨(0 : Fin 5).1, by decide⟩ : Fin 2) = 0 := rfl
          have h1 : (⟨(1 : Fin 5).1, by decide⟩ : Fin 2) = 1 := rfl
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, mul_one, h0, h1]
          linear_combination (1 / 6 : ℂ) * hX
        refine Prod.ext hc (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · ext i j; dsimp only [invX, toFun]
          rw [show (1 / 6 : ℂ) * (blockDiagMat c X Y 0 0 + blockDiagMat c X Y 1 1) = c from hc]
          simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          rw [blockDiagMat, bdm_lt_lt _ _ i.isLt j.isLt]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          ring
        · ext i j; dsimp only [invY, toFun]
          rw [show (1 / 6 : ℂ) * (blockDiagMat c X Y 0 0 + blockDiagMat c X Y 1 1) = c from hc]
          simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          rw [blockDiagMat, bdm_ge_ge _ _ (by dsimp; omega) (by dsimp; omega)]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          have hi : (⟨i.1 + 2 - 2, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp; omega)
          have hj : (⟨j.1 + 2 - 2, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp; omega)
          rw [hi, hj]; ring
      right_inv := fun A ↦ Subtype.ext <| Subtype.ext <| by
        ext p q
        change blockDiagMat ((1 / 6 : ℂ) * (A.1.val 0 0 + A.1.val 1 1)) (invX A) (invY A) p q =
          A.1.val p q
        simp only [blockDiagMat, bdm, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, invX, invY]
        by_cases hp : p.1 < 2 <;> by_cases hq : q.1 < 2
        · have hsub : (⟨p.1, hp⟩ : Fin 2) = ⟨q.1, hq⟩ ↔ p = q := by simp only [Fin.ext_iff]
          simp only [hp, hq, ↓reduceDIte, hsub]; split_ifs <;> ring
        · simpa [hp, hq] using (A.2 p q (by simp [sl5Wt, hp, hq])).symm
        · have hq2 : ¬ 2 ≤ q.1 := by omega
          simpa [hp, hq2] using (A.2 p q (by simp [sl5Wt, hp, hq])).symm
        · have hq2 : 2 ≤ q.1 := by omega
          have hsub : (⟨p.1 - 2, by omega⟩ : Fin 3) = ⟨q.1 - 2, by omega⟩ ↔ p = q := by
            simp only [Fin.ext_iff]; omega
          have hp1 : (⟨p.1 - 2 + 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
          have hq1 : (⟨q.1 - 2 + 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
          simp only [hp, hq2, ↓reduceDIte, hsub, hp1, hq1]; split_ifs <;> ring }

/-- **Standard Model decomposition (`A₄ → A₁ × A₂`)**: the degree-`0` subalgebra of `A₄` at
Bourbaki node `2` (`k = 1`) is Lie-isomorphic to `ℂ × sl₂ × sl₃`. -/
noncomputable def sl5_threeGrading_zero_equiv_sm :
    a4Levi ≃ₗ⁅ℂ⁆ ℂ × sl (Fin 2) ℂ × sl (Fin 3) ℂ :=
  (LieEquiv.ofSubalgebras _ _ (lieEquiv_A_sl 4 (by decide))
    map_leviSubalgebra_A4_eq_sl5ZeroSubalgebra).trans sl5ZeroSubalgebra_equiv_sm

private lemma derivedSeries_one_sl_eq_top (n : ℕ) (hn : 1 ≤ n) :
    LieAlgebra.derivedSeries ℂ (sl (Fin (n + 1)) ℂ) 1 = ⊤ := by
  let e := lieEquiv_A_sl n hn
  let ht := TauCeti.DynkinType.valid_A.mpr hn
  have _ : LieAlgebra.IsSimple ℂ (simpleLieAlgebra (.A n) ht) :=
    isSimple_simpleLieAlgebra (.A n) ht
  have hne : LieAlgebra.derivedSeries ℂ (simpleLieAlgebra (.A n) ht) 1 ≠ ⊥ := by
    intro hbot
    let i0 : Fin (TauCeti.DynkinType.A n).rank := ⟨0, (TauCeti.DynkinType.A n).rank_pos ht⟩
    let ep := chevalleyE (.A n) ht ((TauCeti.DynkinType.A n).simpleIndex ht i0)
    let en := chevalleyE (.A n) ht
      (((TauCeti.DynkinType.A n).simplyConnectedRootDatum ht).reflectionPerm
        ((TauCeti.DynkinType.A n).simpleIndex ht i0)
        ((TauCeti.DynkinType.A n).simpleIndex ht i0))
    have hmem : ⁅ep, en⁆ ∈ LieAlgebra.derivedSeries ℂ (simpleLieAlgebra (.A n) ht) 1 := by
      change ⁅ep, en⁆ ∈ (LieAlgebra.derivedSeries ℂ (simpleLieAlgebra (.A n) ht) 1 : Submodule ℂ _)
      rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨ep, en, rfl⟩
    rw [lie_chevalleyE_neg_simpleIndex] at hmem
    have hz := (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)
    rw [← Sum.elim_inl (chevalleyH (.A n) ht) (chevalleyE (.A n) ht) i0] at hz
    exact (linearIndependent_chevalleyH_sum_chevalleyE (.A n) ht).ne_zero (.inl i0) hz
  have htop := (LieAlgebra.IsSimple.eq_bot_or_eq_top
    (LieAlgebra.derivedSeries ℂ (simpleLieAlgebra (.A n) ht) 1)).resolve_left hne
  have hmap := LieIdeal.derivedSeries_map_eq (f := e.toLieHom) 1 e.surjective
  rw [htop] at hmap
  have htop' : (⊤ : LieIdeal ℂ (simpleLieAlgebra (.A n) ht)).map e.toLieHom = ⊤ := by
    rw [eq_top_iff]; intro x _; obtain ⟨y, rfl⟩ := e.surjective x
    exact LieIdeal.mem_map (by trivial)
  rw [← hmap, htop']

private noncomputable def derivedSeriesProdComplexEquiv {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M] (e : L ≃ₗ⁅ℂ⁆ ℂ × M)
    (hM : LieAlgebra.derivedSeries ℂ M 1 = ⊤) :
    LieAlgebra.derivedSeries ℂ L 1 ≃ₗ⁅ℂ⁆ M := by
  have heq : ∀ p : ℂ × M, p ∈ LieAlgebra.derivedSeries ℂ (ℂ × M) 1 ↔ p.1 = 0 := fun p ↦ by
    constructor
    · intro hp
      change p ∈ (LieAlgebra.derivedSeries ℂ (ℂ × M) 1 : Submodule ℂ _) at hp
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hp
      induction hp using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, b, rfl⟩ := hz
        rw [LieAlgebra.Prod.bracket_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      | zero => rfl
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul r _ _ ha => simp [ha]
    · intro hc; obtain ⟨c, m⟩ := p; dsimp at hc; subst hc
      have hm : m ∈ (LieAlgebra.derivedSeries ℂ M 1 : Submodule ℂ M) := by rw [hM]; trivial
      change ((0 : ℂ), m) ∈ (LieAlgebra.derivedSeries ℂ (ℂ × M) 1 : Submodule ℂ _)
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hm ⊢
      induction hm using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, b, rfl⟩ := hz
        exact Submodule.subset_span ⟨(0, a), (0, b), Prod.ext (lie_zero 0) rfl⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => simpa using Submodule.add_mem _ ha hb
      | smul r _ _ ha => simpa using Submodule.smul_mem _ r ha
  have hmem_inv : ∀ m : M, e.symm (0, m) ∈ LieAlgebra.derivedSeries ℂ L 1 := fun m ↦ by
    rw [← LieIdeal.derivedSeries_map_eq (f := e.symm.toLieHom) 1 e.symm.surjective]
    exact LieIdeal.mem_map ((heq (0, m)).mpr rfl)
  have hfst0 : ∀ x ∈ LieAlgebra.derivedSeries ℂ L 1, (e x).1 = 0 := fun x hx ↦ by
    have hex : e x ∈ LieAlgebra.derivedSeries ℂ (ℂ × M) 1 := by
      rw [← LieIdeal.derivedSeries_map_eq (f := e.toLieHom) 1 e.surjective]
      exact LieIdeal.mem_map hx
    exact (heq (e x)).mp hex
  exact
    { toLieHom :=
        { toFun := fun x ↦ (e x.1).2
          map_add' := fun x y ↦ by simp [map_add]
          map_smul' := fun c x ↦ by simp [map_smul]
          map_lie' := fun {x y} ↦ by
            change (e ⁅x.1, y.1⁆).2 = ⁅(e x.1).2, (e y.1).2⁆
            rw [e.map_lie, LieAlgebra.Prod.bracket_apply] }
      invFun := fun m ↦ ⟨e.symm (0, m), hmem_inv m⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        change e.symm (0, (e x).2) = x; rw [← hfst0 x hx, Prod.mk.eta, e.symm_apply_apply]
      right_inv := fun m ↦ by change (e (e.symm (0, m))).2 = m; rw [e.apply_symm_apply] }

/-- The derived subalgebra `[sl₅(0), sl₅(0)]` is Lie-isomorphic to `sl₂ × sl₃`. -/
noncomputable def sl5_threeGrading_derived_equiv_sl2_prod_sl3 :
    a4Derived ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ × sl (Fin 3) ℂ := by
  refine derivedSeriesProdComplexEquiv sl5_threeGrading_zero_equiv_sm ?_
  rw [eq_top_iff]; rintro ⟨X, Y⟩ htop; clear htop
  have hX : X ∈ (LieAlgebra.derivedSeries ℂ (sl (Fin 2) ℂ) 1 : Submodule ℂ _) := by
    rw [derivedSeries_one_sl_eq_top 1 (by decide)]; trivial
  have hY : Y ∈ (LieAlgebra.derivedSeries ℂ (sl (Fin 3) ℂ) 1 : Submodule ℂ _) := by
    rw [derivedSeries_one_sl_eq_top 2 (by decide)]; trivial
  change (X, Y) ∈ (LieAlgebra.derivedSeries ℂ (sl (Fin 2) ℂ × sl (Fin 3) ℂ) 1 : Submodule ℂ _)
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hX hY ⊢
  have hX0 : (X, (0 : sl (Fin 3) ℂ)) ∈ Submodule.span ℂ
      {⁅a, b⁆ | (a : sl (Fin 2) ℂ × sl (Fin 3) ℂ) (b : sl (Fin 2) ℂ × sl (Fin 3) ℂ)} := by
    induction hX using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, rfl⟩ := hz
      exact Submodule.subset_span ⟨(a, 0), (b, 0), Prod.ext rfl (lie_zero 0)⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => simpa using Submodule.add_mem _ ha hb
    | smul c _ _ ha => simpa using Submodule.smul_mem _ c ha
  have h0Y : ((0 : sl (Fin 2) ℂ), Y) ∈ Submodule.span ℂ
      {⁅a, b⁆ | (a : sl (Fin 2) ℂ × sl (Fin 3) ℂ) (b : sl (Fin 2) ℂ × sl (Fin 3) ℂ)} := by
    induction hY using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, rfl⟩ := hz
      exact Submodule.subset_span ⟨(0, a), (0, b), Prod.ext (lie_zero 0) rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => simpa using Submodule.add_mem _ ha hb
    | smul c _ _ ha => simpa using Submodule.smul_mem _ c ha
  simpa using Submodule.add_mem _ hX0 h0Y

/-- Dimension checks for the `sl₅` `3`-grading: `dim sl₅ = 24`, `dim sl₅(±1) = 6`,
`dim sl₅(0) = 12 = 1 + 3 + 8`, and `dim [sl₅(0), sl₅(0)] = 11`. -/
theorem sl5_threeGrading_dims :
    Module.finrank ℂ (sl (Fin 5) ℂ) = 24 ∧
      Module.finrank ℂ (sl5Grade (-1)) = 6 ∧
      Module.finrank ℂ (sl5Grade 1) = 6 ∧
      Module.finrank ℂ sl5ZeroSubalgebra = 12 ∧
      Module.finrank ℂ a4Derived = 11 := by
  have h24 : Module.finrank ℂ (sl (Fin 5) ℂ) = 24 := by
    rw [TauCeti.finrank_sl, Fintype.card_fin]; norm_num
  have h12 : Module.finrank ℂ sl5ZeroSubalgebra = 12 := by
    rw [sl5ZeroSubalgebra_equiv_sm.toLinearEquiv.finrank_eq, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, TauCeti.finrank_sl, TauCeti.finrank_sl,
      Fintype.card_fin, Fintype.card_fin]; norm_num
  have hneg : Module.finrank ℂ (sl5Grade (-1)) = Module.finrank ℂ (sl5Grade 1) := by
    let trMap : sl (Fin 5) ℂ ≃ₗ[ℂ] sl (Fin 5) ℂ :=
      { toFun := fun X ↦ ⟨X.val.transpose, by
          change Matrix.trace X.val.transpose = 0; rw [Matrix.trace_transpose]; exact X.prop⟩
        invFun := fun X ↦ ⟨X.val.transpose, by
          change Matrix.trace X.val.transpose = 0; rw [Matrix.trace_transpose]; exact X.prop⟩
        left_inv := fun X ↦ Subtype.ext X.val.transpose_transpose
        right_inv := fun X ↦ Subtype.ext X.val.transpose_transpose
        map_add' := fun X Y ↦ Subtype.ext (Matrix.transpose_add X.val Y.val)
        map_smul' := fun c X ↦ Subtype.ext (Matrix.transpose_smul c X.val) }
    have hmap : (sl5Grade 1).map trMap.toLinearMap = sl5Grade (-1) := by
      ext X; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨Y, hY, rfl⟩ p q hpq
        exact hY q p (by omega)
      · intro hX
        refine ⟨trMap X, fun p q hpq ↦ hX q p (by omega), Subtype.ext X.val.transpose_transpose⟩
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ trMap.injective (sl5Grade 1)).finrank_eq.symm
  have hsum := TauCeti.finrank_eq_sum_finrank_of_isInternal sl5Grade_isInternal
  rw [Fin.sum_univ_three] at hsum
  have h0_eq : Module.finrank ℂ (sl5Grade 0) = 12 := h12
  have h6 : Module.finrank ℂ (sl5Grade 1) = 6 := by
    change Module.finrank ℂ (sl (Fin 5) ℂ) =
      Module.finrank ℂ (sl5Grade (-1)) + Module.finrank ℂ (sl5Grade 0) +
        Module.finrank ℂ (sl5Grade 1) at hsum
    omega
  have h11 : Module.finrank ℂ a4Derived = 11 := by
    rw [sl5_threeGrading_derived_equiv_sl2_prod_sl3.toLinearEquiv.finrank_eq, Module.finrank_prod,
      TauCeti.finrank_sl, TauCeti.finrank_sl, Fintype.card_fin, Fintype.card_fin]
    norm_num
  exact ⟨h24, hneg.trans h6, h6, h12, h11⟩

end Sl5StandardModel

end Papers.arxiv_2012_03933
