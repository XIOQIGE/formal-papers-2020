module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.RectangleLifting
public import Papers.toc_v016a013.RowFullRange
public import Papers.toc_v016a013.TriangleLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting for triangle-DAGs (Section 6 and Theorem 3.3)

This module formalizes:

* **Reverse-topological error trace for triangle-DAGs** (`TriErrorTrace`, `buildTriErrorTrace`,
  `paper.md:280-296`): cleaning each triangle node with `triangle_sdiff_rows_cols` and applying
  Lemma 6.1 (`lemma_6_1`) in reverse topological order.
* **Triangle-DAG lifting lower bound** (`conjWidth_le_of_triDAG`, `paper.md:280-296`): walking
  down inner `ρ`-structured rectangles `L ⊆ T ∩ R` via Lemma 4.4 to construct an Explorer winning
  strategy of width `3 * ⌊120 * (k + 2) / log₂ m⌋₊`.
* **Theorem 3.3** (`theorem_3_3`, `paper.md:132-136`): for `m = n ^ 720` (`n ≥ 32768`) and any
  total search problem `S ⊆ {0, 1}^n × O`,
  `n ^ (w(S) / 4) ≤ tri-DAG(S ∘ IND_m^n) ≤ n ^ (1450 * w(S))`.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Communication.Lifting

/-! ### Reverse-topological error trace for triangle-DAGs (Section 6.2) -/

/-- Cumulative error trace produced by applying Lemma 6.1 in reverse topological order along a
triangle-DAG `D` (`paper.md:280-286`). -/
private structure TriErrorTrace {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (D : FDAG (Triangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S))
    (k : ℝ) where
  XerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m)
  YerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m → Bool)
  XerrNode : Fin D.size → Finset (Fin n → Fin m)
  YerrNode : Fin D.size → Finset (Fin n → Fin m → Bool)
  parts : Fin D.size → List (TriRect n m)
  aClean : Fin D.size → (Fin n → Fin m) → ℝ
  bClean : Fin D.size → (Fin n → Fin m → Bool) → ℝ
  clean_eq : ∀ v : Fin D.size,
    triSet (aClean v) (bClean v) =
      D.feasible v \ ((XerrStar v.castSucc : Set _) ×ˢ Set.univ ∪
        Set.univ ×ˢ (YerrStar v.castSucc : Set _))
  XerrStar_zero : XerrStar 0 = ∅
  YerrStar_zero : YerrStar 0 = ∅
  XerrStar_succ : ∀ v : Fin D.size, XerrStar v.succ = XerrStar v.castSucc ∪ XerrNode v
  YerrStar_succ : ∀ v : Fin D.size, YerrStar v.succ = YerrStar v.castSucc ∪ YerrNode v
  XerrNode_dens : ∀ v, ((XerrNode v).card : ℝ) / (m : ℝ) ^ n ≤ (2 : ℝ) ^ (-k)
  YerrNode_dens : ∀ v, ((YerrNode v).card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (-k)
  parts_cover : ∀ v x y, aClean v x < bClean v y → y ∉ YerrNode v →
    ∃ P ∈ parts v, x ∈ P.row ∧ y ∈ P.col
  parts_dichotomy : ∀ v, ∀ P ∈ parts v,
    P.row ⊆ XerrNode v ∨
    ((P.assign.width : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m ∧
      IsRhoStructured P.assign P.row P.col ∧
      ∃ (LinX : Finset (Fin n → Fin m)) (LinY : Finset (Fin n → Fin m → Bool)),
        (LinX : Set _) ×ˢ (LinY : Set _) ⊆
          triSet (aClean v) (bClean v) ∩ ((P.row : Set _) ×ˢ (P.col : Set _)) ∧
        IsRhoStructured P.assign LinX LinY)
  query_align : ∀ v, ∀ x, x ∉ XerrNode v →
    ∃ Ix : Finset (Fin n), (Ix.card : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m ∧
      ∀ P ∈ parts v, x ∈ P.row → P.assign.fix ⊆ Ix

private theorem TriErrorTrace.XerrStar_mono {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Triangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {k : ℝ} (T : TriErrorTrace D k) :
    ∀ {a b : Fin (D.size + 1)}, a ≤ b → T.XerrStar a ⊆ T.XerrStar b := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact subset_rfl
  | succ d ih =>
    let b' : Fin D.size := ⟨b.val - 1, by omega⟩
    have hb_eq : b = b'.succ := Fin.ext (by simp [b']; omega)
    have h1 : a ≤ b'.castSucc := by change a.val ≤ b.val - 1; omega
    have h2 : b'.castSucc.val = a.val + d := by change b.val - 1 = a.val + d; omega
    rw [hb_eq, T.XerrStar_succ]
    exact (ih h1 h2).trans subset_union_left

private theorem TriErrorTrace.YerrStar_mono {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Triangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {k : ℝ} (T : TriErrorTrace D k) :
    ∀ {a b : Fin (D.size + 1)}, a ≤ b → T.YerrStar a ⊆ T.YerrStar b := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact subset_rfl
  | succ d ih =>
    let b' : Fin D.size := ⟨b.val - 1, by omega⟩
    have hb_eq : b = b'.succ := Fin.ext (by simp [b']; omega)
    have h1 : a ≤ b'.castSucc := by change a.val ≤ b.val - 1; omega
    have h2 : b'.castSucc.val = a.val + d := by change b.val - 1 = a.val + d; omega
    rw [hb_eq, T.YerrStar_succ]
    exact (ih h1 h2).trans subset_union_left

private theorem TriErrorTrace.XerrStar_dens {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Triangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {k : ℝ} (T : TriErrorTrace D k) (t : Fin (D.size + 1)) :
    ((T.XerrStar t).card : ℝ) / (m : ℝ) ^ n ≤ (t.val : ℝ) * (2 : ℝ) ^ (-k) := by
  obtain ⟨j, hj⟩ := t
  induction j with
  | zero =>
    have h0 : (⟨0, hj⟩ : Fin (D.size + 1)) = 0 := rfl
    rw [h0, T.XerrStar_zero]; simp
  | succ j ih =>
    let v : Fin D.size := ⟨j, by omega⟩
    have hsucc : (⟨j + 1, hj⟩ : Fin (D.size + 1)) = v.succ := rfl
    rw [hsucc, T.XerrStar_succ]
    have hunion : ((T.XerrStar v.castSucc ∪ T.XerrNode v).card : ℝ) ≤
        ((T.XerrStar v.castSucc).card : ℝ) + ((T.XerrNode v).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    have hprev := ih (by omega)
    have hnode := T.XerrNode_dens v
    calc ((T.XerrStar v.castSucc ∪ T.XerrNode v).card : ℝ) / (m : ℝ) ^ n
        ≤ (((T.XerrStar v.castSucc).card : ℝ) + ((T.XerrNode v).card : ℝ)) / (m : ℝ) ^ n := by
          gcongr
      _ = ((T.XerrStar v.castSucc).card : ℝ) / (m : ℝ) ^ n +
            ((T.XerrNode v).card : ℝ) / (m : ℝ) ^ n := add_div _ _ _
      _ ≤ (j : ℝ) * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k) := add_le_add hprev hnode
      _ = ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-k) := by push_cast; ring

private theorem TriErrorTrace.YerrStar_dens {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    {D : FDAG (Triangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)}
    {k : ℝ} (T : TriErrorTrace D k) (t : Fin (D.size + 1)) :
    ((T.YerrStar t).card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (t.val : ℝ) * (2 : ℝ) ^ (-k) := by
  obtain ⟨j, hj⟩ := t
  induction j with
  | zero =>
    have h0 : (⟨0, hj⟩ : Fin (D.size + 1)) = 0 := rfl
    rw [h0, T.YerrStar_zero]; simp
  | succ j ih =>
    let v : Fin D.size := ⟨j, by omega⟩
    have hsucc : (⟨j + 1, hj⟩ : Fin (D.size + 1)) = v.succ := rfl
    rw [hsucc, T.YerrStar_succ]
    have hunion : ((T.YerrStar v.castSucc ∪ T.YerrNode v).card : ℝ) ≤
        ((T.YerrStar v.castSucc).card : ℝ) + ((T.YerrNode v).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    have hprev := ih (by omega)
    have hnode := T.YerrNode_dens v
    calc ((T.YerrStar v.castSucc ∪ T.YerrNode v).card : ℝ) / (2 : ℝ) ^ (m * n)
        ≤ (((T.YerrStar v.castSucc).card : ℝ) + ((T.YerrNode v).card : ℝ)) /
            (2 : ℝ) ^ (m * n) := by gcongr
      _ = ((T.YerrStar v.castSucc).card : ℝ) / (2 : ℝ) ^ (m * n) +
            ((T.YerrNode v).card : ℝ) / (2 : ℝ) ^ (m * n) := add_div _ _ _
      _ ≤ (j : ℝ) * (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-k) := add_le_add hprev hnode
      _ = ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-k) := by push_cast; ring

/-- Build the reverse-topological error trace for any triangle-DAG `D` using
`triangle_sdiff_rows_cols` and Lemma 6.1. -/
private noncomputable def buildTriErrorTrace {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (hn : 1 ≤ n) (hm : 2 ^ 20 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    (hYbound : (2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k))
    (D : FDAG (Triangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S)) :
    TriErrorTrace D k := by
  classical
  -- Step function advancing cumulative `(XerrStar, YerrStar)` at node `t`.
  let cleanTri (v : Fin D.size) (Xs : Finset (Fin n → Fin m))
      (Ys : Finset (Fin n → Fin m → Bool)) :
      ∃ a b, D.feasible v \ ((Xs : Set _) ×ˢ Set.univ ∪ Set.univ ×ˢ (Ys : Set _)) = triSet a b :=
    triangle_sdiff_rows_cols (D.mem_family v) (Xs : Set _) (Ys : Set _)
  let step : ℕ → Finset (Fin n → Fin m) × Finset (Fin n → Fin m → Bool) :=
    Nat.rec (∅, ∅) fun t prev =>
      if ht : t < D.size then
        let v : Fin D.size := ⟨t, ht⟩
        let hc := cleanTri v prev.1 prev.2
        let h61 := lemma_6_1 hn hm hk hYbound hc.choose hc.choose_spec.choose
        (prev.1 ∪ h61.choose, prev.2 ∪ h61.choose_spec.choose)
      else prev
  let XerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m) := fun t => (step t.val).1
  let YerrStar : Fin (D.size + 1) → Finset (Fin n → Fin m → Bool) := fun t => (step t.val).2
  let hcv (v : Fin D.size) := cleanTri v (step v.val).1 (step v.val).2
  let aClean (v : Fin D.size) := (hcv v).choose
  let bClean (v : Fin D.size) := (hcv v).choose_spec.choose
  let h61v (v : Fin D.size) := lemma_6_1 hn hm hk hYbound (aClean v) (bClean v)
  let XerrNode (v : Fin D.size) := (h61v v).choose
  let YerrNode (v : Fin D.size) := (h61v v).choose_spec.choose
  let parts (v : Fin D.size) := (h61v v).choose_spec.choose_spec.choose
  refine ⟨XerrStar, YerrStar, XerrNode, YerrNode, parts, aClean, bClean, ?_, rfl, rfl, ?_, ?_,
    fun v => (h61v v).choose_spec.choose_spec.choose_spec.1,
    fun v => (h61v v).choose_spec.choose_spec.choose_spec.2.1,
    fun v => (h61v v).choose_spec.choose_spec.choose_spec.2.2.2.2.1,
    fun v => (h61v v).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1,
    fun v => (h61v v).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2⟩
  · intro v
    exact (hcv v).choose_spec.choose_spec.symm
  · intro v
    change (if ht : v.val < D.size then
      let v' : Fin D.size := ⟨v.val, ht⟩
      let hc := cleanTri v' (step v.val).1 (step v.val).2
      let h61 := lemma_6_1 hn hm hk hYbound hc.choose hc.choose_spec.choose
      ((step v.val).1 ∪ h61.choose, (step v.val).2 ∪ h61.choose_spec.choose)
      else step v.val).1 = (step v.val).1 ∪ XerrNode v
    simp only [v.isLt, ↓reduceDIte]
    rfl
  · intro v
    change (if ht : v.val < D.size then
      let v' : Fin D.size := ⟨v.val, ht⟩
      let hc := cleanTri v' (step v.val).1 (step v.val).2
      let h61 := lemma_6_1 hn hm hk hYbound hc.choose hc.choose_spec.choose
      ((step v.val).1 ∪ h61.choose, (step v.val).2 ∪ h61.choose_spec.choose)
      else step v.val).2 = (step v.val).2 ∪ YerrNode v
    simp only [v.isLt, ↓reduceDIte]
    rfl

/-! ### Triangle-DAG lifting lower bound (Section 6.2) -/

/-- **Triangle-DAG lifting lower bound (Section 6.2)** (`paper.md:280-296`):
if a triangle-DAG `D` solves `S ∘ IND_m^n` (`n ≥ 2`, `m ≥ n ^ 60`) and `k ≥ 0` satisfies
`(2 m)^(2 n) · 2^(-n²) ≤ 2^(-k)` and `D.size · 2^(-k) ≤ 1 / 100`, then
`w(S) ≤ 3 * ⌊120 * (k + 2) / log₂ m⌋₊`. -/
theorem conjWidth_le_of_triDAG {n m : ℕ} {O : Type*}
    {S : SearchProblem (Fin n → Bool) O}
    (hn : 2 ≤ n) (hm : n ^ 60 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    (hYbound : (2 * (m : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k))
    (D : FDAG (Triangles (Fin n → Fin m) (Fin n → Fin m → Bool)) (composeInd m S))
    (hsize : (D.size : ℝ) * (2 : ℝ) ^ (-k) ≤ 1 / 100) :
    conjWidth S ≤ 3 * Nat.floor (120 * (k + 2) / Real.logb 2 m) := by
  classical
  have hm20 : 2 ^ 20 ≤ m :=
    (Nat.pow_le_pow_right (by norm_num) (by norm_num : 20 ≤ 60)).trans
      ((Nat.pow_le_pow_left hn 60).trans hm)
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  let w₀ : ℕ := Nat.floor (120 * (k + 2) / Real.logb 2 m)
  have hw₀_ge (d : ℕ) (hd : (d : ℝ) ≤ 120 * (k + 2) / Real.logb 2 m) : d ≤ w₀ :=
    Nat.le_floor hd
  let T := buildTriErrorTrace (by omega : 1 ≤ n) hm20 hk hYbound D
  -- Main induction on reverse topological index `t < D.size`:
  -- Any `ρ`-structured rectangle `X' × Y'` inside `D.feasible ⟨t, ht⟩` avoiding
  -- `XerrStar t, YerrStar t` with `ρ.width ≤ w₀` gives `ExplorerWins S (3 * w₀) ρ`.
  have hwalk : ∀ (t : ℕ) (ht : t < D.size) (ρ : PartialAssign n)
      (X' : Finset (Fin n → Fin m)) (Y' : Finset (Fin n → Fin m → Bool)),
      IsRhoStructured ρ X' Y' →
      ρ.width ≤ w₀ →
      ((X' : Set _) ×ˢ (Y' : Set _) ⊆ D.feasible ⟨t, ht⟩) →
      Disjoint X' (T.XerrStar ⟨t, Nat.lt_succ_of_lt ht⟩) →
      Disjoint Y' (T.YerrStar ⟨t, Nat.lt_succ_of_lt ht⟩) →
      ExplorerWins S (3 * w₀) ρ := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht ρ X' Y' hstruct hwidth hsub hXdisj hYdisj
      let v : Fin D.size := ⟨t, ht⟩
      cases hkind : D.kind v with
      | leaf o =>
        have hleaf := D.leaf_subset v o hkind
        have hlike := lemma_4_3 hn hm hstruct
        refine ExplorerWins.leaf (by omega) o ?_
        rw [← hlike]
        rintro z ⟨p, hp, rfl⟩
        exact hleaf (hsub hp)
      | internal l r =>
        obtain ⟨xstar, hxstar, hrowlike⟩ := lemma_4_4 hn hm hstruct
        have hcov := D.internal_subset v l r hkind
        let lv : Fin D.size := ⟨l.val, l.isLt.trans ht⟩
        let rv : Fin D.size := ⟨r.val, r.isLt.trans ht⟩
        have hl_succ_le : lv.succ ≤ v.castSucc := l.isLt
        have hr_succ_le : rv.succ ≤ v.castSucc := r.isLt
        have hx_not_Xl : xstar ∉ T.XerrNode lv := fun h =>
          Finset.disjoint_left.mp hXdisj hxstar
            (T.XerrStar_mono hl_succ_le (by rw [T.XerrStar_succ]; exact mem_union_right _ h))
        have hx_not_Xr : xstar ∉ T.XerrNode rv := fun h =>
          Finset.disjoint_left.mp hXdisj hxstar
            (T.XerrStar_mono hr_succ_le (by rw [T.XerrStar_succ]; exact mem_union_right _ h))
        obtain ⟨Il, hIl_card, hIl_align⟩ := T.query_align lv xstar hx_not_Xl
        obtain ⟨Ir, hIr_card, hIr_align⟩ := T.query_align rv xstar hx_not_Xr
        have hIl_le : Il.card ≤ w₀ := hw₀_ge _ hIl_card
        have hIr_le : Ir.card ≤ w₀ := hw₀_ge _ hIr_card
        let J : Finset (Fin n) := Il ∪ Ir
        have hwJ : (ρ.fix ∪ J).card ≤ 3 * w₀ := by
          calc (ρ.fix ∪ J).card ≤ ρ.fix.card + J.card := card_union_le _ _
            _ ≤ ρ.width + (Il.card + Ir.card) := Nat.add_le_add_left (card_union_le _ _) _
            _ ≤ w₀ + (w₀ + w₀) := by omega
            _ = 3 * w₀ := by omega
        refine ExplorerWins.query_set J hwJ fun z hz => ?_
        have hz_im : z ∈ indGadget '' ({xstar} ×ˢ (Y' : Set _)) := by rwa [hrowlike]
        obtain ⟨⟨x1, ystar⟩, ⟨hx1, hystar⟩, hGz⟩ := hz_im
        simp only [Set.mem_singleton_iff] at hx1
        subst x1
        have hxy_cov : (xstar, ystar) ∈ D.feasible lv ∪ D.feasible rv :=
          hcov (hsub ⟨hxstar, hystar⟩)
        have stepChild (cv : Fin D.size) (hcv_lt : cv.val < t)
            (hcv_mem : (xstar, ystar) ∈ D.feasible cv)
            (Icv : Finset (Fin n)) (hIcv_sub : Icv ⊆ J)
            (halign : ∀ P ∈ T.parts cv, xstar ∈ P.row → P.assign.fix ⊆ Icv) :
            ExplorerWins S (3 * w₀) (ρ.extendBy J z) := by
          have hcv_succ_le : cv.succ ≤ v.castSucc := hcv_lt
          have hcv_cast_le : cv.castSucc ≤ v.castSucc := Nat.le_of_lt hcv_lt
          have hx_not_prev : xstar ∉ T.XerrStar cv.castSucc := fun h =>
            Finset.disjoint_left.mp hXdisj hxstar (T.XerrStar_mono hcv_cast_le h)
          have hy_not_prev : ystar ∉ T.YerrStar cv.castSucc := fun h =>
            Finset.disjoint_left.mp hYdisj hystar (T.YerrStar_mono hcv_cast_le h)
          have hx_not_err : xstar ∉ T.XerrNode cv := fun h =>
            Finset.disjoint_left.mp hXdisj hxstar
              (T.XerrStar_mono hcv_succ_le (by rw [T.XerrStar_succ]; exact mem_union_right _ h))
          have hy_not_err : ystar ∉ T.YerrNode cv := fun h =>
            Finset.disjoint_left.mp hYdisj hystar
              (T.YerrStar_mono hcv_succ_le (by rw [T.YerrStar_succ]; exact mem_union_right _ h))
          have hclean_mem : (xstar, ystar) ∈ triSet (T.aClean cv) (T.bClean cv) := by
            rw [T.clean_eq cv]
            refine ⟨hcv_mem, ?_⟩
            rintro (⟨hx, _⟩ | ⟨_, hy⟩)
            · exact hx_not_prev hx
            · exact hy_not_prev hy
          obtain ⟨P, hP_mem, hxP, hyP⟩ := T.parts_cover cv xstar ystar hclean_mem hy_not_err
          rcases T.parts_dichotomy cv P hP_mem with hPerr | ⟨hPwidth, hPstruct, LinX, LinY, hLsub,
              hLstruct⟩
          · exact absurd (hPerr hxP) hx_not_err
          · -- Inner rectangle `LinX × LinY ⊆ triSet (aClean cv) (bClean cv)` automatically lies
            -- in `D.feasible cv` and avoids `XerrStar cv.castSucc`, `YerrStar cv.castSucc`!
            have hLsub_clean : (LinX : Set _) ×ˢ (LinY : Set _) ⊆
                D.feasible cv \ ((T.XerrStar cv.castSucc : Set _) ×ˢ Set.univ ∪
                  Set.univ ×ˢ (T.YerrStar cv.castSucc : Set _)) := by
              rw [← T.clean_eq cv]
              exact hLsub.trans Set.inter_subset_left
            have hLsub_feas : (LinX : Set _) ×ˢ (LinY : Set _) ⊆ D.feasible cv :=
              hLsub_clean.trans Set.sdiff_subset
            obtain ⟨yL, hyL⟩ := hLstruct.col_nonempty
            obtain ⟨xL, hxL⟩ := hLstruct.row_nonempty
            have hL_Xdisj : Disjoint LinX (T.XerrStar cv.castSucc) := by
              rw [Finset.disjoint_left]
              intro x hx hxerr
              exact (hLsub_clean (Set.mk_mem_prod hx hyL)).2 (.inl (Set.mk_mem_prod hxerr trivial))
            have hL_Ydisj : Disjoint LinY (T.YerrStar cv.castSucc) := by
              rw [Finset.disjoint_left]
              intro y hy hyerr
              exact (hLsub_clean (Set.mk_mem_prod hxL hy)).2 (.inr (Set.mk_mem_prod trivial hyerr))
            have hwinP := ih cv.val hcv_lt cv.isLt P.assign LinX LinY hLstruct
              (hw₀_ge _ hPwidth) hLsub_feas hL_Xdisj hL_Ydisj
            have hext : PartialAssign.Extends P.assign (ρ.extendBy J z) := by
              intro i b hPi
              have hi_fix : i ∈ P.assign.fix := (PartialAssign.mem_fix _ i).mpr (by simp [hPi])
              have hiJ : i ∈ J := hIcv_sub (halign P hP_mem hxP hi_fix)
              have hzi : z i = b := by
                have := hPstruct.consistent xstar hxP ystar hyP i b hPi
                rwa [← hGz]
              rw [PartialAssign.extendBy_of_mem ρ hiJ, hzi]
            have hwid_ext : (ρ.extendBy J z).width ≤ 3 * w₀ := by
              rw [PartialAssign.width_extendBy]; exact hwJ
            exact hwinP.forget_of_extends hwid_ext hext
        rcases hxy_cov with hmem_l | hmem_r
        · exact stepChild lv l.isLt hmem_l Il subset_union_left hIl_align
        · exact stepChild rv r.isLt hmem_r Ir subset_union_right hIr_align
  -- Root case: `Xroot × Yroot = (univ \ XerrStar root) × (univ \ YerrStar root)` is
  -- `*ⁿ`-structured.
  let Xroot : Finset (Fin n → Fin m) := univ \ T.XerrStar D.root.castSucc
  let Yroot : Finset (Fin n → Fin m → Bool) := univ \ T.YerrStar D.root.castSucc
  have hXroot_dens : ((T.XerrStar D.root.castSucc).card : ℝ) / (m : ℝ) ^ n ≤ 1 / 100 := by
    have h1 := T.XerrStar_dens D.root.castSucc
    have h2 : (D.root.val : ℝ) ≤ D.size := by exact_mod_cast D.root.isLt.le
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans hsize)
  have hYroot_dens : ((T.YerrStar D.root.castSucc).card : ℝ) / (2 : ℝ) ^ (m * n) ≤ 1 / 100 := by
    have h1 := T.YerrStar_dens D.root.castSucc
    have h2 : (D.root.val : ℝ) ≤ D.size := by exact_mod_cast D.root.isLt.le
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans hsize)
  have hXroot_card : (99 / 100 : ℝ) * (m : ℝ) ^ n ≤ (Xroot.card : ℝ) := by
    have hcard_u : (univ : Finset (Fin n → Fin m)).card = m ^ n := by simp
    have hs : (Xroot.card : ℝ) = (m : ℝ) ^ n - ((T.XerrStar D.root.castSucc).card : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ _), hcard_u, Nat.cast_sub (by
        rw [← hcard_u]; exact card_le_univ _), Nat.cast_pow]
    have hle : ((T.XerrStar D.root.castSucc).card : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) ^ n := by
      rwa [div_le_iff₀ (by positivity)] at hXroot_dens
    linarith
  have hYroot_card : (99 / 100 : ℝ) * (2 : ℝ) ^ (m * n) ≤ (Yroot.card : ℝ) := by
    have hcard_u : (univ : Finset (Fin n → Fin m → Bool)).card = 2 ^ (m * n) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul, mul_comm]
    have hs : (Yroot.card : ℝ) = (2 : ℝ) ^ (m * n) - ((T.YerrStar D.root.castSucc).card : ℝ) := by
      rw [card_sdiff_of_subset (subset_univ _), hcard_u, Nat.cast_sub (by
        rw [← hcard_u]; exact card_le_univ _), Nat.cast_pow, Nat.cast_ofNat]
    have hle : ((T.YerrStar D.root.castSucc).card : ℝ) ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (m * n) := by
      rwa [div_le_iff₀ (by positivity)] at hYroot_dens
    linarith
  have hroot_struct : IsRhoStructured (PartialAssign.empty n) Xroot Yroot := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hXroot_card))
    · intro _ _ _ _ i hi; simp at hi
    · intro _ _ _ _ i b h; rw [PartialAssign.empty_apply] at h; cases h
    · have hu_dense : IsDense (m : ℝ) (PartialAssign.empty n).free (univ : Finset (Fin n →
      Fin m)) :=
        isDense_univ (Nat.cast_nonneg m) le_rfl _
      have hcard2 : ((univ : Finset (Fin n → Fin m)).card : ℝ) ≤ 2 * (Xroot.card : ℝ) := by
        have hcard_u : ((univ : Finset (Fin n → Fin m)).card : ℝ) = (m : ℝ) ^ n := by simp
        rw [hcard_u]; linarith
      have hd2 := hu_dense.of_subset (Nat.cast_nonneg m) (by norm_num) (subset_univ _) hcard2
      have hm_rpow : (m : ℝ) ^ (9 / 10 : ℝ) ≤ (m : ℝ) / 2 := by
        have hm10 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
          have hm' : (2 : ℝ) ^ (20 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm20
          have h1 := Real.rpow_le_rpow (by positivity) hm' (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at h1
          have h2 : ((20 : ℕ) : ℝ) * (1 / 10 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
          rw [h2, Real.rpow_natCast] at h1
          linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
        have hmul : (m : ℝ) ^ (9 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) = (m : ℝ) := by
          rw [← Real.rpow_add hm0]; norm_num
        rw [le_div_iff₀ (by norm_num)]
        calc (m : ℝ) ^ (9 / 10 : ℝ) * 2
            ≤ (m : ℝ) ^ (9 / 10 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left hm10 (by positivity)
          _ = (m : ℝ) := hmul
      intro I hI hIne α
      have h1 := hd2 I hI hIne α
      have hpow : ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤ ((m : ℝ) / 2) ^ I.card :=
        pow_le_pow_left₀ (by positivity) hm_rpow _
      exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h1
    · have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ (by omega)
      have h2n3 : (2 : ℝ) ≤ (2 : ℝ) ^ (n ^ 3) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn3
        simpa using this
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (m * n) by positivity]
  have hwin := hwalk D.root.val D.root.isLt (PartialAssign.empty n) Xroot Yroot
    hroot_struct (by simp)
      (by rw [D.root_eq]; exact Set.subset_univ _) sdiff_disjoint sdiff_disjoint
  exact conjWidth_le_of_explorerWins hwin

/-! ### Threshold lemma and Theorem 3.3 -/

/-- For `n ≥ 32768 = 2 ^ 15`, `1441 * log₂ n + 2 ≤ n`. -/
theorem threshold_32768 {n : ℕ} (hn : 32768 ≤ n) :
    1441 * Real.logb 2 n + 2 ≤ (n : ℝ) := by
  have hn' : (32768 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogt : Real.log ((n : ℝ) / 32768) ≤ (n : ℝ) / 32768 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlogbt : Real.logb 2 ((n : ℝ) / 32768) ≤ 2 * ((n : ℝ) / 32768 - 1) := by
    rw [Real.logb, div_le_iff₀ (by positivity)]
    have hnn : 0 ≤ (n : ℝ) / 32768 - 1 := by linarith
    nlinarith
  have hsplit : Real.logb 2 (n : ℝ) = Real.logb 2 ((n : ℝ) / 32768) + 15 := by
    have h32768 : (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) := by norm_num
    have hmul : (n : ℝ) = ((n : ℝ) / 32768) * 32768 := by ring
    conv_lhs => rw [hmul]
    rw [Real.logb_mul (by positivity) (by norm_num), h32768, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  linarith

/-- **Theorem 3.3** (`paper.md:132-136`): for `m = n ^ 720` (`n ≥ 32768`) and any total search
problem `S ⊆ {0, 1}^n × O`,
`n ^ (w(S) / 4) ≤ tri-DAG(S ∘ IND_m^n) ≤ n ^ (1450 * w(S))`,
establishing `tri-DAG(S ∘ IND_m^n) = n ^ Θ(w(S))`. -/
theorem theorem_3_3 {n : ℕ} {O : Type*} (hn : 32768 ≤ n)
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S) :
    (n : ℝ) ^ ((conjWidth S : ℝ) / 4) ≤ (triDAG (composeInd (n ^ 720) S) : ℝ) ∧
      triDAG (composeInd (n ^ 720) S) ≤ n ^ (1450 * conjWidth S) := by
  have hm_pos : 0 < n ^ 720 := pow_pos (by omega) 720
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have htotal : IsTotal (composeInd (n ^ 720) S) := isTotal_composeInd hS
  have : Nonempty (Fin n → Fin (n ^ 720)) := ⟨fun _ => ⟨0, hm_pos⟩⟩
  have hne_rect : Nonempty (FDAG (Rectangles (Fin n → Fin (n ^ 720))
      (Fin n → Fin (n ^ 720) → Bool)) (composeInd (n ^ 720) S)) :=
    exists_rectDAG_of_isTotal_nonempty htotal
  have hne_tri : Nonempty (FDAG (Triangles (Fin n → Fin (n ^ 720))
      (Fin n → Fin (n ^ 720) → Bool)) (composeInd (n ^ 720) S)) :=
    ⟨hne_rect.some.monoFamily (rectangles_subset_triangles _ _)⟩
  constructor
  · obtain ⟨D, hDsize⟩ := exists_triDAG_eq hne_tri
    rw [← hDsize]
    by_cases hw0 : conjWidth S = 0
    · rw [hw0]
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
      exact_mod_cast D.size_pos
    · have hw1 : 1 ≤ conjWidth S := Nat.pos_of_ne_zero hw0
      have hwn : conjWidth S ≤ n := conjWidth_le_n hS
      by_cases hbig : (n : ℝ) ^ ((n : ℝ) / 4) ≤ (D.size : ℝ)
      · refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_).trans
          hbig
        have : (conjWidth S : ℝ) ≤ n := by exact_mod_cast hwn
        linarith
      · push Not at hbig
        have hDpos : (0 : ℝ) < D.size := by exact_mod_cast D.size_pos
        have hD1 : (1 : ℝ) ≤ D.size := by exact_mod_cast D.size_pos
        let k : ℝ := Real.logb 2 (100 * (D.size : ℝ))
        have hk2 : 2 ≤ k := by
          have h4 : (4 : ℝ) ≤ 100 * (D.size : ℝ) := by linarith
          calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
            _ ≤ Real.logb 2 (100 * (D.size : ℝ)) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
        have hk0 : 0 ≤ k := by linarith
        have h2k : (2 : ℝ) ^ (-k) = (100 * (D.size : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        have hsize_k : (D.size : ℝ) * (2 : ℝ) ^ (-k) ≤ 1 / 100 := by
          rw [h2k]
          have : (D.size : ℝ) * (100 * (D.size : ℝ))⁻¹ = 1 / 100 := by field_simp [hDpos.ne']
          linarith
        have hk_le_nlog : k ≤ (n : ℝ) * Real.logb 2 n := by
          have h100 : (100 : ℝ) * (D.size : ℝ) ≤ (n : ℝ) ^ n := by
            have h100_le : (100 : ℝ) ≤ (n : ℝ) ^ (3 * (n : ℝ) / 4) := by
              have h1 : (100 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]; exact_mod_cast (by omega : 100 ≤ n)
              exact h1.trans (Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (by omega : 1 ≤ n)) (by
                  have : (32768 : ℝ) ≤ n := by exact_mod_cast hn
                  linarith))
            calc (100 : ℝ) * (D.size : ℝ)
                ≤ (n : ℝ) ^ (3 * (n : ℝ) / 4) * (n : ℝ) ^ ((n : ℝ) / 4) :=
                  mul_le_mul h100_le hbig.le (by positivity) (by positivity)
              _ = (n : ℝ) ^ (3 * (n : ℝ) / 4 + (n : ℝ) / 4) := (Real.rpow_add hn0 _ _).symm
              _ = (n : ℝ) ^ n := by
                  rw [show 3 * (n : ℝ) / 4 + (n : ℝ) / 4 = (n : ℝ) by ring, Real.rpow_natCast]
          calc k = Real.logb 2 (100 * (D.size : ℝ)) := rfl
            _ ≤ Real.logb 2 ((n : ℝ) ^ n) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) h100
            _ = (n : ℝ) * Real.logb 2 n := by rw [Real.logb_pow]
        have hYbound :
            (2 * ((n ^ 720 : ℕ) : ℝ)) ^ (2 * n) * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k) := by
          have hthr := threshold_32768 hn
          have hlog2m : Real.logb 2 ((2 * ((n ^ 720 : ℕ) : ℝ)) ^ (2 * n)) =
              (2 * (n : ℝ)) * (1 + 720 * Real.logb 2 n) := by
            rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
              Real.logb_self_eq_one (by norm_num), Nat.cast_pow, Real.logb_pow]
            push_cast; ring
          have hbase : (2 * ((n ^ 720 : ℕ) : ℝ)) ^ (2 * n) =
              (2 : ℝ) ^ ((2 * (n : ℝ)) * (1 + 720 * Real.logb 2 n)) := by
            rw [← hlog2m, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          rw [hbase, ← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith
        have hm60 : n ^ 60 ≤ n ^ 720 := by
          have h720 : (720 : ℕ) = 60 * 12 := by decide
          rw [h720, pow_mul]
          exact Nat.le_self_pow (by decide) (n ^ 60)
        have hwidth := conjWidth_le_of_triDAG hn2 hm60 hk0 hYbound D hsize_k
        have hlogm : Real.logb 2 ((n ^ 720 : ℕ) : ℝ) = 720 * Real.logb 2 n := by
          rw [Nat.cast_pow, Real.logb_pow]; ring
        have hfloor_le : (Nat.floor (120 * (k + 2) / Real.logb 2 ((n ^ 720 : ℕ) : ℝ)) : ℝ) ≤
            120 * (k + 2) / Real.logb 2 ((n ^ 720 : ℕ) : ℝ) :=
          Nat.floor_le (by rw [hlogm]; positivity)
        have hw_k : (conjWidth S : ℝ) * Real.logb 2 n ≤ k := by
          have hw_r : (conjWidth S : ℝ) ≤ 3 * (120 * (k + 2) / (720 * Real.logb 2 n)) := by
            have h1 : (conjWidth S : ℝ) ≤
                3 * (Nat.floor (120 * (k + 2) / Real.logb 2 ((n ^ 720 : ℕ) : ℝ)) : ℝ) := by
              exact_mod_cast hwidth
            rw [hlogm] at h1 hfloor_le
            linarith
          have hsimp : 3 * (120 * (k + 2) / (720 * Real.logb 2 n)) =
              (k + 2) / (2 * Real.logb 2 n) := by
            field_simp [hlogn_pos.ne']; ring
          rw [hsimp, le_div_iff₀ (by positivity)] at hw_r
          linarith
        have hnw : (n : ℝ) ^ (conjWidth S : ℝ) ≤ 100 * (D.size : ℝ) := by
          have h1' : (2 : ℝ) ^ (Real.logb 2 n * (conjWidth S : ℝ)) ≤ (2 : ℝ) ^ k := by
            rw [mul_comm]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_k
          have h2 : (2 : ℝ) ^ k = 100 * (D.size : ℝ) :=
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn0, h2]
            at h1'
          exact h1'
        have h100_le : (100 : ℝ) ≤ (n : ℝ) ^ (3 * (conjWidth S : ℝ) / 4) := by
          have hbase : (100 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
            have hn10 : (2 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) := by
              have : (32768 : ℝ) ≤ n := by exact_mod_cast hn
              linarith [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
            have h1 := Real.rpow_le_rpow (by positivity) hn10 (by norm_num : (0 : ℝ) ≤ 3 / 4)
            have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have h128 : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            exact h128.trans (h2.trans h1)
          have hw1' : (1 : ℝ) ≤ (conjWidth S : ℝ) := by exact_mod_cast hw1
          exact hbase.trans (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
        have hsplit : (n : ℝ) ^ ((conjWidth S : ℝ) / 4) *
            (n : ℝ) ^ (3 * (conjWidth S : ℝ) / 4) = (n : ℝ) ^ (conjWidth S : ℝ) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        have hprod : (100 : ℝ) * (n : ℝ) ^ ((conjWidth S : ℝ) / 4) ≤ 100 * (D.size : ℝ) := by
          calc (100 : ℝ) * (n : ℝ) ^ ((conjWidth S : ℝ) / 4)
              ≤ (n : ℝ) ^ (3 * (conjWidth S : ℝ) / 4) * (n : ℝ) ^ ((conjWidth S : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right h100_le (by positivity)
            _ = (n : ℝ) ^ (conjWidth S : ℝ) := by rw [mul_comm, hsplit]
            _ ≤ 100 * (D.size : ℝ) := hnw
        linarith
  · -- Upper bound via `triDAG_le_rectDAG` + `rectDAG_composeInd_le_raw`.
    refine (triDAG_le_rectDAG hne_rect).trans ?_
    have hraw := rectDAG_composeInd_le_raw hm_pos hS
    by_cases hw0 : conjWidth S = 0
    · simp only [hw0, ↓reduceIte, mul_zero, pow_zero] at hraw ⊢
      exact hraw
    · simp only [hw0, ↓reduceIte] at hraw
      have hw1 : 1 ≤ conjWidth S := Nat.pos_of_ne_zero hw0
      refine hraw.trans ?_
      have h2n1 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      have h3 : 3 ≤ n := by omega
      calc (2 * n + 1) ^ conjWidth S * (n ^ 720) ^ conjWidth S * (3 * n ^ 720)
          ≤ (n ^ 2) ^ conjWidth S * (n ^ 720) ^ conjWidth S * (n * n ^ 720) := by
            gcongr
        _ = n ^ (2 * conjWidth S + 720 * conjWidth S + 1 + 720) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ', ← pow_add]
        _ ≤ n ^ (1450 * conjWidth S) :=
            Nat.pow_le_pow_right (by omega) (by omega)

end Papers.toc_v016a013
