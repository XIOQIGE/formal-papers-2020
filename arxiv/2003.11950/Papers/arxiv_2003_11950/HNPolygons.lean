module

public import Papers.arxiv_2003_11950.HNFiltration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Harder–Narasimhan Polygons

Formalization of Section 7 (`HN polygons`, items `(7.1)`–`(7.3)`) of Jonathan Pottharst,
*Harder–Narasimhan theory* (`arXiv:2003.11950v1`).

## Main declarations

- `Papers.arxiv_2003_11950.ratIcc`,
  `Papers.arxiv_2003_11950.IsConcaveOnRatIcc`,
  `Papers.arxiv_2003_11950.evalConcavePolygon`: rational intervals `[a, b]_ℚ`, concavity on
  rational intervals with values in `SlopeSpace V`, and concave piecewise-linear polygon
  evaluation `(7.1)`.
- `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_zero`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_objRank`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_step_eq`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_step_restrict`: the Harder–Narasimhan
  polygon of a nonzero object, its endpoint and breakpoint values, and restriction to HN
  filtration steps `(7.2)`.
- `Papers.arxiv_2003_11950.HNCategoryData.deg_le_hnPolygon_objRank`,
  `Papers.arxiv_2003_11950.HNCategoryData.step_le_and_le_step_of_deg_eq_hnPolygon`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_upper_convex_hull_le`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_eq_convex_comb_steps`,
  `Papers.arxiv_2003_11950.HNCategoryData.hnPolygon_le_of_subobject`: subobject endpoint
  inequality, equality characterization, upper convex hull property, and polygon monotonicity
  under subobjects `(7.3)`.

## Source correspondence

Corresponds to `HN.tex` (`arXiv:2003.11950v1`), Section 7:

- `(7.1)`: `ratIcc`, `IsConcaveOnRatIcc`, `cumWidth`, `totalWidth`, `evalConcavePolygon`,
  `isConcaveOnRatIcc_evalConcavePolygon`.
- `(7.2)`: `hnFiltrationPolygon`, `HNCategoryData.hnPolygon`, `HNCategoryData.hnPolygon_zero`,
  `HNCategoryData.hnPolygon_objRank`, `HNCategoryData.hnPolygon_step_eq`,
  `HNCategoryData.hnPolygon_step_restrict`.
- `(7.3)`: `HNCategoryData.deg_le_hnPolygon_objRank` (`(7.3)(a)`),
  `HNCategoryData.step_le_and_le_step_of_deg_eq_hnPolygon` (`(7.3)(b)`),
  `HNCategoryData.hnPolygon_upper_convex_hull_le` and
  `HNCategoryData.hnPolygon_eq_convex_comb_steps` (`(7.3)(c)`),
  `HNCategoryData.hnPolygon_le_of_subobject` (`(7.3)(d)`).
-/

@[expose] public section

namespace Papers.arxiv_2003_11950

open CategoryTheory CategoryTheory.Limits TauCeti

noncomputable section

/-! ### Section 7.1: Rational intervals and piecewise-linear concave polygons -/

section ConcavePolygons

/-- The closed rational interval `[a, b]_ℚ = {x : ℚ | a ≤ x ∧ x ≤ b}` `(7.1)`. -/
def ratIcc (a b : ℚ) : Set ℚ := Set.Icc a b

theorem ratIcc_def (a b : ℚ) : ratIcc a b = Set.Icc a b := rfl

@[simp] theorem mem_ratIcc {a b x : ℚ} : x ∈ ratIcc a b ↔ a ≤ x ∧ x ≤ b := Iff.rfl

/-- Concavity of a function `f : ℚ → SlopeSpace V` on `[a, b]_ℚ` `(7.1)`. -/
def IsConcaveOnRatIcc {V : Type*} [AddCommGroup V] [LinearOrder V]
    (a b : ℚ) (f : ℚ → SlopeSpace V) : Prop :=
  ∀ ⦃x y : ℚ⦄, x ∈ ratIcc a b → y ∈ ratIcc a b → ∀ ⦃t : ℚ⦄, 0 ≤ t → t ≤ 1 →
    (1 - t) • f x + t • f y ≤ f ((1 - t) * x + t * y)

theorem isConcaveOnRatIcc_def {V : Type*} [AddCommGroup V] [LinearOrder V]
    (a b : ℚ) (f : ℚ → SlopeSpace V) :
    IsConcaveOnRatIcc a b f ↔
      ∀ ⦃x y : ℚ⦄, x ∈ ratIcc a b → y ∈ ratIcc a b → ∀ ⦃t : ℚ⦄, 0 ≤ t → t ≤ 1 →
        (1 - t) • f x + t • f y ≤ f ((1 - t) * x + t * y) := Iff.rfl

/-- If `f` is concave on `[a, b]_ℚ` and `u ≤ f x₁`, `v ≤ f x₂` for `x₁ ≤ x ≤ x₂` in `[a, b]_ℚ`,
then the affine segment joining `(x₁, u)` and `(x₂, v)` lies below `f x`. -/
theorem IsConcaveOnRatIcc.affine_le {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] {a b : ℚ} {f : ℚ → SlopeSpace V} (hf : IsConcaveOnRatIcc a b f)
    {x₁ x₂ x : ℚ} (hx₁ : x₁ ∈ ratIcc a b) (hx₂ : x₂ ∈ ratIcc a b)
    (hle₁ : x₁ ≤ x) (hle₂ : x ≤ x₂) {u v : SlopeSpace V} (hu : u ≤ f x₁) (hv : v ≤ f x₂)
    {s : SlopeSpace V} (hs : (x₂ - x₁) • s = v - u) :
    u + (x - x₁) • s ≤ f x := by
  rcases eq_or_lt_of_le (hle₁.trans hle₂) with h12 | hlt
  · have hx_eq : x = x₁ := le_antisymm (h12 ▸ hle₂) hle₁; subst hx_eq; simpa using hu
  · have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    let t : ℚ := (x - x₁) / (x₂ - x₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle₁) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hle₂ x₁)
    have hconv : (1 - t) * x₁ + t * x₂ = x := by dsimp [t]; field_simp [hpos.ne']; ring
    have haff : u + (x - x₁) • s = (1 - t) • u + t • v := by
      have hts : (x - x₁) • s = t • ((x₂ - x₁) • s) := by
        dsimp [t]; rw [← mul_smul, div_mul_cancel₀ _ hpos.ne']
      rw [hts, hs, sub_smul, one_smul, smul_sub]; abel
    rw [haff, ← hconv]
    exact (add_le_add (smul_le_smul_of_nonneg_left hu (sub_nonneg.mpr ht1))
      (smul_le_smul_of_nonneg_left hv ht0)).trans (hf hx₁ hx₂ ht0 ht1)

/-- Jensen inequality for a concave function on `[a, b]_ℚ` over a finite rational convex
combination. -/
theorem IsConcaveOnRatIcc.sum_smul_le {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] {a b : ℚ} {f : ℚ → SlopeSpace V} (hf : IsConcaveOnRatIcc a b f) :
    ∀ {m : ℕ} (x : Fin m → ℚ) (w : Fin m → ℚ),
      (∀ i, x i ∈ ratIcc a b) → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∑ i, w i • f (x i) ≤ f (∑ i, w i * x i)
  | 0, _, _, _, _, hw1 => by simp at hw1
  | m + 1, x, w, hx, hw0, hw1 => by
    let wLast := w (Fin.last m)
    have hsum_cast : (∑ i : Fin m, w i.castSucc) + wLast = 1 := by
      rw [← hw1, Fin.sum_univ_castSucc]
    have hwLast1 : wLast ≤ 1 := by
      have h0 : 0 ≤ ∑ i : Fin m, w i.castSucc := Finset.sum_nonneg fun i _ ↦ hw0 i.castSucc
      linarith
    rcases eq_or_lt_of_le hwLast1 with h1 | hlt1
    · have hw_zero : ∀ i : Fin m, w i.castSucc = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun (j : Fin m) _ ↦ hw0 j.castSucc).mp
          (by linarith) i (Finset.mem_univ i)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hs1 : ∑ i : Fin m, w i.castSucc • f (x i.castSucc) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hw_zero i, zero_smul]
      have hs2 : ∑ i : Fin m, w i.castSucc * x i.castSucc = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hw_zero i, zero_mul]
      change _ + wLast • f (x (Fin.last m)) ≤ f (_ + wLast * x (Fin.last m))
      rw [hs1, hs2, h1, zero_add, zero_add, one_smul, one_mul]
    · let s : ℚ := 1 - wLast
      have hs_pos : 0 < s := sub_pos.mpr hlt1
      let w' : Fin m → ℚ := fun i ↦ w i.castSucc / s
      have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ div_nonneg (hw0 i.castSucc) hs_pos.le
      have hw'1 : ∑ i : Fin m, w' i = 1 := by
        dsimp [w']; simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, mul_inv_eq_iff_eq_mul₀ hs_pos.ne', one_mul]; linarith
      let xBar : ℚ := ∑ i : Fin m, w' i * x i.castSucc
      have hxBar_mem : xBar ∈ ratIcc a b := ⟨by
        calc a = ∑ i : Fin m, w' i * a := by rw [← Finset.sum_mul, hw'1, one_mul]
          _ ≤ xBar := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hx i.castSucc).1 (hw'0 i), by
        calc xBar ≤ ∑ i : Fin m, w' i * b := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hx i.castSucc).2 (hw'0 i)
          _ = b := by rw [← Finset.sum_mul, hw'1, one_mul]⟩
      have hih := hf.sum_smul_le (fun i : Fin m ↦ x i.castSucc) w'
        (fun i ↦ hx i.castSucc) hw'0 hw'1
      have hdecomp_f : ∑ i : Fin (m + 1), w i • f (x i) =
          (1 - wLast) • ∑ i : Fin m, w' i • f (x i.castSucc) + wLast • f (x (Fin.last m)) := by
        rw [Fin.sum_univ_castSucc, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [w', s]; rw [← mul_smul, mul_div_cancel₀ _ hs_pos.ne']
      have hdecomp_x : ∑ i : Fin (m + 1), w i * x i =
          (1 - wLast) * xBar + wLast * x (Fin.last m) := by
        rw [Fin.sum_univ_castSucc]; dsimp [xBar]; rw [Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [w', s]; rw [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne']
      rw [hdecomp_f, hdecomp_x]
      exact (add_le_add (smul_le_smul_of_nonneg_left hih hs_pos.le) le_rfl).trans
        (hf hxBar_mem (hx (Fin.last m)) (hw0 (Fin.last m)) hwLast1)

lemma filter_lt_succ {k j : ℕ} (hj : j < k) :
    Finset.univ.filter (fun i : Fin k ↦ i.1 < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin k ↦ i.1 < j)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

lemma sum_filter_lt_eq {M : Type*} [AddCommMonoid M] {k j : ℕ} (hj : j ≤ k)
    (f : Fin k → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), f i =
      ∑ i : Fin j, f ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩ :=
  (Finset.sum_bij (fun (i : Fin j) _ ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩ : Fin k))
    (fun i _ ↦ by simp [i.2]) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Cumulative horizontal width `∑_{i < j} w i` of the first `j` segments. -/
def cumWidth {k : ℕ} (w : Fin k → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), w i

/-- Total horizontal width `∑_{i} w i` of all `k` segments. -/
def totalWidth {k : ℕ} (w : Fin k → ℕ) : ℕ := ∑ i : Fin k, w i

theorem totalWidth_def {k : ℕ} (w : Fin k → ℕ) : totalWidth w = ∑ i : Fin k, w i := rfl

@[simp] theorem cumWidth_zero {k : ℕ} (w : Fin k → ℕ) : cumWidth w 0 = 0 := by simp [cumWidth]

theorem cumWidth_succ {k : ℕ} (w : Fin k → ℕ) {j : ℕ} (hj : j < k) :
    cumWidth w (j + 1) = cumWidth w j + w ⟨j, hj⟩ := by
  dsimp [cumWidth]; rw [filter_lt_succ hj, Finset.sum_insert (by simp), add_comm]

theorem cumWidth_eq_totalWidth {k : ℕ} (w : Fin k → ℕ) {j : ℕ} (hk : k ≤ j) :
    cumWidth w j = totalWidth w := by
  dsimp [cumWidth, totalWidth]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Nat.lt_of_lt_of_le i.2 hk

theorem cumWidth_mono {k : ℕ} (w : Fin k → ℕ) : Monotone (cumWidth w) := fun _ _ hab ↦ by
  dsimp [cumWidth]; refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

/-- Evaluation at `x : ℚ` of the piecewise-linear concave polygon starting at `(0, 0)` with
segment widths `w : Fin k → ℕ` and slopes `μ : Fin k → SlopeSpace V` `(7.1)`. -/
def evalConcavePolygon {V : Type*} [AddCommGroup V]
    {k : ℕ} (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V) (x : ℚ) : SlopeSpace V :=
  ∑ i : Fin k, max (0 : ℚ) (min (x - (cumWidth w i.1 : ℚ)) (w i : ℚ)) • μ i

@[simp]
theorem evalConcavePolygon_zero {V : Type*} [AddCommGroup V]
    {k : ℕ} (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V) :
    evalConcavePolygon w μ 0 = 0 := by
  dsimp [evalConcavePolygon]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : (0 : ℚ) - (cumWidth w i.1 : ℚ) ≤ 0 := sub_nonpos.mpr (Nat.cast_nonneg _)
  rw [max_eq_left ((min_le_left _ _).trans h1), zero_smul]

theorem evalConcavePolygon_cumWidth {V : Type*} [AddCommGroup V]
    {k : ℕ} (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V) (j : ℕ) :
    evalConcavePolygon w μ (cumWidth w j : ℚ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), (w i : ℚ) • μ i := by
  dsimp [evalConcavePolygon]; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i.1 < j
  · simp only [hij, ↓reduceIte]
    have hsucc := cumWidth_mono w (Nat.succ_le_of_lt hij); rw [cumWidth_succ w i.2] at hsucc
    have hq : (cumWidth w i.1 : ℚ) + (w i : ℚ) ≤ (cumWidth w j : ℚ) := by exact_mod_cast hsucc
    rw [min_eq_right (by linarith), max_eq_right (Nat.cast_nonneg _)]
  · simp only [hij, ↓reduceIte]
    have hq : (cumWidth w j : ℚ) ≤ (cumWidth w i.1 : ℚ) := by
      exact_mod_cast cumWidth_mono w (Nat.le_of_not_gt hij)
    rw [max_eq_left ((min_le_left _ _).trans (by linarith)), zero_smul]

theorem evalConcavePolygon_totalWidth {V : Type*} [AddCommGroup V]
    {k : ℕ} (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V) :
    evalConcavePolygon w μ (totalWidth w : ℚ) = ∑ i : Fin k, (w i : ℚ) • μ i := by
  rw [← cumWidth_eq_totalWidth w le_rfl, evalConcavePolygon_cumWidth]; congr 1; ext i; simp

theorem evalConcavePolygon_segment {V : Type*} [AddCommGroup V]
    {k : ℕ} (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V)
    (i : Fin k) {x : ℚ} (hx₁ : (cumWidth w i.1 : ℚ) ≤ x)
    (hx₂ : x ≤ (cumWidth w (i.1 + 1) : ℚ)) :
    evalConcavePolygon w μ x =
      evalConcavePolygon w μ (cumWidth w i.1 : ℚ) + (x - (cumWidth w i.1 : ℚ)) • μ i := by
  rw [evalConcavePolygon_cumWidth]; dsimp [evalConcavePolygon]
  rw [Finset.sum_filter, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_insert (Finset.notMem_erase i _), Finset.sum_insert (Finset.notMem_erase i _)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]; rw [add_comm]; congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_erase, ne_eq, Fin.ext_iff] at hj
    by_cases hji : j.1 < i.1
    · simp only [hji, ↓reduceIte]
      have hsucc := cumWidth_mono w (Nat.succ_le_of_lt hji); rw [cumWidth_succ w j.2] at hsucc
      have hq : (cumWidth w j.1 : ℚ) + (w j : ℚ) ≤ (cumWidth w i.1 : ℚ) := by exact_mod_cast hsucc
      rw [min_eq_right (by linarith), max_eq_right (Nat.cast_nonneg _)]
    · simp only [hji, ↓reduceIte]
      have hq : (cumWidth w (i.1 + 1) : ℚ) ≤ (cumWidth w j.1 : ℚ) := by
        exact_mod_cast cumWidth_mono w (by omega)
      rw [max_eq_left ((min_le_left _ _).trans (by linarith)), zero_smul]
  · have hsucc_eq : (cumWidth w (i.1 + 1) : ℚ) = (cumWidth w i.1 : ℚ) + (w i : ℚ) := by
      rw [cumWidth_succ w i.2]; push_cast; rfl
    rw [min_eq_left (by linarith), max_eq_right (sub_nonneg.mpr hx₁)]

private lemma overlap_eq_min_sub_min {a b x : ℚ} (hab : a ≤ b) :
    max (0 : ℚ) (min (x - a) (b - a)) = min x b - min x a := by
  rcases le_total x a with hxa | hax
  · rw [min_eq_left hxa, min_eq_left (hxa.trans hab), sub_self,
      max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hxa))]
  · rw [min_eq_right hax]
    rcases le_total x b with hxb | hbx
    · rw [min_eq_left hxb, min_eq_left (sub_le_sub_right hxb a), max_eq_right (sub_nonneg.mpr hax)]
    · rw [min_eq_right hbx, min_eq_right (sub_le_sub_right hbx a),
        max_eq_right (sub_nonneg.mpr hab)]

private lemma sum_overlap_eq_min {k : ℕ} (w : Fin k → ℕ) {x : ℚ} (hx0 : 0 ≤ x) :
    ∀ j ≤ k, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j),
      max (0 : ℚ) (min (x - (cumWidth w i.1 : ℚ)) (w i : ℚ)) = min x (cumWidth w j : ℚ)
  | 0, _ => by simp [cumWidth_zero, min_eq_right hx0]
  | j + 1, hj => by
    rw [filter_lt_succ hj, Finset.sum_insert (by simp),
      sum_overlap_eq_min w hx0 j (Nat.le_of_succ_le hj)]
    have hsucc : (cumWidth w (j + 1) : ℚ) = (cumWidth w j : ℚ) + (w ⟨j, hj⟩ : ℚ) := by
      rw [cumWidth_succ w hj]; push_cast; rfl
    have hab : (cumWidth w j : ℚ) ≤ (cumWidth w (j + 1) : ℚ) := by
      linarith [show (0 : ℚ) ≤ (w ⟨j, hj⟩ : ℚ) from Nat.cast_nonneg _]
    have hov := overlap_eq_min_sub_min (x := x) hab
    rw [show (cumWidth w (j + 1) : ℚ) - (cumWidth w j : ℚ) = (w ⟨j, hj⟩ : ℚ) by linarith] at hov
    change max (0 : ℚ) (min (x - (cumWidth w j : ℚ)) (w ⟨j, hj⟩ : ℚ)) +
      min x (cumWidth w j : ℚ) = min x (cumWidth w (j + 1) : ℚ)
    rw [hov, sub_add_cancel]

lemma sum_overlap_eq_self {k : ℕ} (w : Fin k → ℕ) {x : ℚ}
    (hx : x ∈ ratIcc 0 (totalWidth w : ℚ)) :
    ∑ i : Fin k, max (0 : ℚ) (min (x - (cumWidth w i.1 : ℚ)) (w i : ℚ)) = x := by
  have hfull := sum_overlap_eq_min w hx.1 k le_rfl
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.1 < k) = Finset.univ := by ext i; simp
  rw [hfilt, cumWidth_eq_totalWidth w le_rfl, min_eq_left hx.2] at hfull; exact hfull

lemma exists_segment_of_mem_ratIcc {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) {x : ℚ}
    (hx : x ∈ ratIcc 0 (totalWidth w : ℚ)) :
    ∃ i : Fin k, (cumWidth w i.1 : ℚ) ≤ x ∧ x ≤ (cumWidth w (i.1 + 1) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hfind : ∀ n ≤ m,
      (∃ r : Fin (m + 1), r.1 < n ∧ (cumWidth w r.1 : ℚ) ≤ x ∧
        x ≤ (cumWidth w (r.1 + 1) : ℚ)) ∨ (cumWidth w n : ℚ) ≤ x := by
    intro n; induction n with
    | zero => intro _; exact Or.inr (by simp [hx.1])
    | succ n ih =>
      intro hn1; rcases ih (Nat.le_of_succ_le hn1) with ⟨r, hrn, h1, h2⟩ | hnx
      · exact Or.inl ⟨r, Nat.lt_succ_of_lt hrn, h1, h2⟩
      · rcases le_total x (cumWidth w (n + 1) : ℚ) with hx1 | h1x
        · exact Or.inl ⟨⟨n, by omega⟩, Nat.lt_succ_self n, hnx, hx1⟩
        · exact Or.inr h1x
  rcases hfind m le_rfl with ⟨r, _, h1, h2⟩ | hmx
  · exact ⟨r, h1, h2⟩
  · refine ⟨Fin.last m, hmx, ?_⟩
    have hcw_eq : (cumWidth w (m + 1) : ℚ) = (totalWidth w : ℚ) := by
      rw [cumWidth_eq_totalWidth w le_rfl]
    exact hcw_eq ▸ hx.2

private lemma min_rat_concave (c : ℚ) {x y t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * min x c + t * min y c ≤ min ((1 - t) * x + t * y) c :=
  le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left x c) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (min_le_left y c) ht0))
    (calc (1 - t) * min x c + t * min y c ≤ (1 - t) * c + t * c :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right x c) (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left (min_le_right y c) ht0)
        _ = c := by ring)

private lemma abel_sum_evalConcavePolygon {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] :
    ∀ (m : ℕ) (w : Fin (m + 1) → ℕ) (μ : Fin (m + 1) → SlopeSpace V) {x : ℚ},
      0 ≤ x →
      evalConcavePolygon w μ x =
        (min x (cumWidth w (m + 1) : ℚ)) • μ (Fin.last m) +
          ∑ i : Fin m, (min x (cumWidth w (i.1 + 1) : ℚ)) • (μ i.castSucc - μ i.succ)
  | 0, w, μ, x, hx => by
    dsimp [evalConcavePolygon]
    rw [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have h1 : (cumWidth w 1 : ℚ) = (cumWidth w 0 : ℚ) + (w 0 : ℚ) := by
      rw [cumWidth_succ w Nat.one_pos]; push_cast; rfl
    have hab : (cumWidth w 0 : ℚ) ≤ (cumWidth w 1 : ℚ) := by
      linarith [show (0 : ℚ) ≤ (w 0 : ℚ) from Nat.cast_nonneg _]
    have hov := overlap_eq_min_sub_min (x := x) hab
    rw [cumWidth_zero, Nat.cast_zero, min_eq_right hx, sub_zero,
      show (cumWidth w 1 : ℚ) - 0 = (w 0 : ℚ) by simpa using h1] at hov
    simp only [Fin.default_eq_zero, Fin.val_zero, cumWidth_zero, Nat.cast_zero, hov, sub_zero]
  | m + 1, w, μ, x, hx => by
    let w' : Fin (m + 1) → ℕ := fun i ↦ w i.castSucc
    let μ' : Fin (m + 1) → SlopeSpace V := fun i ↦ μ i.castSucc
    have hcw : ∀ j : ℕ, j ≤ m + 1 → cumWidth w' j = cumWidth w j := fun j hj ↦ by
      dsimp [cumWidth, w']; rw [sum_filter_lt_eq hj, sum_filter_lt_eq (Nat.le_succ_of_le hj)]; rfl
    have hsplit : evalConcavePolygon w μ x = evalConcavePolygon w' μ' x +
        max (0 : ℚ) (min (x - (cumWidth w (m + 1) : ℚ)) (w (Fin.last (m + 1)) : ℚ)) •
          μ (Fin.last (m + 1)) := by
      dsimp [evalConcavePolygon, w', μ']; rw [Fin.sum_univ_castSucc]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc, hcw i.1 (Nat.le_of_lt i.2)]
    have hih := abel_sum_evalConcavePolygon m w' μ' hx
    have hsucc : (cumWidth w (m + 2) : ℚ) =
        (cumWidth w (m + 1) : ℚ) + (w (Fin.last (m + 1)) : ℚ) := by
      rw [cumWidth_succ w (Nat.lt_succ_self (m + 1))]; push_cast; rfl
    have hab : (cumWidth w (m + 1) : ℚ) ≤ (cumWidth w (m + 2) : ℚ) := by
      linarith [show (0 : ℚ) ≤ (w (Fin.last (m + 1)) : ℚ) from Nat.cast_nonneg _]
    have hov := overlap_eq_min_sub_min (x := x) hab
    rw [show (cumWidth w (m + 2) : ℚ) - (cumWidth w (m + 1) : ℚ) =
      (w (Fin.last (m + 1)) : ℚ) by linarith] at hov
    rw [hsplit, hih, hov, hcw (m + 1) le_rfl, Fin.sum_univ_castSucc]
    have hlast_eq : μ' (Fin.last m) = μ (Fin.castSucc (Fin.last m)) := rfl
    rw [hlast_eq]
    have hsum_eq :
        ∑ i : Fin m, (min x (cumWidth w' (i.1 + 1) : ℚ)) • (μ' i.castSucc - μ' i.succ) =
          ∑ i : Fin m, (min x (cumWidth w (i.1 + 1) : ℚ)) •
            (μ i.castSucc.castSucc - μ i.castSucc.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hcw (i.1 + 1) (Nat.le_succ_of_le (Nat.succ_le_of_lt i.2))]; rfl
    rw [hsum_eq]; rw [Fin.val_last] at *
    simp only [Fin.val_castSucc, Fin.succ_last]; rw [smul_sub]
    generalize (min x (cumWidth w (m + 1) : ℚ)) = c1, (min x (cumWidth w (m + 2) : ℚ)) = c2,
      (∑ i : Fin m, (min x (cumWidth w (i.1 + 1) : ℚ)) •
        (μ i.castSucc.castSucc - μ i.castSucc.succ)) = S
    rw [sub_smul]; abel

/-- Every polygon with antitone slopes `μ` is concave on `[0, totalWidth w]_ℚ` `(7.1)`. -/
theorem isConcaveOnRatIcc_evalConcavePolygon {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] {k : ℕ} (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V)
    (hanti : Antitone μ) :
    IsConcaveOnRatIcc 0 (totalWidth w : ℚ) (evalConcavePolygon w μ) := by
  cases k with
  | zero => intro x y _ _ t _ _; simp [evalConcavePolygon]
  | succ m =>
    intro x y hx hy t ht0 ht1
    have hxy0 : 0 ≤ (1 - t) * x + t * y :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hx.1) (mul_nonneg ht0 hy.1)
    have hcw_eq : (cumWidth w (m + 1) : ℚ) = (totalWidth w : ℚ) := by
      rw [cumWidth_eq_totalWidth w le_rfl]
    have hxy_le : (1 - t) * x + t * y ≤ (totalWidth w : ℚ) := by
      calc (1 - t) * x + t * y ≤ (1 - t) * (totalWidth w : ℚ) + t * (totalWidth w : ℚ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht1))
              (mul_le_mul_of_nonneg_left hy.2 ht0)
        _ = (totalWidth w : ℚ) := by ring
    rw [abel_sum_evalConcavePolygon m w μ hx.1, abel_sum_evalConcavePolygon m w μ hy.1,
      abel_sum_evalConcavePolygon m w μ hxy0, min_eq_left (hcw_eq ▸ hx.2),
      min_eq_left (hcw_eq ▸ hy.2), min_eq_left (hcw_eq ▸ hxy_le)]
    have hlin : (1 - t) • (x • μ (Fin.last m)) + t • (y • μ (Fin.last m)) =
        ((1 - t) * x + t * y) • μ (Fin.last m) := by rw [← mul_smul, ← mul_smul, ← add_smul]
    rw [smul_add, smul_add, add_add_add_comm, hlin, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    have hdiff_nonneg : (0 : SlopeSpace V) ≤ μ i.castSucc - μ i.succ :=
      sub_nonneg.mpr (hanti (Fin.castSucc_le_succ i))
    calc (1 - t) • ((min x (cumWidth w (i.1 + 1) : ℚ)) • (μ i.castSucc - μ i.succ)) +
          t • ((min y (cumWidth w (i.1 + 1) : ℚ)) • (μ i.castSucc - μ i.succ))
        = ((1 - t) * min x (cumWidth w (i.1 + 1) : ℚ) +
            t * min y (cumWidth w (i.1 + 1) : ℚ)) • (μ i.castSucc - μ i.succ) := by
          rw [← mul_smul, ← mul_smul, ← add_smul]
      _ ≤ (min ((1 - t) * x + t * y) (cumWidth w (i.1 + 1) : ℚ)) • (μ i.castSucc - μ i.succ) :=
          smul_le_smul_of_nonneg_right
            (min_rat_concave (cumWidth w (i.1 + 1) : ℚ) ht0 ht1) hdiff_nonneg

/-- Restricting a polygon to its first `m ≤ k` segments agrees with the prefix polygon on
`x ≤ cumWidth w m` `(7.2)`. -/
theorem evalConcavePolygon_take_prefix {V : Type*} [AddCommGroup V]
    {k m : ℕ} (hm : m ≤ k) (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V)
    {x : ℚ} (hx : x ≤ (cumWidth w m : ℚ)) :
    evalConcavePolygon (fun i : Fin m ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)
      (fun i : Fin m ↦ μ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) x =
      evalConcavePolygon w μ x := by
  let w' : Fin m → ℕ := fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  have hcw : ∀ j : ℕ, j ≤ m → cumWidth w' j = cumWidth w j := fun j hj ↦ by
    dsimp [cumWidth, w']; rw [sum_filter_lt_eq hj, sum_filter_lt_eq (hj.trans hm)]
  have h1 : evalConcavePolygon w' (fun i : Fin m ↦ μ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m),
        max (0 : ℚ) (min (x - (cumWidth w i.1 : ℚ)) (w i : ℚ)) • μ i := by
    dsimp [evalConcavePolygon]
    rw [sum_filter_lt_eq hm (fun i : Fin k ↦
      max (0 : ℚ) (min (x - (cumWidth w i.1 : ℚ)) (w i : ℚ)) • μ i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcw i.1 (Nat.le_of_lt i.2)]
  rw [h1, Finset.sum_filter]; dsimp [evalConcavePolygon]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · have hcw_le : (cumWidth w m : ℚ) ≤ (cumWidth w i.1 : ℚ) := by
      exact_mod_cast cumWidth_mono w (Nat.le_of_not_gt hi)
    rw [max_eq_left ((min_le_left _ _).trans (by linarith)), zero_smul]

/-- Concatenating two polygons `(w₁, μ₁)` and `(w₂, μ₂)` agrees with `(w₁, μ₁)` on `x ≤ W₁` and
with `(w₂, μ₂)` shifted by `(W₁, evalConcavePolygon w₁ μ₁ W₁)` on `W₁ ≤ x` `(7.6)(b)`. -/
theorem evalConcavePolygon_concat {V : Type*} [AddCommGroup V]
    {k₁ k₂ : ℕ} (w₁ : Fin k₁ → ℕ) (μ₁ : Fin k₁ → SlopeSpace V)
    (w₂ : Fin k₂ → ℕ) (μ₂ : Fin k₂ → SlopeSpace V) (x : ℚ) :
    evalConcavePolygon (Fin.append w₁ w₂) (Fin.append μ₁ μ₂) x =
      if x ≤ (totalWidth w₁ : ℚ) then evalConcavePolygon w₁ μ₁ x
      else evalConcavePolygon w₂ μ₂ (x - (totalWidth w₁ : ℚ)) +
        evalConcavePolygon w₁ μ₁ (totalWidth w₁ : ℚ) := by
  have hcw_left : ∀ j : ℕ, j ≤ k₁ → cumWidth (Fin.append w₁ w₂) j = cumWidth w₁ j := fun j hj ↦ by
    dsimp [cumWidth]; rw [sum_filter_lt_eq (hj.trans (Nat.le_add_right _ _)), sum_filter_lt_eq hj]
    exact Finset.sum_congr rfl fun (i : Fin j) _ ↦
      Fin.append_left w₁ w₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩
  have hcw_right : ∀ j : ℕ, j ≤ k₂ →
      cumWidth (Fin.append w₁ w₂) (k₁ + j) = totalWidth w₁ + cumWidth w₂ j := fun j hj ↦ by
    induction j with
    | zero =>
      rw [Nat.add_zero, hcw_left k₁ le_rfl, cumWidth_eq_totalWidth w₁ le_rfl, cumWidth_zero,
        add_zero]
    | succ j ih =>
      rw [← Nat.add_assoc, cumWidth_succ (Fin.append w₁ w₂) (by omega), ih (Nat.le_of_succ_le hj),
        cumWidth_succ w₂ hj, add_assoc]; congr 1
      have hidx : (⟨k₁ + j, by omega⟩ : Fin (k₁ + k₂)) = Fin.natAdd k₁ ⟨j, hj⟩ := by ext; rfl
      rw [hidx, Fin.append_right]
  dsimp [evalConcavePolygon]; rw [Fin.sum_univ_add]
  have hpart₁ :
      ∑ i : Fin k₁, max (0 : ℚ) (min (x - (cumWidth (Fin.append w₁ w₂) (Fin.castAdd k₂ i).1 : ℚ))
        ((Fin.append w₁ w₂) (Fin.castAdd k₂ i) : ℚ)) • (Fin.append μ₁ μ₂) (Fin.castAdd k₂ i) =
      ∑ i : Fin k₁, max (0 : ℚ) (min (x - (cumWidth w₁ i.1 : ℚ)) (w₁ i : ℚ)) • μ₁ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.val_castAdd, hcw_left i.1 (Nat.le_of_lt i.2), Fin.append_left, Fin.append_left]
  have hpart₂ :
      ∑ i : Fin k₂, max (0 : ℚ) (min (x - (cumWidth (Fin.append w₁ w₂) (Fin.natAdd k₁ i).1 : ℚ))
        ((Fin.append w₁ w₂) (Fin.natAdd k₁ i) : ℚ)) • (Fin.append μ₁ μ₂) (Fin.natAdd k₁ i) =
      ∑ i : Fin k₂, max (0 : ℚ) (min ((x - (totalWidth w₁ : ℚ)) - (cumWidth w₂ i.1 : ℚ))
        (w₂ i : ℚ)) • μ₂ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.val_natAdd, hcw_right i.1 (Nat.le_of_lt i.2), Fin.append_right, Fin.append_right]
      push_cast; rw [sub_sub]
  rw [hpart₁, hpart₂]; split_ifs with hx
  · have hzero₂ : ∑ i : Fin k₂, max (0 : ℚ) (min ((x - (totalWidth w₁ : ℚ)) - (cumWidth w₂ i.1 : ℚ))
        (w₂ i : ℚ)) • μ₂ i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hcw0 : (0 : ℚ) ≤ (cumWidth w₂ i.1 : ℚ) := Nat.cast_nonneg _
        rw [max_eq_left ((min_le_left _ _).trans (by linarith)), zero_smul]
    rw [hzero₂, add_zero]
  · push Not at hx
    have hfull₁ : ∑ i : Fin k₁, max (0 : ℚ) (min (x - (cumWidth w₁ i.1 : ℚ)) (w₁ i : ℚ)) • μ₁ i =
        evalConcavePolygon w₁ μ₁ (totalWidth w₁ : ℚ) := by
      rw [evalConcavePolygon_totalWidth]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsucc : cumWidth w₁ (i.1 + 1) ≤ totalWidth w₁ := by
        rw [← cumWidth_eq_totalWidth w₁ le_rfl]; exact cumWidth_mono w₁ (Nat.succ_le_of_lt i.2)
      rw [cumWidth_succ w₁ i.2] at hsucc
      have hq : (cumWidth w₁ i.1 : ℚ) + (w₁ i : ℚ) ≤ (totalWidth w₁ : ℚ) := by exact_mod_cast hsucc
      rw [min_eq_right (by linarith), max_eq_right (Nat.cast_nonneg _)]
    rw [hfull₁, add_comm]; rfl

/-- Greedy optimality of `evalConcavePolygon`: for antitone slopes `μ` and any rational weights
`0 ≤ d i ≤ w i`, `∑ i, d i • μ i ≤ evalConcavePolygon w μ (∑ i, d i)` `(7.5)`. -/
theorem weighted_sum_le_evalConcavePolygon {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] {k : ℕ} (w : Fin k → ℕ) (μ : Fin k → SlopeSpace V)
    (hanti : Antitone μ) (d : Fin k → ℚ) (hd0 : ∀ i, 0 ≤ d i) (hdw : ∀ i, d i ≤ (w i : ℚ)) :
    ∑ i : Fin k, d i • μ i ≤ evalConcavePolygon w μ (∑ i : Fin k, d i) := by
  let x : ℚ := ∑ i : Fin k, d i
  let c : Fin k → ℚ := fun i ↦ max (0 : ℚ) (min (x - (cumWidth w i.1 : ℚ)) (w i : ℚ))
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun i _ ↦ hd0 i
  have hxw : x ≤ (totalWidth w : ℚ) := by
    dsimp [x, totalWidth]; push_cast; exact Finset.sum_le_sum fun i _ ↦ hdw i
  have hc_sum : ∑ i : Fin k, c i = x := sum_overlap_eq_self w ⟨hx0, hxw⟩
  cases k with
  | zero => simp [evalConcavePolygon]
  | succ m =>
    obtain ⟨r, hr1, hr2⟩ := exists_segment_of_mem_ratIcc (Nat.succ_pos m) w ⟨hx0, hxw⟩
    have hterm_nonneg : ∀ i : Fin (m + 1), (0 : SlopeSpace V) ≤ (c i - d i) • (μ i - μ r) := by
      intro i; rcases lt_trichotomy i r with hlt | rfl | hgt
      · have hsucc := cumWidth_mono w (Nat.succ_le_of_lt hlt); rw [cumWidth_succ w i.2] at hsucc
        have hq : (cumWidth w i.1 : ℚ) + (w i : ℚ) ≤ (cumWidth w r.1 : ℚ) := by exact_mod_cast hsucc
        have hci : c i = (w i : ℚ) := by
          dsimp [c]; rw [min_eq_right (by linarith), max_eq_right (Nat.cast_nonneg _)]
        exact smul_nonneg (by linarith [hdw i]) (sub_nonneg.mpr (hanti hlt.le))
      · simp
      · have hq : (cumWidth w (r.1 + 1) : ℚ) ≤ (cumWidth w i.1 : ℚ) := by
          exact_mod_cast cumWidth_mono w (Nat.succ_le_of_lt hgt)
        have hci : c i = 0 := by dsimp [c]; rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
        have hneg : (0 : SlopeSpace V) ≤ (-(c i - d i)) • (-(μ i - μ r)) :=
          smul_nonneg (neg_nonneg.mpr (by linarith [hd0 i]))
            (neg_nonneg.mpr (sub_nonpos.mpr (hanti hgt.le)))
        rwa [neg_smul, smul_neg, neg_neg] at hneg
    have hsum_nonneg : (0 : SlopeSpace V) ≤ ∑ i : Fin (m + 1), (c i - d i) • (μ i - μ r) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
    have hsum_id : ∑ i : Fin (m + 1), (c i - d i) • (μ i - μ r) =
        evalConcavePolygon w μ x - ∑ i : Fin (m + 1), d i • μ i := by
      have hterm : ∀ i : Fin (m + 1), (c i - d i) • (μ i - μ r) =
          c i • μ i - d i • μ i - (c i - d i) • μ r := fun i ↦ by
        rw [sub_smul, smul_sub, smul_sub, sub_smul]; abel
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
        Finset.sum_sub_distrib, hc_sum]
      dsimp [x]; rw [sub_self, zero_smul, sub_zero]; rfl
    rw [hsum_id] at hsum_nonneg; exact sub_nonneg.mp hsum_nonneg

end ConcavePolygons

/-! ### Section 7.2: The Harder–Narasimhan polygon of a nonzero object -/

section HNPolygonDef

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

/-- Segment widths `(rk(Gr_i))_{0 ≤ i < N}` of an HN filtration. -/
def hnWidths (H : HNCategoryData E D F V) {X : C} (filt : HNFiltration H X) :
    Fin filt.length → ℕ := fun i ↦ H.objRank (filt.graded i)

/-- Segment slopes `(μ(Gr_i))_{0 ≤ i < N}` of an HN filtration. -/
def hnSlopes (H : HNCategoryData E D F V) {X : C} (filt : HNFiltration H X) :
    Fin filt.length → SlopeSpace V := fun i ↦ H.slope (filt.graded i)

theorem antitone_hnSlopes (H : HNCategoryData E D F V) {X : C} (filt : HNFiltration H X) :
    Antitone (hnSlopes H filt) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (filt.slope_anti i j hlt).le

theorem totalWidth_hnWidths (H : HNCategoryData E D F V) {X : C} (filt : HNFiltration H X) :
    totalWidth (hnWidths H filt) = H.objRank X :=
  (H.objRank_eq_sum_graded filt.toStrictFiltration filt.graded filt.graded_conflation).symm

/-- The polygon attached to a specific HN filtration `filt` of `X` `(7.2)`. -/
def hnFiltrationPolygon (H : HNCategoryData E D F V) {X : C} (filt : HNFiltration H X) :
    ℚ → SlopeSpace V := evalConcavePolygon (hnWidths H filt) (hnSlopes H filt)

theorem cumWidth_hnWidths_eq_step_objRank (H : HNCategoryData E D F V) {X : C}
    (filt : HNFiltration H X) {k : ℕ} (hk : k ≤ filt.length) :
    cumWidth (hnWidths H filt) k = H.objRank ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) := by
  induction k with
  | zero =>
    rw [cumWidth_zero]
    exact (H.objRank_zero_of_isZero
      ((HNCategoryData.isZero_coe_iff_eq_bot _).mpr filt.step_zero)).symm
  | succ k ih =>
    rw [cumWidth_succ (hnWidths H filt) hk, ih (Nat.le_of_succ_le hk)]
    obtain ⟨_, _, _, _, hconf⟩ := filt.graded_conflation ⟨k, hk⟩
    have hrk := H.objRank_add_of_conflation hconf; dsimp [hnWidths] at hrk ⊢; exact hrk.symm

theorem hnFiltrationPolygon_cumWidth_eq_step_deg (H : HNCategoryData E D F V) {X : C}
    (filt : HNFiltration H X) {k : ℕ} (hk : k ≤ filt.length) :
    hnFiltrationPolygon H filt (cumWidth (hnWidths H filt) k : ℚ) =
      SlopeSpace.ofVal V (H.deg ((filt.step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C)) := by
  induction k with
  | zero =>
    rw [cumWidth_zero, Nat.cast_zero, hnFiltrationPolygon, evalConcavePolygon_zero]
    have h0 : IsZero ((filt.step 0).1 : C) :=
      (HNCategoryData.isZero_coe_iff_eq_bot _).mpr filt.step_zero
    exact SlopeSpace.ofVal_zero.symm.trans
      (congrArg (SlopeSpace.ofVal V) (H.deg_zero_of_isZero h0).symm)
  | succ k ih =>
    rw [hnFiltrationPolygon, evalConcavePolygon_cumWidth, filter_lt_succ hk,
      Finset.sum_insert (by simp), ← evalConcavePolygon_cumWidth, ← hnFiltrationPolygon,
      ih (Nat.le_of_succ_le hk)]
    obtain ⟨_, _, _, _, hconf⟩ := filt.graded_conflation ⟨k, hk⟩
    have hdeg := H.deg_add_of_conflation hconf; dsimp [hnWidths, hnSlopes] at hdeg ⊢
    rw [H.objRank_smul_slope (H.not_isZero_graded filt.toStrictFiltration filt.graded
      filt.graded_conflation ⟨k, hk⟩), hdeg, SlopeSpace.ofVal_add, add_comm]

/-- By uniqueness of HN filtrations `(6.2)(b)`, every HN filtration of `X` defines the same
polygon. -/
theorem hnFiltrationPolygon_eq_of_hnFiltration (H : HNCategoryData E D F V) {X : C}
    (filt₁ filt₂ : HNFiltration H X) :
    hnFiltrationPolygon H filt₁ = hnFiltrationPolygon H filt₂ := by
  obtain ⟨hlen, _⟩ := H.hnFiltration_unique filt₁ filt₂
  have hw : ∀ i : Fin filt₁.length, hnWidths H filt₁ i = hnWidths H filt₂ ⟨i.1, hlen ▸ i.2⟩ :=
    fun i ↦ H.rk_of_iso (F.mapIso (H.hnFiltration_graded_iso filt₁ filt₂ hlen i))
  have hμ : ∀ i : Fin filt₁.length, hnSlopes H filt₁ i = hnSlopes H filt₂ ⟨i.1, hlen ▸ i.2⟩ :=
    fun i ↦ H.slope_of_iso (H.hnFiltration_graded_iso filt₁ filt₂ hlen i)
  ext x; dsimp [hnFiltrationPolygon, evalConcavePolygon]
  refine Finset.sum_bij (fun i _ ↦ (⟨i.1, hlen ▸ i.2⟩ : Fin filt₂.length))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b _ ↦ ⟨⟨b.1, hlen.symm ▸ b.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ ↦ ?_)
  have hcw : cumWidth (hnWidths H filt₁) i.1 = cumWidth (hnWidths H filt₂) i.1 := by
    dsimp [cumWidth]; rw [sum_filter_lt_eq (Nat.le_of_lt i.2),
      sum_filter_lt_eq (Nat.le_of_lt (hlen ▸ i.2))]
    exact Finset.sum_congr rfl fun j _ ↦ hw ⟨j.1, j.2.trans i.2⟩
  rw [hcw, hw i, hμ i]

/-- `(7.2)`: the Harder–Narasimhan polygon `HN(X) : ℚ → SlopeSpace V` of a nonzero object `X : C`,
defined on `[0, rk(X)]_ℚ` from the HN filtration of `X`. -/
def HNCategoryData.hnPolygon (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) :
    ℚ → SlopeSpace V := hnFiltrationPolygon H (H.hnFiltration hX)

theorem HNCategoryData.hnFiltrationPolygon_eq_hnPolygon (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) (filt : HNFiltration H X) :
    hnFiltrationPolygon H filt = H.hnPolygon hX :=
  hnFiltrationPolygon_eq_of_hnFiltration H filt (H.hnFiltration hX)

/-- `(7.2)`: `HN(X)(0) = 0`. -/
@[simp] theorem HNCategoryData.hnPolygon_zero (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) : H.hnPolygon hX 0 = 0 := evalConcavePolygon_zero _ _

/-- `(7.2)`: `HN(X)(rk(X)) = deg(X)`. -/
theorem HNCategoryData.hnPolygon_objRank (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X) :
    H.hnPolygon hX (H.objRank X : ℚ) = SlopeSpace.ofVal V (H.deg X) := by
  let filt := H.hnFiltration hX
  have hrk : (H.objRank X : ℚ) = (cumWidth (hnWidths H filt) filt.length : ℚ) := by
    rw [cumWidth_eq_totalWidth _ le_rfl, totalWidth_hnWidths]
  rw [HNCategoryData.hnPolygon, hrk, hnFiltrationPolygon_cumWidth_eq_step_deg H filt le_rfl,
    show filt.step ⟨filt.length, Nat.lt_succ_of_le le_rfl⟩ = filt.step (Fin.last filt.length)
      from rfl,
    H.deg_of_iso (eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) filt.step_last) ≪≫
      asIso (⊤ : Subobject X).arrow)]

/-- `(7.2)`: at every HN filtration step `X_k`, `HN(X)(rk(X_k)) = deg(X_k)`. -/
theorem HNCategoryData.hnPolygon_step_eq (H : HNCategoryData E D F V) {X : C} (hX : ¬ IsZero X)
    (k : Fin ((H.hnFiltration hX).length + 1)) :
    H.hnPolygon hX (H.objRank (((H.hnFiltration hX).step k).1 : C) : ℚ) =
      SlopeSpace.ofVal V (H.deg (((H.hnFiltration hX).step k).1 : C)) := by
  have hk : k.1 ≤ (H.hnFiltration hX).length := Nat.le_of_lt_succ k.2
  have hcw : (H.objRank (((H.hnFiltration hX).step k).1 : C) : ℚ) =
      (cumWidth (hnWidths H (H.hnFiltration hX)) k.1 : ℚ) := by
    rw [cumWidth_hnWidths_eq_step_objRank H (H.hnFiltration hX) hk]
  rw [HNCategoryData.hnPolygon, hcw,
    hnFiltrationPolygon_cumWidth_eq_step_deg H (H.hnFiltration hX) hk]

/-- `(7.2)`: restricting `HN(X)` to `[0, rk(X_k)]_ℚ` agrees with `HN(X_k)` for every nonzero
step `X_k` of the HN filtration. -/
theorem HNCategoryData.hnPolygon_step_restrict (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) {k : ℕ} (hk : k ≤ (H.hnFiltration hX).length)
    (hStep : ¬ IsZero (((H.hnFiltration hX).step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C))
    {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank
      (((H.hnFiltration hX).step ⟨k, Nat.lt_succ_of_le hk⟩).1 : C) : ℚ)) :
    H.hnPolygon hStep x = H.hnPolygon hX x := by
  let filt := H.hnFiltration hX
  rw [← H.hnFiltrationPolygon_eq_hnPolygon hStep (filt.prefixFiltration H hk),
    HNCategoryData.hnPolygon]
  have hx_cw : x ≤ (cumWidth (hnWidths H filt) k : ℚ) := by
    rw [cumWidth_hnWidths_eq_step_objRank H filt hk]; exact hx.2
  exact evalConcavePolygon_take_prefix hk (hnWidths H filt) (hnSlopes H filt) hx_cw

/-- `(7.2)`: `HN(X)` is concave on `[0, rk(X)]_ℚ`. -/
theorem HNCategoryData.isConcaveOnRatIcc_hnPolygon (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) :
    IsConcaveOnRatIcc 0 (H.objRank X : ℚ) (H.hnPolygon hX) := by
  have hcw : (H.objRank X : ℚ) = (totalWidth (hnWidths H (H.hnFiltration hX)) : ℚ) := by
    rw [totalWidth_hnWidths]
  rw [hcw, HNCategoryData.hnPolygon]
  exact isConcaveOnRatIcc_evalConcavePolygon _ _ (antitone_hnSlopes H _)

/-- For a semistable object `X`, `HN(X)(x) = x • μ(X)` on `[0, rk(X)]_ℚ`. -/
theorem HNCategoryData.hnPolygon_of_isSemistable (H : HNCategoryData E D F V) {X : C}
    (hss : IsSemistable H X) {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank X : ℚ)) :
    H.hnPolygon hss.1 x = x • H.slope X := by
  let filt := HNFiltration.ofIsSemistable H hss
  rw [← H.hnFiltrationPolygon_eq_hnPolygon hss.1 filt]
  change ∑ i : Fin 1, max (0 : ℚ) (min (x - (cumWidth (hnWidths H filt) i.1 : ℚ))
    (hnWidths H filt i : ℚ)) • hnSlopes H filt i = x • H.slope X
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hdef : (default : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := rfl
  have h0 : cumWidth (hnWidths H filt) 0 = 0 := cumWidth_zero _
  have hw0 : hnWidths H filt ⟨0, Nat.zero_lt_one⟩ = H.objRank X := rfl
  have hμ0 : hnSlopes H filt ⟨0, Nat.zero_lt_one⟩ = H.slope X := rfl
  rw [hdef, h0, Nat.cast_zero, sub_zero]
  change max 0 (min x (hnWidths H filt ⟨0, Nat.zero_lt_one⟩ : ℚ)) •
    hnSlopes H filt ⟨0, Nat.zero_lt_one⟩ = x • H.slope X
  rw [hw0, hμ0, min_eq_left hx.2, max_eq_right hx.1]

private theorem suffixQuotFiltration_length {H : HNCategoryData E D F V} {X : C}
    (filt : HNFiltration H X) {k : ℕ} (hk : k ≤ filt.length) :
    (filt.suffixQuotFiltration H hk).length = filt.length - k := rfl

private theorem suffixQuotFiltration_step {H : HNCategoryData E D F V} {X : C}
    (filt : HNFiltration H X) {k : ℕ} (hk : k ≤ filt.length)
    (i : Fin ((filt.suffixQuotFiltration H hk).length + 1)) :
    (filt.suffixQuotFiltration H hk).step i =
      H.quotStrictSubobj (filt.step ⟨k, Nat.lt_succ_of_le hk⟩)
        (filt.step ⟨k + i.1, by have hi : i.1 < (filt.length - k) + 1 := i.2; omega⟩)
        (StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_right k i.1))) := rfl

private theorem suffixQuotFiltration_graded {H : HNCategoryData E D F V} {X : C}
    (filt : HNFiltration H X) {k : ℕ} (hk : k ≤ filt.length)
    (i : Fin (filt.suffixQuotFiltration H hk).length) :
    (filt.suffixQuotFiltration H hk).graded i =
      filt.graded ⟨k + i.1, by have hi : i.1 < filt.length - k := i.2; omega⟩ := rfl

/-- Shifting along the first HN filtration step `s₁ = X_1` (`1 < filt.length`):
`HN(X)(rk(X_1) + y) = ofVal(deg(X_1)) + HN(X / X_1)(y)` on `[0, rk(X / X_1)]_ℚ`. -/
theorem HNCategoryData.hnPolygon_quot_step_one (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) (hN : 1 < (H.hnFiltration hX).length) :
    let s₁ := (H.hnFiltration hX).step ⟨1, Nat.succ_lt_succ (Nat.lt_trans Nat.zero_lt_one hN)⟩
    have hs₁_top : s₁.1 ≠ ⊤ := by
      have hlt := (H.hnFiltration hX).strictMono
        (Fin.mk_lt_mk.mpr hN :
          (⟨1, Nat.succ_lt_succ (Nat.lt_trans Nat.zero_lt_one hN)⟩ :
            Fin ((H.hnFiltration hX).length + 1)) < Fin.last _)
      intro heq; rw [← (H.hnFiltration hX).step_last] at heq; exact hlt.ne (Subtype.ext heq)
    ∀ {y : ℚ}, y ∈ ratIcc 0 (H.objRank s₁.quotObj : ℚ) →
      H.hnPolygon hX ((H.objRank (s₁.1 : C) : ℚ) + y) =
        SlopeSpace.ofVal V (H.deg (s₁.1 : C)) +
          H.hnPolygon (H.not_isZero_quotObj_of_ne_top s₁ hs₁_top) y := by
  intro s₁ hs₁_top y hy
  let filt := H.hnFiltration hX
  have hflen : 1 < filt.length := hN
  let filtSuf := filt.suffixQuotFiltration H (Nat.le_of_lt hflen)
  have hQ_ne := H.not_isZero_quotObj_of_ne_top s₁ hs₁_top
  rw [← H.hnFiltrationPolygon_eq_hnPolygon hQ_ne filtSuf]
  have hcw1 : cumWidth (hnWidths H filt) 1 = H.objRank (s₁.1 : C) :=
    cumWidth_hnWidths_eq_step_objRank H filt (Nat.le_of_lt hflen)
  have hdeg1 : hnFiltrationPolygon H filt (cumWidth (hnWidths H filt) 1 : ℚ) =
      SlopeSpace.ofVal V (H.deg (s₁.1 : C)) :=
    hnFiltrationPolygon_cumWidth_eq_step_deg H filt (Nat.le_of_lt hflen)
  have hw0 : hnWidths H filt ⟨0, by omega⟩ = H.objRank (s₁.1 : C) := by
    rw [← hcw1, cumWidth_succ _ (by omega), cumWidth_zero, zero_add]
  have hμ0 : (hnWidths H filt ⟨0, by omega⟩ : ℚ) • hnSlopes H filt ⟨0, by omega⟩ =
      SlopeSpace.ofVal V (H.deg (s₁.1 : C)) := by
    rw [← hdeg1, hnFiltrationPolygon, evalConcavePolygon_cumWidth, filter_lt_succ (by omega),
      Finset.sum_insert (by simp)]
    have hemp : Finset.univ.filter (fun i : Fin filt.length ↦ i.1 < 0) = ∅ := by ext i; simp
    rw [hemp, Finset.sum_empty, add_zero]
  dsimp [HNCategoryData.hnPolygon, hnFiltrationPolygon, evalConcavePolygon]
  have hsum_split :
      ∑ i : Fin filt.length, max (0 : ℚ) (min ((H.objRank (s₁.1 : C) : ℚ) + y -
        (cumWidth (hnWidths H filt) i.1 : ℚ)) (hnWidths H filt i : ℚ)) • hnSlopes H filt i =
      max (0 : ℚ) (min ((H.objRank (s₁.1 : C) : ℚ) + y - (cumWidth (hnWidths H filt) 0 : ℚ))
        (hnWidths H filt ⟨0, by omega⟩ : ℚ)) • hnSlopes H filt ⟨0, by omega⟩ +
      ∑ j : Fin filtSuf.length, max (0 : ℚ) (min ((H.objRank (s₁.1 : C) : ℚ) + y -
        (cumWidth (hnWidths H filt) (j.1 + 1) : ℚ))
        (hnWidths H filt ⟨j.1 + 1, by have hj2 : j.1 < filt.length - 1 := j.2; omega⟩ : ℚ)) •
        hnSlopes H filt ⟨j.1 + 1, by have hj2 : j.1 < filt.length - 1 := j.2; omega⟩ := by
    have h0mem : (⟨0, by omega⟩ : Fin filt.length) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.insert_erase h0mem, Finset.sum_insert (Finset.notMem_erase _ _)]; congr 1
    refine (Finset.sum_bij (fun (j : Fin filtSuf.length) _ ↦
        (⟨j.1 + 1, by have hj2 : j.1 < filt.length - 1 := j.2; omega⟩ : Fin filt.length))
      (fun j _ ↦ Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h)))
      (fun b hb ↦ by
        have hb0 : b.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h0)
        refine ⟨⟨b.1 - 1, show b.1 - 1 < filt.length - 1 by omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum_split]; congr 1
  · rw [cumWidth_zero, Nat.cast_zero, sub_zero, hw0, min_eq_right (by linarith [hy.1]),
      max_eq_right (Nat.cast_nonneg _), ← hw0, hμ0]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : j.1 + 1 ≤ filt.length := by have hj2 : j.1 < filt.length - 1 := j.2; omega
    have hcw_j : cumWidth (hnWidths H filt) (j.1 + 1) =
        H.objRank (s₁.1 : C) + cumWidth (hnWidths H filtSuf) j.1 := by
      rw [cumWidth_hnWidths_eq_step_objRank H filt hj_le,
        cumWidth_hnWidths_eq_step_objRank H filtSuf (Nat.le_of_lt j.2)]
      have hstep_eq : filtSuf.step ⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt j.2)⟩ =
          H.quotStrictSubobj s₁ (filt.step ⟨j.1 + 1, Nat.lt_succ_of_le hj_le⟩)
            (StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_left 1 j.1))) := by
        dsimp [filtSuf]; rw [suffixQuotFiltration_step]
        congr 1; exact congrArg filt.step (Fin.ext (by dsimp; omega))
      rw [hstep_eq]
      exact H.objRank_eq_add_quotStrictSubobj s₁ _
        (StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (Nat.le_add_left 1 j.1)))
    have hw_j : hnWidths H filt ⟨j.1 + 1, by have hj2 : j.1 < filt.length - 1 := j.2; omega⟩ =
      hnWidths H filtSuf j := by
      dsimp [hnWidths, filtSuf]; rw [suffixQuotFiltration_graded]
      congr 1; exact congrArg filt.graded (Fin.ext (by dsimp; omega))
    have hμ_j : hnSlopes H filt ⟨j.1 + 1, by have hj2 : j.1 < filt.length - 1 := j.2; omega⟩ =
      hnSlopes H filtSuf j := by
      dsimp [hnSlopes, filtSuf]; rw [suffixQuotFiltration_graded]
      congr 1; exact congrArg filt.graded (Fin.ext (by dsimp; omega))
    rw [hcw_j, hw_j, hμ_j]; push_cast; rw [add_sub_add_left_eq_sub]

end HNPolygonDef

/-! ### Proposition (7.3): Subobject bounds, equality characterization, and upper convex hull -/

section SubobjectBounds

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {D : Type*} [Category D] [Abelian D] {F : C ⥤ D}
  [F.Additive] [F.Faithful] {V : Type*} [AddCommGroup V] [LinearOrder V]
  [IsOrderedAddMonoid V]

lemma subobj_objRank_le (H : HNCategoryData E D F V) {X : C}
    (Z : Subobject X) : H.objRank (Z : C) ≤ H.objRank X := by
  have : Mono (F.map Z.arrow) := H.mono_map_of_mono Z.arrow
  have hiso : F.obj (Z : C) ≅ ((Subobject.mk (F.map Z.arrow) : Subobject (F.obj X)) : D) :=
    (Subobject.underlyingIso (F.map Z.arrow)).symm
  rw [H.objRank_def, H.rk_of_iso hiso, H.objRank_def]; exact H.rk_subobject_le _

private lemma strictSubobj_hnPolygon_bound_and_eq (H : HNCategoryData E D F V) :
    ∀ (N : ℕ) {X : C} (hX : ¬ IsZero X), (H.hnFiltration hX).length = N + 1 →
      ∀ (s' : StrictSubobject E X), s'.1 ≠ ⊥ →
      SlopeSpace.ofVal V (H.deg (s'.1 : C)) ≤ H.hnPolygon hX (H.objRank (s'.1 : C) : ℚ) ∧
      (SlopeSpace.ofVal V (H.deg (s'.1 : C)) = H.hnPolygon hX (H.objRank (s'.1 : C) : ℚ) →
        ∀ i : Fin (H.hnFiltration hX).length,
          H.objRank (((H.hnFiltration hX).step i.castSucc).1 : C) ≤ H.objRank (s'.1 : C) →
          H.objRank (s'.1 : C) ≤ H.objRank (((H.hnFiltration hX).step i.succ).1 : C) →
          ((H.hnFiltration hX).step i.castSucc).1 ≤ s'.1 ∧
            s'.1 ≤ ((H.hnFiltration hX).step i.succ).1)
  | 0, X, hX, hN, s', hs' => by
    let filt := H.hnFiltration hX
    have hflen : filt.length = 1 := hN
    have htop1 : (filt.step ⟨1, by omega⟩).1 = ⊤ := by
      rw [show (⟨1, by omega⟩ : Fin (filt.length + 1)) = Fin.last filt.length from
        Fin.ext hflen.symm, filt.step_last]
    have hX_ss : IsSemistable H X :=
      H.isSemistable_of_iso ((asIso (⊤ : Subobject X).arrow).symm ≪≫
        eqToIso (congrArg (fun Z : Subobject X ↦ (Z : C)) htop1.symm) ≪≫
        HNFiltration.stepOneIsoGradedZero H filt (by omega)).symm
        (filt.graded_semistable ⟨0, by omega⟩)
    have hrk_mem : (H.objRank (s'.1 : C) : ℚ) ∈ ratIcc 0 (H.objRank X : ℚ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast subobj_objRank_le H s'.1⟩
    refine ⟨?_, fun _ i _ _ ↦ ?_⟩
    · rw [H.hnPolygon_of_isSemistable hX_ss hrk_mem,
        ← H.objRank_smul_slope (HNCategoryData.not_isZero_coe_of_ne_bot hs')]
      exact smul_le_smul_of_nonneg_left (H.slope_le_of_isSemistable hX_ss s'.1 hs')
        (Nat.cast_nonneg _)
    · rw [show i.castSucc = 0 from Fin.ext (by dsimp; omega),
        show i.succ = Fin.last filt.length from Fin.ext (by dsimp; omega),
        filt.step_zero, filt.step_last]
      exact ⟨bot_le, le_top⟩
  | m + 1, X, hX, hN, s', hs' => by
    let filt := H.hnFiltration hX
    have hflen : filt.length = m + 2 := hN
    let s₁ : StrictSubobject E X := filt.step ⟨1, by omega⟩
    have hs₁_scss : IsSCSS H X s₁.1 := H.isSCSS_step_one_of_hnFiltration hX filt
    have hs₁_bot : s₁.1 ≠ ⊥ := hs₁_scss.ne_bot
    have hs₁_ss : IsSemistable H (s₁.1 : C) := hs₁_scss.isSemistable
    have hs₁_top : s₁.1 ≠ ⊤ := by
      have hlt := filt.strictMono (Fin.mk_lt_mk.mpr (by omega : 1 < filt.length) :
        (⟨1, by omega⟩ : Fin (filt.length + 1)) < Fin.last filt.length)
      intro heq; rw [← filt.step_last] at heq; exact hlt.ne (Subtype.ext heq)
    have h_gt_s₁ : ∀ (S' : StrictSubobject E X) (hltS : s₁.1 < S'.1),
        let u'' := H.quotStrictSubobj s₁ S' hltS.le
        let hQ_ne := H.not_isZero_quotObj_of_ne_top s₁ hs₁_top
        SlopeSpace.ofVal V (H.deg (S'.1 : C)) ≤ H.hnPolygon hX (H.objRank (S'.1 : C) : ℚ) ∧
        (SlopeSpace.ofVal V (H.deg (S'.1 : C)) = H.hnPolygon hX (H.objRank (S'.1 : C) : ℚ) →
          SlopeSpace.ofVal V (H.deg (u''.1 : C)) =
            H.hnPolygon hQ_ne (H.objRank (u''.1 : C) : ℚ)) := by
      intro S' hltS u'' hQ_ne
      have hu''_bot : u''.1 ≠ ⊥ := H.quotStrictSubobj_ne_bot_of_lt s₁ S' hltS
      let filtSuf := filt.suffixQuotFiltration H (by omega : 1 ≤ filt.length)
      obtain ⟨hlenQ, _⟩ := H.hnFiltration_unique (H.hnFiltration hQ_ne) filtSuf
      have hlenQ_eq : (H.hnFiltration hQ_ne).length = m + 1 := by
        dsimp [filtSuf] at hlenQ; rw [suffixQuotFiltration_length] at hlenQ; omega
      obtain ⟨_, _, hconf_u, _⟩ := H.quotStrictSubobj_conflation s₁ S' hltS.le
      have hrk_S' := H.objRank_add_of_conflation hconf_u; dsimp only at hrk_S'
      have hdeg_S' := H.deg_add_of_conflation hconf_u; dsimp only at hdeg_S'
      have hu''_mem : (H.objRank (u''.1 : C) : ℚ) ∈ ratIcc 0 (H.objRank s₁.quotObj : ℚ) :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast subobj_objRank_le H u''.1⟩
      obtain ⟨ih_bound, _⟩ := strictSubobj_hnPolygon_bound_and_eq H m hQ_ne hlenQ_eq u'' hu''_bot
      have hshift := H.hnPolygon_quot_step_one hX (by omega : 1 < filt.length) hu''_mem
      have hrk_q : (H.objRank (S'.1 : C) : ℚ) =
          (H.objRank (s₁.1 : C) : ℚ) + (H.objRank (u''.1 : C) : ℚ) := by exact_mod_cast hrk_S'
      have hdeg_q : SlopeSpace.ofVal V (H.deg (S'.1 : C)) =
          SlopeSpace.ofVal V (H.deg (s₁.1 : C)) + SlopeSpace.ofVal V (H.deg (u''.1 : C)) := by
        rw [hdeg_S', SlopeSpace.ofVal_add]
      refine ⟨by rw [hdeg_q, hrk_q, hshift]; exact add_le_add le_rfl ih_bound, fun heq_full ↦ ?_⟩
      rw [hdeg_q, hrk_q, hshift] at heq_full; exact add_left_cancel heq_full
    by_cases hle₁ : s'.1 ≤ s₁.1
    · let u' : Subobject (s₁.1 : C) := restrictSubobject hle₁
      have hu'_iso : (u' : C) ≅ (s'.1 : C) := restrictSubobjectIso hle₁
      have hrk_eq : H.objRank (u' : C) = H.objRank (s'.1 : C) := H.rk_of_iso (F.mapIso hu'_iso)
      have hu'_rk_le : (H.objRank (s'.1 : C) : ℚ) ≤ (H.objRank (s₁.1 : C) : ℚ) := by
        rw [← hrk_eq]; exact_mod_cast subobj_objRank_le H u'
      have hmem₁ : (H.objRank (s'.1 : C) : ℚ) ∈ ratIcc 0 (H.objRank (s₁.1 : C) : ℚ) :=
        ⟨Nat.cast_nonneg _, hu'_rk_le⟩
      have hbound : SlopeSpace.ofVal V (H.deg (s'.1 : C)) ≤
          H.hnPolygon hX (H.objRank (s'.1 : C) : ℚ) := by
        rw [← H.hnPolygon_step_restrict hX (by omega : 1 ≤ filt.length) hs₁_ss.1 hmem₁,
          H.hnPolygon_of_isSemistable hs₁_ss hmem₁,
          ← H.objRank_smul_slope (HNCategoryData.not_isZero_coe_of_ne_bot hs')]
        exact smul_le_smul_of_nonneg_left (by
          rw [← H.slope_of_iso hu'_iso]
          exact H.slope_le_of_isSemistable hs₁_ss u' ((restrictSubobject_ne_bot_iff hle₁).mpr hs'))
          (Nat.cast_nonneg _)
      refine ⟨hbound, fun _ i hrk₁ hrk₂ ↦ ?_⟩
      by_cases hi0 : i.1 = 0
      · rw [show i.castSucc = 0 from Fin.ext hi0,
          show i.succ = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega), filt.step_zero]
        exact ⟨bot_le, hle₁⟩
      · have hs₁_le_xi : s₁.1 ≤ (filt.step i.castSucc).1 :=
          StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega))
        have hrk_s₁_xi : H.objRank (s₁.1 : C) ≤ H.objRank ((filt.step i.castSucc).1 : C) := by
          obtain ⟨_, _, _, hconf⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp
            (H.isInflation_ofLE_of_isStrictSubobject hs₁_le_xi s₁.2)
          have hadd := H.objRank_add_of_conflation hconf; dsimp only at hadd; omega
        have hrk_s'_s₁ : H.objRank (s'.1 : C) ≤ H.objRank (s₁.1 : C) := by exact_mod_cast hu'_rk_le
        change H.objRank ((filt.step i.castSucc).1 : C) ≤ H.objRank (s'.1 : C) at hrk₁
        have hsat := H.saturation_eq_of_objRank_eq hle₁ (by omega)
        rw [H.saturation_coe_strict, H.saturation_coe_strict] at hsat
        have hs'_eq_s₁ : s'.1 = s₁.1 := congrArg Subtype.val hsat
        have hsat_xi := H.saturation_eq_of_objRank_eq hs₁_le_xi (by omega)
        rw [H.saturation_coe_strict, H.saturation_coe_strict] at hsat_xi
        have hidx_eq : (⟨1, by omega⟩ : Fin (filt.length + 1)) = i.castSucc :=
          filt.strictMono.injective hsat_xi
        refine ⟨by rw [← hidx_eq, hs'_eq_s₁], ?_⟩
        rw [hs'_eq_s₁]
        change (filt.step ⟨1, by omega⟩).1 ≤ (filt.step i.succ).1
        rw [hidx_eq]
        exact StrictMono.monotone filt.strictMono (Fin.castSucc_le_succ i)
    · by_cases hle₂ : s₁.1 ≤ s'.1
      · by_cases heq₂ : s'.1 = s₁.1
        · have heq_val : SlopeSpace.ofVal V (H.deg (s'.1 : C)) =
              H.hnPolygon hX (H.objRank (s'.1 : C) : ℚ) := by
            rw [heq₂]; exact (H.hnPolygon_step_eq hX ⟨1, by omega⟩).symm
          refine ⟨heq_val.le, fun _ i hrk₁ hrk₂ ↦ ?_⟩
          rcases Nat.lt_trichotomy i.1 1 with hi0 | hi1 | hi2
          · rw [show i.castSucc = 0 from Fin.ext (by dsimp; omega),
              show i.succ = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega), filt.step_zero, heq₂]
            exact ⟨bot_le, le_rfl⟩
          · rw [show i.castSucc = ⟨1, by omega⟩ from Fin.ext (by dsimp; exact hi1), heq₂]
            exact ⟨le_rfl, StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega))⟩
          · have hs₁_lt_xi : s₁.1 < (filt.step i.castSucc).1 :=
              filt.strictMono (Fin.mk_lt_mk.mpr hi2)
            have hu_ne := H.quotStrictSubobj_ne_bot_of_lt s₁ (filt.step i.castSucc) hs₁_lt_xi
            have hrk_add := H.objRank_eq_add_quotStrictSubobj s₁ (filt.step i.castSucc)
              hs₁_lt_xi.le
            have hu_pos := H.objRank_pos (HNCategoryData.not_isZero_coe_of_ne_bot hu_ne)
            change H.objRank ((filt.step i.castSucc).1 : C) ≤ H.objRank (s'.1 : C) at hrk₁
            rw [heq₂] at hrk₁; omega
        · obtain ⟨hbound, h_eq_u⟩ := h_gt_s₁ s' (lt_of_le_of_ne hle₂ (Ne.symm heq₂))
          refine ⟨hbound, fun heq_full i hrk₁ hrk₂ ↦ ?_⟩
          let u'' := H.quotStrictSubobj s₁ s' hle₂
          have hu''_bot : u''.1 ≠ ⊥ :=
            H.quotStrictSubobj_ne_bot_of_lt s₁ s' (lt_of_le_of_ne hle₂ (Ne.symm heq₂))
          have hQ_ne : ¬ IsZero s₁.quotObj := H.not_isZero_quotObj_of_ne_top s₁ hs₁_top
          let filtSuf := filt.suffixQuotFiltration H (by omega : 1 ≤ filt.length)
          obtain ⟨hlenQ, hstepsQ⟩ := H.hnFiltration_unique (H.hnFiltration hQ_ne) filtSuf
          have hlenQ_eq : (H.hnFiltration hQ_ne).length = m + 1 := by
            dsimp [filtSuf] at hlenQ; rw [suffixQuotFiltration_length] at hlenQ; omega
          obtain ⟨_, ih_eq⟩ :=
            strictSubobj_hnPolygon_bound_and_eq H m hQ_ne hlenQ_eq u'' hu''_bot
          have hu''_pos := H.objRank_pos (HNCategoryData.not_isZero_coe_of_ne_bot hu''_bot)
          obtain ⟨_, _, hconf_u, _⟩ := H.quotStrictSubobj_conflation s₁ s' hle₂
          have hrk_s' := H.objRank_add_of_conflation hconf_u; dsimp only at hrk_s'
          change H.objRank (s'.1 : C) = H.objRank (s₁.1 : C) + H.objRank (u''.1 : C) at hrk_s'
          have hi_ge_1 : 1 ≤ i.1 := by
            by_contra hi0; rw [show i.succ = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)] at hrk₂
            change H.objRank (s'.1 : C) ≤ H.objRank (s₁.1 : C) at hrk₂; omega
          let j : Fin (H.hnFiltration hQ_ne).length := ⟨i.1 - 1, by omega⟩
          have hle_a : s₁.1 ≤ (filt.step i.castSucc).1 :=
            StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr hi_ge_1)
          have hle_b : s₁.1 ≤ (filt.step i.succ).1 :=
            StrictMono.monotone filt.strictMono (Fin.mk_le_mk.mpr (by omega))
          have hstep_a_eq : (H.hnFiltration hQ_ne).step j.castSucc =
              H.quotStrictSubobj s₁ (filt.step i.castSucc) hle_a := by
            rw [hstepsQ j.castSucc]
            dsimp [s₁, filtSuf]; rw [suffixQuotFiltration_step]
            congr 1; exact congrArg filt.step (Fin.ext (by dsimp [j]; omega))
          have hstep_b_eq : (H.hnFiltration hQ_ne).step j.succ =
              H.quotStrictSubobj s₁ (filt.step i.succ) hle_b := by
            rw [hstepsQ j.succ]
            dsimp [s₁, filtSuf]; rw [suffixQuotFiltration_step]
            congr 1; exact congrArg filt.step (Fin.ext (by dsimp [j]; omega))
          have hrk_a := H.objRank_eq_add_quotStrictSubobj s₁ (filt.step i.castSucc) hle_a
          have hrk_b := H.objRank_eq_add_quotStrictSubobj s₁ (filt.step i.succ) hle_b
          change H.objRank ((filt.step i.castSucc).1 : C) ≤ H.objRank (s'.1 : C) at hrk₁
          change H.objRank (s'.1 : C) ≤ H.objRank ((filt.step i.succ).1 : C) at hrk₂
          obtain ⟨hu₁, hu₂⟩ := ih_eq (h_eq_u heq_full) j
            (by rw [hstep_a_eq]; omega) (by rw [hstep_b_eq]; omega)
          rw [hstep_a_eq] at hu₁; rw [hstep_b_eq] at hu₂
          have hp₁ := Subtype.mk_le_mk.mp (preimageStrictSubobj_monotone s₁ hu₁)
          have hp₂ := Subtype.mk_le_mk.mp (preimageStrictSubobj_monotone s₁ hu₂)
          change (preimageStrictSubobj s₁
            (H.quotStrictSubobj s₁ (filt.step i.castSucc) hle_a)).1 ≤
            (preimageStrictSubobj s₁ u'').1 at hp₁
          change (preimageStrictSubobj s₁ u'').1 ≤
            (preimageStrictSubobj s₁ (H.quotStrictSubobj s₁ (filt.step i.succ) hle_b)).1 at hp₂
          rw [H.preimageStrictSubobj_quotStrictSubobj s₁ (filt.step i.castSucc) hle_a,
            H.preimageStrictSubobj_quotStrictSubobj s₁ s' hle₂] at hp₁
          rw [H.preimageStrictSubobj_quotStrictSubobj s₁ s' hle₂,
            H.preimageStrictSubobj_quotStrictSubobj s₁ (filt.step i.succ) hle_b] at hp₂
          exact ⟨hp₁, hp₂⟩
      · let I : Subobject X := H.infSubobj s'.1 s₁.1
        let U : Subobject X := H.supSubobj s'.1 s₁.1
        have hI_strict : IsStrictSubobject E I := H.isStrictSubobject_inf s'.2 s₁.2
        have hU_sat_le : s₁.1 ≤ (H.saturation U).1 :=
          (H.le_supSubobj_right s'.1 s₁.1).trans (H.le_saturation U)
        have hU_deg_le : SlopeSpace.ofVal V (H.deg (U : C)) ≤
            H.hnPolygon hX (H.objRank (U : C) : ℚ) := by
          rw [← H.objRank_saturation U]
          refine (SlopeSpace.ofVal_le_iff.mpr (H.deg_le_deg_saturation U)).trans ?_
          by_cases hU_eq : (H.saturation U).1 = s₁.1
          · rw [hU_eq]; exact (H.hnPolygon_step_eq hX ⟨1, by omega⟩).symm.le
          · exact (h_gt_s₁ (H.saturation U) (lt_of_le_of_ne hU_sat_le (Ne.symm hU_eq))).1
        have hs'_lt_s₁ : H.slope (s'.1 : C) < H.slope (s₁.1 : C) :=
          lt_of_le_of_ne (hs₁_scss.1.2 s'.1 hs') fun heq_sl ↦ hle₁
            (hs₁_scss.2 ⟨hs', fun Z hZ ↦ (hs₁_scss.1.2 Z hZ).trans heq_sl.symm.le⟩)
        let uI : Subobject (s₁.1 : C) := restrictSubobject (H.infSubobj_le_right s'.1 s₁.1)
        have hrk_I_le : H.objRank (I : C) ≤ H.objRank (s₁.1 : C) := by
          rw [H.objRank_def (I : C),
            ← H.rk_of_iso (F.mapIso (restrictSubobjectIso (H.infSubobj_le_right s'.1 s₁.1))),
            ← H.objRank_def (uI : C)]
          exact subobj_objRank_le H uI
        have hrk_I_lt : H.objRank (I : C) < H.objRank (s₁.1 : C) := by
          refine lt_of_le_of_ne hrk_I_le fun heq_rk ↦ hle₂ ?_
          have hsat := H.saturation_eq_of_objRank_eq (H.infSubobj_le_right s'.1 s₁.1) heq_rk
          rw [H.saturation_coe_strict ⟨I, hI_strict⟩, H.saturation_coe_strict s₁] at hsat
          exact (congrArg Subtype.val hsat) ▸ H.infSubobj_le_left s'.1 s₁.1
        have hconf_IU := H.conflation_inf_biprod_sup s'.1 s₁.1; dsimp only at hconf_IU
        have hrk_add := H.objRank_add_of_conflation hconf_IU
        have hdeg_add := H.deg_add_of_conflation hconf_IU
        have hbiprod_conf := E.conflation_biprodShortComplex (s'.1 : C) (s₁.1 : C)
        have hrk_bp := H.objRank_add_of_conflation hbiprod_conf
        have hdeg_bp := H.deg_add_of_conflation hbiprod_conf
        dsimp at hrk_add hdeg_add hrk_bp hdeg_bp
        have hrk_IU : H.objRank (I : C) + H.objRank (U : C) =
            H.objRank (s'.1 : C) + H.objRank (s₁.1 : C) := by
          dsimp [I, U]; rw [← hrk_add, hrk_bp]
        have hdeg_IU : H.deg (I : C) + H.deg (U : C) =
            H.deg (s'.1 : C) + H.deg (s₁.1 : C) := by rw [← hdeg_add, hdeg_bp]
        have hI_deg_le : SlopeSpace.ofVal V (H.deg (I : C)) ≤
            (H.objRank (I : C) : ℚ) • H.slope (s₁.1 : C) := by
          by_cases hI_bot : I = ⊥
          · have hI0 : IsZero (I : C) := (HNCategoryData.isZero_coe_iff_eq_bot I).mpr hI_bot
            rw [H.deg_zero_of_isZero hI0, H.objRank_zero_of_isZero hI0, SlopeSpace.ofVal_zero,
              Nat.cast_zero, zero_smul]
          · rw [← H.objRank_smul_slope (HNCategoryData.not_isZero_coe_of_ne_bot hI_bot),
              ← H.slope_of_iso (restrictSubobjectIso (H.infSubobj_le_right s'.1 s₁.1))]
            exact smul_le_smul_of_nonneg_left
              (H.slope_le_of_isSemistable hs₁_ss uI ((restrictSubobject_ne_bot_iff _).mpr hI_bot))
              (Nat.cast_nonneg _)
        have hU_bot : U ≠ ⊥ := fun h0 ↦ hs₁_bot
          (le_bot_iff.mp (h0 ▸ H.le_supSubobj_right s'.1 s₁.1))
        have hU_pos : (0 : ℚ) < (H.objRank (U : C) : ℚ) :=
          Nat.cast_pos.mpr (H.objRank_pos (HNCategoryData.not_isZero_coe_of_ne_bot hU_bot))
        have hdiff_pos : (0 : ℚ) < (H.objRank (s₁.1 : C) : ℚ) - (H.objRank (I : C) : ℚ) := by
          have hq : (H.objRank (I : C) : ℚ) < (H.objRank (s₁.1 : C) : ℚ) := by
            exact_mod_cast hrk_I_lt
          linarith
        have hdeg_U_q : SlopeSpace.ofVal V (H.deg (U : C)) =
            SlopeSpace.ofVal V (H.deg (s'.1 : C)) + SlopeSpace.ofVal V (H.deg (s₁.1 : C)) -
              SlopeSpace.ofVal V (H.deg (I : C)) := by
          rw [← SlopeSpace.ofVal_add, ← SlopeSpace.ofVal_sub, eq_sub_of_add_eq' hdeg_IU]
        have hrk_U_q : (H.objRank (U : C) : ℚ) =
            (H.objRank (s'.1 : C) : ℚ) +
              ((H.objRank (s₁.1 : C) : ℚ) - (H.objRank (I : C) : ℚ)) := by
          have hq : (H.objRank (I : C) : ℚ) + (H.objRank (U : C) : ℚ) =
              (H.objRank (s'.1 : C) : ℚ) + (H.objRank (s₁.1 : C) : ℚ) := by exact_mod_cast hrk_IU
          linarith
        obtain ⟨sl_s', hsl_s'⟩ : ∃ x, x = H.slope (s'.1 : C) := ⟨_, rfl⟩
        obtain ⟨sl_s₁, hsl_s₁⟩ : ∃ x, x = H.slope (s₁.1 : C) := ⟨_, rfl⟩
        obtain ⟨rk_diff, hrk_diff⟩ :
            ∃ x : ℚ, x = (H.objRank (s₁.1 : C) : ℚ) - (H.objRank (I : C) : ℚ) := ⟨_, rfl⟩
        have hstrict_slope :
            (H.objRank (U : C) : ℚ) • H.slope (s'.1 : C) < SlopeSpace.ofVal V (H.deg (U : C)) := by
          rw [← hsl_s', ← hsl_s₁] at hs'_lt_s₁
          rw [← hsl_s']
          rw [← hsl_s₁] at hI_deg_le
          calc (H.objRank (U : C) : ℚ) • sl_s'
              = (H.objRank (s'.1 : C) : ℚ) • sl_s' + rk_diff • sl_s' := by
                rw [hrk_U_q, ← hrk_diff, add_smul]
            _ < (H.objRank (s'.1 : C) : ℚ) • sl_s' + rk_diff • sl_s₁ := by
                rw [hrk_diff]
                exact add_lt_add_right (smul_lt_smul_of_pos_left hs'_lt_s₁ hdiff_pos)
                  ((H.objRank (s'.1 : C) : ℚ) • sl_s')
            _ = SlopeSpace.ofVal V (H.deg (s'.1 : C)) +
                  (SlopeSpace.ofVal V (H.deg (s₁.1 : C)) -
                    (H.objRank (I : C) : ℚ) • sl_s₁) := by
                rw [hsl_s', hrk_diff, hsl_s₁, sub_smul,
                  H.objRank_smul_slope (HNCategoryData.not_isZero_coe_of_ne_bot hs'),
                  H.objRank_smul_slope (HNCategoryData.not_isZero_coe_of_ne_bot hs₁_bot)]
            _ ≤ SlopeSpace.ofVal V (H.deg (s'.1 : C)) +
                  (SlopeSpace.ofVal V (H.deg (s₁.1 : C)) - SlopeSpace.ofVal V (H.deg (I : C))) :=
                add_le_add_right (sub_le_sub_left hI_deg_le _)
                  (SlopeSpace.ofVal V (H.deg (s'.1 : C)))
            _ = SlopeSpace.ofVal V (H.deg (U : C)) := by rw [hdeg_U_q]; abel
        let t : ℚ := (H.objRank (s'.1 : C) : ℚ) / (H.objRank (U : C) : ℚ)
        have ht_pos : 0 < t := div_pos
          (Nat.cast_pos.mpr (H.objRank_pos (HNCategoryData.not_isZero_coe_of_ne_bot hs'))) hU_pos
        have hU_mem : (H.objRank (U : C) : ℚ) ∈ ratIcc 0 (H.objRank X : ℚ) := by
          refine ⟨Nat.cast_nonneg _, ?_⟩; rw [← H.objRank_saturation U]
          exact_mod_cast subobj_objRank_le H (H.saturation U).1
        have hconc := H.isConcaveOnRatIcc_hnPolygon hX
          ⟨le_rfl, Nat.cast_nonneg _⟩ hU_mem ht_pos.le ((div_le_one hU_pos).mpr (by linarith))
        rw [show (1 - t) * 0 + t * (H.objRank (U : C) : ℚ) = (H.objRank (s'.1 : C) : ℚ) by
          dsimp [t]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hU_pos.ne'],
          H.hnPolygon_zero hX, smul_zero, zero_add] at hconc
        have hstrict_poly : SlopeSpace.ofVal V (H.deg (s'.1 : C)) <
            H.hnPolygon hX (H.objRank (s'.1 : C) : ℚ) := by
          calc SlopeSpace.ofVal V (H.deg (s'.1 : C))
              = (H.objRank (s'.1 : C) : ℚ) • sl_s' :=
                (hsl_s' ▸ H.objRank_smul_slope (HNCategoryData.not_isZero_coe_of_ne_bot hs')).symm
            _ = t • ((H.objRank (U : C) : ℚ) • sl_s') := by
                dsimp [t]; rw [← mul_smul, div_mul_cancel₀ _ hU_pos.ne']
            _ < t • SlopeSpace.ofVal V (H.deg (U : C)) :=
                smul_lt_smul_of_pos_left (hsl_s' ▸ hstrict_slope) ht_pos
            _ ≤ t • H.hnPolygon hX (H.objRank (U : C) : ℚ) :=
                smul_le_smul_of_nonneg_left hU_deg_le ht_pos.le
            _ ≤ H.hnPolygon hX (H.objRank (s'.1 : C) : ℚ) := hconc
        exact ⟨hstrict_poly.le, fun heq_absurd ↦ absurd heq_absurd hstrict_poly.ne⟩

/-- Proposition `(7.3)(a)`: for any nonzero subobject `X'` of `X`,
`deg(X') ≤ HN(X)(rk(X'))`. -/
theorem HNCategoryData.deg_le_hnPolygon_objRank (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) (X' : Subobject X) (hX' : X' ≠ ⊥) :
    SlopeSpace.ofVal V (H.deg (X' : C)) ≤ H.hnPolygon hX (H.objRank (X' : C) : ℚ) := by
  let s' := H.saturation X'
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero ((H.hnFiltration hX).length_pos H hX).ne'
  have h1 := (strictSubobj_hnPolygon_bound_and_eq H N hX hN s'
    (fun h0 ↦ hX' (le_bot_iff.mp (h0 ▸ H.le_saturation X')))).1
  rw [H.objRank_saturation X'] at h1
  exact (SlopeSpace.ofVal_le_iff.mpr (H.deg_le_deg_saturation X')).trans h1

/-- Proposition `(7.3)(b)`: if `deg(X') = HN(X)(rk(X'))` for a nonzero subobject `X'` of `X`,
then `X_i ≤ X' ≤ X_{i+1}` for every step `i : Fin (H.hnFiltration hX).length` with
`rk(X_i) ≤ rk(X') ≤ rk(X_{i+1})`. -/
theorem HNCategoryData.step_le_and_le_step_of_deg_eq_hnPolygon (H : HNCategoryData E D F V)
    {X : C} (hX : ¬ IsZero X) (X' : Subobject X) (hX' : X' ≠ ⊥)
    (heq : SlopeSpace.ofVal V (H.deg (X' : C)) = H.hnPolygon hX (H.objRank (X' : C) : ℚ))
    (i : Fin (H.hnFiltration hX).length)
    (hrk₁ : H.objRank (((H.hnFiltration hX).step i.castSucc).1 : C) ≤ H.objRank (X' : C))
    (hrk₂ : H.objRank (X' : C) ≤ H.objRank (((H.hnFiltration hX).step i.succ).1 : C)) :
    ((H.hnFiltration hX).step i.castSucc).1 ≤ X' ∧ X' ≤ ((H.hnFiltration hX).step i.succ).1 := by
  let s' := H.saturation X'
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero ((H.hnFiltration hX).length_pos H hX).ne'
  obtain ⟨hs'_le, hs'_eq⟩ := strictSubobj_hnPolygon_bound_and_eq H N hX hN s'
    (fun h0 ↦ hX' (le_bot_iff.mp (h0 ▸ H.le_saturation X')))
  have hdeg_sat : H.deg (X' : C) = H.deg (s'.1 : C) := by
    apply SlopeSpace.ofVal_injective
    apply le_antisymm (SlopeSpace.ofVal_le_iff.mpr (H.deg_le_deg_saturation X'))
    rw [heq, ← H.objRank_saturation X']; exact hs'_le
  have hX'_eq_s' : X' = s'.1 := (congrArg Subtype.val
    (H.saturation_coe_strict ⟨X', (H.deg_eq_deg_saturation_iff X').mp hdeg_sat⟩)).symm
  rw [hX'_eq_s'] at heq hrk₁ hrk₂ ⊢; exact hs'_eq heq i hrk₁ hrk₂

/-- Proposition `(7.3)(c)` (upper bound): every rational convex combination of HN endpoints
`(rk(Y_j), deg(Y_j))` of nonzero subobjects `Y_j` of `X` lies on or below `HN(X)`. -/
theorem HNCategoryData.hnPolygon_upper_convex_hull_le (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) {m : ℕ} (Y : Fin m → Subobject X) (hY : ∀ j, Y j ≠ ⊥)
    (w : Fin m → ℚ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    ∑ j, w j • SlopeSpace.ofVal V (H.deg (Y j : C)) ≤
      H.hnPolygon hX (∑ j, w j * (H.objRank (Y j : C) : ℚ)) := by
  calc ∑ j, w j • SlopeSpace.ofVal V (H.deg (Y j : C))
      ≤ ∑ j, w j • H.hnPolygon hX (H.objRank (Y j : C) : ℚ) :=
        Finset.sum_le_sum fun j _ ↦
          smul_le_smul_of_nonneg_left (H.deg_le_hnPolygon_objRank hX (Y j) (hY j)) (hw0 j)
    _ ≤ H.hnPolygon hX (∑ j, w j * (H.objRank (Y j : C) : ℚ)) :=
        (H.isConcaveOnRatIcc_hnPolygon hX).sum_smul_le
          (fun j ↦ (H.objRank (Y j : C) : ℚ)) w
          (fun j ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast subobj_objRank_le H (Y j)⟩) hw0 hw1

/-- Proposition `(7.3)(c)` (attainment): every point `(x, HN(X)(x))` on `[0, rk(X)]_ℚ` is a
convex combination of consecutive HN filtration step endpoints `(rk(X_i), deg(X_i))` and
`(rk(X_{i+1}), deg(X_{i+1}))`. -/
theorem HNCategoryData.hnPolygon_eq_convex_comb_steps (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank X : ℚ)) :
    ∃ (i : Fin (H.hnFiltration hX).length) (t : ℚ),
      0 ≤ t ∧ t ≤ 1 ∧
      (1 - t) * (H.objRank (((H.hnFiltration hX).step i.castSucc).1 : C) : ℚ) +
        t * (H.objRank (((H.hnFiltration hX).step i.succ).1 : C) : ℚ) = x ∧
      (1 - t) • SlopeSpace.ofVal V (H.deg (((H.hnFiltration hX).step i.castSucc).1 : C)) +
        t • SlopeSpace.ofVal V (H.deg (((H.hnFiltration hX).step i.succ).1 : C)) =
        H.hnPolygon hX x := by
  let filt := H.hnFiltration hX; let w := hnWidths H filt; let μ := hnSlopes H filt
  obtain ⟨i, hi1, hi2⟩ := exists_segment_of_mem_ratIcc (filt.length_pos H hX) w
    (by rw [totalWidth_hnWidths]; exact hx)
  have hrk_cs : (cumWidth w i.1 : ℚ) = (H.objRank ((filt.step i.castSucc).1 : C) : ℚ) := by
    rw [cumWidth_hnWidths_eq_step_objRank H filt (Nat.le_of_lt i.2)]; rfl
  have hrk_sc : (cumWidth w (i.1 + 1) : ℚ) = (H.objRank ((filt.step i.succ).1 : C) : ℚ) := by
    rw [cumWidth_hnWidths_eq_step_objRank H filt (Nat.succ_le_of_lt i.2)]; rfl
  have hwi_pos : (0 : ℚ) < (w i : ℚ) := Nat.cast_pos.mpr
    (H.objRank_pos (H.not_isZero_graded filt.toStrictFiltration filt.graded
      filt.graded_conflation i))
  have hdiff_rk : (cumWidth w (i.1 + 1) : ℚ) - (cumWidth w i.1 : ℚ) = (w i : ℚ) := by
    rw [cumWidth_succ w i.2]; push_cast; ring
  let t : ℚ := (x - (cumWidth w i.1 : ℚ)) / (w i : ℚ)
  refine ⟨i, t, div_nonneg (sub_nonneg.mpr hi1) hwi_pos.le,
    (div_le_one hwi_pos).mpr (by linarith), ?_, ?_⟩
  · rw [← hrk_cs, ← hrk_sc]; dsimp [t]
    rw [show (cumWidth w (i.1 + 1) : ℚ) = (cumWidth w i.1 : ℚ) + (w i : ℚ) by linarith]
    field_simp [hwi_pos.ne']; ring
  · have hval_cs : evalConcavePolygon w μ (cumWidth w i.1 : ℚ) =
        SlopeSpace.ofVal V (H.deg ((filt.step i.castSucc).1 : C)) :=
      hnFiltrationPolygon_cumWidth_eq_step_deg H filt (Nat.le_of_lt i.2)
    have hval_sc : evalConcavePolygon w μ (cumWidth w (i.1 + 1) : ℚ) =
        SlopeSpace.ofVal V (H.deg ((filt.step i.succ).1 : C)) :=
      hnFiltrationPolygon_cumWidth_eq_step_deg H filt (Nat.succ_le_of_lt i.2)
    have hseg_end := evalConcavePolygon_segment w μ i (by linarith) le_rfl
    rw [hval_sc, hval_cs, hdiff_rk] at hseg_end
    have hseg_x : H.hnPolygon hX x = SlopeSpace.ofVal V (H.deg ((filt.step i.castSucc).1 : C)) +
        (x - (cumWidth w i.1 : ℚ)) • μ i := by
      change evalConcavePolygon w μ x = _; rw [evalConcavePolygon_segment w μ i hi1 hi2, hval_cs]
    rw [hseg_x, show (x - (cumWidth w i.1 : ℚ)) • μ i = t • ((w i : ℚ) • μ i) by
      dsimp [t]; rw [← mul_smul, div_mul_cancel₀ _ hwi_pos.ne'],
      eq_sub_of_add_eq' hseg_end.symm, sub_smul, one_smul, smul_sub]; abel

/-- Proposition `(7.3)(d)`: for any nonzero subobject `X'` of `X`, `HN(X')(x) ≤ HN(X)(x)` for
all `x ∈ [0, rk(X')]_ℚ`. -/
theorem HNCategoryData.hnPolygon_le_of_subobject (H : HNCategoryData E D F V) {X : C}
    (hX : ¬ IsZero X) {X' : Subobject X} (hX' : ¬ IsZero (X' : C))
    {x : ℚ} (hx : x ∈ ratIcc 0 (H.objRank (X' : C) : ℚ)) :
    H.hnPolygon hX' x ≤ H.hnPolygon hX x := by
  obtain ⟨i, t, ht0, ht1, hcomb_x, hcomb_y⟩ := H.hnPolygon_eq_convex_comb_steps hX' hx
  let filt' := H.hnFiltration hX'
  have hb_ne : (filt'.step i.succ).1 ≠ ⊥ := fun h0 ↦
    (filt'.strictMono (Fin.castSucc_lt_succ (i := i))).not_ge (Subtype.mk_le_mk.mpr (h0 ▸ bot_le))
  have hb_le : SlopeSpace.ofVal V (H.deg ((filt'.step i.succ).1 : C)) ≤
      H.hnPolygon hX (H.objRank ((filt'.step i.succ).1 : C) : ℚ) := by
    rw [← H.deg_of_iso (extendSubobjectIso X' _), H.objRank_def,
      ← H.rk_of_iso (F.mapIso (extendSubobjectIso X' _)), ← H.objRank_def]
    exact H.deg_le_hnPolygon_objRank hX (extendSubobject X' (filt'.step i.succ).1)
      ((extendSubobject_ne_bot_iff X' _).mpr hb_ne)
  have ha_le : SlopeSpace.ofVal V (H.deg ((filt'.step i.castSucc).1 : C)) ≤
      H.hnPolygon hX (H.objRank ((filt'.step i.castSucc).1 : C) : ℚ) := by
    by_cases hYa_bot : (filt'.step i.castSucc).1 = ⊥
    · have h0 := (HNCategoryData.isZero_coe_iff_eq_bot _).mpr hYa_bot
      rw [H.deg_zero_of_isZero h0, H.objRank_zero_of_isZero h0, SlopeSpace.ofVal_zero,
        Nat.cast_zero, H.hnPolygon_zero hX]
    · rw [← H.deg_of_iso (extendSubobjectIso X' _), H.objRank_def,
        ← H.rk_of_iso (F.mapIso (extendSubobjectIso X' _)), ← H.objRank_def]
      exact H.deg_le_hnPolygon_objRank hX (extendSubobject X' (filt'.step i.castSucc).1)
        ((extendSubobject_ne_bot_iff X' _).mpr hYa_bot)
  have hX'_rk_le : (H.objRank (X' : C) : ℚ) ≤ (H.objRank X : ℚ) := by
    exact_mod_cast subobj_objRank_le H X'
  have hmem_a : (H.objRank ((filt'.step i.castSucc).1 : C) : ℚ) ∈ ratIcc 0 (H.objRank X : ℚ) :=
    ⟨Nat.cast_nonneg _,
      (by exact_mod_cast subobj_objRank_le H (filt'.step i.castSucc).1 :
        (H.objRank ((filt'.step i.castSucc).1 : C) : ℚ) ≤ (H.objRank (X' : C) : ℚ)).trans
        hX'_rk_le⟩
  have hmem_b : (H.objRank ((filt'.step i.succ).1 : C) : ℚ) ∈ ratIcc 0 (H.objRank X : ℚ) :=
    ⟨Nat.cast_nonneg _,
      (by exact_mod_cast subobj_objRank_le H (filt'.step i.succ).1 :
        (H.objRank ((filt'.step i.succ).1 : C) : ℚ) ≤ (H.objRank (X' : C) : ℚ)).trans
        hX'_rk_le⟩
  rw [← hcomb_y, ← hcomb_x]
  exact (add_le_add (smul_le_smul_of_nonneg_left ha_le (sub_nonneg.mpr ht1))
    (smul_le_smul_of_nonneg_left hb_le ht0)).trans
    ((H.isConcaveOnRatIcc_hnPolygon hX) hmem_a hmem_b ht0 ht1)

end SubobjectBounds

end

end Papers.arxiv_2003_11950
