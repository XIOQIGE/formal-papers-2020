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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2009_11424.Defs
public import Papers.arxiv_2009_11424.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuity and Topological Continuity on $\mathbb{R}^{Z_<}$ (Sections 5.3 and 5.4)

This module formalizes Sections 5.3 and 5.4 of the paper on continuity notions in $\mathbb{R}$ and
$\mathbb{R}^{Z_<}$:

- Definitions 5.13 and 5.14 (`IsEDClassAt`/`IsEDClassOn`/`IsEDClass`,
  `IsEDAt`/`IsEDOn`/`IsED`), Remark 5.16 (equivalence on $\mathbb{R}$ and identification with
  Mathlib continuity), and Proposition 5.15 (together with its swapped-predicate erratum and a
  repaired witness for $\mathrm{ED}_{\mathrm{CLASS}} \land \neg \mathrm{ED}$).
- Properties 5.17 and 5.18 (`HasEVPOn`, `HasIVPOn`, `HasSubintervalIVPOn`), Theorem 5.19
  ($\mathrm{ED} \to \mathrm{EVP}$ and $\mathrm{ED} \to \mathrm{IVP}$ on $\mathbb{R}$), Theorem 5.20
  ($\mathrm{ED} \land \neg \mathrm{EVP}$ on $\mathbb{R}^{Z_<}$, refuting the paper's Thomae-halo
  witness and proving the theorem via a repaired witness), and Remark 5.21 (infinitesimal fractal
  lift and its shift behavior under multiplication by $\omega$ vs. $\varepsilon$).
- All twelve implication and non-implication arrows of Figure 1 on $\mathbb{R}$ and
  $\mathbb{R}^{Z_<}$, plus Theorem 5.22 ($x \mapsto x^2$ lacks the IVP on $\mathbb{R}^{Z_<}$ since
  $\varepsilon$ has no square root in $\mathbb{R}^{Z_<}$, while $\mathrm{id}$ satisfies the IVP on
  both $\mathbb{R}$ and $\mathbb{R}^{Z_<}$).
- Section 5.4: subspace `St`-continuity and `e`-continuity (`IsStContinuousOn`, `IsEContinuousOn`),
  their equivalence with Mathlib subspace `Continuous`, and Theorems 5.38 and 5.39 characterizing
  them by `IsEDClassOn` and `IsEDOn`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_11424

noncomputable section

/-! ### Helper Arithmetic and Order Lemmas -/

private theorem ite_of_true {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_of_false {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem dite_of_true {α : Sort*} {P : Prop} {d : Decidable P}
    {a : P → α} {b : ¬ P → α} (h : P) : @dite α P d a b = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem dite_of_false {α : Sort*} {P : Prop} {d : Decidable P}
    {a : P → α} {b : ¬ P → α} (h : ¬ P) : @dite α P d a b = b h := by
  cases d with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem one_div_pnat_pos_of_ordered {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ+) : (0 : R) < (1 : R) / (n : R) :=
  div_pos one_pos (Nat.cast_pos.mpr n.pos)

private theorem isInfinitesimal_lt {R : Type*} [Field R] [LinearOrder R] {x : R}
    (hx : IsInfinitesimal x) (n : ℕ+) : |x| < (1 : R) / (n : R) := by
  rw [isInfinitesimal_def] at hx; exact hx n

private theorem eps_lt_one_div_pnat (n : ℕ+) : eps < (1 : Rzl) / (n : Rzl) := by
  simpa [abs_of_pos eps_pos] using isInfinitesimal_lt isInfinitesimal_eps n

private theorem isInfinitesimal_of_abs_lt_eps {x : Rzl} (hx : |x| < eps) : IsInfinitesimal x := by
  rw [isInfinitesimal_def]; intro n; exact lt_trans hx (eps_lt_one_div_pnat n)

private theorem isInfinitesimal_iff_isFinite_and_st_eq {x : Rzl} {r : ℝ} :
    IsInfinitesimal (x - ofReal r) ↔ IsFinite x ∧ st x = r := by
  rw [isInfinitesimal_iff_coeff, isFinite_iff_coeff, st_def]
  constructor
  · intro h
    refine ⟨fun z hz => by simpa [hz.ne] using h z hz.le, by simpa [sub_eq_zero] using h 0 le_rfl⟩
  · rintro ⟨hfin, hst⟩ z hz
    rcases lt_or_eq_of_le hz with hlt | rfl
    · simp [hlt.ne, hfin z hlt]
    · simp [hst]

private theorem isFinite_of_mem_Icc_ofReal {r s : ℝ} {x : Rzl}
    (hx : x ∈ Set.Icc (ofReal r) (ofReal s)) : IsFinite x := by
  rw [isFinite_iff_exists_real]
  refine ⟨max |r| |s| + 1, abs_lt.mpr ⟨?_, ?_⟩⟩
  · have hr : -(max |r| |s| + 1) < r := by
      linarith [neg_abs_le r, le_max_left |r| |s|]
    exact lt_of_lt_of_le (by simpa [map_neg] using ofReal_lt_ofReal.mpr hr) hx.1
  · have hs : s < max |r| |s| + 1 := by
      linarith [le_abs_self s, le_max_right |r| |s|]
    exact lt_of_le_of_lt hx.2 (ofReal_lt_ofReal.mpr hs)

private theorem st_le_st_of_isFinite_le {x y : Rzl}
    (hx : IsFinite x) (hy : IsFinite y) (hxy : x ≤ y) : st x ≤ st y := by
  by_contra hlt
  push Not at hlt
  rw [st_def, st_def] at hlt
  have hgt : y < x := (lt_iff_lex _ _).mpr
    ⟨0, fun j hj => by rw [isFinite_iff_coeff.mp hy j hj, isFinite_iff_coeff.mp hx j hj], hlt⟩
  exact not_lt_of_ge hxy hgt

private theorem lt_of_isFinite_st_lt {x y : Rzl}
    (hx : IsFinite x) (hy : IsFinite y) (hst : st x < st y) : x < y := by
  rw [st_def, st_def] at hst
  exact (lt_iff_lex _ _).mpr
    ⟨0, fun j hj => by rw [isFinite_iff_coeff.mp hx j hj, isFinite_iff_coeff.mp hy j hj], hst⟩

/-! ### Section 5.3: Classical and Infinitesimal $\varepsilon$-$\delta$ Continuity -/

/-- Classical $\varepsilon$-$\delta$ continuity (`ED_CLASS`, Definition 5.13) at a point `a`. -/
def IsEDClassAt {R : Type*} [Field R] [LinearOrder R] (f : R → R) (a : R) : Prop :=
  ∀ n : ℕ+, ∃ m : ℕ+, ∀ x : R, |x - a| < (1 : R) / (m : R) → |f x - f a| < (1 : R) / (n : R)

theorem isEDClassAt_def {R : Type*} [Field R] [LinearOrder R] (f : R → R) (a : R) :
    IsEDClassAt f a =
      ∀ n : ℕ+, ∃ m : ℕ+, ∀ x : R,
        |x - a| < (1 : R) / (m : R) → |f x - f a| < (1 : R) / (n : R) := by rfl

/-- Classical $\varepsilon$-$\delta$ continuity (`ED_CLASS`, Definition 5.13) on a set `I`. -/
def IsEDClassOn {R : Type*} [Field R] [LinearOrder R] (I : Set R) (f : R → R) : Prop :=
  ∀ a ∈ I, ∀ n : ℕ+, ∃ m : ℕ+, ∀ x ∈ I,
    |x - a| < (1 : R) / (m : R) → |f x - f a| < (1 : R) / (n : R)

theorem isEDClassOn_def {R : Type*} [Field R] [LinearOrder R] (I : Set R) (f : R → R) :
    IsEDClassOn I f =
      ∀ a ∈ I, ∀ n : ℕ+, ∃ m : ℕ+, ∀ x ∈ I,
        |x - a| < (1 : R) / (m : R) → |f x - f a| < (1 : R) / (n : R) := by rfl

/-- Global classical $\varepsilon$-$\delta$ continuity (`ED_CLASS`, Definition 5.13). -/
def IsEDClass {R : Type*} [Field R] [LinearOrder R] (f : R → R) : Prop :=
  ∀ a : R, IsEDClassAt f a

theorem isEDClass_def {R : Type*} [Field R] [LinearOrder R] (f : R → R) :
    IsEDClass f = ∀ a : R, IsEDClassAt f a := by rfl

theorem isEDClass_iff_isEDClassOn_univ {R : Type*} [Field R] [LinearOrder R] (f : R → R) :
    IsEDClass f ↔ IsEDClassOn Set.univ f := by
  simp [isEDClass_def, isEDClassAt_def, isEDClassOn_def]

/-- General ordered-group $\varepsilon$-$\delta$ continuity (`ED`, Definition 5.14) at a point `c`.
-/
def IsEDAt {R : Type*} [AddCommGroup R] [LinearOrder R] (f : R → R) (c : R) : Prop :=
  ∀ e₁ : R, 0 < e₁ → ∃ e₂ : R, 0 < e₂ ∧ ∀ x : R, |x - c| < e₂ → |f x - f c| < e₁

theorem isEDAt_def {R : Type*} [AddCommGroup R] [LinearOrder R] (f : R → R) (c : R) :
    IsEDAt f c =
      ∀ e₁ : R, 0 < e₁ → ∃ e₂ : R, 0 < e₂ ∧ ∀ x : R, |x - c| < e₂ → |f x - f c| < e₁ := by rfl

/-- General ordered-group $\varepsilon$-$\delta$ continuity (`ED`, Definition 5.14) on a set `I`.
-/
def IsEDOn {R : Type*} [AddCommGroup R] [LinearOrder R] (I : Set R) (f : R → R) : Prop :=
  ∀ c ∈ I, ∀ e₁ : R, 0 < e₁ → ∃ e₂ : R, 0 < e₂ ∧ ∀ x ∈ I, |x - c| < e₂ → |f x - f c| < e₁

theorem isEDOn_def {R : Type*} [AddCommGroup R] [LinearOrder R] (I : Set R) (f : R → R) :
    IsEDOn I f =
      ∀ c ∈ I, ∀ e₁ : R, 0 < e₁ →
        ∃ e₂ : R, 0 < e₂ ∧ ∀ x ∈ I, |x - c| < e₂ → |f x - f c| < e₁ := by rfl

/-- Global ordered-group $\varepsilon$-$\delta$ continuity (`ED`, Definition 5.14). -/
def IsED {R : Type*} [AddCommGroup R] [LinearOrder R] (f : R → R) : Prop :=
  ∀ c : R, IsEDAt f c

theorem isED_def {R : Type*} [AddCommGroup R] [LinearOrder R] (f : R → R) :
    IsED f = ∀ c : R, IsEDAt f c := by rfl

theorem isED_iff_isEDOn_univ {R : Type*} [AddCommGroup R] [LinearOrder R] (f : R → R) :
    IsED f ↔ IsEDOn Set.univ f := by
  simp [isED_def, isEDAt_def, isEDOn_def]

theorem isEDOn_of_isED {R : Type*} [AddCommGroup R] [LinearOrder R] {f : R → R}
    (hf : IsED f) (I : Set R) : IsEDOn I f := fun c _ e₁ he₁ => by
  rcases hf c e₁ he₁ with ⟨e₂, he₂, h⟩
  exact ⟨e₂, he₂, fun x _ hx => h x hx⟩

theorem isEDOn_mono {R : Type*} [AddCommGroup R] [LinearOrder R] {I J : Set R} {f : R → R}
    (hf : IsEDOn J f) (hIJ : I ⊆ J) : IsEDOn I f := fun c hc e₁ he₁ => by
  rcases hf c (hIJ hc) e₁ he₁ with ⟨e₂, he₂, h⟩
  exact ⟨e₂, he₂, fun x hx => h x (hIJ hx)⟩

/-! ### Remark 5.16: Infinitesimals and Equivalence of `ED_CLASS` and `ED` on `ℝ` -/

/-- Remark 5.16 (1): In $\mathbb{R}$, the set $\Delta$ of infinitesimals is `{0}`. -/
theorem infinitesimalSet_real_eq_singleton_zero : InfinitesimalSet ℝ = {0} := by
  ext x; simp [isInfinitesimal_real_iff]

/-- Remark 5.16 (2), pointwise: `ED_CLASS` and `ED` coincide at every point of `ℝ`. -/
theorem isEDClassAt_real_iff_isEDAt (f : ℝ → ℝ) (a : ℝ) : IsEDClassAt f a ↔ IsEDAt f a := by
  constructor
  · intro h e₁ he₁
    rcases exists_nat_one_div_lt he₁ with ⟨k, hk⟩
    rcases h ⟨k + 1, Nat.succ_pos k⟩ with ⟨m, hm⟩
    refine ⟨1 / (m : ℝ), by positivity, fun x hx => lt_trans (hm x hx) ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hk
  · intro h n
    rcases h (1 / (n : ℝ)) (by positivity) with ⟨e₂, he₂, he⟩
    rcases exists_nat_one_div_lt he₂ with ⟨k, hk⟩
    refine ⟨⟨k + 1, Nat.succ_pos k⟩, fun x hx => he x (lt_trans hx ?_)⟩
    simpa [Nat.cast_add, Nat.cast_one] using hk

/-- Remark 5.16 (2), on subsets: `ED_CLASS` and `ED` coincide on every subset `I ⊆ ℝ`. -/
theorem isEDClassOn_real_iff_isEDOn (I : Set ℝ) (f : ℝ → ℝ) : IsEDClassOn I f ↔ IsEDOn I f := by
  constructor
  · intro h c hc e₁ he₁
    rcases exists_nat_one_div_lt he₁ with ⟨k, hk⟩
    rcases h c hc ⟨k + 1, Nat.succ_pos k⟩ with ⟨m, hm⟩
    refine ⟨1 / (m : ℝ), by positivity, fun x hx hxc => lt_trans (hm x hx hxc) ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hk
  · intro h c hc n
    rcases h c hc (1 / (n : ℝ)) (by positivity) with ⟨e₂, he₂, he⟩
    rcases exists_nat_one_div_lt he₂ with ⟨k, hk⟩
    refine ⟨⟨k + 1, Nat.succ_pos k⟩, fun x hx hxc => he x hx (lt_trans hxc ?_)⟩
    simpa [Nat.cast_add, Nat.cast_one] using hk

/-- Remark 5.16 (2), global: `ED_CLASS` and `ED` coincide globally on `ℝ`. -/
theorem isEDClass_real_iff_isED (f : ℝ → ℝ) : IsEDClass f ↔ IsED f :=
  forall_congr' fun a => isEDClassAt_real_iff_isEDAt f a

/-- On `ℝ`, `IsEDAt f c` coincides with Mathlib's `ContinuousAt f c`. -/
theorem isEDAt_real_iff_continuousAt (f : ℝ → ℝ) (c : ℝ) : IsEDAt f c ↔ ContinuousAt f c := by
  rw [Metric.continuousAt_iff]; simp only [Real.dist_eq, isEDAt_def]

/-- On `ℝ`, `IsEDOn I f` coincides with Mathlib's `ContinuousOn f I`. -/
theorem isEDOn_real_iff_continuousOn (I : Set ℝ) (f : ℝ → ℝ) : IsEDOn I f ↔ ContinuousOn f I := by
  rw [Metric.continuousOn_iff]; simp only [Real.dist_eq, isEDOn_def]

/-! ### Proposition 5.15 (`prop:fedclassnoted`) and Erratum 5 -/

/-- The indicator function $\mathbf{1}_\Delta$ of the infinitesimal halo $\Delta$ in `Rzl`
(Proposition 5.15). -/
def deltaIndicator (x : Rzl) : Rzl :=
  @ite Rzl (IsInfinitesimal x) (Classical.propDecidable _) 1 0

theorem deltaIndicator_def (x : Rzl) :
    deltaIndicator x = @ite Rzl (IsInfinitesimal x) (Classical.propDecidable _) 1 0 := by rfl

theorem deltaIndicator_of_isInfinitesimal {x : Rzl} (hx : IsInfinitesimal x) :
    deltaIndicator x = 1 := ite_of_true hx

theorem deltaIndicator_of_not_isInfinitesimal {x : Rzl} (hx : ¬ IsInfinitesimal x) :
    deltaIndicator x = 0 := ite_of_false hx

/-- Proposition 5.15 (prose direction): $\mathbf{1}_\Delta$ is `ED`-continuous on `Rzl`. -/
theorem isED_deltaIndicator : IsED deltaIndicator := by
  intro c e₁ he₁
  refine ⟨eps, eps_pos, fun x hx => ?_⟩
  have hinf : IsInfinitesimal (x - c) := isInfinitesimal_of_abs_lt_eps hx
  have hiff : IsInfinitesimal x ↔ IsInfinitesimal c :=
    ⟨fun h => by rw [show c = x - (x - c) by ring]; exact isInfinitesimal_sub h hinf,
     fun h => by rw [show x = c + (x - c) by ring]; exact isInfinitesimal_add h hinf⟩
  by_cases hc : IsInfinitesimal c
  · rw [deltaIndicator_of_isInfinitesimal (hiff.mpr hc), deltaIndicator_of_isInfinitesimal hc,
      sub_self, abs_zero]
    exact he₁
  · rw [deltaIndicator_of_not_isInfinitesimal (mt hiff.mp hc),
      deltaIndicator_of_not_isInfinitesimal hc, sub_self, abs_zero]
    exact he₁

/-- Proposition 5.15 (prose direction and Erratum 5 refutation of the proof claim):
$\mathbf{1}_\Delta$ is NOT `ED_CLASS`-continuous on `Rzl`. -/
theorem not_isEDClass_deltaIndicator : ¬ IsEDClass deltaIndicator := by
  intro h
  rcases h 0 1 with ⟨m, hm⟩
  let x : Rzl := (1 : Rzl) / ((2 * m : ℕ+) : Rzl)
  have hx_pos : (0 : Rzl) < x := one_div_pnat_pos_of_ordered (2 * m)
  have hx_lt : |x - 0| < (1 : Rzl) / (m : Rzl) := by
    rw [sub_zero, abs_of_pos hx_pos]
    have hlt : (m : Rzl) < ((2 * m : ℕ+) : Rzl) := by
      have hm_pos : (0 : Rzl) < (m : Rzl) := Nat.cast_pos.mpr m.pos
      have h2m : ((2 * m : ℕ+) : Rzl) = (m : Rzl) + (m : Rzl) := by push_cast; ring
      linarith
    exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr m.pos) hlt
  have hx_not_inf : ¬ IsInfinitesimal x := fun hinf => by
    have := isInfinitesimal_lt hinf (2 * m)
    rw [abs_of_pos hx_pos] at this
    exact lt_irrefl x this
  have hres := hm x hx_lt
  rw [deltaIndicator_of_not_isInfinitesimal hx_not_inf,
    deltaIndicator_of_isInfinitesimal isInfinitesimal_zero] at hres
  norm_num at hres

/-- Combined Proposition 5.15 prose statement: `∃ f : Rzl → Rzl, IsED f ∧ ¬ IsEDClass f`. -/
theorem exists_isED_not_isEDClass_rzl : ∃ f : Rzl → Rzl, IsED f ∧ ¬ IsEDClass f :=
  ⟨deltaIndicator, isED_deltaIndicator, not_isEDClass_deltaIndicator⟩

/-- Repaired witness for the displayed formula of Proposition 5.15 (`ED_CLASS ∧ ¬ ED`):
`eps` at `0` and `0` elsewhere. -/
def epsZeroIndicator (x : Rzl) : Rzl :=
  @ite Rzl (x = 0) (Classical.propDecidable _) eps 0

theorem epsZeroIndicator_def (x : Rzl) :
    epsZeroIndicator x = @ite Rzl (x = 0) (Classical.propDecidable _) eps 0 := by rfl

theorem epsZeroIndicator_zero : epsZeroIndicator 0 = eps := ite_of_true rfl

theorem epsZeroIndicator_of_ne_zero {x : Rzl} (hx : x ≠ 0) : epsZeroIndicator x = 0 :=
  ite_of_false hx

/-- `epsZeroIndicator` is `ED_CLASS`-continuous on `Rzl`. -/
theorem isEDClass_epsZeroIndicator : IsEDClass epsZeroIndicator := by
  intro a n
  refine ⟨1, fun x _ => ?_⟩
  by_cases hx : x = 0 <;> by_cases ha : a = 0
  · subst hx; subst ha; simp
  · rw [hx, epsZeroIndicator_zero, epsZeroIndicator_of_ne_zero ha, sub_zero, abs_of_pos eps_pos]
    exact eps_lt_one_div_pnat n
  · rw [ha, epsZeroIndicator_of_ne_zero hx, epsZeroIndicator_zero, zero_sub, abs_neg,
      abs_of_pos eps_pos]
    exact eps_lt_one_div_pnat n
  · rw [epsZeroIndicator_of_ne_zero hx, epsZeroIndicator_of_ne_zero ha, sub_self, abs_zero]
    exact one_div_pnat_pos_of_ordered n

/-- `epsZeroIndicator` is NOT `ED`-continuous on `Rzl`. -/
theorem not_isED_epsZeroIndicator : ¬ IsED epsZeroIndicator := by
  intro h
  rcases h 0 eps eps_pos with ⟨e₂, he₂, hbound⟩
  have hhalf_pos : (0 : Rzl) < e₂ / 2 := half_pos he₂
  have hlt : |e₂ / 2 - 0| < e₂ := by rw [sub_zero, abs_of_pos hhalf_pos]; exact half_lt_self he₂
  have hres := hbound (e₂ / 2) hlt
  rw [epsZeroIndicator_of_ne_zero hhalf_pos.ne', epsZeroIndicator_zero, zero_sub, abs_neg,
    abs_of_pos eps_pos] at hres
  exact lt_irrefl eps hres

/-- Proposition 5.15 displayed formula (via repaired witness):
`∃ f : Rzl → Rzl, IsEDClass f ∧ ¬ IsED f`. -/
theorem exists_isEDClass_not_isED_rzl : ∃ f : Rzl → Rzl, IsEDClass f ∧ ¬ IsED f :=
  ⟨epsZeroIndicator, isEDClass_epsZeroIndicator, not_isED_epsZeroIndicator⟩

/-! ### Properties 5.17 & 5.18 (`EVP`, `IVP`) and Theorem 5.19 -/

/-- The Extreme Value Property (`EVP`, Property 5.17) on an interval/set `I`. -/
def HasEVPOn {R : Type*} [LinearOrder R] (I : Set R) (f : R → R) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f y ≤ f x

theorem hasEVPOn_def {R : Type*} [LinearOrder R] (I : Set R) (f : R → R) :
    HasEVPOn I f =
      ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f y ≤ f x := by rfl

/-- The Intermediate Value Property (`IVP`, Property 5.18) on `[a, b]`. -/
def HasIVPOn {R : Type*} [LinearOrder R] (a b : R) (f : R → R) : Prop :=
  ∀ c' ∈ Set.Ioo (f a) (f b), ∃ c ∈ Set.Ioo a b, f c = c'

theorem hasIVPOn_def {R : Type*} [LinearOrder R] (a b : R) (f : R → R) :
    HasIVPOn a b f = ∀ c' ∈ Set.Ioo (f a) (f b), ∃ c ∈ Set.Ioo a b, f c = c' := by rfl

/-- The Intermediate Value Property on every closed subinterval `[a, b] ⊆ I`. -/
def HasSubintervalIVPOn {R : Type*} [LinearOrder R] (I : Set R) (f : R → R) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b → HasIVPOn a b f

theorem hasSubintervalIVPOn_def {R : Type*} [LinearOrder R] (I : Set R) (f : R → R) :
    HasSubintervalIVPOn I f = ∀ a ∈ I, ∀ b ∈ I, a ≤ b → HasIVPOn a b f := by rfl

/-- Theorem 5.19: on `ℝ`, `ED`-continuity on an interval implies `EVP`. -/
theorem real_ed_implies_evp {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hf : IsEDOn I f) : HasEVPOn I f := by
  intro a ha b hb hab
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (isEDOn_real_iff_continuousOn _ _).mp (isEDOn_mono hf (hI.out ha hb))
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont with ⟨x, hx, hmax⟩
  exact ⟨x, hx, fun y hy => hmax hy⟩

/-- Figure 1(a), `ED → IVP`: on `ℝ`, `ED`-continuity on `[a, b]` implies `IVP` on `[a, b]`. -/
theorem real_ed_implies_ivp {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : IsEDOn (Set.Icc a b) f) : HasIVPOn a b f := by
  intro c' ⟨hfa, hfb⟩
  have hcont : ContinuousOn f (Set.Icc a b) := (isEDOn_real_iff_continuousOn _ _).mp hf
  rcases intermediate_value_Icc hab hcont ⟨hfa.le, hfb.le⟩ with ⟨c, ⟨hac, hcb⟩, hfc⟩
  refine ⟨c, ⟨lt_of_le_of_ne hac ?_, lt_of_le_of_ne hcb ?_⟩, hfc⟩
  · rintro rfl; exact hfa.ne hfc
  · rintro rfl; exact hfb.ne hfc.symm

/-- Figure 1(a), `ED → IVP` on subintervals: on `ℝ`, `ED`-continuity on an interval `I` implies
`HasSubintervalIVPOn I f`. -/
theorem real_ed_implies_subinterval_ivp {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hf : IsEDOn I f) : HasSubintervalIVPOn I f :=
  fun _ ha _ hb hab => real_ed_implies_ivp hab (isEDOn_mono hf (hI.out ha hb))

/-! ### Theorem 5.20 (`thm:edRZ<NotImpliesEVPRZ<`) and Erratum 6 -/

/-- The paper's Thomae-halo proof witness for Theorem 5.20: `1 / q.den` if `x` is infinitesimally
close to a rational `q`, and `0` otherwise. -/
def thomaeHaloFn (x : Rzl) : Rzl :=
  @dite Rzl (∃ q : ℚ, IsInfinitesimal (x - ofReal (q : ℝ))) (Classical.propDecidable _)
    (fun h => (1 : Rzl) / ((Classical.choose h).den : Rzl))
    (fun _ => 0)

theorem thomaeHaloFn_def (x : Rzl) :
    thomaeHaloFn x =
      @dite Rzl (∃ q : ℚ, IsInfinitesimal (x - ofReal (q : ℝ))) (Classical.propDecidable _)
        (fun h => (1 : Rzl) / ((Classical.choose h).den : Rzl))
        (fun _ => 0) := by rfl

private theorem rat_unique_of_isInfinitesimal_sub {x : Rzl} {q₁ q₂ : ℚ}
    (h₁ : IsInfinitesimal (x - ofReal (q₁ : ℝ)))
    (h₂ : IsInfinitesimal (x - ofReal (q₂ : ℝ))) : q₁ = q₂ :=
  Rat.cast_injective
    ((isInfinitesimal_iff_isFinite_and_st_eq.mp h₁).2.symm.trans
      (isInfinitesimal_iff_isFinite_and_st_eq.mp h₂).2)

theorem thomaeHaloFn_eq_of_isInfinitesimal {x : Rzl} {q : ℚ}
    (hq : IsInfinitesimal (x - ofReal (q : ℝ))) :
    thomaeHaloFn x = (1 : Rzl) / (q.den : Rzl) := by
  have hex : ∃ r : ℚ, IsInfinitesimal (x - ofReal (r : ℝ)) := ⟨q, hq⟩
  rw [thomaeHaloFn_def, dite_of_true hex,
    rat_unique_of_isInfinitesimal_sub (Classical.choose_spec hex) hq]

theorem thomaeHaloFn_eq_zero_of_not {x : Rzl}
    (h : ¬ ∃ q : ℚ, IsInfinitesimal (x - ofReal (q : ℝ))) :
    thomaeHaloFn x = 0 := dite_of_false h

/-- `thomaeHaloFn` is `ED`-continuous on all of `Rzl` (constant on every infinitesimal halo). -/
theorem isED_thomaeHaloFn : IsED thomaeHaloFn := by
  intro c e₁ he₁
  refine ⟨eps, eps_pos, fun x hx => ?_⟩
  have hinf : IsInfinitesimal (x - c) := isInfinitesimal_of_abs_lt_eps hx
  have hiff : ∀ q : ℚ,
      IsInfinitesimal (x - ofReal (q : ℝ)) ↔ IsInfinitesimal (c - ofReal (q : ℝ)) := fun q =>
    ⟨fun h => by
        rw [show c - ofReal (q : ℝ) = (x - ofReal (q : ℝ)) - (x - c) by ring]
        exact isInfinitesimal_sub h hinf,
     fun h => by
        rw [show x - ofReal (q : ℝ) = (c - ofReal (q : ℝ)) + (x - c) by ring]
        exact isInfinitesimal_add h hinf⟩
  by_cases hex : ∃ q : ℚ, IsInfinitesimal (c - ofReal (q : ℝ))
  · rcases hex with ⟨q, hq⟩
    rw [thomaeHaloFn_eq_of_isInfinitesimal ((hiff q).mpr hq),
      thomaeHaloFn_eq_of_isInfinitesimal hq, sub_self, abs_zero]
    exact he₁
  · have hnotx : ¬ ∃ q : ℚ, IsInfinitesimal (x - ofReal (q : ℝ)) := fun ⟨q, hq⟩ =>
      hex ⟨q, (hiff q).mp hq⟩
    rw [thomaeHaloFn_eq_zero_of_not hnotx, thomaeHaloFn_eq_zero_of_not hex, sub_self, abs_zero]
    exact he₁

/-- Erratum 6 (part 1): `thomaeHaloFn` is `ED`-continuous on `[1, 2]`. -/
theorem isEDOn_thomaeHaloFn : IsEDOn (Set.Icc (1 : Rzl) 2) thomaeHaloFn :=
  isEDOn_of_isED isED_thomaeHaloFn _

/-- Erratum 6 (part 2): contrary to the paper's proof of Theorem 5.20, `thomaeHaloFn` actually
satisfies `EVP` on `[1, 2]` (indeed on all of `Rzl`) by well-ordering of denominators in `ℕ`. -/
theorem hasEVPOn_thomaeHaloFn : HasEVPOn (Set.Icc (1 : Rzl) 2) thomaeHaloFn := by
  classical
  intro a _ b _ hab
  by_cases hex : ∃ d : ℕ,
      ∃ y ∈ Set.Icc a b, ∃ q : ℚ, IsInfinitesimal (y - ofReal (q : ℝ)) ∧ q.den = d
  · rcases Nat.find_spec hex with ⟨x, hxIcc, q₀, hq₀, hden₀⟩
    refine ⟨x, hxIcc, fun y hyIcc => ?_⟩
    rw [thomaeHaloFn_eq_of_isInfinitesimal hq₀]
    by_cases hy : ∃ q : ℚ, IsInfinitesimal (y - ofReal (q : ℝ))
    · rcases hy with ⟨q, hq⟩
      rw [thomaeHaloFn_eq_of_isInfinitesimal hq]
      have hle : q₀.den ≤ q.den := hden₀ ▸ Nat.find_min' hex ⟨y, hyIcc, q, hq, rfl⟩
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr q₀.pos) (by exact_mod_cast hle)
    · rw [thomaeHaloFn_eq_zero_of_not hy]
      exact (div_pos one_pos (Nat.cast_pos.mpr q₀.pos)).le
  · refine ⟨a, ⟨le_rfl, hab⟩, fun y hyIcc => ?_⟩
    have hny : ∀ z ∈ Set.Icc a b, ¬ ∃ q : ℚ, IsInfinitesimal (z - ofReal (q : ℝ)) :=
      fun z hz ⟨q, hq⟩ => hex ⟨q.den, z, hz, q, hq, rfl⟩
    rw [thomaeHaloFn_eq_zero_of_not (hny y hyIcc),
      thomaeHaloFn_eq_zero_of_not (hny a ⟨le_rfl, hab⟩)]

/-- Repaired witness for Theorem 5.20: `x` when `st x < 2`, and `0` otherwise. -/
def edNotEvpWitness (x : Rzl) : Rzl :=
  @ite Rzl (st x < 2) (Classical.propDecidable _) x 0

theorem edNotEvpWitness_def (x : Rzl) :
    edNotEvpWitness x = @ite Rzl (st x < 2) (Classical.propDecidable _) x 0 := by rfl

/-- The repaired witness `edNotEvpWitness` is `ED`-continuous on all of `Rzl`. -/
theorem isED_edNotEvpWitness : IsED edNotEvpWitness := by
  intro c e₁ he₁
  by_cases hc : st c < 2
  · refine ⟨min e₁ eps, lt_min he₁ eps_pos, fun x hx => ?_⟩
    have hst : st x = st c := st_eq_of_isInfinitesimal_sub
      (isInfinitesimal_of_abs_lt_eps (lt_of_lt_of_le hx (min_le_right _ _)))
    rw [edNotEvpWitness_def, edNotEvpWitness_def, ite_of_true (hst ▸ hc), ite_of_true hc]
    exact lt_of_lt_of_le hx (min_le_left _ _)
  · refine ⟨eps, eps_pos, fun x hx => ?_⟩
    have hst : st x = st c := st_eq_of_isInfinitesimal_sub (isInfinitesimal_of_abs_lt_eps hx)
    rw [edNotEvpWitness_def, edNotEvpWitness_def, ite_of_false (hst ▸ hc), ite_of_false hc,
      sub_self, abs_zero]
    exact he₁

/-- The repaired witness fails `EVP` on `[1, 2]`. -/
theorem not_hasEVPOn_edNotEvpWitness : ¬ HasEVPOn (Set.Icc (1 : Rzl) 2) edNotEvpWitness := by
  intro hevp
  have h12 : (1 : Rzl) ≤ 2 := by norm_num
  rcases hevp 1 ⟨le_rfl, h12⟩ 2 ⟨h12, le_rfl⟩ h12 with ⟨x, hxIcc, hmax⟩
  have hfin : IsFinite x := isFinite_of_mem_Icc_ofReal (r := 1) (s := 2)
    (by simpa [map_one, map_ofNat] using hxIcc)
  have h1_le_st : (1 : ℝ) ≤ st x := by
    simpa using st_le_st_of_isFinite_le (isFinite_ofReal 1) hfin (by simpa using hxIcc.1)
  by_cases hst : st x < 2
  · let r : ℝ := (st x + 2) / 2
    have hxr : st x < r := by dsimp only [r]; linarith
    have hr2 : r < 2 := by dsimp only [r]; linarith
    have h1r : (1 : ℝ) ≤ r := by dsimp only [r]; linarith
    have hy1 : (1 : Rzl) ≤ ofReal r := by
      have h := ofReal_le_ofReal.mpr h1r; rwa [map_one] at h
    have hy2 : ofReal r ≤ (2 : Rzl) := by
      have h := ofReal_le_ofReal.mpr hr2.le; rwa [map_ofNat] at h
    have hle := hmax (ofReal r) ⟨hy1, hy2⟩
    rw [edNotEvpWitness_def, edNotEvpWitness_def,
      ite_of_true (by simpa using hr2), ite_of_true hst] at hle
    exact not_lt_of_ge hle
      (lt_of_isFinite_st_lt hfin (isFinite_ofReal r) (by simpa using hxr))
  · have hle := hmax 1 ⟨le_rfl, h12⟩
    rw [edNotEvpWitness_def, edNotEvpWitness_def,
      ite_of_true (by norm_num : st (1 : Rzl) < 2), ite_of_false hst] at hle
    exact not_lt_of_ge hle one_pos

/-- Theorem 5.20 (`thm:edRZ<NotImpliesEVPRZ<`): there exists a function on `[1, 2]` in `Rzl` that
is `ED`-continuous yet fails `EVP`. -/
theorem exists_ed_not_evp_rzl :
    ∃ f : Rzl → Rzl, IsEDOn (Set.Icc (1 : Rzl) 2) f ∧ ¬ HasEVPOn (Set.Icc (1 : Rzl) 2) f :=
  ⟨edNotEvpWitness, isEDOn_of_isED isED_edNotEvpWitness _, not_hasEVPOn_edNotEvpWitness⟩

/-! ### Remark 5.21: Infinitesimal Fractal Lift -/

/-- The constant-tail fractal lift $F(x) = \langle \widehat{f(x)}, f(x), f(x), \dots \rangle$
of a real-valued function $f : \mathbb{R}^{Z_<} \to \mathbb{R}$ (Remark 5.21). -/
def fractalLift (f : Rzl → ℝ) (x : Rzl) : Rzl :=
  ofLeftFinite (fun z => if 0 ≤ z then f x else 0) 0
    (fun _ hz => ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr hz h))

theorem fractalLift_def (f : Rzl → ℝ) (x : Rzl) :
    fractalLift f x =
      ofLeftFinite (fun z => if 0 ≤ z then f x else 0) 0
        (fun _ hz => ite_eq_right_iff.mpr fun h => False.elim (not_le.mpr hz h)) := by rfl

/-- Remark 5.21 (left-shift self-similarity): `niOmega (omega * fractalLift f x) = fractalLift f x`.
-/
theorem niOmega_omega_mul_fractalLift (f : Rzl → ℝ) (x : Rzl) :
    niOmega (omega * fractalLift f x) = fractalLift f x := by
  ext z
  simp only [coeff_niOmega, coeff_omega_mul, fractalLift_def, coeff_ofLeftFinite]
  by_cases hz : 0 ≤ z
  · simp [hz, show 0 ≤ z + 1 by omega]
  · simp [hz]

/-- Remark 5.21 (shift-direction note): multiplying `fractalLift f x` by `eps` shifts the standard
part to `0`, so `niOmega (eps * fractalLift f x) ≠ fractalLift f x` whenever `f x ≠ 0`. -/
theorem niOmega_eps_mul_fractalLift_ne {f : Rzl → ℝ} {x : Rzl} (hfx : f x ≠ 0) :
    niOmega (eps * fractalLift f x) ≠ fractalLift f x := by
  intro heq
  have h0 := congrArg (fun y => coeff y 0) heq
  simp [fractalLift_def] at h0
  exact hfx h0.symm

/-! ### Figure 1 (`fig:RelationshipAmongThreeDefinitionsofContinuity`): All 12 Arrows -/

/-- Piecewise step function `0` on `x ≤ 1/2` and `5` on `x > 1/2`, witnessing `EVP ↛ ED` and
`EVP ↛ IVP` in both `ℝ` and `Rzl`. -/
def stepFn {R : Type*} [Field R] [LinearOrder R] (x : R) : R :=
  @ite R (x ≤ (1 : R) / 2) (Classical.propDecidable _) 0 5

theorem stepFn_def {R : Type*} [Field R] [LinearOrder R] (x : R) :
    stepFn x = @ite R (x ≤ (1 : R) / 2) (Classical.propDecidable _) 0 5 := by rfl

private theorem stepFn_mono {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Monotone (stepFn (R := R)) := by
  intro x y hxy
  rw [stepFn_def, stepFn_def]
  split_ifs with hx hy hy
  · exact le_rfl
  · norm_num
  · exact False.elim (hx (hxy.trans hy))
  · exact le_rfl

theorem hasEVPOn_stepFn {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (I : Set R) :
    HasEVPOn I (stepFn (R := R)) :=
  fun _ _ b _ hab => ⟨b, ⟨hab, le_rfl⟩, fun _ hy => stepFn_mono hy.2⟩

theorem not_isEDOn_stepFn {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ IsEDOn (Set.Icc (0 : R) 1) (stepFn (R := R)) := by
  intro hed
  rcases hed ((1 : R) / 2) ⟨by norm_num, by norm_num⟩ 1 one_pos with ⟨e₂, he₂, hbound⟩
  let d : R := min ((1 : R) / 2) (e₂ / 2)
  have hd_pos : (0 : R) < d := lt_min (by norm_num) (half_pos he₂)
  have hd_le1 : d ≤ (1 : R) / 2 := min_le_left _ _
  have hd_le2 : d ≤ e₂ / 2 := min_le_right _ _
  let x : R := (1 : R) / 2 + d
  have hx_mem : x ∈ Set.Icc (0 : R) 1 := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  have hx_lt : |x - (1 : R) / 2| < e₂ := by
    rw [show x - (1 : R) / 2 = d by ring, abs_of_pos hd_pos]
    linarith [half_lt_self he₂]
  have hres := hbound x hx_mem hx_lt
  have hnotle : ¬ x ≤ (1 : R) / 2 := by dsimp only [x]; linarith
  rw [stepFn_def, stepFn_def, ite_of_false hnotle, ite_of_true le_rfl, sub_zero,
    abs_of_pos (by norm_num : (0 : R) < 5)] at hres
  norm_num at hres

theorem not_hasIVPOn_stepFn {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    ¬ HasIVPOn (0 : R) 1 (stepFn (R := R)) := by
  intro hivp
  have hf0 : stepFn (0 : R) = 0 := by rw [stepFn_def, ite_of_true (by norm_num)]
  have hf1 : stepFn (1 : R) = 5 := by rw [stepFn_def, ite_of_false (by norm_num)]
  rcases hivp 3 (by rw [hf0, hf1]; exact ⟨by norm_num, by norm_num⟩) with ⟨c, _, hfc⟩
  rw [stepFn_def] at hfc
  split_ifs at hfc <;> norm_num at hfc

theorem not_hasSubintervalIVPOn_stepFn {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] : ¬ HasSubintervalIVPOn (Set.Icc (0 : R) 1) (stepFn (R := R)) :=
  fun h => not_hasIVPOn_stepFn (h 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one)

/-- Real Darboux function `(1 - x) * sin (1 / x)` for `x ≠ 0` and `0` at `0`, witnessing
`IVP ↛ ED` and `IVP ↛ EVP` on `[0, 1]` in `ℝ`. -/
def realDarbouxFn (x : ℝ) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable _) 0 ((1 - x) * Real.sin (1 / x))

theorem realDarbouxFn_def (x : ℝ) :
    realDarbouxFn x =
      @ite ℝ (x = 0) (Classical.propDecidable _) 0 ((1 - x) * Real.sin (1 / x)) := by rfl

private theorem realDarbouxFn_continuousOn_Icc_pos {a b : ℝ} (ha : 0 < a) :
    ContinuousOn realDarbouxFn (Set.Icc a b) := by
  have hcont : ContinuousOn (fun x : ℝ => (1 - x) * Real.sin (1 / x)) (Set.Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn.mul
      (Real.continuous_sin.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun _ hx => (lt_of_lt_of_le ha hx.1).ne'))
  exact hcont.congr fun _ hx => by rw [realDarbouxFn_def, ite_of_false (lt_of_lt_of_le ha hx.1).ne']

private theorem exists_peak_realDarbouxFn {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℝ, 0 < x ∧ x < δ ∧ Real.sin (1 / x) = 1 := by
  rcases exists_nat_gt (1 / (2 * Real.pi * δ)) with ⟨k, hk⟩
  let t : ℝ := 2 * (k : ℝ) * Real.pi + Real.pi / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_gt : 1 / δ < t := by
    have hmul := mul_lt_mul_of_pos_right hk (by positivity : 0 < 2 * Real.pi)
    have hlhs : 1 / (2 * Real.pi * δ) * (2 * Real.pi) = 1 / δ := by field_simp [hpi.ne']
    rw [hlhs] at hmul
    dsimp only [t]; linarith
  refine ⟨1 / t, by positivity, (one_div_lt ht_pos hδ).mpr ht_gt, ?_⟩
  rw [one_div_one_div]
  have : t = Real.pi / 2 + (k : ℕ) * (2 * Real.pi) := by dsimp only [t]; ring
  rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/-- `realDarbouxFn` satisfies `HasSubintervalIVPOn` on `[0, 1]`. -/
theorem hasSubintervalIVPOn_realDarbouxFn :
    HasSubintervalIVPOn (Set.Icc (0 : ℝ) 1) realDarbouxFn := by
  intro a ha b hb hab c' ⟨hfa, hfb⟩
  rcases lt_or_eq_of_le ha.1 with ha_pos | ha0
  · exact real_ed_implies_ivp hab
      ((isEDOn_real_iff_continuousOn _ _).mpr (realDarbouxFn_continuousOn_Icc_pos ha_pos))
      c' ⟨hfa, hfb⟩
  · subst ha0
    have hf0 : realDarbouxFn 0 = 0 := ite_of_true rfl
    rw [hf0] at hfa
    have hb_pos : 0 < b := lt_of_le_of_ne hab (fun h => by subst h; rw [hf0] at hfb; linarith)
    have hfb_lt_one : realDarbouxFn b < 1 := by
      rw [realDarbouxFn_def, ite_of_false hb_pos.ne']
      nlinarith [Real.sin_le_one (1 / b), sub_nonneg.mpr hb.2]
    rcases exists_peak_realDarbouxFn (lt_min hb_pos (sub_pos.mpr (lt_trans hfb hfb_lt_one))) with
      ⟨x₁, hx₁_pos, hx₁_lt, hsin₁⟩
    have hx₁_lt_b : x₁ < b := lt_of_lt_of_le hx₁_lt (min_le_left _ _)
    have hfx₁ : c' < realDarbouxFn x₁ := by
      rw [realDarbouxFn_def, ite_of_false hx₁_pos.ne', hsin₁, mul_one]
      linarith [lt_of_lt_of_le hx₁_lt (min_le_right _ _)]
    rcases exists_nat_gt (1 / (2 * Real.pi * x₁)) with ⟨m, hm⟩
    have hpi : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
    have hm_pos : 0 < (m : ℝ) := lt_trans (by positivity) hm
    let x₂ : ℝ := 1 / (2 * (m : ℝ) * Real.pi)
    have hx₂_pos : 0 < x₂ := by dsimp only [x₂]; positivity
    have hx₂_lt_x₁ : x₂ < x₁ := by
      rw [one_div_lt (by positivity) hx₁_pos]
      have hmul := mul_lt_mul_of_pos_right hm hpi
      have hlhs : 1 / (2 * Real.pi * x₁) * (2 * Real.pi) = 1 / x₁ := by field_simp [hpi.ne']
      rw [hlhs] at hmul; linarith
    have hfx₂ : realDarbouxFn x₂ = 0 := by
      rw [realDarbouxFn_def, ite_of_false hx₂_pos.ne', one_div_one_div]
      have : Real.sin (2 * (m : ℝ) * Real.pi) = 0 := by
        rw [show 2 * (m : ℝ) * Real.pi = 0 + (m : ℕ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_zero]
      rw [this, mul_zero]
    rcases real_ed_implies_ivp hx₂_lt_x₁.le
      ((isEDOn_real_iff_continuousOn _ _).mpr (realDarbouxFn_continuousOn_Icc_pos hx₂_pos))
      c' ⟨by linarith, hfx₁⟩ with ⟨c, ⟨hc1, hc2⟩, hfc⟩
    exact ⟨c, ⟨lt_trans hx₂_pos hc1, lt_trans hc2 hx₁_lt_b⟩, hfc⟩

/-- `realDarbouxFn` fails `EVP` on `[0, 1]`. -/
theorem not_hasEVPOn_realDarbouxFn : ¬ HasEVPOn (Set.Icc (0 : ℝ) 1) realDarbouxFn := by
  intro hevp
  rcases hevp 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one with ⟨x, hx, hmax⟩
  have hfx_lt_one : realDarbouxFn x < 1 := by
    by_cases hx0 : x = 0
    · rw [hx0, realDarbouxFn_def, ite_of_true rfl]; norm_num
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      rw [realDarbouxFn_def, ite_of_false hx0]
      nlinarith [Real.sin_le_one (1 / x), sub_nonneg.mpr hx.2]
  rcases exists_peak_realDarbouxFn (lt_min one_pos (sub_pos.mpr hfx_lt_one)) with
    ⟨y, hy_pos, hy_lt, hsin_y⟩
  have hfy : realDarbouxFn x < realDarbouxFn y := by
    rw [realDarbouxFn_def y, ite_of_false hy_pos.ne', hsin_y, mul_one]
    linarith [lt_of_lt_of_le hy_lt (min_le_right _ _)]
  exact not_lt_of_ge
    (hmax y ⟨hy_pos.le, (lt_of_lt_of_le hy_lt (min_le_left _ _)).le⟩) hfy

/-- `realDarbouxFn` fails `ED`-continuity on `[0, 1]`. -/
theorem not_isEDOn_realDarbouxFn : ¬ IsEDOn (Set.Icc (0 : ℝ) 1) realDarbouxFn :=
  fun hed => not_hasEVPOn_realDarbouxFn (real_ed_implies_evp Set.ordConnected_Icc hed)

/-- Explicit algebraic counterexample on `[0, 1]` in `Rzl` witnessing `IVP ↛ EVP` and `IVP ↛ ED`
in Figure 1(b): `1 / (1/2 - x) - 2` for `x < 1/2` and `6 * (x - 1/2)` for `x ≥ 1/2`. -/
def ivpCounterexample (x : Rzl) : Rzl :=
  @ite Rzl (x < ofReal (1 / 2)) (Classical.propDecidable _)
    (1 / (ofReal (1 / 2) - x) - 2) (ofReal 6 * (x - ofReal (1 / 2)))

theorem ivpCounterexample_def (x : Rzl) :
    ivpCounterexample x =
      @ite Rzl (x < ofReal (1 / 2)) (Classical.propDecidable _)
        (1 / (ofReal (1 / 2) - x) - 2) (ofReal 6 * (x - ofReal (1 / 2))) := by rfl

private theorem ofReal_half_eq : ofReal (1 / 2 : ℝ) = (1 : Rzl) / 2 := by
  rw [map_div₀, map_one, map_ofNat]

private theorem ofReal_six_eq : ofReal (6 : ℝ) = (6 : Rzl) := map_ofNat ofReal 6

/-- Non-vacuity of `ivpCounterexample` on `[0, 1]`: `f 0 = 0 < 3 = f 1`. -/
theorem ivpCounterexample_zero_and_one :
    ivpCounterexample 0 = 0 ∧ ivpCounterexample 1 = 3 := by
  rw [ivpCounterexample_def, ivpCounterexample_def, ofReal_half_eq, ofReal_six_eq]
  exact ⟨by rw [ite_of_true (by norm_num : (0 : Rzl) < 1 / 2)]; norm_num,
    by rw [ite_of_false (by norm_num : ¬ (1 : Rzl) < 1 / 2)]; norm_num⟩

/-- `ivpCounterexample` satisfies `HasSubintervalIVPOn` on `[0, 1]` in `Rzl`. -/
theorem hasSubintervalIVPOn_ivpCounterexample :
    HasSubintervalIVPOn (Set.Icc (0 : Rzl) 1) ivpCounterexample := by
  intro a _ b _ hab c' ⟨hfa, hfb⟩
  rw [ivpCounterexample_def, ofReal_half_eq, ofReal_six_eq] at hfa hfb
  by_cases ha_lt : a < (1 : Rzl) / 2
  · rw [ite_of_true ha_lt] at hfa
    have hha : (0 : Rzl) < (1 : Rzl) / 2 - a := sub_pos.mpr ha_lt
    have hc2_gt : (1 : Rzl) / ((1 : Rzl) / 2 - a) < c' + 2 := by linarith
    have hc2_pos : (0 : Rzl) < c' + 2 := lt_trans (div_pos one_pos hha) hc2_gt
    let c : Rzl := (1 : Rzl) / 2 - (1 : Rzl) / (c' + 2)
    have hrec_lt : (1 : Rzl) / (c' + 2) < (1 : Rzl) / 2 - a := by
      have h1 := one_div_lt_one_div_of_lt (div_pos one_pos hha) hc2_gt
      rwa [one_div_one_div] at h1
    have hac : a < c := by dsimp only [c]; linarith
    have hc_lt_half : c < (1 : Rzl) / 2 := by
      dsimp only [c]; linarith [div_pos one_pos hc2_pos]
    have hcb : c < b := by
      by_cases hb_lt : b < (1 : Rzl) / 2
      · rw [ite_of_true hb_lt] at hfb
        have h2 := one_div_lt_one_div_of_lt hc2_pos
          (show c' + 2 < 1 / ((1 : Rzl) / 2 - b) by linarith)
        rw [one_div_one_div] at h2
        dsimp only [c]; linarith
      · exact lt_of_lt_of_le hc_lt_half (not_lt.mp hb_lt)
    refine ⟨c, ⟨hac, hcb⟩, ?_⟩
    rw [ivpCounterexample_def, ofReal_half_eq, ite_of_true hc_lt_half]
    rw [show (1 : Rzl) / 2 - c = 1 / (c' + 2) by dsimp only [c]; ring, one_div_one_div]
    ring
  · have hb_ge : ¬ b < (1 : Rzl) / 2 := fun h => ha_lt (lt_of_le_of_lt hab h)
    rw [ite_of_false ha_lt] at hfa
    rw [ite_of_false hb_ge] at hfb
    let c : Rzl := (1 : Rzl) / 2 + c' / 6
    have hac : a < c := by dsimp only [c]; linarith
    have hcb : c < b := by dsimp only [c]; linarith
    have hc_ge : ¬ c < (1 : Rzl) / 2 := not_lt.mpr (le_trans (not_lt.mp ha_lt) hac.le)
    refine ⟨c, ⟨hac, hcb⟩, ?_⟩
    rw [ivpCounterexample_def, ofReal_half_eq, ofReal_six_eq, ite_of_false hc_ge]
    dsimp only [c]; ring

/-- `ivpCounterexample` fails `EVP` on `[0, 1]` in `Rzl`. -/
theorem not_hasEVPOn_ivpCounterexample :
    ¬ HasEVPOn (Set.Icc (0 : Rzl) 1) ivpCounterexample := by
  intro hevp
  rcases hevp 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one with ⟨x, _, hmax⟩
  let M : Rzl := max (ivpCounterexample x) 0 + 1
  have hM_pos : (0 : Rzl) < M := by dsimp only [M]; positivity
  have hrec_lt : (1 : Rzl) / (M + 2) < (1 : Rzl) / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hrec_pos : (0 : Rzl) < (1 : Rzl) / (M + 2) := div_pos one_pos (by linarith)
  let y : Rzl := (1 : Rzl) / 2 - (1 : Rzl) / (M + 2)
  have hy_mem : y ∈ Set.Icc (0 : Rzl) 1 :=
    ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
  have hy_lt : y < (1 : Rzl) / 2 := by dsimp only [y]; linarith
  have hfy : ivpCounterexample y = M := by
    rw [ivpCounterexample_def, ofReal_half_eq, ite_of_true hy_lt]
    rw [show (1 : Rzl) / 2 - y = 1 / (M + 2) by dsimp only [y]; ring, one_div_one_div]
    ring
  have hfx_lt : ivpCounterexample x < M := by
    dsimp only [M]; linarith [le_max_left (ivpCounterexample x) 0]
  exact not_lt_of_ge (hmax y hy_mem) (hfy ▸ hfx_lt)

/-- `ivpCounterexample` fails `ED`-continuity on `[0, 1]` in `Rzl`. -/
theorem not_isEDOn_ivpCounterexample :
    ¬ IsEDOn (Set.Icc (0 : Rzl) 1) ivpCounterexample := by
  intro hed
  rcases hed ((1 : Rzl) / 2) ⟨by norm_num, by norm_num⟩ 1 one_pos with ⟨e₂, he₂, hbound⟩
  let d : Rzl := min ((1 : Rzl) / 3) (e₂ / 2)
  have hd_pos : (0 : Rzl) < d := lt_min (by norm_num) (half_pos he₂)
  have hd_le3 : d ≤ (1 : Rzl) / 3 := min_le_left _ _
  have hd_lee : d ≤ e₂ / 2 := min_le_right _ _
  let y : Rzl := (1 : Rzl) / 2 - d
  have hy_mem : y ∈ Set.Icc (0 : Rzl) 1 :=
    ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
  have hy_lt : y < (1 : Rzl) / 2 := by dsimp only [y]; linarith
  have hy_dist : |y - (1 : Rzl) / 2| < e₂ := by
    rw [show y - (1 : Rzl) / 2 = -d by dsimp only [y]; ring, abs_neg, abs_of_pos hd_pos]
    linarith [half_lt_self he₂]
  have hres := hbound y hy_mem hy_dist
  have hfh : ivpCounterexample ((1 : Rzl) / 2) = 0 := by
    rw [ivpCounterexample_def, ofReal_half_eq, ofReal_six_eq, ite_of_false (lt_irrefl _)]; ring
  have hfy : ivpCounterexample y = (1 : Rzl) / d - 2 := by
    rw [ivpCounterexample_def, ofReal_half_eq, ite_of_true hy_lt,
      show (1 : Rzl) / 2 - y = d by dsimp only [y]; ring]
  have hrec_ge : (3 : Rzl) ≤ (1 : Rzl) / d := by
    have h := one_div_le_one_div_of_le hd_pos hd_le3; rwa [one_div_one_div] at h
  rw [hfy, hfh, sub_zero, abs_of_pos (by linarith)] at hres
  linarith

/-- Figure 1(b), `ED ↛ IVP` (via `deltaIndicator` on `[-7, eps]`): `deltaIndicator` is
`ED`-continuous on `[-7, eps]` but fails `IVP` on `[-7, eps]`. -/
theorem deltaIndicator_ed_not_ivp :
    IsEDOn (Set.Icc (-7 : Rzl) eps) deltaIndicator ∧
      ¬ HasIVPOn (-7 : Rzl) eps deltaIndicator := by
  refine ⟨isEDOn_of_isED isED_deltaIndicator _, fun hivp => ?_⟩
  have hm7 : ¬ IsInfinitesimal (-7 : Rzl) := fun h => by
    have := isInfinitesimal_lt h 1; norm_num at this
  have hfm7 : deltaIndicator (-7 : Rzl) = 0 := deltaIndicator_of_not_isInfinitesimal hm7
  have hfe : deltaIndicator eps = 1 := deltaIndicator_of_isInfinitesimal isInfinitesimal_eps
  rcases hivp ((1 : Rzl) / 2) (by rw [hfm7, hfe]; exact ⟨by norm_num, by norm_num⟩) with
    ⟨c, _, hfc⟩
  rw [deltaIndicator_def] at hfc
  split_ifs at hfc <;> norm_num at hfc

/-- The squaring function `x ↦ x ^ 2` is `ED`-continuous on `Rzl`. -/
theorem isED_sq_rzl : IsED (fun x : Rzl => x ^ 2) := by
  intro c e₁ he₁
  let M : Rzl := 2 * |c| + 2
  have hM_pos : (0 : Rzl) < M := by dsimp only [M]; linarith [abs_nonneg c]
  refine ⟨min 1 (e₁ / M), lt_min one_pos (div_pos he₁ hM_pos), fun x hx => ?_⟩
  have hx1 : |x - c| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hxe : |x - c| < e₁ / M := lt_of_lt_of_le hx (min_le_right _ _)
  have hsum : |x + c| ≤ M := by
    rw [show x + c = (x - c) + 2 * c by ring]
    calc |(x - c) + 2 * c| ≤ |x - c| + |2 * c| := abs_add_le _ _
      _ = |x - c| + 2 * |c| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : Rzl) < 2)]
      _ ≤ M := by dsimp only [M]; linarith
  rw [show |x ^ 2 - c ^ 2| = |x - c| * |x + c| by rw [← abs_mul]; congr 1; ring]
  calc |x - c| * |x + c| ≤ |x - c| * M := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ < (e₁ / M) * M := mul_lt_mul_of_pos_right hxe hM_pos
    _ = e₁ := div_mul_cancel₀ e₁ hM_pos.ne'

/-- Summary theorem for Figure 1(a) on `ℝ`: `ED → EVP`, `ED → IVP`, and all four remaining arrows
fail on `[0, 1]`. -/
theorem figure1_real :
    (∀ f : ℝ → ℝ, IsEDOn (Set.Icc 0 1) f → HasEVPOn (Set.Icc 0 1) f) ∧
    (∀ f : ℝ → ℝ, IsEDOn (Set.Icc 0 1) f → HasSubintervalIVPOn (Set.Icc 0 1) f) ∧
    (∃ f : ℝ → ℝ, HasEVPOn (Set.Icc 0 1) f ∧ ¬ IsEDOn (Set.Icc 0 1) f) ∧
    (∃ f : ℝ → ℝ, HasEVPOn (Set.Icc 0 1) f ∧ ¬ HasSubintervalIVPOn (Set.Icc 0 1) f) ∧
    (∃ f : ℝ → ℝ, HasSubintervalIVPOn (Set.Icc 0 1) f ∧ ¬ IsEDOn (Set.Icc 0 1) f) ∧
    (∃ f : ℝ → ℝ, HasSubintervalIVPOn (Set.Icc 0 1) f ∧ ¬ HasEVPOn (Set.Icc 0 1) f) :=
  ⟨fun _ hf => real_ed_implies_evp Set.ordConnected_Icc hf,
   fun _ hf => real_ed_implies_subinterval_ivp Set.ordConnected_Icc hf,
   ⟨stepFn, hasEVPOn_stepFn _, not_isEDOn_stepFn⟩,
   ⟨stepFn, hasEVPOn_stepFn _, not_hasSubintervalIVPOn_stepFn⟩,
   ⟨realDarbouxFn, hasSubintervalIVPOn_realDarbouxFn, not_isEDOn_realDarbouxFn⟩,
   ⟨realDarbouxFn, hasSubintervalIVPOn_realDarbouxFn, not_hasEVPOn_realDarbouxFn⟩⟩

/-! ### Theorem 5.22: Failure of `IVP` for `x ↦ x ^ 2` on `Rzl` -/

/-- `eps` has no square root in `Rzl` (the order of `c ^ 2` is even, whereas `order eps = 1`). -/
theorem not_exists_sq_eq_eps : ¬ ∃ c : Rzl, c ^ 2 = eps := by
  rintro ⟨c, hc⟩
  have hc_ne : ofLex c ≠ 0 := by
    intro h0
    have h0' : c = 0 := ofLex.injective h0
    rw [h0', zero_pow (by norm_num : 2 ≠ 0)] at hc
    exact eps_ne_zero hc.symm
  have hsq : ofLex c * ofLex c = HahnSeries.single (1 : ℤ) (1 : ℝ) := by
    have : ofLex (c ^ 2) = ofLex eps := congrArg ofLex hc
    simpa [pow_two, eps_def, single_def] using this
  have hord := congrArg HahnSeries.order hsq
  rw [HahnSeries.order_mul hc_ne hc_ne, HahnSeries.order_single one_ne_zero] at hord
  omega

/-- Theorem 5.22 (first half): `x ↦ x ^ 2` satisfies `IVP` on every closed interval in `ℝ`, but
fails `IVP` on `[0, 1]` in `Rzl`. -/
theorem sq_ivp_real_not_rzl :
    (∀ a b : ℝ, a ≤ b → HasIVPOn a b (fun x => x ^ 2)) ∧
      ¬ HasIVPOn (0 : Rzl) 1 (fun x => x ^ 2) := by
  refine ⟨fun a b hab => real_ed_implies_ivp hab
    ((isEDOn_real_iff_continuousOn _ _).mpr (continuous_pow 2).continuousOn), fun hivp => ?_⟩
  have heps_lt_one : eps < (1 : Rzl) := by simpa using eps_lt_one_div_pnat 1
  rcases hivp eps (by simp [eps_pos, heps_lt_one]) with ⟨c, _, hfc⟩
  exact not_exists_sq_eq_eps ⟨c, hfc⟩

/-- Theorem 5.22 (second half): the identity function satisfies `IVP` on every closed interval in
both `ℝ` and `Rzl`. -/
theorem id_ivp_real_and_rzl :
    (∀ a b : ℝ, a ≤ b → HasIVPOn a b id) ∧ (∀ a b : Rzl, a ≤ b → HasIVPOn a b id) :=
  ⟨fun _ _ _ c' hc' => ⟨c', hc', rfl⟩, fun _ _ _ c' hc' => ⟨c', hc', rfl⟩⟩

/-- Summary theorem for Figure 1(b) on `Rzl`: all six implications among `ED`, `EVP`, and `IVP`
fail on closed intervals in `Rzl`. -/
theorem figure1_rzl :
    (∃ f : Rzl → Rzl, IsEDOn (Set.Icc 1 2) f ∧ ¬ HasEVPOn (Set.Icc 1 2) f) ∧
    (∃ f : Rzl → Rzl, IsEDOn (Set.Icc 0 1) f ∧ ¬ HasIVPOn (0 : Rzl) 1 f) ∧
    (∃ f : Rzl → Rzl, HasEVPOn (Set.Icc 0 1) f ∧ ¬ IsEDOn (Set.Icc 0 1) f) ∧
    (∃ f : Rzl → Rzl, HasEVPOn (Set.Icc 0 1) f ∧ ¬ HasSubintervalIVPOn (Set.Icc 0 1) f) ∧
    (∃ f : Rzl → Rzl, HasSubintervalIVPOn (Set.Icc 0 1) f ∧ ¬ IsEDOn (Set.Icc 0 1) f) ∧
    (∃ f : Rzl → Rzl, HasSubintervalIVPOn (Set.Icc 0 1) f ∧ ¬ HasEVPOn (Set.Icc 0 1) f) :=
  ⟨exists_ed_not_evp_rzl,
   ⟨fun x => x ^ 2, isEDOn_of_isED isED_sq_rzl _, sq_ivp_real_not_rzl.2⟩,
   ⟨stepFn, hasEVPOn_stepFn _, not_isEDOn_stepFn⟩,
   ⟨stepFn, hasEVPOn_stepFn _, not_hasSubintervalIVPOn_stepFn⟩,
   ⟨ivpCounterexample, hasSubintervalIVPOn_ivpCounterexample, not_isEDOn_ivpCounterexample⟩,
   ⟨ivpCounterexample, hasSubintervalIVPOn_ivpCounterexample, not_hasEVPOn_ivpCounterexample⟩⟩

/-! ### Section 5.4: Topological Continuity (`St`-Continuous and `e`-Continuous) -/

/-- A subset `U ⊆ S` is `St`-open in the subspace `S ⊆ Rzl` iff `U = S ∩ V` for some `St`-open
set `V ⊆ Rzl`. -/
def IsStOpenIn (S U : Set Rzl) : Prop :=
  ∃ V : Set Rzl, IsStOpen V ∧ U = S ∩ V

theorem isStOpenIn_def (S U : Set Rzl) :
    IsStOpenIn S U = ∃ V : Set Rzl, IsStOpen V ∧ U = S ∩ V := by rfl

/-- Standard topological continuity (`St`-continuous, Definition 5.36): preimages of subspace
`St`-open subsets of `Y` are subspace `St`-open in `X`. -/
def IsStContinuousOn (X Y : Set Rzl) (f : Rzl → Rzl) : Prop :=
  ∀ U : Set Rzl, IsStOpenIn Y U → IsStOpenIn X (X ∩ f ⁻¹' U)

theorem isStContinuousOn_def (X Y : Set Rzl) (f : Rzl → Rzl) :
    IsStContinuousOn X Y f =
      ∀ U : Set Rzl, IsStOpenIn Y U → IsStOpenIn X (X ∩ f ⁻¹' U) := by rfl

/-- A subset `U ⊆ S` is `e`-open in the subspace `S ⊆ Rzl` iff `U = S ∩ V` for some `e`-open
set `V ⊆ Rzl`. -/
def IsEOpenIn (S U : Set Rzl) : Prop :=
  ∃ V : Set Rzl, IsEOpen V ∧ U = S ∩ V

theorem isEOpenIn_def (S U : Set Rzl) :
    IsEOpenIn S U = ∃ V : Set Rzl, IsEOpen V ∧ U = S ∩ V := by rfl

/-- Infinitesimal topological continuity (`e`-continuous, Definition 5.37): preimages of subspace
`e`-open subsets of `Y` are subspace `e`-open in `X`. -/
def IsEContinuousOn (X Y : Set Rzl) (f : Rzl → Rzl) : Prop :=
  ∀ U : Set Rzl, IsEOpenIn Y U → IsEOpenIn X (X ∩ f ⁻¹' U)

theorem isEContinuousOn_def (X Y : Set Rzl) (f : Rzl → Rzl) :
    IsEContinuousOn X Y f =
      ∀ U : Set Rzl, IsEOpenIn Y U → IsEOpenIn X (X ∩ f ⁻¹' U) := by rfl

private theorem isOpenIn_continuous_iff (t : TopologicalSpace Rzl)
    {X Y : Set Rzl} {f : Rzl → Rzl} (hmaps : Set.MapsTo f X Y) :
    (∀ U : Set Rzl, (∃ W : Set Rzl, @IsOpen Rzl t W ∧ U = Y ∩ W) →
      ∃ V : Set Rzl, @IsOpen Rzl t V ∧ X ∩ f ⁻¹' U = X ∩ V) ↔
      @Continuous X Y
        (TopologicalSpace.induced Subtype.val t)
        (TopologicalSpace.induced Subtype.val t)
        (hmaps.restrict f X Y) := by
  let _ : TopologicalSpace X := TopologicalSpace.induced Subtype.val t
  let _ : TopologicalSpace Y := TopologicalSpace.induced Subtype.val t
  constructor
  · intro hcont
    refine continuous_def.mpr fun T hT => ?_
    rcases hT with ⟨W, hW, rfl⟩
    rcases hcont (Y ∩ W) ⟨W, hW, rfl⟩ with ⟨V, hV, hEq⟩
    refine ⟨V, hV, ?_⟩
    ext ⟨x, hx⟩
    change x ∈ V ↔ f x ∈ W
    have hmem : x ∈ X ∩ f ⁻¹' (Y ∩ W) ↔ x ∈ X ∩ V := by rw [hEq]
    simpa [hx, hmaps hx] using hmem.symm
  · intro hcont U ⟨W, hW, hU⟩
    subst hU
    have hT : IsOpen (Subtype.val ⁻¹' W : Set Y) := ⟨W, hW, rfl⟩
    rcases hcont.isOpen_preimage _ hT with ⟨V, hV, hEq⟩
    refine ⟨V, hV, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hx, -, hfxW⟩
      have hmem : (⟨x, hx⟩ : X) ∈ (hmaps.restrict f X Y) ⁻¹' (Subtype.val ⁻¹' W) := hfxW
      rw [← hEq] at hmem
      exact ⟨hx, hmem⟩
    · rintro ⟨hx, hxV⟩
      have hmem : (⟨x, hx⟩ : X) ∈ Subtype.val ⁻¹' V := hxV
      rw [hEq] at hmem
      exact ⟨hx, hmaps hx, hmem⟩

/-- Equivalence of `IsStContinuousOn` with Mathlib's `Continuous` on subspace topologies induced
by `stTopology`. -/
theorem isStContinuousOn_iff_continuous {X Y : Set Rzl} {f : Rzl → Rzl}
    (hmaps : Set.MapsTo f X Y) :
    IsStContinuousOn X Y f ↔
      @Continuous X Y
        (TopologicalSpace.induced Subtype.val stTopology)
        (TopologicalSpace.induced Subtype.val stTopology)
        (hmaps.restrict f X Y) := by
  rw [← isOpenIn_continuous_iff stTopology hmaps, isStContinuousOn_def]
  simp only [isStOpenIn_def, isOpen_stTopology_iff]

/-- Equivalence of `IsEContinuousOn` with Mathlib's `Continuous` on subspace topologies induced
by `eTopology`. -/
theorem isEContinuousOn_iff_continuous {X Y : Set Rzl} {f : Rzl → Rzl}
    (hmaps : Set.MapsTo f X Y) :
    IsEContinuousOn X Y f ↔
      @Continuous X Y
        (TopologicalSpace.induced Subtype.val eTopology)
        (TopologicalSpace.induced Subtype.val eTopology)
        (hmaps.restrict f X Y) := by
  rw [← isOpenIn_continuous_iff eTopology hmaps, isEContinuousOn_def]
  simp only [isEOpenIn_def, isOpen_eTopology_iff]

/-- Theorem 5.38 (`thm:Stcontiffedclass`): for `f : X → Y` between subsets `X, Y ⊆ Rzl`,
`f` is `St`-continuous if and only if `f` satisfies `ED_CLASS` on `X`. -/
theorem isStContinuousOn_iff_isEDClassOn {X Y : Set Rzl} {f : Rzl → Rzl}
    (hmaps : Set.MapsTo f X Y) :
    IsStContinuousOn X Y f ↔ IsEDClassOn X f := by
  constructor
  · intro hcont a ha n
    rcases hcont (Y ∩ stIntBall (f a) n) ⟨stIntBall (f a) n, isStOpen_stIntBall (f a) n, rfl⟩ with
      ⟨V, hV, hEq⟩
    have haV : a ∈ V := by
      have ha_lhs : a ∈ X ∩ f ⁻¹' (Y ∩ stIntBall (f a) n) :=
        ⟨ha, hmaps ha, mem_stIntBall_self (f a) n⟩
      rw [hEq] at ha_lhs
      exact ha_lhs.2
    rw [isStOpen_def] at hV
    rcases hV a haV with ⟨m, hm⟩
    refine ⟨m, fun x hx hxa => ?_⟩
    have hxV : x ∈ V := hm (mem_ball_iff.mpr hxa)
    have hx_lhs : x ∈ X ∩ f ⁻¹' (Y ∩ stIntBall (f a) n) := by
      rw [hEq]; exact ⟨hx, hxV⟩
    exact mem_ball_iff.mp (stIntBall_subset_ball (f a) n hx_lhs.2.2)
  · intro hed U ⟨W, hW, hU⟩
    subst hU
    rw [isStOpen_def] at hW
    have hex : ∀ a : {a // a ∈ X ∩ f ⁻¹' (Y ∩ W)},
        ∃ m : ℕ+, ∀ x ∈ X, |x - a.1| < (1 : Rzl) / (m : Rzl) → f x ∈ W := by
      rintro ⟨a, haX, -, hfaW⟩
      rcases hW (f a) hfaW with ⟨n, hn⟩
      rcases hed a haX n with ⟨m, hm⟩
      exact ⟨m, fun x hx hxa => hn (mem_ball_iff.mpr (hm x hx hxa))⟩
    choose m hm using hex
    let V : Set Rzl := ⋃ a : {a // a ∈ X ∩ f ⁻¹' (Y ∩ W)}, stIntBall a.1 (m a)
    have hV : IsStOpen V := by
      rw [← isOpen_stTopology_iff]
      let _ : TopologicalSpace Rzl := stTopology
      exact isOpen_iUnion fun a => (isOpen_stTopology_iff _).mpr (isStOpen_stIntBall a.1 (m a))
    refine ⟨V, hV, ?_⟩
    ext x
    simp only [V, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hxX, hfxY, hfxW⟩
      exact ⟨hxX, ⟨x, ⟨hxX, hfxY, hfxW⟩⟩, mem_stIntBall_self x (m _)⟩
    · rintro ⟨hxX, a, hx_ball⟩
      have hx_dist : |x - a.1| < (1 : Rzl) / ((m a : ℕ+) : Rzl) :=
        mem_ball_iff.mp (stIntBall_subset_ball a.1 (m a) hx_ball)
      exact ⟨hxX, hmaps hxX, hm a x hxX hx_dist⟩

/-- Theorem 5.39 (`thm:etopcontIffED`): for `f : X → Y` between subsets `X, Y ⊆ Rzl`,
`f` is `e`-continuous if and only if `f` satisfies `ED` on `X`. -/
theorem isEContinuousOn_iff_isEDOn {X Y : Set Rzl} {f : Rzl → Rzl}
    (hmaps : Set.MapsTo f X Y) :
    IsEContinuousOn X Y f ↔ IsEDOn X f := by
  constructor
  · intro hcont c hc e₁ he₁
    have hball_open : IsEOpen (ball (f c) e₁) := by
      rw [ball_eq_Ioo]; exact isEOpen_Ioo _ _
    rcases hcont (Y ∩ ball (f c) e₁) ⟨ball (f c) e₁, hball_open, rfl⟩ with ⟨V, hV, hEq⟩
    have hcV : c ∈ V := by
      have hc_lhs : c ∈ X ∩ f ⁻¹' (Y ∩ ball (f c) e₁) :=
        ⟨hc, hmaps hc, mem_ball_self he₁⟩
      rw [hEq] at hc_lhs
      exact hc_lhs.2
    rcases isEOpen_iff_pos_ball.mp hV c hcV with ⟨e₂, he₂, hsub⟩
    refine ⟨e₂, he₂, fun x hx hxc => ?_⟩
    have hxV : x ∈ V := hsub (mem_ball_iff.mpr hxc)
    have hx_lhs : x ∈ X ∩ f ⁻¹' (Y ∩ ball (f c) e₁) := by
      rw [hEq]; exact ⟨hx, hxV⟩
    exact mem_ball_iff.mp hx_lhs.2.2
  · intro hed U ⟨W, hW, hU⟩
    subst hU
    have hex : ∀ c : {c // c ∈ X ∩ f ⁻¹' (Y ∩ W)},
        ∃ e : Rzl, 0 < e ∧ ∀ x ∈ X, |x - c.1| < e → f x ∈ W := by
      rintro ⟨c, hcX, -, hfcW⟩
      rcases isEOpen_iff_pos_ball.mp hW (f c) hfcW with ⟨r, hr, hsub⟩
      rcases hed c hcX r hr with ⟨e, he, hbound⟩
      exact ⟨e, he, fun x hx hxc => hsub (mem_ball_iff.mpr (hbound x hx hxc))⟩
    choose e he_pos he_bound using hex
    let V : Set Rzl := ⋃ c : {c // c ∈ X ∩ f ⁻¹' (Y ∩ W)}, ball c.1 (e c)
    have hV : IsEOpen V := by
      rw [← isOpen_eTopology_iff]
      let _ : TopologicalSpace Rzl := eTopology
      exact isOpen_iUnion fun c => by
        rw [isOpen_eTopology_iff, ball_eq_Ioo]; exact isEOpen_Ioo _ _
    refine ⟨V, hV, ?_⟩
    ext x
    simp only [V, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨hxX, hfxY, hfxW⟩
      exact ⟨hxX, ⟨x, ⟨hxX, hfxY, hfxW⟩⟩, mem_ball_self (he_pos _)⟩
    · rintro ⟨hxX, c, hx_ball⟩
      exact ⟨hxX, hmaps hxX, he_bound c x hxX (mem_ball_iff.mp hx_ball)⟩

end

end Papers.arxiv_2009_11424
