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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2009_11424.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Calculus and Transcendental Functions on $\mathbb{R}^{Z_<}$

This module formalizes microstability, the Newton-quotient derivative operator `der`, the
permeability set `E` and its all-infinitesimal S-differentiable refinement `InEStrong`,
counterexamples and repairs for multiplication, composition, and the chain rule, concrete
derivative examples, and power-series definitions and derivatives of `expRzl`, `sinRzl`, and
`cosRzl` on `Rzl`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_11424

noncomputable section

/-! ### Microstability -/

/-- A function `f : Rzl → Rzl` is *microstable* if shifting its input by the canonical
infinitesimal `eps` preserves the non-infinitesimal part `niEps`. -/
def IsMicrostable (f : Rzl → Rzl) : Prop :=
  ∀ x : Rzl, niEps (f (x + eps)) = niEps (f x)

theorem isMicrostable_def (f : Rzl → Rzl) :
    IsMicrostable f = ∀ x : Rzl, niEps (f (x + eps)) = niEps (f x) := by rfl

/-- A function `f : Rzl → Rzl` is *strongly microstable* if shifting its input by any
infinitesimal `η` preserves the non-infinitesimal part `niEps`. -/
def IsStrongMicrostable (f : Rzl → Rzl) : Prop :=
  ∀ x η : Rzl, IsInfinitesimal η → niEps (f (x + η)) = niEps (f x)

theorem isStrongMicrostable_def (f : Rzl → Rzl) :
    IsStrongMicrostable f =
      ∀ x η : Rzl, IsInfinitesimal η → niEps (f (x + η)) = niEps (f x) := by rfl

/-- A function `f : Rzl → Rzl` is *finite-valued* if every output `f x` is finite. -/
def IsFiniteValued (f : Rzl → Rzl) : Prop :=
  ∀ x : Rzl, IsFinite (f x)

theorem isFiniteValued_def (f : Rzl → Rzl) :
    IsFiniteValued f = ∀ x : Rzl, IsFinite (f x) := by rfl

theorem IsStrongMicrostable.isMicrostable {f : Rzl → Rzl} (hf : IsStrongMicrostable f) :
    IsMicrostable f := fun x => hf x eps isInfinitesimal_eps

private theorem st_add_infinitesimal (x : Rzl) {η : Rzl} (hη : IsInfinitesimal η) :
    st (x + η) = st x := by
  rw [st_def, coeff_add, isInfinitesimal_iff_coeff.mp hη 0 le_rfl, add_zero, ← st_def]

private theorem niEps_eq_ofReal_st_of_isFinite {x : Rzl} (hx : IsFinite x) :
    niEps x = ofReal (st x) := by
  rw [niEps_def, isFinite_iff_nstOmega.mp hx, zero_add]

private theorem st_eq_of_niEps_eq {x y : Rzl} (h : niEps x = niEps y) : st x = st y := by
  simpa [st_def] using congrArg (fun u => coeff u 0) h

private theorem isFinite_of_niEps_eq_ofReal {x : Rzl} {r : ℝ} (h : niEps x = ofReal r) :
    IsFinite x :=
  isFinite_iff_coeff.mpr fun z hz => by
    simpa [hz.le, hz.ne] using congrArg (fun u => coeff u z) h

/-- The indicator function of positive standard part is strongly microstable. -/
theorem stepPos_isStrongMicrostable :
    IsStrongMicrostable (fun x : Rzl => if 0 < st x then (1 : Rzl) else 0) :=
  fun x _ hη => by dsimp only; rw [st_add_infinitesimal x hη]

/-- The indicator function of positive standard part is microstable. -/
theorem stepPos_isMicrostable :
    IsMicrostable (fun x : Rzl => if 0 < st x then (1 : Rzl) else 0) :=
  stepPos_isStrongMicrostable.isMicrostable

theorem IsMicrostable.add {f g : Rzl → Rzl} (hf : IsMicrostable f) (hg : IsMicrostable g) :
    IsMicrostable (fun x => f x + g x) := fun x => by
  rw [niEps_add, hf x, hg x, ← niEps_add]

theorem IsStrongMicrostable.add {f g : Rzl → Rzl}
    (hf : IsStrongMicrostable f) (hg : IsStrongMicrostable g) :
    IsStrongMicrostable (fun x => f x + g x) := fun x η hη => by
  rw [niEps_add, hf x η hη, hg x η hη, ← niEps_add]

theorem IsStrongMicrostable.mul_of_isFiniteValued {f g : Rzl → Rzl}
    (hf : IsStrongMicrostable f) (hg : IsStrongMicrostable g)
    (hff : IsFiniteValued f) (hgf : IsFiniteValued g) :
    IsStrongMicrostable (fun x => f x * g x) := fun x η hη => by
  rw [niEps_eq_ofReal_st_of_isFinite (isFinite_mul (hff _) (hgf _)),
    niEps_eq_ofReal_st_of_isFinite (isFinite_mul (hff _) (hgf _)),
    st_mul_of_isFinite (hff _) (hgf _), st_mul_of_isFinite (hff _) (hgf _),
    st_eq_of_niEps_eq (hf x η hη), st_eq_of_niEps_eq (hg x η hη)]

theorem IsMicrostable.mul_of_isFiniteValued {f g : Rzl → Rzl}
    (hf : IsMicrostable f) (hg : IsMicrostable g)
    (hff : IsFiniteValued f) (hgf : IsFiniteValued g) :
    IsMicrostable (fun x => f x * g x) := fun x => by
  rw [niEps_eq_ofReal_st_of_isFinite (isFinite_mul (hff _) (hgf _)),
    niEps_eq_ofReal_st_of_isFinite (isFinite_mul (hff _) (hgf _)),
    st_mul_of_isFinite (hff _) (hgf _), st_mul_of_isFinite (hff _) (hgf _),
    st_eq_of_niEps_eq (hf x), st_eq_of_niEps_eq (hg x)]

/-- Multiplication does not preserve microstability without a finite-valuedness hypothesis:
`fun _ => omega` and `id` are strongly microstable, yet their product is not microstable. -/
theorem mul_microstable_counterexample :
    IsStrongMicrostable (fun _ : Rzl => omega) ∧
      IsMicrostable (fun _ : Rzl => omega) ∧
      IsStrongMicrostable (id : Rzl → Rzl) ∧
      IsMicrostable (id : Rzl → Rzl) ∧
      ¬ IsMicrostable (fun x : Rzl => omega * x) := by
  have hω : IsStrongMicrostable (fun _ : Rzl => omega) := fun _ _ _ => rfl
  have hid : IsStrongMicrostable (id : Rzl → Rzl) := fun x η hη => by
    simp [isInfinitesimal_iff_niEps.mp hη]
  refine ⟨hω, hω.isMicrostable, hid, hid.isMicrostable, fun hmul => ?_⟩
  have h0 := congrArg (fun u => coeff u 0) (hmul 0)
  simp [omega_mul_eps] at h0

/-- Strong microstability is closed under arbitrary composition. -/
theorem IsStrongMicrostable.comp {f g : Rzl → Rzl}
    (hf : IsStrongMicrostable f) (hg : IsStrongMicrostable g) :
    IsStrongMicrostable (f ∘ g) := fun x η hη => by
  have hδ : IsInfinitesimal (g (x + η) - g x) := by
    rw [isInfinitesimal_iff_niEps, niEps_sub, hg x η hη, sub_self]
  change niEps (f (g (x + η))) = niEps (f (g x))
  rw [← add_sub_cancel (g x) (g (x + η))]
  exact hf (g x) (g (x + η) - g x) hδ

private theorem not_exists_int_eq_half : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = (k : ℝ) := by
  rintro ⟨k, hk⟩
  have h2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  have h2z : (1 : ℤ) = 2 * k := Int.cast_injective h2
  omega

/-- Fixed-`eps` microstability is not closed under composition, even for finite-valued functions. -/
theorem comp_microstable_counterexample :
    ∃ f g : Rzl → Rzl,
      IsFiniteValued f ∧ IsFiniteValued g ∧
      IsMicrostable f ∧ IsStrongMicrostable g ∧
      ¬ IsMicrostable (f ∘ g) := by
  classical
  let f : Rzl → Rzl := fun x => if ∃ k : ℤ, coeff x 1 = (k : ℝ) then 1 else 0
  let g : Rzl → Rzl := fun x => ofReal (1 / 2) * nstEps x
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [f]; split_ifs
    · simpa using isFinite_ofReal 1
    · simpa using isFinite_ofReal 0
  · intro x
    exact isFinite_mul (isFinite_ofReal (1 / 2))
      (isFinite_of_isInfinitesimal (isInfinitesimal_nstEps x))
  · intro x
    have hiff : (∃ k : ℤ, coeff (x + eps) 1 = (k : ℝ)) ↔ (∃ k : ℤ, coeff x 1 = (k : ℝ)) := by
      constructor <;> rintro ⟨k, hk⟩
      · exact ⟨k - 1, by simp only [coeff_add, coeff_eps, ↓reduceIte, Int.cast_sub,
          Int.cast_one] at hk ⊢; linarith⟩
      · exact ⟨k + 1, by simp only [coeff_add, coeff_eps, ↓reduceIte, Int.cast_add,
          Int.cast_one]; linarith⟩
    have hfx : f (x + eps) = f x := by simp only [f, hiff]
    rw [hfx]
  · intro x η _
    have h1 := isInfinitesimal_mul_of_isFinite (isFinite_ofReal (1 / 2))
      (isInfinitesimal_nstEps (x + η))
    have h2 := isInfinitesimal_mul_of_isFinite (isFinite_ofReal (1 / 2))
      (isInfinitesimal_nstEps x)
    exact (isInfinitesimal_iff_niEps.mp h1).trans (isInfinitesimal_iff_niEps.mp h2).symm
  · intro hcomp
    have h0 := congrArg (fun u => coeff u 0) (hcomp 0)
    have hcg0 : coeff (g 0) 1 = 0 := by dsimp [g]; rw [coeff_ofReal_mul]; simp
    have hcge : coeff (g (0 + eps)) 1 = 1 / 2 := by dsimp [g]; rw [coeff_ofReal_mul]; simp
    have hfg0 : f (g 0) = 1 := by
      dsimp [f]; rw [hcg0]; exact ite_eq_left_iff.mpr fun h => False.elim (h ⟨0, by norm_num⟩)
    have hfge : f (g (0 + eps)) = 0 := by
      dsimp [f]; rw [hcge]
      exact ite_eq_right_iff.mpr fun h => False.elim (not_exists_int_eq_half h)
    simp only [Function.comp_apply, hfg0, hfge, coeff_niEps, le_refl, ↓reduceIte,
      coeff_zero, coeff_one] at h0
    norm_num at h0

/-! ### Derivative Operator, Permeability Set `E`, and S-Differentiability -/

/-- The Newton difference-quotient derivative operator `(f (x + h) - f x) / h` on `Rzl`. -/
def der (f : Rzl → Rzl) (x h : Rzl) : Rzl := (f (x + h) - f x) / h

theorem der_def (f : Rzl → Rzl) (x h : Rzl) : der f x h = (f (x + h) - f x) / h := by rfl

/-- The real restriction `x ↦ st (f (ofReal x))` of a function `f : Rzl → Rzl`. -/
def restrictReal (f : Rzl → Rzl) (x : ℝ) : ℝ := st (f (ofReal x))

theorem restrictReal_def (f : Rzl → Rzl) (x : ℝ) :
    restrictReal f x = st (f (ofReal x)) := by rfl

/-- A function `f : Rzl → Rzl` maps real inputs into the embedded copy of `ℝ`. -/
def MapsRealToReal (f : Rzl → Rzl) : Prop :=
  ∀ x : ℝ, f (ofReal x) = ofReal (st (f (ofReal x)))

theorem mapsRealToReal_def (f : Rzl → Rzl) :
    MapsRealToReal f = ∀ x : ℝ, f (ofReal x) = ofReal (st (f (ofReal x))) := by rfl

/-- Membership of `f` in the fixed-`eps` permeability set `E` at a real point `x`. -/
def InEAt (f : Rzl → Rzl) (x : ℝ) : Prop :=
  MapsRealToReal f ∧
    DifferentiableAt ℝ (restrictReal f) x ∧
    st (der f (ofReal x) eps) = deriv (restrictReal f) x

theorem inEAt_def (f : Rzl → Rzl) (x : ℝ) :
    InEAt f x = (MapsRealToReal f ∧ DifferentiableAt ℝ (restrictReal f) x ∧
      st (der f (ofReal x) eps) = deriv (restrictReal f) x) := by rfl

/-- Global membership of `f` in the fixed-`eps` permeability set `E`. -/
def InE (f : Rzl → Rzl) : Prop := ∀ x : ℝ, InEAt f x

theorem inE_def (f : Rzl → Rzl) : InE f = ∀ x : ℝ, InEAt f x := by rfl

/-- Membership of `f` in the all-infinitesimal S-differentiable refinement of `E` at `x`. -/
def InEStrongAt (f : Rzl → Rzl) (x : ℝ) : Prop :=
  MapsRealToReal f ∧
    DifferentiableAt ℝ (restrictReal f) x ∧
    ∀ η : Rzl, IsInfinitesimal η → η ≠ 0 →
      IsInfinitesimal (der f (ofReal x) η - ofReal (deriv (restrictReal f) x))

theorem inEStrongAt_def (f : Rzl → Rzl) (x : ℝ) :
    InEStrongAt f x = (MapsRealToReal f ∧ DifferentiableAt ℝ (restrictReal f) x ∧
      ∀ η : Rzl, IsInfinitesimal η → η ≠ 0 →
        IsInfinitesimal (der f (ofReal x) η - ofReal (deriv (restrictReal f) x))) := by rfl

/-- Global membership of `f` in the all-infinitesimal S-differentiable refinement of `E`. -/
def InEStrong (f : Rzl → Rzl) : Prop := ∀ x : ℝ, InEStrongAt f x

theorem inEStrong_def (f : Rzl → Rzl) : InEStrong f = ∀ x : ℝ, InEStrongAt f x := by rfl

theorem InEStrongAt.inEAt {f : Rzl → Rzl} {x : ℝ} (hf : InEStrongAt f x) : InEAt f x :=
  ⟨hf.1, hf.2.1, by
    simpa using st_eq_of_isInfinitesimal_sub (hf.2.2 eps isInfinitesimal_eps eps_ne_zero)⟩

theorem InEStrong.inE {f : Rzl → Rzl} (hf : InEStrong f) : InE f := fun x => (hf x).inEAt

/-- The identity function belongs to `InEStrong`. -/
theorem id_inEStrong : InEStrong (id : Rzl → Rzl) := fun x => by
  have hr : restrictReal (id : Rzl → Rzl) = id := by ext t; simp [restrictReal_def]
  refine ⟨fun t => by simp, by rw [hr]; exact differentiableAt_id, fun η _ hη0 => ?_⟩
  rw [hr, deriv_id, der_def]
  simp only [id_eq, add_sub_cancel_left, div_self hη0, map_one, sub_self]
  exact isInfinitesimal_zero

/-- The permeability set `E` is inhabited, witnessed by `id`. -/
theorem id_inE : InE (id : Rzl → Rzl) := id_inEStrong.inE

/-- The set `{f | InE f}` is nonempty. -/
theorem setOf_inE_nonempty : {f : Rzl → Rzl | InE f}.Nonempty := ⟨id, id_inE⟩

/-! ### Closure Properties of `E` and `InEStrong` -/

private theorem mapsRealToReal_add {f g : Rzl → Rzl}
    (hf : MapsRealToReal f) (hg : MapsRealToReal g) :
    MapsRealToReal (fun y => f y + g y) := fun x => by
  dsimp only; rw [st_add, map_add, ← hf x, ← hg x]

private theorem mapsRealToReal_sub {f g : Rzl → Rzl}
    (hf : MapsRealToReal f) (hg : MapsRealToReal g) :
    MapsRealToReal (fun y => f y - g y) := fun x => by
  dsimp only; rw [st_sub, map_sub, ← hf x, ← hg x]

private theorem mapsRealToReal_const_mul (c : ℝ) {f : Rzl → Rzl} (hf : MapsRealToReal f) :
    MapsRealToReal (fun y => ofReal c * f y) := fun x => by
  dsimp only; rw [st_ofReal_mul, map_mul, ← hf x]

private theorem mapsRealToReal_mul {f g : Rzl → Rzl}
    (hf : MapsRealToReal f) (hg : MapsRealToReal g) :
    MapsRealToReal (fun y => f y * g y) := fun x => by
  dsimp only
  have h1 : f (ofReal x) * g (ofReal x) =
      ofReal (st (f (ofReal x)) * st (g (ofReal x))) := by rw [map_mul, ← hf x, ← hg x]
  rw [h1, st_ofReal]

private theorem mapsRealToReal_div {f g : Rzl → Rzl}
    (hf : MapsRealToReal f) (hg : MapsRealToReal g) :
    MapsRealToReal (fun y => f y / g y) := fun x => by
  dsimp only
  have h1 : f (ofReal x) / g (ofReal x) =
      ofReal (st (f (ofReal x)) / st (g (ofReal x))) := by rw [map_div₀, ← hf x, ← hg x]
  rw [h1, st_ofReal]

private theorem restrictReal_add (f g : Rzl → Rzl) :
    restrictReal (fun y => f y + g y) = fun x => restrictReal f x + restrictReal g x := by
  ext x; exact st_add _ _

private theorem restrictReal_sub (f g : Rzl → Rzl) :
    restrictReal (fun y => f y - g y) = fun x => restrictReal f x - restrictReal g x := by
  ext x; exact st_sub _ _

private theorem restrictReal_const_mul (c : ℝ) (f : Rzl → Rzl) :
    restrictReal (fun y => ofReal c * f y) = fun x => c * restrictReal f x := by
  ext x; exact st_ofReal_mul c _

private theorem restrictReal_mul {f g : Rzl → Rzl}
    (hf : MapsRealToReal f) (hg : MapsRealToReal g) :
    restrictReal (fun y => f y * g y) = fun x => restrictReal f x * restrictReal g x := by
  ext x; rw [restrictReal_def, hf x, hg x, ← map_mul, st_ofReal]; rfl

private theorem restrictReal_div {f g : Rzl → Rzl}
    (hf : MapsRealToReal f) (hg : MapsRealToReal g) :
    restrictReal (fun y => f y / g y) = fun x => restrictReal f x / restrictReal g x := by
  ext x; rw [restrictReal_def, hf x, hg x, ← map_div₀, st_ofReal]; rfl

private theorem isFinite_der_eps_of_isMicrostable {f : Rzl → Rzl}
    (hf : IsMicrostable f) (x : Rzl) : IsFinite (der f x eps) := by
  rw [isFinite_iff_coeff]
  intro z hz
  have hdiff : IsInfinitesimal (f (x + eps) - f x) := by
    rw [isInfinitesimal_iff_niEps, niEps_sub, hf x, sub_self]
  rw [der_def, div_eq_mul_inv, inv_eps, mul_comm, coeff_omega_mul]
  exact isInfinitesimal_iff_coeff.mp hdiff (z + 1) (by omega)

private theorem isFinite_shift_of_mapsReal_microstable {f : Rzl → Rzl}
    (hmap : MapsRealToReal f) (hm : IsMicrostable f) (x : ℝ) :
    IsFinite (f (ofReal x + eps)) ∧ st (f (ofReal x + eps)) = restrictReal f x := by
  have hni : niEps (f (ofReal x + eps)) = ofReal (restrictReal f x) := by
    rw [hm (ofReal x), hmap x, niEps_eq_ofReal_st_of_isFinite (isFinite_ofReal _), st_ofReal]; rfl
  exact ⟨isFinite_of_niEps_eq_ofReal hni,
    by simpa [st_def] using congrArg (fun u => coeff u 0) hni⟩

theorem InEAt.add {f g : Rzl → Rzl} {x : ℝ} (hf : InEAt f x) (hg : InEAt g x) :
    InEAt (fun y => f y + g y) x := by
  refine ⟨mapsRealToReal_add hf.1 hg.1, by rw [restrictReal_add]; exact hf.2.1.add hg.2.1, ?_⟩
  rw [restrictReal_add, deriv_fun_add hf.2.1 hg.2.1]
  have h : der (fun y => f y + g y) (ofReal x) eps =
      der f (ofReal x) eps + der g (ofReal x) eps := by simp only [der_def]; ring
  rw [h, st_add, hf.2.2, hg.2.2]

theorem InE.add {f g : Rzl → Rzl} (hf : InE f) (hg : InE g) :
    InE (fun y => f y + g y) := fun x => (hf x).add (hg x)

theorem InEAt.sub {f g : Rzl → Rzl} {x : ℝ} (hf : InEAt f x) (hg : InEAt g x) :
    InEAt (fun y => f y - g y) x := by
  refine ⟨mapsRealToReal_sub hf.1 hg.1, by rw [restrictReal_sub]; exact hf.2.1.sub hg.2.1, ?_⟩
  rw [restrictReal_sub, deriv_fun_sub hf.2.1 hg.2.1]
  have h : der (fun y => f y - g y) (ofReal x) eps =
      der f (ofReal x) eps - der g (ofReal x) eps := by simp only [der_def]; ring
  rw [h, st_sub, hf.2.2, hg.2.2]

theorem InE.sub {f g : Rzl → Rzl} (hf : InE f) (hg : InE g) :
    InE (fun y => f y - g y) := fun x => (hf x).sub (hg x)

theorem InEAt.const_mul (c : ℝ) {f : Rzl → Rzl} {x : ℝ} (hf : InEAt f x) :
    InEAt (fun y => ofReal c * f y) x := by
  refine ⟨mapsRealToReal_const_mul c hf.1,
    by rw [restrictReal_const_mul]; exact hf.2.1.const_mul c, ?_⟩
  rw [restrictReal_const_mul, deriv_const_mul c hf.2.1]
  have h : der (fun y => ofReal c * f y) (ofReal x) eps =
      ofReal c * der f (ofReal x) eps := by simp only [der_def]; ring
  rw [h, st_ofReal_mul, hf.2.2]

theorem InE.const_mul (c : ℝ) {f : Rzl → Rzl} (hf : InE f) :
    InE (fun y => ofReal c * f y) := fun x => (hf x).const_mul c

theorem InEAt.mul_of_isMicrostable {f g : Rzl → Rzl} {x : ℝ}
    (hf : InEAt f x) (hg : InEAt g x)
    (hmf : IsMicrostable f) (hmg : IsMicrostable g) :
    InEAt (fun y => f y * g y) x := by
  refine ⟨mapsRealToReal_mul hf.1 hg.1,
    by rw [restrictReal_mul hf.1 hg.1]; exact hf.2.1.mul hg.2.1, ?_⟩
  rw [restrictReal_mul hf.1 hg.1, deriv_fun_mul hf.2.1 hg.2.1]
  have hder : der (fun y => f y * g y) (ofReal x) eps =
      f (ofReal x + eps) * der g (ofReal x) eps + g (ofReal x) * der f (ofReal x) eps := by
    simp only [der_def]; ring
  have hf_sh := isFinite_shift_of_mapsReal_microstable hf.1 hmf x
  have hgx : IsFinite (g (ofReal x)) := by rw [hg.1 x]; exact isFinite_ofReal _
  rw [hder, st_add,
    st_mul_of_isFinite hf_sh.1 (isFinite_der_eps_of_isMicrostable hmg (ofReal x)),
    st_mul_of_isFinite hgx (isFinite_der_eps_of_isMicrostable hmf (ofReal x)),
    hf_sh.2, hg.2.2, hf.2.2]
  change restrictReal f x * deriv (restrictReal g) x +
    restrictReal g x * deriv (restrictReal f) x = _
  ring

theorem InE.mul_of_isMicrostable {f g : Rzl → Rzl}
    (hf : InE f) (hg : InE g) (hmf : IsMicrostable f) (hmg : IsMicrostable g) :
    InE (fun y => f y * g y) := fun x => (hf x).mul_of_isMicrostable (hg x) hmf hmg

theorem InEAt.div_of_isMicrostable {f g : Rzl → Rzl} {x : ℝ}
    (hf : InEAt f x) (hg : InEAt g x)
    (hmf : IsMicrostable f) (hmg : IsMicrostable g)
    (hgx0 : restrictReal g x ≠ 0) :
    InEAt (fun y => f y / g y) x := by
  refine ⟨mapsRealToReal_div hf.1 hg.1,
    by rw [restrictReal_div hf.1 hg.1]; exact hf.2.1.div hg.2.1 hgx0, ?_⟩
  rw [restrictReal_div hf.1 hg.1, deriv_fun_div hf.2.1 hg.2.1 hgx0]
  have hg_sh := isFinite_shift_of_mapsReal_microstable hg.1 hmg x
  have hgx_fin : IsFinite (g (ofReal x)) := by rw [hg.1 x]; exact isFinite_ofReal _
  have hfx_fin : IsFinite (f (ofReal x)) := by rw [hf.1 x]; exact isFinite_ofReal _
  have hg_sh_ne : g (ofReal x + eps) ≠ 0 := fun h0 => hgx0 (by rw [← hg_sh.2, h0, st_zero])
  have hgx_ne : g (ofReal x) ≠ 0 := fun h0 => hgx0 (by rw [restrictReal_def, h0, st_zero])
  have hder : der (fun y => f y / g y) (ofReal x) eps =
      (g (ofReal x) * der f (ofReal x) eps - f (ofReal x) * der g (ofReal x) eps) *
        (g (ofReal x + eps) * g (ofReal x))⁻¹ := by
    simp only [der_def]; field_simp [hg_sh_ne, hgx_ne, eps_ne_zero]; ring
  have hdf := isFinite_der_eps_of_isMicrostable hmf (ofReal x)
  have hdg := isFinite_der_eps_of_isMicrostable hmg (ofReal x)
  have hnum_fin := isFinite_sub (isFinite_mul hgx_fin hdf) (isFinite_mul hfx_fin hdg)
  have hden_app : IsAppreciable (g (ofReal x + eps) * g (ofReal x)) := by
    rw [isAppreciable_iff_coeff]
    refine ⟨isFinite_iff_coeff.mp (isFinite_mul hg_sh.1 hgx_fin), ?_⟩
    rw [st_mul_of_isFinite hg_sh.1 hgx_fin, hg_sh.2]; exact mul_ne_zero hgx0 hgx0
  have hinv := isFinite_inv_of_isAppreciable hden_app
  rw [hder, st_mul_of_isFinite hnum_fin hinv.1, hinv.2, st_sub,
    st_mul_of_isFinite hgx_fin hdf, st_mul_of_isFinite hfx_fin hdg,
    st_mul_of_isFinite hg_sh.1 hgx_fin, hg_sh.2, hf.2.2, hg.2.2]
  change (restrictReal g x * deriv (restrictReal f) x -
    restrictReal f x * deriv (restrictReal g) x) * (restrictReal g x * restrictReal g x)⁻¹ = _
  rw [← div_eq_mul_inv, sq]; ring

/-- The chain rule fails for fixed-`eps` membership `InE`, even for finite-valued strongly
microstable functions. -/
theorem comp_inE_counterexample :
    ∃ f g : Rzl → Rzl,
      IsFiniteValued f ∧ IsFiniteValued g ∧
      IsStrongMicrostable f ∧ IsStrongMicrostable g ∧
      InE f ∧ InEStrong g ∧
      ¬ InE (f ∘ g) := by
  let f : Rzl → Rzl := fun y => ofReal (st y) + ofReal ((coeff y 1) ^ 2) * eps
  let g : Rzl → Rzl := fun x => ofReal 2 * niOmega x
  have hni_real : ∀ x : ℝ, niOmega (ofReal x) = ofReal x := fun x => by
    ext z; by_cases hz : z = 0 <;> simp [hz]
  have hff : IsFiniteValued f := fun y =>
    isFinite_add (isFinite_ofReal _)
      (isFinite_mul (isFinite_ofReal _) (isFinite_of_isInfinitesimal isInfinitesimal_eps))
  have hgf : IsFiniteValued g := fun x =>
    isFinite_mul (isFinite_ofReal 2)
      (isFinite_iff_coeff.mpr fun z hz => by simp [not_le.mpr hz])
  have hsmf : IsStrongMicrostable f := fun y η hη => by
    have hinf : ∀ r : ℝ, niEps (ofReal r * eps) = 0 := fun r =>
      isInfinitesimal_iff_niEps.mp
        (isInfinitesimal_mul_of_isFinite (isFinite_ofReal r) isInfinitesimal_eps)
    dsimp [f]; rw [niEps_add, niEps_add, hinf, hinf, add_zero, add_zero, st_add_infinitesimal y hη]
  have hsmg : IsStrongMicrostable g := fun x η hη => by
    rw [niEps_eq_ofReal_st_of_isFinite (hgf _), niEps_eq_ofReal_st_of_isFinite (hgf _)]
    have hst : ∀ u : Rzl, st (g u) = 2 * st u := fun u => by simp [g, st_def, coeff_niOmega]
    rw [hst, hst, st_add_infinitesimal x hη]
  have hmap_f : MapsRealToReal f := fun x => by
    dsimp [f]
    have hc : coeff (ofReal x) 1 = 0 := by simp
    simp [hc]
  have hr_f : restrictReal f = id := by ext x; simp [restrictReal_def, f]
  have hEf : InE f := fun x => by
    refine ⟨hmap_f, by rw [hr_f]; exact differentiableAt_id, ?_⟩
    rw [hr_f, deriv_id, der_def]
    have h1 : f (ofReal x + eps) = ofReal x + eps := by
      dsimp [f]
      have hc : coeff (ofReal x + eps) 1 = 1 := by simp
      simp [hc]
    have h2 : f (ofReal x) = ofReal x := by
      dsimp [f]
      have hc : coeff (ofReal x) 1 = 0 := by simp
      simp [hc]
    rw [h1, h2, add_sub_cancel_left, div_self eps_ne_zero, st_one]
  have hmap_g : MapsRealToReal g := fun x => by simp [g, hni_real x, ← map_mul]
  have hr_g : restrictReal g = fun x => 2 * x := by
    ext x; simp [restrictReal_def, g, st_def, coeff_niOmega]
  have hEg : InEStrong g := fun x => by
    refine ⟨hmap_g, by rw [hr_g]; exact differentiableAt_id.const_mul 2, fun η hη hη0 => ?_⟩
    have hd : deriv (restrictReal g) x = 2 := by
      rw [hr_g, deriv_const_mul 2 differentiableAt_id, deriv_id'', mul_one]
    have hni1 : niOmega (ofReal x + η) = ofReal x + η := by
      ext z; by_cases hz : 0 ≤ z
      · simp [hz]
      · have hlt : z < 0 := not_le.mp hz
        simp [hz, hlt.ne, isInfinitesimal_iff_coeff.mp hη z hlt.le]
    rw [hd, der_def]; dsimp [g]; rw [hni1, hni_real x]
    have hq : (ofReal 2 * (ofReal x + η) - ofReal 2 * ofReal x) / η = ofReal 2 := by
      field_simp [hη0]; ring
    rw [hq, sub_self]; exact isInfinitesimal_zero
  refine ⟨f, g, hff, hgf, hsmf, hsmg, hEf, hEg, fun hcomp => ?_⟩
  have h0 := (hcomp 0).2.2
  have hrc : restrictReal (f ∘ g) = fun x => 2 * x := by
    ext x; simp [restrictReal_def, Function.comp_apply, f, g, hni_real x, ← map_mul]
  have hd0 : deriv (restrictReal (f ∘ g)) 0 = 2 := by
    rw [hrc, deriv_const_mul 2 differentiableAt_id, deriv_id'', mul_one]
  have hfg0 : (f ∘ g) (ofReal 0) = 0 := by
    have hni : niOmega 0 = 0 := by ext z; simp
    simp [Function.comp_apply, f, g, hni]
  have hfge : (f ∘ g) (ofReal 0 + eps) = ofReal 4 * eps := by
    have hni : niOmega eps = eps := by ext z; by_cases hz : z = 1 <;> simp [hz]
    have hge : g (ofReal 0 + eps) = ofReal 2 * eps := by simp [g, hni]
    simp only [Function.comp_apply, hge]; dsimp [f]
    have hc1 : coeff (ofReal 2 * eps) 1 = 2 := by simp
    have hst1 : st (ofReal 2 * eps) = 0 := by simp
    rw [hst1, hc1]; norm_num
  rw [hd0, der_def, hfge, hfg0, sub_zero, mul_div_cancel_right₀ _ eps_ne_zero, st_ofReal] at h0
  norm_num at h0

/-! ### Complete Closure of `InEStrong` (All Five Rules Including the Chain Rule) -/

private theorem isFinite_der_of_inEStrongAt {f : Rzl → Rzl} {x : ℝ}
    (hf : InEStrongAt f x) {η : Rzl} (hη : IsInfinitesimal η) (hη0 : η ≠ 0) :
    IsFinite (der f (ofReal x) η) := by
  have heq : der f (ofReal x) η = ofReal (deriv (restrictReal f) x) +
      (der f (ofReal x) η - ofReal (deriv (restrictReal f) x)) := by ring
  rw [heq]
  exact isFinite_add (isFinite_ofReal _) (isFinite_of_isInfinitesimal (hf.2.2 η hη hη0))

private theorem isInfinitesimal_increment_of_inEStrongAt {f : Rzl → Rzl} {x : ℝ}
    (hf : InEStrongAt f x) {η : Rzl} (hη : IsInfinitesimal η) :
    IsInfinitesimal (f (ofReal x + η) - f (ofReal x)) := by
  by_cases hη0 : η = 0
  · subst hη0; simp [isInfinitesimal_zero]
  · rw [show f (ofReal x + η) - f (ofReal x) = der f (ofReal x) η * η by
      rw [der_def, div_mul_cancel₀ _ hη0]]
    exact isInfinitesimal_mul_of_isFinite (isFinite_der_of_inEStrongAt hf hη hη0) hη

theorem InEStrongAt.add {f g : Rzl → Rzl} {x : ℝ}
    (hf : InEStrongAt f x) (hg : InEStrongAt g x) :
    InEStrongAt (fun y => f y + g y) x := by
  refine ⟨mapsRealToReal_add hf.1 hg.1, by rw [restrictReal_add]; exact hf.2.1.add hg.2.1,
    fun η hη hη0 => ?_⟩
  rw [restrictReal_add, deriv_fun_add hf.2.1 hg.2.1, map_add]
  have h : der (fun y => f y + g y) (ofReal x) η -
        (ofReal (deriv (restrictReal f) x) + ofReal (deriv (restrictReal g) x)) =
      (der f (ofReal x) η - ofReal (deriv (restrictReal f) x)) +
        (der g (ofReal x) η - ofReal (deriv (restrictReal g) x)) := by simp only [der_def]; ring
  rw [h]; exact isInfinitesimal_add (hf.2.2 η hη hη0) (hg.2.2 η hη hη0)

theorem InEStrong.add {f g : Rzl → Rzl} (hf : InEStrong f) (hg : InEStrong g) :
    InEStrong (fun y => f y + g y) := fun x => (hf x).add (hg x)

theorem InEStrongAt.sub {f g : Rzl → Rzl} {x : ℝ}
    (hf : InEStrongAt f x) (hg : InEStrongAt g x) :
    InEStrongAt (fun y => f y - g y) x := by
  refine ⟨mapsRealToReal_sub hf.1 hg.1, by rw [restrictReal_sub]; exact hf.2.1.sub hg.2.1,
    fun η hη hη0 => ?_⟩
  rw [restrictReal_sub, deriv_fun_sub hf.2.1 hg.2.1, map_sub]
  have h : der (fun y => f y - g y) (ofReal x) η -
        (ofReal (deriv (restrictReal f) x) - ofReal (deriv (restrictReal g) x)) =
      (der f (ofReal x) η - ofReal (deriv (restrictReal f) x)) -
        (der g (ofReal x) η - ofReal (deriv (restrictReal g) x)) := by simp only [der_def]; ring
  rw [h]; exact isInfinitesimal_sub (hf.2.2 η hη hη0) (hg.2.2 η hη hη0)

theorem InEStrong.sub {f g : Rzl → Rzl} (hf : InEStrong f) (hg : InEStrong g) :
    InEStrong (fun y => f y - g y) := fun x => (hf x).sub (hg x)

theorem InEStrongAt.const_mul (c : ℝ) {f : Rzl → Rzl} {x : ℝ} (hf : InEStrongAt f x) :
    InEStrongAt (fun y => ofReal c * f y) x := by
  refine ⟨mapsRealToReal_const_mul c hf.1,
    by rw [restrictReal_const_mul]; exact hf.2.1.const_mul c, fun η hη hη0 => ?_⟩
  rw [restrictReal_const_mul, deriv_const_mul c hf.2.1, map_mul]
  have h : der (fun y => ofReal c * f y) (ofReal x) η -
        ofReal c * ofReal (deriv (restrictReal f) x) =
      ofReal c * (der f (ofReal x) η - ofReal (deriv (restrictReal f) x)) := by
    simp only [der_def]; ring
  rw [h]; exact isInfinitesimal_mul_of_isFinite (isFinite_ofReal c) (hf.2.2 η hη hη0)

theorem InEStrong.const_mul (c : ℝ) {f : Rzl → Rzl} (hf : InEStrong f) :
    InEStrong (fun y => ofReal c * f y) := fun x => (hf x).const_mul c

theorem InEStrongAt.mul {f g : Rzl → Rzl} {x : ℝ}
    (hf : InEStrongAt f x) (hg : InEStrongAt g x) :
    InEStrongAt (fun y => f y * g y) x := by
  refine ⟨mapsRealToReal_mul hf.1 hg.1,
    by rw [restrictReal_mul hf.1 hg.1]; exact hf.2.1.mul hg.2.1, fun η hη hη0 => ?_⟩
  rw [restrictReal_mul hf.1 hg.1, deriv_fun_mul hf.2.1 hg.2.1]
  have hfx : f (ofReal x) = ofReal (restrictReal f x) := hf.1 x
  have hgx : g (ofReal x) = ofReal (restrictReal g x) := hg.1 x
  have hsplit : der (fun y => f y * g y) (ofReal x) η -
        ofReal (deriv (restrictReal f) x * restrictReal g x +
          restrictReal f x * deriv (restrictReal g) x) =
      der g (ofReal x) η * (f (ofReal x + η) - f (ofReal x)) +
        ofReal (restrictReal f x) * (der g (ofReal x) η - ofReal (deriv (restrictReal g) x)) +
        ofReal (restrictReal g x) * (der f (ofReal x) η - ofReal (deriv (restrictReal f) x)) := by
    simp only [der_def, map_add, map_mul, ← hfx, ← hgx]; ring
  rw [hsplit]
  exact isInfinitesimal_add
    (isInfinitesimal_add
      (isInfinitesimal_mul_of_isFinite (isFinite_der_of_inEStrongAt hg hη hη0)
        (isInfinitesimal_increment_of_inEStrongAt hf hη))
      (isInfinitesimal_mul_of_isFinite (isFinite_ofReal _) (hg.2.2 η hη hη0)))
    (isInfinitesimal_mul_of_isFinite (isFinite_ofReal _) (hf.2.2 η hη hη0))

theorem InEStrong.mul {f g : Rzl → Rzl} (hf : InEStrong f) (hg : InEStrong g) :
    InEStrong (fun y => f y * g y) := fun x => (hf x).mul (hg x)

theorem InEStrongAt.div {f g : Rzl → Rzl} {x : ℝ}
    (hf : InEStrongAt f x) (hg : InEStrongAt g x) (hgx0 : restrictReal g x ≠ 0) :
    InEStrongAt (fun y => f y / g y) x := by
  refine ⟨mapsRealToReal_div hf.1 hg.1,
    by rw [restrictReal_div hf.1 hg.1]; exact hf.2.1.div hg.2.1 hgx0, fun η hη hη0 => ?_⟩
  rw [restrictReal_div hf.1 hg.1, deriv_fun_div hf.2.1 hg.2.1 hgx0]
  have hfx : f (ofReal x) = ofReal (restrictReal f x) := hf.1 x
  have hgx : g (ofReal x) = ofReal (restrictReal g x) := hg.1 x
  have hdg_inc := isInfinitesimal_increment_of_inEStrongAt hg hη
  have hg_sh_fin : IsFinite (g (ofReal x + η)) := by
    rw [show g (ofReal x + η) = g (ofReal x) + (g (ofReal x + η) - g (ofReal x)) by ring]
    exact isFinite_add (by rw [hgx]; exact isFinite_ofReal _) (isFinite_of_isInfinitesimal hdg_inc)
  have hg_sh_st : st (g (ofReal x + η)) = restrictReal g x := st_eq_of_isInfinitesimal_sub hdg_inc
  have hg_sh_ne : g (ofReal x + η) ≠ 0 := fun h0 => hgx0 (by rw [← hg_sh_st, h0, st_zero])
  have hgx_ne : g (ofReal x) ≠ 0 := fun h0 => hgx0 (by rw [restrictReal_def, h0, st_zero])
  set A := g (ofReal x) * der f (ofReal x) η - f (ofReal x) * der g (ofReal x) η
  set a := deriv (restrictReal f) x * restrictReal g x -
    restrictReal f x * deriv (restrictReal g) x
  set B := g (ofReal x + η) * g (ofReal x)
  set b := restrictReal g x ^ 2
  have hb0 : b ≠ 0 := pow_ne_zero 2 hgx0
  have hB_ne : B ≠ 0 := mul_ne_zero hg_sh_ne hgx_ne
  have hofb_ne : ofReal b ≠ 0 := fun h0 => hb0 (ofReal_injective (by simpa using h0))
  have hdiff_eq : der (fun y => f y / g y) (ofReal x) η - ofReal (a / b) =
      (B * ofReal b)⁻¹ * (ofReal b * (A - ofReal a) - ofReal a * (B - ofReal b)) := by
    have hder_eq : der (fun y => f y / g y) (ofReal x) η = A / B := by
      simp only [der_def, A, B]; field_simp [hg_sh_ne, hgx_ne, hη0]; ring
    rw [hder_eq, map_div₀]; field_simp [hB_ne, hofb_ne]; ring
  have hA_inf : IsInfinitesimal (A - ofReal a) := by
    rw [show A - ofReal a =
        ofReal (restrictReal g x) * (der f (ofReal x) η - ofReal (deriv (restrictReal f) x)) -
          ofReal (restrictReal f x) * (der g (ofReal x) η - ofReal (deriv (restrictReal g) x)) by
      simp only [A, a, map_sub, map_mul, ← hfx, ← hgx]; ring]
    exact isInfinitesimal_sub
      (isInfinitesimal_mul_of_isFinite (isFinite_ofReal _) (hf.2.2 η hη hη0))
      (isInfinitesimal_mul_of_isFinite (isFinite_ofReal _) (hg.2.2 η hη hη0))
  have hB_inf : IsInfinitesimal (B - ofReal b) := by
    rw [show B - ofReal b = ofReal (restrictReal g x) * (g (ofReal x + η) - g (ofReal x)) by
      simp only [B, b, sq, map_mul, ← hgx]; ring]
    exact isInfinitesimal_mul_of_isFinite (isFinite_ofReal _) hdg_inc
  have hBb_app : IsAppreciable (B * ofReal b) := by
    have hB_fin : IsFinite B := isFinite_mul hg_sh_fin (by rw [hgx]; exact isFinite_ofReal _)
    rw [isAppreciable_iff_coeff]
    refine ⟨isFinite_iff_coeff.mp (isFinite_mul hB_fin (isFinite_ofReal b)), ?_⟩
    rw [st_mul_of_isFinite hB_fin (isFinite_ofReal b), st_ofReal,
      st_mul_of_isFinite hg_sh_fin (by rw [hgx]; exact isFinite_ofReal _), hg_sh_st, hgx,
      st_ofReal]
    exact mul_ne_zero (mul_ne_zero hgx0 hgx0) hb0
  rw [hdiff_eq]
  exact isInfinitesimal_mul_of_isFinite (isFinite_inv_of_isAppreciable hBb_app).1
    (isInfinitesimal_sub
      (isInfinitesimal_mul_of_isFinite (isFinite_ofReal b) hA_inf)
      (isInfinitesimal_mul_of_isFinite (isFinite_ofReal a) hB_inf))

/-- Chain rule for the all-infinitesimal S-differentiable class `InEStrongAt`. -/
theorem InEStrongAt.comp {f g : Rzl → Rzl} {x : ℝ}
    (hf : InEStrongAt f (restrictReal g x)) (hg : InEStrongAt g x) :
    InEStrongAt (f ∘ g) x := by
  have hmap : MapsRealToReal (f ∘ g) := fun t => by
    simp only [Function.comp_apply]; rw [hg.1 t]; exact hf.1 (st (g (ofReal t)))
  have hrc : restrictReal (f ∘ g) = restrictReal f ∘ restrictReal g := by
    ext t; exact congrArg (fun u => st (f u)) (hg.1 t)
  refine ⟨hmap, by rw [hrc]; exact hf.2.1.comp x hg.2.1, fun η hη hη0 => ?_⟩
  rw [hrc, deriv_comp x hf.2.1 hg.2.1]
  set δ := g (ofReal x + η) - g (ofReal x)
  have hδ : IsInfinitesimal δ := isInfinitesimal_increment_of_inEStrongAt hg hη
  by_cases hδ0 : δ = 0
  · have hgeq : g (ofReal x + η) = g (ofReal x) := sub_eq_zero.mp hδ0
    have hdg_inf := hg.2.2 η hη hη0
    rw [der_def, hgeq, sub_self, zero_div, zero_sub] at hdg_inf
    have hdg_real : deriv (restrictReal g) x = 0 := by
      simpa [st_def] using isInfinitesimal_iff_coeff.mp hdg_inf 0 le_rfl
    rw [der_def, Function.comp_apply, Function.comp_apply, hgeq, sub_self, zero_div,
      hdg_real, mul_zero, map_zero, sub_self]
    exact isInfinitesimal_zero
  · have hgx : g (ofReal x) = ofReal (restrictReal g x) := hg.1 x
    have hg_add : g (ofReal x + η) = ofReal (restrictReal g x) + δ := by
      rw [← hgx]; simp [δ]
    have hder_comp : der (f ∘ g) (ofReal x) η =
        der f (ofReal (restrictReal g x)) δ * der g (ofReal x) η := by
      rw [der_def, der_def, der_def, Function.comp_apply, Function.comp_apply, hg_add, hgx]
      have hδ' : ofReal (restrictReal g x) + δ - ofReal (restrictReal g x) = δ := by ring
      rw [hδ']; field_simp [hδ0, hη0]
    have hsplit : der (f ∘ g) (ofReal x) η -
          ofReal (deriv (restrictReal f) (restrictReal g x) * deriv (restrictReal g) x) =
        der g (ofReal x) η *
            (der f (ofReal (restrictReal g x)) δ -
              ofReal (deriv (restrictReal f) (restrictReal g x))) +
          ofReal (deriv (restrictReal f) (restrictReal g x)) *
            (der g (ofReal x) η - ofReal (deriv (restrictReal g) x)) := by
      rw [hder_comp, map_mul]; ring
    rw [hsplit]
    exact isInfinitesimal_add
      (isInfinitesimal_mul_of_isFinite (isFinite_der_of_inEStrongAt hg hη hη0) (hf.2.2 δ hδ hδ0))
      (isInfinitesimal_mul_of_isFinite (isFinite_ofReal _) (hg.2.2 η hη hη0))

theorem InEStrong.comp {f g : Rzl → Rzl} (hf : InEStrong f) (hg : InEStrong g) :
    InEStrong (f ∘ g) := fun x => (hf (restrictReal g x)).comp (hg x)

/-! ### Concrete Derivative Examples -/

/-- For `f(x) = 3x`, `der f x eps = 3` for all `x : Rzl`. -/
theorem der_three_mul (x : Rzl) : der (fun y => ofReal 3 * y) x eps = ofReal 3 := by
  rw [der_def]; field_simp [eps_ne_zero]; ring

theorem st_der_three_mul (x : ℝ) : st (der (fun y => ofReal 3 * y) (ofReal x) eps) = 3 := by
  rw [der_three_mul, st_ofReal]

theorem three_mul_inE : InE (fun y => ofReal 3 * y) := id_inE.const_mul 3

/-- For `f(x) = x^2 + 2x + 3`, `der f x eps = 2x + eps + 2` for all `x : Rzl`. -/
theorem der_quad_example (x : Rzl) :
    der (fun y => y ^ 2 + ofReal 2 * y + ofReal 3) x eps = ofReal 2 * x + eps + ofReal 2 := by
  rw [der_def]; have h2 : (2 : Rzl) = ofReal 2 := (ofReal_natCast 2).symm
  field_simp [eps_ne_zero]; rw [← h2]; ring

theorem st_der_quad_example (x : Rzl) :
    st (der (fun y => y ^ 2 + ofReal 2 * y + ofReal 3) x eps) = 2 * st x + 2 := by
  rw [der_quad_example, st_add, st_add, st_ofReal_mul, st_eps, st_ofReal, add_zero]

theorem st_der_quad_example_ofReal (r : ℝ) :
    st (der (fun y => y ^ 2 + ofReal 2 * y + ofReal 3) (ofReal r) eps) = 2 * r + 2 := by
  rw [st_der_quad_example, st_ofReal]

theorem st_der_quad_example_eps :
    st (der (fun y => y ^ 2 + ofReal 2 * y + ofReal 3) eps eps) = 2 := by
  rw [st_der_quad_example, st_eps, mul_zero, zero_add]

theorem quad_example_inEStrong :
    InEStrong (fun y => y ^ 2 + ofReal 2 * y + ofReal 3) := by
  have hsq : InEStrong (fun y : Rzl => y ^ 2) := by simpa [sq] using id_inEStrong.mul id_inEStrong
  have hconst : InEStrong (fun _ : Rzl => ofReal 3) := fun x => by
    have hr : restrictReal (fun _ : Rzl => ofReal 3) = fun _ => (3 : ℝ) := by
      ext t; simp [restrictReal_def]
    refine ⟨fun t => by simp, by rw [hr]; exact differentiableAt_const 3, fun η _ _ => ?_⟩
    rw [hr, deriv_const, der_def, sub_self, zero_div, map_zero, sub_self]
    exact isInfinitesimal_zero
  exact (hsq.add (id_inEStrong.const_mul 2)).add hconst

theorem quad_example_inE : InE (fun y => y ^ 2 + ofReal 2 * y + ofReal 3) :=
  quad_example_inEStrong.inE

/-- The sign function on `Rzl` defined via the standard part `st`. -/
def signRzl (x : Rzl) : Rzl :=
  if 0 < st x then 1 else if st x = 0 then 0 else -1

theorem signRzl_def (x : Rzl) :
    signRzl x = if 0 < st x then 1 else if st x = 0 then 0 else -1 := by rfl

theorem der_signRzl_eq_zero (x : Rzl) : der signRzl x eps = 0 := by
  rw [der_def, signRzl_def, signRzl_def, st_add_infinitesimal x isInfinitesimal_eps,
    sub_self, zero_div]

theorem st_der_signRzl (x : ℝ) : st (der signRzl (ofReal x) eps) = 0 := by
  rw [der_signRzl_eq_zero, st_zero]

theorem signRzl_inEAt_of_ne_zero {x : ℝ} (hx : x ≠ 0) : InEAt signRzl x := by
  have hmap : MapsRealToReal signRzl := fun t => by rw [signRzl_def, st_ofReal]; split_ifs <;> simp
  have hev : restrictReal signRzl =ᶠ[nhds x] fun _ => restrictReal signRzl x := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · filter_upwards [Iio_mem_nhds hneg] with t ht
      have ht' : t < 0 := Set.mem_Iio.mp ht
      simp only [restrictReal_def, signRzl_def, st_ofReal, not_lt.mpr ht'.le, ht'.ne,
        not_lt.mpr hneg.le, hneg.ne, ↓reduceIte]
    · filter_upwards [Ioi_mem_nhds hpos] with t ht
      have ht' : 0 < t := Set.mem_Ioi.mp ht
      simp only [restrictReal_def, signRzl_def, st_ofReal, ht', hpos, ↓reduceIte]
  exact ⟨hmap, (differentiableAt_const (restrictReal signRzl x)).congr_of_eventuallyEq hev,
    by rw [der_signRzl_eq_zero, st_zero, hev.deriv_eq, deriv_const]⟩

theorem not_differentiableAt_restrictReal_signRzl_zero :
    ¬ DifferentiableAt ℝ (restrictReal signRzl) 0 := by
  intro hdiff
  rcases Metric.continuousAt_iff.mp hdiff.continuousAt (1 / 2) (by norm_num) with ⟨δ, hδ, hball⟩
  have hlt := hball (show dist (δ / 2) (0 : ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hval1 : restrictReal signRzl (δ / 2) = 1 := by
    simp only [restrictReal_def, signRzl_def, st_ofReal, half_pos hδ, ↓reduceIte, st_one]
  have hval0 : restrictReal signRzl 0 = 0 := by
    simp only [restrictReal_def, signRzl_def, st_ofReal, lt_irrefl, ↓reduceIte, st_zero]
  rw [hval1, hval0, Real.dist_eq] at hlt
  norm_num at hlt

theorem not_inEAt_signRzl_zero : ¬ InEAt signRzl 0 := fun h =>
  not_differentiableAt_restrictReal_signRzl_zero h.2.1

/-! ### Transcendental Power Series on `Rzl` -/

/-- Formal power series $\sum_{n=0}^{\infty} c_n \eta^n$ evaluated on `Rzl` via
`HahnSeries.SummableFamily`. -/
def formalSeries (c : ℕ → ℝ) (η : Rzl) : Rzl :=
  toLex (HahnSeries.SummableFamily.smulFamily c
    (HahnSeries.SummableFamily.powers (ofLex η))).hsum

theorem formalSeries_def (c : ℕ → ℝ) (η : Rzl) :
    formalSeries c η =
      toLex (HahnSeries.SummableFamily.smulFamily c
        (HahnSeries.SummableFamily.powers (ofLex η))).hsum := by rfl

private theorem ofLex_pow (η : Rzl) (n : ℕ) : ofLex (η ^ n) = (ofLex η) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

private theorem orderTop_pos_of_isInfinitesimal {η : Rzl} (hη : IsInfinitesimal η) :
    0 < (ofLex η).orderTop := by
  by_cases h0 : ofLex η = 0
  · rw [h0, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top 0
  · rw [HahnSeries.orderTop_of_ne_zero h0, ← HahnSeries.order_of_ne h0]
    change ((0 : ℤ) : WithTop ℤ) < ((ofLex η).order : WithTop ℤ)
    rw [WithTop.coe_lt_coe]
    by_contra hle; push Not at hle
    exact HahnSeries.coeff_order_eq_zero.not.mpr h0
      (by rw [← coeff_def]; exact isInfinitesimal_iff_coeff.mp hη (ofLex η).order hle)

private theorem coeff_formalSeries {c : ℕ → ℝ} {η : Rzl} (hη : IsInfinitesimal η) (z : ℤ) :
    coeff (formalSeries c η) z = ∑ᶠ n : ℕ, c n * coeff (η ^ n) z := by
  rw [formalSeries_def, coeff_ofLex, HahnSeries.SummableFamily.hsum_smulFamily]
  congr 1; ext n
  rw [HahnSeries.SummableFamily.powers_of_orderTop_pos (orderTop_pos_of_isInfinitesimal hη) n,
    smul_eq_mul, coeff_def, ofLex_pow]

private theorem formalSeries_zero (c : ℕ → ℝ) : formalSeries c 0 = ofReal (c 0) := by
  ext z
  rw [coeff_formalSeries isInfinitesimal_zero, finsum_eq_single _ 0]
  · simp [coeff_ofReal]
  · intro n hn; rw [zero_pow hn, coeff_zero, mul_zero]

private theorem coeff_formalSeries_ofReal_mul_eps (c : ℕ → ℝ) (a : ℝ) (z : ℤ) :
    coeff (formalSeries c (ofReal a * eps)) z =
      if 0 ≤ z then c z.toNat * a ^ z.toNat else 0 := by
  rw [coeff_formalSeries (isInfinitesimal_mul_of_isFinite (isFinite_ofReal a) isInfinitesimal_eps)]
  have hpow : ∀ n : ℕ, coeff ((ofReal a * eps) ^ n) z = if z = (n : ℤ) then a ^ n else 0 :=
    fun n => by rw [mul_pow, ← map_pow, ofReal_mul_eps_pow, coeff_single]
  simp_rw [hpow]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left_iff.mpr fun h => False.elim (h hz), finsum_eq_single _ z.toNat]
    · simp [Int.toNat_of_nonneg hz]
    · intro n hn; simp [show z ≠ (n : ℤ) by omega]
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hz h)]
    exact finsum_eq_zero_of_forall_eq_zero fun n => by simp [show z ≠ (n : ℤ) by omega]

/-- Coefficients `1 / n!` of the formal exponential series. -/
def expCoeff (n : ℕ) : ℝ := (1 : ℝ) / (n.factorial : ℝ)
theorem expCoeff_def (n : ℕ) : expCoeff n = (1 : ℝ) / (n.factorial : ℝ) := by rfl

/-- Coefficients of the formal sine series. -/
def sinCoeff (n : ℕ) : ℝ :=
  if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ) else 0
theorem sinCoeff_def (n : ℕ) :
    sinCoeff n = if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ) else 0 := by rfl

/-- Coefficients of the formal cosine series. -/
def cosCoeff (n : ℕ) : ℝ :=
  if n % 2 = 0 then (-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ) else 0
theorem cosCoeff_def (n : ℕ) :
    cosCoeff n = if n % 2 = 0 then (-1 : ℝ) ^ (n / 2) / (n.factorial : ℝ) else 0 := by rfl

/-- Formal exponential series $\sum_{n \ge 0} \eta^n / n!$ on infinitesimal elements. -/
def expFormal (η : Rzl) : Rzl := formalSeries expCoeff η
theorem expFormal_def (η : Rzl) : expFormal η = formalSeries expCoeff η := by rfl

/-- Formal sine series $\sum_{m \ge 0} (-1)^m \eta^{2m+1} / (2m+1)!$ on infinitesimal elements. -/
def sinFormal (η : Rzl) : Rzl := formalSeries sinCoeff η
theorem sinFormal_def (η : Rzl) : sinFormal η = formalSeries sinCoeff η := by rfl

/-- Formal cosine series $\sum_{m \ge 0} (-1)^m \eta^{2m} / (2m)!$ on infinitesimal elements. -/
def cosFormal (η : Rzl) : Rzl := formalSeries cosCoeff η
theorem cosFormal_def (η : Rzl) : cosFormal η = formalSeries cosCoeff η := by rfl

/-- The exponential function on `Rzl`, defined on finite elements via its Taylor expansion. -/
def expRzl (x : Rzl) : Rzl := ofReal (Real.exp (st x)) * expFormal (nstEps x)
theorem expRzl_def (x : Rzl) :
    expRzl x = ofReal (Real.exp (st x)) * expFormal (nstEps x) := by rfl

/-- The sine function on `Rzl`, defined on finite elements via its addition formula. -/
def sinRzl (x : Rzl) : Rzl :=
  ofReal (Real.sin (st x)) * cosFormal (nstEps x) +
    ofReal (Real.cos (st x)) * sinFormal (nstEps x)
theorem sinRzl_def (x : Rzl) :
    sinRzl x = ofReal (Real.sin (st x)) * cosFormal (nstEps x) +
      ofReal (Real.cos (st x)) * sinFormal (nstEps x) := by rfl

/-- The cosine function on `Rzl`, defined on finite elements via its addition formula. -/
def cosRzl (x : Rzl) : Rzl :=
  ofReal (Real.cos (st x)) * cosFormal (nstEps x) -
    ofReal (Real.sin (st x)) * sinFormal (nstEps x)
theorem cosRzl_def (x : Rzl) :
    cosRzl x = ofReal (Real.cos (st x)) * cosFormal (nstEps x) -
      ofReal (Real.sin (st x)) * sinFormal (nstEps x) := by rfl

private theorem nstEps_ofReal (x : ℝ) : nstEps (ofReal x) = 0 := by
  ext z; by_cases hz : 0 < z
  · simp [hz, hz.ne']
  · simp [hz]

private theorem nstEps_ofReal_add_mul_eps (x a : ℝ) :
    nstEps (ofReal x + ofReal a * eps) = ofReal a * eps := by
  ext z
  rw [nstEps_add, coeff_add, nstEps_ofReal, coeff_zero, zero_add, coeff_nstEps]
  by_cases hz : 0 < z
  · simp [hz]
  · simp [hz, show z ≠ 1 by omega]

private theorem st_ofReal_add_mul_eps (x a : ℝ) : st (ofReal x + ofReal a * eps) = x := by
  simp [st_add, st_ofReal_mul]

@[simp]
theorem expRzl_ofReal (x : ℝ) : expRzl (ofReal x) = ofReal (Real.exp x) := by
  rw [expRzl_def, st_ofReal, nstEps_ofReal, expFormal_def, formalSeries_zero]
  simp [expCoeff_def]

@[simp]
theorem sinRzl_ofReal (x : ℝ) : sinRzl (ofReal x) = ofReal (Real.sin x) := by
  rw [sinRzl_def, st_ofReal, nstEps_ofReal, cosFormal_def, sinFormal_def,
    formalSeries_zero, formalSeries_zero]
  simp [cosCoeff_def, sinCoeff_def]

@[simp]
theorem cosRzl_ofReal (x : ℝ) : cosRzl (ofReal x) = ofReal (Real.cos x) := by
  rw [cosRzl_def, st_ofReal, nstEps_ofReal, cosFormal_def, sinFormal_def,
    formalSeries_zero, formalSeries_zero]
  simp [cosCoeff_def, sinCoeff_def]

/-! ### Exact Coefficients for `sinRzl`, `cosRzl`, and `expRzl` at `x + a ε` -/

theorem coeff_sinRzl_neg (x a : ℝ) {z : ℤ} (hz : z < 0) :
    coeff (sinRzl (ofReal x + ofReal a * eps)) z = 0 := by
  rw [sinRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_add,
    coeff_ofReal_mul, coeff_ofReal_mul, cosFormal_def, sinFormal_def,
    coeff_formalSeries_ofReal_mul_eps, coeff_formalSeries_ofReal_mul_eps]
  simp [not_le.mpr hz]

theorem coeff_sinRzl_even (x a : ℝ) (m : ℕ) :
    coeff (sinRzl (ofReal x + ofReal a * eps)) (2 * m : ℕ) =
      (-1 : ℝ) ^ m * a ^ (2 * m) / ((2 * m).factorial : ℝ) * Real.sin x := by
  rw [sinRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_add,
    coeff_ofReal_mul, coeff_ofReal_mul, cosFormal_def, sinFormal_def,
    coeff_formalSeries_ofReal_mul_eps, coeff_formalSeries_ofReal_mul_eps]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, cosCoeff_def, sinCoeff_def,
    Nat.mul_mod_right, Nat.zero_ne_one, Nat.mul_div_right _ (by omega : 0 < 2),
    zero_mul, mul_zero, add_zero]
  ring

theorem coeff_sinRzl_odd (x a : ℝ) (m : ℕ) :
    coeff (sinRzl (ofReal x + ofReal a * eps)) (2 * m + 1 : ℕ) =
      (-1 : ℝ) ^ m * a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * Real.cos x := by
  rw [sinRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_add,
    coeff_ofReal_mul, coeff_ofReal_mul, cosFormal_def, sinFormal_def,
    coeff_formalSeries_ofReal_mul_eps, coeff_formalSeries_ofReal_mul_eps]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, cosCoeff_def, sinCoeff_def,
    hmod, one_ne_zero, hdiv, zero_mul, mul_zero, zero_add]
  ring

theorem coeff_sinRzl_eps_even (m : ℕ) : coeff (sinRzl eps) (2 * m : ℕ) = 0 := by
  rw [show eps = ofReal 0 + ofReal 1 * eps by simp, coeff_sinRzl_even, Real.sin_zero, mul_zero]

theorem coeff_sinRzl_eps_odd (m : ℕ) :
    coeff (sinRzl eps) (2 * m + 1 : ℕ) = (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) := by
  rw [show eps = ofReal 0 + ofReal 1 * eps by simp, coeff_sinRzl_odd, Real.cos_zero, one_pow,
    mul_one, mul_one]

theorem coeff_cosRzl_neg (x a : ℝ) {z : ℤ} (hz : z < 0) :
    coeff (cosRzl (ofReal x + ofReal a * eps)) z = 0 := by
  rw [cosRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_sub,
    coeff_ofReal_mul, coeff_ofReal_mul, cosFormal_def, sinFormal_def,
    coeff_formalSeries_ofReal_mul_eps, coeff_formalSeries_ofReal_mul_eps]
  simp [not_le.mpr hz]

theorem coeff_cosRzl_even (x a : ℝ) (m : ℕ) :
    coeff (cosRzl (ofReal x + ofReal a * eps)) (2 * m : ℕ) =
      (-1 : ℝ) ^ m * a ^ (2 * m) / ((2 * m).factorial : ℝ) * Real.cos x := by
  rw [cosRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_sub,
    coeff_ofReal_mul, coeff_ofReal_mul, cosFormal_def, sinFormal_def,
    coeff_formalSeries_ofReal_mul_eps, coeff_formalSeries_ofReal_mul_eps]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, cosCoeff_def, sinCoeff_def,
    Nat.mul_mod_right, Nat.zero_ne_one, Nat.mul_div_right _ (by omega : 0 < 2),
    zero_mul, mul_zero, sub_zero]
  ring

theorem coeff_cosRzl_odd (x a : ℝ) (m : ℕ) :
    coeff (cosRzl (ofReal x + ofReal a * eps)) (2 * m + 1 : ℕ) =
      -((-1 : ℝ) ^ m * a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * Real.sin x) := by
  rw [cosRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_sub,
    coeff_ofReal_mul, coeff_ofReal_mul, cosFormal_def, sinFormal_def,
    coeff_formalSeries_ofReal_mul_eps, coeff_formalSeries_ofReal_mul_eps]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, cosCoeff_def, sinCoeff_def,
    hmod, one_ne_zero, hdiv, zero_mul, mul_zero, zero_sub]
  ring

theorem coeff_cosRzl_eps_even (m : ℕ) :
    coeff (cosRzl eps) (2 * m : ℕ) = (-1 : ℝ) ^ m / ((2 * m).factorial : ℝ) := by
  rw [show eps = ofReal 0 + ofReal 1 * eps by simp, coeff_cosRzl_even, Real.cos_zero, one_pow,
    mul_one, mul_one]

theorem coeff_cosRzl_eps_odd (m : ℕ) : coeff (cosRzl eps) (2 * m + 1 : ℕ) = 0 := by
  rw [show eps = ofReal 0 + ofReal 1 * eps by simp, coeff_cosRzl_odd, Real.sin_zero, mul_zero,
    neg_zero]

theorem coeff_expRzl_neg (x a : ℝ) {z : ℤ} (hz : z < 0) :
    coeff (expRzl (ofReal x + ofReal a * eps)) z = 0 := by
  rw [expRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_ofReal_mul,
    expFormal_def, coeff_formalSeries_ofReal_mul_eps]
  simp [not_le.mpr hz]

theorem coeff_expRzl_nat (x a : ℝ) (k : ℕ) :
    coeff (expRzl (ofReal x + ofReal a * eps)) (k : ℤ) =
      a ^ k / (k.factorial : ℝ) * Real.exp x := by
  rw [expRzl_def, st_ofReal_add_mul_eps, nstEps_ofReal_add_mul_eps, coeff_ofReal_mul,
    expFormal_def, coeff_formalSeries_ofReal_mul_eps]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, expCoeff_def]; ring

theorem coeff_expRzl_eps (k : ℕ) : coeff (expRzl eps) (k : ℤ) = 1 / (k.factorial : ℝ) := by
  rw [show eps = ofReal 0 + ofReal 1 * eps by simp, coeff_expRzl_nat, Real.exp_zero, one_pow,
    mul_one]

/-! ### Coordinatewise MacLaurin `HasSum` Identities -/

private theorem coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Rzl) (z : ℤ) :
    coeff (∑ i ∈ s, f i) z = ∑ i ∈ s, coeff (f i) z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_binomial_eps (x a : ℝ) (N k : ℕ) :
    coeff ((ofReal x + ofReal a * eps) ^ N) (k : ℤ) =
      if k ≤ N then (N.choose k : ℝ) * a ^ k * x ^ (N - k) else 0 := by
  rw [add_comm, add_pow, coeff_sum_finset]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      coeff ((ofReal a * eps) ^ j * ofReal x ^ (N - j) * (N.choose j : Rzl)) (k : ℤ) =
        if j = k then (N.choose k : ℝ) * a ^ k * x ^ (N - k) else 0 := fun j _ => by
    have heq : (ofReal a * eps) ^ j * ofReal x ^ (N - j) * (N.choose j : Rzl) =
        ofReal ((N.choose j : ℝ) * a ^ j * x ^ (N - j)) * eps ^ j := by
      rw [mul_pow, ← map_pow, ← map_pow, ← ofReal_natCast, map_mul, map_mul]; ring
    rw [heq, ofReal_mul_eps_pow, coeff_single]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, show (k : ℤ) ≠ (j : ℤ) by omega]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ≤ N
  · rw [ite_eq_left_iff.mpr fun h => False.elim (h hk),
      Finset.sum_eq_single k (fun j _ hj => by simp [hj])
        (fun h => False.elim (h (Finset.mem_range.mpr (by omega))))]
    simp
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hk h)]
    exact Finset.sum_eq_zero fun j hj => by
      have hjlt : j < N + 1 := Finset.mem_range.mp hj; simp [show j ≠ k by omega]

private theorem choose_div_factorial_real {N k : ℕ} (hk : k ≤ N) :
    (N.choose k : ℝ) / (N.factorial : ℝ) =
      1 / ((k.factorial : ℝ) * ((N - k).factorial : ℝ)) := by
  have hnat : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
      (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hNk0 : ((N - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
  field_simp [hN, hk0, hNk0]; linarith

private theorem hasSum_binomial_shift {c g : ℕ → ℝ} {p : ℕ → ℕ} {x a s : ℝ} {k m : ℕ}
    (hlt : ∀ n < m, p n < k) (hge : ∀ j, k ≤ p (j + m))
    (hg : ∀ j, c (j + m) * ((p (j + m)).choose k : ℝ) * a ^ k * x ^ (p (j + m) - k) = g j)
    (hs : HasSum g s) :
    HasSum (fun n => c n * coeff ((ofReal x + ofReal a * eps) ^ p n) (k : ℤ)) s := by
  rw [← hasSum_nat_add_iff' m]
  have h0 : ∑ i ∈ Finset.range m,
      c i * coeff ((ofReal x + ofReal a * eps) ^ p i) (k : ℤ) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hlti := hlt i (Finset.mem_range.mp hi)
      rw [coeff_binomial_eps, ite_eq_right_iff.mpr fun h => False.elim (not_le_of_gt hlti h),
        mul_zero]
  have hfun : (fun j => c (j + m) * coeff ((ofReal x + ofReal a * eps) ^ p (j + m)) (k : ℤ)) = g :=
    funext fun j => by
      rw [coeff_binomial_eps, ite_eq_left_iff.mpr fun h => False.elim (h (hge j)),
        ← mul_assoc, ← mul_assoc, hg j]
  simpa [h0, hfun] using hs

/-- Coordinatewise MacLaurin power-series identity for `expRzl (ofReal x + ofReal a * eps)`. -/
theorem hasSum_coeff_expRzl (x a : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ) *
        coeff ((ofReal x + ofReal a * eps) ^ n) (k : ℤ))
      (coeff (expRzl (ofReal x + ofReal a * eps)) (k : ℤ)) := by
  rw [coeff_expRzl_nat]
  have hexp : HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  refine hasSum_binomial_shift (p := id) (m := k) (fun _ h => h) (fun j => Nat.le_add_left k j)
    (fun j => ?_) (hexp.mul_left (a ^ k / (k.factorial : ℝ)))
  dsimp only [id]
  have hc := choose_div_factorial_real (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel] at hc ⊢
  calc (1 : ℝ) / ((j + k).factorial : ℝ) * ((j + k).choose k : ℝ) * a ^ k * x ^ j
      = ((j + k).choose k : ℝ) / ((j + k).factorial : ℝ) * (a ^ k * x ^ j) := by ring
    _ = 1 / ((k.factorial : ℝ) * (j.factorial : ℝ)) * (a ^ k * x ^ j) := by rw [hc]
    _ = a ^ k / (k.factorial : ℝ) * (x ^ j / (j.factorial : ℝ)) := by ring

/-- Coordinatewise MacLaurin power-series identity for `sinRzl (ofReal x + ofReal a * eps)`. -/
theorem hasSum_coeff_sinRzl (x a : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) *
        coeff ((ofReal x + ofReal a * eps) ^ (2 * n + 1)) (k : ℤ))
      (coeff (sinRzl (ofReal x + ofReal a * eps)) (k : ℤ)) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [coeff_sinRzl_even]
    refine hasSum_binomial_shift (p := fun n => 2 * n + 1) (m := m) (fun _ h => by omega)
      (fun j => by omega) (fun j => ?_) ((Real.hasSum_sin x).mul_left _)
    have hk : 2 * m ≤ 2 * (j + m) + 1 := by omega
    have hsub : 2 * (j + m) + 1 - 2 * m = 2 * j + 1 := by omega
    have hc := choose_div_factorial_real hk; rw [hsub] at hc ⊢
    calc (-1 : ℝ) ^ (j + m) / ((2 * (j + m) + 1).factorial : ℝ) *
          ((2 * (j + m) + 1).choose (2 * m) : ℝ) * a ^ (2 * m) * x ^ (2 * j + 1)
        = (((2 * (j + m) + 1).choose (2 * m) : ℝ) / ((2 * (j + m) + 1).factorial : ℝ)) *
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ m * a ^ (2 * m) * x ^ (2 * j + 1)) := by
          rw [pow_add]; ring
      _ = _ := by rw [hc]; ring
  · rw [coeff_sinRzl_odd]
    refine hasSum_binomial_shift (p := fun n => 2 * n + 1) (m := m) (fun _ h => by omega)
      (fun j => by omega) (fun j => ?_) ((Real.hasSum_cos x).mul_left _)
    have hk : 2 * m + 1 ≤ 2 * (j + m) + 1 := by omega
    have hsub : 2 * (j + m) + 1 - (2 * m + 1) = 2 * j := by omega
    have hc := choose_div_factorial_real hk; rw [hsub] at hc ⊢
    calc (-1 : ℝ) ^ (j + m) / ((2 * (j + m) + 1).factorial : ℝ) *
          ((2 * (j + m) + 1).choose (2 * m + 1) : ℝ) * a ^ (2 * m + 1) * x ^ (2 * j)
        = (((2 * (j + m) + 1).choose (2 * m + 1) : ℝ) / ((2 * (j + m) + 1).factorial : ℝ)) *
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ m * a ^ (2 * m + 1) * x ^ (2 * j)) := by
          rw [pow_add]; ring
      _ = _ := by rw [hc]; ring

/-- Coordinatewise MacLaurin power-series identity for `cosRzl (ofReal x + ofReal a * eps)`. -/
theorem hasSum_coeff_cosRzl (x a : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((2 * n).factorial : ℝ) *
        coeff ((ofReal x + ofReal a * eps) ^ (2 * n)) (k : ℤ))
      (coeff (cosRzl (ofReal x + ofReal a * eps)) (k : ℤ)) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [coeff_cosRzl_even]
    refine hasSum_binomial_shift (p := fun n => 2 * n) (m := m) (fun _ h => by omega)
      (fun j => by omega) (fun j => ?_) ((Real.hasSum_cos x).mul_left _)
    have hk : 2 * m ≤ 2 * (j + m) := by omega
    have hsub : 2 * (j + m) - 2 * m = 2 * j := by omega
    have hc := choose_div_factorial_real hk; rw [hsub] at hc ⊢
    calc (-1 : ℝ) ^ (j + m) / ((2 * (j + m)).factorial : ℝ) *
          ((2 * (j + m)).choose (2 * m) : ℝ) * a ^ (2 * m) * x ^ (2 * j)
        = (((2 * (j + m)).choose (2 * m) : ℝ) / ((2 * (j + m)).factorial : ℝ)) *
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ m * a ^ (2 * m) * x ^ (2 * j)) := by
          rw [pow_add]; ring
      _ = _ := by rw [hc]; ring
  · rw [coeff_cosRzl_odd]
    refine hasSum_binomial_shift (p := fun n => 2 * n) (m := m + 1) (fun _ h => by omega)
      (fun j => by omega) (fun j => ?_)
      (by
        simpa [neg_mul] using
          ((Real.hasSum_sin x).mul_left
            (-((-1 : ℝ) ^ m * a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)))))
    have hk : 2 * m + 1 ≤ 2 * (j + (m + 1)) := by omega
    have hsub : 2 * (j + (m + 1)) - (2 * m + 1) = 2 * j + 1 := by omega
    have hc := choose_div_factorial_real hk; rw [hsub] at hc ⊢
    calc (-1 : ℝ) ^ (j + (m + 1)) / ((2 * (j + (m + 1))).factorial : ℝ) *
          ((2 * (j + (m + 1))).choose (2 * m + 1) : ℝ) * a ^ (2 * m + 1) * x ^ (2 * j + 1)
        = (((2 * (j + (m + 1))).choose (2 * m + 1) : ℝ) /
              ((2 * (j + (m + 1))).factorial : ℝ)) *
            (-((-1 : ℝ) ^ j * (-1 : ℝ) ^ m * a ^ (2 * m + 1) * x ^ (2 * j + 1))) := by
          rw [pow_add, pow_succ]; ring
      _ = _ := by rw [hc]; ring

/-! ### Derivatives of `sinRzl`, `cosRzl`, and `expRzl` -/

private theorem coeff_der_eps_ofReal_neg {f : Rzl → Rzl} {r x : ℝ}
    (h0 : f (ofReal x) = ofReal r)
    (hneg : ∀ w < 0, coeff (f (ofReal x + ofReal 1 * eps)) w = 0)
    (hzero : coeff (f (ofReal x + ofReal 1 * eps)) 0 = r) {z : ℤ} (hz : z < 0) :
    coeff (der f (ofReal x) eps) z = 0 := by
  rw [der_def, div_eq_mul_inv, inv_eps, mul_comm, coeff_omega_mul, coeff_sub, h0,
    show ofReal x + eps = ofReal x + ofReal 1 * eps by simp]
  rcases lt_or_eq_of_le (show z + 1 ≤ 0 by omega) with hlt | heq
  · rw [hneg _ hlt, coeff_ofReal, ite_eq_right_iff.mpr fun h => False.elim (hlt.ne h), sub_zero]
  · rw [heq, hzero, coeff_ofReal, ite_eq_left_iff.mpr fun h => False.elim (h rfl), sub_self]

private theorem coeff_der_eps_ofReal_nat {f : Rzl → Rzl} {r x : ℝ}
    (h0 : f (ofReal x) = ofReal r) (k : ℕ) :
    coeff (der f (ofReal x) eps) (k : ℤ) = coeff (f (ofReal x + eps)) (k + 1 : ℕ) := by
  rw [der_def, div_eq_mul_inv, inv_eps, mul_comm, coeff_omega_mul, coeff_sub, h0, coeff_ofReal]
  simp [show (k : ℤ) + 1 ≠ 0 by omega, Nat.cast_add, Nat.cast_one]

theorem coeff_der_sinRzl_neg (x : ℝ) {z : ℤ} (hz : z < 0) :
    coeff (der sinRzl (ofReal x) eps) z = 0 :=
  coeff_der_eps_ofReal_neg (sinRzl_ofReal x) (fun _ h => coeff_sinRzl_neg x 1 h)
    (by simpa using coeff_sinRzl_even x 1 0) hz

theorem coeff_der_sinRzl_even (x : ℝ) (m : ℕ) :
    coeff (der sinRzl (ofReal x) eps) (2 * m : ℕ) =
      (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) * Real.cos x := by
  rw [coeff_der_eps_ofReal_nat (sinRzl_ofReal x),
    show ofReal x + eps = ofReal x + ofReal 1 * eps by simp, coeff_sinRzl_odd, one_pow, mul_one]

theorem coeff_der_sinRzl_odd (x : ℝ) (m : ℕ) :
    coeff (der sinRzl (ofReal x) eps) (2 * m + 1 : ℕ) =
      (-1 : ℝ) ^ (m + 1) / ((2 * (m + 1)).factorial : ℝ) * Real.sin x := by
  rw [coeff_der_eps_ofReal_nat (sinRzl_ofReal x),
    show ofReal x + eps = ofReal x + ofReal 1 * eps by simp,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, coeff_sinRzl_even, one_pow, mul_one]

theorem st_der_sinRzl (x : ℝ) : st (der sinRzl (ofReal x) eps) = Real.cos x := by
  simpa [st_def] using coeff_der_sinRzl_even x 0

theorem sinRzl_inE : InE sinRzl := fun x => by
  have hr : restrictReal sinRzl = Real.sin := by ext t; simp [restrictReal_def]
  exact ⟨fun t => by simp, by rw [hr]; exact Real.differentiableAt_sin,
    by rw [hr, Real.deriv_sin, st_der_sinRzl]⟩

theorem coeff_der_cosRzl_neg (x : ℝ) {z : ℤ} (hz : z < 0) :
    coeff (der cosRzl (ofReal x) eps) z = 0 :=
  coeff_der_eps_ofReal_neg (cosRzl_ofReal x) (fun _ h => coeff_cosRzl_neg x 1 h)
    (by simpa using coeff_cosRzl_even x 1 0) hz

theorem coeff_der_cosRzl_even (x : ℝ) (m : ℕ) :
    coeff (der cosRzl (ofReal x) eps) (2 * m : ℕ) =
      -((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) * Real.sin x) := by
  rw [coeff_der_eps_ofReal_nat (cosRzl_ofReal x),
    show ofReal x + eps = ofReal x + ofReal 1 * eps by simp, coeff_cosRzl_odd, one_pow, mul_one]

theorem coeff_der_cosRzl_odd (x : ℝ) (m : ℕ) :
    coeff (der cosRzl (ofReal x) eps) (2 * m + 1 : ℕ) =
      (-1 : ℝ) ^ (m + 1) / ((2 * (m + 1)).factorial : ℝ) * Real.cos x := by
  rw [coeff_der_eps_ofReal_nat (cosRzl_ofReal x),
    show ofReal x + eps = ofReal x + ofReal 1 * eps by simp,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, coeff_cosRzl_even, one_pow, mul_one]

theorem st_der_cosRzl (x : ℝ) : st (der cosRzl (ofReal x) eps) = -Real.sin x := by
  simpa [st_def] using coeff_der_cosRzl_even x 0

theorem cosRzl_inE : InE cosRzl := fun x => by
  have hr : restrictReal cosRzl = Real.cos := by ext t; simp [restrictReal_def]
  exact ⟨fun t => by simp, by rw [hr]; exact Real.differentiableAt_cos,
    by rw [hr, Real.deriv_cos, st_der_cosRzl]⟩

theorem coeff_der_expRzl_neg (x : ℝ) {z : ℤ} (hz : z < 0) :
    coeff (der expRzl (ofReal x) eps) z = 0 :=
  coeff_der_eps_ofReal_neg (expRzl_ofReal x) (fun _ h => coeff_expRzl_neg x 1 h)
    (by simpa using coeff_expRzl_nat x 1 0) hz

theorem coeff_der_expRzl_nat (x : ℝ) (k : ℕ) :
    coeff (der expRzl (ofReal x) eps) (k : ℤ) =
      1 / ((k + 1).factorial : ℝ) * Real.exp x := by
  rw [coeff_der_eps_ofReal_nat (expRzl_ofReal x),
    show ofReal x + eps = ofReal x + ofReal 1 * eps by simp, coeff_expRzl_nat, one_pow]

theorem st_der_expRzl (x : ℝ) : st (der expRzl (ofReal x) eps) = Real.exp x := by
  simpa [st_def] using coeff_der_expRzl_nat x 0

theorem expRzl_inE : InE expRzl := fun x => by
  have hr : restrictReal expRzl = Real.exp := by ext t; simp [restrictReal_def]
  exact ⟨fun t => by simp, by rw [hr]; exact Real.differentiableAt_exp,
    by rw [hr, Real.deriv_exp, st_der_expRzl]⟩

end

end Papers.arxiv_2009_11424
