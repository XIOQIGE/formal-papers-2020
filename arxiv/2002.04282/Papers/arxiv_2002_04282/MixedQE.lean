module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2002_04282.QuantifierElimination
public import Papers.arxiv_2002_04282.Semilinear

/-!
# Computable Mixed Real–Integer Quantifier Elimination and Sentence Decider

Computable Weispfenning–Cooper–Fourier–Motzkin quantifier elimination for the mixed real-integer
structure $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$ (`largeLang`), executable decision
procedure for `largeLang` sentences, and raw integer-fractional union decomposition of
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable sets for Alexis Bès and Christian
Choffrut, *"Theories of real addition with and without a predicate for integers"*
(`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `intCastVec`, `unitHalfOpenCube`, `intRealSum`: canonical embedding $\mathbb{Z}^n \to
  \mathbb{R}^n$, half-open unit cube $[0, 1)^n$, and mixed sum $I + F \subseteq \mathbb{R}^n$.
- `decideLargeSentence`, `decideLargeSentence_eq_true_iff`, `decidableRealizeLargeSentence`:
  computable Boolean decision procedure and `Decidable` instance for sentences of `largeLang`.
- `IsLargeDefinable.exists_raw_int_frac_union`: finite mixed union decomposition $X = \bigcup_j
  (A_j + B_j)$ with $A_j$ definable in $\langle \mathbb{Z}, +, < \rangle$ and $B_j \subseteq
  [0, 1)^n$ definable in $\langle \mathbb{R}, +, <, 1 \rangle$.

## Source correspondence

- Section 2 (`\label{sec:prelim}`): mixed integer-fractional separation
  (`\label{th:separation-integer-fractional}`, raw union stage) and decidability of `largeLang`.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Canonical Integer-Fractional Carriers -/

/-- Coordinatewise coercion $\mathbb{Z}^n \to \mathbb{R}^n$. -/
def intCastVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (z i : ℝ)

lemma intCastVec_def {n : ℕ} (z : Fin n → ℤ) : intCastVec z = fun i ↦ (z i : ℝ) := by rfl

@[simp, grind =]
lemma intCastVec_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : intCastVec z i = (z i : ℝ) := by rfl

/-- The half-open unit cube $[0, 1)^n \subseteq \mathbb{R}^n$. -/
def unitHalfOpenCube (n : ℕ) : Set (Fin n → ℝ) := {f | ∀ i, 0 ≤ f i ∧ f i < 1}

lemma unitHalfOpenCube_def (n : ℕ) :
    unitHalfOpenCube n = {f | ∀ i, 0 ≤ f i ∧ f i < 1} := by rfl

@[simp, grind =]
lemma mem_unitHalfOpenCube_iff {n : ℕ} {f : Fin n → ℝ} :
    f ∈ unitHalfOpenCube n ↔ ∀ i, 0 ≤ f i ∧ f i < 1 := by rfl

/-- The half-open unit cube $[0, 1)^n$ is definable in $\langle \mathbb{R}, +, <, 1 \rangle$. -/
lemma isSmallDefinable_unitHalfOpenCube (n : ℕ) : IsSmallDefinable (unitHalfOpenCube n) := by
  have hEq : unitHalfOpenCube n = ⋂ i : Fin n,
      ratWeakHalfSpace (-Pi.single i 1) 0 ∩ ratStrictHalfSpace (Pi.single i 1) 1 := by
    ext f; simp only [mem_unitHalfOpenCube_iff, Set.mem_iInter, Set.mem_inter_iff,
      mem_ratWeakHalfSpace_iff, mem_ratStrictHalfSpace_iff, evalRatLinear_neg,
      evalRatLinear_single, one_mul, Rat.cast_zero, Rat.cast_one]
    exact forall_congr' fun i ↦ and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ Iff.rfl
  rw [hEq]
  exact isSmallDefinable_iInter_of_finite fun i ↦
    (isSmallDefinable_ratWeakHalfSpace _ _).inter (isSmallDefinable_ratStrictHalfSpace _ _)

/-- Pointwise sum $I + F = \{z + f \mid z \in I,\, f \in F\} \subseteq \mathbb{R}^n$. -/
def intRealSum {n : ℕ} (I : Set (Fin n → ℤ)) (F : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ z ∈ I, ∃ f ∈ F, x = intCastVec z + f}

lemma intRealSum_def {n : ℕ} (I : Set (Fin n → ℤ)) (F : Set (Fin n → ℝ)) :
    intRealSum I F = {x | ∃ z ∈ I, ∃ f ∈ F, x = intCastVec z + f} := by rfl

@[simp, grind =]
lemma mem_intRealSum_iff {n : ℕ} {I : Set (Fin n → ℤ)} {F : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ intRealSum I F ↔ ∃ z ∈ I, ∃ f ∈ F, x = intCastVec z + f := by rfl

/-- Uniqueness of floor-fractional decomposition in $\mathbb{R}^n$: if $x = z + f$ with
$z \in \mathbb{Z}^n$ and $f \in [0, 1)^n$, then $z_i = \lfloor x_i \rfloor$ and
$f_i = \mathrm{fract}(x_i)$. -/
lemma eq_floor_and_fract_of_mem_unitHalfOpenCube {n : ℕ} {x f : Fin n → ℝ} {z : Fin n → ℤ}
    (hf : f ∈ unitHalfOpenCube n) (hx : x = intCastVec z + f) :
    (z = fun i ↦ ⌊x i⌋) ∧ (f = fun i ↦ Int.fract (x i)) := by
  have hz : ∀ i, z i = ⌊x i⌋ := fun i ↦ by
    have hxi : x i = (z i : ℝ) + f i := by simp [hx]
    exact (Int.floor_eq_iff.mpr ⟨by linarith [(hf i).1], by linarith [(hf i).2]⟩).symm
  refine ⟨funext hz, funext fun i ↦ ?_⟩
  have hxi : x i = (z i : ℝ) + f i := by simp [hx]
  have hfr := Int.floor_add_fract (x i); rw [← hz i] at hfr; linarith

/-! ### Computable Integer Clauses and 1D Cooper Elimination -/

private def evalZ {m : ℕ} (a : Fin m → ℤ) (z : Fin m → ℤ) : ℤ := ∑ i, a i * z i
private lemma evalZ_snoc {m : ℕ} (a : Fin (m + 1) → ℤ) (z : Fin m → ℤ) (t : ℤ) :
    evalZ a (Fin.snoc z t) = evalZ (Fin.init a) z + a (Fin.last m) * t := by
  rw [evalZ, Fin.sum_univ_castSucc]; simp [evalZ, Fin.init]
private lemma evalZ_neg {m : ℕ} (a : Fin m → ℤ) (z : Fin m → ℤ) :
    evalZ (-a) z = -evalZ a z := by simp [evalZ, Finset.sum_neg_distrib]
private lemma evalZ_add {m : ℕ} (a b : Fin m → ℤ) (z : Fin m → ℤ) :
    evalZ (a + b) z = evalZ a z + evalZ b z := by simp [evalZ, add_mul, Finset.sum_add_distrib]
private lemma evalZ_sub {m : ℕ} (a b : Fin m → ℤ) (z : Fin m → ℤ) :
    evalZ (a - b) z = evalZ a z - evalZ b z := by simp [evalZ, sub_mul, Finset.sum_sub_distrib]
private lemma evalZ_smul {m : ℕ} (c : ℤ) (a : Fin m → ℤ) (z : Fin m → ℤ) :
    evalZ (c • a) z = c * evalZ a z := by simp [evalZ, Finset.mul_sum, mul_assoc]

private lemma emod_toNat_spec (x : ℤ) {D : ℕ} (hD : 0 < D) :
    let r := (x % (D : ℤ)).toNat
    r < D ∧ (r : ℤ) = x % (D : ℤ) ∧ ((D : ℕ) : ℤ) ∣ (x - (r : ℤ)) := by
  have hDz : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  set r := (x % (D : ℤ)).toNat
  have hr_eq : (r : ℤ) = x % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hDz))
  refine ⟨by exact_mod_cast (hr_eq.symm ▸ Int.emod_lt_of_pos x hDz), hr_eq, x / (D : ℤ), ?_⟩
  have := Int.mul_ediv_add_emod x (D : ℤ); rw [hr_eq]; linarith

private def listPosLCM : List ℕ → ℕ
  | [] => 1
  | k :: rest => if k = 0 then listPosLCM rest else Nat.lcm k (listPosLCM rest)
private lemma listPosLCM_pos : ∀ ks : List ℕ, 0 < listPosLCM ks
  | [] => Nat.zero_lt_one
  | k :: rest => by
      simp only [listPosLCM]; split_ifs with hk
      · exact listPosLCM_pos rest
      · exact Nat.lcm_pos (Nat.pos_of_ne_zero hk) (listPosLCM_pos rest)
private lemma dvd_listPosLCM {ks : List ℕ} {k : ℕ} (hmem : k ∈ ks) (hk : k ≠ 0) :
    k ∣ listPosLCM ks := by
  induction ks with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [listPosLCM, hk, Nat.dvd_lcm_left]
    · simp only [listPosLCM]; split_ifs
      · exact ih hrest
      · exact dvd_trans (ih hrest) (Nat.dvd_lcm_right _ _)

private inductive IntLit (m : ℕ) : Type
  | lt (a : Fin m → ℤ) (b : ℤ)
  | dvdSucc (d : ℕ) (a : Fin m → ℤ) (b : ℤ)
private def IntLit.holds {m : ℕ} (lit : IntLit m) (z : Fin m → ℤ) : Prop :=
  match lit with
  | .lt a b => evalZ a z + b < 0
  | .dvdSucc d a b => ((d + 1 : ℕ) : ℤ) ∣ (evalZ a z + b)
private def negIntLit {m : ℕ} : IntLit m → List (IntLit m)
  | .lt a b => [.lt (-a) (-b - 1)]
  | .dvdSucc d a b => (List.range d).map fun (r : ℕ) ↦ .dvdSucc d a (b - Int.ofNat (r + 1))

private lemma exists_negIntLit_iff {m : ℕ} (lit : IntLit m) (z : Fin m → ℤ) :
    (∃ l ∈ negIntLit lit, l.holds z) ↔ ¬ lit.holds z := by
  cases lit with
  | lt a b =>
    simp only [negIntLit, List.mem_singleton, exists_eq_left, IntLit.holds, evalZ_neg]; omega
  | dvdSucc d a b =>
    simp only [negIntLit, List.mem_map, List.mem_range, exists_exists_and_eq_and,
      Int.ofNat_eq_natCast, IntLit.holds]
    refine ⟨fun ⟨r, hr, hdvd⟩ hEdvd ↦ ?_, fun hndvd ↦ ?_⟩
    · have h1 := dvd_sub hEdvd hdvd
      rw [show (evalZ a z + b) - (evalZ a z + (b - ((r + 1 : ℕ) : ℤ))) =
        ((r + 1 : ℕ) : ℤ) by ring] at h1
      have hle : d + 1 ≤ r + 1 := by exact_mod_cast Int.le_of_dvd (by positivity) h1
      omega
    · rcases emod_toNat_spec (evalZ a z + b) (Nat.succ_pos d) with ⟨hk_lt, _, q, hq⟩
      set k := ((evalZ a z + b) % ((d + 1 : ℕ) : ℤ)).toNat
      have hk_ne : k ≠ 0 := fun h0 ↦ hndvd ⟨q, by rw [h0] at hq; push_cast at hq ⊢; linarith⟩
      refine ⟨k - 1, by omega, q, ?_⟩
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)]; push_cast at hq ⊢; linarith

private lemma isIntOrderDefinable_intLit {m : ℕ} (lit : IntLit m) :
    IsIntOrderDefinable {z : Fin m → ℤ | lit.holds z} := by
  cases lit with
  | lt a b =>
    suffices {z : Fin m → ℤ | (IntLit.lt a b).holds z} = {z | ∑ i, a i * z i < -b} by
      rw [this]; exact isIntOrderDefinable_intLinearLt a (-b)
    ext z; simp only [Set.mem_ofPred_eq, IntLit.holds, evalZ]; omega
  | dvdSucc d a b =>
    let c : Fin (m + 1) → ℤ := Fin.snoc a (-((d + 1 : ℕ) : ℤ))
    suffices {z : Fin m → ℤ | (IntLit.dvdSucc d a b).holds z} =
        (fun w : Fin (m + 1) → ℤ ↦ w ∘ Fin.castSucc) '' {w | ∑ j, c j * w j = -b} by
      rw [this]; exact (isIntOrderDefinable_intLinearEq c (-b)).image_comp Fin.castSucc
    ext z; simp only [Set.mem_ofPred_eq, IntLit.holds, Set.mem_image]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨Fin.snoc z q, ?_, by ext i; simp⟩, fun ⟨w, hw, hzw⟩ ↦ ?_⟩
    · rw [Fin.sum_univ_castSucc]; simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
      change evalZ a z + (-((d + 1 : ℕ) : ℤ)) * q = -b; linarith
    · subst hzw; refine ⟨w (Fin.last m), ?_⟩
      rw [Fin.sum_univ_castSucc] at hw; simp only [c, Fin.snoc_castSucc, Fin.snoc_last] at hw
      change evalZ a (w ∘ Fin.castSucc) + (-((d + 1 : ℕ) : ℤ)) * w (Fin.last m) = -b at hw; linarith

private def ineqScaleLCM {m : ℕ} (clause : List (IntLit (m + 1))) : ℕ :=
  listPosLCM (clause.map fun | .lt a _ => (a (Fin.last m)).natAbs | .dvdSucc _ _ _ => 0)
private inductive ScaledLit (m : ℕ) : Type
  | indep (il : IntLit m) | lower (a : Fin m → ℤ) (b : ℤ)
  | upper (a : Fin m → ℤ) (b : ℤ) | cong (d : ℕ) (c : ℤ) (a : Fin m → ℤ) (b : ℤ)
private def ScaledLit.holds {m : ℕ} (sl : ScaledLit m) (z : Fin m → ℤ) (w : ℤ) : Prop :=
  match sl with
  | .indep il => il.holds z | .lower a b => evalZ a z + b < w
  | .upper a b => w < evalZ a z + b | .cong d c a b => ((d + 1 : ℕ) : ℤ) ∣ (evalZ a z + b + c * w)
private def scaleIntLit {m : ℕ} (L : ℕ) : IntLit (m + 1) → ScaledLit m
  | .lt a b =>
      let c := a (Fin.last m)
      if c = 0 then .indep (.lt (Fin.init a) b)
      else if c < 0 then .lower (((L : ℤ) / (-c)) • Fin.init a) (((L : ℤ) / (-c)) * b)
      else .upper ((-((L : ℤ) / c)) • Fin.init a) (-((L : ℤ) / c) * b)
  | .dvdSucc d a b =>
      let c := a (Fin.last m)
      if c = 0 then .indep (.dvdSucc d (Fin.init a) b)
      else .cong (L * (d + 1) - 1) c ((L : ℤ) • Fin.init a) ((L : ℤ) * b)

private lemma scale_ineq_aux {L : ℕ} {d e : ℤ} (hL : 0 < (L : ℤ)) (hd : 0 < d)
    (hdvd : d ∣ (L : ℤ)) :
    ((L : ℤ) / d) * d = (L : ℤ) ∧ (e < 0 ↔ ((L : ℤ) / d) * e < 0) := by
  set q : ℤ := (L : ℤ) / d; have hqd : q * d = (L : ℤ) := Int.ediv_mul_cancel hdvd
  have hq : 0 < q := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hle) (le_of_lt hd); linarith
  refine ⟨hqd, fun h ↦ by have := mul_lt_mul_of_pos_left h hq; linarith, fun h ↦ ?_⟩
  by_contra hge; have := mul_nonneg (le_of_lt hq) (Int.not_lt.mp hge); linarith

private lemma scaleIntLit_holds_iff {m : ℕ} {clause : List (IntLit (m + 1))}
    {lit : IntLit (m + 1)} (hmem : lit ∈ clause) (z : Fin m → ℤ) (t : ℤ) :
    lit.holds (Fin.snoc z t) ↔
      (scaleIntLit (ineqScaleLCM clause) lit).holds z ((ineqScaleLCM clause : ℤ) * t) := by
  set L := ineqScaleLCM clause; have hL_pos : 0 < L := listPosLCM_pos _
  have hL_zpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_pos
  cases lit with
  | lt a b =>
    simp only [IntLit.holds, evalZ_snoc, scaleIntLit]; set c := a (Fin.last m)
    have hdvd_abs : c ≠ 0 → (c.natAbs : ℤ) ∣ (L : ℤ) := fun hc0 ↦ by
      exact_mod_cast dvd_listPosLCM (List.mem_map_of_mem hmem) (Int.natAbs_ne_zero.mpr hc0)
    rcases lt_trichotomy c 0 with hneg | hzero | hpos
    · have hc0 : ¬(c = 0) := ne_of_lt hneg; have hdvd := hdvd_abs hc0
      rw [show (c.natAbs : ℤ) = -c by omega] at hdvd
      simp only [hc0, ↓reduceIte, hneg, ScaledLit.holds, evalZ_smul]
      rcases scale_ineq_aux hL_zpos (e := evalZ (Fin.init a) z + c * t + b) (by omega) hdvd
        with ⟨hqc, hiff⟩
      have hqct : ((L : ℤ) / (-c)) * (c * t) = -(L : ℤ) * t := by
        rw [show ((L : ℤ) / (-c)) * (c * t) = -(((L : ℤ) / (-c)) * (-c)) * t by ring, hqc]
      exact hiff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp [hzero, ScaledLit.holds, IntLit.holds]
    · have hc0 : ¬(c = 0) := ne_of_gt hpos; have hdvd := hdvd_abs hc0
      rw [show (c.natAbs : ℤ) = c by omega] at hdvd
      simp only [hc0, ↓reduceIte, not_lt_of_gt hpos, ScaledLit.holds, evalZ_smul]
      rcases scale_ineq_aux hL_zpos (e := evalZ (Fin.init a) z + c * t + b) hpos hdvd
        with ⟨hqc, hiff⟩
      have hqct : ((L : ℤ) / c) * (c * t) = (L : ℤ) * t := by
        rw [show ((L : ℤ) / c) * (c * t) = (((L : ℤ) / c) * c) * t by ring, hqc]
      exact hiff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  | dvdSucc d a b =>
    simp only [IntLit.holds, evalZ_snoc, scaleIntLit]
    by_cases hc0 : a (Fin.last m) = 0
    · simp [hc0, ScaledLit.holds, IntLit.holds]
    · simp only [hc0, ↓reduceIte, ScaledLit.holds, evalZ_smul]
      have hmod : ((L * (d + 1) - 1 + 1 : ℕ) : ℤ) = (L : ℤ) * ((d + 1 : ℕ) : ℤ) := by
        rw [Nat.sub_add_cancel (Nat.mul_pos hL_pos (Nat.succ_pos d))]; push_cast; rfl
      rw [hmod, show (L : ℤ) * evalZ (Fin.init a) z + (L : ℤ) * b + a (Fin.last m) * ((L : ℤ) * t) =
          (L : ℤ) * (evalZ (Fin.init a) z + a (Fin.last m) * t + b) by ring]
      exact (mul_dvd_mul_iff_left (ne_of_gt hL_zpos)).symm

private def substScaledLit {m : ℕ} (a₀ : Fin m → ℤ) (s : ℤ) : ScaledLit m → IntLit m
  | .indep il => il | .lower a b => .lt (a - a₀) (b - s)
  | .upper a b => .lt (a₀ - a) (s - b) | .cong d c a b => .dvdSucc d (a + c • a₀) (b + c * s)
private lemma substScaledLit_holds_iff {m : ℕ} (a₀ : Fin m → ℤ) (s : ℤ) (sl : ScaledLit m)
    (z : Fin m → ℤ) : (substScaledLit a₀ s sl).holds z ↔ sl.holds z (evalZ a₀ z + s) := by
  cases sl with
  | indep _ => rfl
  | lower a b | upper a b =>
    simp only [substScaledLit, IntLit.holds, ScaledLit.holds, evalZ_sub]; omega
  | cong d c a b =>
    simp only [substScaledLit, IntLit.holds, ScaledLit.holds, evalZ_add, evalZ_smul]
    exact iff_of_eq (congr rfl (by ring))
private def scaledCongLCM {m : ℕ} (sls : List (ScaledLit m)) : ℕ :=
  listPosLCM (sls.map fun | .cong d _ _ _ => d + 1 | _ => 0)
private lemma scaledCong_periodic {m : ℕ} {sls : List (ScaledLit m)}
    {d : ℕ} {c : ℤ} {a : Fin m → ℤ} {b : ℤ} (hmem : ScaledLit.cong d c a b ∈ sls)
    (z : Fin m → ℤ) {w w' : ℤ} (hdvd : ((scaledCongLCM sls : ℕ) : ℤ) ∣ (w - w')) :
    (ScaledLit.cong d c a b).holds z w ↔ (ScaledLit.cong d c a b).holds z w' := by
  have hmod : ((d + 1 : ℕ) : ℤ) ∣ ((scaledCongLCM sls : ℕ) : ℤ) := by
    exact_mod_cast dvd_listPosLCM (List.mem_map_of_mem hmem) (Nat.succ_ne_zero d)
  have hdiff : ((d + 1 : ℕ) : ℤ) ∣ c * (w - w') := dvd_mul_of_dvd_right (dvd_trans hmod hdvd) c
  dsimp [ScaledLit.holds]
  rw [show evalZ a z + b + c * w = (evalZ a z + b + c * w') + c * (w - w') by ring]
  exact ⟨fun h ↦ by simpa using dvd_sub h hdiff, fun h ↦ dvd_add h hdiff⟩

private def extractLowers {m : ℕ} : List (ScaledLit m) → List ((Fin m → ℤ) × ℤ)
  | [] => [] | .lower a b :: rest => (a, b) :: extractLowers rest | _ :: rest => extractLowers rest
private lemma mem_extractLowers_iff {m : ℕ} {sls : List (ScaledLit m)} {p : (Fin m → ℤ) × ℤ} :
    p ∈ extractLowers sls ↔ ScaledLit.lower p.1 p.2 ∈ sls := by
  induction sls with
  | nil => simp [extractLowers]
  | cons sl rest ih => cases sl <;> simp [extractLowers, ih]; rcases p with ⟨a, b⟩; simp
private def dropBounds {m : ℕ} : List (ScaledLit m) → List (ScaledLit m) :=
  List.filter fun | .indep _ | .cong _ _ _ _ => true | .lower _ _ | .upper _ _ => false
private def elimIntClauseLast {m : ℕ} (clause : List (IntLit (m + 1))) : List (List (IntLit m)) :=
  let L := ineqScaleLCM clause
  let sls : List (ScaledLit m) := .cong (L - 1) 1 0 0 :: clause.map (scaleIntLit L)
  let D := scaledCongLCM sls
  match extractLowers sls with
  | [] => (List.range D).map fun (r : ℕ) ↦ (dropBounds sls).map (substScaledLit 0 (Int.ofNat r))
  | l_hd :: l_tl =>
      (l_hd :: l_tl).flatMap fun l₀ ↦
        (List.range D).map fun (j : ℕ) ↦ sls.map (substScaledLit l₀.1 (l₀.2 + 1 + Int.ofNat j))
private def strictLowerBoundScaled {m : ℕ} (z : Fin m → ℤ) : List (ScaledLit m) → ℤ
  | [] => 0 | .upper a b :: rest => min (strictLowerBoundScaled z rest) (evalZ a z + b - 1)
  | _ :: rest => strictLowerBoundScaled z rest
private lemma strictLowerBoundScaled_lt {m : ℕ} (z : Fin m → ℤ) (sls : List (ScaledLit m)) :
    ∀ a b, ScaledLit.upper a b ∈ sls → strictLowerBoundScaled z sls < evalZ a z + b := by
  induction sls with
  | nil => simp
  | cons sl rest ih =>
    intro a b hmem; rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [strictLowerBoundScaled]; omega
    · cases sl <;> simp only [strictLowerBoundScaled]
      all_goals have := ih a b hrest; omega
private lemma exists_max_of_ne_nil {α : Type*} (f : α → ℤ) :
    ∀ {l : List α}, l ≠ [] → ∃ a₀ ∈ l, ∀ x ∈ l, f x ≤ f a₀
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun x hx ↦ by rw [List.mem_singleton.mp hx]⟩
  | a :: b :: rest, _ => by
      rcases exists_max_of_ne_nil f (List.cons_ne_nil b rest) with ⟨a₀, ha₀, hmax⟩
      by_cases hle : f a₀ ≤ f a
      · exact ⟨a, List.mem_cons_self .., fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun h ↦ h ▸ le_rfl) (fun h ↦ le_trans (hmax x h) hle)⟩
      · exact ⟨a₀, List.mem_cons_of_mem a ha₀, fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun h ↦ by rw [h]; omega) (fun h ↦ hmax x h)⟩

private lemma elimIntClauseLast_iff {m : ℕ} (clause : List (IntLit (m + 1))) (z : Fin m → ℤ) :
    (∃ t : ℤ, ∀ lit ∈ clause, lit.holds (Fin.snoc z t)) ↔
      ∃ c' ∈ elimIntClauseLast clause, ∀ lit ∈ c', lit.holds z := by
  dsimp only [elimIntClauseLast]
  set L := ineqScaleLCM clause; have hL_pos : 0 < L := listPosLCM_pos _
  set sls : List (ScaledLit m) := .cong (L - 1) 1 0 0 :: clause.map (scaleIntLit L)
  have hsls_iff : (∃ t : ℤ, ∀ lit ∈ clause, lit.holds (Fin.snoc z t)) ↔
      ∃ w : ℤ, ∀ sl ∈ sls, sl.holds z w := by
    have hL_succ : ((L - 1 + 1 : ℕ) : ℤ) = (L : ℤ) := Nat.cast_inj.mpr (Nat.sub_add_cancel hL_pos)
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨(L : ℤ) * t, fun sl hsl ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    · rcases List.mem_cons.mp hsl with rfl | hmap
      · simp only [ScaledLit.holds, hL_succ, evalZ]; exact ⟨t, by simp⟩
      · rcases List.mem_map.mp hmap with ⟨lit, hmem, rfl⟩
        exact (scaleIntLit_holds_iff hmem z t).mp (ht lit hmem)
    · have h0 := hw (.cong (L - 1) 1 0 0) (List.mem_cons_self ..)
      simp only [ScaledLit.holds, hL_succ, evalZ] at h0
      rcases (show (L : ℤ) ∣ w by simpa using h0) with ⟨t, rfl⟩
      exact ⟨t, fun lit hmem ↦ (scaleIntLit_holds_iff hmem z t).mpr
        (hw _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)))⟩
  rw [hsls_iff]; set D := scaledCongLCM sls; have hD_pos : 0 < D := listPosLCM_pos _
  have hD_zpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
  have heval0 : evalZ (0 : Fin m → ℤ) z = 0 := by simp [evalZ]
  cases hlow : extractLowers sls with
  | nil =>
    simp only [List.mem_map, List.mem_range, exists_exists_and_eq_and, Int.ofNat_eq_natCast,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, substScaledLit_holds_iff,
      heval0, zero_add]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨r, _, hall⟩ ↦ ?_⟩
    · rcases emod_toNat_spec w hD_pos with ⟨hr_lt, _, hdvd⟩
      refine ⟨(w % (D : ℤ)).toNat, hr_lt, fun sl hsl ↦ ?_⟩
      rcases List.mem_filter.mp hsl with ⟨hsl_mem, hkeep⟩
      rcases sl with il | ⟨a, b⟩ | ⟨a, b⟩ | ⟨d, c, a, b⟩
      · exact hw _ hsl_mem
      · cases hkeep
      · cases hkeep
      · exact (scaledCong_periodic hsl_mem z hdvd).mp (hw _ hsl_mem)
    · set M := strictLowerBoundScaled z sls
      let k : ℕ := ((r : ℤ) - M + 1).toNat; let w : ℤ := (r : ℤ) - (k : ℤ) * (D : ℤ)
      have hdvd : ((D : ℕ) : ℤ) ∣ (w - (r : ℤ)) := ⟨-(k : ℤ), by dsimp [w]; ring⟩
      refine ⟨w, fun sl hsl ↦ ?_⟩; rcases sl with il | ⟨a, b⟩ | ⟨a, b⟩ | ⟨d, c, a, b⟩
      · exact hall (ScaledLit.indep il) (List.mem_filter.mpr ⟨hsl, rfl⟩)
      · have := (mem_extractLowers_iff (p := (a, b))).mpr hsl; rw [hlow] at this; cases this
      · have hMu := strictLowerBoundScaled_lt z sls a b hsl
        have : 0 ≤ (k : ℤ) := Nat.cast_nonneg k
        have hkd : (k : ℤ) ≤ (k : ℤ) * (D : ℤ) := by nlinarith
        have hk_ge : (r : ℤ) - M + 1 ≤ (k : ℤ) := by omega
        dsimp [ScaledLit.holds, w]; linarith
      · exact (scaledCong_periodic hsl z hdvd).mpr
          (hall (ScaledLit.cong d c a b) (List.mem_filter.mpr ⟨hsl, rfl⟩))
  | cons l_hd l_tl =>
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨_, ⟨l₀, _, j, _, rfl⟩, hall⟩ ↦ ?_⟩
    · rcases exists_max_of_ne_nil (fun l : (Fin m → ℤ) × ℤ ↦ evalZ l.1 z + l.2)
        (List.cons_ne_nil l_hd l_tl) with ⟨l₀, hl₀, hmax⟩
      set A₀ : ℤ := evalZ l₀.1 z + l₀.2
      have hA₀_lt : A₀ < w := hw _ (mem_extractLowers_iff.mp (hlow ▸ hl₀))
      rcases emod_toNat_spec (w - (A₀ + 1)) hD_pos with ⟨hj_lt, hj_eq, q, hq⟩
      let w' : ℤ := evalZ l₀.1 z + (l₀.2 + 1 + (((w - (A₀ + 1)) % (D : ℤ)).toNat : ℤ))
      have hw'_le : w' ≤ w := by
        have hq0 : 0 ≤ (w - (A₀ + 1)) / (D : ℤ) := Int.ediv_nonneg (by omega) (le_of_lt hD_zpos)
        have hdiv := Int.mul_ediv_add_emod (w - (A₀ + 1)) (D : ℤ)
        have hmul0 := mul_nonneg (le_of_lt hD_zpos) hq0
        dsimp [w', A₀] at *; rw [hj_eq]; linarith
      have hdvd : ((D : ℕ) : ℤ) ∣ (w - w') := ⟨q, by dsimp [w', A₀] at *; linarith⟩
      refine ⟨_, ⟨l₀, hl₀, _, hj_lt, rfl⟩, ?_⟩
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        substScaledLit_holds_iff]
      intro sl hsl; rcases sl with il | ⟨a, b⟩ | ⟨a, b⟩ | ⟨d, c, a, b⟩
      · exact hw _ hsl
      · have := hmax (a, b) (hlow ▸ (mem_extractLowers_iff (p := (a, b))).mpr hsl)
        dsimp [ScaledLit.holds, A₀] at *; omega
      · have := hw _ hsl; dsimp [ScaledLit.holds] at *; omega
      · exact (scaledCong_periodic hsl z hdvd).mp (hw _ hsl)
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        substScaledLit_holds_iff] at hall
      exact ⟨evalZ l₀.1 z + (l₀.2 + 1 + (j : ℤ)), hall⟩

/-! ### Computable Rational Box Clauses and 1D Fourier–Motzkin Elimination -/

private structure RatLit (m : ℕ) where
  a : Fin m → ℚ
  b : ℚ
  strict : Bool
private def RatLit.holds {m : ℕ} (rl : RatLit m) (f : Fin m → ℝ) : Prop :=
  if rl.strict then evalRatLinear rl.a f < (rl.b : ℝ) else evalRatLinear rl.a f ≤ (rl.b : ℝ)
private def negRatLit {m : ℕ} (rl : RatLit m) : RatLit m := ⟨-rl.a, -rl.b, !rl.strict⟩
private lemma negRatLit_holds_iff {m : ℕ} (rl : RatLit m) (f : Fin m → ℝ) :
    (negRatLit rl).holds f ↔ ¬ rl.holds f := by
  rcases rl with ⟨a, b, false | true⟩ <;> simp only [negRatLit, RatLit.holds, Bool.not_false,
    Bool.not_true, ↓reduceIte, Bool.false_eq_true, evalRatLinear_neg, Rat.cast_neg] <;>
    (constructor <;> intro h <;> linarith)
private lemma isSmallDefinable_ratLit {m : ℕ} (rl : RatLit m) :
    IsSmallDefinable {f : Fin m → ℝ | rl.holds f} := by
  rcases rl with ⟨a, b, false | true⟩
  · suffices {f | (RatLit.mk a b false).holds f} = ratWeakHalfSpace a b by
      rw [this]; exact isSmallDefinable_ratWeakHalfSpace a b
    ext; simp [RatLit.holds]
  · suffices {f | (RatLit.mk a b true).holds f} = ratStrictHalfSpace a b by
      rw [this]; exact isSmallDefinable_ratStrictHalfSpace a b
    ext; simp [RatLit.holds]

private def ratSatLower (p : ℝ × Bool) (t : ℝ) : Prop := if p.2 then p.1 < t else p.1 ≤ t
private def ratSatUpper (q : ℝ × Bool) (t : ℝ) : Prop := if q.2 then t < q.1 else t ≤ q.1
private def ratCompat (p q : ℝ × Bool) : Prop := if p.2 || q.2 then p.1 < q.1 else p.1 ≤ q.1
private lemma ratSatLower_total (p₁ p₂ : ℝ × Bool) :
    (∀ t, ratSatLower p₁ t → ratSatLower p₂ t) ∨ (∀ t, ratSatLower p₂ t → ratSatLower p₁ t) := by
  rcases p₁ with ⟨a₁, false | true⟩ <;> rcases p₂ with ⟨a₂, false | true⟩ <;>
    simp only [ratSatLower, ↓reduceIte, Bool.false_eq_true]
  · exact (le_total a₁ a₂).imp (fun h _ ht ↦ by linarith) (fun h _ ht ↦ by linarith) |>.symm
  · exact (lt_or_ge a₂ a₁).imp (fun h _ ht ↦ by linarith) (fun h _ ht ↦ by linarith)
  · exact (lt_or_ge a₁ a₂).imp (fun h _ ht ↦ by linarith) (fun h _ ht ↦ by linarith) |>.symm
  · exact (le_total a₁ a₂).imp (fun h _ ht ↦ by linarith) (fun h _ ht ↦ by linarith) |>.symm
private lemma exists_dom_lower_list {α : Type*} (g : α → ℝ × Bool) :
    ∀ {l : List α}, l ≠ [] → ∃ x₀ ∈ l, ∀ x ∈ l, ∀ t, ratSatLower (g x₀) t → ratSatLower (g x) t
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun x hx _ ht ↦ List.mem_singleton.mp hx ▸ ht⟩
  | a :: b :: rest, _ => by
      rcases exists_dom_lower_list g (List.cons_ne_nil b rest) with ⟨x₀, hx₀, hdom⟩
      rcases ratSatLower_total (g a) (g x₀) with ha₀ | h₀a
      · exact ⟨a, List.mem_cons_self .., fun x hx t ht ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ht) (fun h ↦ hdom x h t (ha₀ t ht))⟩
      · exact ⟨x₀, List.mem_cons_of_mem a hx₀, fun x hx t ht ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ h₀a t ht) (fun h ↦ hdom x h t ht)⟩
private lemma exists_dom_upper_list {α : Type*} (g : α → ℝ × Bool) {l : List α} (hl : l ≠ []) :
    ∃ y₀ ∈ l, ∀ y ∈ l, ∀ t, ratSatUpper (g y₀) t → ratSatUpper (g y) t := by
  have hneg : ∀ (q : ℝ × Bool) (t : ℝ), ratSatUpper q t ↔ ratSatLower (-q.1, q.2) (-t) := by
    rintro ⟨a, false | true⟩ t <;> simp only [ratSatUpper, ratSatLower, ↓reduceIte,
      Bool.false_eq_true] <;> (constructor <;> intro h <;> linarith)
  rcases exists_dom_lower_list (fun y ↦ (-(g y).1, (g y).2)) hl with ⟨y₀, hy₀, hdom⟩
  exact ⟨y₀, hy₀, fun y hy t ht ↦ (hneg _ _).mpr (hdom y hy (-t) ((hneg _ _).mp ht))⟩
private lemma exists_ratSat_pair_iff (p q : ℝ × Bool) :
    (∃ t : ℝ, ratSatLower p t ∧ ratSatUpper q t) ↔ ratCompat p q := by
  rcases p with ⟨a, false | true⟩ <;> rcases q with ⟨b, false | true⟩ <;>
    simp only [ratSatLower, ratSatUpper, ratCompat, Bool.or_false, Bool.or_true, ↓reduceIte,
      Bool.false_eq_true]
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ le_trans h1 h2, fun h ↦ ⟨a, le_rfl, h⟩⟩
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ lt_of_le_of_lt h1 h2, fun h ↦ ⟨(a + b) / 2, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ lt_of_lt_of_le h1 h2, fun h ↦ ⟨(a + b) / 2, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ lt_trans h1 h2, fun h ↦ ⟨(a + b) / 2, by linarith, by linarith⟩⟩
private lemma exists_ratSat_nonempty_iff {α β : Type*} {L : List α} {U : List β}
    (hL : L ≠ []) (hU : U ≠ []) (gL : α → ℝ × Bool) (gU : β → ℝ × Bool) :
    (∃ t : ℝ, (∀ x ∈ L, ratSatLower (gL x) t) ∧ (∀ y ∈ U, ratSatUpper (gU y) t)) ↔
      ∀ x ∈ L, ∀ y ∈ U, ratCompat (gL x) (gU y) := by
  refine ⟨fun ⟨t, hL', hU'⟩ x hx y hy ↦ (exists_ratSat_pair_iff _ _).mp ⟨t, hL' x hx, hU' y hy⟩,
    fun hcompat ↦ ?_⟩
  rcases exists_dom_lower_list gL hL with ⟨x₀, hx₀, hdomL⟩
  rcases exists_dom_upper_list gU hU with ⟨y₀, hy₀, hdomU⟩
  rcases (exists_ratSat_pair_iff _ _).mpr (hcompat x₀ hx₀ y₀ hy₀) with ⟨t, htL, htU⟩
  exact ⟨t, fun x hx ↦ hdomL x hx t htL, fun y hy ↦ hdomU y hy t htU⟩

private def ratLitBound {m : ℕ} (rl : RatLit (m + 1)) : (Fin m → ℚ) × ℚ :=
  let c := rl.a (Fin.last m); ((-c⁻¹) • Fin.init rl.a, rl.b / c)
private def ratBoundVal {m : ℕ} (rl : RatLit (m + 1)) (f : Fin m → ℝ) : ℝ × Bool :=
  (evalRatLinear (ratLitBound rl).1 f + ((ratLitBound rl).2 : ℝ), rl.strict)
private def elimRatBoxLast {m : ℕ} (rc : List (RatLit (m + 1))) : List (RatLit m) :=
  let lb : RatLit (m + 1) := ⟨fun j ↦ if j = Fin.last m then -1 else 0, 0, false⟩
  let ub : RatLit (m + 1) := ⟨fun j ↦ if j = Fin.last m then 1 else 0, 1, true⟩
  let rc' := lb :: ub :: rc
  let c₀ := rc'.filter (fun q ↦ decide (q.a (Fin.last m) = 0))
  let cPos := rc'.filter (fun q ↦ decide (0 < q.a (Fin.last m)))
  let cNeg := rc'.filter (fun q ↦ decide (q.a (Fin.last m) < 0))
  (c₀.map fun q ↦ ⟨Fin.init q.a, q.b, q.strict⟩) ++
    (cNeg.flatMap fun p ↦ cPos.map fun q ↦
      let bL := ratLitBound p; let bU := ratLitBound q
      ⟨bL.1 - bU.1, bU.2 - bL.2, p.strict || q.strict⟩)

private lemma elimRatBoxLast_iff {m : ℕ} (rc : List (RatLit (m + 1))) (f : Fin m → ℝ) :
    (∃ t : ℝ, (0 ≤ t ∧ t < 1) ∧ ∀ rl ∈ rc, rl.holds (Fin.snoc f t)) ↔
      ∀ rl ∈ elimRatBoxLast rc, rl.holds f := by
  let lb : RatLit (m + 1) := ⟨fun j ↦ if j = Fin.last m then -1 else 0, 0, false⟩
  let ub : RatLit (m + 1) := ⟨fun j ↦ if j = Fin.last m then 1 else 0, 1, true⟩
  let rc' := lb :: ub :: rc
  have hsingle : ∀ (t : ℝ) (c b : ℚ) (s : Bool),
      (⟨fun j : Fin (m + 1) ↦ if j = Fin.last m then c else 0, b, s⟩ :
        RatLit (m + 1)).holds (Fin.snoc f t) ↔
      (if s then (c : ℝ) * t < (b : ℝ) else (c : ℝ) * t ≤ (b : ℝ)) := fun t c b s ↦ by
    have hEq : (fun j : Fin (m + 1) ↦ if j = Fin.last m then c else 0) =
        Pi.single (Fin.last m) c := by ext j; by_cases hj : j = Fin.last m <;> simp [hj]
    simp [RatLit.holds, hEq, evalRatLinear_single]
  rw [exists_congr (fun t ↦ by simp [rc', lb, ub, hsingle, and_assoc] :
    ∀ t : ℝ, ((0 ≤ t ∧ t < 1) ∧ ∀ rl ∈ rc, rl.holds (Fin.snoc f t)) ↔
      ∀ rl ∈ rc', rl.holds (Fin.snoc f t))]
  have hsnoc : ∀ (rl : RatLit (m + 1)) (t : ℝ), rl.holds (Fin.snoc f t) ↔
      (rl.a (Fin.last m) = 0 → (⟨Fin.init rl.a, rl.b, rl.strict⟩ : RatLit m).holds f) ∧
      (0 < rl.a (Fin.last m) → ratSatUpper (ratBoundVal rl f) t) ∧
      (rl.a (Fin.last m) < 0 → ratSatLower (ratBoundVal rl f) t) := by
    intro rl t; dsimp [RatLit.holds, ratBoundVal]; rw [evalRatLinear_snoc]
    have hmul : rl.a (Fin.last m) ≠ 0 → (rl.a (Fin.last m) : ℝ) *
        (evalRatLinear (ratLitBound rl).1 f + ((ratLitBound rl).2 : ℝ)) =
        (rl.b : ℝ) - evalRatLinear (Fin.init rl.a) f := fun hc ↦ by
      have hcr : (rl.a (Fin.last m) : ℝ) ≠ 0 := by exact_mod_cast hc
      simp only [ratLitBound, evalRatLinear_smul, Rat.cast_neg, Rat.cast_inv, Rat.cast_div]
      field_simp [hcr]; ring
    set c := rl.a (Fin.last m); rcases lt_trichotomy c 0 with hneg | hzero | hpos
    · have hc0 := ne_of_lt hneg; have hmul' := hmul hc0
      have hncr : (0 : ℝ) < -(c : ℝ) := neg_pos.mpr (by exact_mod_cast hneg)
      simp only [hc0, IsEmpty.forall_iff, not_lt_of_gt hneg, hneg, forall_true_left, true_and,
        ratSatLower]
      cases rl.strict <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact Iff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          (mul_le_mul_iff_of_pos_left hncr)
      · exact Iff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          (mul_lt_mul_iff_of_pos_left hncr)
    · simp [hzero]
    · have hc0 := ne_of_gt hpos; have hmul' := hmul hc0
      have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hpos
      simp only [hc0, IsEmpty.forall_iff, hpos, forall_true_left, not_lt_of_gt hpos, and_true,
        true_and, ratSatUpper]
      cases rl.strict <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact Iff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          (mul_le_mul_iff_of_pos_left hcr)
      · exact Iff.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          (mul_lt_mul_iff_of_pos_left hcr)
  let c₀ := rc'.filter (fun q ↦ decide (q.a (Fin.last m) = 0))
  let cPos := rc'.filter (fun q ↦ decide (0 < q.a (Fin.last m)))
  let cNeg := rc'.filter (fun q ↦ decide (q.a (Fin.last m) < 0))
  have hcNeg_ne : cNeg ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_cons_self .., by simp [lb]⟩)
  have hcPos_ne : cPos ≠ [] := List.ne_nil_of_mem
    (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [ub]⟩)
  have hsplit : ∀ t : ℝ, (∀ rl ∈ rc', rl.holds (Fin.snoc f t)) ↔
      (∀ q ∈ c₀, (⟨Fin.init q.a, q.b, q.strict⟩ : RatLit m).holds f) ∧
      (∀ p ∈ cNeg, ratSatLower (ratBoundVal p f) t) ∧
      (∀ q ∈ cPos, ratSatUpper (ratBoundVal q f) t) := fun t ↦ by
    simp only [c₀, cNeg, cPos, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨fun q ⟨hq, h0⟩ ↦ ((hsnoc q t).mp (h q hq)).1 h0,
        fun p ⟨hp, hn⟩ ↦ ((hsnoc p t).mp (h p hp)).2.2 hn,
        fun q ⟨hq, hp⟩ ↦ ((hsnoc q t).mp (h q hq)).2.1 hp⟩,
      fun ⟨h0, hn, hp⟩ q hq ↦ (hsnoc q t).mpr
        ⟨fun hq0 ↦ h0 q ⟨hq, hq0⟩, fun hqp ↦ hp q ⟨hq, hqp⟩, fun hqn ↦ hn q ⟨hq, hqn⟩⟩⟩
  rw [exists_congr hsplit, exists_and_left, exists_ratSat_nonempty_iff hcNeg_ne hcPos_ne]
  have hpair : ∀ (p q : RatLit (m + 1)), ratCompat (ratBoundVal p f) (ratBoundVal q f) ↔
      (⟨(ratLitBound p).1 - (ratLitBound q).1,
        (ratLitBound q).2 - (ratLitBound p).2, p.strict || q.strict⟩ : RatLit m).holds f := by
    intro p q; dsimp [ratCompat, ratBoundVal, RatLit.holds]
    cases p.strict || q.strict <;> simp only [↓reduceIte, Bool.false_eq_true,
      evalRatLinear_sub, Rat.cast_sub] <;> (constructor <;> intro h <;> linarith)
  simp only [elimRatBoxLast, hpair, List.mem_append, List.mem_map, List.mem_flatMap]
  exact ⟨fun ⟨h0, hpq⟩ rl hrl ↦ hrl.elim (fun ⟨q, hq, hEq⟩ ↦ hEq ▸ h0 q hq)
      (fun ⟨p, hp, q, hq, hEq⟩ ↦ hEq ▸ hpq p hp q hq),
    fun hall ↦ ⟨fun q hq ↦ hall _ (Or.inl ⟨q, hq, rfl⟩),
      fun p hp q hq ↦ hall _ (Or.inr ⟨p, hp, q, hq, rfl⟩)⟩⟩

/-! ### Mixed DNF Compiler for `largeLang` and Computable Sentence Decider -/

private structure MixedClause (m : ℕ) where
  intLits : List (IntLit m)
  ratLits : List (RatLit m)
private def MixedClause.holds {m : ℕ} (mc : MixedClause m) (z : Fin m → ℤ) (f : Fin m → ℝ) :
    Prop := (∀ il ∈ mc.intLits, il.holds z) ∧ (∀ rl ∈ mc.ratLits, rl.holds f)
private def holdsDNF {m : ℕ} (dnf : List (MixedClause m)) (z : Fin m → ℤ) (f : Fin m → ℝ) :
    Prop := ∃ mc ∈ dnf, mc.holds z f
private def orDNF {m : ℕ} (d₁ d₂ : List (MixedClause m)) : List (MixedClause m) := d₁ ++ d₂
private lemma holdsDNF_orDNF {m : ℕ} (d₁ d₂ : List (MixedClause m)) (z : Fin m → ℤ)
    (f : Fin m → ℝ) : holdsDNF (orDNF d₁ d₂) z f ↔ holdsDNF d₁ z f ∨ holdsDNF d₂ z f := by
  simp [holdsDNF, orDNF, or_and_right, exists_or]
private def andDNF {m : ℕ} (d₁ d₂ : List (MixedClause m)) : List (MixedClause m) :=
  d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ ⟨c₁.intLits ++ c₂.intLits, c₁.ratLits ++ c₂.ratLits⟩

private lemma holdsDNF_andDNF {m : ℕ} (d₁ d₂ : List (MixedClause m)) (z : Fin m → ℤ)
    (f : Fin m → ℝ) : holdsDNF (andDNF d₁ d₂) z f ↔ holdsDNF d₁ z f ∧ holdsDNF d₂ z f := by
  simp only [holdsDNF, andDNF, List.mem_flatMap, List.mem_map, MixedClause.holds]
  exact ⟨fun ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hi, hr⟩ ↦
      ⟨⟨c₁, hc₁, fun x hx ↦ hi x (List.mem_append_left _ hx),
        fun x hx ↦ hr x (List.mem_append_left _ hx)⟩,
       ⟨c₂, hc₂, fun x hx ↦ hi x (List.mem_append_right _ hx),
        fun x hx ↦ hr x (List.mem_append_right _ hx)⟩⟩,
    fun ⟨⟨c₁, hc₁, hi₁, hr₁⟩, ⟨c₂, hc₂, hi₂, hr₂⟩⟩ ↦ ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
      fun x hx ↦ (List.mem_append.mp hx).elim (hi₁ x) (hi₂ x),
      fun x hx ↦ (List.mem_append.mp hx).elim (hr₁ x) (hr₂ x)⟩⟩

private def negMixedClause {m : ℕ} (mc : MixedClause m) : List (MixedClause m) :=
  (mc.intLits.flatMap fun il ↦ (negIntLit il).map fun il' ↦ ⟨[il'], []⟩) ++
    (mc.ratLits.map fun rl ↦ ⟨[], [negRatLit rl]⟩)
private lemma holdsDNF_negMixedClause {m : ℕ} (mc : MixedClause m) (z : Fin m → ℤ)
    (f : Fin m → ℝ) : holdsDNF (negMixedClause mc) z f ↔ ¬ mc.holds z f := by
  simp only [holdsDNF, negMixedClause, List.mem_append, List.mem_flatMap, List.mem_map]
  rw [MixedClause.holds, not_and_or]; refine ⟨?_, ?_⟩
  · rintro ⟨_, (⟨il, hil, il', hil', rfl⟩ | ⟨rl, hrl, rfl⟩), hc⟩
    · exact Or.inl fun h ↦ (exists_negIntLit_iff il z).mp
        ⟨il', hil', hc.1 il' (List.mem_singleton_self _)⟩ (h il hil)
    · exact Or.inr fun h ↦ (negRatLit_holds_iff rl f).mp
        (hc.2 _ (List.mem_singleton_self _)) (h rl hrl)
  · rintro (hni | hnr)
    · push Not at hni; rcases hni with ⟨il, hil, hnh⟩
      rcases (exists_negIntLit_iff il z).mpr hnh with ⟨il', hil', hh⟩
      exact ⟨⟨[il'], []⟩, Or.inl ⟨il, hil, il', hil', rfl⟩, by simpa using hh, by simp⟩
    · push Not at hnr; rcases hnr with ⟨rl, hrl, hnh⟩
      exact ⟨⟨[], [negRatLit rl]⟩, Or.inr ⟨rl, hrl, rfl⟩, by simp,
        by simpa using (negRatLit_holds_iff rl f).mpr hnh⟩
private def negDNF {m : ℕ} : List (MixedClause m) → List (MixedClause m)
  | [] => [⟨[], []⟩] | mc :: rest => andDNF (negMixedClause mc) (negDNF rest)
private lemma holdsDNF_negDNF {m : ℕ} (dnf : List (MixedClause m)) (z : Fin m → ℤ)
    (f : Fin m → ℝ) : holdsDNF (negDNF dnf) z f ↔ ¬ holdsDNF dnf z f := by
  induction dnf with
  | nil => simp [negDNF, holdsDNF, MixedClause.holds]
  | cons mc rest ih =>
    rw [negDNF, holdsDNF_andDNF, holdsDNF_negMixedClause, ih]; simp [holdsDNF, not_or]
private def elimLastDNF {m : ℕ} (dnf : List (MixedClause (m + 1))) : List (MixedClause m) :=
  dnf.flatMap fun mc ↦ (elimIntClauseLast mc.intLits).map fun ic' ↦
    ⟨ic', elimRatBoxLast mc.ratLits⟩
private lemma holdsDNF_elimLastDNF {m : ℕ} (dnf : List (MixedClause (m + 1))) (z : Fin m → ℤ)
    (f : Fin m → ℝ) : holdsDNF (elimLastDNF dnf) z f ↔
      ∃ t : ℝ, holdsDNF dnf (Fin.snoc z ⌊t⌋) (Fin.snoc f (Int.fract t)) := by
  simp only [holdsDNF, elimLastDNF, List.mem_flatMap, List.mem_map, MixedClause.holds]
  refine ⟨fun ⟨_, ⟨mc, hmc, ic', hic', rfl⟩, hi, hr⟩ ↦ ?_, fun ⟨t, mc, hmc, hz, hf⟩ ↦ ?_⟩
  · rcases (elimIntClauseLast_iff mc.intLits z).mpr ⟨ic', hic', hi⟩ with ⟨z_last, hz_last⟩
    rcases (elimRatBoxLast_iff mc.ratLits f).mpr hr with ⟨f_last, ⟨hf0, hf1⟩, hf_last⟩
    let t : ℝ := (z_last : ℝ) + f_last
    have hfl : ⌊t⌋ = z_last := Int.floor_eq_iff.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hfr : Int.fract t = f_last := by
      have := Int.floor_add_fract t; rw [hfl] at this; dsimp [t] at this; linarith
    exact ⟨t, mc, hmc, hfl ▸ hz_last, hfr ▸ hf_last⟩
  · rcases (elimIntClauseLast_iff mc.intLits z).mp ⟨⌊t⌋, hz⟩ with ⟨ic', hic', hi⟩
    exact ⟨_, ⟨mc, hmc, ic', hic', rfl⟩, hi, (elimRatBoxLast_iff mc.ratLits f).mp
      ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hf⟩⟩
private def compileTerm {m : ℕ} : largeLang.Term (Fin m) → (Fin m → ℤ) × ℤ
  | .var i => (fun j ↦ if j = i then 1 else 0, 0) | .func .one _ => (0, 1)
  | .func .add ts =>
      let p₀ := compileTerm (ts 0); let p₁ := compileTerm (ts 1); (p₀.1 + p₁.1, p₀.2 + p₁.2)
private lemma realize_compileTerm {m : ℕ} (t : largeLang.Term (Fin m)) (x : Fin m → ℝ) :
    t.realize x = evalIntLinear (compileTerm t).1 x + ((compileTerm t).2 : ℝ) := by
  induction t with
  | var i =>
    have hEq : (fun j : Fin m ↦ if j = i then (1 : ℚ) else 0) = Pi.single i 1 := by
      ext j; by_cases h : j = i <;> simp [h]
    simp [compileTerm, Term.realize_var, evalIntLinear_eq_evalRatLinear, apply_ite, hEq,
      evalRatLinear_single]
  | func f ts ih =>
    cases f with
    | one => simp [compileTerm, Term.realize, evalRatLinear_def]
    | add =>
      change (ts 0).realize x + (ts 1).realize x = _; rw [ih 0, ih 1]
      simp only [compileTerm, evalIntLinear_def, Pi.add_apply, Int.cast_add, add_mul,
        Finset.sum_add_distrib]; ring
private def intRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi + 1 - lo).toNat).map fun (k : ℕ) ↦ lo + Int.ofNat k
private lemma mem_intRange_iff {lo hi r : ℤ} : r ∈ intRange lo hi ↔ lo ≤ r ∧ r ≤ hi := by
  simp only [intRange, List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
  exact ⟨fun ⟨k, hk, h⟩ ↦ by omega, fun ⟨hlo, hhi⟩ ↦ ⟨(r - lo).toNat, by omega, by omega⟩⟩
private def l1Bound {m : ℕ} (a : Fin m → ℤ) : ℕ := ∑ i, (a i).natAbs
private lemma evalIntLinear_mem_Icc_l1Bound {m : ℕ} (a : Fin m → ℤ) {f : Fin m → ℝ}
    (hf : f ∈ unitHalfOpenCube m) :
    -((l1Bound a : ℕ) : ℝ) ≤ evalIntLinear a f ∧ evalIntLinear a f ≤ ((l1Bound a : ℕ) : ℝ) := by
  rw [l1Bound, Nat.cast_sum, evalIntLinear_def, ← Finset.sum_neg_distrib]
  have hterm : ∀ i : Fin m,
      -((a i).natAbs : ℝ) ≤ (a i : ℝ) * f i ∧ (a i : ℝ) * f i ≤ ((a i).natAbs : ℝ) := fun i ↦ by
    rcases hf i with ⟨hf0, hf1⟩; rw [← abs_le, abs_mul, ← Int.cast_natCast, Int.natCast_natAbs]
    rw [Int.cast_abs, abs_of_nonneg hf0]
    exact mul_le_of_le_one_right (abs_nonneg _) (le_of_lt hf1)
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hterm i).1, Finset.sum_le_sum fun i _ ↦ (hterm i).2⟩
private lemma evalIntLinear_intCastVec_add {m : ℕ} (a : Fin m → ℤ) (z : Fin m → ℤ)
    (f : Fin m → ℝ) :
    evalIntLinear a (intCastVec z + f) = (evalZ a z : ℝ) + evalIntLinear a f := by
  simp only [evalIntLinear_def, evalZ, Pi.add_apply, intCastVec_apply, mul_add,
    Finset.sum_add_distrib]; push_cast; rfl
private lemma evalIntLinear_sub_left {m : ℕ} (a b : Fin m → ℤ) (x : Fin m → ℝ) :
    evalIntLinear (a - b) x = evalIntLinear a x - evalIntLinear b x := by
  rw [evalIntLinear_def, evalIntLinear_def, evalIntLinear_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
private def compileLt {m : ℕ} (a : Fin m → ℤ) (b : ℤ) : List (MixedClause m) :=
  let M : ℤ := (l1Bound a : ℤ); let aℚ : Fin m → ℚ := fun i ↦ (a i : ℚ)
  (intRange (-M) M).map fun (r : ℤ) ↦
    { intLits := [.lt a (b + r)], ratLits := [⟨-aℚ, -(r : ℚ), false⟩, ⟨aℚ, (r : ℚ) + 1, true⟩] }
private lemma holdsDNF_compileLt {m : ℕ} (a : Fin m → ℤ) (b : ℤ) (z : Fin m → ℤ)
    {f : Fin m → ℝ} (hf : f ∈ unitHalfOpenCube m) :
    holdsDNF (compileLt a b) z f ↔ evalIntLinear a (intCastVec z + f) + (b : ℝ) < 0 := by
  rw [evalIntLinear_intCastVec_add, evalIntLinear_eq_evalRatLinear]
  set F : ℝ := evalRatLinear (fun i ↦ (a i : ℚ)) f
  simp only [holdsDNF, compileLt, List.mem_map, mem_intRange_iff, exists_exists_and_eq_and,
    MixedClause.holds, List.forall_mem_singleton, List.forall_mem_cons, IntLit.holds,
    RatLit.holds, Bool.false_eq_true, ↓reduceIte, evalRatLinear_neg, Rat.cast_neg,
    Rat.cast_intCast, Rat.cast_add, Rat.cast_one]
  refine ⟨fun ⟨r, _, hz, _, hfr_hi⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have : (evalZ a z : ℝ) + (b : ℝ) + (r : ℝ) ≤ -1 := by
      exact_mod_cast (show evalZ a z + b + r ≤ -1 by omega)
    linarith
  · rcases evalIntLinear_mem_Icc_l1Bound a hf with ⟨hlo, hhi⟩
    rw [evalIntLinear_eq_evalRatLinear] at hlo hhi
    let r : ℤ := ⌊F⌋; have hr_lo : (r : ℝ) ≤ F := Int.floor_le F
    have hr_hi : F < (r : ℝ) + 1 := Int.lt_floor_add_one F
    have hr_ge : -((l1Bound a : ℕ) : ℤ) < r + 1 := by
      exact_mod_cast (show (-((l1Bound a : ℕ) : ℤ) : ℝ) < (r : ℝ) + 1 by push_cast; linarith)
    have hr_le : r ≤ ((l1Bound a : ℕ) : ℤ) := by
      exact_mod_cast (show (r : ℝ) ≤ (((l1Bound a : ℕ) : ℤ) : ℝ) by push_cast; linarith)
    have hzr : evalZ a z + (b + r) < 0 := by
      by_contra hge; have : (0 : ℝ) ≤ (evalZ a z : ℝ) + (b : ℝ) + (r : ℝ) := by
        exact_mod_cast (show (0 : ℤ) ≤ evalZ a z + b + r by omega)
      linarith
    exact ⟨r, ⟨by omega, hr_le⟩, hzr, by linarith, hr_hi⟩
private def compileIsInt {m : ℕ} (a : Fin m → ℤ) : List (MixedClause m) :=
  let M : ℤ := (l1Bound a : ℤ); let aℚ : Fin m → ℚ := fun i ↦ (a i : ℚ)
  (intRange (-M) M).map fun (r : ℤ) ↦
    { intLits := [], ratLits := [⟨aℚ, (r : ℚ), false⟩, ⟨-aℚ, -(r : ℚ), false⟩] }
private lemma holdsDNF_compileIsInt {m : ℕ} (a : Fin m → ℤ) (b : ℤ) (z : Fin m → ℤ)
    {f : Fin m → ℝ} (hf : f ∈ unitHalfOpenCube m) : holdsDNF (compileIsInt a) z f ↔
      ∃ k : ℤ, evalIntLinear a (intCastVec z + f) + (b : ℝ) = (k : ℝ) := by
  rw [evalIntLinear_intCastVec_add, evalIntLinear_eq_evalRatLinear]
  set F : ℝ := evalRatLinear (fun i ↦ (a i : ℚ)) f
  simp only [holdsDNF, compileIsInt, List.mem_map, mem_intRange_iff, exists_exists_and_eq_and,
    MixedClause.holds, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
    List.forall_mem_cons, and_true, RatLit.holds, Bool.false_eq_true, ↓reduceIte,
    evalRatLinear_neg, Rat.cast_neg, Rat.cast_intCast]
  refine ⟨fun ⟨r, _, hle1, hle2⟩ ↦ ⟨evalZ a z + r + b, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [show F = (r : ℝ) by linarith]; push_cast; ring
  · let r : ℤ := k - evalZ a z - b
    have hFeq : F = (r : ℝ) := by dsimp [r]; push_cast; linarith
    rcases evalIntLinear_mem_Icc_l1Bound a hf with ⟨hlo, hhi⟩
    rw [evalIntLinear_eq_evalRatLinear] at hlo hhi
    change -((l1Bound a : ℕ) : ℝ) ≤ F at hlo; change F ≤ ((l1Bound a : ℕ) : ℝ) at hhi
    rw [hFeq] at hlo hhi
    exact ⟨r, ⟨by exact_mod_cast (by simpa using hlo : (-((l1Bound a : ℕ) : ℤ) : ℝ) ≤ r),
      by exact_mod_cast (by simpa using hhi : (r : ℝ) ≤ ((l1Bound a : ℕ) : ℤ))⟩,
      by linarith, by linarith⟩
private def compileRelAtom {α : Type*} {k m l : ℕ} (ρ : α ⊕ Fin k → Fin m) (R : LargeLangRel l)
    (ts : Fin l → largeLang.Term (α ⊕ Fin k)) : List (MixedClause m) :=
  @LargeLangRel.casesOn
    (fun l _ ↦ (Fin l → largeLang.Term (α ⊕ Fin k)) → List (MixedClause m)) l R
    (fun ts ↦ let p₁ := compileTerm ((ts 0).relabel ρ); let p₂ := compileTerm ((ts 1).relabel ρ)
      compileLt (p₁.1 - p₂.1) (p₁.2 - p₂.2))
    (fun ts ↦ compileIsInt (compileTerm ((ts 0).relabel ρ)).1) ts
private def extendEnv {α : Type*} {k m : ℕ} (ρ : α ⊕ Fin k → Fin m) :
    α ⊕ Fin (k + 1) → Fin (m + 1) :=
  Sum.elim (fun a ↦ (ρ (.inl a)).castSucc)
    (Fin.lastCases (Fin.last m) (fun j ↦ (ρ (.inr j)).castSucc))
private def compileBoundedFormulaAux {α : Type*} :
    ∀ {k m : ℕ}, (α ⊕ Fin k → Fin m) → largeLang.BoundedFormula α k → List (MixedClause m)
  | _, _, _, .falsum => []
  | _, _, ρ, .equal t₁ t₂ =>
      let p₁ := compileTerm (t₁.relabel ρ); let p₂ := compileTerm (t₂.relabel ρ)
      andDNF (negDNF (compileLt (p₁.1 - p₂.1) (p₁.2 - p₂.2)))
        (negDNF (compileLt (p₂.1 - p₁.1) (p₂.2 - p₁.2)))
  | _, _, ρ, .rel R ts => compileRelAtom ρ R ts
  | _, _, ρ, .imp f₁ f₂ =>
      orDNF (negDNF (compileBoundedFormulaAux ρ f₁)) (compileBoundedFormulaAux ρ f₂)
  | _, _, ρ, .all f => negDNF (elimLastDNF (negDNF (compileBoundedFormulaAux (extendEnv ρ) f)))
private lemma realize_term_relabel_env {α : Type*} {k m : ℕ} (ρ : α ⊕ Fin k → Fin m)
    (t : largeLang.Term (α ⊕ Fin k)) (x : Fin m → ℝ) :
    t.realize (Sum.elim (fun a ↦ x (ρ (.inl a))) (fun j ↦ x (ρ (.inr j)))) =
      (t.relabel ρ).realize x := by
  rw [Term.realize_relabel]
  exact congr (congr rfl (funext fun u ↦ by rcases u with a | j <;> rfl)) rfl
private lemma holdsDNF_compileBoundedFormulaAux {α : Type*} {k m : ℕ}
    (ρ : α ⊕ Fin k → Fin m) (φ : largeLang.BoundedFormula α k) (z : Fin m → ℤ)
    {f : Fin m → ℝ} (hf : f ∈ unitHalfOpenCube m) :
    holdsDNF (compileBoundedFormulaAux ρ φ) z f ↔
      φ.Realize (fun a ↦ (intCastVec z + f) (ρ (.inl a)))
        (fun j ↦ (intCastVec z + f) (ρ (.inr j))) := by
  induction φ generalizing m z with
  | falsum => simp [compileBoundedFormulaAux, holdsDNF, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [compileBoundedFormulaAux, holdsDNF_andDNF, holdsDNF_negDNF,
      holdsDNF_compileLt _ _ z hf, BoundedFormula.Realize, realize_term_relabel_env,
      realize_compileTerm]
    rw [evalIntLinear_sub_left, evalIntLinear_sub_left]; push_cast
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  | rel R ts =>
    cases R with
    | lt =>
      simp only [compileBoundedFormulaAux, compileRelAtom, holdsDNF_compileLt _ _ z hf,
        BoundedFormula.Realize, largeLang_relMap_lt, realize_term_relabel_env, realize_compileTerm]
      rw [evalIntLinear_sub_left]; push_cast; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    | isInt =>
      simpa only [compileBoundedFormulaAux, compileRelAtom, BoundedFormula.Realize,
        largeLang_relMap_isInt, realize_term_relabel_env, realize_compileTerm] using
        holdsDNF_compileIsInt _ _ z hf
  | imp f₁ f₂ ih₁ ih₂ =>
    simp only [compileBoundedFormulaAux, holdsDNF_orDNF, holdsDNF_negDNF, ih₁ ρ z hf,
      ih₂ ρ z hf, BoundedFormula.Realize, imp_iff_not_or]
  | all f₀ ih =>
    simp only [compileBoundedFormulaAux, holdsDNF_negDNF, holdsDNF_elimLastDNF,
      BoundedFormula.Realize, not_exists, Classical.not_not]
    refine forall_congr' fun t ↦ ?_
    have hf_snoc : Fin.snoc f (Int.fract t) ∈ unitHalfOpenCube (_ + 1) :=
      fun j ↦ Fin.lastCases (by simp [Int.fract_nonneg, Int.fract_lt_one]) (by simp [hf _]) j
    rw [ih (extendEnv ρ) (Fin.snoc z ⌊t⌋) hf_snoc]
    have hx_snoc : intCastVec (Fin.snoc z ⌊t⌋) + Fin.snoc f (Int.fract t) =
        Fin.snoc (intCastVec z + f) t := by
      ext j; exact Fin.lastCases (by simp [Int.floor_add_fract]) (fun _ ↦ by simp) j
    rw [hx_snoc]; refine iff_of_eq (congr (congr rfl (by ext a; simp [extendEnv])) ?_)
    ext j; exact Fin.lastCases (by simp [extendEnv]) (fun _ ↦ by simp [extendEnv]) j
private def evalIntLit0 : IntLit 0 → Bool
  | .lt _ b => decide (b < 0) | .dvdSucc d _ b => decide (((d + 1 : ℕ) : ℤ) ∣ b)
private def evalRatLit0 (rl : RatLit 0) : Bool :=
  if rl.strict then decide ((0 : ℚ) < rl.b) else decide ((0 : ℚ) ≤ rl.b)
private def evalDNF0 (dnf : List (MixedClause 0)) : Bool :=
  dnf.any fun mc ↦ mc.intLits.all evalIntLit0 && mc.ratLits.all evalRatLit0
private lemma evalDNF0_eq_true_iff (dnf : List (MixedClause 0)) :
    evalDNF0 dnf = true ↔ holdsDNF dnf 0 0 := by
  have hi0 : ∀ il : IntLit 0, evalIntLit0 il = true ↔ il.holds 0 :=
    fun | .lt _ _ | .dvdSucc _ _ _ => by simp [evalIntLit0, IntLit.holds, evalZ]
  have hr0 : ∀ rl : RatLit 0, evalRatLit0 rl = true ↔ rl.holds 0 :=
    fun | ⟨_, _, false⟩ | ⟨_, _, true⟩ => by simp [evalRatLit0, RatLit.holds, evalRatLinear_def]
  simp [evalDNF0, holdsDNF, MixedClause.holds, hi0, hr0]

/-- Computable Boolean decision procedure for sentences of $\langle \mathbb{R}, +, <, \mathbb{Z}
\rangle$ (`largeLang`), via mixed real-integer quantifier elimination. -/
def decideLargeSentence (Γ : largeLang.Sentence) : Bool :=
  evalDNF0 (compileBoundedFormulaAux (Sum.elim Empty.elim Fin.elim0) Γ)

/-- Soundness and completeness of `decideLargeSentence`: `decideLargeSentence Γ = true` if and only
if $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle \models \Gamma$. -/
theorem decideLargeSentence_eq_true_iff (Γ : largeLang.Sentence) :
    decideLargeSentence Γ = true ↔ (ℝ ⊨ Γ) := by
  rw [decideLargeSentence, evalDNF0_eq_true_iff]
  have hf0 : (0 : Fin 0 → ℝ) ∈ unitHalfOpenCube 0 := fun i ↦ Fin.elim0 i
  rw [holdsDNF_compileBoundedFormulaAux (Sum.elim Empty.elim Fin.elim0) Γ 0 hf0,
    Sentence.Realize, Formula.Realize]
  exact iff_of_eq (congr (congr rfl (Subsingleton.elim _ _)) (Subsingleton.elim _ _))

/-- Computable `Decidable` instance for satisfaction of `largeLang` sentences in $\mathbb{R}$. -/
def decidableRealizeLargeSentence (Γ : largeLang.Sentence) : Decidable (ℝ ⊨ Γ) :=
  decidable_of_iff (decideLargeSentence Γ = true) (decideLargeSentence_eq_true_iff Γ)

/-! ### Raw Integer-Fractional Union Decomposition -/

/-- Every $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $X \subseteq
\mathbb{R}^n$ decomposes as a finite union $X = \bigcup_j (A_j + B_j)$ where each
$A_j \subseteq \mathbb{Z}^n$ is $\langle \mathbb{Z}, +, < \rangle$-definable and each
$B_j \subseteq [0, 1)^n$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
theorem IsLargeDefinable.exists_raw_int_frac_union {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) :
    ∃ (m : ℕ) (A : Fin m → Set (Fin n → ℤ)) (B : Fin m → Set (Fin n → ℝ)),
      (∀ j, IsIntOrderDefinable (A j)) ∧ (∀ j, B j ⊆ unitHalfOpenCube n) ∧
      (∀ j, IsSmallDefinable (B j)) ∧ X = ⋃ j, intRealSum (A j) (B j) := by
  rcases isLargeDefinable_iff.mp hX with ⟨φ, rfl⟩
  let dnf : List (MixedClause n) := compileBoundedFormulaAux (Sum.elim id Fin.elim0) φ
  let A (j : Fin dnf.length) : Set (Fin n → ℤ) := {z | ∀ il ∈ (dnf.get j).intLits, il.holds z}
  let B (j : Fin dnf.length) : Set (Fin n → ℝ) :=
    {f ∈ unitHalfOpenCube n | ∀ rl ∈ (dnf.get j).ratLits, rl.holds f}
  have hInt (j : Fin dnf.length) : IsIntOrderDefinable (A j) := by
    suffices A j = ⋂ k : Fin (dnf.get j).intLits.length,
        {z | ((dnf.get j).intLits.get k).holds z} by
      rw [this]; exact isIntOrderDefinable_iInter_of_finite fun _ ↦ isIntOrderDefinable_intLit _
    ext z; simp [A, List.mem_iff_get]
  have hRat (j : Fin dnf.length) : IsSmallDefinable (B j) := by
    suffices B j = unitHalfOpenCube n ∩
        ⋂ k : Fin (dnf.get j).ratLits.length, {f | ((dnf.get j).ratLits.get k).holds f} by
      rw [this]; exact (isSmallDefinable_unitHalfOpenCube n).inter
        (isSmallDefinable_iInter_of_finite fun _ ↦ isSmallDefinable_ratLit _)
    ext f; simp [B, List.mem_iff_get]
  refine ⟨dnf.length, A, B, hInt, fun _ _ hf ↦ hf.1, hRat, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_intRealSum_iff]
  have hfx : (fun i ↦ Int.fract (x i)) ∈ unitHalfOpenCube n :=
    fun i ↦ ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
  have hxd : intCastVec (fun i ↦ ⌊x i⌋) + (fun i ↦ Int.fract (x i)) = x := by
    ext i; simp [Int.floor_add_fract]
  rw [show φ.Realize x ↔ holdsDNF dnf (fun i ↦ ⌊x i⌋) (fun i ↦ Int.fract (x i)) from by
    rw [holdsDNF_compileBoundedFormulaAux (Sum.elim id Fin.elim0) φ (fun i ↦ ⌊x i⌋) hfx,
      Formula.Realize]
    exact iff_of_eq (congr (congr rfl (funext fun i ↦ (congr_fun hxd i).symm))
      (Subsingleton.elim _ _))]
  refine ⟨fun ⟨_, hmc, hi, hr⟩ ↦ ?_, fun ⟨j, _, hz, _, ⟨hfcube, hf⟩, hx_eq⟩ ↦ ?_⟩
  · rcases List.mem_iff_get.mp hmc with ⟨j, rfl⟩; exact ⟨j, _, hi, _, ⟨hfx, hr⟩, hxd.symm⟩
  · rcases eq_floor_and_fract_of_mem_unitHalfOpenCube hfcube hx_eq with ⟨rfl, rfl⟩
    exact ⟨dnf.get j, List.get_mem dnf j, hz, hf⟩

end Papers.arxiv_2002_04282
