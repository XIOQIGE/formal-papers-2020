module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ikram Ullah, Umar Hayat, Miguel D.
   Bustamante, "Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads",
   arXiv:2003.03394 (v1), https://arxiv.org/abs/2003.03394v1, DOI:
   https://doi.org/10.3390/e22040454. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2003_03394.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import PaperLib.AlgebraicGeometry.EllipticCurve.JZeroTorsion
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Mordell Elliptic Curves, Natural Lexicographic Ordering, and Bijective S-Box Construction

Arithmetic, point-counting, total-ordering, and S-box bijectivity theorems for Mordell curves
$E_p : y^2 \equiv x^3 + c \pmod{p}$ ($p \equiv 2 \pmod{3}$) from `arXiv:2003.03394v1`.

## Source correspondence

- Mordell curves and point counts (, ,
  `entropy-750414-english.tex:226-237`): `mordellCurve_isElliptic`, `mordellAffineYEquiv`,
  `card_affineMordellFinset`, `mordellCurve_pointCount`, `natCard_mordellCurve_point`.
- Lexicographic total ordering $\prec$ (`entropy-750414-english.tex:238-246`):
  `affineMordellLinearOrder`, `naturallyOrderedMordellPoints_pairwise_lexLt`.
- Half-interval S-box (, , `entropy-750414-english.tex:284-353`):
  `alg1Run`, `alg1SBoxBytes`, `mordellSBoxPerm`, `mordellSBoxPerm_1607_leading_entries`.
- Source discrepancies (`README.md#formalization-notes`): `card_affineMordellFinset_293_247`,
  `not_mem_alg1LiteralSBoxBytes_293`, `alg1LiteralSBoxBytes_counterexample_293`.
-/

public section
namespace Papers.arxiv_2003_03394

/-! ### Mordell Elliptic Curve Arithmetic and Affine vs. Projective Point Counts -/
/-- Affine equation characterization for $E_p : y^2 = x^3 + b x + c$ over $\mathrm{ZMod}\ p$. -/
@[simp] theorem ellipticCurveMod_equation_iff (p : ℕ) (b c x y : ZMod p) :
    (ellipticCurveMod p b c).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + b * x + c := by
  rw [ellipticCurveMod_def, WeierstrassCurve.shortCurve_equation_iff]
/-- Affine equation characterization for $E_p : y^2 = x^3 + c$ over $\mathrm{ZMod}\ p$. -/
@[simp] theorem mordellCurve_equation_iff (p : ℕ) (c x y : ZMod p) :
    (mordellCurve p c).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + c := by
  rw [mordellCurve_def, WeierstrassCurve.shortCurve_equation_iff]; simp
/-- Nonsingularity of $y^2 = x^3 + c$ for odd primes $p \equiv 2 \pmod{3}$ and $c \neq 0$. -/
theorem mordellCurve_isElliptic {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    {c : ZMod p} (hc : c ≠ 0) : (mordellCurve p c).IsElliptic := by
  have : 5 ≤ p := by have := hp.out.two_le; omega
  have : NeZero (2 : ZMod p) := ⟨fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega⟩
  have : NeZero (3 : ZMod p) := ⟨fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).mp h); omega⟩
  rw [mordellCurve_def]; exact WeierstrassCurve.shortCurve_zero_left_isElliptic hc
/-- Explicit $y$-coordinate bijection on affine points of $y^2 = x^3 + c$ when $p \equiv 2\ (3)$. -/
noncomputable def mordellAffineYEquiv (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p) :
    { xy : ZMod p × ZMod p // (mordellCurve p c).toAffine.Equation xy.1 xy.2 } ≃ ZMod p :=
  let e := Equiv.ofBijective (fun x : ZMod p ↦ x ^ 3) (WeierstrassCurve.cube_bijective_zmod hp3)
  { toFun := fun xy ↦ xy.1.2
    invFun := fun y ↦ ⟨(e.symm (y ^ 2 - c), y), by
      rw [mordellCurve_equation_iff, show (e.symm (y ^ 2 - c)) ^ 3 =
        e (e.symm (y ^ 2 - c)) from rfl, e.apply_symm_apply]; ring⟩
    left_inv := fun ⟨(x, y), hxy⟩ ↦ by
      apply Subtype.ext; simp only [Prod.mk.injEq, and_true]; apply e.injective
      rw [e.apply_symm_apply, show e x = x ^ 3 from rfl]; rw [mordellCurve_equation_iff] at hxy
      dsimp only at hxy; linear_combination hxy
    right_inv := fun _ ↦ rfl }
@[simp] lemma mordellAffineYEquiv_apply {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p)
    (xy : { xy : ZMod p × ZMod p // (mordellCurve p c).toAffine.Equation xy.1 xy.2 }) :
    mordellAffineYEquiv p hp3 c xy = xy.1.2 := by rfl
@[simp] lemma mordellAffineYEquiv_symm_snd {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p)
    (y : ZMod p) : ((mordellAffineYEquiv p hp3 c).symm y).1.2 = y := by rfl
lemma mordellAffineYEquiv_symm_fst_pow_three {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p)
    (y : ZMod p) : (((mordellAffineYEquiv p hp3 c).symm y).1.1) ^ 3 = y ^ 2 - c := by
  have h := ((mordellAffineYEquiv p hp3 c).symm y).2
  rw [mordellCurve_equation_iff, mordellAffineYEquiv_symm_snd] at h; linear_combination -h
/-- Affine point count $p$ for $y^2 = x^3 + c$ when $p$ is prime and $p \equiv 2 \pmod{3}$. -/
theorem card_affineMordellFinset {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p) :
    (affineCurveFinset p (mordellCurve p c)).card = p := by
  have e : { xy : ZMod p × ZMod p // xy ∈ affineCurveFinset p (mordellCurve p c) } ≃ ZMod p :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_affineCurveFinset_iff).trans (mordellAffineYEquiv p hp3 c)
  rw [← Fintype.card_coe, Fintype.card_congr e, ZMod.card]
/-- Disproof of the $p + 1$ affine point count for $y^2 = x^3 + c$ when $p \equiv 2 \pmod{3}$. -/
theorem card_affineMordellFinset_ne_succ {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p) :
    (affineCurveFinset p (mordellCurve p c)).card ≠ p + 1 := by
  rw [card_affineMordellFinset hp3 c]; omega
/-- Primality of $p = 293$. -/
theorem prime_293 : Nat.Prime 293 := by norm_num
/-- Scoped `Fact` instance for `Nat.Prime 293`. -/
scoped instance instFactPrime293 : Fact (Nat.Prime 293) := ⟨prime_293⟩
/-- Concrete affine point-count verification and $p + 1$ disproof on $E_{293} : y^2 = x^3 + 247$. -/
theorem card_affineMordellFinset_293_247 :
    (affineCurveFinset 293 (mordellCurve 293 247)).card = 293 ∧
      (affineCurveFinset 293 (mordellCurve 293 247)).card ≠ 293 + 1 := by
  exact ⟨card_affineMordellFinset (by norm_num) _, card_affineMordellFinset_ne_succ (by norm_num) _⟩
/-- Projective Weierstrass point count $p + 1$ of $y^2 = x^3 + c$ for prime $p \equiv 2\ (3)$. -/
theorem mordellCurve_pointCount {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p) :
    (mordellCurve p c).pointCount = p + 1 := by
  rw [WeierstrassCurve.pointCount_def, Nat.card_congr (mordellAffineYEquiv p hp3 c), Nat.card_zmod]
/-- Nonsingular projective point count $p + 1$ for odd prime $p \equiv 2\ (3)$ and $c \neq 0$. -/
theorem natCard_mordellCurve_point {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    {c : ZMod p} (hc : c ≠ 0) : Nat.card (mordellCurve p c).toAffine.Point = p + 1 := by
  rw [mordellCurve_def]; exact WeierstrassCurve.natCard_shortCurve_zero_left_zmod hp3 hp2 hc

/-! ### Natural Lexicographic Total Order on Affine Mordell Curve Points -/
/-- Irreflexivity of `mordellPointLexLt`. -/
theorem mordellPointLexLt_irrefl {p : ℕ} (P : ZMod p × ZMod p) : ¬ mordellPointLexLt P P := by
  rw [mordellPointLexLt_iff]; rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h
/-- Asymmetry of `mordellPointLexLt`. -/
theorem mordellPointLexLt_asymm {p : ℕ} {P Q : ZMod p × ZMod p} (h : mordellPointLexLt P Q) :
    ¬ mordellPointLexLt Q P := by
  rw [mordellPointLexLt_iff] at h ⊢; rintro (h1 | ⟨e, h1⟩) <;> rcases h with h2 | ⟨e', h2⟩ <;>
    [omega; (rw [e'] at h1; omega); (rw [e] at h2; omega); omega]
/-- Transitivity of `mordellPointLexLt`. -/
theorem mordellPointLexLt_trans {p : ℕ} {P Q R : ZMod p × ZMod p}
    (hPQ : mordellPointLexLt P Q) (hQR : mordellPointLexLt Q R) : mordellPointLexLt P R := by
  rw [mordellPointLexLt_iff] at hPQ hQR ⊢
  rcases hPQ with h1 | ⟨e1, h2⟩ <;> rcases hQR with h3 | ⟨e2, h4⟩ <;>
    [exact Or.inl (by omega); (rw [← e2]; exact Or.inl h1); (rw [e1]; exact Or.inl h3);
      exact Or.inr ⟨e1.trans e2, by omega⟩]
/-- Trichotomy of `mordellPointLexLt` on $(\mathrm{ZMod}\ p)^2$ for nonzero $p$. -/
theorem mordellPointLexLt_trichotomous {p : ℕ} [NeZero p] (P Q : ZMod p × ZMod p) :
    mordellPointLexLt P Q ∨ P = Q ∨ mordellPointLexLt Q P := by
  have hiff (A B : ZMod p × ZMod p) :
      toLex (A.1.val, A.2.val) < toLex (B.1.val, B.2.val) ↔ mordellPointLexLt A B := by
    rw [Prod.Lex.toLex_lt_toLex, mordellPointLexLt_iff, (ZMod.val_injective p).eq_iff]
  rcases lt_trichotomy (toLex (P.1.val, P.2.val)) (toLex (Q.1.val, Q.2.val)) with h | h | h
  · exact Or.inl ((hiff P Q).mp h)
  · have hp := congrArg ofLex h; simp only [ofLex_toLex, Prod.mk.injEq] at hp
    exact Or.inr (Or.inl (Prod.ext (ZMod.val_injective p hp.1) (ZMod.val_injective p hp.2)))
  · exact Or.inr (Or.inr ((hiff Q P).mp h))
/-- Natural lexicographic linear order on affine points of $y^2 = x^3 + c$. -/
@[instance_reducible] def affineMordellLinearOrder (p : ℕ) [NeZero p] (c : ZMod p) :
    LinearOrder { xy : ZMod p × ZMod p // (mordellCurve p c).toAffine.Equation xy.1 xy.2 } :=
  LinearOrder.lift' (fun xy ↦ toLex (xy.1.1.val, xy.1.2.val)) fun P Q h ↦ by
    have hp := congrArg ofLex h; simp only [ofLex_toLex, Prod.mk.injEq] at hp
    exact Subtype.ext (Prod.ext (ZMod.val_injective p hp.1) (ZMod.val_injective p hp.2))
/-- Scoped natural lexicographic `LinearOrder` instance on affine points of $y^2 = x^3 + c$. -/
scoped instance instLinearOrderAffineMordellPoint (p : ℕ) [NeZero p] (c : ZMod p) :
    LinearOrder { xy : ZMod p × ZMod p // (mordellCurve p c).toAffine.Equation xy.1 xy.2 } :=
  affineMordellLinearOrder p c
/-- Strict inequality in `instLinearOrderAffineMordellPoint` coincides with `mordellPointLexLt`. -/
theorem affineMordellPoint_lt_iff {p : ℕ} [NeZero p] {c : ZMod p}
    (P Q : { xy : ZMod p × ZMod p // (mordellCurve p c).toAffine.Equation xy.1 xy.2 }) :
    P < Q ↔ mordellPointLexLt P.1 Q.1 := by
  change toLex (P.1.1.val, P.1.2.val) < toLex (Q.1.1.val, Q.1.2.val) ↔ _
  rw [Prod.Lex.toLex_lt_toLex, mordellPointLexLt_iff, (ZMod.val_injective p).eq_iff]
/-- Non-strict inequality in `instLinearOrderAffineMordellPoint` via `mordellPointLexLt`. -/
theorem affineMordellPoint_le_iff {p : ℕ} [NeZero p] {c : ZMod p}
    (P Q : { xy : ZMod p × ZMod p // (mordellCurve p c).toAffine.Equation xy.1 xy.2 }) :
    P ≤ Q ↔ mordellPointLexLt P.1 Q.1 ∨ P = Q := by rw [le_iff_lt_or_eq, affineMordellPoint_lt_iff]
private def naturalFiber (p : ℕ) (c : ZMod p) (x : ℕ) : List (ZMod p × ZMod p) :=
  ((List.range p).filter fun y : ℕ ↦ decide (((y : ZMod p) ^ 2) = (x : ZMod p) ^ 3 + c)).map
    fun y : ℕ ↦ ((x : ZMod p), (y : ZMod p))
private lemma flatMap_singleton_eq_map {α β : Type*} (f : α → β) :
    ∀ L : List α, L.flatMap (fun a ↦ [f a]) = L.map f
  | [] => rfl
  | a :: as => congrArg (f a :: ·) (flatMap_singleton_eq_map f as)
private lemma naturallyOrderedMordellPoints_eq_flatMap (p : ℕ) (c : ZMod p) :
    naturallyOrderedMordellPoints p c = (List.range p).flatMap (naturalFiber p c) := by
  rw [naturallyOrderedMordellPoints_def]; simp only [List.pure_def, List.bind_eq_flatMap,
    flatMap_singleton_eq_map, List.flatMap_map, List.filter_map, List.map_map]; rfl
private lemma mem_naturalFiber_iff {p : ℕ} {c : ZMod p} {x : ℕ} {xy : ZMod p × ZMod p} :
    xy ∈ naturalFiber p c x ↔
      ∃ y < p, (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c ∧ ((x : ZMod p), (y : ZMod p)) = xy := by
  simp only [naturalFiber, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact ⟨fun ⟨y, ⟨h1, h2⟩, h3⟩ ↦ ⟨y, h1, h2, h3⟩, fun ⟨y, h1, h2, h3⟩ ↦ ⟨y, ⟨h1, h2⟩, h3⟩⟩
private lemma pairwise_lt_range_bound {n p : ℕ} (hnp : n ≤ p) :
    (List.range n).Pairwise (fun y₁ y₂ ↦ y₁ < y₂ ∧ y₂ < p) := by induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]; refine ⟨ih (by omega), by simp, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb; exact ⟨List.mem_range.mp ha, by omega⟩
private lemma naturalFiber_pairwise_lexLt {p : ℕ} (c : ZMod p) (x : ℕ) :
    (naturalFiber p c x).Pairwise mordellPointLexLt := by
  unfold naturalFiber; rw [List.pairwise_map]
  refine ((pairwise_lt_range_bound (le_refl p)).filter _).imp fun {y₁ y₂} ⟨hy₁₂, hy₂p⟩ ↦ ?_
  rw [mordellPointLexLt_iff]; refine Or.inr ⟨rfl, ?_⟩
  dsimp only; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hy₂p]
/-- Membership in `naturallyOrderedMordellPoints p c` holds iff $y^2 = x^3 + c$. -/
@[simp] theorem mem_naturallyOrderedMordellPoints_iff {p : ℕ} [NeZero p] {c : ZMod p}
    {xy : ZMod p × ZMod p} :
    xy ∈ naturallyOrderedMordellPoints p c ↔ (mordellCurve p c).toAffine.Equation xy.1 xy.2 := by
  rw [naturallyOrderedMordellPoints_eq_flatMap, mordellCurve_equation_iff, List.mem_flatMap]
  refine ⟨fun ⟨x, _, hmem⟩ ↦ ?_, fun hsq ↦ ⟨xy.1.val, List.mem_range.mpr (ZMod.val_lt xy.1), ?_⟩⟩
  · rcases mem_naturalFiber_iff.mp hmem with ⟨y, _, hsq, rfl⟩; exact hsq
  · exact mem_naturalFiber_iff.mpr ⟨xy.2.val, ZMod.val_lt xy.2,
      by simpa only [ZMod.natCast_zmod_val] using hsq,
      Prod.ext (ZMod.natCast_zmod_val xy.1) (ZMod.natCast_zmod_val xy.2)⟩
private lemma flatMap_naturalFiber_pairwise {k p : ℕ} (hkp : k ≤ p) (c : ZMod p) :
    ((List.range k).flatMap (naturalFiber p c)).Pairwise mordellPointLexLt := by induction k with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
    refine ⟨ih (by omega), naturalFiber_pairwise_lexLt c j, fun P hP Q hQ ↦ ?_⟩
    rcases List.mem_flatMap.mp hP with ⟨x, hx, hPx⟩; have hxj : x < j := List.mem_range.mp hx
    rcases mem_naturalFiber_iff.mp hPx with ⟨_, _, _, rfl⟩
    rcases mem_naturalFiber_iff.mp hQ with ⟨_, _, _, rfl⟩
    rw [mordellPointLexLt_iff, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    exact Or.inl hxj
/-- The list `naturallyOrderedMordellPoints p c` is strictly sorted under `mordellPointLexLt`. -/
theorem naturallyOrderedMordellPoints_pairwise_lexLt (p : ℕ) (c : ZMod p) :
    (naturallyOrderedMordellPoints p c).Pairwise mordellPointLexLt := by
  rw [naturallyOrderedMordellPoints_eq_flatMap]; exact flatMap_naturalFiber_pairwise (le_refl p) c
/-- The canonical list `naturallyOrderedMordellPoints p c` contains no duplicate points. -/
theorem naturallyOrderedMordellPoints_nodup (p : ℕ) (c : ZMod p) :
    (naturallyOrderedMordellPoints p c).Nodup := by
  rw [List.Nodup]; exact (naturallyOrderedMordellPoints_pairwise_lexLt p c).imp
    fun {a b} h (e : a = b) ↦ mordellPointLexLt_irrefl a (e ▸ h)
/-- Exact length $p$ of `naturallyOrderedMordellPoints p c` for prime $p \equiv 2 \pmod{3}$. -/
theorem naturallyOrderedMordellPoints_length {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    (c : ZMod p) : (naturallyOrderedMordellPoints p c).length = p := by
  have hfin : (naturallyOrderedMordellPoints p c).toFinset =
      affineCurveFinset p (mordellCurve p c) := by
    ext; simp [mem_naturallyOrderedMordellPoints_iff, mem_affineCurveFinset_iff]
  rw [← List.toFinset_card_of_nodup (naturallyOrderedMordellPoints_nodup p c), hfin,
    card_affineMordellFinset hp3 c]

/-! ### Iterative Half-Interval S-Box Construction and Equivalence to Natural Ordering -/

/-- Scan `Y` for the first $y$ with $y^2 \equiv \mathrm{rhs} \pmod{p}$, counting comparisons. -/
def alg1FindMatch (p : ℕ) (rhs : ZMod p) : List ℕ → Option ℕ × ℕ
  | [] => (none, 0)
  | y :: ys => if (y : ZMod p) ^ 2 = rhs then (some y, 1)
    else let r := alg1FindMatch p rhs ys; (r.1, r.2 + 1)
@[simp] lemma alg1FindMatch_nil (p : ℕ) (rhs : ZMod p) :
    alg1FindMatch p rhs [] = (none, 0) := by rfl
lemma alg1FindMatch_cons (p : ℕ) (rhs : ZMod p) (y : ℕ) (ys : List ℕ) :
    alg1FindMatch p rhs (y :: ys) = if (y : ZMod p) ^ 2 = rhs then (some y, 1)
      else ((alg1FindMatch p rhs ys).1, (alg1FindMatch p rhs ys).2 + 1) := by rfl
/-- Single outer-loop step at coordinate $x$ updating `(B, Y, steps)`. -/
def alg1Step (p : ℕ) (c : ZMod p) (state : List (ZMod p × ZMod p) × List ℕ × ℕ) (x : ℕ) :
    List (ZMod p × ZMod p) × List ℕ × ℕ :=
  let res := alg1FindMatch p ((x : ZMod p) ^ 3 + c) state.2.1
  match res.1 with
  | none => (state.1, state.2.1, state.2.2 + res.2)
  | some y => (state.1 ++ if y = 0 then [((x : ZMod p), 0)]
      else [((x : ZMod p), (y : ZMod p)), ((x : ZMod p), ((p - y : ℕ) : ZMod p))],
      state.2.1.erase y, state.2.2 + res.2)
lemma alg1Step_def (p : ℕ) (c : ZMod p) (state : List (ZMod p × ZMod p) × List ℕ × ℕ) (x : ℕ) :
    alg1Step p c state x = let res := alg1FindMatch p ((x : ZMod p) ^ 3 + c) state.2.1
      match res.1 with
      | none => (state.1, state.2.1, state.2.2 + res.2)
      | some y => (state.1 ++ if y = 0 then [((x : ZMod p), 0)]
          else [((x : ZMod p), (y : ZMod p)), ((x : ZMod p), ((p - y : ℕ) : ZMod p))],
          state.2.1.erase y, state.2.2 + res.2) := by rfl
/-- Full execution of the half-interval Mordell point search over $x \in \{0, \dots, p - 1\}$. -/
def alg1Run (p : ℕ) (c : ZMod p) : List (ZMod p × ZMod p) × List ℕ × ℕ :=
  (List.range p).foldl (alg1Step p c) ([], List.range ((p - 1) / 2 + 1), 0)
lemma alg1Run_def (p : ℕ) (c : ZMod p) : alg1Run p c =
    (List.range p).foldl (alg1Step p c) ([], List.range ((p - 1) / 2 + 1), 0) := by rfl
/-- Substitution-box byte sequence in `ZMod 256` produced by `alg1Run` on $c \equiv S + t$. -/
def alg1SBoxBytes (p : ℕ) (t S : ℤ) : List (ZMod 256) :=
  (((alg1Run p ((S + t : ℤ) : ZMod p)).1).filter fun xy ↦ decide (xy.2.val < 256)).map
    fun xy ↦ (xy.2.val : ZMod 256)
lemma alg1SBoxBytes_def (p : ℕ) (t S : ℤ) : alg1SBoxBytes p t S =
    (((alg1Run p ((S + t : ℤ) : ZMod p)).1).filter fun xy ↦ decide (xy.2.val < 256)).map
      fun xy ↦ (xy.2.val : ZMod 256) := by rfl
private lemma alg1FindMatch_snd_le (p : ℕ) (rhs : ZMod p) :
    ∀ Y : List ℕ, (alg1FindMatch p rhs Y).2 ≤ Y.length
  | [] => by simp
  | y :: ys => by
    rw [alg1FindMatch_cons]; split_ifs; · simp
    have := alg1FindMatch_snd_le p rhs ys; simp only [List.length_cons]; omega
private lemma foldl_alg1Step_steps_le (p : ℕ) (c : ZMod p) (M : ℕ) :
    ∀ (xs : List ℕ) (st : List (ZMod p × ZMod p) × List ℕ × ℕ), st.2.1.length ≤ M →
      (xs.foldl (alg1Step p c) st).2.1.length ≤ M ∧
        (xs.foldl (alg1Step p c) st).2.2 ≤ st.2.2 + xs.length * M
  | [], st, hlen => ⟨hlen, by simp⟩
  | x :: xs, st, hlen => by
    simp only [List.foldl_cons, List.length_cons]
    have hs := (alg1FindMatch_snd_le p ((x : ZMod p) ^ 3 + c) st.2.1).trans hlen
    have hst' : (alg1Step p c st x).2.1.length ≤ M ∧ (alg1Step p c st x).2.2 ≤ st.2.2 + M := by
      rw [alg1Step_def]; dsimp only; cases (alg1FindMatch p ((x : ZMod p) ^ 3 + c) st.2.1).1 with
      | none => exact ⟨hlen, Nat.add_le_add_left hs _⟩
      | some _ => exact ⟨List.length_erase_le.trans hlen, Nat.add_le_add_left hs _⟩
    obtain ⟨h1, h2⟩ := foldl_alg1Step_steps_le p c M xs (alg1Step p c st x) hst'.1
    exact ⟨h1, h2.trans (by
      simpa only [Nat.add_assoc, add_one_mul, Nat.add_comm M] using Nat.add_le_add_right hst'.2 _)⟩
/-- Inner-loop comparison bound $p (\lfloor (p - 1) / 2 \rfloor + 1)$ for `alg1Run p c`. -/
theorem alg1Run_steps_le (p : ℕ) (c : ZMod p) : (alg1Run p c).2.2 ≤ p * ((p - 1) / 2 + 1) := by
  rw [alg1Run_def]; simpa using (foldl_alg1Step_steps_le p c ((p - 1) / 2 + 1) (List.range p)
    ([], List.range ((p - 1) / 2 + 1), 0) (by simp)).2
/-- Quadratic inner-loop comparison bound $p^2$ for `alg1Run p c` when $p \ge 1$. -/
theorem alg1Run_steps_le_sq {p : ℕ} (hp1 : 1 ≤ p) (c : ZMod p) : (alg1Run p c).2.2 ≤ p ^ 2 := by
  exact (alg1Run_steps_le p c).trans
    (by simpa only [sq] using Nat.mul_le_mul_left p (by omega : (p - 1) / 2 + 1 ≤ p))
private lemma odd_prime_half {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) + 1 = p := by
  have := hp.out.eq_two_or_odd.resolve_left hp2; have := hp.out.two_le; omega
private lemma filter_range_eq_singleton {n a : ℕ} (ha : a < n) {q : ℕ → Bool}
    (hq : ∀ y < n, q y = true ↔ y = a) : (List.range n).filter q = [a] := by induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hak | rfl
    · rw [ih hak (fun y hy ↦ hq y (by omega))]
      simp [Bool.eq_false_iff.mpr fun h ↦ by have := (hq k (by omega)).mp h; omega]
    · have hnil : (List.range a).filter q = [] := List.filter_eq_nil_iff.mpr fun y hy hqy ↦ by
        have := List.mem_range.mp hy; have := (hq y (by omega)).mp hqy; omega
      simp [hnil, (hq a (by omega)).mpr rfl]
private lemma filter_range_eq_pair {n a b : ℕ} (hab : a < b) (hb : b < n) {q : ℕ → Bool}
    (hq : ∀ y < n, q y = true ↔ y = a ∨ y = b) : (List.range n).filter q = [a, b] := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hbk | rfl
    · rw [ih hbk (fun y hy ↦ hq y (by omega))]
      simp [Bool.eq_false_iff.mpr fun h ↦ by rcases (hq k (by omega)).mp h with rfl | rfl <;> omega]
    · have hleft : (List.range b).filter q = [a] := filter_range_eq_singleton hab fun y hy ↦ by
        rw [hq y (by omega)]; exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
      simp [hleft, (hq b (by omega)).mpr (Or.inr rfl)]
private lemma sq_eq_half_range_unique {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {y₁ y₂ : ℕ}
    (hy₁ : y₁ ≤ (p - 1) / 2) (hy₂ : y₂ ≤ (p - 1) / 2)
    (hsq : (y₁ : ZMod p) ^ 2 = (y₂ : ZMod p) ^ 2) : y₁ = y₂ := by
  have := odd_prime_half hp2; rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hEq | hNeg
  · have hv := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  · have hv := congrArg ZMod.val (show ((y₁ + y₂ : ℕ) : ZMod p) = 0 by
      push_cast; linear_combination hNeg)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
private lemma natCast_sub_eq_neg {p y : ℕ} (hy : y ≤ p) : ((p - y : ℕ) : ZMod p) = -↑y := by
  have h : ((p - y + y : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast (Nat.sub_add_cancel hy)
  rw [Nat.cast_add, ZMod.natCast_self] at h; linear_combination h
private lemma naturalFiber_of_zero_sq {p : ℕ} [hp : Fact p.Prime] {c : ZMod p} {x : ℕ}
    (h0 : ((0 : ℕ) : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c) :
    naturalFiber p c x = [((x : ZMod p), 0)] := by
  unfold naturalFiber; rw [filter_range_eq_singleton hp.out.pos fun y hy ↦ by
    rw [decide_eq_true_iff, ← h0, Nat.cast_zero, zero_pow (by norm_num), sq_eq_zero_iff]
    refine ⟨fun hz ↦ ?_, fun h ↦ by subst h; simp⟩
    have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast_of_lt hy, ZMod.val_zero] at hv]; simp
private lemma naturalFiber_of_pos_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p} {x y : ℕ}
    (hy0 : 1 ≤ y) (hy : y ≤ (p - 1) / 2) (hsq : (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c) :
    naturalFiber p c x = [(↑x, ↑y), (↑x, ((p - y : ℕ) : ZMod p))] := by
  have := odd_prime_half hp2; unfold naturalFiber
  rw [filter_range_eq_pair (a := y) (b := p - y) (by omega) (by omega) fun z hz ↦ by
    rw [decide_eq_true_iff, ← hsq, sq_eq_sq_iff_eq_or_eq_neg, ← natCast_sub_eq_neg (by omega)]
    refine ⟨?_, fun h ↦ h.elim (fun e ↦ Or.inl (e ▸ rfl)) (fun e ↦ Or.inr (e ▸ rfl))⟩
    rintro (h1 | h2)
    · left; have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hz, ZMod.val_natCast_of_lt (by omega)] at hv
    · right; have hv := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt hz, ZMod.val_natCast_of_lt (by omega)] at hv]; simp
private lemma naturalFiber_of_forall_ne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p} {x : ℕ}
    (hne : ∀ y ≤ (p - 1) / 2, (y : ZMod p) ^ 2 ≠ (x : ZMod p) ^ 3 + c) :
    naturalFiber p c x = [] := by
  have := odd_prime_half hp2; unfold naturalFiber; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro z hz; rw [decide_eq_true_iff]; intro hsq; have := List.mem_range.mp hz
  by_cases hle : z ≤ (p - 1) / 2; · exact hne z hle hsq
  exact hne (p - z) (by omega) (by rw [natCast_sub_eq_neg (by omega), neg_sq]; exact hsq)
private lemma alg1FindMatch_fst_eq_none {p : ℕ} {rhs : ZMod p} {Y : List ℕ}
    (hne : ∀ y ∈ Y, (y : ZMod p) ^ 2 ≠ rhs) : (alg1FindMatch p rhs Y).1 = none := by
  induction Y with
  | nil => rfl
  | cons y ys ih =>
    rw [alg1FindMatch_cons]; split_ifs with h; · exact False.elim (hne y List.mem_cons_self h)
    exact ih fun z hz ↦ hne z (List.mem_cons_of_mem y hz)
private lemma alg1FindMatch_fst_eq_some {p : ℕ} {rhs : ZMod p} {Y : List ℕ} {y₀ : ℕ} (hy₀ : y₀ ∈ Y)
    (hsq : (y₀ : ZMod p) ^ 2 = rhs) (huniq : ∀ y ∈ Y, (y : ZMod p) ^ 2 = rhs → y = y₀) :
    (alg1FindMatch p rhs Y).1 = some y₀ := by induction Y with
  | nil => cases hy₀
  | cons y ys ih =>
    rw [alg1FindMatch_cons]; split_ifs with h; · rw [huniq y List.mem_cons_self h]
    exact ih ((List.mem_cons.mp hy₀).resolve_left fun e ↦ h (e ▸ hsq))
      fun z hz ↦ huniq z (List.mem_cons_of_mem y hz)
private lemma erase_eq_filter_of_unique {L : List ℕ} (hnd : L.Nodup) {a : ℕ} {q : ℕ → Bool}
    (ha : a ∈ L) (hq : ∀ x ∈ L, q x = false ↔ x = a) : L.erase a = L.filter q := by induction L with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx_nin, hnd_xs⟩ := List.nodup_cons.mp hnd; rcases eq_or_ne x a with rfl | hne
    · have hqx : q x = false := (hq x List.mem_cons_self).mpr rfl
      rw [List.erase_cons_head, List.filter_cons_of_neg (by simp [hqx])]
      exact (List.filter_eq_self.mpr fun z hz ↦ Bool.ne_false_iff.mp fun hqz ↦
        hx_nin (((hq z (List.mem_cons_of_mem x hz)).mp hqz) ▸ hz)).symm
    · rw [List.erase_cons_tail (by simp [hne]), List.filter_cons_of_pos
        (Bool.ne_false_iff.mp fun h ↦ hne ((hq x List.mem_cons_self).mp h)),
        ih hnd_xs ((List.mem_cons.mp ha).resolve_left hne.symm)
          fun z hz ↦ hq z (List.mem_cons_of_mem x hz)]
private def alg1RemPred (p : ℕ) (c : ZMod p) (k y : ℕ) : Bool :=
  decide (∀ x₀ < k, (y : ZMod p) ^ 2 ≠ (x₀ : ZMod p) ^ 3 + c)
private lemma foldl_alg1Step_invariant {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    (c : ZMod p) {Y₀ : List ℕ} (hY₀ : Y₀ = List.range ((p - 1) / 2 + 1)) {k : ℕ} (hkp : k ≤ p) :
    let st := (List.range k).foldl (alg1Step p c) ([], Y₀, 0)
    st.1 = (List.range k).flatMap (naturalFiber p c) ∧ st.2.1 = Y₀.filter (alg1RemPred p c k) := by
  induction k with
  | zero => exact ⟨rfl, (List.filter_eq_self.mpr fun y _ ↦ by simp [alg1RemPred]).symm⟩
  | succ j ih =>
    obtain ⟨ihB, ihY⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.flatMap_append, List.flatMap_singleton]
    set st := (List.range j).foldl (alg1Step p c) ([], Y₀, 0); let rhs := (j : ZMod p) ^ 3 + c
    by_cases hex : ∃ y₀ ≤ (p - 1) / 2, (y₀ : ZMod p) ^ 2 = rhs
    · obtain ⟨y₀, hy₀_le, hy₀_sq⟩ := hex
      have hy₀_in_Y : y₀ ∈ st.2.1 := by
        rw [ihY, hY₀, List.mem_filter]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
        rw [alg1RemPred, decide_eq_true_iff]; intro x₀ hx₀ hcontra
        have hv := congrArg ZMod.val ((WeierstrassCurve.cube_bijective_zmod hp3).1
          (by linear_combination hy₀_sq - hcontra : (x₀ : ZMod p) ^ 3 = (j : ZMod p) ^ 3))
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have huniq : ∀ y ∈ st.2.1, (y : ZMod p) ^ 2 = rhs → y = y₀ := fun y hy hysq ↦ by
        rw [ihY, hY₀, List.mem_filter, List.mem_range] at hy
        exact sq_eq_half_range_unique hp2 (by omega) hy₀_le (hysq.trans hy₀_sq.symm)
      rw [alg1Step_def]; dsimp only; rw [alg1FindMatch_fst_eq_some hy₀_in_Y hy₀_sq huniq]
      dsimp only; refine ⟨?_, ?_⟩
      · rw [ihB]; rcases eq_or_ne y₀ 0 with rfl | hy₀_ne
        · simp only [↓reduceIte, naturalFiber_of_zero_sq hy₀_sq]
        · simp only [hy₀_ne, ↓reduceIte, naturalFiber_of_pos_sq hp2 (by omega) hy₀_le hy₀_sq]
      · have hnd : st.2.1.Nodup := by rw [ihY, hY₀]; exact List.nodup_range.filter _
        let q : ℕ → Bool := fun y ↦ decide ((y : ZMod p) ^ 2 ≠ rhs)
        rw [erase_eq_filter_of_unique hnd hy₀_in_Y (q := q) fun y hy ↦ by
          simp only [q, decide_eq_false_iff_not, Classical.not_not]
          exact ⟨huniq y hy, fun h ↦ h ▸ hy₀_sq⟩, ihY, List.filter_filter]
        refine List.filter_congr fun y _ ↦ Bool.eq_iff_iff.mpr ?_
        simp only [alg1RemPred, q, Bool.and_eq_true, decide_eq_true_iff]
        exact ⟨fun ⟨h2, h1⟩ x₀ hx₀ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx₀)).elim
          (h1 x₀) (fun e ↦ e ▸ h2), fun h ↦ ⟨h j (by omega), fun x₀ hx₀ ↦ h x₀ (by omega)⟩⟩
    · push Not at hex
      have hnone : (alg1FindMatch p rhs st.2.1).1 = none := alg1FindMatch_fst_eq_none fun y hy ↦ by
        rw [ihY, hY₀, List.mem_filter, List.mem_range] at hy; exact hex y (by omega)
      rw [alg1Step_def]; dsimp only; rw [hnone]; dsimp only
      refine ⟨by rw [ihB, naturalFiber_of_forall_ne hp2 hex, List.append_nil], ?_⟩
      rw [ihY]; refine List.filter_congr fun y hy ↦ Bool.eq_iff_iff.mpr ?_
      have hy_le : y ≤ (p - 1) / 2 := by rw [hY₀, List.mem_range] at hy; omega
      simp only [alg1RemPred, decide_eq_true_iff]
      exact ⟨fun h x₀ hx₀ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx₀)).elim
        (h x₀) (fun e ↦ e ▸ hex y hy_le), fun h x₀ hx₀ ↦ h x₀ (by omega)⟩
/-- Point-list equality `(alg1Run p c).1 = naturallyOrderedMordellPoints p c`. -/
theorem alg1Run_fst_eq_naturallyOrderedMordellPoints {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    (hp2 : p ≠ 2) (c : ZMod p) : (alg1Run p c).1 = naturallyOrderedMordellPoints p c := by
  rw [alg1Run_def, naturallyOrderedMordellPoints_eq_flatMap]
  exact (foldl_alg1Step_invariant hp3 hp2 c rfl (le_refl p)).1
/-- Equality of `alg1SBoxBytes` with `naturalSBoxBytes` for odd prime $p \equiv 2 \pmod{3}$. -/
theorem alg1SBoxBytes_eq_naturalSBoxBytes {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    (t S : ℤ) : alg1SBoxBytes p t S = naturalSBoxBytes p ((S + t : ℤ) : ZMod p) := by
  rw [alg1SBoxBytes_def, naturalSBoxBytes_def, alg1Run_fst_eq_naturallyOrderedMordellPoints hp3 hp2]

/-! ### Literal Inner-Loop Pseudocode Transcription and $p = 293$ Counterexample -/

/-- Literal inner-loop transcription where `break` executes only inside `if y != 0`. -/
def alg1LiteralInner (p x : ℕ) (c : ZMod p) :
    List ℕ → Option ℕ → List (ZMod p × ZMod p) × Option ℕ
  | [], lastY => ([], lastY)
  | y :: ys, _ => if (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c then
      if y ≠ 0 then ([((x : ZMod p), (y : ZMod p)), ((x : ZMod p), ((p - y : ℕ) : ZMod p))], some y)
      else let r := alg1LiteralInner p x c ys (some y); (((x : ZMod p), 0) :: r.1, r.2)
    else alg1LiteralInner p x c ys (some y)
@[simp] lemma alg1LiteralInner_nil (p x : ℕ) (c : ZMod p) (lastY : Option ℕ) :
    alg1LiteralInner p x c [] lastY = ([], lastY) := by rfl
lemma alg1LiteralInner_cons (p x : ℕ) (c : ZMod p) (y : ℕ) (ys : List ℕ) (lastY : Option ℕ) :
    alg1LiteralInner p x c (y :: ys) lastY = if (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c then
      if y ≠ 0 then ([((x : ZMod p), (y : ZMod p)), ((x : ZMod p), ((p - y : ℕ) : ZMod p))], some y)
      else let r := alg1LiteralInner p x c ys (some y); (((x : ZMod p), 0) :: r.1, r.2)
    else alg1LiteralInner p x c ys (some y) := by rfl
/-- Single outer-loop step of the literal pseudocode unconditionally erasing `lastY` from `Y`. -/
def alg1LiteralStep (p : ℕ) (c : ZMod p) (state : List (ZMod p × ZMod p) × List ℕ) (x : ℕ) :
    List (ZMod p × ZMod p) × List ℕ :=
  let r := alg1LiteralInner p x c state.2 none
  (state.1 ++ r.1, match r.2 with | none => state.2 | some y => state.2.erase y)
lemma alg1LiteralStep_def (p : ℕ) (c : ZMod p) (state : List (ZMod p × ZMod p) × List ℕ)
    (x : ℕ) : alg1LiteralStep p c state x = let r := alg1LiteralInner p x c state.2 none
      (state.1 ++ r.1, match r.2 with | none => state.2 | some y => state.2.erase y) := by rfl
/-- Full outer-loop run of the literal pseudocode over $x \in \{0, \dots, p - 1\}$. -/
def alg1LiteralRun (p : ℕ) (c : ZMod p) : List (ZMod p × ZMod p) × List ℕ :=
  (List.range p).foldl (alg1LiteralStep p c) ([], List.range ((p - 1) / 2 + 1))
lemma alg1LiteralRun_def (p : ℕ) (c : ZMod p) : alg1LiteralRun p c =
    (List.range p).foldl (alg1LiteralStep p c) ([], List.range ((p - 1) / 2 + 1)) := by rfl
/-- Byte list in `ZMod 256` extracted from the literal pseudocode run on $c \equiv S + t$. -/
def alg1LiteralSBoxBytes (p : ℕ) (t S : ℤ) : List (ZMod 256) :=
  (((alg1LiteralRun p ((S + t : ℤ) : ZMod p)).1).filter fun xy ↦ decide (xy.2.val < 256)).map
    fun xy ↦ (xy.2.val : ZMod 256)
lemma alg1LiteralSBoxBytes_def (p : ℕ) (t S : ℤ) : alg1LiteralSBoxBytes p t S =
    (((alg1LiteralRun p ((S + t : ℤ) : ZMod p)).1).filter fun xy ↦ decide (xy.2.val < 256)).map
      fun xy ↦ (xy.2.val : ZMod 256) := by rfl
private lemma range_split (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append]; simp [Nat.add_comm]
private lemma not_sq_eq_of_pow_mul {p a b : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0)
    {r : ZMod p} (hab : 2 * (a * b) = p - 1) (hr : (r ^ a) ^ b = -1) (z : ZMod p) : z ^ 2 ≠ r := by
  intro hz; have hz0 : z ≠ 0 := by
    rintro rfl; rw [zero_pow (by norm_num)] at hz; subst hz
    rw [zero_pow ha, zero_pow hb] at hr; exact neg_ne_zero.mpr one_ne_zero hr.symm
  have h1 : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
  rw [← hab, ← mul_assoc, pow_mul, pow_mul, hz, hr] at h1
  have := Nat.le_of_dvd (by norm_num)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by linear_combination -h1))
  have := hp.out.two_le; omega
private lemma alg1LiteralInner_eq_nil_of_forall_ne {p x : ℕ} {c : ZMod p} {Y : List ℕ}
    (hne : ∀ y ∈ Y, (y : ZMod p) ^ 2 ≠ (x : ZMod p) ^ 3 + c) :
    ∀ lastY : Option ℕ, (alg1LiteralInner p x c Y lastY).1 = [] := by induction Y with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro lastY; simp only [alg1LiteralInner_cons, hne y List.mem_cons_self, ↓reduceIte]
    exact ih (fun w hw ↦ hne w (List.mem_cons_of_mem y hw)) (some y)
private lemma alg1LiteralInner_last_of_forall_ne {p x : ℕ} {c : ZMod p} {Y : List ℕ}
    (hY : Y ≠ []) (hne : ∀ y ∈ Y, (y : ZMod p) ^ 2 ≠ (x : ZMod p) ^ 3 + c) :
    ∀ lastY : Option ℕ, alg1LiteralInner p x c Y lastY = ([], some (Y.getLast hY)) := by
  induction Y with
  | nil => exact False.elim (hY rfl)
  | cons y ys ih =>
    intro lastY; have hy := hne y List.mem_cons_self; cases ys with
    | nil => simp [alg1LiteralInner_cons, hy]
    | cons z zs =>
      simp only [alg1LiteralInner_cons, hy, ↓reduceIte, List.getLast_cons (by simp : z :: zs ≠ [])]
      exact ih (by simp) (fun w hw ↦ hne w (List.mem_cons_of_mem y hw)) (some y)
private lemma alg1LiteralInner_of_unique_pos {p x : ℕ} {c : ZMod p} {Y : List ℕ} {y₀ : ℕ}
    (hy₀_in : y₀ ∈ Y) (hy₀_ne : y₀ ≠ 0) (hsq : (y₀ : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c)
    (huniq : ∀ y ∈ Y, (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c → y = y₀) : ∀ lastY,
      alg1LiteralInner p x c Y lastY = ([(↑x, ↑y₀), (↑x, ((p - y₀ : ℕ) : ZMod p))], some y₀) := by
  induction Y with
  | nil => cases hy₀_in
  | cons y ys ih =>
    intro lastY; by_cases h1 : (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c
    · have hyy := huniq y List.mem_cons_self h1; subst hyy
      simp only [alg1LiteralInner_cons, h1, ne_eq, hy₀_ne, not_false_eq_true, ↓reduceIte]
    · simp only [alg1LiteralInner_cons, h1, ↓reduceIte]
      exact ih ((List.mem_cons.mp hy₀_in).resolve_left fun e ↦ h1 (e ▸ hsq))
        (fun z hz ↦ huniq z (List.mem_cons_of_mem y hz)) (some y)
private lemma alg1LiteralInner_fst_of_unique_zero {p x : ℕ} {c : ZMod p} {Y : List ℕ}
    (hnd : Y.Nodup) (h0_in : 0 ∈ Y) (hsq : ((0 : ℕ) : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c)
    (huniq : ∀ y ∈ Y, (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c → y = 0) :
    ∀ lastY, (alg1LiteralInner p x c Y lastY).1 = [((x : ZMod p), 0)] := by induction Y with
  | nil => cases h0_in
  | cons y ys ih =>
    intro lastY; obtain ⟨hy_nin, hnd_ys⟩ := List.nodup_cons.mp hnd; rcases eq_or_ne y 0 with rfl | h
    · simp only [alg1LiteralInner_cons, hsq, ne_eq, not_true_eq_false, ↓reduceIte]
      exact congrArg (((x : ZMod p), 0) :: ·) (alg1LiteralInner_eq_nil_of_forall_ne
        (fun z hz hzs ↦ hy_nin (huniq z (List.mem_cons_of_mem 0 hz) hzs ▸ hz)) (some 0))
    · simp only [alg1LiteralInner_cons, show ¬ ((y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c) from
        fun hs ↦ h (huniq y List.mem_cons_self hs), ↓reduceIte]
      exact ih hnd_ys ((List.mem_cons.mp h0_in).resolve_left h.symm)
        (fun z hz ↦ huniq z (List.mem_cons_of_mem y hz)) (some y)
private lemma foldl_alg1LiteralStep_sublist {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p)
    {Y₀ : List ℕ} (hnd₀ : Y₀.Nodup) (hb₀ : ∀ y ∈ Y₀, y ≤ (p - 1) / 2) :
    let st := (List.range k).foldl (alg1LiteralStep p c) ([], Y₀)
    List.Sublist st.1 ((List.range k).flatMap (naturalFiber p c)) ∧
      st.2.Nodup ∧ (∀ y ∈ st.2, y ≤ (p - 1) / 2) := by induction k with
  | zero => exact ⟨List.nil_sublist _, hnd₀, hb₀⟩
  | succ j ih =>
    obtain ⟨hsub, hnd, hb⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.flatMap_append, List.flatMap_singleton, alg1LiteralStep_def]
    set st := (List.range j).foldl (alg1LiteralStep p c) ([], Y₀); refine ⟨hsub.append ?_, ?_, ?_⟩
    · by_cases hex : ∃ y₀ ∈ st.2, (y₀ : ZMod p) ^ 2 = (j : ZMod p) ^ 3 + c
      · obtain ⟨y₀, hy₀_in, hy₀_sq⟩ := hex
        have huniq : ∀ y ∈ st.2, (y : ZMod p) ^ 2 = (j : ZMod p) ^ 3 + c → y = y₀ := fun y hy hs ↦
          sq_eq_half_range_unique hp2 (hb y hy) (hb y₀ hy₀_in) (hs.trans hy₀_sq.symm)
        rcases eq_or_ne y₀ 0 with rfl | hy₀_ne
        · rw [alg1LiteralInner_fst_of_unique_zero hnd hy₀_in hy₀_sq huniq none,
            naturalFiber_of_zero_sq hy₀_sq]
        · rw [show (alg1LiteralInner p j c st.2 none).1 = _ from
            congrArg Prod.fst (alg1LiteralInner_of_unique_pos hy₀_in hy₀_ne hy₀_sq huniq none),
            naturalFiber_of_pos_sq hp2 (by omega) (hb y₀ hy₀_in) hy₀_sq]
      · push Not at hex
        rw [alg1LiteralInner_eq_nil_of_forall_ne hex none]; exact List.nil_sublist _
    · dsimp only; cases (alg1LiteralInner p j c st.2 none).2 with
      | none => exact hnd
      | some w => exact hnd.erase w
    · intro y hy; dsimp only at hy; cases h : (alg1LiteralInner p j c st.2 none).2 with
      | none => rw [h] at hy; exact hb y hy
      | some w => rw [h] at hy; exact hb y (List.mem_of_mem_erase hy)
/-- For every odd prime $p$, `alg1LiteralSBoxBytes` is a sublist of `naturalSBoxBytes`. -/
theorem alg1LiteralSBoxBytes_sublist_naturalSBoxBytes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (t S : ℤ) : List.Sublist (alg1LiteralSBoxBytes p t S)
      (naturalSBoxBytes p ((S + t : ℤ) : ZMod p)) := by
  rw [alg1LiteralSBoxBytes_def, naturalSBoxBytes_def, alg1LiteralRun_def,
    naturallyOrderedMordellPoints_eq_flatMap]
  exact (((foldl_alg1LiteralStep_sublist (k := p) (Y₀ := List.range ((p - 1) / 2 + 1)) hp2
    ((S + t : ℤ) : ZMod p) List.nodup_range fun y hy ↦ by
      have := List.mem_range.mp hy; omega).1).filter _).map _
private lemma alg1LiteralInner_not_146 (x : ℕ) :
    ∀ {Y : List ℕ} (_ : ∀ y ∈ Y, y ≤ 145) (lastY : Option ℕ) {pq : ZMod 293 × ZMod 293},
      pq ∈ (alg1LiteralInner 293 x 247 Y lastY).1 → pq.2.val ≠ 146
  | [], _, _, _, hpq => by simp at hpq
  | y :: ys, hY, lastY, pq, hpq => by
    rw [alg1LiteralInner_cons] at hpq; by_cases hsq : (y : ZMod 293) ^ 2 = (x : ZMod 293) ^ 3 + 247
    · simp only [hsq, ↓reduceIte] at hpq; rcases eq_or_ne y 0 with rfl | hy0
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.mem_cons] at hpq
        rcases hpq with rfl | hpq; · dsimp only; rw [ZMod.val_zero]; omega
        exact alg1LiteralInner_not_146 x (fun z hz ↦ hY z (List.mem_cons_of_mem 0 hz)) _ hpq
      · simp only [ne_eq, hy0, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hpq; have := hY y List.mem_cons_self
        rcases hpq with rfl | rfl <;> (dsimp only; rw [ZMod.val_natCast_of_lt (by omega)]; omega)
    · simp only [hsq, ↓reduceIte] at hpq
      exact alg1LiteralInner_not_146 x (fun z hz ↦ hY z (List.mem_cons_of_mem y hz)) (some y) hpq
private lemma alg1LiteralStep_preserves_not_146 :
    ∀ (xs : List ℕ) (st : List (ZMod 293 × ZMod 293) × List ℕ),
      (∀ xy ∈ st.1, xy.2.val ≠ 146) → (∀ y ∈ st.2, y ≤ 145) →
      ∀ xy ∈ (xs.foldl (alg1LiteralStep 293 247) st).1, xy.2.val ≠ 146
  | [], st, hB, _, xy, hxy => hB xy hxy
  | x :: xs, st, hB, hY, xy, hxy => by
    refine alg1LiteralStep_preserves_not_146 xs (alg1LiteralStep 293 247 st x) ?_ ?_ xy hxy
    · intro pq hpq; rw [alg1LiteralStep_def, List.mem_append] at hpq
      exact hpq.elim (hB pq) (alg1LiteralInner_not_146 x hY none)
    · intro y hy; rw [alg1LiteralStep_def] at hy; dsimp only at hy
      cases h : (alg1LiteralInner 293 x 247 st.2 none).2 with
      | none => rw [h] at hy; exact hY y hy
      | some w => rw [h] at hy; exact hY y (List.mem_of_mem_erase hy)
/-- Byte $146$ is erased at $x = 1$ and absent from `alg1LiteralSBoxBytes 293 2 2589`. -/
theorem not_mem_alg1LiteralSBoxBytes_293 :
    (146 : ZMod 256) ∉ alg1LiteralSBoxBytes 293 2 2589 := by
  have hc : ((2589 + 2 : ℤ) : ZMod 293) = 247 := by norm_num; rfl
  rw [alg1LiteralSBoxBytes_def, hc]; intro hmem
  rcases List.mem_map.mp hmem with ⟨xy, hxy_filt, hxy_val⟩
  rw [List.mem_filter, decide_eq_true_iff] at hxy_filt
  have hval146 : xy.2.val = 146 := by
    have hv := congrArg ZMod.val hxy_val
    rwa [ZMod.val_natCast_of_lt hxy_filt.2, show (146 : ZMod 256).val = 146 from rfl] at hv
  have hxy_run := hxy_filt.1
  rw [alg1LiteralRun_def, show (293 - 1) / 2 + 1 = 147 by norm_num, range_split 2 291,
    show List.range 2 = [0, 1] from rfl,
    List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil] at hxy_run
  have hstep0 : alg1LiteralStep 293 247 ([], List.range 147) 0 =
      ([(0, 80), (0, 213)], (List.range 147).erase 80) := by
    rw [alg1LiteralStep_def, alg1LiteralInner_of_unique_pos (p := 293) (x := 0) (c := 247)
      (Y := List.range 147) (y₀ := 80) (List.mem_range.mpr (by norm_num)) (by norm_num)
      (by norm_num; rfl) (fun y hy hysq ↦ sq_eq_half_range_unique (p := 293) (by norm_num)
        (by have := List.mem_range.mp hy; omega) (by norm_num)
        (hysq.trans (by norm_num; rfl))) none]; rfl
  have herase80 : (List.range 147).erase 80 = (List.range 146).erase 80 ++ [146] := by
    rw [List.range_succ, List.erase_append_left _ (List.mem_range.mpr (by norm_num))]
  have hstep1 : alg1LiteralStep 293 247 ([(0, 80), (0, 213)], (List.range 147).erase 80) 1 =
      ([(0, 80), (0, 213)], (List.range 146).erase 80) := by
    rw [alg1LiteralStep_def]; have hpow : (((248 : ZMod 293) ^ 2) ^ 73) = -1 := by
      have s1 : (248 : ZMod 293) ^ 2 = 267 := rfl; have s2 : (267 : ZMod 293) ^ 9 = 64 := rfl
      rw [s1, show (73 : ℕ) = 9 * 8 + 1 by norm_num, pow_add, pow_one, pow_mul, s2]; rfl
    have hnsq : ∀ z : ZMod 293, z ^ 2 ≠ (1 : ZMod 293) ^ 3 + 247 :=
      not_sq_eq_of_pow_mul (p := 293) (a := 2) (b := 73) (by norm_num) (by norm_num) (by norm_num)
        hpow
    have hi1 : alg1LiteralInner 293 1 247 ((List.range 147).erase 80) none = ([], some 146) := by
      rw [herase80, alg1LiteralInner_last_of_forall_ne (by simp)
        (fun y _ ↦ hnsq (y : ZMod 293)) none, List.getLast_append_of_ne_nil _ (by simp)]; rfl
    rw [hi1]; dsimp only; rw [List.append_nil, herase80, List.erase_append_right _ ?_]; · simp
    intro h146; have := List.mem_range.mp (List.mem_of_mem_erase h146); omega
  rw [hstep0, hstep1] at hxy_run
  refine alg1LiteralStep_preserves_not_146 ((List.range 291).map (· + 2))
    ([(0, 80), (0, 213)], (List.range 146).erase 80) ?_ ?_ xy hxy_run hval146
  · intro pq hpq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl <;> intro h <;> cases h
  · intro y hy; have := List.mem_range.mp (List.mem_of_mem_erase hy); omega

/-! ### Guaranteed S-Box Bijectivity for Primes $p \ge 257$ with $p \equiv 2 \pmod{3}$ -/
/-- Duplicate-freeness of `naturalSBoxBytes p c` for prime $p \equiv 2 \pmod{3}$. -/
theorem naturalSBoxBytes_nodup {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2) (c : ZMod p) :
    (naturalSBoxBytes p c).Nodup := by
  rw [naturalSBoxBytes_def]
  refine ((naturallyOrderedMordellPoints_nodup p c).filter _).map_on fun xy₁ h₁ xy₂ h₂ hmap ↦ ?_
  rw [List.mem_filter, decide_eq_true_iff, mem_naturallyOrderedMordellPoints_iff] at h₁ h₂
  have hv : xy₁.2.val = xy₂.2.val := by
    have h := congrArg ZMod.val hmap
    rwa [ZMod.val_natCast_of_lt h₁.2, ZMod.val_natCast_of_lt h₂.2] at h
  exact congrArg Subtype.val ((mordellAffineYEquiv p hp3 c).injective (ZMod.val_injective p hv) :
    (⟨xy₁, h₁.1⟩ : { xy : ZMod p × ZMod p // (mordellCurve p c).toAffine.Equation xy.1 xy.2 }) =
      ⟨xy₂, h₂.1⟩)
/-- On $p = 293, t = 2, S = 2589$, `alg1LiteralSBoxBytes` has length strictly less than $256$. -/
theorem alg1LiteralSBoxBytes_counterexample_293 :
    (alg1LiteralSBoxBytes 293 2 2589).length < 256 ∧
      (alg1LiteralSBoxBytes 293 2 2589).length ≠ 256 := by
  have hnd : (alg1LiteralSBoxBytes 293 2 2589).Nodup :=
    (naturalSBoxBytes_nodup (p := 293) (by norm_num) ((2589 + 2 : ℤ) : ZMod 293)).sublist
      (alg1LiteralSBoxBytes_sublist_naturalSBoxBytes (p := 293) (by norm_num) 2 2589)
  have hsub : (alg1LiteralSBoxBytes 293 2 2589).toFinset ⊆ Finset.univ.erase 146 := fun b hb ↦
    Finset.mem_erase.mpr ⟨fun hEq ↦ not_mem_alg1LiteralSBoxBytes_293
      (hEq ▸ List.mem_toFinset.mp hb), Finset.mem_univ b⟩
  have hlt : (alg1LiteralSBoxBytes 293 2 2589).length < 256 := by
    rw [← List.toFinset_card_of_nodup hnd]; have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard; omega
  exact ⟨hlt, Nat.ne_of_lt hlt⟩
/-- Surjectivity of `naturalSBoxBytes p c` onto `ZMod 256` for prime $p \ge 257$. -/
theorem mem_naturalSBoxBytes {p : ℕ} [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2)
    (c : ZMod p) (b : ZMod 256) : b ∈ naturalSBoxBytes p c := by
  rw [naturalSBoxBytes_def, List.mem_map]
  have hy_val : ((b.val : ZMod p)).val = b.val :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt b) (by omega))
  let pt := (mordellAffineYEquiv p hp3 c).symm (b.val : ZMod p)
  refine ⟨pt.1, ?_, by rw [mordellAffineYEquiv_symm_snd, hy_val, ZMod.natCast_zmod_val]⟩
  rw [List.mem_filter, decide_eq_true_iff, mordellAffineYEquiv_symm_snd, hy_val]
  exact ⟨mem_naturallyOrderedMordellPoints_iff.mpr pt.2, ZMod.val_lt b⟩
/-- Exact length $256$ of `naturalSBoxBytes p c` for prime $p \ge 257$, $p \equiv 2 \pmod{3}$. -/
theorem naturalSBoxBytes_length {p : ℕ} [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2)
    (c : ZMod p) : (naturalSBoxBytes p c).length = 256 := by
  have hu : (naturalSBoxBytes p c).toFinset = Finset.univ := by
    ext b; simp [mem_naturalSBoxBytes hp257 hp3 c b]
  rw [← List.toFinset_card_of_nodup (naturalSBoxBytes_nodup hp3 c), hu, Finset.card_univ, ZMod.card]
/-- Duplicate-freeness of `alg1SBoxBytes p t S` for prime $p \ge 257$, $p \equiv 2 \pmod{3}$. -/
theorem alg1SBoxBytes_nodup {p : ℕ} [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2)
    (t S : ℤ) : (alg1SBoxBytes p t S).Nodup := by
  rw [alg1SBoxBytes_eq_naturalSBoxBytes hp3 (by omega)]; exact naturalSBoxBytes_nodup hp3 _
/-- Surjectivity of `alg1SBoxBytes p t S` onto `ZMod 256` for prime $p \ge 257$. -/
theorem mem_alg1SBoxBytes {p : ℕ} [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2)
    (t S : ℤ) (b : ZMod 256) : b ∈ alg1SBoxBytes p t S := by
  rw [alg1SBoxBytes_eq_naturalSBoxBytes hp3 (by omega)]; exact mem_naturalSBoxBytes hp257 hp3 _ b
/-- Exact length $256$ of `alg1SBoxBytes p t S` for prime $p \ge 257$, $p \equiv 2 \pmod{3}$. -/
theorem alg1SBoxBytes_length {p : ℕ} [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2)
    (t S : ℤ) : (alg1SBoxBytes p t S).length = 256 := by
  rw [alg1SBoxBytes_eq_naturalSBoxBytes hp3 (by omega)]; exact naturalSBoxBytes_length hp257 hp3 _
/-- Bijective $8 \times 8$ substitution-box permutation $\zeta_{E_p}(p, t, S)$ on `ZMod 256`. -/
def mordellSBoxPerm (p : ℕ) [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t S : ℤ) :
    Equiv.Perm (ZMod 256) where
  toFun i := (alg1SBoxBytes p t S).get ⟨i.val, by
    rw [alg1SBoxBytes_length hp257 hp3]; exact ZMod.val_lt i⟩
  invFun b := ((alg1SBoxBytes p t S).idxOf b : ZMod 256)
  left_inv i := by
    dsimp only; rw [List.get_idxOf (alg1SBoxBytes_nodup hp257 hp3 _ _), ZMod.natCast_zmod_val]
  right_inv b := by
    dsimp only; have hmem := mem_alg1SBoxBytes hp257 hp3 t S b
    have hidx256 : (alg1SBoxBytes p t S).idxOf b < 256 := by
      have := List.idxOf_lt_length_of_mem hmem; rwa [alg1SBoxBytes_length hp257 hp3] at this
    simp only [ZMod.val_natCast_of_lt hidx256]; exact List.idxOf_get _
@[simp] lemma mordellSBoxPerm_apply (p : ℕ) [Fact p.Prime] (hp257 : 257 ≤ p) (hp3 : p % 3 = 2)
    (t S : ℤ) (i : ZMod 256) : mordellSBoxPerm p hp257 hp3 t S i =
      (alg1SBoxBytes p t S).get ⟨i.val, by
        rw [alg1SBoxBytes_length hp257 hp3]; exact ZMod.val_lt i⟩ := by rfl
@[simp] lemma mordellSBoxPerm_symm_apply (p : ℕ) [Fact p.Prime] (hp257 : 257 ≤ p)
    (hp3 : p % 3 = 2) (t S : ℤ) (b : ZMod 256) :
    (mordellSBoxPerm p hp257 hp3 t S).symm b = ((alg1SBoxBytes p t S).idxOf b : ZMod 256) := by rfl
/-- Characterization of `mordellSBoxPerm` evaluation via `getElem?` on `naturalSBoxBytes`. -/
theorem mordellSBoxPerm_eq_of_naturalSBoxBytes_getElem? {p : ℕ} [Fact p.Prime]
    (hp257 : 257 ≤ p) (hp3 : p % 3 = 2) (t S : ℤ) (i b : ZMod 256)
    (h : (naturalSBoxBytes p ((S + t : ℤ) : ZMod p))[i.val]? = some b) :
    mordellSBoxPerm p hp257 hp3 t S i = b := by
  rw [mordellSBoxPerm_apply]; have hlt : i.val < (alg1SBoxBytes p t S).length := by
    rw [alg1SBoxBytes_length hp257 hp3]; exact ZMod.val_lt i
  have h' : (alg1SBoxBytes p t S)[i.val]? = some b := by
    rwa [alg1SBoxBytes_eq_naturalSBoxBytes hp3 (by omega : p ≠ 2) t S]
  rw [List.getElem?_eq_getElem hlt] at h'; exact Option.some.inj h'

/-! ### Fiberwise Byte Extraction and Verification at $p = 1607, t = 182, S = 0$ -/
/-- Byte values in `ZMod 256` contributed at outer index $x$ by affine solutions below $256$. -/
def naturalSBoxFiber (p : ℕ) (c : ZMod p) (x : ℕ) : List (ZMod 256) :=
  ((naturalFiber p c x).filter fun xy ↦ decide (xy.2.val < 256)).map fun xy ↦ (xy.2.val : ZMod 256)
/-- Decomposition of `naturalSBoxBytes p c` over $x \in \{0, \dots, p - 1\}$. -/
theorem naturalSBoxBytes_eq_flatMap (p : ℕ) (c : ZMod p) :
    naturalSBoxBytes p c = (List.range p).flatMap (naturalSBoxFiber p c) := by
  rw [naturalSBoxBytes_def, naturallyOrderedMordellPoints_eq_flatMap]; unfold naturalSBoxFiber
  induction (List.range p) with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.filter_append, List.map_append, ih]
/-- Byte contribution `[0]` at $x$ when $0^2 = x^3 + c$ modulo a prime $p$. -/
theorem naturalSBoxFiber_of_zero_sq {p : ℕ} [Fact p.Prime] {c : ZMod p} {x : ℕ}
    (h0 : ((0 : ℕ) : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c) : naturalSBoxFiber p c x = [0] := by
  unfold naturalSBoxFiber; rw [naturalFiber_of_zero_sq h0]; simp [ZMod.val_zero]
/-- Byte contribution at $x$ when $y \in \{1, \dots, (p - 1) / 2\}$ solves $y^2 = x^3 + c$. -/
theorem naturalSBoxFiber_of_pos_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p} {x y : ℕ}
    (hy0 : 1 ≤ y) (hy : y ≤ (p - 1) / 2) (hsq : (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + c) :
    naturalSBoxFiber p c x = (if y < 256 then [(y : ZMod 256)] else []) ++
        (if p - y < 256 then [((p - y : ℕ) : ZMod 256)] else []) := by
  have := odd_prime_half hp2; unfold naturalSBoxFiber; rw [naturalFiber_of_pos_sq hp2 hy0 hy hsq]
  have hv1 : (y : ZMod p).val = y := ZMod.val_natCast_of_lt (by omega)
  have hv2 : ((p - y : ℕ) : ZMod p).val = p - y := ZMod.val_natCast_of_lt (by omega)
  by_cases h1 : y < 256 <;> by_cases h2 : p - y < 256 <;>
    simp only [List.filter_cons, List.filter_nil, hv1, hv2, h1, h2, ↓reduceIte, decide_true,
      decide_false, Bool.false_eq_true, List.map_cons, List.map_nil, List.nil_append,
      List.append_nil, List.cons_append]
/-- Empty byte contribution at $x$ when $x^3 + c$ is a non-residue modulo an odd prime $p$. -/
theorem naturalSBoxFiber_of_forall_sq_ne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {c : ZMod p} {x : ℕ}
    (hne : ∀ z : ZMod p, z ^ 2 ≠ (x : ZMod p) ^ 3 + c) : naturalSBoxFiber p c x = [] := by
  unfold naturalSBoxFiber; rw [naturalFiber_of_forall_ne hp2 fun y _ ↦ hne (y : ZMod p)]; rfl
/-- Primality of $p = 1607$. -/
theorem prime_1607 : Nat.Prime 1607 := by norm_num
/-- Scoped `Fact` instance for `Nat.Prime 1607`. -/
scoped instance instFactPrime1607 : Fact (Nat.Prime 1607) := ⟨prime_1607⟩
/-- Congruence $1607 \equiv 2 \pmod{3}$. -/
theorem mod_three_1607 : 1607 % 3 = 2 := by norm_num
/-- Leading three substitution-box outputs $(220, 161, 91)$ of $\zeta_{E_{1607}}(1607, 182, 0)$. -/
theorem mordellSBoxPerm_1607_leading_entries :
    mordellSBoxPerm 1607 (by norm_num) mod_three_1607 182 0 0 = 220 ∧
      mordellSBoxPerm 1607 (by norm_num) mod_three_1607 182 0 1 = 161 ∧
      mordellSBoxPerm 1607 (by norm_num) mod_three_1607 182 0 2 = 91 := by
  have hfib (x y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 803) (hsq : (y : ZMod 1607) ^ 2 = ↑x ^ 3 + 182) :=
    naturalSBoxFiber_of_pos_sq (p := 1607) (by norm_num) h1 h2 hsq
  have hf0 := hfib 0 372 (by norm_num) (by norm_num) (by norm_num; rfl)
  have hf1 : naturalSBoxFiber 1607 182 1 = [] := by
    refine naturalSBoxFiber_of_forall_sq_ne (p := 1607) (by norm_num) fun z ↦ ?_
    have hpow : (((183 : ZMod 1607) ^ 11) ^ 73) = -1 := by
      have s1 : (183 : ZMod 1607) ^ 11 = 15 := rfl; have s2 : (15 : ZMod 1607) ^ 9 = 1509 := rfl
      rw [s1, show (73 : ℕ) = 9 * 8 + 1 by norm_num, pow_add, pow_one, pow_mul, s2]; rfl
    exact not_sq_eq_of_pow_mul (a := 11) (b := 73) (by norm_num) (by norm_num) (by norm_num) hpow z
  have hf2 := hfib 2 220 (by norm_num) (by norm_num) (by norm_num; rfl)
  have hf3 := hfib 3 161 (by norm_num) (by norm_num) (by norm_num; rfl)
  have hf4 := hfib 4 91 (by norm_num) (by norm_num) (by norm_num; rfl)
  have hrest : naturalSBoxBytes 1607 ((0 + 182 : ℤ) : ZMod 1607) =
      220 :: 161 :: 91 :: ((List.range 1602).map (· + 5)).flatMap (naturalSBoxFiber 1607 182) := by
    rw [show ((0 + 182 : ℤ) : ZMod 1607) = 182 from rfl, naturalSBoxBytes_eq_flatMap,
      show List.range 1607 = [0, 1, 2, 3, 4] ++ (List.range 1602).map (· + 5) from
        range_split 5 1602, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, hf0, hf1, hf2, hf3, hf4]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> (apply mordellSBoxPerm_eq_of_naturalSBoxBytes_getElem?; rw [hrest]; rfl)

end Papers.arxiv_2003_03394
