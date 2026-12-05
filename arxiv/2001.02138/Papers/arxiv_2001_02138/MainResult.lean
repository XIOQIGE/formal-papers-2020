module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Sum, "A note on the action of the
   primitive Milnor operations on the Dickson invariants", arXiv:2001.02138 (v5),
   https://arxiv.org/abs/2001.02138. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_02138.DicksonBrackets
public import Papers.arxiv_2001_02138.SteenrodAction
public import Papers.arxiv_2001_02138.SteenrodAlgebra

/-!
# Action of the Primitive Milnor Operations on the Dickson Invariants

This module bridges the Milnor basis of the mod-$p$ Steenrod algebra $\mathcal{A}(p)$
(`Papers.arxiv_2001_02138.SteenrodAlgebra`) with its Cartan module action on the polynomial
algebra $P_n = \mathbb{F}_p[X_0, \dots, X_{n-1}]$ (`Papers.arxiv_2001_02138.SteenrodAction`) and
proves all main theorems, propositions, and corollaries of Section 2 of Nguyen Sum, *A note on the
action of the primitive Milnor operations on the Dickson invariants* (`arXiv:2001.02138v5`).

## Main declarations

* `Papers.arxiv_2001_02138.steenrodAlgAction`,
  `Papers.arxiv_2001_02138.steenrodAlgFixedPointsAction`: $\mathbb{F}_p$-linear action of
  $\mathcal{A}(p)$ on $P_n$ and $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$ identifying `stPrimitive p i`,
  `stMilnor p R`, `steenrodP p k`, and `steenrodSq k` with their polynomial operators.
* `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonBracket`,
  `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonL`,
  `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonLSub`: action of the derivation
  $St^{\Delta_i}$ ($i \ge 1$) on bracket determinants $[e_0, \dots, e_{n-1}]$, the Moore
  determinant $L_n$, and the numerators $L_{n, s}$.
* `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ`: **Theorem 2.2**,
  $$St^{\Delta_i}(Q_{n, s}) = (-1)^n Q_{n, 0} (P_{n, i, s}^p + R_{n, i}^p Q_{n, s})$$
  for all primes $p$, $0 \le s < n$, and $i \ge 1$, together with the $p = 2$ specialization
  `stPrimitiveAction_dicksonQ_two` and the inherited invariant-subalgebra formulation
  `stPrimitiveFixedPointsAction_dicksonQ`.
* `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ_of_le_vars`: **Proposition 2.3**
  (Smith–Switzer–Wilkerson) for $1 \le i \le n$.
* `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ_eq_bracket`: **Theorem 2.5**
  (Sum) expressing $St^{\Delta_i}(Q_{n, s})$ as
  $(-1)^n [0, 1, \dots, \hat{s}, \dots, n - 1, i] L_n^{p - 2}$.
* `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ_add_one`,
  `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ_add_two`: **Corollary 2.6** for
  $i = n + 1$ and $i = n + 2$.
* `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ_add_three`: **Corollary 2.7** for
  $i = n + 3$.
* `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ_zero_pow_mul`,
  `Papers.arxiv_2001_02138.stPrimitiveAction_dicksonQ_zero_pow_mul_mem_ker`: **Corollary 2.8**,
  $$St^{\Delta_i}(Q_{n, 0}^{p - 1} Q_{n, s}) = (-1)^n Q_{n, 0}^p P_{n, i, s}^p
    \in \ker(St^{\Delta_i}).$$

## Source correspondence

* `main.tex` (`arXiv:2001.02138v5`), Section 1 (lines 46–59) and Section 2 (lines 85–216):
  Theorem 2.2, Proposition 2.3, Theorem 2.5, and Corollaries 2.6, 2.7, and 2.8.
-/

@[expose] public section

namespace Papers.arxiv_2001_02138

/-! ### 1. Action of $\mathcal{A}(p)$ on $P_n$ and $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$ -/

section SteenrodAlgebraModule

/-- $\mathbb{F}_p$-linear action of the mod-$p$ Steenrod algebra $\mathcal{A}(p)$ on the
polynomial algebra $P_n = \mathbb{F}_p[X_0, \dots, X_{n-1}]$ (concentrated in even degrees, so
Milnor basis elements $b_{(E, R)}$ with $E \neq \emptyset$ act by $0$ while $b_{(\emptyset, R)} =
St^R$ acts by `stMilnorAction p n R`). -/
noncomputable def steenrodAlgAction (p n : ℕ) :
    SteenrodAlgebra p →ₗ[ZMod p]
      (MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p)) :=
  by
    classical
    exact
      (Finsupp.lsum (ZMod p) (R := ZMod p) (M := ZMod p)
        (N := MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p))
        fun I : MilnorBasisIdx p ↦
          (LinearMap.ringLmapEquivSelf (ZMod p) (ZMod p)
            (MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p))).symm
            (if I.1.1 = ∅ then stMilnorAction p n I.2 else 0)).comp
      (SteenrodAlgebra.toFinsuppLinearEquiv p).toLinearMap

/-- Evaluation of `steenrodAlgAction` on a pure Milnor basis element $b_{(\emptyset, R)}$. -/
@[grind =]
theorem steenrodAlgAction_milnorBasis_empty (p n : ℕ)
    (hE : p = 2 → (∅ : Finset ℕ) = ∅) (R : MilnorSeq) :
    steenrodAlgAction p n (milnorBasis p (⟨∅, hE⟩, R)) = stMilnorAction p n R := by
  classical
  change (Finsupp.lsum (ZMod p) (R := ZMod p) (M := ZMod p)
    (N := MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p)) _
    (Finsupp.single ((⟨∅, hE⟩, R) : MilnorBasisIdx p) 1)) = _
  rw [Finsupp.lsum_single, LinearMap.ringLmapEquivSelf_symm_apply]
  simp

/-- Evaluation of `steenrodAlgAction` on a Milnor basis element with $E \neq \emptyset$. -/
theorem steenrodAlgAction_milnorBasis_of_ne (p n : ℕ) {E : MilnorExtIdx p}
    (hE : E.1 ≠ ∅) (R : MilnorSeq) :
    steenrodAlgAction p n (milnorBasis p (E, R)) = 0 := by
  classical
  change (Finsupp.lsum (ZMod p) (R := ZMod p) (M := ZMod p)
    (N := MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p)) _
    (Finsupp.single ((E, R) : MilnorBasisIdx p) 1)) = _
  rw [Finsupp.lsum_single, LinearMap.ringLmapEquivSelf_symm_apply]
  simp [hE]

/-- Bridge theorem: `stMilnor p R` acts on $P_n$ as `stMilnorAction p n R`. -/
@[simp, grind =]
theorem steenrodAlgAction_stMilnor (p n : ℕ) (R : MilnorSeq) :
    steenrodAlgAction p n (stMilnor p R) = stMilnorAction p n R :=
  steenrodAlgAction_milnorBasis_empty p n (fun _ ↦ rfl) R

/-- Bridge theorem: `stMilnorList p L` acts on $P_n$ as `stMilnorAction p n (milnorSeqOfList L)`. -/
@[simp, grind =]
theorem steenrodAlgAction_stMilnorList (p n : ℕ) (L : List ℕ) :
    steenrodAlgAction p n (stMilnorList p L) = stMilnorAction p n (milnorSeqOfList L) :=
  steenrodAlgAction_stMilnor p n (milnorSeqOfList L)

/-- Bridge theorem: `steenrodP p k` acts on $P_n$ as `steenrodPAction p n k`. -/
@[simp, grind =]
theorem steenrodAlgAction_steenrodP (p n k : ℕ) :
    steenrodAlgAction p n (steenrodP p k) = steenrodPAction p n k :=
  steenrodAlgAction_stMilnor p n (Finsupp.single 1 k)

/-- Bridge theorem: `steenrodSq k` acts on $\mathbb{F}_2[X_0, \dots, X_{n-1}]$ as
`steenrodSqAction n k`. -/
@[simp, grind =]
theorem steenrodAlgAction_steenrodSq (n k : ℕ) :
    steenrodAlgAction 2 n (steenrodSq k) = steenrodSqAction n k :=
  steenrodAlgAction_steenrodP 2 n k

/-- Bridge theorem: the primitive element `stPrimitive p i` in $\mathcal{A}(p)$ acts on $P_n$ as
`stPrimitiveAction p n i`. -/
@[simp, grind =]
theorem steenrodAlgAction_stPrimitive (p n i : ℕ) :
    steenrodAlgAction p n (stPrimitive p i) = stPrimitiveAction p n i :=
  steenrodAlgAction_stMilnor p n (deltaSeq i)

/-- At $p = 2$, the Bockstein $\beta = Sq^1$ acts on $P_n$ as `steenrodSqAction n 1`. -/
@[grind =]
theorem steenrodAlgAction_bocksteinOp_two (n : ℕ) :
    steenrodAlgAction 2 n (bocksteinOp 2) = steenrodSqAction n 1 := by
  rw [bocksteinOp_two, steenrodAlgAction_steenrodSq]

/-- At odd primes $p \neq 2$, the Bockstein $\beta$ acts trivially on the even-graded polynomial
algebra $P_n$. -/
theorem steenrodAlgAction_bocksteinOp_of_ne_two {p : ℕ} (hp2 : p ≠ 2) (n : ℕ) :
    steenrodAlgAction p n (bocksteinOp p) = 0 := by
  rw [bocksteinOp_def, dite_eq_right hp2]
  exact steenrodAlgAction_milnorBasis_of_ne p n (Finset.singleton_ne_empty 0) 0

/-- The $\mathcal{A}(p)$-action on $P_n$ preserves the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant
subalgebra $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem steenrodAlgAction_mem_generalLinear_fixedPoints (p n : ℕ) [Fact p.Prime]
    (x : SteenrodAlgebra p) {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    steenrodAlgAction p n x f ∈
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := by
  classical
  rcases x with ⟨xc⟩
  induction xc using Finsupp.induction_linear with
  | zero =>
    rw [SteenrodAlgebra.mk_zero, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | add u v ihu ihv =>
    rw [SteenrodAlgebra.mk_add, map_add, LinearMap.add_apply]
    exact add_mem ihu ihv
  | single I c =>
    have hsingle : SteenrodAlgebra.mk (Finsupp.single I c) = c • milnorBasis p I := by
      rw [milnorBasis_apply, SteenrodAlgebra.smul_single, mul_one]; rfl
    rw [hsingle, map_smul, LinearMap.smul_apply]
    refine Subalgebra.smul_mem _ ?_ c
    rcases I with ⟨E, R⟩
    by_cases hE : E.1 = ∅
    · have hE_eq : E = ⟨∅, fun _ ↦ rfl⟩ := Subtype.ext hE
      subst hE_eq
      rw [steenrodAlgAction_milnorBasis_empty]
      exact stMilnorAction_mem_generalLinear_fixedPoints p n R hf
    · rw [steenrodAlgAction_milnorBasis_of_ne p n hE, LinearMap.zero_apply]
      exact zero_mem _

/-- The inherited $\mathbb{F}_p$-linear action of $\mathcal{A}(p)$ on the invariant subalgebra
$P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
noncomputable def steenrodAlgFixedPointsAction (p n : ℕ) [Fact p.Prime]
    (x : SteenrodAlgebra p) :
    FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) →ₗ[ZMod p]
      FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) where
  toFun f :=
    ⟨steenrodAlgAction p n x f.1, steenrodAlgAction_mem_generalLinear_fixedPoints p n x f.2⟩
  map_add' f g := Subtype.ext (map_add (steenrodAlgAction p n x) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (steenrodAlgAction p n x) c f.1)

/-- On $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$, `stPrimitive p i` acts as
`stPrimitiveFixedPointsAction p n i`. -/
@[simp, grind =]
theorem steenrodAlgFixedPointsAction_stPrimitive (p n i : ℕ) [Fact p.Prime] :
    steenrodAlgFixedPointsAction p n (stPrimitive p i) = stPrimitiveFixedPointsAction p n i := by
  ext f m; simp [steenrodAlgFixedPointsAction]

end SteenrodAlgebraModule

/-! ### 2. Action of $St^{\Delta_i}$ on Bracket Determinants, $L_n$, and $L_{n, s}$ -/

section BracketDerivation

private lemma derivation_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq ι] (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ r ∈ s, f r) = ∑ r ∈ s, (∏ r' ∈ s.erase r, f r') * D (f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hra : r ≠ a := fun h ↦ ha (h ▸ hr)
    rw [Finset.erase_insert_of_ne hra.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

private lemma derivation_det {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (D : Derivation R A A) (M : Matrix (Fin n) (Fin n) A) :
    D M.det = ∑ r : Fin n, (M.updateRow r (fun j ↦ D (M r j))).det := by
  rw [← Matrix.det_transpose M, Matrix.det_apply, map_sum]
  dsimp only [Matrix.transpose_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      D (Equiv.Perm.sign σ • ∏ r : Fin n, M r (σ r)) =
        ∑ r : Fin n,
          Equiv.Perm.sign σ •
            ∏ r' : Fin n, (M.updateRow r (fun j ↦ D (M r j))) r' (σ r') := fun σ ↦ by
    rw [Units.smul_def, map_zsmul, derivation_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Units.smul_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      Matrix.updateRow_self]
    congr 1
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun r' hr' ↦ ?_
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hr')]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.det_transpose (M.updateRow r _), Matrix.det_apply]
  dsimp only [Matrix.transpose_apply]

private lemma stPrimitiveAction_X_pow_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ)
    {i : ℕ} (hi : 1 ≤ i) (j : Fin n) (e : ℕ) :
    stPrimitiveAction p n i ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e)) =
      if e = 0 then MvPolynomial.X j ^ (p ^ i) else 0 := by
  rw [stPrimitiveAction_pow hi, stPrimitiveAction_X hi]
  by_cases he : e = 0
  · subst he; simp
  · rw [ite_eq_right he]
    have hdiv : p ∣ p ^ e := dvd_pow_self p he
    have hcast : ((p ^ e : ℕ) : ZMod p) = 0 := by
      rcases hdiv with ⟨m, hm⟩
      rw [hm, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
    rw [hcast, zero_smul]

/-- **Derivation formula for primitive Steenrod–Milnor operations on bracket determinants**:
for $i \ge 1$ and any exponent tuple $e : \mathrm{Fin}\,n \to \mathbb{N}$,
$$St^{\Delta_i}([e_0, \dots, e_{n-1}]) =
  \sum_{r : \mathrm{Fin}\,n,\; e_r = 0} [e_0, \dots, i, \dots, e_{n-1}].$$ -/
theorem stPrimitiveAction_dicksonBracket (p : ℕ) [Fact p.Prime] {n i : ℕ} (hi : 1 ≤ i)
    (e : Fin n → ℕ) :
    stPrimitiveAction p n i (dicksonBracket p e) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ e r = 0),
        dicksonBracket p (Function.update e r i) := by
  rw [← stPrimitiveDerivation_apply p n hi, dicksonBracket_def,
    derivation_det (stPrimitiveDerivation p n hi)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases her : e r = 0
  · rw [ite_eq_left her, dicksonBracket_def]
    congr 1; refine Matrix.ext fun r' j ↦ ?_
    by_cases hrr' : r' = r
    · subst hrr'
      rw [Matrix.updateRow_self, stPrimitiveDerivation_apply, dicksonMatrix_apply,
        stPrimitiveAction_X_pow_prime_pow p n hi j (e r'), ite_eq_left her, dicksonMatrix_apply,
        Function.update_self]
    · simp [hrr']
  · rw [ite_eq_right her]
    refine Matrix.det_eq_zero_of_row_eq_zero r fun j ↦ ?_
    simp only [Matrix.updateRow_self, stPrimitiveDerivation_apply, dicksonMatrix_apply,
      stPrimitiveAction_X_pow_prime_pow p n hi j (e r), ite_eq_right her]

/-- Action of $St^{\Delta_i}$ ($i \ge 1$) on the Moore determinant $L_n$ for $n > 0$:
$$St^{\Delta_i}(L_n) = (-1)^{n - 1} [1, 2, \dots, n - 1, i].$$ -/
theorem stPrimitiveAction_dicksonL (p : ℕ) [Fact p.Prime] {n i : ℕ} (hn : 0 < n) (hi : 1 ≤ i) :
    stPrimitiveAction p n i (dicksonL p n) =
      (-1) ^ (n - 1) * dicksonBracket p (omitAppendSeq n 0 i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [dicksonL_def, stPrimitiveAction_dicksonBracket p hi]
  have hfilt : Finset.univ.filter (fun r : Fin (m + 1) ↦ (r : ℕ) = 0) = {0} := by
    ext r; simp
  rw [hfilt, Finset.sum_singleton]
  let σ : Equiv.Perm (Fin (m + 1)) := (Fin.last m).cycleRange.symm
  have hcomp : Function.update (fun r : Fin (m + 1) ↦ (r : ℕ)) 0 i =
      omitAppendSeq (m + 1) 0 i ∘ σ := by
    ext r
    change Function.update (fun r : Fin (m + 1) ↦ (r : ℕ)) 0 i r =
      omitAppendSeq (m + 1) 0 i ((Fin.last m).cycleRange.symm r)
    by_cases hr0 : r = 0
    · subst hr0
      rw [Function.update_self, Fin.cycleRange_symm_zero, omitAppendSeq_def]
      simp
    · rw [Function.update_of_ne hr0]
      have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
      let j' : Fin (m + 1) := ⟨(r : ℕ) - 1, by omega⟩
      have hj'_lt : j' < Fin.last m := by
        change (j' : ℕ) < m; dsimp [j']; omega
      have hcyc : (Fin.last m).cycleRange j' = r :=
        Fin.ext (by rw [Fin.coe_cycleRange_of_lt hj'_lt]; dsimp [j']; omega)
      have hsymm : (Fin.last m).cycleRange.symm r = j' :=
        (Fin.last m).cycleRange.injective (by rw [Equiv.apply_symm_apply, hcyc])
      rw [hsymm, omitAppendSeq_def]
      have hj'_ne : (j' : ℕ) ≠ m := by dsimp [j']; omega
      simp only [Nat.add_sub_cancel, ite_eq_right hj'_ne, ite_eq_right (Nat.not_lt_zero _)]
      dsimp [j']; omega
  rw [hcomp, dicksonBracket_comp_equiv]
  change Equiv.Perm.sign ((Fin.last m).cycleRange⁻¹) •
      dicksonBracket p (omitAppendSeq (m + 1) 0 i) =
    (-1) ^ (m + 1 - 1) * dicksonBracket p (omitAppendSeq (m + 1) 0 i)
  rw [map_inv, Fin.sign_cycleRange, Fin.val_last, Nat.add_sub_cancel,
    ← inv_pow, show (-1 : ℤˣ)⁻¹ = -1 by decide, Units.smul_def, zsmul_eq_mul]
  push_cast; rfl

/-- Action of $St^{\Delta_i}$ ($i \ge 1$) on the Moore determinant in terms of $R_{n, i}$ and
$Q_{n, 0}$ for $n > 0$:
$$St^{\Delta_i}(L_n) = (-1)^{n - 1} R_{n, i}^p Q_{n, 0} L_n.$$ -/
theorem stPrimitiveAction_dicksonL_eq_mul (p : ℕ) [Fact p.Prime] {n i : ℕ} (hn : 0 < n)
    (hi : 1 ≤ i) :
    stPrimitiveAction p n i (dicksonL p n) =
      (-1) ^ (n - 1) * dicksonR p n i ^ p * dicksonQ p n 0 * dicksonL p n := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [stPrimitiveAction_dicksonL p hn hi,
    dicksonBracket_omitAppendSeq_zero_eq_pow p hn hi,
    ← dicksonQuot_mul_dicksonL p (omitAppendSeq n (n - 1) (i - 1)),
    ← dicksonR_of_pos p hn i, mul_pow]
  calc (-1) ^ (n - 1) * (dicksonR p n i ^ p * dicksonL p n ^ p)
      = (-1) ^ (n - 1) * dicksonR p n i ^ p * (dicksonL p n ^ (p - 1) * dicksonL p n) := by
        rw [← pow_succ, Nat.sub_add_cancel hp]; ring
    _ = (-1) ^ (n - 1) * dicksonR p n i ^ p * dicksonQ p n 0 * dicksonL p n := by
        rw [dicksonQ_zero p hn]; ring

private lemma neg_pow_prime (p : ℕ) [Fact p.Prime] {n : ℕ}
    (x : MvPolynomial (Fin n) (ZMod p)) : (-x) ^ p = -(x ^ p) := by
  rw [neg_eq_neg_one_mul, mul_pow]
  have h : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ p = -1 := by
    rw [← map_one (algebraMap (ZMod p) _), ← map_neg, ← map_pow, ZMod.pow_card]
  rw [h, neg_one_mul]

/-- Action of $St^{\Delta_i}$ ($i \ge 1$) on the Dickson numerator $L_{n, s}$ ($0 \le s < n$):
$$St^{\Delta_i}(L_{n, s}) = (-1)^n P_{n, i, s}^p Q_{n, 0} L_n.$$ -/
theorem stPrimitiveAction_dicksonLSub (p : ℕ) [Fact p.Prime] {n s i : ℕ} (hs : s < n)
    (hi : 1 ≤ i) :
    stPrimitiveAction p n i (dicksonLSub p n s) =
      (-1) ^ n * dicksonP p n i s ^ p * dicksonQ p n 0 * dicksonL p n := by
  have hp : p.Prime := Fact.out
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs₀
  · rw [dicksonL_zero p n, stPrimitiveAction_pow hi,
      CharP.cast_eq_zero (ZMod p) p, zero_smul, dicksonP_zero_right,
      zero_pow hp.ne_zero, mul_zero, zero_mul, zero_mul]
  · have hn : 0 < n := Nat.zero_lt_of_lt hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [dicksonLSub_of_le p hs.le, stPrimitiveAction_dicksonBracket p hi]
    let e : Fin (m + 1) → ℕ :=
      fun r ↦ ((⟨s, Nat.lt_succ_of_le hs.le⟩ : Fin (m + 1 + 1)).succAbove r : ℕ)
    have he0 : e 0 = 0 := by
      change ((⟨s, Nat.lt_succ_of_le hs.le⟩ : Fin (m + 1 + 1)).succAbove (0 : Fin (m + 1)) : ℕ) = 0
      rw [Fin.succAbove_of_castSucc_lt _ _ hs₀, Fin.val_castSucc]; rfl
    have hfilt : Finset.univ.filter (fun r : Fin (m + 1) ↦ e r = 0) = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ he0⟩
      dsimp [e] at hr
      by_cases hlt : r.castSucc < (⟨s, Nat.lt_succ_of_le hs.le⟩ : Fin (m + 1 + 1))
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc] at hr
        exact Fin.ext hr
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt), Fin.val_succ] at hr
        omega
    rw [hfilt, Finset.sum_singleton]
    let σ : Equiv.Perm (Fin (m + 1)) := (Fin.last m).cycleRange.symm
    let e' : Fin (m + 1) → ℕ := fun r ↦ omitAppendSeq (m + 1) (s - 1) (i - 1) r + 1
    have hcomp : Function.update e 0 i = e' ∘ σ := by
      ext r
      change Function.update e 0 i r = e' ((Fin.last m).cycleRange.symm r)
      by_cases hr0 : r = 0
      · subst hr0
        rw [Function.update_self, Fin.cycleRange_symm_zero]
        dsimp [e']
        simp only [omitAppendSeq_def]
        simp; omega
      · rw [Function.update_of_ne hr0]
        have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hr0 (Fin.ext h))
        let j' : Fin (m + 1) := ⟨(r : ℕ) - 1, by omega⟩
        have hj'_lt : j' < Fin.last m := by
          change (j' : ℕ) < m; dsimp [j']; omega
        have hcyc : (Fin.last m).cycleRange j' = r :=
          Fin.ext (by rw [Fin.coe_cycleRange_of_lt hj'_lt]; dsimp [j']; omega)
        have hsymm : (Fin.last m).cycleRange.symm r = j' :=
          (Fin.last m).cycleRange.injective (by rw [Equiv.apply_symm_apply, hcyc])
        rw [hsymm]
        dsimp [e, e']
        simp only [omitAppendSeq_def, Nat.add_sub_cancel]
        have hj'_ne : (j' : ℕ) ≠ m := by dsimp [j']; omega
        simp only [ite_eq_right hj'_ne]
        by_cases hrs : (r : ℕ) < s
        · have hlt : r.castSucc < (⟨s, Nat.lt_succ_of_le hs.le⟩ : Fin (m + 1 + 1)) := hrs
          have hj'_lt_s : (j' : ℕ) < s - 1 := by dsimp [j']; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt, ite_eq_left hj'_lt_s, Fin.val_castSucc]
          dsimp [j']; omega
        · have hge : (⟨s, Nat.lt_succ_of_le hs.le⟩ : Fin (m + 1 + 1)) ≤ r.castSucc :=
            not_lt.mp hrs
          have hj'_ge_s : ¬(j' : ℕ) < s - 1 := by dsimp [j']; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge, ite_eq_right hj'_ge_s, Fin.val_succ]
          dsimp [j']; omega
    rw [hcomp, dicksonBracket_comp_equiv]
    change Equiv.Perm.sign ((Fin.last m).cycleRange⁻¹) • dicksonBracket p e' =
      (-1) ^ (m + 1) * dicksonP p (m + 1) i s ^ p * dicksonQ p (m + 1) 0 * dicksonL p (m + 1)
    rw [map_inv, Fin.sign_cycleRange, Fin.val_last,
      ← inv_pow, show (-1 : ℤˣ)⁻¹ = -1 by decide, Units.smul_def, zsmul_eq_mul]
    push_cast
    change (-1) ^ m * dicksonBracket p (fun r ↦ omitAppendSeq (m + 1) (s - 1) (i - 1) r + 1) = _
    have hq : dicksonQuot p (omitAppendSeq (m + 1) (s - 1) (i - 1)) = -dicksonP p (m + 1) i s := by
      rw [dicksonP_of_pos p hs₀ hs, neg_neg]
    rw [← dicksonBracket_pow_prime,
      ← dicksonQuot_mul_dicksonL p (omitAppendSeq (m + 1) (s - 1) (i - 1)),
      hq, mul_pow, neg_pow_prime]
    calc (-1) ^ m * (-(dicksonP p (m + 1) i s ^ p) * dicksonL p (m + 1) ^ p)
        = (-1) ^ (m + 1) * dicksonP p (m + 1) i s ^ p *
            (dicksonL p (m + 1) ^ (p - 1) * dicksonL p (m + 1)) := by
          rw [pow_succ (-1) m, ← pow_succ (dicksonL p (m + 1)),
            Nat.sub_add_cancel hp.one_lt.le]; ring
      _ = (-1) ^ (m + 1) * dicksonP p (m + 1) i s ^ p *
            dicksonQ p (m + 1) 0 * dicksonL p (m + 1) := by
          rw [dicksonQ_zero p hn]; ring

end BracketDerivation

/-! ### 3. Main Results (Theorem 2.2, Proposition 2.3, Theorem 2.5, Corollaries 2.6–2.8) -/

section MainTheorems

private lemma neg_one_pow_sub_one_eq_neg {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) :
    (-1 : R) ^ (n - 1) = -((-1 : R) ^ n) := by
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_rhs => rw [hn1, pow_succ]
  ring

/-- **Main Result (Theorem 2.2 of `arXiv:2001.02138v5`, `main.tex` lines 85–91)**: for every
prime $p$, $0 \le s < n$, and $i \ge 1$,
$$St^{\Delta_i}(Q_{n, s}) = (-1)^n Q_{n, 0} \bigl(P_{n, i, s}^p + R_{n, i}^p Q_{n, s}\bigr).$$ -/
theorem stPrimitiveAction_dicksonQ (p : ℕ) [Fact p.Prime] {n s i : ℕ} (hs : s < n)
    (hi : 1 ≤ i) :
    stPrimitiveAction p n i (dicksonQ p n (s : ℤ)) =
      (-1) ^ n * dicksonQ p n 0 *
        (dicksonP p n i s ^ p + dicksonR p n i ^ p * dicksonQ p n (s : ℤ)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hs
  apply mul_right_cancel₀ (dicksonL_ne_zero p n)
  have hleib := congrArg (stPrimitiveAction p n i) (dicksonQ_natCast_mul_dicksonL p hs)
  rw [stPrimitiveAction_mul hi, stPrimitiveAction_dicksonLSub p hs hi,
    stPrimitiveAction_dicksonL_eq_mul p hn hi] at hleib
  have hsub : stPrimitiveAction p n i (dicksonQ p n (s : ℤ)) * dicksonL p n =
      (-1) ^ n * dicksonP p n i s ^ p * dicksonQ p n 0 * dicksonL p n -
        dicksonQ p n (s : ℤ) *
          ((-1) ^ (n - 1) * dicksonR p n i ^ p * dicksonQ p n 0 * dicksonL p n) :=
    eq_sub_of_add_eq hleib
  rw [hsub, neg_one_pow_sub_one_eq_neg hn]; ring

/-- **Theorem 2.2 at $p = 2$**: over $\mathbb{F}_2$,
$St^{\Delta_i}(Q_{n, s}) = (-1)^n Q_{n, 0} (P_{n, i, s}^2 + R_{n, i}^2 Q_{n, s})$. -/
theorem stPrimitiveAction_dicksonQ_two {n s i : ℕ} (hs : s < n) (hi : 1 ≤ i) :
    stPrimitiveAction 2 n i (dicksonQ 2 n (s : ℤ)) =
      (-1) ^ n * dicksonQ 2 n 0 *
        (dicksonP 2 n i s ^ 2 + dicksonR 2 n i ^ 2 * dicksonQ 2 n (s : ℤ)) :=
  stPrimitiveAction_dicksonQ 2 hs hi

/-- **Theorem 2.2 at $s = 0$**: for every prime $p$, $n > 0$, and $i \ge 1$,
$St^{\Delta_i}(Q_{n, 0}) = (-1)^n R_{n, i}^p Q_{n, 0}^2$. -/
theorem stPrimitiveAction_dicksonQ_zero (p : ℕ) [Fact p.Prime] {n i : ℕ} (hn : 0 < n)
    (hi : 1 ≤ i) :
    stPrimitiveAction p n i (dicksonQ p n 0) =
      (-1) ^ n * dicksonR p n i ^ p * dicksonQ p n 0 ^ 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h := stPrimitiveAction_dicksonQ p hn hi
  push_cast at h
  rw [h, dicksonP_zero_right, zero_pow hp, zero_add]; ring

/-- Inherited formulation of **Theorem 2.2** inside the $\mathrm{GL}_n(\mathbb{F}_p)$-invariant
subalgebra $P_n^{\mathrm{GL}_n(\mathbb{F}_p)}$. -/
theorem stPrimitiveFixedPointsAction_dicksonQ (p : ℕ) [Fact p.Prime] {n s i : ℕ} (hs : s < n)
    (hi : 1 ≤ i) :
    stPrimitiveFixedPointsAction p n i
        ⟨dicksonQ p n (s : ℤ), dicksonQ_mem_generalLinear_fixedPoints p n (s : ℤ)⟩ =
      ⟨(-1) ^ n * dicksonQ p n 0 *
        (dicksonP p n i s ^ p + dicksonR p n i ^ p * dicksonQ p n (s : ℤ)),
       mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
         (dicksonQ_mem_generalLinear_fixedPoints p n 0)) (add_mem (pow_mem
         (dicksonP_mem_generalLinear_fixedPoints p n i s) _) (mul_mem (pow_mem
         (dicksonR_mem_generalLinear_fixedPoints p n i) _)
         (dicksonQ_mem_generalLinear_fixedPoints p n (s : ℤ))))⟩ := by
  exact Subtype.ext (stPrimitiveAction_dicksonQ p hs hi)

/-- **Smith–Switzer–Wilkerson Formula (Proposition 2.3 of `arXiv:2001.02138v5`, `main.tex`
lines 98–102)**: for $0 \le s < n$ and $1 \le i \le n$,
$$St^{\Delta_i}(Q_{n, s}) = \begin{cases}
  (-1)^{s - 1} Q_{n, 0}, & i = s > 0, \\
  (-1)^n Q_{n, 0} Q_{n, s}, & i = n, \\
  0, & \text{otherwise.}
\end{cases}$$ -/
theorem stPrimitiveAction_dicksonQ_of_le_vars (p : ℕ) [Fact p.Prime] {n s i : ℕ} (hs : s < n)
    (hi₀ : 1 ≤ i) (hi : i ≤ n) :
    stPrimitiveAction p n i (dicksonQ p n (s : ℤ)) =
      if i = s ∧ 0 < s then (-1) ^ (s - 1) * dicksonQ p n 0
      else if i = n then (-1) ^ n * dicksonQ p n 0 * dicksonQ p n (s : ℤ)
      else 0 := by
  have hp : p.Prime := Fact.out
  rw [stPrimitiveAction_dicksonQ p hs hi₀]
  by_cases his : i = s ∧ 0 < s
  · rcases his with ⟨rfl, hs₀⟩
    rw [ite_eq_left ⟨rfl, hs₀⟩, dicksonP_self p hs₀ hs, dicksonR_eq_zero_of_lt p hi₀ hs,
      zero_pow hp.ne_zero, zero_mul, add_zero]
    have hsign : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ n *
        ((-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - i + 1)) ^ p =
        (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (i - 1) := by
      rcases hp.eq_two_or_odd with rfl | hp_odd
      · have hneg1 : (-1 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
          rw [← map_one (algebraMap (ZMod 2) _), ← map_neg]; congr 1
        simp [hneg1]
      · have hodd_pow : ((-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - i + 1)) ^ p =
            (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - i + 1) := by
          rw [← pow_mul, mul_comm, pow_mul, Odd.neg_one_pow (hp.odd_of_ne_two (by omega))]
        rw [hodd_pow, ← pow_add,
          show n + (n - i + 1) = 2 * (n - i) + (i - 1) + 2 by omega,
          pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, mul_one]
    calc (-1) ^ n * dicksonQ p n 0 * ((-1) ^ (n - i + 1)) ^ p
        = ((-1) ^ n * ((-1) ^ (n - i + 1)) ^ p) * dicksonQ p n 0 := by ring
      _ = (-1) ^ (i - 1) * dicksonQ p n 0 := by rw [hsign]
  · rw [ite_eq_right his]
    have hne_s : i ≠ s := fun h ↦ his ⟨h, by omega⟩
    rw [dicksonP_eq_zero_of_ne p hi₀ hi hne_s, zero_pow hp.ne_zero, zero_add]
    by_cases hin : i = n
    · subst hin
      rw [ite_eq_left rfl, dicksonR_self p (Nat.zero_lt_of_lt hs), one_pow, one_mul]
    · rw [ite_eq_right hin, dicksonR_eq_zero_of_lt p hi₀ (lt_of_le_of_ne hi hin),
        zero_pow hp.ne_zero, zero_mul, mul_zero]

private lemma dicksonQuot_omitAppendSeq_add (p : ℕ) [Fact p.Prime] {n t : ℕ} (ht : t < n)
    (k : ℕ) :
    dicksonQuot p (omitAppendSeq n t (k + n)) =
      ∑ u ∈ Finset.range n,
        (-1) ^ (n + u - 1) * dicksonQuot p (omitAppendSeq n t (k + u)) *
          dicksonQ p n (u : ℤ) ^ (p ^ k) := by
  have hn : 1 ≤ n := by omega
  let rLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hupd : ∀ m : ℕ, Function.update (omitAppendSeq n t k) rLast m = omitAppendSeq n t m := by
    intro m; ext r; by_cases hr : (r : ℕ) = n - 1
    · have hreq : r = rLast := Fin.ext hr
      simp [hreq, omitAppendSeq_def, rLast]
    · have hrne : r ≠ rLast := fun h ↦ hr (congrArg Fin.val h)
      simp [hrne, hr, omitAppendSeq_def]
  have hk_last : omitAppendSeq n t k rLast = k := by simp [omitAppendSeq_def, rLast]
  have hupd_n : omitAppendSeq n t (k + n) =
      Function.update (omitAppendSeq n t k) rLast (omitAppendSeq n t k rLast + n) := by
    rw [hk_last, hupd]
  rw [hupd_n, dicksonQuot_update_add, hk_last]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hupd]

private lemma bracket_formula_eq_main_rhs (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    ∀ {i : ℕ}, 1 ≤ i →
      (-1) ^ n * dicksonBracket p (omitAppendSeq n s i) * dicksonL p n ^ (p - 2) =
        (-1) ^ n * dicksonQ p n 0 *
          (dicksonP p n i s ^ p + dicksonR p n i ^ p * dicksonQ p n (s : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hn : 0 < n := Nat.zero_lt_of_lt hs
  have hL_pow : dicksonL p n * dicksonL p n ^ (p - 2) = dicksonQ p n 0 := by
    rw [dicksonQ_zero p hn, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
  intro i hi₀
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi_le : i ≤ n
    · by_cases his : i = s ∧ 0 < s
      · rcases his with ⟨rfl, hs₀⟩
        rw [dicksonBracket_omitAppendSeq_self p hs, dicksonP_self p hs₀ hs,
          dicksonR_eq_zero_of_lt p hi₀ hs, zero_pow hp.ne_zero, zero_mul, add_zero,
          show n - 1 - i = n - i - 1 by omega,
          mul_assoc ((-1 : MvPolynomial (Fin n) (ZMod p)) ^ n),
          mul_assoc ((-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - i - 1)), hL_pow]
        have hsign : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ n *
            (-1) ^ (n - i - 1) =
            (-1) ^ n * ((-1) ^ (n - i + 1)) ^ p := by
          rcases hp.eq_two_or_odd with rfl | hp_odd
          · have hneg1 : (-1 : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
              rw [← map_one (algebraMap (ZMod 2) _), ← map_neg]; congr 1
            simp [hneg1]
          · have hodd_pow : ((-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - i + 1)) ^ p =
                (-1 : MvPolynomial (Fin n) (ZMod p)) ^ (n - i + 1) := by
              rw [← pow_mul, mul_comm, pow_mul, Odd.neg_one_pow (hp.odd_of_ne_two (by omega))]
            rw [hodd_pow]
            congr 1
            rw [show n - i + 1 = (n - i - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
        calc (-1) ^ n * ((-1) ^ (n - i - 1) * dicksonQ p n 0)
            = ((-1) ^ n * (-1) ^ (n - i - 1)) * dicksonQ p n 0 := by ring
          _ = (-1) ^ n * dicksonQ p n 0 * ((-1) ^ (n - i + 1)) ^ p := by rw [hsign]; ring
      · have hne_s : i ≠ s := fun h ↦ his ⟨h, by omega⟩
        rw [dicksonP_eq_zero_of_ne p hi₀ hi_le hne_s, zero_pow hp.ne_zero, zero_add]
        by_cases hin : i = n
        · rw [hin, dicksonBracket_omitAppendSeq_last p hs,
            ← dicksonQ_natCast_mul_dicksonL p hs, dicksonR_self p hn, one_pow, one_mul,
            mul_assoc ((-1 : MvPolynomial (Fin n) (ZMod p)) ^ n),
            mul_assoc (dicksonQ p n (s : ℤ)), hL_pow]
          ring
        · rw [dicksonBracket_omitAppendSeq_eq_zero p hs (lt_of_le_of_ne hi_le hin) hne_s,
            dicksonR_eq_zero_of_lt p hi₀ (lt_of_le_of_ne hi_le hin),
            zero_pow hp.ne_zero, zero_mul, mul_zero, mul_zero, zero_mul]
    · have hi_gt : n < i := not_le.mp hi_le
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have hm_ge : n ≤ m := by omega
      have hidx : m + 1 = (m - n + 1) + n := by omega
      rw [hidx, ← dicksonQuot_mul_dicksonL p (omitAppendSeq n s ((m - n + 1) + n)),
        dicksonQuot_omitAppendSeq_add p hs (m - n + 1), Finset.sum_mul, Finset.mul_sum,
        Finset.sum_mul]
      have hstep : (∑ t ∈ Finset.range n,
          (-1) ^ n *
            ((-1) ^ (n + t - 1) * dicksonQuot p (omitAppendSeq n s (m - n + 1 + t)) *
              dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1)) * dicksonL p n) *
            dicksonL p n ^ (p - 2)) =
          (-1) ^ n * dicksonQ p n 0 *
            ((∑ t ∈ Finset.range n,
                (-1) ^ (n + t - 1) * dicksonP p n (m - n + 1 + t) s ^ p *
                  dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1))) +
              (∑ t ∈ Finset.range n,
                (-1) ^ (n + t - 1) * dicksonR p n (m - n + 1 + t) ^ p *
                  dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1))) *
                dicksonQ p n (s : ℤ)) := by
        rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        have hterm_eq : ∀ t ∈ Finset.range n,
            (-1) ^ n *
              ((-1) ^ (n + t - 1) * dicksonQuot p (omitAppendSeq n s (m - n + 1 + t)) *
                dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1)) * dicksonL p n) *
              dicksonL p n ^ (p - 2) =
            (-1) ^ n * dicksonQ p n 0 *
              ((-1) ^ (n + t - 1) * dicksonP p n (m - n + 1 + t) s ^ p *
                dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1))) +
            (-1) ^ n * dicksonQ p n 0 *
              ((-1) ^ (n + t - 1) * dicksonR p n (m - n + 1 + t) ^ p *
                dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1)) * dicksonQ p n (s : ℤ)) := by
          intro t ht
          rw [Finset.mem_range] at ht
          have hiht := ih (m - n + 1 + t) (by omega) (by omega)
          calc (-1) ^ n *
                ((-1) ^ (n + t - 1) * dicksonQuot p (omitAppendSeq n s (m - n + 1 + t)) *
                  dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1)) * dicksonL p n) *
                dicksonL p n ^ (p - 2)
              = (-1) ^ (n + t - 1) * dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1)) *
                  ((-1) ^ n * (dicksonQuot p (omitAppendSeq n s (m - n + 1 + t)) * dicksonL p n) *
                    dicksonL p n ^ (p - 2)) := by ring
            _ = (-1) ^ (n + t - 1) * dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1)) *
                  ((-1) ^ n * dicksonQ p n 0 *
                    (dicksonP p n (m - n + 1 + t) s ^ p +
                      dicksonR p n (m - n + 1 + t) ^ p * dicksonQ p n (s : ℤ))) := by
                rw [dicksonQuot_mul_dicksonL, hiht]
            _ = (-1) ^ n * dicksonQ p n 0 *
                  ((-1) ^ (n + t - 1) * dicksonP p n (m - n + 1 + t) s ^ p *
                    dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1))) +
                (-1) ^ n * dicksonQ p n 0 *
                  ((-1) ^ (n + t - 1) * dicksonR p n (m - n + 1 + t) ^ p *
                    dicksonQ p n (t : ℤ) ^ (p ^ (m - n + 1)) * dicksonQ p n (s : ℤ)) := by ring
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
        simp_rw [mul_assoc]
      rw [hstep, dicksonP_succ_pow_eq_sum p hm_ge s, dicksonR_succ_pow_eq_sum p hn hm_ge, ← hidx]

/-- **Sum's Bracket Action Formula (Theorem 2.5 of `arXiv:2001.02138v5`, `main.tex`
lines 110–113)**: for every prime $p$, $0 \le s < n$, and $i \ge 1$,
$$St^{\Delta_i}(Q_{n, s}) = (-1)^n [0, 1, \dots, \hat{s}, \dots, n - 1, i] L_n^{p - 2}.$$ -/
theorem stPrimitiveAction_dicksonQ_eq_bracket (p : ℕ) [Fact p.Prime] {n s i : ℕ} (hs : s < n)
    (hi : 1 ≤ i) :
    stPrimitiveAction p n i (dicksonQ p n (s : ℤ)) =
      (-1) ^ n * dicksonBracket p (omitAppendSeq n s i) * dicksonL p n ^ (p - 2) :=
  (stPrimitiveAction_dicksonQ p hs hi).trans (bracket_formula_eq_main_rhs p hs hi).symm

/-- **Corollary 2.6 (first identity, `arXiv:2001.02138v5`, `main.tex` line 188)**: for
$0 \le s < n$,
$$St^{\Delta_{n + 1}}(Q_{n, s}) =
  (-1)^n Q_{n, 0} \bigl(-Q_{n, s - 1}^p + Q_{n, n - 1}^p Q_{n, s}\bigr).$$ -/
theorem stPrimitiveAction_dicksonQ_add_one (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    stPrimitiveAction p n (n + 1) (dicksonQ p n (s : ℤ)) =
      (-1) ^ n * dicksonQ p n 0 *
        (-dicksonQ p n ((s : ℤ) - 1) ^ p +
          dicksonQ p n ((n : ℤ) - 1) ^ p * dicksonQ p n (s : ℤ)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hs
  rw [stPrimitiveAction_dicksonQ p hs (by omega), dicksonP_add_one p hs, neg_pow_prime,
    dicksonR_add_one p hn]

/-- **Corollary 2.6 (second identity, `arXiv:2001.02138v5`, `main.tex` line 189)**: for
$0 \le s < n$,
$$St^{\Delta_{n + 2}}(Q_{n, s}) = (-1)^n Q_{n, 0}
  \bigl(Q_{n, s - 2}^{p^2} - Q_{n, s - 1}^p Q_{n, n - 1}^{p^2} +
    (Q_{n, n - 1}^{p^2 + p} - Q_{n, n - 2}^{p^2}) Q_{n, s}\bigr).$$ -/
theorem stPrimitiveAction_dicksonQ_add_two (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    stPrimitiveAction p n (n + 2) (dicksonQ p n (s : ℤ)) =
      (-1) ^ n * dicksonQ p n 0 *
        (dicksonQ p n ((s : ℤ) - 2) ^ (p ^ 2) -
          dicksonQ p n ((s : ℤ) - 1) ^ p * dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2) +
          (dicksonQ p n ((n : ℤ) - 1) ^ (p ^ 2 + p) -
            dicksonQ p n ((n : ℤ) - 2) ^ (p ^ 2)) * dicksonQ p n (s : ℤ)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hs
  rw [stPrimitiveAction_dicksonQ p hs (by omega), dicksonP_add_two p hs, dicksonR_add_two p hn]
  congr 1
  rw [sub_pow_char, sub_pow_char, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    show (p + 1) * p = p ^ 2 + p by ring]
  ring

/-- **Corollary 2.7 (`arXiv:2001.02138v5`, `main.tex` lines 194–201)**: for $0 \le s < n$,
$$St^{\Delta_{n + 3}}(Q_{n, s}) =
  (-1)^n Q_{n, 0} \bigl(P_{n, n + 3, s}^p + R_{n, n + 3}^p Q_{n, s}\bigr),$$
where $P_{n, n + 3, s}$ and $R_{n, n + 3}$ are expanded in the Dickson generators by
`dicksonP_add_three` and `dicksonR_add_three`. -/
theorem stPrimitiveAction_dicksonQ_add_three (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n) :
    stPrimitiveAction p n (n + 3) (dicksonQ p n (s : ℤ)) =
      (-1) ^ n * dicksonQ p n 0 *
        (dicksonP p n (n + 3) s ^ p + dicksonR p n (n + 3) ^ p * dicksonQ p n (s : ℤ)) :=
  stPrimitiveAction_dicksonQ p hs (by omega)

/-- **Corollary 2.7 at $p = 2$**: over $\mathbb{F}_2$,
$St^{\Delta_{n + 3}}(Q_{n, s}) = (-1)^n Q_{n, 0} (P_{n, n + 3, s}^2 + R_{n, n + 3}^2 Q_{n, s})$. -/
theorem stPrimitiveAction_dicksonQ_add_three_two {n s : ℕ} (hs : s < n) :
    stPrimitiveAction 2 n (n + 3) (dicksonQ 2 n (s : ℤ)) =
      (-1) ^ n * dicksonQ 2 n 0 *
        (dicksonP 2 n (n + 3) s ^ 2 + dicksonR 2 n (n + 3) ^ 2 * dicksonQ 2 n (s : ℤ)) :=
  stPrimitiveAction_dicksonQ_two hs (by omega)

/-- **Corollary 2.8 (`arXiv:2001.02138v5`, `main.tex` lines 203–208)**: for every prime $p$,
$0 \le s < n$, and $i \ge 1$,
$$St^{\Delta_i}(Q_{n, 0}^{p - 1} Q_{n, s}) = (-1)^n Q_{n, 0}^p P_{n, i, s}^p.$$ -/
theorem stPrimitiveAction_dicksonQ_zero_pow_mul (p : ℕ) [Fact p.Prime] {n s i : ℕ} (hs : s < n)
    (hi : 1 ≤ i) :
    stPrimitiveAction p n i (dicksonQ p n 0 ^ (p - 1) * dicksonQ p n (s : ℤ)) =
      (-1) ^ n * dicksonQ p n 0 ^ p * dicksonP p n i s ^ p := by
  have hp : p.Prime := Fact.out
  have hn : 0 < n := Nat.zero_lt_of_lt hs
  have hp2 : 2 ≤ p := hp.two_le
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have h1 : ((p - 1 + 1 : ℕ) : ZMod p) = (p : ZMod p) :=
      congrArg Nat.cast (Nat.sub_add_cancel (by omega))
    rw [Nat.cast_add, Nat.cast_one (R := ZMod p), CharP.cast_eq_zero (ZMod p) p] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rw [stPrimitiveAction_mul hi, stPrimitiveAction_pow hi, hcast, neg_one_smul,
    stPrimitiveAction_dicksonQ_zero p hn hi, stPrimitiveAction_dicksonQ p hs hi]
  have hpow1 : dicksonQ p n 0 ^ (p - 1 - 1) *
      ((-1) ^ n * dicksonR p n i ^ p * dicksonQ p n 0 ^ 2) =
      (-1) ^ n * dicksonQ p n 0 ^ p * dicksonR p n i ^ p := by
    have hexp : p - 1 - 1 + 2 = p := by omega
    calc dicksonQ p n 0 ^ (p - 1 - 1) * ((-1) ^ n * dicksonR p n i ^ p * dicksonQ p n 0 ^ 2)
        = (-1) ^ n * dicksonR p n i ^ p * (dicksonQ p n 0 ^ (p - 1 - 1) * dicksonQ p n 0 ^ 2) := by
          ring
      _ = (-1) ^ n * dicksonQ p n 0 ^ p * dicksonR p n i ^ p := by
          rw [← pow_add, hexp]; ring
  have hpow2 : dicksonQ p n 0 ^ (p - 1) * dicksonQ p n 0 = dicksonQ p n 0 ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow1]
  calc -((-1) ^ n * dicksonQ p n 0 ^ p * dicksonR p n i ^ p) * dicksonQ p n (s : ℤ) +
        dicksonQ p n 0 ^ (p - 1) *
          ((-1) ^ n * dicksonQ p n 0 *
            (dicksonP p n i s ^ p + dicksonR p n i ^ p * dicksonQ p n (s : ℤ)))
      = -((-1) ^ n * dicksonQ p n 0 ^ p * dicksonR p n i ^ p) * dicksonQ p n (s : ℤ) +
          (-1) ^ n * (dicksonQ p n 0 ^ (p - 1) * dicksonQ p n 0) *
            (dicksonP p n i s ^ p + dicksonR p n i ^ p * dicksonQ p n (s : ℤ)) := by ring
    _ = -((-1) ^ n * dicksonQ p n 0 ^ p * dicksonR p n i ^ p) * dicksonQ p n (s : ℤ) +
          (-1) ^ n * dicksonQ p n 0 ^ p *
            (dicksonP p n i s ^ p + dicksonR p n i ^ p * dicksonQ p n (s : ℤ)) := by rw [hpow2]
    _ = (-1) ^ n * dicksonQ p n 0 ^ p * dicksonP p n i s ^ p := by ring

/-- **Corollary 2.8 at $p = 2$**: over $\mathbb{F}_2$,
$St^{\Delta_i}(Q_{n, 0} Q_{n, s}) = (-1)^n Q_{n, 0}^2 P_{n, i, s}^2$. -/
theorem stPrimitiveAction_dicksonQ_zero_pow_mul_two {n s i : ℕ} (hs : s < n) (hi : 1 ≤ i) :
    stPrimitiveAction 2 n i (dicksonQ 2 n 0 ^ (2 - 1) * dicksonQ 2 n (s : ℤ)) =
      (-1) ^ n * dicksonQ 2 n 0 ^ 2 * dicksonP 2 n i s ^ 2 :=
  stPrimitiveAction_dicksonQ_zero_pow_mul 2 hs hi

/-- **Kernel membership in Corollary 2.8 (`arXiv:2001.02138v5`, `main.tex` line 206)**:
$(-1)^n Q_{n, 0}^p P_{n, i, s}^p \in \ker(St^{\Delta_i})$ for all primes $p$ and
$i \ge 1$. -/
theorem stPrimitiveAction_dicksonQ_zero_pow_mul_mem_ker (p : ℕ) [Fact p.Prime] {n s i : ℕ}
    (hi : 1 ≤ i) :
    (-1) ^ n * dicksonQ p n 0 ^ p * dicksonP p n i s ^ p ∈
      LinearMap.ker (stPrimitiveAction p n i) := by
  have hp : p.Prime := Fact.out
  have hQ : stPrimitiveAction p n i (dicksonQ p n 0 ^ p) = 0 := by
    rw [stPrimitiveAction_pow hi, CharP.cast_eq_zero (ZMod p) p, zero_smul]
  have hP : stPrimitiveAction p n i (dicksonP p n i s ^ p) = 0 := by
    rw [stPrimitiveAction_pow hi, CharP.cast_eq_zero (ZMod p) p, zero_smul]
  rw [LinearMap.mem_ker, stPrimitiveAction_mul hi, stPrimitiveAction_mul hi,
    hQ, hP, mul_zero, mul_zero, add_zero, add_zero]
  have hconst : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ n =
      algebraMap (ZMod p) (MvPolynomial (Fin n) (ZMod p)) ((-1 : ZMod p) ^ n) := by
    simp
  rw [hconst, Algebra.algebraMap_eq_smul_one, map_smul,
    ← stPrimitiveDerivation_apply p n hi, (stPrimitiveDerivation p n hi).map_one_eq_zero,
    smul_zero, zero_mul, zero_mul]

end MainTheorems

/-! ### 4. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity check for the main theorem (`stPrimitiveAction_dicksonQ`) on a non-degenerate
3-variable odd-prime instance ($p = 3, n = 3, s = 2, i = 5$). -/
theorem nonvacuity_main_theorem_p3_n3 :
    dicksonQ 3 3 2 ≠ 0 ∧
      stPrimitiveAction 3 3 5 (dicksonQ 3 3 (2 : ℕ)) =
        (-1) ^ 3 * dicksonQ 3 3 0 *
          (dicksonP 3 3 5 2 ^ 3 + dicksonR 3 3 5 ^ 3 * dicksonQ 3 3 (2 : ℕ)) := by
  refine ⟨?_, stPrimitiveAction_dicksonQ 3 (by decide : 2 < 3) (by decide : 1 ≤ 5)⟩
  have hne := (algebraicIndependent_dicksonQ 3 3).ne_zero (⟨2, by decide⟩ : Fin 3)
  simpa [dicksonQ_eq_dicksonInvariant 3 (⟨2, by decide⟩ : Fin 3)] using hne

end NonVacuity

end Papers.arxiv_2001_02138
end
