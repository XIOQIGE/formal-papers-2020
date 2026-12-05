module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "A bijection proof of the Capelli's identity", arXiv:2006.10047 (v1),
https://arxiv.org/abs/2006.10047. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2006_10047.CapelliIdentity

/-! # Dual Capelli Operator Identity and the Cayley Identity (Section 6)

This module formalizes Section 6 (`\section{The Cayley identity}`, lines 455--525) of Rui Xiong,
*A bijection proof of the Capelli's identity* (`arXiv:2006.10047v1`):

1. **Dual polarization operators** $d_{ij} = \sum_{k=1}^n \frac{\partial}{\partial x_{ik}} x_{jk}$
   and their Weyl relation $d_{ij} = D_{ji} + n \delta_{ij}$ (`dualD`, `dualD_eq_polarD_add`,
   line 477).
2. **Anti-normal-ordered bijection proof** of the **Dual Capelli Identity** (lines 479--506):
   replacing $F(\partial) = G(x) H(\partial)$ by $F^{\mathrm{dual}}(\partial) = H(\partial) G(x)$
   (`rectAntiNormalOrder`) and setting $\tilde{\Delta}^{\mathrm{dual}}_{\sigma(i)i} = -1$ when
   $i = \sigma(i)$ and $\varphi(i) < i$ (`tildeDualDeltaPoly`), we prove the dual fiberwise step
   identity (`dual_capelli_step_identity`, line 504) and deduce
   $$\mathrm{colDet}\bigl(d_{ij} - \delta_{ij}(n - 1 - i)\bigr) =
   \det\left(\frac{\partial}{\partial x_{ij}}\right) \cdot \det(x_{ij})$$
   (`dual_capelli_identity`, lines 479--494).
3. **Eigenvalue action on powers of $\det(x_{ij})$** (`polarD_det`, `polarD_det_pow`,
   `dualD_det_pow`, lines 507--508) and the **Cayley Identity** (`cayley_identity`,
   `cayley_identity_succ`, and the $s = 1$ specialization `cayley_identity_one`, lines 457 and
   509--522):
   $$\det\left(\frac{\partial}{\partial x_{ij}}\right)\bigl(\det(x_{ij})^s\bigr) =
   s(s + 1)\cdots(s + n - 1)\,\det(x_{ij})^{s - 1}.$$
-/

@[expose] public section

namespace Papers.arxiv_2006_10047

/-! ### Dual Operators $d_{ij}$ and Anti-Normal Ordering (Section 6, lines 477 and 498--502) -/

/-- Dual polarization differential operator
$d_{ij} = \sum_{k=0}^{n-1} \frac{\partial}{\partial x_{ik}} x_{jk}$ (Section 6, line 477). -/
noncomputable def dualD {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    RectDiffOp m n R :=
  ∑ k : Fin n, pderivOp (i, k) * mulPoly (MvPolynomial.X (j, k))

/-- Weyl relation $d_{ij} = D_{ji} + n \delta_{ij}$ (Section 6, line 477). -/
theorem dualD_eq_polarD_add {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    dualD (n := n) (R := R) i j =
      polarD j i + if i = j then (n : RectDiffOp m n R) else 0 := by
  unfold dualD
  rw [polarD_def]
  have hterm : ∀ k : Fin n,
      pderivOp (R := R) (i, k) * mulPoly (MvPolynomial.X (j, k)) =
        mulPoly (MvPolynomial.X (j, k)) * pderivOp (i, k) + if i = j then 1 else 0 := by
    intro k
    rw [pderivOp_mul_mulPoly]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, MvPolynomial.pderiv_X_self, mulPoly_one]
    · have hne : (j, k) ≠ (i, k) := fun h => hij (Prod.mk.inj h).1.symm
      simp only [hij, ↓reduceIte, MvPolynomial.pderiv_X_of_ne hne, mulPoly_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  · simp only [hij, ↓reduceIte, Finset.sum_const_zero]

/-- Anti-normal-ordering map $F(x, y) = G(x) H(y) \mapsto H(\partial/\partial x) G(x)$ on
`RectBipoly m n R` (Section 6, line 498). -/
noncomputable def rectAntiNormalOrder {m n : ℕ} {R : Type*} [CommRing R] :
    RectBipoly m n R →ₗ[R] RectDiffOp m n R :=
  antiNormalOrder (rectVars m n)

/-- Dual bipolynomial $\Delta^{\mathrm{dual}}_{ij} = \sum_{k=0}^{n-1} x_{jk} y_{ik}$ whose
anti-normal ordering is $d_{ij}$. -/
noncomputable def DualDeltaPoly {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    RectBipoly m n R :=
  ∑ k : Fin n, xVar (j, k) * yVar (i, k)

@[simp]
theorem rectAntiNormalOrder_DualDeltaPoly {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    rectAntiNormalOrder (DualDeltaPoly (n := n) (R := R) i j) = dualD i j := by
  unfold rectAntiNormalOrder DualDeltaPoly dualD
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (xVar (j, k)),
    antiNormalOrder_yVar_mul (nodup_rectVars m n) (mem_rectVars m n (i, k)),
    ← one_mul (xVar (j, k)), antiNormalOrder_mul_xVar, antiNormalOrder_one, one_mul]

/-- Dual configuration factor $\tilde{\Delta}^{\mathrm{dual}}_{\sigma(i)i}$ (Section 6,
lines 499--502): equals $\Delta^{\mathrm{dual}}_{\sigma(i)i}$ if $i \ne \sigma(i)$ or
$\varphi(i) = i$, and $-1$ otherwise. -/
noncomputable def tildeDualDeltaPoly {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (i : Fin m) : RectBipoly m n R :=
  if i ≠ c.σ i ∨ c.φ i = i then DualDeltaPoly (c.σ i) i else -1

theorem tildeDualDeltaPoly_eq_ite_phi {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (i : Fin m) :
    tildeDualDeltaPoly (n := n) (R := R) c i =
      if c.φ i = i then DualDeltaPoly (c.σ i) i else -1 := by
  unfold tildeDualDeltaPoly
  have heq : (i ≠ c.σ i ∨ c.φ i = i) ↔ c.φ i = i := by
    constructor
    · rintro (hne | hφ)
      · exact c.φ_nonfix i hne.symm
      · exact hφ
    · exact Or.inr
  by_cases h : c.φ i = i
  · have h' : i ≠ c.σ i ∨ c.φ i = i := heq.mpr h
    split_ifs
    rfl
  · have h' : ¬ (i ≠ c.σ i ∨ c.φ i = i) := fun hor => h (heq.mp hor)
    split_ifs
    rfl

/-- Shifted dual Capelli matrix $B_{ij} = d_{ij} - \delta_{ij}(n - 1 - i)$
(Section 6, lines 479--484). -/
noncomputable def dualCapelliMatrix (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    RectDiffOp n n R :=
  dualD i j - if i = j then ((n - 1 - i.val : ℕ) : RectDiffOp n n R) else 0

/-! ### Dual Configuration Operators and Step Identity (Section 6, lines 502--505) -/

/-- Descending left operator product of anti-normal-ordered `tildeDualDeltaPoly` factors over
$r \le i < s$. -/
noncomputable def dualLeftRange {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) : ℕ → ℕ → RectDiffOp m n R
  | _, 0 => 1
  | r, s + 1 =>
      if h : r ≤ s ∧ s < m then
        rectAntiNormalOrder (tildeDualDeltaPoly (n := n) (R := R) c ⟨s, h.2⟩) *
          dualLeftRange c r s
      else
        dualLeftRange c r s

@[simp]
theorem dualLeftRange_self {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : ℕ) :
    dualLeftRange (n := n) (R := R) c r r = 1 := by
  have aux : ∀ s : ℕ, s ≤ r → dualLeftRange (n := n) (R := R) c r s = 1 := by
    intro s hsr
    induction s with
    | zero => rfl
    | succ t iht =>
      have hnot : ¬ (r ≤ t ∧ t < m) := fun h => Nat.not_lt_of_ge h.1 hsr
      conv_lhs => unfold dualLeftRange
      split_ifs
      exact iht (Nat.le_of_succ_le hsr)
  exact aux r (le_refl r)

theorem dualLeftRange_succ {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) {r s : ℕ} (hrs : r ≤ s) (hsm : s < m) :
    dualLeftRange (n := n) (R := R) c r (s + 1) =
      rectAntiNormalOrder (tildeDualDeltaPoly c ⟨s, hsm⟩) * dualLeftRange c r s := by
  have h : r ≤ s ∧ s < m := ⟨hrs, hsm⟩
  conv_lhs => unfold dualLeftRange
  split_ifs
  rfl

theorem dualLeftRange_split {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : Fin m) :
    dualLeftRange (n := n) (R := R) c r.val m =
      dualLeftRange c (r.val + 1) m * rectAntiNormalOrder (tildeDualDeltaPoly c r) := by
  have aux : ∀ s : ℕ, r.val + 1 ≤ s → s ≤ m →
      dualLeftRange (n := n) (R := R) c r.val s =
        dualLeftRange c (r.val + 1) s * rectAntiNormalOrder (tildeDualDeltaPoly c r) := by
    intro s hrs hsm
    induction s with
    | zero => exact False.elim (Nat.not_succ_le_zero r.val hrs)
    | succ t iht =>
      rcases eq_or_lt_of_le hrs with heq | hlt
      · have htr : t = r.val := Nat.succ.inj heq.symm
        subst htr
        rw [dualLeftRange_succ c (le_refl r.val) r.isLt, dualLeftRange_self,
          dualLeftRange_self, mul_one, one_mul]
      · have hr1t : r.val + 1 ≤ t := Nat.le_of_lt_succ hlt
        have hrt : r.val ≤ t := le_trans (Nat.le_succ r.val) hr1t
        rw [dualLeftRange_succ c hrt hsm, dualLeftRange_succ c hr1t hsm,
          iht hr1t (le_of_lt hsm), mul_assoc]
  exact aux m (Nat.succ_le_of_lt r.isLt) (le_refl m)

theorem dualLeftRange_congr_ge {m n : ℕ} {R : Type*} [CommRing R]
    {c₁ c₂ : CapelliConfig m} {r s : ℕ}
    (hσ : ∀ k : Fin m, r ≤ k.val → c₁.σ k = c₂.σ k)
    (hφ : ∀ k : Fin m, r ≤ k.val → c₁.φ k = c₂.φ k) :
    dualLeftRange (n := n) (R := R) c₁ r s = dualLeftRange c₂ r s := by
  induction s with
  | zero => rfl
  | succ t iht =>
    by_cases h : r ≤ t ∧ t < m
    · rw [dualLeftRange_succ c₁ h.1 h.2, dualLeftRange_succ c₂ h.1 h.2, iht]
      congr 2
      rw [tildeDualDeltaPoly_eq_ite_phi, tildeDualDeltaPoly_eq_ite_phi,
        hσ ⟨t, h.2⟩ h.1, hφ ⟨t, h.2⟩ h.1]
    · have h₁ : dualLeftRange (n := n) (R := R) c₁ r (t + 1) = dualLeftRange c₁ r t := by
        conv_lhs => unfold dualLeftRange
        split_ifs
        rfl
      have h₂ : dualLeftRange (n := n) (R := R) c₂ r (t + 1) = dualLeftRange c₂ r t := by
        conv_lhs => unfold dualLeftRange
        split_ifs
        rfl
      rw [h₁, h₂, iht]

theorem dualLeftRange_zero_eq_list_prod {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) :
    dualLeftRange (n := n) (R := R) c 0 m =
      ((List.finRange m).reverse.map fun i =>
        rectAntiNormalOrder (tildeDualDeltaPoly c i)).prod := by
  have aux : ∀ s : ℕ, (hs : s ≤ m) →
      dualLeftRange (n := n) (R := R) c 0 s =
        (((List.finRange s).map fun j : Fin s => (⟨j.val, lt_of_lt_of_le j.isLt hs⟩ : Fin m)
          ).reverse.map fun i => rectAntiNormalOrder (tildeDualDeltaPoly c i)).prod := by
    intro s hs
    induction s with
    | zero => rfl
    | succ t iht =>
      rw [dualLeftRange_succ c (Nat.zero_le t) hs, iht (le_of_lt hs),
        List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.map_map]
      congr 1
  rw [aux m (le_refl m)]
  have hfin : (List.finRange m).map (fun j : Fin m => (⟨j.val, j.isLt⟩ : Fin m)) =
      List.finRange m := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange]
    · intro idx h₁ h₂
      simp only [List.getElem_map, List.getElem_finRange]
  rw [hfin]

/-- Commutative right polynomial product $\prod_{i < r} \tilde{\Delta}^{\mathrm{dual}}_{\sigma(i)i}$
in `RectBipoly m n R`. -/
noncomputable def dualRightPoly {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : ℕ) : RectBipoly m n R :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r), tildeDualDeltaPoly c i

@[simp]
theorem dualRightPoly_zero {m n : ℕ} {R : Type*} [CommRing R] (c : CapelliConfig m) :
    dualRightPoly (n := n) (R := R) c 0 = 1 := by
  unfold dualRightPoly
  convert Finset.prod_empty
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero, Finset.notMem_empty]

theorem dualRightPoly_succ {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : Fin m) :
    dualRightPoly (n := n) (R := R) c (r.val + 1) =
      tildeDualDeltaPoly c r * dualRightPoly c r.val := by
  unfold dualRightPoly
  have hset : Finset.univ.filter (fun i : Fin m => i.val < r.val + 1) =
      insert r (Finset.univ.filter (fun i : Fin m => i.val < r.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self i.val
      · exact Nat.lt_succ_of_lt hlt
  have hnot : r ∉ Finset.univ.filter (fun i : Fin m => i.val < r.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  rw [hset, Finset.prod_insert hnot]

/-- Dual hybrid configuration differential operator $\Delta^{\mathrm{dual}}(\sigma, \varphi, r)$
(Section 6, line 502). -/
noncomputable def dualDeltaConfig {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : ℕ) : RectDiffOp m n R :=
  dualLeftRange c r m * rectAntiNormalOrder (dualRightPoly c r)

private theorem pderiv_inr_DualDeltaPoly {m n : ℕ} {R : Type*} [CommRing R]
    (r u j : Fin m) (k : Fin n) :
    MvPolynomial.pderiv (Sum.inr (r, k)) (DualDeltaPoly (n := n) (R := R) u j) =
      if u = r then xVar (j, k) else 0 := by
  classical
  unfold DualDeltaPoly
  rw [map_sum]
  have hterm : ∀ h : Fin n,
      MvPolynomial.pderiv (Sum.inr (r, k)) (xVar (R := R) (j, h) * yVar (u, h)) =
        if u = r ∧ h = k then xVar (j, h) else 0 := by
    intro h
    rw [MvPolynomial.pderiv_mul]
    have hx0 : MvPolynomial.pderiv (Sum.inr (r, k)) (xVar (R := R) (j, h)) = 0 := by
      rw [xVar_def]
      exact MvPolynomial.pderiv_X_of_ne (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
    rw [hx0, zero_mul, zero_add]
    by_cases hur : u = r
    · subst hur
      by_cases hhk : h = k
      · subst hhk
        rw [yVar_def]
        rw [MvPolynomial.pderiv_X_self, mul_one]
        simp only [and_self, ↓reduceIte]
      · rw [yVar_def]
        have hne : (Sum.inr (u, h) : RectVar m n ⊕ RectVar m n) ≠ Sum.inr (u, k) := by
          simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
          exact hhk
        rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero]
        simp only [hhk, and_false, ↓reduceIte]
    · rw [yVar_def]
      have hne : (Sum.inr (u, h) : RectVar m n ⊕ RectVar m n) ≠ Sum.inr (r, k) := by
        simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and]
        intro hc
        exact False.elim (hur hc)
      rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero]
      simp only [hur, false_and, ↓reduceIte]
  simp_rw [hterm]
  by_cases hur : u = r
  · subst hur
    simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hur, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Anti-normal-ordering commutation step for $d_{\sigma(r)r}$: because moving $x_{rk}$ left past
$H(\partial)$ picks up $-\partial_{y_{rk}} H$, the partner configuration term enters with a minus
sign, matching the $-1$ branch of `tildeDualDeltaPoly` (Section 6, lines 499--504). -/
theorem dualD_mul_rightPoly {m n : ℕ} {R : Type*} [CommRing R]
    (r : Fin m) {c : CapelliConfig m} (hc : c.inStage (r.val + 1)) :
    dualD (c.σ r) r * rectAntiNormalOrder (dualRightPoly (n := n) (R := R) c r.val) =
      rectAntiNormalOrder (dualRightPoly c (r.val + 1)) -
        if hlt : c.σ.symm r < r then
          rectAntiNormalOrder (dualRightPoly (partnerConfig r c hc hlt) r.val)
        else
          0 := by
  set S := Finset.univ.filter (fun i : Fin m => i.val < r.val)
  set P := dualRightPoly (n := n) (R := R) c r.val
  have hφ_r : c.φ r = r :=
    (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc r (Nat.lt_succ_self r.val)
  have htilde_r : tildeDualDeltaPoly (n := n) (R := R) c r = DualDeltaPoly (c.σ r) r := by
    rw [tildeDualDeltaPoly_eq_ite_phi]
    simp only [hφ_r, ↓reduceIte]
  have hP_prod : P = ∏ i ∈ S, DualDeltaPoly (c.σ i) i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi_lt : i.val < r.val + 1 := Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2
    have hφ_i := (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc i hi_lt
    rw [tildeDualDeltaPoly_eq_ite_phi]
    simp only [hφ_i, ↓reduceIte]
  have hcomm_sum : dualD (c.σ r) r * rectAntiNormalOrder P =
      rectAntiNormalOrder (DualDeltaPoly (c.σ r) r * P) -
        rectAntiNormalOrder (∑ k : Fin n, yVar (c.σ r, k) *
          MvPolynomial.pderiv (Sum.inr (r, k)) P) := by
    unfold dualD rectAntiNormalOrder
    rw [Finset.sum_mul, DualDeltaPoly, Finset.sum_mul, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hsub : mulPoly (MvPolynomial.X (r, k)) * antiNormalOrder (rectVars m n) P =
        antiNormalOrder (rectVars m n) P * mulPoly (MvPolynomial.X (r, k)) -
          antiNormalOrder (rectVars m n) (MvPolynomial.pderiv (Sum.inr (r, k)) P) :=
      eq_sub_of_add_eq
        (antiNormalOrder_mul_mulX (nodup_rectVars m n) (mem_rectVars m n) (r, k) P).symm
    rw [mul_assoc, hsub, mul_sub, ← mul_assoc,
      ← antiNormalOrder_yVar_mul (nodup_rectVars m n) (mem_rectVars m n (c.σ r, k)),
      ← antiNormalOrder_mul_xVar,
      ← antiNormalOrder_yVar_mul (nodup_rectVars m n) (mem_rectVars m n (c.σ r, k))]
    congr 2
    ring
  rw [hcomm_sum, dualRightPoly_succ, htilde_r]
  congr 1
  by_cases hlt : c.σ.symm r < r
  · split_ifs
    let j₀ := c.σ.symm r
    have hj₀_mem : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlt⟩
    have hsum_eq : (∑ k : Fin n, yVar (c.σ r, k) *
        MvPolynomial.pderiv (Sum.inr (r, k)) P) =
        DualDeltaPoly (c.σ r) j₀ * ∏ i ∈ S.erase j₀, DualDeltaPoly (c.σ i) i := by
      rw [hP_prod]
      have hderiv : ∀ k : Fin n, MvPolynomial.pderiv (Sum.inr (r, k))
          (∏ i ∈ S, DualDeltaPoly (n := n) (R := R) (c.σ i) i) =
          xVar (j₀, k) * ∏ i ∈ S.erase j₀, DualDeltaPoly (c.σ i) i := by
        intro k
        rw [pderiv_finset_prod, Finset.sum_eq_single j₀]
        · rw [pderiv_inr_DualDeltaPoly]
          have hcj : c.σ j₀ = r := Equiv.apply_symm_apply c.σ r
          simp only [hcj, ↓reduceIte]
        · intro j _ hj_ne
          rw [pderiv_inr_DualDeltaPoly]
          have hcj_ne : c.σ j ≠ r := by
            intro hcj
            apply hj_ne
            calc j = c.σ.symm (c.σ j) := (Equiv.symm_apply_apply c.σ j).symm
              _ = j₀ := congrArg c.σ.symm hcj
          simp only [hcj_ne, ↓reduceIte, zero_mul]
        · intro hj₀_not
          exact False.elim (hj₀_not hj₀_mem)
      have hcomm_xy : ∀ k : Fin n,
          yVar (R := R) (c.σ r, k) * (xVar (j₀, k) * ∏ i ∈ S.erase j₀, DualDeltaPoly (c.σ i) i) =
            (xVar (j₀, k) * yVar (c.σ r, k)) * ∏ i ∈ S.erase j₀, DualDeltaPoly (c.σ i) i := by
        intro k
        ring
      simp_rw [hderiv, hcomm_xy, ← Finset.sum_mul]
      rfl
    have hpartner_P : dualRightPoly (n := n) (R := R) (partnerConfig r c hc hlt) r.val =
        DualDeltaPoly (c.σ r) j₀ * ∏ i ∈ S.erase j₀, DualDeltaPoly (c.σ i) i := by
      unfold dualRightPoly
      have hp_stage := inStage_partnerConfig r c hc hlt
      have hp_prod : (∏ i ∈ S, tildeDualDeltaPoly (n := n) (R := R) (partnerConfig r c hc hlt) i) =
          ∏ i ∈ S, DualDeltaPoly ((partnerConfig r c hc hlt).σ i) i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hφ_i := (CapelliConfig.inStage_iff_eq_lt r.val _).mp hp_stage i
          (Finset.mem_filter.mp hi).2
        rw [tildeDualDeltaPoly_eq_ite_phi]
        simp only [hφ_i, ↓reduceIte]
      rw [hp_prod, ← Finset.mul_prod_erase S _ hj₀_mem]
      congr 1
      · have hσ_j₀ : (partnerConfig r c hc hlt).σ j₀ = c.σ r := by
          simp only [partnerConfig_σ, j₀, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [hσ_j₀]
      · apply Finset.prod_congr rfl
        intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hi_ne_j₀, hi_S⟩
        have hi_ne_r : i ≠ r := Fin.ne_of_val_ne (ne_of_lt (Finset.mem_filter.mp hi_S).2)
        have hσ_i : (partnerConfig r c hc hlt).σ i = c.σ i := by
          simp only [partnerConfig_σ, j₀, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hi_ne_j₀ hi_ne_r]
        rw [hσ_i]
    rw [hsum_eq, ← hpartner_P]
  · split_ifs
    have hzero : ∀ k : Fin n, MvPolynomial.pderiv (Sum.inr (r, k)) P = 0 := by
      intro k
      rw [hP_prod, pderiv_finset_prod]
      apply Finset.sum_eq_zero
      intro j hj
      rw [pderiv_inr_DualDeltaPoly]
      have hcj_ne : c.σ j ≠ r := by
        intro hcj
        have hj_eq : j = c.σ.symm r := by
          calc j = c.σ.symm (c.σ j) := (Equiv.symm_apply_apply c.σ j).symm
            _ = c.σ.symm r := congrArg c.σ.symm hcj
        exact hlt (hj_eq ▸ (Finset.mem_filter.mp hj).2)
      simp only [hcj_ne, ↓reduceIte, zero_mul]
    simp_rw [hzero, mul_zero, Finset.sum_const_zero, map_zero]

/-- **Dual Fiberwise Step Identity** (`arXiv:2006.10047v1`, Section 6, line 504):
For every configuration $c = (\sigma, \varphi) \in \mathcal{C}^{r+1}$,
$(-1)^\sigma \Delta^{\mathrm{dual}}(\sigma, \varphi, r + 1) =
\sum_{\Lambda^r(\sigma', \varphi') = (\sigma, \varphi)}
(-1)^{\sigma'} \Delta^{\mathrm{dual}}(\sigma', \varphi', r)$. -/
theorem dual_capelli_step_identity {m n : ℕ} {R : Type*} [CommRing R]
    (r : Fin m) {c : CapelliConfig m} (hc : c.inStage (r.val + 1)) :
    c.σ.sign • dualDeltaConfig (n := n) (R := R) c (r.val + 1) =
      ∑ c' ∈ Finset.univ.filter
          (fun c' : CapelliConfig m => c'.inStage r.val ∧ lambdaStep r c' = c),
        c'.σ.sign • dualDeltaConfig (n := n) (R := R) c' r.val := by
  have hφ_r : c.φ r = r :=
    (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc r (Nat.lt_succ_self r.val)
  have htilde_r : rectAntiNormalOrder (tildeDualDeltaPoly (n := n) (R := R) c r) =
      dualD (c.σ r) r := by
    rw [tildeDualDeltaPoly_eq_ite_phi]
    simp only [hφ_r, ↓reduceIte, rectAntiNormalOrder_DualDeltaPoly]
  have hdc_r : dualDeltaConfig (n := n) (R := R) c r.val =
      dualLeftRange c (r.val + 1) m *
        (dualD (c.σ r) r * rectAntiNormalOrder (dualRightPoly c r.val)) := by
    unfold dualDeltaConfig
    rw [dualLeftRange_split c r, htilde_r, mul_assoc]
  by_cases hlt : c.σ.symm r < r
  · rw [fiber_lambdaStep_of_lt r hc hlt,
      Finset.sum_pair (partnerConfig_ne_self r c hc hlt).symm,
      partnerConfig_sign r c hc hlt, hdc_r, dualD_mul_rightPoly r hc]
    split_ifs
    have hp_left : dualLeftRange (n := n) (R := R) (partnerConfig r c hc hlt) r.val m =
        -dualLeftRange c (r.val + 1) m := by
      rw [dualLeftRange_split (partnerConfig r c hc hlt) r]
      have hp_tilde : tildeDualDeltaPoly (n := n) (R := R) (partnerConfig r c hc hlt) r = -1 := by
        rw [tildeDualDeltaPoly_eq_ite_phi]
        have hp_φ : (partnerConfig r c hc hlt).φ r ≠ r := by
          simp only [partnerConfig_φ, Function.update_self]
          exact ne_of_lt hlt
        simp only [hp_φ, ↓reduceIte]
      have hp_ge : dualLeftRange (n := n) (R := R) (partnerConfig r c hc hlt) (r.val + 1) m =
          dualLeftRange c (r.val + 1) m := by
        apply dualLeftRange_congr_ge
        · intro k hk
          have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk)
          have hkj : k ≠ c.σ.symm r := Fin.ne_of_val_ne (ne_of_gt (lt_trans hlt hk))
          simp only [partnerConfig_σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkj hkr]
        · intro k hk
          have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk)
          simp only [partnerConfig_φ, Function.update_of_ne hkr]
      rw [hp_tilde, map_neg, rectAntiNormalOrder, antiNormalOrder_one, mul_neg, mul_one, hp_ge]
    have hp_dc : dualDeltaConfig (n := n) (R := R) (partnerConfig r c hc hlt) r.val =
        -(dualLeftRange c (r.val + 1) m *
          rectAntiNormalOrder (dualRightPoly (partnerConfig r c hc hlt) r.val)) := by
      unfold dualDeltaConfig
      rw [hp_left, neg_mul]
    rw [hp_dc, mul_sub, ← dualDeltaConfig, smul_sub, units_neg_smul, smul_neg, neg_neg,
      sub_add_cancel]
  · have hge : r ≤ c.σ.symm r := le_of_not_gt hlt
    rw [fiber_lambdaStep_of_ge r hc hge, Finset.sum_singleton, hdc_r, dualD_mul_rightPoly r hc]
    split_ifs
    rw [sub_zero, ← dualDeltaConfig]

/-- Full-run dual fiber identity from stage $0$ to $m$. -/
theorem dual_capelli_full_fiber_identity {m n : ℕ} {R : Type*} [CommRing R]
    {c : CapelliConfig m} (hc : c.inFinal) :
    c.σ.sign • dualDeltaConfig (n := n) (R := R) c m =
      ∑ c' ∈ Finset.univ.filter (fun c' : CapelliConfig m => lambdaFull c' = c),
        c'.σ.sign • dualDeltaConfig (n := n) (R := R) c' 0 := by
  have aux : ∀ (s : ℕ) (hsm : s ≤ m) (d : CapelliConfig m), d.inStage s →
      d.σ.sign • dualDeltaConfig (n := n) (R := R) d s =
        ∑ c' ∈ Finset.univ.filter (fun c' : CapelliConfig m => lambdaRange 0 s c' = d),
          c'.σ.sign • dualDeltaConfig (n := n) (R := R) c' 0 := by
    intro s
    induction s with
    | zero =>
      intro _ d _
      have hset :
          Finset.univ.filter (fun c' : CapelliConfig m => lambdaRange 0 0 c' = d) = {d} := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lambdaRange_self,
          Finset.mem_singleton]
      rw [hset, Finset.sum_singleton]
    | succ t iht =>
      intro hsm d hd
      rw [dual_capelli_step_identity ⟨t, hsm⟩ hd]
      have hstep : ∀ e ∈ Finset.univ.filter
          (fun e : CapelliConfig m => e.inStage t ∧ lambdaStep ⟨t, hsm⟩ e = d),
          e.σ.sign • dualDeltaConfig (n := n) (R := R) e t =
            ∑ c' ∈ Finset.univ.filter (fun c' : CapelliConfig m => lambdaRange 0 t c' = e),
              c'.σ.sign • dualDeltaConfig c' 0 := by
        intro e he
        exact iht (le_of_lt hsm) e (Finset.mem_filter.mp he).2.1
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
      · congr 1
        ext c'
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          lambdaRange_succ (Nat.zero_le t) hsm]
        constructor
        · rintro ⟨e, ⟨_, hle⟩, hlr⟩
          exact hlr.symm ▸ hle
        · intro hl
          exact ⟨lambdaRange 0 t c',
            ⟨inStage_lambdaRange (Nat.zero_le t) (le_of_lt hsm) (CapelliConfig.inStage_zero c'),
              hl⟩, rfl⟩
      · intro e₁ _ e₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c' hc₁ hc₂
        exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
  exact aux m (le_refl m) c hc

/-! ### Dual Capelli Operator Identity (Section 6, lines 479--494) -/

/-- Summing `dualDeltaConfig c 0` over all $\varphi$ for a fixed $\sigma$ yields
$\prod_{i=m-1}^0 (d_{\sigma(i)i} - \delta_{\sigma(i)i} i)$. -/
theorem sum_dualDeltaConfig_zero_of_perm {m n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin m)) :
    (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig m => c.σ = σ),
        dualDeltaConfig (n := n) (R := R) c 0) =
      ((List.finRange m).reverse.map fun i =>
        dualD (σ i) i - if σ i = i then (i.val : RectDiffOp m n R) else 0).prod := by
  let T : Fin m → Type := fun i => {k : Fin m // k ≤ i ∧ (σ i ≠ i → k = i)}
  let e : {c : CapelliConfig m // c.σ = σ} ≃ ((i : Fin m) → T i) :=
    { toFun := fun c i =>
        ⟨c.1.φ i, ⟨c.1.φ_le i, fun hne => c.1.φ_nonfix i (by rwa [c.2])⟩⟩
      invFun := fun g =>
        ⟨⟨σ, fun i => (g i).1, fun i => (g i).2.1, fun i hne => (g i).2.2 hne⟩, rfl⟩
      left_inv := fun ⟨c, hc⟩ => Subtype.ext (CapelliConfig.ext hc.symm rfl)
      right_inv := fun _ => rfl }
  have hterm : ∀ c : {c : CapelliConfig m // c.σ = σ},
      dualDeltaConfig (n := n) (R := R) c.1 0 =
        ((List.finRange m).reverse.map fun i =>
          if (e c i).1 = i then dualD (σ i) i else -1).prod := by
    intro ⟨c, hc⟩
    unfold dualDeltaConfig
    rw [dualRightPoly_zero, rectAntiNormalOrder, antiNormalOrder_one, mul_one,
      dualLeftRange_zero_eq_list_prod]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [tildeDualDeltaPoly_eq_ite_phi]
    change antiNormalOrder (rectVars m n)
        (if c.φ i = i then DualDeltaPoly (c.σ i) i else -1) =
      if c.φ i = i then dualD (σ i) i else -1
    by_cases hφ : c.φ i = i
    · simp only [hφ, ↓reduceIte, hc]
      exact rectAntiNormalOrder_DualDeltaPoly (σ i) i
    · simp only [hφ, ↓reduceIte, map_neg, antiNormalOrder_one]
  let S_perm := Finset.univ.filter (fun c : CapelliConfig m => c.σ = σ)
  change (∑ c ∈ S_perm, dualDeltaConfig (n := n) (R := R) c 0) = _
  rw [← Finset.sum_coe_sort S_perm]
  have hsub : (∑ x : S_perm, dualDeltaConfig (n := n) (R := R) x.1 0) =
      ∑ c : {c : CapelliConfig m // c.σ = σ}, dualDeltaConfig (n := n) (R := R) c.1 0 := by
    let e_mem : S_perm ≃ {c : CapelliConfig m // c.σ = σ} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Equiv.sum_comp e_mem fun c => dualDeltaConfig c.1 0
  rw [hsub]
  simp_rw [hterm]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [sum_pi_finRange_reverse_prod T (fun i t => if t.1 = i then dualD (σ i) i else -1)]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hfix : σ i = i
  · simp only [hfix, ↓reduceIte]
    let top : T i := ⟨i, ⟨le_refl i, fun hne => False.elim (hne hfix)⟩⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ top)]
    have htop : (if top.1 = i then dualD (n := n) (R := R) i i else -1) = dualD i i := by
      simp only [top, ↓reduceIte]
    have herase_val : ∀ t ∈ Finset.univ.erase top,
        (if t.1 = i then dualD (n := n) (R := R) i i else -1) = -1 := by
      intro t ht
      have hne_top : t ≠ top := (Finset.mem_erase.mp ht).1
      have hne_val : t.1 ≠ i := fun h => hne_top (Subtype.ext h)
      simp only [hne_val, ↓reduceIte]
    rw [htop, Finset.sum_congr rfl herase_val, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ top), Finset.card_univ]
    have hcard_Ti : Fintype.card (T i) = i.val + 1 := by
      let eTi : T i ≃ Fin (i.val + 1) :=
        { toFun := fun k => ⟨k.1.val, Nat.lt_succ_of_le k.2.1⟩
          invFun := fun b =>
            ⟨⟨b.val, lt_of_lt_of_le b.isLt i.isLt⟩,
              ⟨Nat.le_of_lt_succ b.isLt, fun hne => False.elim (hne hfix)⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      rw [Fintype.card_congr eTi, Fintype.card_fin]
    rw [hcard_Ti, Nat.add_sub_cancel, smul_neg, nsmul_one, sub_eq_add_neg]
  · simp only [hfix, ↓reduceIte, sub_zero]
    let _ : Unique (T i) :=
      { default := ⟨i, ⟨le_refl i, fun _ => rfl⟩⟩
        uniq := fun k => Subtype.ext (k.2.2 hfix) }
    rw [Fintype.sum_unique]
    have hdef : (default : T i).1 = i := rfl
    simp only [hdef, ↓reduceIte]

private theorem conjRowRev_dualD_rev {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    conjRowRev (dualD (n := n) (R := R) (Fin.rev i) (Fin.rev j)) = dualD i j := by
  unfold dualD
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, conjRowRev_pderivOp, conjRowRev_mulPoly]
  have hx : rowRevAlgEquiv m n R (MvPolynomial.X (Fin.rev j, k)) = MvPolynomial.X (j, k) := by
    change MvPolynomial.rename (rowRevEquiv m n) (MvPolynomial.X (Fin.rev j, k)) = _
    rw [MvPolynomial.rename_X, rowRevEquiv_apply, Fin.rev_rev]
  rw [hx, rowRevEquiv_apply, Fin.rev_rev]

/-- **Dual Capelli Operator Identity** (`arXiv:2006.10047v1`, Section 6, lines 479--494):
In the ring of polynomial differential operators on $R[x_{ij} : 0 \le i, j < n]$,
$$\mathrm{colDet}\bigl(d_{ij} - \delta_{ij}(n - 1 - i)\bigr) =
\det\left(\frac{\partial}{\partial x_{ij}}\right) \cdot \det(x_{ij}).$$ -/
theorem dual_capelli_identity (n : ℕ) (R : Type*) [CommRing R] :
    colDet (dualCapelliMatrix n R) =
      colDet (pderivMatrix n R) * mulPoly (Matrix.det (xMatrix n R)) := by
  -- Step 1: Sum the dual bijection identity in `Fin.rev`-order.
  have hrev_id : colDet (fun i j : Fin n =>
      dualD (Fin.rev i) (Fin.rev j) -
        if i = j then ((n - 1 - i.val : ℕ) : RectDiffOp n n R) else 0) =
      rectAntiNormalOrder (Matrix.det (Matrix.of fun i j : Fin n =>
        DualDeltaPoly (n := n) (R := R) i j)) := by
    have hlhs_rev : colDet (fun i j : Fin n =>
        dualD (Fin.rev i) (Fin.rev j) -
          if i = j then ((n - 1 - i.val : ℕ) : RectDiffOp n n R) else 0) =
        revColDet (fun i j : Fin n =>
          dualD i j - if i = j then (j.val : RectDiffOp n n R) else 0) := by
      rw [revColDet_eq_colDet_rev]
      congr 1
      funext i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Fin.val_rev]
        have hsub_eq : n - 1 - i.val = n - (i.val + 1) := by omega
        rw [hsub_eq]
      · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_inj.mp h)
        simp only [hij, hrev_ne, ↓reduceIte]
    have hrev_sum : revColDet (fun i j : Fin n =>
        dualD i j - if i = j then (j.val : RectDiffOp n n R) else 0) =
        ∑ c : CapelliConfig n, c.σ.sign • dualDeltaConfig (n := n) (R := R) c 0 := by
      rw [revColDet_def]
      rw [← Finset.sum_fiberwise_of_maps_to (g := CapelliConfig.σ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro σ _
      have hpull : (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ),
          c.σ.sign • dualDeltaConfig (n := n) (R := R) c 0) =
          σ.sign • ∑ c ∈ Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ),
            dualDeltaConfig (n := n) (R := R) c 0 := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        rw [(Finset.mem_filter.mp hc).2]
      rw [hpull, sum_dualDeltaConfig_zero_of_perm σ]
    have hfull_sum : (∑ c : CapelliConfig n, c.σ.sign • dualDeltaConfig (n := n) (R := R) c 0) =
        ∑ σ : Equiv.Perm (Fin n),
          σ.sign • dualDeltaConfig (n := n) (R := R) (CapelliConfig.ofPerm σ) n := by
      let targetPerm (c : CapelliConfig n) : Equiv.Perm (Fin n) := (lambdaFull c).σ
      have hmap : ∀ c : CapelliConfig n,
          lambdaFull c = CapelliConfig.ofPerm (targetPerm c) := by
        intro c
        have hfin := inFinal_lambdaFull c
        refine CapelliConfig.ext rfl ?_
        funext k
        exact (CapelliConfig.inFinal_iff_eq_id (lambdaFull c)).mp hfin k
      rw [← Finset.sum_fiberwise_of_maps_to (g := targetPerm) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro σ _
      have hfib : Finset.univ.filter (fun c : CapelliConfig n => targetPerm c = σ) =
          Finset.univ.filter
            (fun c : CapelliConfig n => lambdaFull c = CapelliConfig.ofPerm σ) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [hmap c, h], fun h => congrArg CapelliConfig.σ h⟩
      rw [hfib, ← dual_capelli_full_fiber_identity (CapelliConfig.inFinal_ofPerm σ),
        CapelliConfig.ofPerm_σ]
    have hdet_rhs : (∑ σ : Equiv.Perm (Fin n),
        σ.sign • dualDeltaConfig (n := n) (R := R) (CapelliConfig.ofPerm σ) n) =
        rectAntiNormalOrder (Matrix.det (Matrix.of fun i j : Fin n =>
          DualDeltaPoly (n := n) (R := R) i j)) := by
      rw [Matrix.det_apply, map_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Units.smul_def, Units.smul_def, map_zsmul]
      congr 1
      unfold dualDeltaConfig
      rw [dualLeftRange_self, one_mul]
      congr 1
      unfold dualRightPoly
      have huniv : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact i.isLt
      rw [huniv]
      apply Finset.prod_congr rfl
      intro i _
      rw [tildeDualDeltaPoly_eq_ite_phi, CapelliConfig.ofPerm_φ, CapelliConfig.ofPerm_σ]
      simp only [↓reduceIte, Matrix.of_apply]
    rw [hlhs_rev, hrev_sum, hfull_sum, hdet_rhs]
  -- Step 2: Conjugate by `conjRowRev` and factor `Matrix.of DualDeltaPoly = Yb * Xbᵀ`.
  have hconj := congrArg conjRowRev hrev_id
  rw [ringHom_colDet] at hconj
  have hlhs_eq : colDet (dualCapelliMatrix n R) =
      colDet (fun i j : Fin n =>
        conjRowRev (dualD (Fin.rev i) (Fin.rev j) -
          if i = j then ((n - 1 - i.val : ℕ) : RectDiffOp n n R) else 0)) := by
    congr 1
    funext i j
    unfold dualCapelliMatrix
    rw [map_sub, conjRowRev_dualD_rev]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_natCast]
    · simp only [hij, ↓reduceIte, map_zero]
  rw [hlhs_eq, hconj]
  let Xb : Matrix (Fin n) (Fin n) (RectBipoly n n R) :=
    RingHom.mapMatrix inlEmbed.toRingHom (xMatrix n R)
  let Yb : Matrix (Fin n) (Fin n) (RectBipoly n n R) :=
    RingHom.mapMatrix inrEmbed.toRingHom (xMatrix n R)
  have hDual_mul : (Matrix.of fun i j : Fin n => DualDeltaPoly (n := n) (R := R) i j) =
      Yb * Xb.transpose := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Xb, Yb,
      RingHom.mapMatrix_apply, Matrix.map_apply, xMatrix_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, inlEmbed_X, inrEmbed_X, DualDeltaPoly]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [hDual_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, ← RingHom.map_det]
  change conjRowRev (rectAntiNormalOrder
      (inrEmbed (Matrix.det (xMatrix n R)) * inlEmbed (Matrix.det (xMatrix n R)))) = _
  rw [mul_comm (inrEmbed _), rectAntiNormalOrder,
    antiNormalOrder_pure_mul (rectVars n n) (nodup_rectVars n n) (mem_rectVars n n),
    ← rectEvalPDeriv_apply, map_mul, conjRowRev_rectEvalPDeriv, conjRowRev_mulPoly]
  have hrev_det : rowRevAlgEquiv n n R (Matrix.det (xMatrix n R)) =
      (finRevPerm n).sign • Matrix.det (xMatrix n R) :=
    rowRevAlgEquiv_det_submatrix id
  have hmul_zsmul : mulPoly (((finRevPerm n).sign : ℤ) • Matrix.det (xMatrix n R)) =
      ((finRevPerm n).sign : ℤ) • mulPoly (Matrix.det (xMatrix n R)) :=
    map_zsmul (mulPolyRingHom (RectVar n n) R) ((finRevPerm n).sign : ℤ)
      (Matrix.det (xMatrix n R))
  rw [hrev_det, Units.smul_def, map_zsmul rectEvalPDeriv, hmul_zsmul, smul_mul_smul_comm, ← sq]
  have hsq : ((finRevPerm n).sign : ℤ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]
  rw [hsq, one_smul]
  congr 1
  rw [map_det_eq_colDet rectEvalPDeriv (xMatrix n R)]
  congr 1
  funext i j
  exact evalPDeriv_X (rectVars n n) (nodup_rectVars n n) (mem_rectVars n n) (i, j)

/-! ### Eigenvalue Actions on $\det(x_{ij})^r$ and Cayley's Identity (Section 6) -/

theorem polarD_apply {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m)
    (f : RectPoly m n R) :
    polarD i j f = ∑ k : Fin n, MvPolynomial.X (i, k) * MvPolynomial.pderiv (j, k) f := by
  rw [polarD_def, LinearMap.sum_apply]
  rfl

/-- `polarD i j` is a first-order polynomial derivation on `RectPoly m n R`. -/
theorem polarD_mul {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m)
    (f g : RectPoly m n R) :
    polarD i j (f * g) = f * polarD i j g + polarD i j f * g := by
  simp only [polarD_apply, MvPolynomial.pderiv_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Polarization eigenvalue action on $\det(x_{ij})$ (used in Section 6, lines 507--508):
$D_{pq} \det(x_{ij}) = \delta_{pq} \det(x_{ij})$. -/
theorem polarD_det {n : ℕ} {R : Type*} [CommRing R] (p q : Fin n) :
    polarD p q (Matrix.det (xMatrix n R)) =
      if p = q then Matrix.det (xMatrix n R) else 0 := by
  let X' : Matrix (Fin n) (Fin n) (RectPoly n n R) :=
    Matrix.of fun i j => if i = q then MvPolynomial.X (p, j) else MvPolynomial.X (i, j)
  have hdet_X' : polarD p q (Matrix.det (xMatrix n R)) = Matrix.det X' := by
    rw [Matrix.det_apply, Matrix.det_apply, map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    congr 1
    let k₀ : Fin n := σ.symm q
    rw [polarD_apply, Finset.sum_eq_single k₀]
    · simp only [xMatrix_apply]
      rw [pderiv_finset_prod, Finset.sum_eq_single k₀]
      · have hσk₀ : σ k₀ = q := Equiv.apply_symm_apply σ q
        rw [hσk₀, MvPolynomial.pderiv_X_self, one_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
        congr 1
        · simp only [X', Matrix.of_apply, hσk₀, ↓reduceIte]
        · apply Finset.prod_congr rfl
          intro m hm
          have hmk₀ : m ≠ k₀ := (Finset.mem_erase.mp hm).1
          have hσm_ne : σ m ≠ q := by
            intro hσm
            apply hmk₀
            calc m = σ.symm (σ m) := (Equiv.symm_apply_apply σ m).symm
              _ = k₀ := congrArg σ.symm hσm
          simp only [X', Matrix.of_apply, hσm_ne, ↓reduceIte]
      · intro m _ hmk₀
        have hne : (σ m, m) ≠ (q, k₀) := fun h => hmk₀ (Prod.mk.inj h).2
        rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul]
      · intro hk₀_not
        exact False.elim (hk₀_not (Finset.mem_univ k₀))
    · intro k _ hkk₀
      simp only [xMatrix_apply]
      rw [pderiv_finset_prod]
      have hsum0 : (∑ m : Fin n, MvPolynomial.pderiv (q, k) (MvPolynomial.X (σ m, m)) *
          ∏ l ∈ Finset.univ.erase m, MvPolynomial.X (R := R) (σ l, l)) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        have hne : (σ m, m) ≠ (q, k) := by
          intro h
          rcases Prod.mk.inj h with ⟨h₁, rfl⟩
          apply hkk₀
          calc m = σ.symm (σ m) := (Equiv.symm_apply_apply σ m).symm
            _ = k₀ := congrArg σ.symm h₁
        rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul]
      rw [hsum0, mul_zero]
    · intro hk₀_not
      exact False.elim (hk₀_not (Finset.mem_univ k₀))
  rw [hdet_X']
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [X', xMatrix_apply, Matrix.of_apply]
    by_cases hi : i = p
    · subst hi
      simp only [↓reduceIte]
    · simp only [hi, ↓reduceIte]
  · simp only [hpq, ↓reduceIte]
    apply Matrix.det_zero_of_row_eq hpq
    funext j
    simp only [X', Matrix.of_apply, hpq, ↓reduceIte]

/-- Polarization eigenvalue action on $\det(x_{ij})^r$ (used in Section 6, lines 507--508):
$D_{pq} (\det(x_{ij})^r) = r \delta_{pq} \det(x_{ij})^r$. -/
theorem polarD_det_pow {n : ℕ} {R : Type*} [CommRing R] (p q : Fin n) (r : ℕ) :
    polarD p q (Matrix.det (xMatrix n R) ^ r) =
      if p = q then (r : R) • Matrix.det (xMatrix n R) ^ r else 0 := by
  induction r with
  | zero =>
    simp only [pow_zero, polarD_apply, MvPolynomial.pderiv_one, mul_zero,
      Finset.sum_const_zero, Nat.cast_zero, zero_smul, ite_self]
  | succ t iht =>
    rw [pow_succ, polarD_mul, iht, polarD_det]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, smul_mul_assoc, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        add_comm]
    · simp only [hpq, ↓reduceIte, mul_zero, zero_mul, add_zero]

/-- Dual polarization eigenvalue action on $\det(x_{ij})^r$ (Section 6, line 507):
$d_{ij} (\det(x_{ij})^r) = (r + n) \delta_{ij} \det(x_{ij})^r$. -/
theorem dualD_det_pow {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (r : ℕ) :
    dualD i j (Matrix.det (xMatrix n R) ^ r) =
      if i = j then ((r + n : ℕ) : R) • Matrix.det (xMatrix n R) ^ r else 0 := by
  rw [dualD_eq_polarD_add]
  change polarD j i (Matrix.det (xMatrix n R) ^ r) +
      (if i = j then (n : RectDiffOp n n R) else 0) (Matrix.det (xMatrix n R) ^ r) = _
  rw [polarD_det_pow]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hn_apply : ((n : RectDiffOp n n R)) (Matrix.det (xMatrix n R) ^ r) =
        (n : R) • Matrix.det (xMatrix n R) ^ r := by
      change (n • (1 : RectDiffOp n n R)) (Matrix.det (xMatrix n R) ^ r) = _
      rw [LinearMap.smul_apply, one_apply_eq_self, ← Nat.cast_smul_eq_nsmul R]
    rw [hn_apply, Nat.cast_add, add_smul]
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte, LinearMap.zero_apply, add_zero]

/-- Diagonal-eigenvalue evaluation of `colDet M` on a common eigenvector `v`:
if $M_{ij}(v) = \delta_{ij} d_i \cdot v$ for all $i, j$, then
$(\mathrm{colDet} M)(v) = \bigl(\prod_i d_i\bigr) \cdot v$. -/
theorem colDet_apply_eigen {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    {n : ℕ} (M : Fin n → Fin n → Module.End R P) (v : P) (d : Fin n → R)
    (heig : ∀ i j : Fin n, M i j v = if i = j then d i • v else 0) :
    colDet M v = (∏ i : Fin n, d i) • v := by
  have hdiag : ∀ L : List (Fin n),
      ((L.map fun j => M j j).prod) v = (L.map d).prod • v := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_apply_eq_self, one_smul]
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      change M a a (((as.map fun j => M j j).prod) v) = _
      rw [ih, map_smul, heig a a]
      simp only [↓reduceIte, smul_smul, mul_comm (d a)]
  have hoff : ∀ (σ : Equiv.Perm (Fin n)) (L : List (Fin n)),
      (∃ j ∈ L, σ j ≠ j) →
      ((L.map fun j => M (σ j) j).prod) v = 0 := by
    intro σ L
    induction L with
    | nil =>
      rintro ⟨_, hmem, _⟩
      exact False.elim (List.not_mem_nil hmem)
    | cons a as ih =>
      intro hex
      simp only [List.map_cons, List.prod_cons]
      change M (σ a) a (((as.map fun j => M (σ j) j).prod) v) = 0
      by_cases has : ∃ j ∈ as, σ j ≠ j
      · rw [ih has, map_zero]
      · push Not at has
        rcases hex with ⟨j, hj_mem, hj_ne⟩
        rcases List.mem_cons.mp hj_mem with rfl | hj_as
        · have heq_as : (as.map fun k => M (σ k) k) = as.map fun k => M k k := by
            apply List.map_congr_left
            intro k hk
            rw [has k hk]
          rw [heq_as, hdiag as, map_smul, heig (σ j) j]
          simp only [hj_ne, ↓reduceIte, smul_zero]
        · exact False.elim (hj_ne (has j hj_as))
  rw [colDet_def, LinearMap.sum_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one, one_smul, Equiv.Perm.one_apply]
    rw [hdiag (List.finRange n), ← Fin.prod_univ_def]
  · intro σ _ hσ1
    have hex : ∃ j ∈ List.finRange n, σ j ≠ j := by
      by_contra hnot
      push Not at hnot
      apply hσ1
      apply Equiv.ext
      intro j
      exact hnot j (List.mem_finRange j)
    rw [Units.smul_def, LinearMap.smul_apply, hoff σ (List.finRange n) hex, smul_zero]
  · intro h1_not
    exact False.elim (h1_not (Finset.mem_univ 1))

/-- **Cayley Identity** in shifted exponent form $s = r + 1$ (`arXiv:2006.10047v1`, Section 6,
lines 509--522): for every $r \in \mathbb{N}$,
$$\det\left(\frac{\partial}{\partial x_{ij}}\right)\bigl(\det(x_{ij})^{r + 1}\bigr) =
\Bigl(\prod_{i=0}^{n-1} (r + 1 + i)\Bigr)\,\det(x_{ij})^r.$$ -/
theorem cayley_identity_succ (n : ℕ) (R : Type*) [CommRing R] (r : ℕ) :
    colDet (pderivMatrix n R) (Matrix.det (xMatrix n R) ^ (r + 1)) =
      (∏ i : Fin n, ((r + 1 + i.val : ℕ) : R)) • Matrix.det (xMatrix n R) ^ r := by
  have hop := congrArg (fun T : RectDiffOp n n R => T (Matrix.det (xMatrix n R) ^ r))
    (dual_capelli_identity n R)
  have hrhs : (colDet (pderivMatrix n R) * mulPoly (Matrix.det (xMatrix n R)))
      (Matrix.det (xMatrix n R) ^ r) =
      colDet (pderivMatrix n R) (Matrix.det (xMatrix n R) ^ (r + 1)) := by
    change colDet (pderivMatrix n R)
        (Matrix.det (xMatrix n R) * Matrix.det (xMatrix n R) ^ r) = _
    rw [← pow_succ']
  rw [hrhs] at hop
  rw [← hop]
  apply colDet_apply_eigen (dualCapelliMatrix n R) (Matrix.det (xMatrix n R) ^ r)
    (fun i => ((r + 1 + i.val : ℕ) : R))
  intro i j
  unfold dualCapelliMatrix
  change dualD i j (Matrix.det (xMatrix n R) ^ r) -
      (if i = j then ((n - 1 - i.val : ℕ) : RectDiffOp n n R) else 0)
        (Matrix.det (xMatrix n R) ^ r) = _
  rw [dualD_det_pow]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hshift_apply : ((n - 1 - i.val : ℕ) : RectDiffOp n n R)
        (Matrix.det (xMatrix n R) ^ r) =
        ((n - 1 - i.val : ℕ) : R) • Matrix.det (xMatrix n R) ^ r := by
      change ((n - 1 - i.val) • (1 : RectDiffOp n n R)) (Matrix.det (xMatrix n R) ^ r) = _
      rw [LinearMap.smul_apply, one_apply_eq_self, ← Nat.cast_smul_eq_nsmul R]
    have hnat : r + n = (r + 1 + i.val) + (n - 1 - i.val) := by omega
    rw [hshift_apply, ← sub_smul, hnat, Nat.cast_add, add_sub_cancel_right]
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, sub_zero]

/-- **Cayley Identity** (`arXiv:2006.10047v1`, Section 6, lines 509--522):
for every integer exponent $s \ge 1$,
$$\det\left(\frac{\partial}{\partial x_{ij}}\right)\bigl(\det(x_{ij})^s\bigr) =
s(s + 1)\cdots(s + n - 1)\,\det(x_{ij})^{s - 1}.$$ -/
theorem cayley_identity (n : ℕ) (R : Type*) [CommRing R] {s : ℕ} (hs : 1 ≤ s) :
    colDet (pderivMatrix n R) (Matrix.det (xMatrix n R) ^ s) =
      (∏ i : Fin n, ((s + i.val : ℕ) : R)) • Matrix.det (xMatrix n R) ^ (s - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa only [Nat.add_sub_cancel_right] using cayley_identity_succ n R r

/-- Specialization of the Cayley identity at $s = 1$ (Section 6, line 457):
$\det\left(\frac{\partial}{\partial x_{ij}}\right)\bigl(\det(x_{ij})\bigr) = n!$. -/
theorem cayley_identity_one (n : ℕ) (R : Type*) [CommRing R] :
    colDet (pderivMatrix n R) (Matrix.det (xMatrix n R)) =
      (Nat.factorial n : RectPoly n n R) := by
  have hprod_nat : (∏ i : Fin n, (1 + i.val)) = Nat.factorial n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Fin.prod_univ_castSucc, Nat.factorial_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have h1 := cayley_identity n R (le_refl 1)
  simp only [pow_one, Nat.sub_self, pow_zero] at h1
  rw [h1, ← Nat.cast_prod, hprod_nat, Nat.cast_smul_eq_nsmul, nsmul_one]

end Papers.arxiv_2006_10047
