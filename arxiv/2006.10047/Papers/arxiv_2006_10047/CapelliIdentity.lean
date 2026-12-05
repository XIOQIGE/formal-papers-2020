module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "A bijection proof of the Capelli's identity", arXiv:2006.10047 (v1),
https://arxiv.org/abs/2006.10047. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2006_10047.Config
public import Papers.arxiv_2006_10047.DiffOperators

/-! # Bijection Proof of Capelli's Identity (Sections 1 and 3)

This module formalizes Sections 1 and 3 of Rui Xiong, *A bijection proof of the Capelli's
identity* (`arXiv:2006.10047v1`), parameterized over any $m \times n$ rectangular variable array so
that Section 4 (`CapelliCauchyBinet.lean`) can reuse the algorithmic telescope directly, and
specialized to $m = n$ for the classical Capelli identity.

## Main declarations

- `polarD`: polarization operators $D_{ij} = \sum_{k=1}^n x_{ik} \partial/\partial x_{jk}$
  (Section 1, line 34).
- `capelliMatrix`: shifted Capelli operator matrix $A_{ij} = D_{ij} + \delta_{ij}(n - 1 - i)$
  (Section 1, line 55).
- `DeltaPoly`, `tildeDeltaPoly`, `deltaConfig`: auxiliary polynomials $\Delta_{ij}$, configuration
  factors $\tilde{\Delta}_{\sigma(i)i}$, and configuration operators $\Delta(\sigma, \varphi, m)$
  (Section 3, lines 145--159).
- `capelli_step_identity`: **Theorem 1** (Section 3, lines 162--164), the fiberwise step identity
  $(-1)^\sigma \Delta(\sigma, \varphi, m + 1) = \sum_{\Lambda^m(\sigma', \varphi') =
  (\sigma, \varphi)} (-1)^{\sigma'} \Delta(\sigma', \varphi', m)$.
- `capelli_range_fiber_identity`: partial-run telescope (Section 4, line 233).
- `capelli_full_fiber_identity`: **Corollary 2** (`\label{MainResultofCapelli}`, Section 3,
  lines 193--196).
- `capelli_reversed_identity`: summed identity in descending order (Section 3, lines 221--227).
- `capelli_identity`: **Classical Capelli's Identity** (Section 1, lines 36--55, and Section 3,
  line 228).
-/

@[expose] public section

namespace Papers.arxiv_2006_10047

/-! ### Rectangular Indeterminate Space $m \times n$ -/

/-- Index type `Fin m × Fin n` for an $m \times n$ matrix of indeterminates $x_{ik}$. -/
abbrev RectVar (m n : ℕ) := Fin m × Fin n

/-- Polynomial ring $R[x_{ik} : 0 \le i < m,\; 0 \le k < n]$. -/
abbrev RectPoly (m n : ℕ) (R : Type*) [CommRing R] := MvPolynomial (RectVar m n) R

/-- Auxiliary bipolynomial ring $R[x_{ik}, y_{jk}]$. -/
abbrev RectBipoly (m n : ℕ) (R : Type*) [CommRing R] := Bipoly (RectVar m n) R

/-- Differential operator algebra $\mathrm{End}_R(R[x_{ik}])$. -/
abbrev RectDiffOp (m n : ℕ) (R : Type*) [CommRing R] := DiffEnd (RectVar m n) R

/-- Canonical duplicate-free enumeration of `Fin m × Fin n`. -/
def rectVars (m n : ℕ) : List (RectVar m n) :=
  (List.finRange m).flatMap fun i => (List.finRange n).map fun j => (i, j)

private theorem nodup_flatMap_pair {α β : Type*} {la : List α} {lb : List β}
    (ha : la.Nodup) (hb : lb.Nodup) :
    (la.flatMap fun a => lb.map fun b => (a, b)).Nodup := by
  induction la with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp ha with ⟨ha_not_mem, has_nd⟩
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih has_nd, ?_⟩
    · exact hb.map fun b₁ b₂ h => (Prod.mk.inj h).2
    · intro x hx₁ y hx₂ hxy
      subst hxy
      rcases List.mem_map.mp hx₁ with ⟨b₁, _, rfl⟩
      rcases List.mem_flatMap.mp hx₂ with ⟨a₂, ha₂, hx₂'⟩
      rcases List.mem_map.mp hx₂' with ⟨b₂, _, heq⟩
      exact ha_not_mem ((Prod.mk.inj heq).1 ▸ ha₂)

theorem nodup_rectVars (m n : ℕ) : (rectVars m n).Nodup :=
  nodup_flatMap_pair (List.nodup_finRange m) (List.nodup_finRange n)

theorem mem_rectVars (m n : ℕ) (v : RectVar m n) : v ∈ rectVars m n := by
  unfold rectVars
  exact List.mem_flatMap.mpr
    ⟨v.1, List.mem_finRange v.1, List.mem_map.mpr ⟨v.2, List.mem_finRange v.2, Prod.eta v⟩⟩

/-- Normal-ordering map $F \mapsto F(\partial)$ on `RectBipoly m n R`
(Section 3, line 147). -/
noncomputable def rectNormalOrder {m n : ℕ} {R : Type*} [CommRing R] :
    RectBipoly m n R →ₗ[R] RectDiffOp m n R :=
  normalOrder (rectVars m n)

theorem rectNormalOrder_apply {m n : ℕ} {R : Type*} [CommRing R]
    (F : RectBipoly m n R) :
    rectNormalOrder F = normalOrder (rectVars m n) F := rfl

/-- Partial-derivative ring homomorphism $H(y) \mapsto H(\partial/\partial x)$ on
`RectPoly m n R`. -/
noncomputable def rectEvalPDeriv {m n : ℕ} {R : Type*} [CommRing R] :
    RectPoly m n R →+* RectDiffOp m n R :=
  evalPDeriv (rectVars m n) (nodup_rectVars m n) (mem_rectVars m n)

theorem rectEvalPDeriv_apply {m n : ℕ} {R : Type*} [CommRing R]
    (H : RectPoly m n R) :
    rectEvalPDeriv H =
      evalPDeriv (rectVars m n) (nodup_rectVars m n) (mem_rectVars m n) H := rfl

/-! ### Polarization Operators $D_{ij}$ and Bipolynomials $\Delta_{ij}$ -/

/-- Polarization differential operator
$D_{ij} = \sum_{k=0}^{n-1} x_{ik} \frac{\partial}{\partial x_{jk}}$ (Section 1, line 34). -/
noncomputable def polarD {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    RectDiffOp m n R :=
  ∑ k : Fin n, mulPoly (MvPolynomial.X (i, k)) * pderivOp (j, k)

theorem polarD_def {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    polarD (n := n) (R := R) i j =
      ∑ k : Fin n, mulPoly (MvPolynomial.X (i, k)) * pderivOp (j, k) := rfl

/-- Bipolynomial $\Delta_{ij} = \sum_{k=0}^{n-1} x_{ik} y_{jk} \in R[x, y]$
(Section 3, line 145). -/
noncomputable def DeltaPoly {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    RectBipoly m n R :=
  ∑ k : Fin n, xVar (i, k) * yVar (j, k)

theorem DeltaPoly_def {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    DeltaPoly (n := n) (R := R) i j = ∑ k : Fin n, xVar (i, k) * yVar (j, k) := rfl

@[simp]
theorem rectNormalOrder_DeltaPoly {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    rectNormalOrder (DeltaPoly (n := n) (R := R) i j) = polarD i j := by
  unfold rectNormalOrder DeltaPoly polarD
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [normalOrder_mul_yVar (nodup_rectVars m n) (mem_rectVars m n (j, k)),
    ← mul_one (xVar (i, k)), normalOrder_xVar_mul, normalOrder_one, mul_one]

/-- Shifted rectangular Capelli operator matrix $A_{ij} = D_{ij} + \delta_{ij}(m - 1 - i)$
(Section 1, line 55, for $m = n$; Section 4 repaired shift for $m \le n$). -/
noncomputable def rectCapelliMatrix (m n : ℕ) (R : Type*) [CommRing R] (i j : Fin m) :
    RectDiffOp m n R :=
  polarD i j + if i = j then ((m - 1 - i.val : ℕ) : RectDiffOp m n R) else 0

theorem rectCapelliMatrix_apply (m n : ℕ) (R : Type*) [CommRing R] (i j : Fin m) :
    rectCapelliMatrix m n R i j =
      polarD i j + if i = j then ((m - 1 - i.val : ℕ) : RectDiffOp m n R) else 0 := rfl

/-- Square Capelli matrix $A_{ij} = D_{ij} + \delta_{ij}(n - 1 - i)$ (Section 1, line 55). -/
noncomputable abbrev capelliMatrix (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → Fin n → RectDiffOp n n R :=
  rectCapelliMatrix n n R

/-- Square matrix of coordinate polynomials $(x_{ij})_{i,j \in \mathrm{Fin}\,n}$. -/
noncomputable def xMatrix (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) (RectPoly n n R) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

@[simp]
theorem xMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    xMatrix n R i j = MvPolynomial.X (i, j) := rfl

/-- Square matrix of partial derivative operators $(\partial/\partial x_{ij})_{i,j}$. -/
noncomputable def pderivMatrix (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    RectDiffOp n n R :=
  pderivOp (i, j)

/-! ### Configuration Operators $\Delta(\sigma, \varphi, m)$ (Section 3, lines 151--159) -/

/-- Configuration polynomial factor $\tilde{\Delta}_{\sigma(i)i}$ (Section 3, lines 156--159):
equals $\Delta_{\sigma(i)i}$ when $i \ne \sigma(i)$ or $\varphi(i) = i$, and $1$ otherwise. -/
noncomputable def tildeDeltaPoly {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (i : Fin m) : RectBipoly m n R :=
  if i ≠ c.σ i ∨ c.φ i = i then DeltaPoly (c.σ i) i else 1

/-- Because `c.φ_nonfix` enforces $\varphi(i) = i$ whenever $\sigma(i) \ne i$, the condition
$i \ne \sigma(i) \lor \varphi(i) = i$ is equivalent to $\varphi(i) = i$. -/
theorem tildeDeltaPoly_eq_ite_phi {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (i : Fin m) :
    tildeDeltaPoly (n := n) (R := R) c i = if c.φ i = i then DeltaPoly (c.σ i) i else 1 := by
  unfold tildeDeltaPoly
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

/-- Left operator product $\tilde{\Delta}_{\sigma(s-1), s-1}(\partial) \cdots
\tilde{\Delta}_{\sigma(r), r}(\partial)$ over $r \le i < s$ in descending index order. -/
noncomputable def capelliLeftRange {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) : ℕ → ℕ → RectDiffOp m n R
  | _, 0 => 1
  | r, s + 1 =>
      if h : r ≤ s ∧ s < m then
        rectNormalOrder (tildeDeltaPoly (n := n) (R := R) c ⟨s, h.2⟩) * capelliLeftRange c r s
      else
        capelliLeftRange c r s

@[simp]
theorem capelliLeftRange_self {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : ℕ) :
    capelliLeftRange (n := n) (R := R) c r r = 1 := by
  have aux : ∀ s : ℕ, s ≤ r → capelliLeftRange (n := n) (R := R) c r s = 1 := by
    intro s hsr
    induction s with
    | zero => rfl
    | succ t iht =>
      have hnot : ¬ (r ≤ t ∧ t < m) := fun h => Nat.not_lt_of_ge h.1 hsr
      conv_lhs => unfold capelliLeftRange
      split_ifs
      exact iht (Nat.le_of_succ_le hsr)
  exact aux r (le_refl r)

theorem capelliLeftRange_succ {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) {r s : ℕ} (hrs : r ≤ s) (hsm : s < m) :
    capelliLeftRange (n := n) (R := R) c r (s + 1) =
      rectNormalOrder (tildeDeltaPoly c ⟨s, hsm⟩) * capelliLeftRange c r s := by
  have h : r ≤ s ∧ s < m := ⟨hrs, hsm⟩
  conv_lhs => unfold capelliLeftRange
  split_ifs
  rfl

/-- Splitting off the rightmost factor at index $r$:
$\tilde{\Delta}_{\sigma(m-1),m-1}(\partial) \cdots \tilde{\Delta}_{\sigma(r),r}(\partial) =
\bigl(\tilde{\Delta}_{\sigma(m-1),m-1}(\partial) \cdots
\tilde{\Delta}_{\sigma(r+1),r+1}(\partial)\bigr) \cdot \tilde{\Delta}_{\sigma(r),r}(\partial)$. -/
theorem capelliLeftRange_split {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : Fin m) :
    capelliLeftRange (n := n) (R := R) c r.val m =
      capelliLeftRange c (r.val + 1) m * rectNormalOrder (tildeDeltaPoly c r) := by
  have aux : ∀ s : ℕ, r.val + 1 ≤ s → s ≤ m →
      capelliLeftRange (n := n) (R := R) c r.val s =
        capelliLeftRange c (r.val + 1) s * rectNormalOrder (tildeDeltaPoly c r) := by
    intro s hrs hsm
    induction s with
    | zero => exact False.elim (Nat.not_succ_le_zero r.val hrs)
    | succ t iht =>
      rcases eq_or_lt_of_le hrs with heq | hlt
      · have htr : t = r.val := Nat.succ.inj heq.symm
        subst htr
        rw [capelliLeftRange_succ c (le_refl r.val) r.isLt, capelliLeftRange_self,
          capelliLeftRange_self, mul_one, one_mul]
      · have hr1t : r.val + 1 ≤ t := Nat.le_of_lt_succ hlt
        have hrt : r.val ≤ t := le_trans (Nat.le_succ r.val) hr1t
        have htm : t < m := hsm
        rw [capelliLeftRange_succ c hrt htm, capelliLeftRange_succ c hr1t htm,
          iht hr1t (le_of_lt htm), mul_assoc]
  exact aux m (Nat.succ_le_of_lt r.isLt) (le_refl m)

theorem capelliLeftRange_congr_ge {m n : ℕ} {R : Type*} [CommRing R]
    {c₁ c₂ : CapelliConfig m} {r s : ℕ}
    (hσ : ∀ k : Fin m, r ≤ k.val → c₁.σ k = c₂.σ k)
    (hφ : ∀ k : Fin m, r ≤ k.val → c₁.φ k = c₂.φ k) :
    capelliLeftRange (n := n) (R := R) c₁ r s = capelliLeftRange c₂ r s := by
  induction s with
  | zero => rfl
  | succ t iht =>
    by_cases h : r ≤ t ∧ t < m
    · rw [capelliLeftRange_succ c₁ h.1 h.2, capelliLeftRange_succ c₂ h.1 h.2, iht]
      congr 2
      rw [tildeDeltaPoly_eq_ite_phi, tildeDeltaPoly_eq_ite_phi, hσ ⟨t, h.2⟩ h.1, hφ ⟨t, h.2⟩ h.1]
    · have h₁ : capelliLeftRange (n := n) (R := R) c₁ r (t + 1) = capelliLeftRange c₁ r t := by
        conv_lhs => unfold capelliLeftRange
        split_ifs
        rfl
      have h₂ : capelliLeftRange (n := n) (R := R) c₂ r (t + 1) = capelliLeftRange c₂ r t := by
        conv_lhs => unfold capelliLeftRange
        split_ifs
        rfl
      rw [h₁, h₂, iht]

theorem capelliLeftRange_zero_eq_list_prod {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) :
    capelliLeftRange (n := n) (R := R) c 0 m =
      ((List.finRange m).reverse.map fun i => rectNormalOrder (tildeDeltaPoly c i)).prod := by
  have aux : ∀ s : ℕ, (hs : s ≤ m) →
      capelliLeftRange (n := n) (R := R) c 0 s =
        (((List.finRange s).map fun j : Fin s => (⟨j.val, lt_of_lt_of_le j.isLt hs⟩ : Fin m)
          ).reverse.map fun i => rectNormalOrder (tildeDeltaPoly c i)).prod := by
    intro s hs
    induction s with
    | zero => rfl
    | succ t iht =>
      rw [capelliLeftRange_succ c (Nat.zero_le t) hs, iht (le_of_lt hs),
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

/-- Commutative right polynomial product $\prod_{i < r} \tilde{\Delta}_{\sigma(i)i} \in R[x, y]$
(Section 3, lines 153--154). -/
noncomputable def capelliRightPoly {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : ℕ) : RectBipoly m n R :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r), tildeDeltaPoly c i

@[simp]
theorem capelliRightPoly_zero {m n : ℕ} {R : Type*} [CommRing R] (c : CapelliConfig m) :
    capelliRightPoly (n := n) (R := R) c 0 = 1 := by
  unfold capelliRightPoly
  convert Finset.prod_empty
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero,
    Finset.notMem_empty]

theorem capelliRightPoly_succ {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : Fin m) :
    capelliRightPoly (n := n) (R := R) c (r.val + 1) =
      tildeDeltaPoly c r * capelliRightPoly c r.val := by
  unfold capelliRightPoly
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

/-- Hybrid configuration differential operator $\Delta(\sigma, \varphi, m)$
(Section 3, lines 152--155; 0-indexed stage `r` corresponds to 1-indexed `r + 1` in the paper). -/
noncomputable def deltaConfig {m n : ℕ} {R : Type*} [CommRing R]
    (c : CapelliConfig m) (r : ℕ) : RectDiffOp m n R :=
  capelliLeftRange c r m * rectNormalOrder (capelliRightPoly c r)

/-! ### Theorem 1 and Corollary 2 (Section 3, lines 162--196) -/

/-- Derivative of $\Delta_{u, j}$ with respect to $x_{r, k}$ in `RectBipoly m n R`. -/
private theorem pderiv_inl_DeltaPoly {m n : ℕ} {R : Type*} [CommRing R]
    (r u j : Fin m) (k : Fin n) :
    MvPolynomial.pderiv (Sum.inl (r, k)) (DeltaPoly (n := n) (R := R) u j) =
      if u = r then yVar (j, k) else 0 := by
  classical
  unfold DeltaPoly
  rw [map_sum]
  have hterm : ∀ h : Fin n,
      MvPolynomial.pderiv (Sum.inl (r, k)) (xVar (R := R) (u, h) * yVar (j, h)) =
        if u = r ∧ h = k then yVar (j, h) else 0 := by
    intro h
    rw [MvPolynomial.pderiv_mul]
    have hy0 : MvPolynomial.pderiv (Sum.inl (r, k)) (yVar (R := R) (j, h)) = 0 := by
      rw [yVar_def]
      exact MvPolynomial.pderiv_X_of_ne (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
    rw [hy0, mul_zero, add_zero]
    by_cases hur : u = r
    · subst hur
      by_cases hhk : h = k
      · subst hhk
        rw [xVar_def]
        rw [MvPolynomial.pderiv_X_self, one_mul]
        simp only [and_self, ↓reduceIte]
      · rw [xVar_def]
        have hne : (Sum.inl (u, h) : RectVar m n ⊕ RectVar m n) ≠ Sum.inl (u, k) := by
          simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]
          exact hhk
        rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul]
        simp only [hhk, and_false, ↓reduceIte]
    · rw [xVar_def]
      have hne : (Sum.inl (u, h) : RectVar m n ⊕ RectVar m n) ≠ Sum.inl (r, k) := by
        simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, not_and]
        intro hcontra
        exact False.elim (hur hcontra)
      rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul]
      simp only [hur, false_and, ↓reduceIte]
  have hsum : (∑ h : Fin n, MvPolynomial.pderiv (Sum.inl (r, k))
      (xVar (R := R) (u, h) * yVar (j, h))) =
      ∑ h : Fin n, (if u = r ∧ h = k then yVar (j, h) else 0) :=
    Finset.sum_congr rfl fun h _ => hterm h
  rw [hsum]
  by_cases hur : u = r
  · subst hur
    simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hur, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Key normal-ordering commutation step (Section 3, lines 171--189):
comparing $D_{\sigma(r), r} \circ P_r(\partial)$ with $(\Delta_{\sigma(r), r} P_r)(\partial)$. -/
theorem polarD_mul_rightPoly {m n : ℕ} {R : Type*} [CommRing R]
    (r : Fin m) {c : CapelliConfig m} (hc : c.inStage (r.val + 1)) :
    polarD (c.σ r) r * rectNormalOrder (capelliRightPoly (n := n) (R := R) c r.val) =
      rectNormalOrder (capelliRightPoly c (r.val + 1)) +
        if hlt : c.σ.symm r < r then
          rectNormalOrder (capelliRightPoly (partnerConfig r c hc hlt) r.val)
        else
          0 := by
  set S := Finset.univ.filter (fun i : Fin m => i.val < r.val)
  set P := capelliRightPoly (n := n) (R := R) c r.val
  have hφ_r : c.φ r = r :=
    (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc r (Nat.lt_succ_self r.val)
  have htilde_r : tildeDeltaPoly (n := n) (R := R) c r = DeltaPoly (c.σ r) r := by
    rw [tildeDeltaPoly_eq_ite_phi]
    simp only [hφ_r, ↓reduceIte]
  have hP_prod : P = ∏ i ∈ S, DeltaPoly (c.σ i) i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi_lt : i.val < r.val + 1 :=
      Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2
    have hφ_i : c.φ i = i :=
      (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc i hi_lt
    rw [tildeDeltaPoly_eq_ite_phi]
    simp only [hφ_i, ↓reduceIte]
  have hcomm_sum : polarD (c.σ r) r * rectNormalOrder P =
      rectNormalOrder (DeltaPoly (c.σ r) r * P) +
        rectNormalOrder (∑ k : Fin n, xVar (c.σ r, k) *
          MvPolynomial.pderiv (Sum.inl (r, k)) P) := by
    unfold polarD rectNormalOrder
    rw [Finset.sum_mul, DeltaPoly, Finset.sum_mul, map_sum, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, pderivOp_mul_normalOrder, mul_add, ← mul_assoc,
      ← normalOrder_xVar_mul, ← normalOrder_mul_yVar (nodup_rectVars m n)
        (mem_rectVars m n (r, k)),
      ← normalOrder_xVar_mul]
    congr 2
    ring
  rw [hcomm_sum, capelliRightPoly_succ, htilde_r]
  congr 1
  by_cases hlt : c.σ.symm r < r
  · split_ifs
    let j₀ := c.σ.symm r
    have hj₀_mem : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlt⟩
    have hsum_eq : (∑ k : Fin n, xVar (c.σ r, k) *
        MvPolynomial.pderiv (Sum.inl (r, k)) P) =
        DeltaPoly (c.σ r) j₀ * ∏ i ∈ S.erase j₀, DeltaPoly (c.σ i) i := by
      rw [hP_prod]
      have hderiv : ∀ k : Fin n, MvPolynomial.pderiv (Sum.inl (r, k))
          (∏ i ∈ S, DeltaPoly (n := n) (R := R) (c.σ i) i) =
          yVar (j₀, k) * ∏ i ∈ S.erase j₀, DeltaPoly (c.σ i) i := by
        intro k
        rw [pderiv_finset_prod]
        rw [Finset.sum_eq_single j₀]
        · rw [pderiv_inl_DeltaPoly]
          have hcj : c.σ j₀ = r := Equiv.apply_symm_apply c.σ r
          simp only [hcj, ↓reduceIte]
        · intro j _ hj_ne
          rw [pderiv_inl_DeltaPoly]
          have hcj_ne : c.σ j ≠ r := by
            intro hcj
            apply hj_ne
            calc j = c.σ.symm (c.σ j) := (Equiv.symm_apply_apply c.σ j).symm
              _ = j₀ := congrArg c.σ.symm hcj
          simp only [hcj_ne, ↓reduceIte, zero_mul]
        · intro hj₀_not
          exact False.elim (hj₀_not hj₀_mem)
      simp_rw [hderiv, ← mul_assoc, ← Finset.sum_mul]
      rfl
    have hpartner_P : capelliRightPoly (n := n) (R := R) (partnerConfig r c hc hlt) r.val =
        DeltaPoly (c.σ r) j₀ * ∏ i ∈ S.erase j₀, DeltaPoly (c.σ i) i := by
      unfold capelliRightPoly
      have hp_stage := inStage_partnerConfig r c hc hlt
      have hp_prod : (∏ i ∈ S, tildeDeltaPoly (n := n) (R := R) (partnerConfig r c hc hlt) i) =
          ∏ i ∈ S, DeltaPoly ((partnerConfig r c hc hlt).σ i) i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hφ_i := (CapelliConfig.inStage_iff_eq_lt r.val _).mp hp_stage i
          (Finset.mem_filter.mp hi).2
        rw [tildeDeltaPoly_eq_ite_phi]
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
    have hzero : ∀ k : Fin n, MvPolynomial.pderiv (Sum.inl (r, k)) P = 0 := by
      intro k
      rw [hP_prod, pderiv_finset_prod]
      apply Finset.sum_eq_zero
      intro j hj
      rw [pderiv_inl_DeltaPoly]
      have hcj_ne : c.σ j ≠ r := by
        intro hcj
        have hj_eq : j = c.σ.symm r := by
          calc j = c.σ.symm (c.σ j) := (Equiv.symm_apply_apply c.σ j).symm
            _ = c.σ.symm r := congrArg c.σ.symm hcj
        exact hlt (hj_eq ▸ (Finset.mem_filter.mp hj).2)
      simp only [hcj_ne, ↓reduceIte, zero_mul]
    simp_rw [hzero, mul_zero, Finset.sum_const_zero, map_zero]

/-- **Theorem 1** (`arXiv:2006.10047v1`, Section 3, lines 162--164):
For every configuration $c = (\sigma, \varphi) \in \mathcal{C}^{r+1}$,
$(-1)^\sigma \Delta(\sigma, \varphi, r + 1) =
\sum_{\Lambda^r(\sigma', \varphi') = (\sigma, \varphi)}
(-1)^{\sigma'} \Delta(\sigma', \varphi', r)$. -/
theorem capelli_step_identity {m n : ℕ} {R : Type*} [CommRing R]
    (r : Fin m) {c : CapelliConfig m} (hc : c.inStage (r.val + 1)) :
    c.σ.sign • deltaConfig (n := n) (R := R) c (r.val + 1) =
      ∑ c' ∈ Finset.univ.filter
          (fun c' : CapelliConfig m => c'.inStage r.val ∧ lambdaStep r c' = c),
        c'.σ.sign • deltaConfig (n := n) (R := R) c' r.val := by
  have hφ_r : c.φ r = r :=
    (CapelliConfig.inStage_iff_eq_lt (r.val + 1) c).mp hc r (Nat.lt_succ_self r.val)
  have htilde_r : rectNormalOrder (tildeDeltaPoly (n := n) (R := R) c r) = polarD (c.σ r) r := by
    rw [tildeDeltaPoly_eq_ite_phi]
    simp only [hφ_r, ↓reduceIte, rectNormalOrder_DeltaPoly]
  have hdc_r : deltaConfig (n := n) (R := R) c r.val =
      capelliLeftRange c (r.val + 1) m *
        (polarD (c.σ r) r * rectNormalOrder (capelliRightPoly c r.val)) := by
    unfold deltaConfig
    rw [capelliLeftRange_split c r, htilde_r, mul_assoc]
  by_cases hlt : c.σ.symm r < r
  · rw [fiber_lambdaStep_of_lt r hc hlt,
      Finset.sum_pair (partnerConfig_ne_self r c hc hlt).symm,
      partnerConfig_sign r c hc hlt, hdc_r, polarD_mul_rightPoly r hc]
    split_ifs
    have hp_left : capelliLeftRange (n := n) (R := R) (partnerConfig r c hc hlt) r.val m =
        capelliLeftRange c (r.val + 1) m := by
      rw [capelliLeftRange_split (partnerConfig r c hc hlt) r]
      have hp_tilde : tildeDeltaPoly (n := n) (R := R) (partnerConfig r c hc hlt) r = 1 := by
        rw [tildeDeltaPoly_eq_ite_phi]
        have hp_φ : (partnerConfig r c hc hlt).φ r ≠ r := by
          simp only [partnerConfig_φ, Function.update_self]
          exact ne_of_lt hlt
        simp only [hp_φ, ↓reduceIte]
      have hp_ge : capelliLeftRange (n := n) (R := R) (partnerConfig r c hc hlt) (r.val + 1) m =
          capelliLeftRange c (r.val + 1) m := by
        apply capelliLeftRange_congr_ge
        · intro k hk
          have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk)
          have hkj : k ≠ c.σ.symm r :=
            Fin.ne_of_val_ne (ne_of_gt (lt_trans hlt hk))
          simp only [partnerConfig_σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkj hkr]
        · intro k hk
          have hkr : k ≠ r := Fin.ne_of_val_ne (ne_of_gt hk)
          simp only [partnerConfig_φ, Function.update_of_ne hkr]
      rw [hp_tilde, rectNormalOrder, normalOrder_one, mul_one, hp_ge]
    have hp_dc : deltaConfig (n := n) (R := R) (partnerConfig r c hc hlt) r.val =
        capelliLeftRange c (r.val + 1) m *
          rectNormalOrder (capelliRightPoly (partnerConfig r c hc hlt) r.val) := by
      unfold deltaConfig
      rw [hp_left]
    rw [hp_dc, mul_add, ← deltaConfig, smul_add, units_neg_smul, add_neg_cancel_right]
  · have hge : r ≤ c.σ.symm r := le_of_not_gt hlt
    rw [fiber_lambdaStep_of_ge r hc hge, Finset.sum_singleton, hdc_r, polarD_mul_rightPoly r hc]
    split_ifs
    rw [add_zero, ← deltaConfig]

/-- Partial-run fiber identity (Section 4, line 233): telescoping `capelli_step_identity` across any
interval $[r, s] \subseteq [0, m]$. -/
theorem capelli_range_fiber_identity {m n : ℕ} {R : Type*} [CommRing R]
    {r s : ℕ} (hrs : r ≤ s) (hsm : s ≤ m) {c : CapelliConfig m} (hc : c.inStage s) :
    c.σ.sign • deltaConfig (n := n) (R := R) c s =
      ∑ c' ∈ Finset.univ.filter (fun c' : CapelliConfig m => c'.inStage r ∧ lambdaRange r s c' = c),
        c'.σ.sign • deltaConfig (n := n) (R := R) c' r := by
  induction s generalizing c with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hrs
    subst hr0
    have hset : Finset.univ.filter
        (fun c' : CapelliConfig m => c'.inStage 0 ∧ lambdaRange 0 0 c' = c) = {c} := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, CapelliConfig.inStage_zero,
        lambdaRange_self, Finset.mem_singleton]
    rw [hset, Finset.sum_singleton]
  | succ t iht =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · have hset : Finset.univ.filter
          (fun c' : CapelliConfig m => c'.inStage (t + 1) ∧ lambdaRange (t + 1) (t + 1) c' = c) =
          {c} := by
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lambdaRange_self,
          Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
      rw [hset, Finset.sum_singleton]
    · have hrt : r ≤ t := Nat.le_of_lt_succ hlt
      have htm : t < m := hsm
      rw [capelli_step_identity ⟨t, htm⟩ hc]
      have hstep : ∀ d ∈ Finset.univ.filter
          (fun d : CapelliConfig m => d.inStage t ∧ lambdaStep ⟨t, htm⟩ d = c),
          d.σ.sign • deltaConfig (n := n) (R := R) d t =
            ∑ c' ∈ Finset.univ.filter
              (fun c' : CapelliConfig m => c'.inStage r ∧ lambdaRange r t c' = d),
              c'.σ.sign • deltaConfig c' r := by
        intro d hd
        exact iht hrt (le_of_lt htm) (Finset.mem_filter.mp hd).2.1
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
      · congr 1
        ext c'
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          lambdaRange_succ hrt htm]
        constructor
        · rintro ⟨d, ⟨_, hld⟩, hcr, hlr⟩
          exact ⟨hcr, hlr.symm ▸ hld⟩
        · rintro ⟨hcr, hl⟩
          exact ⟨lambdaRange r t c', ⟨inStage_lambdaRange hrt (le_of_lt htm) hcr, hl⟩, hcr, rfl⟩
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c' hc₁ hc₂
        exact hne ((Finset.mem_filter.mp hc₁).2.2.symm.trans (Finset.mem_filter.mp hc₂).2.2)

/-- **Corollary 2** (`\label{MainResultofCapelli}`, Section 3, lines 193--196):
For every terminal configuration $c = (\sigma, \varphi) \in \mathcal{C}$,
$(-1)^\sigma \Delta(\sigma, \varphi, n + 1) =
\sum_{\Lambda(\sigma', \varphi') = (\sigma, \varphi)}
(-1)^{\sigma'} \Delta(\sigma', \varphi', 1)$. -/
theorem capelli_full_fiber_identity {m n : ℕ} {R : Type*} [CommRing R]
    {c : CapelliConfig m} (hc : c.inFinal) :
    c.σ.sign • deltaConfig (n := n) (R := R) c m =
      ∑ c' ∈ Finset.univ.filter (fun c' : CapelliConfig m => lambdaFull c' = c),
        c'.σ.sign • deltaConfig (n := n) (R := R) c' 0 := by
  rw [capelli_range_fiber_identity (Nat.zero_le m) (le_refl m) hc]
  congr 1
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, CapelliConfig.inStage_zero, true_and]
  rw [lambdaFull_def]

/-! ### Summing Over $\mathcal{S}_n$ and Deriving Capelli's Identity (Section 3, lines 199--229) -/

/-- Summing $\Delta(\sigma, \varphi, 1)$ over all $\varphi$ for a fixed permutation $\sigma$ yields
the descending product $\prod_{i=m-1}^0 (D_{\sigma(i)i} + \delta_{\sigma(i)i} i)$
(Section 3, lines 218--220). -/
theorem sum_deltaConfig_zero_of_perm {m n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin m)) :
    (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig m => c.σ = σ),
        deltaConfig (n := n) (R := R) c 0) =
      ((List.finRange m).reverse.map fun i =>
        polarD (σ i) i + if σ i = i then (i.val : RectDiffOp m n R) else 0).prod := by
  let T : Fin m → Type := fun i => {k : Fin m // k ≤ i ∧ (σ i ≠ i → k = i)}
  let e : {c : CapelliConfig m // c.σ = σ} ≃ ((i : Fin m) → T i) :=
    { toFun := fun c i =>
        ⟨c.1.φ i, ⟨c.1.φ_le i, fun hne => c.1.φ_nonfix i (by rwa [c.2])⟩⟩
      invFun := fun g =>
        ⟨⟨σ, fun i => (g i).1, fun i => (g i).2.1, fun i hne => (g i).2.2 hne⟩, rfl⟩
      left_inv := fun ⟨c, hc⟩ => Subtype.ext (CapelliConfig.ext hc.symm rfl)
      right_inv := fun _ => rfl }
  have hterm : ∀ c : {c : CapelliConfig m // c.σ = σ},
      deltaConfig (n := n) (R := R) c.1 0 =
        ((List.finRange m).reverse.map fun i =>
          if (e c i).1 = i then polarD (σ i) i else 1).prod := by
    intro ⟨c, hc⟩
    unfold deltaConfig
    rw [capelliRightPoly_zero, rectNormalOrder, normalOrder_one, mul_one,
      capelliLeftRange_zero_eq_list_prod]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [tildeDeltaPoly_eq_ite_phi]
    change normalOrder (rectVars m n) (if c.φ i = i then DeltaPoly (c.σ i) i else 1) =
      if c.φ i = i then polarD (σ i) i else 1
    by_cases hφ : c.φ i = i
    · simp only [hφ, ↓reduceIte, hc]
      exact rectNormalOrder_DeltaPoly (σ i) i
    · simp only [hφ, ↓reduceIte, normalOrder_one]
  let S_perm := Finset.univ.filter (fun c : CapelliConfig m => c.σ = σ)
  change (∑ c ∈ S_perm, deltaConfig (n := n) (R := R) c 0) = _
  rw [← Finset.sum_coe_sort S_perm]
  have hsub : (∑ x : S_perm, deltaConfig (n := n) (R := R) x.1 0) =
      ∑ c : {c : CapelliConfig m // c.σ = σ}, deltaConfig (n := n) (R := R) c.1 0 := by
    let e_mem : S_perm ≃ {c : CapelliConfig m // c.σ = σ} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Equiv.sum_comp e_mem fun c => deltaConfig c.1 0
  rw [hsub]
  simp_rw [hterm]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [sum_pi_finRange_reverse_prod T (fun i t => if t.1 = i then polarD (σ i) i else 1)]
  congr 1
  apply List.map_congr_left
  intro i _
  -- Evaluate `∑ t : T i, if t.1 = i then polarD (σ i) i else 1`:
  by_cases hfix : σ i = i
  · simp only [hfix, ↓reduceIte]
    let top : T i := ⟨i, ⟨le_refl i, fun hne => False.elim (hne hfix)⟩⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ top)]
    have htop : (if top.1 = i then polarD (n := n) (R := R) i i else 1) = polarD i i := by
      simp only [top, ↓reduceIte]
    have herase_val : ∀ t ∈ Finset.univ.erase top,
        (if t.1 = i then polarD (n := n) (R := R) i i else 1) = 1 := by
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
    rw [hcard_Ti, Nat.add_sub_cancel, nsmul_one]
  · simp only [hfix, ↓reduceIte, add_zero]
    let _ : Unique (T i) :=
      { default := ⟨i, ⟨le_refl i, fun _ => rfl⟩⟩
        uniq := fun k => Subtype.ext (k.2.2 hfix) }
    rw [Fintype.sum_unique]
    have hdef : (default : T i).1 = i := rfl
    simp only [hdef, ↓reduceIte]

/-- Summed descending-index Capelli identity (Section 3, lines 201--227):
summing Corollary 2 over all $\sigma \in \mathcal{S}_m$ equates the normal-ordered determinant of
$(\Delta_{ij})$ with `revColDet` of $(D_{ij} + \delta_{ij} i)$, equivalently `colDet` of the
`Fin.rev`-conjugated Capelli matrix. -/
theorem capelli_reversed_identity (m n : ℕ) (R : Type*) [CommRing R] :
    colDet (fun i j : Fin m =>
      polarD (Fin.rev i) (Fin.rev j) +
        if i = j then ((m - 1 - i.val : ℕ) : RectDiffOp m n R) else 0) =
      rectNormalOrder (Matrix.det (Matrix.of fun i j : Fin m =>
        DeltaPoly (n := n) (R := R) i j)) := by
  -- Step 1: Rewrite LHS as `revColDet` via `revColDet_eq_colDet_rev`.
  have hlhs_rev : colDet (fun i j : Fin m =>
      polarD (Fin.rev i) (Fin.rev j) +
        if i = j then ((m - 1 - i.val : ℕ) : RectDiffOp m n R) else 0) =
      revColDet (fun i j : Fin m =>
        polarD i j + if i = j then (j.val : RectDiffOp m n R) else 0) := by
    rw [revColDet_eq_colDet_rev]
    congr 1
    funext i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Fin.val_rev]
      have hsub_eq : m - 1 - i.val = m - (i.val + 1) := by omega
      rw [hsub_eq]
    · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_inj.mp h)
      simp only [hij, hrev_ne, ↓reduceIte]
  -- Step 2: Express `revColDet` as the sum over all `CapelliConfig m` at stage 0.
  have hrev_sum : revColDet (fun i j : Fin m =>
      polarD i j + if i = j then (j.val : RectDiffOp m n R) else 0) =
      ∑ c : CapelliConfig m, c.σ.sign • deltaConfig (n := n) (R := R) c 0 := by
    rw [revColDet_def]
    have hpart : (∑ c : CapelliConfig m, c.σ.sign • deltaConfig (n := n) (R := R) c 0) =
        ∑ σ : Equiv.Perm (Fin m),
          ∑ c ∈ Finset.univ.filter (fun c : CapelliConfig m => c.σ = σ),
            c.σ.sign • deltaConfig (n := n) (R := R) c 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := CapelliConfig.σ)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    apply Finset.sum_congr rfl
    intro σ _
    have hpull : (∑ c ∈ Finset.univ.filter (fun c : CapelliConfig m => c.σ = σ),
        c.σ.sign • deltaConfig (n := n) (R := R) c 0) =
        σ.sign • ∑ c ∈ Finset.univ.filter (fun c : CapelliConfig m => c.σ = σ),
          deltaConfig (n := n) (R := R) c 0 := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [(Finset.mem_filter.mp hc).2]
    rw [hpull, sum_deltaConfig_zero_of_perm σ]
  -- Step 3: Group the stage-0 sum by `lambdaFull` fibers and apply Corollary 2.
  have hfull_sum : (∑ c : CapelliConfig m, c.σ.sign • deltaConfig (n := n) (R := R) c 0) =
      ∑ σ : Equiv.Perm (Fin m),
        σ.sign • deltaConfig (n := n) (R := R) (CapelliConfig.ofPerm σ) m := by
    let targetPerm (c : CapelliConfig m) : Equiv.Perm (Fin m) := (lambdaFull c).σ
    have hmap : ∀ c : CapelliConfig m,
        lambdaFull c = CapelliConfig.ofPerm (targetPerm c) := by
      intro c
      have hfin := inFinal_lambdaFull c
      refine CapelliConfig.ext rfl ?_
      funext k
      exact (CapelliConfig.inFinal_iff_eq_id (lambdaFull c)).mp hfin k
    rw [← Finset.sum_fiberwise_of_maps_to (g := targetPerm) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro σ _
    have hfib : Finset.univ.filter (fun c : CapelliConfig m => targetPerm c = σ) =
        Finset.univ.filter
          (fun c : CapelliConfig m => lambdaFull c = CapelliConfig.ofPerm σ) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rw [hmap c, h]
      · intro h
        exact congrArg CapelliConfig.σ h
    rw [hfib, ← capelli_full_fiber_identity (CapelliConfig.inFinal_ofPerm σ),
      CapelliConfig.ofPerm_σ]
  -- Step 4: Identify the stage-m sum with `rectNormalOrder (det DeltaPoly)`.
  have hdet_rhs : (∑ σ : Equiv.Perm (Fin m),
      σ.sign • deltaConfig (n := n) (R := R) (CapelliConfig.ofPerm σ) m) =
      rectNormalOrder (Matrix.det (Matrix.of fun i j : Fin m =>
        DeltaPoly (n := n) (R := R) i j)) := by
    rw [Matrix.det_apply, map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    congr 1
    unfold deltaConfig
    rw [capelliLeftRange_self, one_mul]
    congr 1
    unfold capelliRightPoly
    have huniv : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact i.isLt
    rw [huniv]
    apply Finset.prod_congr rfl
    intro i _
    rw [tildeDeltaPoly_eq_ite_phi, CapelliConfig.ofPerm_φ, CapelliConfig.ofPerm_σ]
    simp only [↓reduceIte, Matrix.of_apply]
  rw [hlhs_rev, hrev_sum, hfull_sum, hdet_rhs]

/-! ### Row-Reversal Conjugation (Section 3, line 228) -/

/-- Row-reversing involution $(i, k) \mapsto (\mathrm{rev}(i), k)$ on `RectVar m n`. -/
def rowRevEquiv (m n : ℕ) : RectVar m n ≃ RectVar m n :=
  Equiv.prodCongr (finRevPerm m) (Equiv.refl (Fin n))

@[simp]
theorem rowRevEquiv_apply {m n : ℕ} (i : Fin m) (k : Fin n) :
    rowRevEquiv m n (i, k) = (Fin.rev i, k) := rfl

@[simp]
theorem rowRevEquiv_apply_self {m n : ℕ} (v : RectVar m n) :
    rowRevEquiv m n (rowRevEquiv m n v) = v := by
  rcases v with ⟨i, k⟩
  simp only [rowRevEquiv_apply, Fin.rev_rev]

/-- Polynomial algebra involution exchanging rows $x_{i,k} \leftrightarrow x_{\mathrm{rev}(i),k}$
(Section 3, line 228). -/
noncomputable def rowRevAlgEquiv (m n : ℕ) (R : Type*) [CommRing R] :
    RectPoly m n R ≃ₐ[R] RectPoly m n R :=
  MvPolynomial.renameEquiv R (rowRevEquiv m n)

@[simp]
theorem rowRevAlgEquiv_apply_self {m n : ℕ} {R : Type*} [CommRing R]
    (f : RectPoly m n R) :
    rowRevAlgEquiv m n R (rowRevAlgEquiv m n R f) = f := by
  change MvPolynomial.rename (rowRevEquiv m n) (MvPolynomial.rename (rowRevEquiv m n) f) = f
  rw [MvPolynomial.rename_rename]
  have hcomp : (rowRevEquiv m n ∘ rowRevEquiv m n) = id :=
    funext rowRevEquiv_apply_self
  rw [hcomp, MvPolynomial.rename_id]
  rfl

/-- Ring automorphism of `RectDiffOp m n R` induced by conjugating with `rowRevAlgEquiv`. -/
noncomputable def conjRowRev {m n : ℕ} {R : Type*} [CommRing R] :
    RectDiffOp m n R →+* RectDiffOp m n R where
  toFun T := (rowRevAlgEquiv m n R).toLinearMap * T * (rowRevAlgEquiv m n R).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro f
    exact rowRevAlgEquiv_apply_self f
  map_mul' S T := by
    apply LinearMap.ext
    intro f
    change rowRevAlgEquiv m n R ((S * T) (rowRevAlgEquiv m n R f)) =
      rowRevAlgEquiv m n R (S (rowRevAlgEquiv m n R
        (rowRevAlgEquiv m n R (T (rowRevAlgEquiv m n R f)))))
    rw [rowRevAlgEquiv_apply_self]
    rfl
  map_zero' := by simp only [mul_zero, zero_mul]
  map_add' S T := by simp only [mul_add, add_mul]

theorem conjRowRev_mulPoly {m n : ℕ} {R : Type*} [CommRing R] (g : RectPoly m n R) :
    conjRowRev (mulPoly g) = mulPoly (rowRevAlgEquiv m n R g) := by
  apply LinearMap.ext
  intro f
  change rowRevAlgEquiv m n R (g * rowRevAlgEquiv m n R f) =
    rowRevAlgEquiv m n R g * f
  rw [map_mul, rowRevAlgEquiv_apply_self]

theorem conjRowRev_pderivOp {m n : ℕ} {R : Type*} [CommRing R] (v : RectVar m n) :
    conjRowRev (pderivOp (R := R) v) = pderivOp (rowRevEquiv m n v) := by
  apply LinearMap.ext
  intro f
  change MvPolynomial.rename (rowRevEquiv m n)
      (MvPolynomial.pderiv v (rowRevAlgEquiv m n R f)) =
    MvPolynomial.pderiv (rowRevEquiv m n v) f
  rw [← MvPolynomial.pderiv_rename (rowRevEquiv m n).injective]
  change MvPolynomial.pderiv (rowRevEquiv m n v)
      (rowRevAlgEquiv m n R (rowRevAlgEquiv m n R f)) = _
  rw [rowRevAlgEquiv_apply_self]

theorem conjRowRev_smul_one {m n : ℕ} {R : Type*} [CommRing R] (r : R) :
    conjRowRev (r • (1 : RectDiffOp m n R)) = r • 1 := by
  apply LinearMap.ext
  intro f
  change rowRevAlgEquiv m n R (r • rowRevAlgEquiv m n R f) = r • f
  rw [map_smul, rowRevAlgEquiv_apply_self]

theorem conjRowRev_polarD_rev {m n : ℕ} {R : Type*} [CommRing R] (i j : Fin m) :
    conjRowRev (polarD (n := n) (R := R) (Fin.rev i) (Fin.rev j)) = polarD i j := by
  unfold polarD
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, conjRowRev_mulPoly, conjRowRev_pderivOp]
  have hx : rowRevAlgEquiv m n R (MvPolynomial.X (Fin.rev i, k)) = MvPolynomial.X (i, k) := by
    change MvPolynomial.rename (rowRevEquiv m n) (MvPolynomial.X (Fin.rev i, k)) = _
    rw [MvPolynomial.rename_X, rowRevEquiv_apply, Fin.rev_rev]
  rw [hx, rowRevEquiv_apply, Fin.rev_rev]

theorem conjRowRev_rectEvalPDeriv {m n : ℕ} {R : Type*} [CommRing R] (H : RectPoly m n R) :
    conjRowRev (rectEvalPDeriv H) = rectEvalPDeriv (rowRevAlgEquiv m n R H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have hC₁ : rectEvalPDeriv (MvPolynomial.C a : RectPoly m n R) = a • 1 := by
      change normalOrder (rectVars m n) (inrEmbed (MvPolynomial.C a)) = a • 1
      rw [inrEmbed_def, MvPolynomial.rename_C, normalOrder_C]
    have hC₂ : rowRevAlgEquiv m n R (MvPolynomial.C a) = MvPolynomial.C a :=
      MvPolynomial.rename_C (rowRevEquiv m n) a
    rw [hC₂, hC₁, conjRowRev_smul_one]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p v hp =>
    have hX : rowRevAlgEquiv m n R (MvPolynomial.X v) = MvPolynomial.X (rowRevEquiv m n v) :=
      MvPolynomial.rename_X (rowRevEquiv m n) v
    have hv₁ : rectEvalPDeriv (MvPolynomial.X v : RectPoly m n R) = pderivOp v :=
      evalPDeriv_X (rectVars m n) (nodup_rectVars m n) (mem_rectVars m n) v
    have hv₂ : rectEvalPDeriv (MvPolynomial.X (rowRevEquiv m n v) : RectPoly m n R) =
        pderivOp (rowRevEquiv m n v) :=
      evalPDeriv_X (rectVars m n) (nodup_rectVars m n) (mem_rectVars m n) (rowRevEquiv m n v)
    rw [map_mul, map_mul, hp, hv₁, conjRowRev_pderivOp, map_mul, hX, map_mul, hv₂]

/-- General rectangular Capelli identity before Cauchy--Binet minor expansion:
for any $m, n \in \mathbb{N}$, the left-to-right column determinant of `rectCapelliMatrix m n R`
equals the `conjRowRev`-conjugate of `rectNormalOrder (det DeltaPoly)`. -/
theorem capelli_rect_colDet_eq (m n : ℕ) (R : Type*) [CommRing R] :
    colDet (rectCapelliMatrix m n R) =
      conjRowRev (rectNormalOrder (Matrix.det (Matrix.of fun i j : Fin m =>
        DeltaPoly (n := n) (R := R) i j))) := by
  have h := congrArg conjRowRev (capelli_reversed_identity m n R)
  rw [ringHom_colDet] at h
  rw [← h]
  congr 1
  funext i j
  unfold rectCapelliMatrix
  rw [map_add, conjRowRev_polarD_rev]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, map_natCast]
  · simp only [hij, ↓reduceIte, map_zero]

/-- `rowRevAlgEquiv` multiplies any $m \times m$ column-minor determinant of $(x_{ik})$ by
`(finRevPerm m).sign`. -/
theorem rowRevAlgEquiv_det_submatrix {m n : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → Fin n) :
    rowRevAlgEquiv m n R
        (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.X (a, f b))) =
      (finRevPerm m).sign •
        Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.X (a, f b)) := by
  let M : Matrix (Fin m) (Fin m) (RectPoly m n R) :=
    Matrix.of fun a b => MvPolynomial.X (a, f b)
  let ρ : RectPoly m n R →+* RectPoly m n R := (rowRevAlgEquiv m n R).toRingEquiv.toRingHom
  change ρ (Matrix.det M) = (finRevPerm m).sign • Matrix.det M
  rw [RingHom.map_det]
  have hsub : RingHom.mapMatrix ρ M = M.submatrix (finRevPerm m) id := by
    apply Matrix.ext
    intro a b
    change MvPolynomial.rename (rowRevEquiv m n) (MvPolynomial.X (a, f b)) =
      MvPolynomial.X (Fin.rev a, f b)
    rw [MvPolynomial.rename_X, rowRevEquiv_apply]
  rw [hsub, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

/-- **Classical Capelli's Identity** (`arXiv:2006.10047v1`, Section 1, lines 36--55, and
Section 3, line 228):
In the ring of polynomial differential operators on $R[x_{ij} : 0 \le i, j < n]$,
$$\mathrm{colDet}\bigl(D_{ij} + \delta_{ij}(n - 1 - i)\bigr) =
\det(x_{ij}) \cdot \det\left(\frac{\partial}{\partial x_{ij}}\right).$$ -/
theorem capelli_identity (n : ℕ) (R : Type*) [CommRing R] :
    colDet (capelliMatrix n R) =
      mulPoly (Matrix.det (xMatrix n R)) * colDet (pderivMatrix n R) := by
  rw [capelliMatrix, capelli_rect_colDet_eq]
  let Xb : Matrix (Fin n) (Fin n) (RectBipoly n n R) :=
    RingHom.mapMatrix inlEmbed.toRingHom (xMatrix n R)
  let Yb : Matrix (Fin n) (Fin n) (RectBipoly n n R) :=
    RingHom.mapMatrix inrEmbed.toRingHom (xMatrix n R)
  have hDelta_mul : (Matrix.of fun i j : Fin n => DeltaPoly (n := n) (R := R) i j) =
      Xb * Yb.transpose := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Xb, Yb,
      RingHom.mapMatrix_apply, Matrix.map_apply, xMatrix, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, inlEmbed_X, inrEmbed_X, DeltaPoly]
  rw [hDelta_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, ← RingHom.map_det]
  change conjRowRev (rectNormalOrder
      (inlEmbed (Matrix.det (xMatrix n R)) * inrEmbed (Matrix.det (xMatrix n R)))) = _
  rw [rectNormalOrder, normalOrder_pure_mul (rectVars n n) (nodup_rectVars n n)
      (mem_rectVars n n), ← rectEvalPDeriv, map_mul, conjRowRev_mulPoly,
    conjRowRev_rectEvalPDeriv]
  have hrev_det : rowRevAlgEquiv n n R (Matrix.det (xMatrix n R)) =
      (finRevPerm n).sign • Matrix.det (xMatrix n R) :=
    rowRevAlgEquiv_det_submatrix id
  have hmul_zsmul : mulPoly (((finRevPerm n).sign : ℤ) • Matrix.det (xMatrix n R)) =
      ((finRevPerm n).sign : ℤ) • mulPoly (Matrix.det (xMatrix n R)) :=
    map_zsmul (mulPolyRingHom (RectVar n n) R) ((finRevPerm n).sign : ℤ)
      (Matrix.det (xMatrix n R))
  rw [hrev_det, Units.smul_def, hmul_zsmul, map_zsmul rectEvalPDeriv, smul_mul_smul_comm, ← sq]
  have hsq : ((finRevPerm n).sign : ℤ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]
  rw [hsq, one_smul]
  congr 1
  rw [map_det_eq_colDet rectEvalPDeriv (xMatrix n R)]
  congr 1
  funext i j
  exact evalPDeriv_X (rectVars n n) (nodup_rectVars n n) (mem_rectVars n n) (i, j)

end Papers.arxiv_2006_10047
