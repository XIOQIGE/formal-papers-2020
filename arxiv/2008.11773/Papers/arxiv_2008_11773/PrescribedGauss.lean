module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary
public import PaperLib.LinearAlgebra.Matrix.TriangularGroup
public import Papers.arxiv_2008_11773.PrescribedGaussBlocks
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Prescribed Gauss Decomposition Over Division Rings

For an arbitrary division ring $D$ and any matrix size $n \ge 2$, every non-central invertible
matrix $g \in \mathrm{GL}_n(D) \setminus Z(\mathrm{GL}_n(D))$ can be conjugated by an elementary
matrix $\gamma \in \mathrm{E}_n(D)$ into a Gauss decomposition
$$\gamma^{-1} g \gamma = v \, \mathrm{diag}(1, \dots, 1, \tau) \, u$$
where $v \in \mathrm{GL}_n(D)$ belongs to `Matrix.lowerUnitriangularGroup (Fin n) D`,
$u \in \mathrm{U}_n(D)$ belongs to `TauCeti.upperUnitriangularGroup (Fin n) D`, and
$\tau \in D^\times$ is placed in the final diagonal position. The proof is carried out in Lean
with standard Lean axioms over every division ring $D$ without any cardinality or
finite-dimensionality assumptions on $D$ or its center:

1. **Entry `(0, 0)` normalization**: any $g \notin Z(\mathrm{GL}_n(D))$ can be conjugated by at
   most two elementary transvections in $\mathrm{E}_n(D)$ so that its $(0, 0)$-entry equals $1$.
2. **Column orbit & Schur complement induction**: once entry $(0, 0)$ equals $1$, the Schur
   complement factorization `schur_complement_factorization` yields $A = v_0 (1 \oplus S) u_0$
   with $S \in \mathrm{GL}_{n-1}(D)$. In rank $n = 2$, $S \in \mathrm{GL}_1(D)$ gives
   $\tau \in D^\times$; for $n \ge 3$, either $S$ is non-central and the induction hypothesis
   lifts across `succBlockGL`, or $S$ is central scalar and elementary transitivity on nonzero
   columns/rows together with a bordered transvection conjugation creates a nonzero off-diagonal
   entry in the Schur complement.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2008_11773`:

* `exists_conj_elementary_eq_lower_mul_lastDiag_mul_upper`: every non-central
  $g \in \mathrm{GL}_n(D)$ ($n \ge 2$, division ring $D$) is $\mathrm{E}_n(D)$-conjugate to
  $v \, \mathrm{diag}(1, \dots, 1, \tau) \, u$ with
  $v \in \mathrm{Matrix.lowerUnitriangularGroup}$,
  $u \in \mathrm{TauCeti.upperUnitriangularGroup}$, and $\tau \in D^\times$.
* `transvectionUnit_zero_one_finTwo_rat_notMem_center`: concrete non-vacuity witness verifying
  that $I + E_{0, 1}$ in $\mathrm{GL}_2(\mathbb{Q})$ is non-central.
* `exists_conj_elementary_transvectionUnit_zero_one_finTwo_rat`: instantiation of the prescribed
  Gauss decomposition on $I + E_{0, 1} \in \mathrm{GL}_2(\mathbb{Q})$.

## Source correspondence

* E. A. Egorchenkova and N. L. Gordeev, *Products of commutators on a general linear group over
  a division algebra*, J. Math. Sci. **243** (2019), 561–572 (Theorem 2.1), used as the base
  case $k = n$ in the proof of Lemma 10 and in Corollary 5 of `arXiv:2008.11773v3`:
  `exists_conj_elementary_eq_lower_mul_lastDiag_mul_upper`,
  `transvectionUnit_zero_one_finTwo_rat_notMem_center`,
  `exists_conj_elementary_transvectionUnit_zero_one_finTwo_rat`.
-/

public section

namespace Papers.arxiv_2008_11773

open Matrix

/-! ### 1. Conjugating a non-central matrix so entry `(0, 0)` equals `1` -/

section NormalizeZeroZero

variable {D : Type*} [DivisionRing D] {n : ℕ}

private lemma exists_conj_elementary_zero_zero_eq_one_of_col_ne_zero (hn : 2 ≤ n)
    {g : GL (Fin n) D} {i : Fin n} (hi : i ≠ ⟨0, by omega⟩)
    (hgi : (g : Matrix (Fin n) (Fin n) D) i ⟨0, by omega⟩ ≠ 0) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ((γ⁻¹ * g * γ : GL (Fin n) D) : Matrix (Fin n) (Fin n) D)
        ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  have h0i : i0 ≠ i := Ne.symm hi
  let ξ : D := ((g : Matrix (Fin n) (Fin n) D) i0 i0 - 1) *
    ((g : Matrix (Fin n) (Fin n) D) i i0)⁻¹
  refine ⟨TauCeti.transvectionUnit h0i ξ,
    TauCeti.transvectionUnit_mem_elementarySubgroup h0i ξ, ?_⟩
  rw [conj_transvectionUnit_apply_first_of_ne h0i ξ g h0i]
  dsimp only [ξ]
  rw [mul_assoc, inv_mul_cancel₀ hgi, mul_one, sub_sub_cancel]

private lemma exists_conj_elementary_zero_zero_eq_one_of_row_ne_zero (hn : 2 ≤ n)
    {g : GL (Fin n) D} {j : Fin n} (hj : j ≠ ⟨0, by omega⟩)
    (hgj : (g : Matrix (Fin n) (Fin n) D) ⟨0, by omega⟩ j ≠ 0) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ((γ⁻¹ * g * γ : GL (Fin n) D) : Matrix (Fin n) (Fin n) D)
        ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ξ : D := ((g : Matrix (Fin n) (Fin n) D) i0 j)⁻¹ *
    (1 - (g : Matrix (Fin n) (Fin n) D) i0 i0)
  refine ⟨TauCeti.transvectionUnit hj ξ,
    TauCeti.transvectionUnit_mem_elementarySubgroup hj ξ, ?_⟩
  rw [conj_transvectionUnit_apply_second_of_ne hj ξ g (Ne.symm hj)]
  dsimp only [ξ]
  rw [← mul_assoc, mul_inv_cancel₀ hgj, one_mul, add_sub_cancel]

private lemma exists_conj_elementary_zero_zero_eq_one (hn : 2 ≤ n) {g : GL (Fin n) D}
    (hg : g ∉ Subgroup.center (GL (Fin n) D)) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ((γ⁻¹ * g * γ : GL (Fin n) D) : Matrix (Fin n) (Fin n) D)
        ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  have compose_col : ∀ {t : GL (Fin n) D}, t ∈ TauCeti.elementarySubgroup (Fin n) D →
      ∀ {k : Fin n}, k ≠ i0 →
      (((t⁻¹ * g * t : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) k i0 ≠ 0) →
      ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
        ((γ⁻¹ * g * γ : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) i0 i0 = 1 := by
    intro t ht k hk htk
    obtain ⟨γ₂, hγ₂, h1⟩ := exists_conj_elementary_zero_zero_eq_one_of_col_ne_zero hn hk htk
    refine ⟨t * γ₂, mul_mem ht hγ₂, ?_⟩
    have hmul : (t * γ₂)⁻¹ * g * (t * γ₂) = γ₂⁻¹ * (t⁻¹ * g * t) * γ₂ := by group
    rw [hmul]
    exact h1
  by_cases hcol : ∃ i : Fin n, i ≠ i0 ∧ (g : Matrix (Fin n) (Fin n) D) i i0 ≠ 0
  · obtain ⟨i, hi, hgi⟩ := hcol
    exact exists_conj_elementary_zero_zero_eq_one_of_col_ne_zero hn hi hgi
  · push Not at hcol
    by_cases hrow : ∃ j : Fin n, j ≠ i0 ∧ (g : Matrix (Fin n) (Fin n) D) i0 j ≠ 0
    · obtain ⟨j, hj, hgj⟩ := hrow
      exact exists_conj_elementary_zero_zero_eq_one_of_row_ne_zero hn hj hgj
    · push Not at hrow
      by_cases hoff : ∃ k i : Fin n, k ≠ i0 ∧ i ≠ i0 ∧ k ≠ i ∧
          (g : Matrix (Fin n) (Fin n) D) k i ≠ 0
      · obtain ⟨k, i, hk, hi, hki, hgki⟩ := hoff
        refine compose_col (TauCeti.transvectionUnit_mem_elementarySubgroup hi 1) hk ?_
        rw [conj_transvectionUnit_apply_second_of_ne hi 1 g hki, hcol k hk, zero_add, mul_one]
        exact hgki
      · push Not at hoff
        have hdiag_off : ∀ {p q : Fin n}, p ≠ q → (g : Matrix (Fin n) (Fin n) D) p q = 0 := by
          intro p q hpq
          by_cases hp : p = i0
          · subst hp; exact hrow q (Ne.symm hpq)
          · by_cases hq : q = i0
            · subst hq; exact hcol p hp
            · exact hoff p q hp hq hpq
        by_cases hneq : ∃ i : Fin n, i ≠ i0 ∧
            (g : Matrix (Fin n) (Fin n) D) i i ≠ (g : Matrix (Fin n) (Fin n) D) i0 i0
        · obtain ⟨i, hi, hgii⟩ := hneq
          refine compose_col (TauCeti.transvectionUnit_mem_elementarySubgroup hi 1) hi ?_
          rw [conj_transvectionUnit_apply_same hi 1 g, hcol i hi, hrow i hi]
          have heq : (0 : D) - 1 * (g : Matrix (Fin n) (Fin n) D) i0 i0 +
              ((g : Matrix (Fin n) (Fin n) D) i i - 1 * 0) * 1 =
              (g : Matrix (Fin n) (Fin n) D) i i - (g : Matrix (Fin n) (Fin n) D) i0 i0 := by
            simp only [one_mul, mul_zero, mul_one, sub_eq_add_neg]
            abel_nf
          rw [heq]
          exact sub_ne_zero.mpr hgii
        · push Not at hneq
          have hnot_cent : (g : Matrix (Fin n) (Fin n) D) i0 i0 ∉ Subring.center D := by
            intro hc
            refine hg (mem_center_gl_of_eq_ite_center hc fun p q ↦ ?_)
            by_cases hpq : p = q
            · subst hpq
              rw [ite_eq_left rfl]
              by_cases hp : p = i0
              · rw [hp]
              · exact hneq p hp
            · rw [ite_eq_right hpq, hdiag_off hpq]
          rw [Subring.mem_center_iff] at hnot_cent
          push Not at hnot_cent
          obtain ⟨ξ, hξ⟩ := hnot_cent
          let i1 : Fin n := ⟨1, by omega⟩
          have hi1 : i1 ≠ i0 := fun h ↦ by simpa [i1, i0] using congrArg Fin.val h
          refine compose_col (TauCeti.transvectionUnit_mem_elementarySubgroup hi1 ξ) hi1 ?_
          rw [conj_transvectionUnit_apply_same hi1 ξ g, hcol i1 hi1, hrow i1 hi1, hneq i1 hi1]
          have heq : (0 : D) - ξ * (g : Matrix (Fin n) (Fin n) D) i0 i0 +
              ((g : Matrix (Fin n) (Fin n) D) i0 i0 - ξ * 0) * ξ =
              (g : Matrix (Fin n) (Fin n) D) i0 i0 * ξ -
                ξ * (g : Matrix (Fin n) (Fin n) D) i0 i0 := by
            simp only [mul_zero, sub_eq_add_neg]
            abel_nf
          rw [heq]
          exact sub_ne_zero.mpr (Ne.symm hξ)

end NormalizeZeroZero

/-! ### 2. Elementary transitivity on nonzero columns over a division ring -/

section ColumnOrbit

variable {D : Type*} [DivisionRing D] {m : ℕ}

private lemma exists_mem_elementarySubgroup_clear_col_subset {i0 : Fin m} {v : Fin m → D}
    (hvi : v i0 = 1) :
    ∀ F : Finset (Fin m), F ⊆ Finset.univ.erase i0 →
      ∃ γ ∈ TauCeti.elementarySubgroup (Fin m) D,
        (γ : Matrix (Fin m) (Fin m) D) *ᵥ v = fun l ↦ if l ∈ F then 0 else v l := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, one_mem _, by simp⟩
  | @insert k F hkF ih =>
    intro hF
    have hki : k ≠ i0 := (Finset.mem_erase.mp (hF (Finset.mem_insert_self k F))).1
    have hsub : F ⊆ Finset.univ.erase i0 := fun x hx ↦ hF (Finset.mem_insert_of_mem hx)
    obtain ⟨γ₁, hγ₁, hγ₁v⟩ := ih hsub
    set v' : Fin m → D := fun l ↦ if l ∈ F then 0 else v l
    have hv'i : v' i0 = 1 := by
      have hiF : i0 ∉ F := fun hi ↦ (Finset.mem_erase.mp (hsub hi)).1 rfl
      simp [v', hiF, hvi]
    have hv'k : v' k = v k := by simp [v', hkF]
    let t := TauCeti.transvectionUnit hki (-v k)
    refine ⟨t * γ₁, mul_mem (TauCeti.transvectionUnit_mem_elementarySubgroup hki (-v k)) hγ₁, ?_⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hγ₁v,
      Matrix.GeneralLinearGroup.mulVec_transvectionUnit hki (-v k) v']
    ext l
    by_cases hlk : l = k
    · subst hlk
      simp [hv'i, hv'k]
    · simp [v', hlk]

private lemma exists_mem_elementarySubgroup_mulVec_eq_single_of_eq_one {i0 : Fin m}
    {v : Fin m → D} (hvi : v i0 = 1) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin m) D,
      (γ : Matrix (Fin m) (Fin m) D) *ᵥ v = Pi.single i0 1 := by
  obtain ⟨γ, hγ, hγv⟩ := exists_mem_elementarySubgroup_clear_col_subset hvi
    (Finset.univ.erase i0) Finset.Subset.rfl
  refine ⟨γ, hγ, hγv.trans ?_⟩
  ext l
  by_cases hli : l = i0
  · subst hli; simp [hvi]
  · simp [hli]

private lemma exists_mem_elementarySubgroup_mulVec_eq_single (hm : 2 ≤ m) {c : Fin m → D}
    {j0 : Fin m} (hc : c j0 ≠ 0) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin m) D,
      (γ : Matrix (Fin m) (Fin m) D) *ᵥ c = Pi.single ⟨0, by omega⟩ 1 := by
  let i0 : Fin m := ⟨0, by omega⟩
  have off_diag : ∀ {k : Fin m} (hki : k ≠ i0) {w : Fin m → D} (hw : w k ≠ 0),
      ∃ γ ∈ TauCeti.elementarySubgroup (Fin m) D,
        (γ : Matrix (Fin m) (Fin m) D) *ᵥ w = Pi.single i0 1 := by
    intro k hki w hw
    have hik : i0 ≠ k := Ne.symm hki
    let t := TauCeti.transvectionUnit hik ((1 - w i0) * (w k)⁻¹)
    let w' := (t : Matrix (Fin m) (Fin m) D) *ᵥ w
    have hw' : w' i0 = 1 := by
      dsimp only [w', t]
      rw [Matrix.GeneralLinearGroup.mulVec_transvectionUnit hik _ w, Function.update_self,
        mul_assoc, inv_mul_cancel₀ hw, mul_one, add_sub_cancel]
    obtain ⟨γ₂, hγ₂, hγ₂w⟩ := exists_mem_elementarySubgroup_mulVec_eq_single_of_eq_one hw'
    refine ⟨γ₂ * t, mul_mem hγ₂ (TauCeti.transvectionUnit_mem_elementarySubgroup hik _), ?_⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact hγ₂w
  by_cases hj : j0 = i0
  · subst hj
    let i1 : Fin m := ⟨1, by omega⟩
    have hi1 : i1 ≠ i0 := fun h ↦ by simpa [i1, i0] using congrArg Fin.val h
    let t := TauCeti.transvectionUnit hi1 ((1 - c i1) * (c i0)⁻¹)
    let c' := (t : Matrix (Fin m) (Fin m) D) *ᵥ c
    have hc'1 : c' i1 = 1 := by
      dsimp only [c', t]
      rw [Matrix.GeneralLinearGroup.mulVec_transvectionUnit hi1 _ c, Function.update_self,
        mul_assoc, inv_mul_cancel₀ hc, mul_one, add_sub_cancel]
    obtain ⟨γ₂, hγ₂, hγ₂c⟩ := off_diag hi1 (hc'1.symm ▸ one_ne_zero)
    refine ⟨γ₂ * t, mul_mem hγ₂ (TauCeti.transvectionUnit_mem_elementarySubgroup hi1 _), ?_⟩
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact hγ₂c
  · exact off_diag hj hc

end ColumnOrbit

/-! ### 3. Inductive step and prescribed Gauss decomposition -/

section PrescribedGauss

variable {D : Type*} [DivisionRing D]

private def HasPrescribedGauss (n : ℕ) (g : GL (Fin n) D) : Prop :=
  ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
    ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
      ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
        ∃ τ : Dˣ,
          γ⁻¹ * g * γ = v * TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) * u

private lemma hasPrescribedGauss_of_conj_elementary {n : ℕ} {g : GL (Fin n) D}
    {δ : GL (Fin n) D} (hδ : δ ∈ TauCeti.elementarySubgroup (Fin n) D)
    (h : HasPrescribedGauss n (δ⁻¹ * g * δ)) :
    HasPrescribedGauss n g := by
  obtain ⟨γ, hγ, v, hv, u, hu, τ, hfac⟩ := h
  refine ⟨δ * γ, mul_mem hδ hγ, v, hv, u, hu, τ, ?_⟩
  have hmul : (δ * γ)⁻¹ * g * (δ * γ) = γ⁻¹ * (δ⁻¹ * g * δ) * γ := by group
  rw [hmul, hfac]

private lemma conj_eq_self_of_mem_center {G : Type*} [Group G] {s : G}
    (hs : s ∈ Subgroup.center G) (x : G) :
    x⁻¹ * s * x = s := by
  rw [Subgroup.mem_center_iff.mp hs x⁻¹]
  group

private lemma conj_succBlockGL_mul_three {m : ℕ} (δ : GL (Fin m) D)
    (c r : Fin m → D) (S : GL (Fin m) D) :
    (succBlockGL δ)⁻¹ * (firstColUnitGL c * succBlockGL S * firstRowUnitGL r) * succBlockGL δ =
      firstColUnitGL (((δ⁻¹ : GL (Fin m) D) : Matrix (Fin m) (Fin m) D) *ᵥ c) *
        succBlockGL (δ⁻¹ * S * δ) *
        firstRowUnitGL (r ᵥ* (δ : Matrix (Fin m) (Fin m) D)) := by
  have hconj :
      (succBlockGL δ)⁻¹ * (firstColUnitGL c * succBlockGL S * firstRowUnitGL r) * succBlockGL δ =
        ((succBlockGL δ)⁻¹ * firstColUnitGL c * succBlockGL δ) *
          succBlockGL (δ⁻¹ * S * δ) *
          ((succBlockGL δ)⁻¹ * firstRowUnitGL r * succBlockGL δ) := by
    rw [map_mul, map_mul, map_inv]
    group
  rw [hconj, conj_succBlockGL_firstColUnitGL, conj_succBlockGL_firstRowUnitGL]

private lemma lift_hasPrescribedGauss_of_schur {m : ℕ} (hm : 1 ≤ m)
    {A : GL (Fin (m + 1)) D} {c r : Fin m → D} {S : GL (Fin m) D}
    (hA : A = firstColUnitGL c * succBlockGL S * firstRowUnitGL r)
    (hS : HasPrescribedGauss m S) :
    HasPrescribedGauss (m + 1) A := by
  obtain ⟨γ', hγ', v', hv', u', hu', τ, hSfac⟩ := hS
  refine ⟨succBlockGL γ', succBlockGL_mem_elementarySubgroup hγ',
    firstColUnitGL (((γ'⁻¹ : GL (Fin m) D) : Matrix _ _ D) *ᵥ c) * succBlockGL v',
    mul_mem (firstColUnitGL_mem_lowerUnitriangularGroup _)
      (succBlockGL_mem_lowerUnitriangularGroup hv'),
    succBlockGL u' * firstRowUnitGL (r ᵥ* (γ' : Matrix _ _ D)),
    mul_mem (succBlockGL_mem_upperUnitriangularGroup hu')
      (firstRowUnitGL_mem_upperUnitriangularGroup _),
    τ, ?_⟩
  rw [← succBlockGL_lastDiag hm τ, hA, conj_succBlockGL_mul_three, hSfac, map_mul, map_mul]
  group

private lemma center_gl_scalar_ne_zero {m : ℕ} (hm : 2 ≤ m) {S : GL (Fin m) D}
    (hS : S ∈ Subgroup.center (GL (Fin m) D)) :
    (S : Matrix (Fin m) (Fin m) D) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
  let idx0 : Fin m := ⟨0, by omega⟩
  obtain ⟨_, hS_ite⟩ := mem_center_and_eq_ite_of_mem_center_gl hm hS
  intro hzero
  have hmul := congrArg (fun X : Matrix (Fin m) (Fin m) D ↦ X idx0 idx0) S.mul_inv
  rw [Matrix.mul_apply, Finset.sum_eq_zero] at hmul
  · exact zero_ne_one hmul
  · intro k _
    rw [hS_ite idx0 k, hzero, ite_self, zero_mul]

private lemma hasPrescribedGauss_of_col_ne_zero {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ {g' : GL (Fin m) D}, g' ∉ Subgroup.center (GL (Fin m) D) → HasPrescribedGauss m g')
    {A : GL (Fin (m + 1)) D} (hA00 : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1)
    {i : Fin m} (hci : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ 0 ≠ 0) :
    HasPrescribedGauss (m + 1) A := by
  have hm1 : 1 ≤ m := by omega
  let Amat : Matrix (Fin (m + 1)) (Fin (m + 1)) D := A
  obtain ⟨S, hA_fac, _⟩ := schur_complement_factorization A hA00
  by_cases hS : S ∈ Subgroup.center (GL (Fin m) D)
  · let idx0 : Fin m := ⟨0, by omega⟩
    let idx1 : Fin m := ⟨1, by omega⟩
    have h01 : idx0 ≠ idx1 := fun h ↦ by simpa [idx0, idx1] using congrArg Fin.val h
    obtain ⟨γ₁, hγ₁, hγ₁c⟩ :=
      exists_mem_elementarySubgroup_mulVec_eq_single hm (c := fun k ↦ Amat k.succ 0) hci
    let e₁ : GL (Fin (m + 1)) D := succBlockGL γ₁⁻¹
    have he₁ : e₁ ∈ TauCeti.elementarySubgroup (Fin (m + 1)) D :=
      succBlockGL_mem_elementarySubgroup (inv_mem hγ₁)
    let B : GL (Fin (m + 1)) D := e₁⁻¹ * A * e₁
    let cB : Fin m → D := ((γ₁ : GL (Fin m) D) : Matrix (Fin m) (Fin m) D) *ᵥ
      fun k ↦ Amat k.succ 0
    let rB : Fin m → D := (fun k ↦ Amat 0 k.succ) ᵥ*
      ((γ₁⁻¹ : GL (Fin m) D) : Matrix (Fin m) (Fin m) D)
    have hcB_eq : cB = Pi.single idx0 1 := hγ₁c
    have hB_fac : B = firstColUnitGL cB * succBlockGL S * firstRowUnitGL rB := by
      change (succBlockGL γ₁⁻¹)⁻¹ * A * succBlockGL γ₁⁻¹ = _
      rw [hA_fac, conj_succBlockGL_mul_three, conj_eq_self_of_mem_center hS γ₁⁻¹, inv_inv]
    obtain ⟨_, hS_ite⟩ := mem_center_and_eq_ite_of_mem_center_gl hm hS
    let lam : D := (S : Matrix (Fin m) (Fin m) D) idx0 idx0
    have hlam_ne : lam ≠ 0 := center_gl_scalar_ne_zero hm hS
    have hB_entry : ∀ p q : Fin (m + 1), (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) p q =
        (((firstColUnitGL cB : Matrix (Fin (m + 1)) (Fin (m + 1)) D) *
            (succBlockGL S : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) *
          (firstRowUnitGL rB : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) p q :=
      fun p q ↦ by rw [hB_fac, Units.val_mul, Units.val_mul]
    have hcB0 : cB idx0 = 1 := by rw [hcB_eq, Pi.single_eq_same]
    have hcB1 : cB idx1 = 0 := by rw [hcB_eq, Pi.single_eq_of_ne h01.symm]
    have hB00 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ]
    have hB20 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx1.succ 0 = 0 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ, hcB1]
    have hB10 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx0.succ 0 = 1 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ, hcB0]
    have hB02 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 idx1.succ = rB idx1 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
    have hB22 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx1.succ idx1.succ = lam := by
      rw [hB_entry]
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hcB1, hS_ite idx1 idx1]
      rfl
    have hB12 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx0.succ idx1.succ = rB idx1 := by
      rw [hB_entry]
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hcB0, hS_ite idx0 idx1, h01]
    have h02 : (0 : Fin (m + 1)) ≠ idx1.succ := (Fin.succ_ne_zero idx1).symm
    let t : GL (Fin (m + 1)) D := TauCeti.transvectionUnit h02 1
    let A' : GL (Fin (m + 1)) D := t⁻¹ * B * t
    have hA'00 : (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1 := by
      dsimp only [A', t]
      rw [conj_transvectionUnit_apply_first_of_ne h02 1 B h02, hB00, hB20, mul_zero, sub_zero]
    obtain ⟨S', hA'_fac, hS'_apply⟩ := schur_complement_factorization A' hA'00
    have hS'01 : (S' : Matrix (Fin m) (Fin m) D) idx0 idx1 = lam := by
      rw [hS'_apply idx0 idx1]
      dsimp only [A', t]
      rw [conj_transvectionUnit_apply_second_of_ne h02 1 B (Fin.succ_ne_zero idx0),
        conj_transvectionUnit_apply_of_ne_of_ne h02 1 B (Fin.succ_ne_zero idx0) h02,
        conj_transvectionUnit_apply_same h02 1 B, hB12, hB10, hB02, hB22, hB00, hB20]
      simp only [one_mul, mul_one, mul_zero, sub_eq_add_neg]
      abel_nf
    have hS'_notMem : S' ∉ Subgroup.center (GL (Fin m) D) :=
      notMem_center_gl_of_offDiag_ne_zero hm h01 (hS'01.symm ▸ hlam_ne)
    refine hasPrescribedGauss_of_conj_elementary he₁
      (hasPrescribedGauss_of_conj_elementary
        (TauCeti.transvectionUnit_mem_elementarySubgroup h02 1)
        (lift_hasPrescribedGauss_of_schur hm1 hA'_fac (ih hS'_notMem)))
  · exact lift_hasPrescribedGauss_of_schur hm1 hA_fac (ih hS)

private lemma hasPrescribedGauss_of_row_ne_zero {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ {g' : GL (Fin m) D}, g' ∉ Subgroup.center (GL (Fin m) D) → HasPrescribedGauss m g')
    {A : GL (Fin (m + 1)) D} (hA00 : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1)
    (hc0 : ∀ i : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ 0 = 0)
    {j : Fin m} (hrj : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 j.succ ≠ 0) :
    HasPrescribedGauss (m + 1) A := by
  have hm1 : 1 ≤ m := by omega
  let Amat : Matrix (Fin (m + 1)) (Fin (m + 1)) D := A
  obtain ⟨S, hA_fac, _⟩ := schur_complement_factorization A hA00
  by_cases hS : S ∈ Subgroup.center (GL (Fin m) D)
  · let idx0 : Fin m := ⟨0, by omega⟩
    let idx1 : Fin m := ⟨1, by omega⟩
    have h01 : idx0 ≠ idx1 := fun h ↦ by simpa [idx0, idx1] using congrArg Fin.val h
    have _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    have hrow_eq : Matrix.ElementaryRowEquiv D (fun k ↦ Amat 0 k.succ) (Pi.single idx0 1) :=
      Matrix.elementaryRowEquiv_single_of_isUnit idx0 (j₀ := j) (isUnit_iff_ne_zero.mpr hrj)
    obtain ⟨γ₁, hγ₁, hγ₁r⟩ := Matrix.elementaryRowEquiv_iff.mp hrow_eq
    let e₁ : GL (Fin (m + 1)) D := succBlockGL γ₁
    have he₁ : e₁ ∈ TauCeti.elementarySubgroup (Fin (m + 1)) D :=
      succBlockGL_mem_elementarySubgroup hγ₁
    let B : GL (Fin (m + 1)) D := e₁⁻¹ * A * e₁
    have hc_eq_zero : (fun k : Fin m ↦ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) k.succ 0) = 0 :=
      funext hc0
    let rB : Fin m → D := Pi.single idx0 1
    have hB_fac : B = firstColUnitGL 0 * succBlockGL S * firstRowUnitGL rB := by
      change (succBlockGL γ₁)⁻¹ * A * succBlockGL γ₁ = _
      rw [hA_fac, hc_eq_zero, conj_succBlockGL_mul_three, Matrix.mulVec_zero,
        conj_eq_self_of_mem_center hS γ₁, hγ₁r]
    obtain ⟨_, hS_ite⟩ := mem_center_and_eq_ite_of_mem_center_gl hm hS
    let lam : D := (S : Matrix (Fin m) (Fin m) D) idx0 idx0
    have hlam_ne : lam ≠ 0 := center_gl_scalar_ne_zero hm hS
    have hB_entry : ∀ p q : Fin (m + 1), (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) p q =
        (((firstColUnitGL (0 : Fin m → D) : Matrix (Fin (m + 1)) (Fin (m + 1)) D) *
            (succBlockGL S : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) *
          (firstRowUnitGL rB : Matrix (Fin (m + 1)) (Fin (m + 1)) D)) p q :=
      fun p q ↦ by rw [hB_fac, Units.val_mul, Units.val_mul]
    have hrB0 : rB idx0 = 1 := Pi.single_eq_same idx0 1
    have hrB1 : rB idx1 = 0 := Pi.single_eq_of_ne h01.symm 1
    have hB00 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ]
    have hB02 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 idx1.succ = 0 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hrB1]
    have hB01 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 idx0.succ = 1 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hrB0]
    have hB20 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx1.succ 0 = 0 := by
      rw [hB_entry]; simp [Matrix.mul_apply, Fin.sum_univ_succ]
    have hB21 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx1.succ idx0.succ = 0 := by
      rw [hB_entry]
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hS_ite idx1 idx0, h01.symm]
    have hB22 : (B : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx1.succ idx1.succ = lam := by
      rw [hB_entry]
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, hS_ite idx1 idx1]
      rfl
    have h20 : idx1.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero idx1
    let t : GL (Fin (m + 1)) D := TauCeti.transvectionUnit h20 1
    let A' : GL (Fin (m + 1)) D := t⁻¹ * B * t
    have hA'00 : (A' : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1 := by
      dsimp only [A', t]
      rw [conj_transvectionUnit_apply_second_of_ne h20 1 B h20.symm, hB00, hB02, zero_mul,
        add_zero]
    obtain ⟨S', hA'_fac, hS'_apply⟩ := schur_complement_factorization A' hA'00
    have hS'10 : (S' : Matrix (Fin m) (Fin m) D) idx1 idx0 = -lam := by
      rw [hS'_apply idx1 idx0]
      dsimp only [A', t]
      rw [conj_transvectionUnit_apply_first_of_ne h20 1 B (Fin.succ_ne_zero idx0),
        conj_transvectionUnit_apply_same h20 1 B,
        conj_transvectionUnit_apply_of_ne_of_ne h20 1 B h20.symm (Fin.succ_ne_zero idx0),
        hB21, hB01, hB20, hB00, hB22, hB02]
      simp only [mul_one, mul_zero, sub_zero]
      abel_nf
    have hS'_notMem : S' ∉ Subgroup.center (GL (Fin m) D) :=
      notMem_center_gl_of_offDiag_ne_zero hm h01.symm (hS'10.symm ▸ neg_ne_zero.mpr hlam_ne)
    refine hasPrescribedGauss_of_conj_elementary he₁
      (hasPrescribedGauss_of_conj_elementary
        (TauCeti.transvectionUnit_mem_elementarySubgroup h20 1)
        (lift_hasPrescribedGauss_of_schur hm1 hA'_fac (ih hS'_notMem)))
  · exact lift_hasPrescribedGauss_of_schur hm1 hA_fac (ih hS)

private lemma hasPrescribedGauss_succ_of_zero_zero_eq_one {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ {g' : GL (Fin m) D}, g' ∉ Subgroup.center (GL (Fin m) D) → HasPrescribedGauss m g')
    {A : GL (Fin (m + 1)) D} (hA00 : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1)
    (hA_notMem : A ∉ Subgroup.center (GL (Fin (m + 1)) D)) :
    HasPrescribedGauss (m + 1) A := by
  by_cases hcol : ∃ i : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ 0 ≠ 0
  · obtain ⟨i, hci⟩ := hcol
    exact hasPrescribedGauss_of_col_ne_zero hm ih hA00 hci
  · push Not at hcol
    by_cases hrow : ∃ j : Fin m, (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 j.succ ≠ 0
    · obtain ⟨j, hrj⟩ := hrow
      exact hasPrescribedGauss_of_row_ne_zero hm ih hA00 hcol hrj
    · push Not at hrow
      obtain ⟨S, hA_fac, hS_apply⟩ := schur_complement_factorization A hA00
      by_cases hS : S ∈ Subgroup.center (GL (Fin m) D)
      · let idx0 : Fin m := ⟨0, by omega⟩
        obtain ⟨_, hS_ite⟩ := mem_center_and_eq_ite_of_mem_center_gl hm hS
        let lam : D := (S : Matrix (Fin m) (Fin m) D) idx0 idx0
        have hA_succ : ∀ i j : Fin m,
            (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i.succ j.succ =
              if i = j then lam else 0 := by
          intro i j
          have h := hS_apply i j
          rw [hcol i, hrow j, mul_zero, sub_zero] at h
          exact h.symm.trans (hS_ite i j)
        have hlam_ne_one : lam ≠ 1 := by
          intro hlam1
          refine hA_notMem (mem_center_gl_of_eq_ite_center (Subring.one_mem _) fun p q ↦ ?_)
          cases p using Fin.cases with
          | zero =>
            cases q using Fin.cases with
            | zero => simpa using hA00
            | succ j => simpa [eq_comm] using hrow j
          | succ i =>
            cases q using Fin.cases with
            | zero => simpa using hcol i
            | succ j => simpa [Fin.succ_inj, hlam1] using hA_succ i j
        have h10 : idx0.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero idx0
        let t : GL (Fin (m + 1)) D := TauCeti.transvectionUnit h10 1
        let A'' : GL (Fin (m + 1)) D := t⁻¹ * A * t
        have hA''00 : (A'' : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1 := by
          dsimp only [A'', t]
          rw [conj_transvectionUnit_apply_second_of_ne h10 1 A h10.symm, hA00, hrow idx0,
            zero_mul, add_zero]
        have hA''10 : (A'' : Matrix (Fin (m + 1)) (Fin (m + 1)) D) idx0.succ 0 ≠ 0 := by
          dsimp only [A'', t]
          rw [conj_transvectionUnit_apply_same h10 1 A, hcol idx0, hA00, hA_succ idx0 idx0,
            ite_eq_left rfl, hrow idx0]
          have heq : (0 : D) - 1 * 1 + (lam - 1 * 0) * 1 = lam - 1 := by
            simp only [mul_one, mul_zero, sub_eq_add_neg]
            abel_nf
          rw [heq]
          exact sub_ne_zero.mpr hlam_ne_one
        exact hasPrescribedGauss_of_conj_elementary
          (TauCeti.transvectionUnit_mem_elementarySubgroup h10 1)
          (hasPrescribedGauss_of_col_ne_zero hm ih hA''00 hA''10)
      · exact lift_hasPrescribedGauss_of_schur (by omega) hA_fac (ih hS)

/-- **Prescribed Gauss decomposition over division rings**: for every division ring $D$, every
$n \ge 2$, and every non-central matrix $g \in \mathrm{GL}_n(D) \setminus Z(\mathrm{GL}_n(D))$,
there exist an elementary matrix $\gamma \in \mathrm{E}_n(D)$, a lower-unitriangular matrix
$v \in \mathrm{Matrix.lowerUnitriangularGroup}\;(\mathrm{Fin}\;n)\;D$, an upper-unitriangular
matrix $u \in \mathrm{U}_n(D)$, and a unit $\tau \in D^\times$ such that
$\gamma^{-1} g \gamma = v \, \mathrm{diag}(1, \dots, 1, \tau) \, u$. -/
theorem exists_conj_elementary_eq_lower_mul_lastDiag_mul_upper
    {n : ℕ} (hn : 2 ≤ n) {g : GL (Fin n) D} (hg : g ∉ Subgroup.center (GL (Fin n) D)) :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin n) D,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin n) D,
          ∃ τ : Dˣ,
            γ⁻¹ * g * γ =
              v * TauCeti.diagGL (fun i : Fin n ↦ if i.1 + 1 = n then τ else 1) * u := by
  change HasPrescribedGauss n g
  induction n with
  | zero => omega
  | succ m ih =>
    obtain ⟨γ₀, hγ₀, hA00⟩ := exists_conj_elementary_zero_zero_eq_one hn hg
    let A : GL (Fin (m + 1)) D := γ₀⁻¹ * g * γ₀
    have hA00' : (A : Matrix (Fin (m + 1)) (Fin (m + 1)) D) 0 0 = 1 := hA00
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨S, hA_fac, _⟩ := schur_complement_factorization A hA00'
      have hS_diag : S ∈ TauCeti.diagonalTorus D 1 :=
        TauCeti.mem_diagonalTorus_iff.mpr (Matrix.isDiag_of_subsingleton _)
      obtain ⟨d, hd⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hS_diag
      let τ : Dˣ := d 0
      have hd_eq : S = TauCeti.diagGL (fun i : Fin 1 ↦ if i.1 + 1 = 1 then τ else 1) := by
        rw [← hd]
        congr 1
        ext i
        fin_cases i
        simp [τ]
      refine hasPrescribedGauss_of_conj_elementary hγ₀
        ⟨1, one_mem _,
          firstColUnitGL (fun i ↦ (A : Matrix (Fin 2) (Fin 2) D) i.succ 0),
          firstColUnitGL_mem_lowerUnitriangularGroup _,
          firstRowUnitGL (fun j ↦ (A : Matrix (Fin 2) (Fin 2) D) 0 j.succ),
          firstRowUnitGL_mem_upperUnitriangularGroup _,
          τ, ?_⟩
      rw [inv_one, one_mul, mul_one, ← succBlockGL_lastDiag (le_refl 1) τ, ← hd_eq]
      exact hA_fac
    · have hm2 : 2 ≤ m := by omega
      exact hasPrescribedGauss_of_conj_elementary hγ₀
        (hasPrescribedGauss_succ_of_zero_zero_eq_one hm2 (fun hg' ↦ ih hm2 hg') hA00'
          (conj_notMem_center hg γ₀))

end PrescribedGauss

/-! ### 4. Concrete non-vacuity check on `GL (Fin 2) ℚ` -/

/-- The upper elementary transvection $I + E_{0, 1}$ in $\mathrm{GL}_2(\mathbb{Q})$ does not
belong to the center $Z(\mathrm{GL}_2(\mathbb{Q}))$. -/
theorem transvectionUnit_zero_one_finTwo_rat_notMem_center :
    TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℚ) ∉
      Subgroup.center (GL (Fin 2) ℚ) := by
  refine notMem_center_gl_of_offDiag_ne_zero (by decide : 2 ≤ 2) (by decide : (0 : Fin 2) ≠ 1) ?_
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
  simp

/-- Concrete instantiation of the prescribed Gauss decomposition on the non-central matrix
$I + E_{0, 1} \in \mathrm{GL}_2(\mathbb{Q})$. -/
theorem exists_conj_elementary_transvectionUnit_zero_one_finTwo_rat :
    ∃ γ ∈ TauCeti.elementarySubgroup (Fin 2) ℚ,
      ∃ v ∈ Matrix.lowerUnitriangularGroup (Fin 2) ℚ,
        ∃ u ∈ TauCeti.upperUnitriangularGroup (Fin 2) ℚ,
          ∃ τ : ℚˣ,
            γ⁻¹ * TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℚ) * γ =
              v * TauCeti.diagGL (fun i : Fin 2 ↦ if i.1 + 1 = 2 then τ else 1) * u :=
  exists_conj_elementary_eq_lower_mul_lastDiag_mul_upper (by decide : 2 ≤ 2)
    transvectionUnit_zero_one_finTwo_rat_notMem_center

end Papers.arxiv_2008_11773
