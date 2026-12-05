module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14861.MainTheorems

/-!
# A New Family of Maximum-Kernel Linearized Trinomials

This module formalizes Section 5 of Santonastaso and Zullo (*Linearized trinomials with maximum
kernel*, `arXiv:2012.14861`), constructing an infinite family of $\sigma$-linearized trinomials
with maximum $F$-kernel dimension $d$ over $\mathbb{F}_{q^n}$ when $q$ is even, $d = 2^e$, and
$n = d(d - 1) + (d - 1) = d^2 - 1$:

* **Lemma 5.2** (`comm_of_newFamily_b`, `comm_shift_of_newFamily_b`, `newFamily_b_step`):
  commutation and reduction identities for
  $b = (a^{\sigma^d (\sigma^{d(d-1)}-1)/(\sigma^d-1)})^{-1}$, together with a finite-field
  counterexample (`finalteorecurs_literal_counterexample`) to the sign typo on the exponent of
  $b$ in the statement of Lemma 5.2.
* **Remark 5.3** (`trinomialZ_newFamily_rec`, `trinomialC_newFamily_eq_choose_mul_z`):
  specialized Pascal-triangle recurrence for $z_{j,i}^{n-d+1}$ and factorization
  $c_{j,i} = \binom{j}{i} z_{j,i}$.
* **Lemma 5.4** (`trinomialC_newFamily_one`, `trinomialC_newFamily_ge_two`): explicit formulas
  for $c_{d-1, 1}$ and $c_{d-1, r}$ ($2 \le r \le d - 1$).
* **Theorem 5.1** (`trinomialC_newFamily_eq_geoSigmaProd`, `odd_choose_two_pow_sub_one`,
  `finrank_ker_sigmaTrinomial_eq_of_newFamily`,
  `finrank_ker_sigmaTrinomial_eq_of_newFamily_of_even_card`): proof that
  $\dim_F(\ker(a x + b x^\sigma - x^{\sigma^d})) = d$ for all powers of two $d = 2^e$ ($e \ge 1$).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_14861

section RecurrenceIdentities

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma sigma_pow_subNorm_eq_prod_Icc (σ : E ≃ₐ[F] E) (d m : ℕ) (a : E) :
    (σ ^ m) ((σ ^ d) (subNorm σ d (d - 1) a)) =
      ∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + m)) a := by
  rw [← AlgEquiv.mul_apply, ← pow_add, map_subNorm]
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    congr 2
    ring

private lemma sigma_pow_b_eq_inv_prod (σ : E ≃ₐ[F] E) (d : ℕ) {a b : E}
    (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) (m : ℕ) :
    (σ ^ m) b = (∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + m)) a)⁻¹ := by
  rw [hb, map_inv₀, sigma_pow_subNorm_eq_prod_Icc σ d m a]

private lemma sigma_pow_add_finrank [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (m : ℕ) (x : E) :
    (σ ^ (m + Module.finrank F E)) x = (σ ^ m) x := by
  rw [pow_add, AlgEquiv.mul_apply, hσ.pow_finrank_eq_one, AlgEquiv.one_apply]

private lemma prod_Icc_split {M : Type*} [CommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) :
    ∏ i ∈ Finset.Icc a c, f i =
      (∏ i ∈ Finset.Icc a b, f i) * ∏ i ∈ Finset.Icc (b + 1) c, f i := by
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [← Finset.prod_union hdisj, hunion]

private lemma prod_Icc_succ_left {M : Type*} [CommMonoid M] (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∏ i ∈ Finset.Icc a b, f i = f a * ∏ i ∈ Finset.Icc (a + 1) b, f i := by
  rw [prod_Icc_split f (by omega) hab, Finset.Icc_self, Finset.prod_singleton]

/-- First commutation identity for the new family: when $n = d^2 - 1$ and
$b = ((\sigma^d)(\mathrm{subNorm}\,\sigma\,d\,(d-1)\,a))^{-1}$, we have
$a^{\sigma^d} b = a^\sigma b^{\sigma^d}$. -/
theorem comm_of_newFamily_b [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) :
    (σ ^ d) a * b = σ a * (σ ^ d) b := by
  have hb0 : b = ((σ ^ d) a * ∏ i ∈ Finset.Icc 2 (d - 1), (σ ^ (i * d)) a)⁻¹ := by
    have h0 := sigma_pow_b_eq_inv_prod σ d hb 0
    simp only [pow_zero, AlgEquiv.one_apply, add_zero] at h0
    rw [h0, prod_Icc_succ_left (fun i => (σ ^ (i * d)) a) (by omega), one_mul]
  have hbd : (σ ^ d) b = ((∏ i ∈ Finset.Icc 2 (d - 1), (σ ^ (i * d)) a) * σ a)⁻¹ := by
    rw [sigma_pow_b_eq_inv_prod σ d hb d]
    congr 1
    have hshift : ∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + d)) a =
        ∏ j ∈ Finset.Icc 2 d, (σ ^ (j * d)) a := by
      refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i _; congr 2; ring
    rw [hshift, prod_Icc_split (fun j => (σ ^ (j * d)) a) (b := d - 1) (by omega) (by omega)]
    have hlast : Finset.Icc (d - 1 + 1) d = {d} := by
      rw [show d - 1 + 1 = d by omega, Finset.Icc_self]
    rw [hlast, Finset.prod_singleton]
    have hdd : d * d = 1 + Module.finrank F E := by
      rw [hn]
      have h1 : 1 ≤ d := by omega
      zify [h1]; ring
    rw [hdd, sigma_pow_add_finrank hσ 1 a, pow_one]
  rw [hbd, hb0, mul_inv, mul_inv]
  have h1 : (σ ^ d) a ≠ 0 := (map_ne_zero (σ ^ d)).mpr ha
  have h2 : σ a ≠ 0 := (map_ne_zero σ).mpr ha
  calc (σ ^ d) a * (((σ ^ d) a)⁻¹ * (∏ i ∈ Finset.Icc 2 (d - 1), (σ ^ (i * d)) a)⁻¹)
      = ((σ ^ d) a * ((σ ^ d) a)⁻¹) * (∏ i ∈ Finset.Icc 2 (d - 1), (σ ^ (i * d)) a)⁻¹ := by ring
    _ = (∏ i ∈ Finset.Icc 2 (d - 1), (σ ^ (i * d)) a)⁻¹ := by rw [mul_inv_cancel₀ h1, one_mul]
    _ = (σ a * (σ a)⁻¹) * (∏ i ∈ Finset.Icc 2 (d - 1), (σ ^ (i * d)) a)⁻¹ := by
        rw [mul_inv_cancel₀ h2, one_mul]
    _ = σ a * ((∏ i ∈ Finset.Icc 2 (d - 1), (σ ^ (i * d)) a)⁻¹ * (σ a)⁻¹) := by ring

/-- Shifted commutation identity: for every $k \ge d + 1$,
$a^{\sigma^{k-1}} b^{\sigma^{k-d-1}} = a^{\sigma^{k-d}} b^{\sigma^{k-1}}$. -/
theorem comm_shift_of_newFamily_b [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {k : ℕ} (hk : d + 1 ≤ k) :
    (σ ^ (k - 1)) a * (σ ^ (k - d - 1)) b = (σ ^ (k - d)) a * (σ ^ (k - 1)) b := by
  have h := congrArg (σ ^ (k - d - 1)) (comm_of_newFamily_b hσ hd hn ha hb)
  simp only [map_mul] at h
  have h1 : (σ ^ (k - d - 1)) ((σ ^ d) a) = (σ ^ (k - 1)) a := by
    rw [← AlgEquiv.mul_apply, ← pow_add, show k - d - 1 + d = k - 1 by omega]
  have h2 : (σ ^ (k - d - 1)) (σ a) = (σ ^ (k - d)) a := by
    rw [show σ a = (σ ^ 1) a by rw [pow_one], ← AlgEquiv.mul_apply, ← pow_add,
      show k - d - 1 + 1 = k - d by omega]
  have h3 : (σ ^ (k - d - 1)) ((σ ^ d) b) = (σ ^ (k - 1)) b := by
    rw [← AlgEquiv.mul_apply, ← pow_add, show k - d - 1 + d = k - 1 by omega]
  rwa [h1, h2, h3] at h

/-- Reduction step for products of $b$ and $a^{-1}$ along powers of $\sigma$: for
$1 \le u \le r - 1$ and $r \le d - 1$,
$b^{\sigma^{d(r-u)+u-1}} \prod_{i=1}^{r-u} (a^{\sigma^{id+u-1}})^{-1} =
(a^{\sigma^u})^{-1} b^{\sigma^{u-1}} \prod_{i=1}^{r-u-1} (a^{\sigma^{id+u}})^{-1}$.
(This corrects the sign typo $b^{-\sigma^{u-1}}$ in the statement to $b^{\sigma^{u-1}}$, matching
the proof and subsequent application.) -/
theorem newFamily_b_step [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {r u : ℕ} (hu1 : 1 ≤ u) (hur : u ≤ r - 1) (hrd : r ≤ d - 1) :
    (σ ^ (d * (r - u) + u - 1)) b *
      (∏ i ∈ Finset.Icc 1 (r - u), (σ ^ (i * d + u - 1)) a)⁻¹ =
      ((σ ^ u) a)⁻¹ * (σ ^ (u - 1)) b *
        (∏ i ∈ Finset.Icc 1 (r - u - 1), (σ ^ (i * d + u)) a)⁻¹ := by
  set m := r - u
  have hm1 : 1 ≤ m := by omega
  have hmd : m ≤ d - 2 := by omega
  rw [sigma_pow_b_eq_inv_prod σ d hb (d * m + u - 1),
    sigma_pow_b_eq_inv_prod σ d hb (u - 1)]
  have hreindex :
      ∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + (d * m + u - 1))) a =
        ∏ j ∈ Finset.Icc (m + 1) (m + d - 1), (σ ^ (j * d + u - 1)) a := by
    refine Finset.prod_bij (fun i _ => m + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro _ _ _ _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - m, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hexp : i * d + (d * m + u - 1) = (m + i) * d + u - 1 := by
        have h1 : 1 ≤ d * m + u := by nlinarith
        have h2 : 1 ≤ (m + i) * d + u := by nlinarith
        zify [h1, h2]; ring
      rw [hexp]
  rw [hreindex,
    prod_Icc_split (fun j => (σ ^ (j * d + u - 1)) a) (b := d - 1) (by omega) (by omega)]
  have hfirst :
      (∏ i ∈ Finset.Icc 1 m, (σ ^ (i * d + u - 1)) a) *
        (∏ j ∈ Finset.Icc (m + 1) (d - 1), (σ ^ (j * d + u - 1)) a) =
      ∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + (u - 1))) a := by
    rw [← prod_Icc_split (fun j => (σ ^ (j * d + u - 1)) a) (by omega) (by omega)]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2; omega
  have hsecond :
      ∏ j ∈ Finset.Icc (d - 1 + 1) (m + d - 1), (σ ^ (j * d + u - 1)) a =
        (σ ^ u) a * ∏ k ∈ Finset.Icc 1 (m - 1), (σ ^ (k * d + u)) a := by
    have hshift :
        ∏ j ∈ Finset.Icc (d - 1 + 1) (m + d - 1), (σ ^ (j * d + u - 1)) a =
          ∏ k ∈ Finset.Icc 0 (m - 1), (σ ^ (k * d + u)) a := by
      refine Finset.prod_bij (fun j _ => j - d) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k + d, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hexp : j * d + u - 1 = ((j - d) * d + u) + Module.finrank F E := by
          rw [hn]
          have hjd : d ≤ j := by omega
          have h1 : 1 ≤ j * d + u := by omega
          have hd1 : 1 ≤ d := by omega
          zify [hjd, h1, hd1]; ring
        rw [hexp, sigma_pow_add_finrank hσ]
    rw [hshift, prod_Icc_succ_left (fun k => (σ ^ (k * d + u)) a) (by omega), zero_mul, zero_add]
  rw [hsecond, mul_inv, mul_inv]
  have hmerge :
      (∏ j ∈ Finset.Icc (m + 1) (d - 1), (σ ^ (j * d + u - 1)) a)⁻¹ *
        (∏ i ∈ Finset.Icc 1 m, (σ ^ (i * d + u - 1)) a)⁻¹ =
      (∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + (u - 1))) a)⁻¹ := by
    rw [← mul_inv, mul_comm, hfirst]
  calc
    (∏ i ∈ Finset.Icc (m + 1) (d - 1), (σ ^ (i * d + u - 1)) a)⁻¹ *
        (((σ ^ u) a)⁻¹ * (∏ k ∈ Finset.Icc 1 (m - 1), (σ ^ (k * d + u)) a)⁻¹) *
      (∏ i ∈ Finset.Icc 1 m, (σ ^ (i * d + u - 1)) a)⁻¹
      = ((σ ^ u) a)⁻¹ *
          ((∏ j ∈ Finset.Icc (m + 1) (d - 1), (σ ^ (j * d + u - 1)) a)⁻¹ *
            (∏ i ∈ Finset.Icc 1 m, (σ ^ (i * d + u - 1)) a)⁻¹) *
          (∏ k ∈ Finset.Icc 1 (m - 1), (σ ^ (k * d + u)) a)⁻¹ := by ring
    _ = ((σ ^ u) a)⁻¹ * (∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + (u - 1))) a)⁻¹ *
          (∏ k ∈ Finset.Icc 1 (m - 1), (σ ^ (k * d + u)) a)⁻¹ := by rw [hmerge]

/-- Counterexample showing that the literal reduction formula with `((σ ^ (u - 1)) b)⁻¹` in place
of `(σ ^ (u - 1)) b` fails over the finite field extension `GaloisField 2 15 / ZMod 2` with
`d = 4`, `r = 2`, `u = 1` (even under all standing hypotheses of the main family theorem). -/
theorem finalteorecurs_literal_counterexample :
    ∃ σ : GaloisField 2 15 ≃ₐ[ZMod 2] GaloisField 2 15,
      IsGalGenerator (ZMod 2) (GaloisField 2 15) σ ∧
      (∀ x : GaloisField 2 15, σ x = x ^ 2) ∧
      Module.finrank (ZMod 2) (GaloisField 2 15) = 4 * (4 - 1) + (4 - 1) ∧
      ∃ a : GaloisField 2 15,
        a ≠ 0 ∧ Algebra.norm (ZMod 2) a = 1 ∧
        let b := ((σ ^ 4) (subNorm σ 4 3 a))⁻¹
        (σ ^ (4 * (2 - 1) + 1 - 1)) b *
          (∏ i ∈ Finset.Icc 1 (2 - 1), (σ ^ (i * 4 + 1 - 1)) a)⁻¹ ≠
          ((σ ^ 1) a)⁻¹ * ((σ ^ (1 - 1)) b)⁻¹ *
            (∏ i ∈ Finset.Icc 1 (2 - 1 - 1), (σ ^ (i * 4 + 1)) a)⁻¹ := by
  classical
  have := Fintype.ofFinite (GaloisField 2 15)
  let σ := frobeniusAlgEquiv (ZMod 2) (GaloisField 2 15)
  have hgen : IsGalGenerator (ZMod 2) (GaloisField 2 15) σ :=
    isGalGenerator_frobeniusAlgEquiv
  have hsq : ∀ x : GaloisField 2 15, σ x = x ^ 2 := fun x => by
    dsimp only [σ]
    rw [frobeniusAlgEquiv_apply, ZMod.card]
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 15) = 4 * (4 - 1) + (4 - 1) := by
    rw [GaloisField.finrank 2 (by decide : (15 : ℕ) ≠ 0)]
  refine ⟨σ, hgen, hsq, hfin, ?_⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 15)ˣ)
  let a : GaloisField 2 15 := (g : GaloisField 2 15)
  have ha : a ≠ 0 := g.ne_zero
  have hnorm : Algebra.norm (ZMod 2) a = 1 := by
    have hne : Algebra.norm (ZMod 2) a ≠ 0 := by
      intro h0
      exact ha ((Algebra.norm_eq_zero_iff (R := ZMod 2)).mp h0)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Algebra.norm (ZMod 2) a) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  refine ⟨a, ha, hnorm, ?_⟩
  intro b hlit
  have hrep := newFamily_b_step hgen (d := 4) (by omega) hfin (a := a) (b := b) rfl
    (r := 2) (u := 1) (by omega) (by omega) (by omega)
  have heq : ((σ ^ 1) a)⁻¹ * (σ ^ (1 - 1)) b *
      (∏ i ∈ Finset.Icc 1 (2 - 1 - 1), (σ ^ (i * 4 + 1)) a)⁻¹ =
      ((σ ^ 1) a)⁻¹ * ((σ ^ (1 - 1)) b)⁻¹ *
        (∏ i ∈ Finset.Icc 1 (2 - 1 - 1), (σ ^ (i * 4 + 1)) a)⁻¹ :=
    hrep.symm.trans hlit
  have hprod0 : (∏ i ∈ Finset.Icc 1 (2 - 1 - 1), (σ ^ (i * 4 + 1)) a)⁻¹ = 1 := by
    have : Finset.Icc 1 (2 - 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.prod_empty, inv_one]
  rw [hprod0, mul_one, mul_one, show 1 - 1 = 0 by omega, pow_zero, AlgEquiv.one_apply] at heq
  have hσa : ((σ ^ 1) a)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (σ ^ 1)).mpr ha)
  have hbinv : b = b⁻¹ := mul_left_cancel₀ hσa heq
  have hb_ne : b ≠ 0 := inv_ne_zero ((map_ne_zero (σ ^ 4)).mpr (subNorm_ne_zero σ 4 3 ha))
  have hbsq : b ^ 2 = 1 := by
    calc b ^ 2 = b * b := sq b
      _ = b * b⁻¹ := by nth_rw 2 [hbinv]
      _ = 1 := mul_inv_cancel₀ hb_ne
  have hchar2 : (2 : GaloisField 2 15) = 0 := by
    have : CharP (GaloisField 2 15) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 15)).injective 2
    exact CharP.cast_eq_zero (GaloisField 2 15) 2
  have hb1 : b = 1 := by
    have hsq0 : (b - 1) ^ 2 = 0 := by
      calc (b - 1) ^ 2 = b ^ 2 - 2 * b + 1 := by ring
        _ = 1 - 0 * b + 1 := by rw [hbsq, hchar2]
        _ = 2 := by ring
        _ = 0 := hchar2
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hsub1 : (σ ^ 4) (subNorm σ 4 3 a) = 1 := by
    have : b⁻¹ = 1 := by rw [hb1, inv_one]
    simpa [b] using this
  have hpow : (σ ^ 4) (subNorm σ 4 3 a) = a ^ 4368 := by
    rw [map_subNorm, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul]
    have hfrob : ∀ m : ℕ, (σ ^ m) a = a ^ 2 ^ m := fun m => by
      dsimp only [σ]
      rw [frobeniusAlgEquiv_pow_apply, ZMod.card]
    rw [hfrob, hfrob, hfrob, ← pow_add, ← pow_add]
    rfl
  rw [hpow] at hsub1
  have hgpow : g ^ 4368 = 1 := by
    ext
    simpa [a] using hsub1
  have hord : orderOf g = Nat.card (GaloisField 2 15)ˣ :=
    orderOf_eq_card_of_forall_mem_zpowers hg
  have hcardE : Fintype.card (GaloisField 2 15) = 2 ^ 15 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 15 (by decide)]
  have hord_val : orderOf g = 32767 := by
    rw [hord, Nat.card_eq_fintype_card, Fintype.card_units, hcardE]
    decide
  have hdvd : 32767 ∣ 4368 := by
    rw [← hord_val]
    exact orderOf_dvd_of_pow_eq_one hgpow
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)

end RecurrenceIdentities

section PascalRecurrenceAndCoefficients

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma k_newFamily_eq {d : ℕ} (hd : 2 ≤ d) :
    ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
  have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hd2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
  push_cast
  rw [hd1, hd2]
  ring

/-- Specialized Pascal-triangle recurrence for $z_{j,i}^{n-d+1}$ when $n = d^2 - 1$ and
$b = ((\sigma^d)(\mathrm{subNorm}\,\sigma\,d\,(d-1)\,a))^{-1}$. -/
theorem trinomialZ_newFamily_rec [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) :
    let k : ℤ := ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ)
    trinomialZ σ d a b k 0 0 = 1 ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ d - 1 →
      trinomialZ σ d a b k j 0 =
        trinomialZ σ d a b k (j - 1) 0 * (σ ^ (d * (d - j) - 1)) a) ∧
    (∀ j i : ℕ, 1 ≤ j → j ≤ d - 1 → 0 < i → i < j →
      trinomialZ σ d a b k j i =
        trinomialZ σ d a b k (j - 1) i * (σ ^ (d * (d - j) + i - 1)) a ∧
      trinomialZ σ d a b k j i =
        trinomialZ σ d a b k (j - 1) (i - 1) * (σ ^ (d * (d - j) + i - 2)) b) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ d - 1 →
      trinomialZ σ d a b k j j =
        trinomialZ σ d a b k (j - 1) (j - 1) * (σ ^ (d * (d - j) + j - 2)) b) := by
  intro k
  have hk : k = (d : ℤ) * ((d : ℤ) - 1) := k_newFamily_eq hd
  have hcomm := comm_of_newFamily_b hσ hd hn ha hb
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro j hj1 hjd
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [trinomialZ_succ_zero, Nat.add_sub_cancel]
    have hexp : k - (j' : ℤ) * d - 1 = ((d * (d - (j' + 1)) - 1 : ℕ) : ℤ) := by
      have hpos : 1 ≤ d * (d - (j' + 1)) := by
        have h1 : 1 ≤ d - (j' + 1) := by omega
        nlinarith
      have hdj : j' + 1 ≤ d := by omega
      rw [hk]
      zify [hpos, hdj]
      ring
    rw [hexp, zpow_natCast]
  · intro j i hj1 hjd hi0 hij
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    constructor
    · rw [trinomialZ_succ_of_lt σ d a b k hi0 hij, Nat.add_sub_cancel]
      have hexp : k - (j' : ℤ) * d + i - 1 = ((d * (d - (j' + 1)) + i - 1 : ℕ) : ℤ) := by
        have hdj : j' + 1 ≤ d := by omega
        have hpos : 1 ≤ d * (d - (j' + 1)) + i := by omega
        rw [hk]
        zify [hpos, hdj]
        ring
      rw [hexp, zpow_natCast]
    · rw [trinomialZ_succ_eq_right σ hcomm k hi0 (by omega), Nat.add_sub_cancel]
      have hexp : k - (j' : ℤ) * d + i - 2 = ((d * (d - (j' + 1)) + i - 2 : ℕ) : ℤ) := by
        have hdj : j' + 1 ≤ d := by omega
        have hpos : 2 ≤ d * (d - (j' + 1)) + i := by
          have h1 : 1 ≤ d - (j' + 1) := by omega
          nlinarith
        rw [hk]
        zify [hpos, hdj]
        ring
      rw [hexp, zpow_natCast]
  · intro j hj1 hjd
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [trinomialZ_succ_self, Nat.add_sub_cancel]
    have hexp : k - (j' : ℤ) * d + j' - 1 = ((d * (d - (j' + 1)) + (j' + 1) - 2 : ℕ) : ℤ) := by
      have hdj : j' + 1 ≤ d := by omega
      have hpos : 2 ≤ d * (d - (j' + 1)) + (j' + 1) := by
        have h1 : 1 ≤ d - (j' + 1) := by omega
        nlinarith
      rw [hk]
      zify [hpos, hdj]
      ring
    rw [hexp, zpow_natCast]

/-- Pascal-triangle factorization $c_{j,i}^{n-d+1} = \binom{j}{i} z_{j,i}^{n-d+1}$ for the new
family. -/
theorem trinomialC_newFamily_eq_choose_mul_z [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 2 ≤ d)
    (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) (j i : ℕ) :
    trinomialC σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) j i =
      (Nat.choose j i : E) *
        trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) j i :=
  trinomialC_eq_choose_mul_trinomialZ σ (comm_of_newFamily_b hσ hd hn ha hb) _ j i

private lemma trinomialZ_newFamily_zero [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {j : ℕ} (hj : j ≤ d - 1) :
    trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) j 0 =
      ∏ i ∈ Finset.Icc (d - j) (d - 1), (σ ^ (i * d - 1)) a := by
  have hrec := (trinomialZ_newFamily_rec hσ hd hn ha hb).2.1
  induction j with
  | zero =>
    rw [trinomialZ_zero, Nat.sub_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    simp
  | succ j ih =>
    rw [hrec (j + 1) (by omega) hj, Nat.add_sub_cancel, ih (by omega)]
    conv_rhs =>
      rw [prod_Icc_succ_left (fun i => (σ ^ (i * d - 1)) a) (by omega),
        show d - (j + 1) + 1 = d - j by omega]
    rw [mul_comm (d - (j + 1)) d, mul_comm]

private lemma trinomialZ_newFamily_unroll [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d - 1) :
    ∀ s : ℕ, s ≤ r →
      trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1) r =
        (∏ v ∈ Finset.Icc (r - s) (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
          trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1 - s) (r - s) := by
  have hrec := trinomialZ_newFamily_rec hσ hd hn ha hb
  intro s
  induction s with
  | zero =>
    intro _
    simp [Finset.Icc_eq_empty (show ¬ r ≤ r - 1 by omega)]
  | succ s ih =>
    intro hs
    rw [ih (by omega)]
    have hstep :
        trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1 - s) (r - s) =
          trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ)
            (d - 1 - (s + 1)) (r - (s + 1)) *
          (σ ^ ((r - (r - (s + 1))) * d + (r - (s + 1)) - 1)) b := by
      have hexp : d * (d - (d - 1 - s)) + (r - s) - 2 =
          (r - (r - (s + 1))) * d + (r - (s + 1)) - 1 := by
        have h1 : d - (d - 1 - s) = s + 1 := by omega
        have h2 : r - (r - (s + 1)) = s + 1 := by omega
        rw [h1, h2]
        have h3 : 2 ≤ d * (s + 1) + (r - s) := by nlinarith
        have h4 : 1 ≤ (s + 1) * d + (r - (s + 1)) := by nlinarith
        have h5 : s + 1 ≤ r := hs
        have h6 : s ≤ r := by omega
        zify [h3, h4, h5, h6]
        ring
      by_cases hlt : r - s < d - 1 - s
      · have h := (hrec.2.2.1 (d - 1 - s) (r - s) (by omega) (by omega) (by omega) hlt).2
        rw [show d - 1 - s - 1 = d - 1 - (s + 1) by omega,
          show r - s - 1 = r - (s + 1) by omega, hexp] at h
        exact h
      · have heq : r - s = d - 1 - s := by omega
        have h := hrec.2.2.2 (d - 1 - s) (by omega) (by omega)
        have hexp' : d * (d - (d - 1 - s)) + (d - 1 - s) - 2 =
            (r - (r - (s + 1))) * d + (r - (s + 1)) - 1 := by
          rw [← hexp, heq]
        rw [show d - 1 - s - 1 = d - 1 - (s + 1) by omega, hexp'] at h
        have hrsub : r - (s + 1) = d - 1 - (s + 1) := by omega
        have hL : trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1 - s) (r - s) =
            trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1 - s) (d - 1 - s) := by
          rw [heq]
        have hR : trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ)
            (d - 1 - (s + 1)) (r - (s + 1)) =
            trinomialZ σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ)
              (d - 1 - (s + 1)) (d - 1 - (s + 1)) := by
          rw [hrsub]
        rw [hL, hR]
        exact h
    rw [hstep]
    conv_rhs =>
      rw [prod_Icc_succ_left (fun v => (σ ^ ((r - v) * d + v - 1)) b) (by omega),
        show r - (s + 1) + 1 = r - s by omega]
    ring

private lemma trinomialZ_newFamily_tail [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 2 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d - 1) :
    (σ ^ (r * d - 1)) b * (∏ i ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (i * d - 1)) a) =
      (∏ i ∈ Finset.Icc 1 (r - 1), (σ ^ (i * d)) a)⁻¹ * a⁻¹ := by
  rw [sigma_pow_b_eq_inv_prod σ d hb (r * d - 1)]
  have hreindex :
      ∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + (r * d - 1))) a =
        ∏ j ∈ Finset.Icc (r + 1) (d - 1 + r), (σ ^ (j * d - 1)) a := by
    refine Finset.prod_bij (fun i _ => i + r) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro _ _ _ _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hexp : i * d + (r * d - 1) = (i + r) * d - 1 := by
        have h1 : 1 ≤ r * d := by nlinarith
        have h2 : 1 ≤ (i + r) * d := by nlinarith
        zify [h1, h2]; ring
      rw [hexp]
  rw [hreindex,
    prod_Icc_split (fun j => (σ ^ (j * d - 1)) a) (b := d - 1) (by omega) (by omega)]
  have hsecond :
      ∏ j ∈ Finset.Icc (d - 1 + 1) (d - 1 + r), (σ ^ (j * d - 1)) a =
        a * ∏ m ∈ Finset.Icc 1 (r - 1), (σ ^ (m * d)) a := by
    have hshift :
        ∏ j ∈ Finset.Icc (d - 1 + 1) (d - 1 + r), (σ ^ (j * d - 1)) a =
          ∏ m ∈ Finset.Icc 0 (r - 1), (σ ^ (m * d)) a := by
      refine Finset.prod_bij (fun j _ => j - d) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨m + d, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have hexp : j * d - 1 = (j - d) * d + Module.finrank F E := by
          rw [hn]
          have hjd : d ≤ j := by omega
          have h1 : 1 ≤ j * d := by nlinarith
          have hd1 : 1 ≤ d := by omega
          zify [hjd, h1, hd1]; ring
        rw [hexp, sigma_pow_add_finrank hσ]
    rw [hshift, prod_Icc_succ_left (fun m => (σ ^ (m * d)) a) (by omega), zero_mul, pow_zero,
      AlgEquiv.one_apply]
  rw [hsecond, mul_inv, mul_inv]
  have hnz : ∏ j ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (j * d - 1)) a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero _).mpr ha
  calc
    (∏ i ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (i * d - 1)) a)⁻¹ *
        (a⁻¹ * (∏ m ∈ Finset.Icc 1 (r - 1), (σ ^ (m * d)) a)⁻¹) *
        ∏ i ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (i * d - 1)) a
      = ((∏ m ∈ Finset.Icc 1 (r - 1), (σ ^ (m * d)) a)⁻¹ * a⁻¹) *
          ((∏ j ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (j * d - 1)) a)⁻¹ *
            ∏ i ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (i * d - 1)) a) := by ring
    _ = (∏ m ∈ Finset.Icc 1 (r - 1), (σ ^ (m * d)) a)⁻¹ * a⁻¹ := by
        rw [inv_mul_cancel₀ hnz, mul_one]

/-- Explicit formula for $c_{d-1, 1}^{n-d+1} = (d - 1) a^{-1}$ in the new family. -/
theorem trinomialC_newFamily_one [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 3 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) :
    trinomialC σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1) 1 =
      ((d - 1 : ℕ) : E) * a⁻¹ := by
  rw [trinomialC_newFamily_eq_choose_mul_z hσ (by omega) hn ha hb, Nat.choose_one_right,
    trinomialZ_newFamily_unroll hσ (by omega) hn ha hb (r := 1) (le_refl 1) (by omega) 1
      (le_refl 1),
    trinomialZ_newFamily_zero hσ (by omega) hn ha hb (by omega)]
  have hIcc0 : Finset.Icc (1 - 1) (1 - 1) = {0} := by simp
  rw [hIcc0, Finset.prod_singleton, Nat.sub_zero, one_mul, add_zero,
    show d - (d - 1 - 1) = 1 + 1 by omega]
  have htail := trinomialZ_newFamily_tail hσ (by omega) hn ha hb (r := 1) (le_refl 1) (by omega)
  rw [one_mul, show 1 - 1 = 0 by omega, Finset.Icc_eq_empty (a := 1) (b := 0) (by decide),
    Finset.prod_empty, inv_one, one_mul] at htail
  rw [htail]

/-- Explicit product formula for $c_{d-1, r}^{n-d+1}$ ($2 \le r \le d - 1$) in the new family. -/
theorem trinomialC_newFamily_ge_two [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 3 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {r : ℕ} (hr2 : 2 ≤ r) (hrd : r ≤ d - 1) :
    trinomialC σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1) r =
      ((Nat.choose (d - 1) r : ℕ) : E) *
        (∏ v ∈ Finset.Icc 1 (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
        (∏ i ∈ Finset.Icc 1 (r - 1), (σ ^ (i * d)) a)⁻¹ * a⁻¹ := by
  rw [trinomialC_newFamily_eq_choose_mul_z hσ (by omega) hn ha hb,
    trinomialZ_newFamily_unroll hσ (by omega) hn ha hb (by omega) hrd r (le_refl r),
    Nat.sub_self, trinomialZ_newFamily_zero hσ (by omega) hn ha hb (by omega),
    show d - (d - 1 - r) = r + 1 by omega,
    prod_Icc_succ_left (fun v => (σ ^ ((r - v) * d + v - 1)) b) (by omega),
    Nat.sub_zero, add_zero, zero_add]
  have htail := trinomialZ_newFamily_tail hσ (by omega) hn ha hb (by omega) hrd
  calc
    (Nat.choose (d - 1) r : E) *
        (((σ ^ (r * d - 1)) b * ∏ v ∈ Finset.Icc 1 (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
          ∏ i ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (i * d - 1)) a)
      = (Nat.choose (d - 1) r : E) *
          (∏ v ∈ Finset.Icc 1 (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
          ((σ ^ (r * d - 1)) b * ∏ i ∈ Finset.Icc (r + 1) (d - 1), (σ ^ (i * d - 1)) a) := by
        ring
    _ = ((Nat.choose (d - 1) r : ℕ) : E) *
          (∏ v ∈ Finset.Icc 1 (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
          (∏ i ∈ Finset.Icc 1 (r - 1), (σ ^ (i * d)) a)⁻¹ * a⁻¹ := by
        rw [htail]; ring

end PascalRecurrenceAndCoefficients

section MainFamilyTheorem

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma newFamily_prod_reduce [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {d : ℕ} (hd : 3 ≤ d) (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {r : ℕ} (hrd : r ≤ d - 1) :
    ∀ u : ℕ, u ≤ r - 1 →
      (∏ v ∈ Finset.Icc 1 (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
        (∏ i ∈ Finset.Icc 1 (r - 1), (σ ^ (i * d)) a)⁻¹ * a⁻¹ =
      (∏ v ∈ Finset.Icc (u + 1) (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
        (∏ i ∈ Finset.Icc 1 (r - 1 - u), (σ ^ (i * d + u)) a)⁻¹ *
        geoSigmaProd σ b u * (geoSigmaProd σ a (u + 1))⁻¹ := by
  intro u
  induction u with
  | zero =>
    intro _
    simp
  | succ u ih =>
    intro hu
    rw [ih (by omega),
      prod_Icc_succ_left (fun v => (σ ^ ((r - v) * d + v - 1)) b) hu]
    have hstep := newFamily_b_step hσ (by omega) hn hb (r := r) (u := u + 1) (by omega) hu hrd
    have h1 : (r - (u + 1)) * d + (u + 1) - 1 = d * (r - (u + 1)) + (u + 1) - 1 := by
      rw [mul_comm]
    have h2 : r - 1 - u = r - (u + 1) := by omega
    have h3 : (∏ i ∈ Finset.Icc 1 (r - 1 - u), (σ ^ (i * d + u)) a)⁻¹ =
        (∏ i ∈ Finset.Icc 1 (r - (u + 1)), (σ ^ (i * d + (u + 1) - 1)) a)⁻¹ := by
      rw [h2]
      rfl
    have h4 : r - (u + 1) - 1 = r - 1 - (u + 1) := by omega
    rw [h1, h3]
    calc
      ((σ ^ (d * (r - (u + 1)) + (u + 1) - 1)) b *
          ∏ v ∈ Finset.Icc (u + 1 + 1) (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
          (∏ i ∈ Finset.Icc 1 (r - (u + 1)), (σ ^ (i * d + (u + 1) - 1)) a)⁻¹ *
          geoSigmaProd σ b u * (geoSigmaProd σ a (u + 1))⁻¹
        = (∏ v ∈ Finset.Icc (u + 1 + 1) (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
            ((σ ^ (d * (r - (u + 1)) + (u + 1) - 1)) b *
              (∏ i ∈ Finset.Icc 1 (r - (u + 1)), (σ ^ (i * d + (u + 1) - 1)) a)⁻¹) *
            geoSigmaProd σ b u * (geoSigmaProd σ a (u + 1))⁻¹ := by ring
      _ = (∏ v ∈ Finset.Icc (u + 1 + 1) (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
            (((σ ^ (u + 1)) a)⁻¹ * (σ ^ (u + 1 - 1)) b *
              (∏ i ∈ Finset.Icc 1 (r - (u + 1) - 1), (σ ^ (i * d + (u + 1))) a)⁻¹) *
            geoSigmaProd σ b u * (geoSigmaProd σ a (u + 1))⁻¹ := by rw [hstep]
      _ = (∏ v ∈ Finset.Icc (u + 1 + 1) (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
            (∏ i ∈ Finset.Icc 1 (r - 1 - (u + 1)), (σ ^ (i * d + (u + 1))) a)⁻¹ *
            (geoSigmaProd σ b u * (σ ^ u) b) *
            ((geoSigmaProd σ a (u + 1))⁻¹ * ((σ ^ (u + 1)) a)⁻¹) := by
          rw [h4, Nat.add_sub_cancel]; ring
      _ = (∏ v ∈ Finset.Icc (u + 1 + 1) (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
            (∏ i ∈ Finset.Icc 1 (r - 1 - (u + 1)), (σ ^ (i * d + (u + 1))) a)⁻¹ *
            geoSigmaProd σ b (u + 1) * (geoSigmaProd σ a (u + 1 + 1))⁻¹ := by
          rw [← geoSigmaProd_succ, ← mul_inv, ← geoSigmaProd_succ]

/-- Simplified geometric-product formula for $c_{d-1, r}^{n-d+1}$ ($1 \le r \le d - 1$):
$c_{d-1, r} = \binom{d-1}{r} \left(\prod_{i=0}^{r-2} b^{\sigma^i}\right)
\left(\prod_{i=0}^{r-1} a^{\sigma^i}\right)^{-1}$. -/
theorem trinomialC_newFamily_eq_geoSigmaProd [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 3 ≤ d)
    (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (ha : a ≠ 0) (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d - 1) :
    trinomialC σ d a b ((d * (d - 2) + (d - 1) + 1 : ℕ) : ℤ) (d - 1) r =
      ((Nat.choose (d - 1) r : ℕ) : E) *
        geoSigmaProd σ b (r - 1) * (geoSigmaProd σ a r)⁻¹ := by
  by_cases hr : r = 1
  · subst hr
    rw [trinomialC_newFamily_one hσ hd hn ha hb, Nat.choose_one_right, Nat.sub_self,
      geoSigmaProd_zero, geoSigmaProd_one, mul_one]
  · rw [trinomialC_newFamily_ge_two hσ hd hn ha hb (by omega) hrd]
    have hred := newFamily_prod_reduce hσ hd hn hb hrd (r - 1) (le_refl (r - 1))
    rw [Finset.Icc_eq_empty (a := r - 1 + 1) (b := r - 1) (by omega),
      Nat.sub_self, Finset.Icc_eq_empty (a := 1) (b := 0) (by decide),
      show r - 1 + 1 = r by omega] at hred
    simp only [Finset.prod_empty, inv_one, one_mul] at hred
    calc
      ((Nat.choose (d - 1) r : ℕ) : E) *
          (∏ v ∈ Finset.Icc 1 (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
          (∏ i ∈ Finset.Icc 1 (r - 1), (σ ^ (i * d)) a)⁻¹ * a⁻¹
        = ((Nat.choose (d - 1) r : ℕ) : E) *
            ((∏ v ∈ Finset.Icc 1 (r - 1), (σ ^ ((r - v) * d + v - 1)) b) *
              (∏ i ∈ Finset.Icc 1 (r - 1), (σ ^ (i * d)) a)⁻¹ * a⁻¹) := by ring
      _ = ((Nat.choose (d - 1) r : ℕ) : E) *
            geoSigmaProd σ b (r - 1) * (geoSigmaProd σ a r)⁻¹ := by rw [hred]; ring

/-- Every binomial coefficient $\binom{2^e - 1}{r}$ with $r \le 2^e - 1$ is odd. -/
theorem odd_choose_two_pow_sub_one (e : ℕ) :
    ∀ r : ℕ, r ≤ 2 ^ e - 1 → Odd (Nat.choose (2 ^ e - 1) r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction e with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by simp at hr; omega
    simp
  | succ e ih =>
    intro r hr
    have h2pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    have hdecomp : 2 ^ (e + 1) - 1 = 2 * (2 ^ e - 1) + 1 := by
      rw [pow_succ']; omega
    have hmod : (2 ^ (e + 1) - 1) % 2 = 1 := by rw [hdecomp]; omega
    have hdiv : (2 ^ (e + 1) - 1) / 2 = 2 ^ e - 1 := by rw [hdecomp]; omega
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
      (n := 2 ^ (e + 1) - 1) (k := r)
    rw [hmod, hdiv] at hluc
    have h1choose : (1 : ℕ).choose (r % 2) = 1 := by
      have hlt : r % 2 < 2 := Nat.mod_lt r (by decide)
      interval_cases (r % 2) <;> simp
    rw [h1choose, one_mul] at hluc
    have hdiv_odd : Odd ((2 ^ e - 1).choose (r / 2)) := ih (r / 2) (by omega)
    rw [Nat.odd_iff] at hdiv_odd ⊢
    rw [Nat.ModEq] at hluc
    rw [hluc, hdiv_odd]

private lemma prod_range_mul_add {M : Type*} [CommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∏ m ∈ Finset.range (a * b), f m =
      ∏ i ∈ Finset.range a, ∏ r ∈ Finset.range b, f (i * b + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]

private lemma norm_eq_geo_mul_subNorm [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 2 ≤ d)
    (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    {a b : E} (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) :
    geoSigmaProd σ a (d - 1) * (geoSigmaProd σ b (d - 1))⁻¹ *
      (σ ^ (d - 1)) (subNorm σ d (d - 1) a) =
      algebraMap F E (Algebra.norm F a) := by
  rw [hσ.norm_eq_prod_range, hn, mul_comm d (d - 1), Finset.prod_range_add, prod_range_mul_add]
  have hrange_d : Finset.range d = Finset.range ((d - 1) + 1) := by congr 1; omega
  have hrow : ∀ i : ℕ,
      ∏ r ∈ Finset.range d, (σ ^ (i * d + r)) a =
        (∏ r ∈ Finset.range (d - 1), (σ ^ (i * d + r)) a) * (σ ^ (i * d + (d - 1))) a := by
    intro i
    rw [hrange_d, Finset.prod_range_succ]
  rw [Finset.prod_congr rfl fun i _ => hrow i, Finset.prod_mul_distrib]
  have hmerge :
      (∏ i ∈ Finset.range (d - 1), ∏ r ∈ Finset.range (d - 1), (σ ^ (i * d + r)) a) *
        (∏ r ∈ Finset.range (d - 1), (σ ^ ((d - 1) * d + r)) a) =
      ∏ i ∈ Finset.range d, ∏ r ∈ Finset.range (d - 1), (σ ^ (i * d + r)) a := by
    rw [hrange_d, Finset.prod_range_succ]
  have hgeo_b :
      (geoSigmaProd σ b (d - 1))⁻¹ =
        ∏ i ∈ Finset.Icc 1 (d - 1), ∏ r ∈ Finset.range (d - 1), (σ ^ (i * d + r)) a := by
    rw [geoSigmaProd_def, ← Finset.prod_inv_distrib]
    have hterm :
        ∏ r ∈ Finset.range (d - 1), ((σ ^ r) b)⁻¹ =
          ∏ r ∈ Finset.range (d - 1), ∏ i ∈ Finset.Icc 1 (d - 1), (σ ^ (i * d + r)) a := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [sigma_pow_b_eq_inv_prod σ d hb r, inv_inv]
    rw [hterm, Finset.prod_comm]
  have hsplit_i :
      ∏ i ∈ Finset.range d, ∏ r ∈ Finset.range (d - 1), (σ ^ (i * d + r)) a =
        geoSigmaProd σ a (d - 1) *
          ∏ i ∈ Finset.Icc 1 (d - 1), ∏ r ∈ Finset.range (d - 1), (σ ^ (i * d + r)) a := by
    rw [hrange_d, Finset.prod_range_succ', mul_comm]
    congr 1
    · rw [geoSigmaProd_def]
      refine Finset.prod_congr rfl fun r _ => by simp
    · refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
  rw [hgeo_b, map_subNorm, ← hsplit_i, ← hmerge]
  ring

private lemma finrank_ker_sigmaTrinomial_eq_two_of_newFamily [Finite F] [Finite E]
    {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    (hn : Module.finrank F E = 3) (heven : ringChar F = 2)
    {a b : E} (hnorm : Algebra.norm F a = 1)
    (hb : b = ((σ ^ 2) (subNorm σ 2 1 a))⁻¹) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ 2 a b)) = 2 := by
  have hcharF : CharP F 2 := by rw [← heven]; exact ringChar.charP F
  have hcharE : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  have htwo : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have ha_norm : a * σ a * (σ ^ 2) a = 1 := by
    have h := hσ.norm_eq_prod_range a
    rw [hnorm, map_one, hn, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, AlgEquiv.one_apply,
      pow_one] at h
    exact h.symm
  have hb_eq : b = a * σ a := by
    rw [hb, subNorm_one]
    exact (eq_inv_of_mul_eq_one_left ha_norm).symm
  have hσ3 : ∀ x : E, (σ ^ 3) x = x := fun x => by
    rw [← hn, hσ.pow_finrank_eq_one, AlgEquiv.one_apply]
  have hσb : σ b = σ a * (σ ^ 2) a := by
    rw [hb_eq, map_mul, show σ (σ a) = (σ ^ 2) a by rw [sq, AlgEquiv.mul_apply]]
  have hσ2b : (σ ^ 2) b = (σ ^ 2) a * a := by
    rw [hb_eq, map_mul,
      show (σ ^ 2) (σ a) = (σ ^ 3) a by
        rw [← AlgEquiv.mul_apply, ← pow_succ],
      hσ3]
  let c : Fin 2 → E := fun i => if i.1 = 0 then a else b
  have htri : sigmaTrinomial σ 2 a b = sigmaPolyEval σ 2 (Fin.snoc c (-1)) := by
    rw [sigmaTrinomial_eq_sigmaPolyEval σ (le_refl 2) a b]
    congr 1; funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; simp
    · rw [Fin.snoc_castSucc]
      fin_cases j <;> simp [c]
  rw [htri, finrank_ker_eq_iff_companionProd_eq_one hσ c, hn]
  have hA3 : companionProd σ (sigmaCompanion 2 c) 3 =
      sigmaCompanion 2 c * (sigmaCompanion 2 c).map σ *
        (sigmaCompanion 2 c).map (σ ^ 2 : E ≃ₐ[F] E) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, companionProd_succ, companionProd_succ, companionProd_one,
      pow_one]
  rw [hA3]
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, sigmaCompanion_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [c, Fin.isValue, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, map_zero, map_one, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · rw [hσb]
    linear_combination ha_norm
  · rw [hσb, hσ2b]
    linear_combination (a * (σ ^ 2) a) * ha_norm + (a * (σ ^ 2) a) * htwo
  · rw [hσb, hb_eq]
    linear_combination (σ a) * ha_norm + (σ a) * htwo
  · rw [hσb, hσ2b, hb_eq]
    linear_combination (1 + a * σ a * (σ ^ 2) a) * ha_norm + (a * σ a * (σ ^ 2) a) * htwo

/-- For a finite field of even cardinality, `ringChar F = 2`. -/
theorem ringChar_eq_two_of_even_natCard [Finite F] (heven : Even (Nat.card F)) :
    ringChar F = 2 := by
  have := Fintype.ofFinite F
  obtain ⟨p, hp_char, n, hp_prime, hcard⟩ := FiniteField.card' (K := F)
  have h2dvd : 2 ∣ p ^ (n : ℕ) := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact even_iff_two_dvd.mp heven
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p).symm
  rw [hp2] at hp_char
  exact ringChar.eq F 2

/-- Main theorem for the new family of $\sigma$-linearized trinomials with maximum kernel:
if $F$ has characteristic $2$, $d = 2^e$ ($e \ge 1$), $[E : F] = d(d - 1) + (d - 1) = d^2 - 1$,
$\mathrm{N}_{E/F}(a) = 1$, and $b = ((\sigma^d)(\mathrm{subNorm}\,\sigma\,d\,(d-1)\,a))^{-1}$,
then $\dim_F(\ker(a x + b x^\sigma - x^{\sigma^d})) = d$. -/
theorem finrank_ker_sigmaTrinomial_eq_of_newFamily [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : ∃ e : ℕ, 1 ≤ e ∧ d = 2 ^ e)
    (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    (heven : ringChar F = 2) {a b : E}
    (hnorm : Algebra.norm F a = 1)
    (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d := by
  obtain ⟨e, he1, rfl⟩ := hd
  by_cases he : e = 1
  · subst he
    simp only [pow_one, Nat.reduceSub, Nat.mul_one, Nat.reduceAdd] at hn hb ⊢
    exact finrank_ker_sigmaTrinomial_eq_two_of_newFamily hσ hn heven hnorm hb
  · have hd4 : 4 ≤ 2 ^ e := by
      have h2 : 2 ≤ e := by omega
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) h2
    have hcharF : CharP F 2 := by rw [← heven]; exact ringChar.charP F
    have hcharE : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
    have htwo : (2 : E) = 0 := CharP.cast_eq_zero E 2
    have hneg1 : (-1 : E) = 1 := by
      have : (-1 : E) + 2 = 1 := by ring
      rwa [htwo, add_zero] at this
    have ha : a ≠ 0 := by
      intro h0
      have hnorm0 : Algebra.norm F (0 : E) = 0 := Algebra.norm_zero
      rw [h0, hnorm0] at hnorm
      exact zero_ne_one hnorm
    rw [finrank_ker_sigmaTrinomial_eq_iff_trinomialC hσ (by omega) (by omega) (le_refl _) hn a b]
    refine ⟨ha, fun t => ?_⟩
    by_cases ht0 : t.1 = 0
    · simp only [ht0, ↓reduceIte, hneg1, one_pow, one_mul]
      rw [trinomialC_d_sub_one_zero σ (by omega) (2 ^ e - 1) a b]
      have hprod := norm_eq_geo_mul_subNorm hσ (by omega) hn hb
      rw [hnorm, map_one] at hprod
      have hga : geoSigmaProd σ a (2 ^ e - 1) ≠ 0 := geoSigmaProd_ne_zero σ ha _
      have hb_ne : b ≠ 0 := by
        rw [hb]
        exact inv_ne_zero ((map_ne_zero (σ ^ 2 ^ e)).mpr (subNorm_ne_zero σ _ _ ha))
      have hgb : geoSigmaProd σ b (2 ^ e - 1) ≠ 0 := geoSigmaProd_ne_zero σ hb_ne _
      calc (σ ^ (2 ^ e - 1)) (subNorm σ (2 ^ e) (2 ^ e - 1) a)
          = (geoSigmaProd σ a (2 ^ e - 1))⁻¹ * geoSigmaProd σ b (2 ^ e - 1) *
              (geoSigmaProd σ a (2 ^ e - 1) * (geoSigmaProd σ b (2 ^ e - 1))⁻¹ *
                (σ ^ (2 ^ e - 1)) (subNorm σ (2 ^ e) (2 ^ e - 1) a)) := by
            have h1 : (geoSigmaProd σ a (2 ^ e - 1))⁻¹ * geoSigmaProd σ a (2 ^ e - 1) = 1 :=
              inv_mul_cancel₀ hga
            have h2 : geoSigmaProd σ b (2 ^ e - 1) * (geoSigmaProd σ b (2 ^ e - 1))⁻¹ = 1 :=
              mul_inv_cancel₀ hgb
            calc (σ ^ (2 ^ e - 1)) (subNorm σ (2 ^ e) (2 ^ e - 1) a)
                = 1 * 1 * (σ ^ (2 ^ e - 1)) (subNorm σ (2 ^ e) (2 ^ e - 1) a) := by ring
              _ = ((geoSigmaProd σ a (2 ^ e - 1))⁻¹ * geoSigmaProd σ a (2 ^ e - 1)) *
                    (geoSigmaProd σ b (2 ^ e - 1) * (geoSigmaProd σ b (2 ^ e - 1))⁻¹) *
                    (σ ^ (2 ^ e - 1)) (subNorm σ (2 ^ e) (2 ^ e - 1) a) := by rw [h1, h2]
              _ = _ := by ring
        _ = (geoSigmaProd σ a (2 ^ e - 1))⁻¹ * geoSigmaProd σ b (2 ^ e - 1) := by
            rw [hprod, mul_one]
    · have hge : 2 ^ e - (2 ^ e - 1) ≤ t.1 := by omega
      simp only [ht0, hge, ↓reduceIte, hneg1, one_pow, one_mul]
      rw [show t.1 - (2 ^ e - (2 ^ e - 1)) = t.1 - 1 by omega,
        show t.1 - 1 + 1 = t.1 by omega,
        trinomialC_newFamily_eq_geoSigmaProd hσ (by omega) hn ha hb (by omega) (by omega)]
      have hodd : Odd ((2 ^ e - 1).choose t.1) := odd_choose_two_pow_sub_one e t.1 (by omega)
      obtain ⟨m, hm⟩ := hodd
      have hcast : (((2 ^ e - 1).choose t.1 : ℕ) : E) = 1 := by
        rw [hm]; push_cast; rw [htwo, zero_mul, zero_add]
      rw [hcast, one_mul]

/-- Convenience form of `finrank_ker_sigmaTrinomial_eq_of_newFamily` stated with
`Even (Nat.card F)`. -/
theorem finrank_ker_sigmaTrinomial_eq_of_newFamily_of_even_card [Finite F] [Finite E]
    {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : ∃ e : ℕ, 1 ≤ e ∧ d = 2 ^ e)
    (hn : Module.finrank F E = d * (d - 1) + (d - 1))
    (heven : Even (Nat.card F)) {a b : E}
    (hnorm : Algebra.norm F a = 1)
    (hb : b = ((σ ^ d) (subNorm σ d (d - 1) a))⁻¹) :
    Module.finrank F (LinearMap.ker (sigmaTrinomial σ d a b)) = d :=
  finrank_ker_sigmaTrinomial_eq_of_newFamily hσ hd hn
    (ringChar_eq_two_of_even_natCard heven) hnorm hb

end MainFamilyTheorem

end Papers.arxiv_2012_14861
