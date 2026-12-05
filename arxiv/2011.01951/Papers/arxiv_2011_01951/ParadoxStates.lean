module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Krumm, Philipp A. Hoehn, Markus P.
   Mueller, "Quantum reference frame transformations as symmetries and the paradox of the third
   particle", Quantum 5, 530 (2021) (accepted 2021-06-18; arXiv:2011.01951, updated 2021-08-21),
   https://arxiv.org/abs/2011.01951, DOI: https://doi.org/10.22331/q-2021-08-27-530. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2011_01951.AlignableCharacterization
public import Papers.arxiv_2011_01951.AlgProjection

/-!
# Cyclic QRF Example and Paradox States of the Third Particle

Formalizes the introductory two-particle $\mathbb{Z}_n$ QRF example (`qrf.tex:349-360`) and the
two- and three-particle paradox states (`eqOriginal`, `eqOriginal2`, `eqProjection1`,
`eqThreePInnocuous`, `eqThreeParticleState`, `qrf.tex:866-898`), including:

1. A genuine counterexample (`n = 3, a = 1, b = 2, \theta = 0`) to `eqOriginal2` and `eqProjection1`
   when only $a \neq 0$ (and $2a \neq 0$) is assumed without $2(a + b) \neq 0$.
2. Sharp alignment, symmetry-equivalence, and twirling formulas under $2(a + b) \neq 0$ (for the
   two-particle state) and $2(a + b) \neq 0 \lor 2a \neq 0$ (for the three-particle state).
3. The standard partial-trace discrepancy showing that $\mathrm{Tr}_3(|\Psi\rangle\langle\Psi|)$
   retains the phase $\theta$ while $\mathrm{Tr}_3(|\Psi'\rangle\langle\Psi'|)$ erases $\theta$
   when $2a \neq 0$.

## Main declarations

* `Papers.arxiv_2011_01951.zmodIntroKet`: introductory two-particle $\mathbb{Z}_n$ example.
* `Papers.arxiv_2011_01951.paradoxPsi2`, `Papers.arxiv_2011_01951.paradoxPsi2Aligned`,
  `Papers.arxiv_2011_01951.paradoxPsi3`, `Papers.arxiv_2011_01951.paradoxPsi3Aligned`:
  two- and three-particle paradox states.
* `Papers.arxiv_2011_01951.paradoxPsi2_counterexample`: counterexample to `eqOriginal2` and
  `eqProjection1` at $n = 3, a = 1, b = 2, \theta = 0$.
* `Papers.arxiv_2011_01951.pureSymEquiv_paradoxPsi2_paradoxPsi2Aligned`,
  `Papers.arxiv_2011_01951.invTwirlSym_ketBra_paradoxPsi2`,
  `Papers.arxiv_2011_01951.pureSymEquiv_paradoxPsi3_paradoxPsi3Aligned`: sharp repairs.
* `Papers.arxiv_2011_01951.partialTraceLast_ketBra_paradoxPsi3`,
  `Papers.arxiv_2011_01951.partialTraceLast_ketBra_paradoxPsi3Aligned`,
  `Papers.arxiv_2011_01951.partialTraceLast_ketBra_paradoxPsi3_ne_aligned`: standard partial
  trace discrepancy.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex:349-360, 866-898`): introductory
  $\mathbb{Z}_n$ QRF example,
  `eqOriginal`, `eqOriginal2`, `eqProjection1`, `eqThreePInnocuous`, `eqThreeParticleState`.

## Formalization notes

* Under only the standing hypothesis $a \neq 0$ of Footnote 8 (`qrf.tex:869`), Eqs.
  `eqOriginal2` and `eqProjection1` fail when $2(a + b) \equiv 0 \pmod n$ (`n = 3, a = 1, b = 2,
  \theta = 0`); sharp validity requires $2(a + b) \neq 0$ in $\mathbb{Z}_n$.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### Private helpers -/

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> assumption⟩

private lemma inv_sqrt2_norm_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hr : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [hr, ← mul_inv]
  congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private lemma norm_exp_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma norm_inv_sqrt2_smul_add_phase {G : Type*} [Fintype G] {N : ℕ} {x y : Fin N → G}
    (hxy : x ≠ y) (θ : ℝ) :
    ‖((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet x + Complex.exp ((θ : ℂ) * Complex.I) • configKet y)‖ = 1 := by
  let u := configKet x
  let v := Complex.exp ((θ : ℂ) * Complex.I) • configKet y
  have huv : ⟪u, v⟫_ℂ = 0 := by
    simp [u, v, inner_smul_right, inner_configKet_of_ne hxy]
  have hsq : ‖u + v‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv, norm_configKet,
      norm_smul, norm_exp_mul_I, norm_configKet]
    norm_num
  have hnorm : ‖u + v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

private lemma ketBra_unit_pair {ι : Type*} (s e : ℂ) (u v : EuclideanSpace ℂ ι) :
    ketBra (s • (u + e • v)) (s • (u + e • v)) =
      (s * star s) • (ketBra u u + star e • ketBra u v + e • ketBra v u +
        (e * star e) • ketBra v v) := by
  simp only [ketBra_smul_left, ketBra_smul_right, ketBra_add_left, ketBra_add_right,
    smul_smul, smul_add, star_mul']
  have h1 : star s * s = s * star s := mul_comm _ _
  have h2 : star s * (s * e) = (s * star s) * e := by ring
  have h3 : star s * star e * s = (s * star s) * star e := by ring
  have h4 : star s * star e * (s * e) = (s * star s) * (e * star e) := by ring
  rw [h1, h2, h3, h4]
  abel

private lemma configOfRel_fin2 (n : ℕ) (g h : ZMod n) :
    configOfRel (N := 2) (Multiplicative.ofAdd g) (fun _ : Fin 1 ↦ Multiplicative.ofAdd h) =
      ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h + g)] := by
  refine funext fun i ↦ ?_
  rcases fin2_cases i with rfl | rfl
  · simp
  · rw [show (1 : Fin 2) = ⟨(0 : Fin 1).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ, ← ofAdd_add]
    rfl

private lemma configOfRel_fin3 (n : ℕ) (g h₁ h₂ : ZMod n) :
    configOfRel (N := 3) (Multiplicative.ofAdd g)
        ![Multiplicative.ofAdd h₁, Multiplicative.ofAdd h₂] =
      ![Multiplicative.ofAdd g, Multiplicative.ofAdd (h₁ + g), Multiplicative.ofAdd (h₂ + g)] := by
  refine funext fun i ↦ ?_
  rcases fin3_cases i with rfl | rfl | rfl
  · simp
  · rw [show (1 : Fin 3) = ⟨(0 : Fin 2).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ]
    simp [← ofAdd_add]
  · rw [show (2 : Fin 3) = ⟨(1 : Fin 2).val + 1, by omega⟩ from rfl, configOfRel_apply,
      relCoord_succ]
    simp [← ofAdd_add]

private lemma alignKet_add {G : Type*} [One G] [Fintype G] {N : ℕ} (i : Fin N)
    (φ₁ φ₂ : SystemSpace G (N - 1)) :
    alignKet i (φ₁ + φ₂) = alignKet i φ₁ + alignKet i φ₂ := by
  simp only [alignKet_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

private lemma alignKet_smul {G : Type*} [One G] [Fintype G] {N : ℕ} (i : Fin N)
    (c : ℂ) (φ : SystemSpace G (N - 1)) :
    alignKet i (c • φ) = c • alignKet i φ := by
  simp only [alignKet_def, PiLp.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

private lemma neg_eq_self_iff_two_mul {n : ℕ} (x : ZMod n) : -x = x ↔ 2 * x = 0 :=
  ⟨fun h ↦ by calc 2 * x = x + x := two_mul x
    _ = -x + x := by nth_rw 1 [← h]
    _ = 0 := neg_add_cancel x,
   fun h ↦ neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using h)⟩

private lemma paradoxPair2_ne_iff (n : ℕ) (a b : ZMod n) :
    (![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] : Fin 2 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)] ↔ 2 * a ≠ 0 ∨ 2 * b ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.apply_eq_iff_eq, not_and]
  rw [neg_eq_self_iff_two_mul a, eq_comm (a := b), neg_eq_self_iff_two_mul b]; tauto

private lemma paradoxRel2_ne_iff (n : ℕ) (a b : ZMod n) :
    (fun _ : Fin 1 ↦ Multiplicative.ofAdd (a + b)) ≠
      (fun _ : Fin 1 ↦ Multiplicative.ofAdd (-(a + b))) ↔ 2 * (a + b) ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_one]
  simp only [Equiv.apply_eq_iff_eq]
  rw [eq_comm, neg_eq_self_iff_two_mul (a + b)]

private lemma paradoxRel3_ne_iff (n : ℕ) (a b c : ZMod n) :
    (![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)] :
        Fin 2 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)] ↔
      2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0 := by
  rw [ne_eq, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.apply_eq_iff_eq, not_and]
  have h1 : (a + b = -(a + b)) ↔ 2 * (a + b) = 0 := by
    rw [eq_comm, neg_eq_self_iff_two_mul]
  have h2 : (a + c = -a + c) ↔ 2 * a = 0 := by
    rw [← neg_eq_self_iff_two_mul a, eq_comm]; exact add_left_inj c
  rw [h1, h2]; tauto

private lemma norm_eq_of_pureSymEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} {ψ ψ' : SystemSpace G N} (hpe : PureSymEquiv ψ ψ') :
    ‖ψ'‖ = ‖ψ‖ := by
  rcases (pureSymEquiv_def ψ ψ').mp hpe with ⟨U, hU, rfl⟩
  rcases (isPhaseSymmetry_def U).mp hU with ⟨V, hV, θ, rfl⟩
  have hVV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp ((isGSystemSymmetry_def V).mp hV).1
  rw [map_smul, LinearMap.smul_apply, norm_smul, norm_exp_mul_I, one_mul,
    norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hin : ⟪Matrix.toEuclideanLin V ψ, Matrix.toEuclideanLin V ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    nth_rw 1 [← Matrix.conjTranspose_conjTranspose V]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      ← toEuclideanLin_mul_apply, hVV, toEuclideanLin_one]
  rw [hin]

private lemma partialTraceLast_ketBra_configKet_fin3 (G : Type*) [Fintype G] [DecidableEq G]
    (a₀ a₁ a₂ b₀ b₁ b₂ : G) :
    partialTraceLast G 2 1 (ketBra (configKet ![a₀, a₁, a₂]) (configKet ![b₀, b₁, b₂])) =
      if a₂ = b₂ then ketBra (configKet ![a₀, a₁]) (configKet ![b₀, b₁]) else 0 := by
  let p (w : Fin 2 → G) (m : Fin 1 → G) : Fin 3 → G := ![w 0, w 1, m 0]
  have hp : ∀ (w : Fin 2 → G) (m : Fin 1 → G),
      (splitConfigEquiv G 2 1).symm (w, m) = p w m := fun w m ↦ by
    refine funext fun i ↦ ?_
    rcases fin3_cases i with rfl | rfl | rfl <;>
      · rw [splitConfigEquiv_symm_apply]; simp [p]
  have hpeq : ∀ (x₀ x₁ x₂ : G) (w : Fin 2 → G) (m : Fin 1 → G),
      p w m = ![x₀, x₁, x₂] ↔ w = ![x₀, x₁] ∧ m = fun _ ↦ x₂ := fun x₀ x₁ x₂ w m ↦ by
    rw [funext_iff, forall_fin_three, funext_iff, Fin.forall_fin_two, funext_iff,
      Fin.forall_fin_one]
    simp [p, and_assoc]
  ext x y
  rw [partialTraceLast_entry]
  simp only [hp, ketBra_apply, configKet_apply, hpeq]
  by_cases ha : a₂ = b₂
  · subst ha; simp only [↓reduceIte]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ a₂)]
    · rw [ketBra_apply, configKet_apply, configKet_apply]
      simp
    · intro m _ hm; simp [hm]
    · simp
  · simp only [ha, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmb : m = fun _ ↦ b₂
    · have hma : m ≠ fun _ ↦ a₂ := fun hc ↦ ha (congrFun (hmb.symm.trans hc) 0).symm
      simp [hma]
    · simp [hmb]

/-! ### Introductory $\mathbb{Z}_n$ QRF example (`qrf.tex:349-360`) -/

/-- Introductory two-particle $\mathbb{Z}_n$ state
$|\psi\rangle_{AB} = |0\rangle_A \otimes \frac{1}{\sqrt{2}}(|1\rangle + |2\rangle)_B$
(`qrf.tex:350`). -/
noncomputable def zmodIntroKet (n : ℕ) : SystemSpace (Multiplicative (ZMod n)) 2 :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1] +
      configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 2])

/-- Defining equality of `zmodIntroKet`. -/
theorem zmodIntroKet_def (n : ℕ) :
    zmodIntroKet n =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1] +
          configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 2]) := by rfl

/-- `zmodIntroKet` is normalized for $n \ge 2$. -/
theorem norm_zmodIntroKet {n : ℕ} [NeZero n] (hn : 2 ≤ n) : ‖zmodIntroKet n‖ = 1 := by
  have hne : (![Multiplicative.ofAdd (0 : ZMod n), Multiplicative.ofAdd 1]) ≠
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 2] := by
    intro hc
    have h1 : (1 : ZMod n) = 2 := Multiplicative.ofAdd.injective (congrFun hc 1)
    have hz : ((1 : ℕ) : ZMod n) = 0 := by
      have : (2 : ZMod n) - 1 = 1 := by ring
      rw [← h1, sub_self] at this
      exact_mod_cast this.symm
    have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp hz)
    omega
  simpa [zmodIntroKet_def] using norm_inv_sqrt2_smul_add_phase hne 0

/-- `zmodIntroKet` is particle-$0$-aligned and transforms under global translation $U_1^{\otimes 2}$
and the QRF switch $V_{A \to B}$ (`qrf.tex:350-360`). -/
theorem zmodIntroKet_trans_and_qrf {n : ℕ} [NeZero n] :
    zmodIntroKet n = alignKet (0 : Fin 2) (((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ZMod n)) +
        configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd 2))) ∧
    Matrix.toEuclideanLin
        (globalTransMat (Multiplicative (ZMod n)) 2 (Multiplicative.ofAdd 1))
        (zmodIntroKet n) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (configKet ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 2] +
          configKet ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 3]) ∧
    Matrix.toEuclideanLin (qrfSymmetry (G := Multiplicative (ZMod n)) 0 1) (zmodIntroKet n) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (configKet ![Multiplicative.ofAdd (-1), Multiplicative.ofAdd 0] +
          configKet ![Multiplicative.ofAdd (-2), Multiplicative.ofAdd 0]) ∧
    (2 ≤ n → (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) ∧
      (-2 : ZMod n) = ((n - 2 : ℕ) : ZMod n)) := by
  have hc1 : insertConfig (0 : Fin 2) (1 : Multiplicative (ZMod n))
      (fun _ ↦ Multiplicative.ofAdd 1) = ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1] := by
    refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl <;> simp [insertConfig_apply]
  have hc2 : insertConfig (0 : Fin 2) (1 : Multiplicative (ZMod n))
      (fun _ ↦ Multiplicative.ofAdd 2) = ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 2] := by
    refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl <;> simp [insertConfig_apply]
  have hal : zmodIntroKet n = alignKet (0 : Fin 2) (((Real.sqrt 2 : ℂ)⁻¹) •
      (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ZMod n)) +
        configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd 2))) := by
    rw [alignKet_smul, alignKet_add, alignKet_configKet, alignKet_configKet, hc1, hc2,
      zmodIntroKet_def]
  refine ⟨hal, ?_, ?_, fun hn ↦ ⟨?_, ?_⟩⟩
  · rw [zmodIntroKet_def, map_smul, map_add, toEuclideanLin_globalTransMat_configKet,
      toEuclideanLin_globalTransMat_configKet]
    congr 1; refine congrArg₂ (· + ·) ?_ ?_
    · congr 1; refine funext fun i ↦ ?_
      rcases fin2_cases i with rfl | rfl <;>
        simp [← ofAdd_add, show (1 : ZMod n) + 1 = 2 by norm_num]
    · congr 1; refine funext fun i ↦ ?_
      rcases fin2_cases i with rfl | rfl <;>
        simp [← ofAdd_add, show (1 : ZMod n) + 2 = 3 by norm_num]
  · have hcf (k : ZMod n) :
        ![Multiplicative.ofAdd (0 : ZMod n), Multiplicative.ofAdd k] =
          configOfRel (N := 2) (Multiplicative.ofAdd 0)
            (fun _ : Fin 1 ↦ Multiplicative.ofAdd k) := by
      rw [configOfRel_fin2, add_zero]
    rw [zmodIntroKet_def, map_smul, map_add, hcf 1, hcf 2, qrfSymmetry_def,
      toEuclideanLin_condTransMat_configOfRel, toEuclideanLin_condTransMat_configOfRel]
    have hq (k : ZMod n) :
        configOfRel (N := 2) (qrfShift (0 : Fin 2) 1 (fun _ : Fin 1 ↦ Multiplicative.ofAdd k) *
            Multiplicative.ofAdd 0) (fun _ : Fin 1 ↦ Multiplicative.ofAdd k) =
          ![Multiplicative.ofAdd (-k), Multiplicative.ofAdd 0] := by
      have h1 : qrfShift (0 : Fin 2) 1 (fun _ : Fin 1 ↦ Multiplicative.ofAdd k) =
          Multiplicative.ofAdd (-k) := by
        rw [qrfShift_def, relCoord_zero, mul_one,
          show (1 : Fin 2) = ⟨(0 : Fin 1).val + 1, by omega⟩ from rfl, relCoord_succ, ← ofAdd_neg]
      rw [h1, ← ofAdd_add, add_zero, configOfRel_fin2, add_neg_cancel]
    rw [hq 1, hq 2]
  · rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; norm_num
  · rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; norm_num

/-! ### Paradox two- and three-particle states (`qrf.tex:866-898`) -/

/-- Two-particle paradox state
$|\psi\rangle = \frac{1}{\sqrt{2}}(|-a\rangle_1 |b\rangle_2 + e^{i\theta}|a\rangle_1 |-b\rangle_2)$
(`eqOriginal`, `qrf.tex:866`). -/
noncomputable def paradoxPsi2 (n : ℕ) (a b : ZMod n) (θ : ℝ) :
    SystemSpace (Multiplicative (ZMod n)) 2 :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (configKet ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] +
      Complex.exp ((θ : ℂ) * Complex.I) •
        configKet ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)])

/-- Defining equality of `paradoxPsi2`. -/
theorem paradoxPsi2_def (n : ℕ) (a b : ZMod n) (θ : ℝ) :
    paradoxPsi2 n a b θ =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (configKet ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] +
          Complex.exp ((θ : ℂ) * Complex.I) •
            configKet ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)]) := by rfl

/-- Particle-$1$-aligned form of the two-particle paradox state (`eqOriginal2`, `qrf.tex:871`). -/
noncomputable def paradoxPsi2Aligned (n : ℕ) (a b : ZMod n) (θ : ℝ) :
    SystemSpace (Multiplicative (ZMod n)) 2 :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)] +
      Complex.exp ((θ : ℂ) * Complex.I) •
        configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))])

/-- Defining equality of `paradoxPsi2Aligned`. -/
theorem paradoxPsi2Aligned_def (n : ℕ) (a b : ZMod n) (θ : ℝ) :
    paradoxPsi2Aligned n a b θ =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)] +
          Complex.exp ((θ : ℂ) * Complex.I) •
            configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))]) := by rfl

/-- Three-particle paradox state
$|\Psi\rangle = \frac{1}{\sqrt{2}}(|-a\rangle_1 |b\rangle_2 +
e^{i\theta}|a\rangle_1 |-b\rangle_2)|c\rangle_3$ (`eqThreePInnocuous`, `qrf.tex:887`). -/
noncomputable def paradoxPsi3 (n : ℕ) (a b c : ZMod n) (θ : ℝ) :
    SystemSpace (Multiplicative (ZMod n)) 3 :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (configKet ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b, Multiplicative.ofAdd c] +
      Complex.exp ((θ : ℂ) * Complex.I) •
        configKet ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b), Multiplicative.ofAdd c])

/-- Defining equality of `paradoxPsi3`. -/
theorem paradoxPsi3_def (n : ℕ) (a b c : ZMod n) (θ : ℝ) :
    paradoxPsi3 n a b c θ =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (configKet ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b, Multiplicative.ofAdd c] +
          Complex.exp ((θ : ℂ) * Complex.I) •
            configKet
              ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b), Multiplicative.ofAdd c]) := by
  rfl

/-- Particle-$1$-aligned form of the three-particle paradox state (`eqThreeParticleState`,
`qrf.tex:893`). -/
noncomputable def paradoxPsi3Aligned (n : ℕ) (a b c : ZMod n) (θ : ℝ) :
    SystemSpace (Multiplicative (ZMod n)) 3 :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b),
        Multiplicative.ofAdd (a + c)] +
      Complex.exp ((θ : ℂ) * Complex.I) •
        configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b)),
          Multiplicative.ofAdd (-a + c)])

/-- Defining equality of `paradoxPsi3Aligned`. -/
theorem paradoxPsi3Aligned_def (n : ℕ) (a b c : ZMod n) (θ : ℝ) :
    paradoxPsi3Aligned n a b c θ =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b),
            Multiplicative.ofAdd (a + c)] +
          Complex.exp ((θ : ℂ) * Complex.I) •
            configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b)),
              Multiplicative.ofAdd (-a + c)]) := by rfl

/-- Normalization of `paradoxPsi2` whenever $2a \neq 0$ or $2b \neq 0$. -/
theorem norm_paradoxPsi2 {n : ℕ} [NeZero n] {a b : ZMod n} (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0)
    (θ : ℝ) :
    ‖paradoxPsi2 n a b θ‖ = 1 :=
  norm_inv_sqrt2_smul_add_phase ((paradoxPair2_ne_iff n a b).mpr hab) θ

/-- Normalization of `paradoxPsi3` whenever $2a \neq 0$ or $2b \neq 0$. -/
theorem norm_paradoxPsi3 {n : ℕ} [NeZero n] {a b : ZMod n} (hab : 2 * a ≠ 0 ∨ 2 * b ≠ 0)
    (c : ZMod n) (θ : ℝ) :
    ‖paradoxPsi3 n a b c θ‖ = 1 := by
  have hne : (![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b, Multiplicative.ofAdd c] :
      Fin 3 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b), Multiplicative.ofAdd c] := by
    intro hc; apply (paradoxPair2_ne_iff n a b).mpr hab
    refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl
    · exact congrFun hc 0
    · exact congrFun hc 1
  exact norm_inv_sqrt2_smul_add_phase hne θ

/-! ### Counterexample for Equations (54) and (55) (`qrf.tex:869-882`) -/

/-- Counterexample (`n = 3, a = 1, b = 2, \theta = 0`) showing that under only $a \neq 0$ (and even
$2a \neq 0$), `paradoxPsi2` is unit-norm yet fails `eqOriginal2` (`IsAlignable` and `PureSymEquiv`
to `paradoxPsi2Aligned`, which has norm $\sqrt{2}$) and fails `eqProjection1` (whose RHS has trace
$4/3 \neq 1$). -/
theorem paradoxPsi2_counterexample :
    let a : ZMod 3 := 1
    let b : ZMod 3 := 2
    let ψ := paradoxPsi2 3 a b 0
    let ψ' := paradoxPsi2Aligned 3 a b 0
    let h : Fin 1 → Multiplicative (ZMod 3) := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin 1 → Multiplicative (ZMod 3) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    let eqProjRHS : SystemMat (Multiplicative (ZMod 3)) 2 :=
      ((2 * 3 : ℂ)⁻¹) • ketBra (charState h 1) (charState h 1) +
      ((2 * 3 : ℂ)⁻¹) • ketBra (charState h 1) (charState j 1) +
      ((2 * 3 : ℂ)⁻¹) • ketBra (charState j 1) (charState h 1) +
      ((2 * 3 : ℂ)⁻¹) • ketBra (charState j 1) (charState j 1) +
      ((2 * 3 : ℂ)⁻¹) • nonTrivSectorProj h +
      ((2 * 3 : ℂ)⁻¹) • nonTrivSectorProj j
    a ≠ 0 ∧ 2 * a ≠ 0 ∧ ‖ψ‖ = 1 ∧ ‖ψ'‖ = Real.sqrt 2 ∧
    ¬ IsAlignable ψ ∧ ¬ PureSymEquiv ψ ψ' ∧
    (invTwirlSym (Multiplicative (ZMod 3)) 2 (ketBra ψ ψ)).trace = 1 ∧
    eqProjRHS.trace = (4 / 3 : ℂ) ∧
    invTwirlSym (Multiplicative (ZMod 3)) 2 (ketBra ψ ψ) ≠ eqProjRHS := by
  intro a b ψ ψ' h j eqProjRHS
  have ha0 : a ≠ 0 := by decide
  have h2a : 2 * a ≠ 0 := by decide
  have hnorm : ‖ψ‖ = 1 := norm_paradoxPsi2 (Or.inl h2a) 0
  have hnorm' : ‖ψ'‖ = Real.sqrt 2 := by
    let k0 := configKet ![Multiplicative.ofAdd (0 : ZMod 3), Multiplicative.ofAdd 0]
    have heq : ψ' = ((Real.sqrt 2 : ℂ)) • k0 := by
      have hab : a + b = 0 := by decide
      have h2 : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
        have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
        field_simp [show (Real.sqrt 2 : ℂ) ≠ 0 by
          norm_cast; exact Real.sqrt_ne_zero'.mpr (by norm_num)]
        exact hsq.symm
      rw [show ψ' = paradoxPsi2Aligned 3 a b 0 from rfl, paradoxPsi2Aligned_def, hab, neg_zero]
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      change ((Real.sqrt 2 : ℂ)⁻¹) • (k0 + k0) = (Real.sqrt 2 : ℂ) • k0
      rw [← two_smul ℂ k0, smul_smul, mul_comm _ (2 : ℂ), h2]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_configKet,
      mul_one]
  have hnotAl : ¬ IsAlignable ψ := by
    intro hal
    obtain ⟨g, α, hdecomp⟩ := isAlignable_iff_exists_sector_sum.mp hal
    let k₀ : Fin 1 → Multiplicative (ZMod 3) := fun _ ↦ 1
    let x₁ : Fin 2 → Multiplicative (ZMod 3) := ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b]
    let x₂ : Fin 2 → Multiplicative (ZMod 3) := ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)]
    have hx12 : x₁ ≠ x₂ := (paradoxPair2_ne_iff 3 a b).mpr (Or.inl h2a)
    have hsec (x : Fin 2 → Multiplicative (ZMod 3)) (g₀ : Multiplicative (ZMod 3))
        (hx : x = configOfRel g₀ k₀) (hxg : x ≠ configOfRel (g k₀) k₀) :
        ⟪configKet x, ψ⟫_ℂ = 0 := by
      rw [hdecomp, inner_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [inner_smul_right]
      by_cases hk : k = k₀
      · subst hk; rw [inner_configKet_of_ne hxg, mul_zero]
      · have hne : x ≠ configOfRel (g k) k := fun hc ↦
          hk (configOfRel_eq_iff.mp (hx.symm.trans hc)).2.symm
        rw [inner_configKet_of_ne hne, mul_zero]
    have hk0 : k₀ = fun _ : Fin 1 ↦ Multiplicative.ofAdd 0 := rfl
    have hx1_sec : x₁ = configOfRel (N := 2) (Multiplicative.ofAdd (-a)) k₀ := by
      rw [hk0, configOfRel_fin2]
      refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl <;> decide
    have hx2_sec : x₂ = configOfRel (N := 2) (Multiplicative.ofAdd a) k₀ := by
      rw [hk0, configOfRel_fin2]
      refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl <;> decide
    have hnz : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
      apply inv_ne_zero; norm_cast; exact Real.sqrt_ne_zero'.mpr (by norm_num)
    have hc1 : ⟪configKet x₁, ψ⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [show ψ = paradoxPsi2 3 a b 0 from rfl, paradoxPsi2_def, inner_smul_right, inner_add_right,
        inner_smul_right, inner_configKet_self, inner_configKet_of_ne hx12, mul_zero, add_zero,
        mul_one]
    have hc2 : ⟪configKet x₂, ψ⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [show ψ = paradoxPsi2 3 a b 0 from rfl, paradoxPsi2_def, inner_smul_right, inner_add_right,
        inner_smul_right, inner_configKet_self, inner_configKet_of_ne hx12.symm,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zero_add, mul_one]
    by_cases h1 : x₁ = configOfRel (N := 2) (g k₀) k₀
    · exact hnz (hc2.symm.trans (hsec x₂ (Multiplicative.ofAdd a) hx2_sec
        (fun hc ↦ hx12 (h1.trans hc.symm))))
    · exact hnz (hc1.symm.trans (hsec x₁ (Multiplicative.ofAdd (-a)) hx1_sec h1))
  have hnotSym : ¬ PureSymEquiv ψ ψ' := fun hpe ↦ by
    have hsq := norm_eq_of_pureSymEquiv hpe
    rw [hnorm, hnorm'] at hsq
    have h2 := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by norm_num), one_pow] at h2
    norm_num at h2
  have hlhstr : (invTwirlSym (Multiplicative (ZMod 3)) 2 (ketBra ψ ψ)).trace = 1 := by
    rw [invTwirlSym_apply, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htrU : ∀ U : {U : SystemMat (Multiplicative (ZMod 3)) 2 // IsGSystemSymmetry U},
        (conjAction U.1 (ketBra ψ ψ)).trace = 1 := fun U ↦ by
      have hUU : U.1ᴴ * U.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp ((isGSystemSymmetry_def U.1).mp U.2).1
      rw [conjAction_apply_eq, Matrix.trace_conj_of_conjTranspose_mul_self hUU, trace_ketBra,
        inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have _ : Nonempty {U : SystemMat (Multiplicative (ZMod 3)) 2 // IsGSystemSymmetry U} :=
      ⟨⟨1, isGSystemSymmetry_one _ _⟩⟩
    have hcard : (Fintype.card {U : SystemMat (Multiplicative (ZMod 3)) 2 //
        IsGSystemSymmetry U} : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [htrU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hcard
  have hrhstr : eqProjRHS.trace = (4 / 3 : ℂ) := by
    have hhj : h = j :=
      funext fun _ ↦ congrArg Multiplicative.ofAdd (by decide : a + b = -(a + b))
    simp only [eqProjRHS, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_ketBra,
      trace_nonTrivSectorProj, inner_charState_self, hhj, Fintype.card_multiplicative, ZMod.card]
    norm_num
  refine ⟨ha0, h2a, hnorm, hnorm', hnotAl, hnotSym, hlhstr, hrhstr, fun heq ↦ ?_⟩
  have htr := congrArg Matrix.trace heq
  rw [hlhstr, hrhstr] at htr
  norm_num at htr

/-! ### Sharp sector-sum decompositions, alignment, and `eqProjection1` -/

private theorem paradoxPsi2_eq_sector_sum {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : (2 : ZMod n) * (a + b) ≠ 0) (θ : ℝ) :
    let h : Fin (2 - 1) → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin (2 - 1) → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    let g : (Fin (2 - 1) → Multiplicative (ZMod n)) → Multiplicative (ZMod n) :=
      fun k ↦ if k = h then Multiplicative.ofAdd (-a)
        else if k = j then Multiplicative.ofAdd a else 1
    let α : (Fin (2 - 1) → Multiplicative (ZMod n)) → ℂ :=
      fun k ↦ if k = h then (Real.sqrt 2 : ℂ)⁻¹
        else if k = j then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) else 0
    paradoxPsi2 n a b θ =
      ∑ k : Fin (2 - 1) → Multiplicative (ZMod n),
        α k • configKet (configOfRel (N := 2) (g k) k) := by
  intro h j g α
  have hne : h ≠ j := (paradoxRel2_ne_iff n a b).mpr hab
  have hc1 : configOfRel (N := 2) (g h) h =
      ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] := by
    rw [show g h = Multiplicative.ofAdd (-a) by simp [g], configOfRel_fin2]
    refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl <;> simp [add_neg_cancel_comm]
  have hc2 : configOfRel (N := 2) (g j) j =
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)] := by
    rw [show g j = Multiplicative.ofAdd a by simp [g, hne.symm], configOfRel_fin2]
    refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl <;> simp
  have hsum : ∑ k : Fin (2 - 1) → Multiplicative (ZMod n),
      α k • configKet (configOfRel (N := 2) (g k) k) =
      α h • configKet (configOfRel (N := 2) (g h) h) +
        α j • configKet (configOfRel (N := 2) (g j) j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase (Finset.univ.erase h) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩),
      Finset.sum_eq_zero, add_zero]
    intro k hk
    have hkh : k ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [α, hkh, hkj]
  rw [hsum, show α h = (Real.sqrt 2 : ℂ)⁻¹ by simp [α],
    show α j = (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) by simp [α, hne.symm],
    hc1, hc2, paradoxPsi2_def, smul_add, smul_smul]

private theorem paradoxPsi2Aligned_eq_sector_sum {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : (2 : ZMod n) * (a + b) ≠ 0) (θ : ℝ) :
    let h : Fin (2 - 1) → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin (2 - 1) → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    let α : (Fin (2 - 1) → Multiplicative (ZMod n)) → ℂ :=
      fun k ↦ if k = h then (Real.sqrt 2 : ℂ)⁻¹
        else if k = j then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) else 0
    paradoxPsi2Aligned n a b θ =
      ∑ k : Fin (2 - 1) → Multiplicative (ZMod n), α k • configKet (configOfRel (N := 2) 1 k) := by
  intro h j α
  have hne : h ≠ j := (paradoxRel2_ne_iff n a b).mpr hab
  have hc1 : configOfRel (N := 2) (1 : Multiplicative (ZMod n)) h =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)] := by
    rw [show (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin2]
    simp
  have hc2 : configOfRel (N := 2) (1 : Multiplicative (ZMod n)) j =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))] := by
    rw [show (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin2]
    simp
  have hsum : ∑ k : Fin (2 - 1) → Multiplicative (ZMod n),
      α k • configKet (configOfRel (N := 2) 1 k) =
      α h • configKet (configOfRel (N := 2) 1 h) + α j • configKet (configOfRel (N := 2) 1 j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase (Finset.univ.erase h) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩),
      Finset.sum_eq_zero, add_zero]
    intro k hk
    have hkh : k ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [α, hkh, hkj]
  rw [hsum, show α h = (Real.sqrt 2 : ℂ)⁻¹ by simp [α],
    show α j = (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) by simp [α, hne.symm],
    hc1, hc2, paradoxPsi2Aligned_def, smul_add, smul_smul]

/-- When $2(a + b) \neq 0$ in $\mathbb{Z}_n$, `paradoxPsi2` is alignable (`eqOriginal2`). -/
theorem isAlignable_paradoxPsi2 {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : (2 : ZMod n) * (a + b) ≠ 0) (θ : ℝ) :
    IsAlignable (paradoxPsi2 n a b θ) :=
  isAlignable_iff_exists_sector_sum.mpr ⟨_, _, paradoxPsi2_eq_sector_sum hab θ⟩

/-- When $2(a + b) \neq 0$ in $\mathbb{Z}_n$, `paradoxPsi2` is symmetry-equivalent to its
particle-$1$-aligned representative `paradoxPsi2Aligned` (`eqOriginal2`, `qrf.tex:871`), and
`paradoxPsi2Aligned` lies in `alignSubspace _ 2 0`. -/
theorem pureSymEquiv_paradoxPsi2_paradoxPsi2Aligned {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : (2 : ZMod n) * (a + b) ≠ 0) (θ : ℝ) :
    PureSymEquiv (paradoxPsi2 n a b θ) (paradoxPsi2Aligned n a b θ) ∧
    paradoxPsi2Aligned n a b θ ∈ alignSubspace (Multiplicative (ZMod n)) 2 0 := by
  refine ⟨(pureSymEquiv_iff_exists_phase_of_sector_sum
      (paradoxPsi2_eq_sector_sum hab θ) (paradoxPsi2Aligned_eq_sector_sum hab θ)).mpr
      ⟨0, fun k ↦ by simp⟩, ?_⟩
  rw [mem_alignSubspace_iff]
  refine ⟨((Real.sqrt 2 : ℂ)⁻¹) •
    (configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd (a + b)) +
      Complex.exp ((θ : ℂ) * Complex.I) •
        configKet (fun _ : Fin 1 ↦ Multiplicative.ofAdd (-(a + b)))), ?_⟩
  have hins (x : ZMod n) :
      insertConfig (0 : Fin 2) (1 : Multiplicative (ZMod n))
        (fun _ : Fin 1 ↦ Multiplicative.ofAdd x) =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd x] := by
    refine funext fun i ↦ ?_; rcases fin2_cases i with rfl | rfl <;> simp [insertConfig_apply]
  rw [alignKet_smul, alignKet_add, alignKet_smul, alignKet_configKet, alignKet_configKet,
    hins (a + b), hins (-(a + b)), paradoxPsi2Aligned_def]

/-- Exact formula for $\Pi_{\mathrm{inv}}(|\psi\rangle\langle\psi|)$ when $2(a + b) \neq 0$
(`eqProjection1`, `qrf.tex:877-882`). -/
theorem invTwirlSym_ketBra_paradoxPsi2 {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : (2 : ZMod n) * (a + b) ≠ 0) (θ : ℝ) :
    let h : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (a + b)
    let j : Fin 1 → Multiplicative (ZMod n) := fun _ ↦ Multiplicative.ofAdd (-(a + b))
    invTwirlSym (Multiplicative (ZMod n)) 2 (ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState h 1) (charState h 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ))) •
        ketBra (charState h 1) (charState j 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ))) •
        ketBra (charState j 1) (charState h 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState j 1) (charState j 1) +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj h +
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj j := by
  intro h j
  have hne : h ≠ j := (paradoxRel2_ne_iff n a b).mpr hab
  let α : (Fin 1 → Multiplicative (ZMod n)) → ℂ :=
    fun k ↦ if k = h then (Real.sqrt 2 : ℂ)⁻¹
      else if k = j then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) else 0
  rw [invTwirlSym_ketBra_sector_sum (paradoxPsi2_eq_sector_sum hab θ)]
  simp only [Fintype.card_multiplicative, ZMod.card]
  have hαh : α h = (Real.sqrt 2 : ℂ)⁻¹ := by simp [α]
  have hαj : α j = (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [α, hne.symm]
  have hstj : star (α j) = (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [hαj, star_mul', show star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ by simp,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, mul_comm]
  have hprod_hh : α h * star (α h) / (n : ℂ) = (2 * (n : ℂ))⁻¹ := by
    rw [hαh, inv_sqrt2_norm_sq, div_eq_mul_inv, ← mul_inv]
  have hprod_hj : α h * star (α j) / (n : ℂ) =
      Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ)) := by
    have hr : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    rw [hαh, hstj, show (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ *
        Complex.exp (-((θ : ℂ) * Complex.I))) =
        ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
          Complex.exp (-((θ : ℂ) * Complex.I)) by rw [hr]; ring,
      inv_sqrt2_norm_sq]; ring
  have hprod_jh : α j * star (α h) / (n : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ)) := by
    have hr : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    rw [hαh, hαj, hr, show (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) *
        (Real.sqrt 2 : ℂ)⁻¹ =
        ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
          Complex.exp ((θ : ℂ) * Complex.I) by rw [hr]; ring,
      inv_sqrt2_norm_sq]; ring
  have hprod_jj : α j * star (α j) / (n : ℂ) = (2 * (n : ℂ))⁻¹ := by
    have hr : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    rw [hstj, hαj, show (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) *
        ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (-((θ : ℂ) * Complex.I))) =
        ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) by
        rw [hr]; ring,
      inv_sqrt2_norm_sq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; ring
  have hnorm_h : (‖α h‖ ^ 2 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [hαh, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num)]
  have hnorm_j : (‖α j‖ ^ 2 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [hαj, norm_mul, norm_exp_mul_I, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
  have hsum_in (k : Fin (2 - 1) → Multiplicative (ZMod n)) :
      ∑ l : Fin (2 - 1) → Multiplicative (ZMod n),
        (α k * star (α l) / (n : ℂ)) • ketBra (charState (N := 2) k 1) (charState (N := 2) l 1) =
      (α k * star (α h) / (n : ℂ)) • ketBra (charState (N := 2) k 1) (charState (N := 2) h 1) +
        (α k * star (α j) / (n : ℂ)) •
          ketBra (charState (N := 2) k 1) (charState (N := 2) j 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase (Finset.univ.erase h) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩),
      Finset.sum_eq_zero, add_zero]
    intro l hl
    have hlh : l ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    simp [α, hlh, hlj]
  have hsum1 : ∑ k : Fin (2 - 1) → Multiplicative (ZMod n),
      ∑ l : Fin (2 - 1) → Multiplicative (ZMod n),
      (α k * star (α l) / (n : ℂ)) • ketBra (charState (N := 2) k 1) (charState (N := 2) l 1) =
      ((2 * (n : ℂ))⁻¹) • ketBra (charState (N := 2) h 1) (charState (N := 2) h 1) +
      (Complex.exp (-((θ : ℂ) * Complex.I)) / (2 * (n : ℂ))) •
        ketBra (charState (N := 2) h 1) (charState (N := 2) j 1) +
      (Complex.exp ((θ : ℂ) * Complex.I) / (2 * (n : ℂ))) •
        ketBra (charState (N := 2) j 1) (charState (N := 2) h 1) +
      ((2 * (n : ℂ))⁻¹) • ketBra (charState (N := 2) j 1) (charState (N := 2) j 1) := by
    simp_rw [hsum_in]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase (Finset.univ.erase h) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩),
      Finset.sum_eq_zero, add_zero, hprod_hh, hprod_hj, hprod_jh, hprod_jj]
    · abel
    · intro k hk
      have hkh : k ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [α, hkh, hkj]
  have hsum2 : ∑ k : Fin (2 - 1) → Multiplicative (ZMod n),
      ((‖α k‖ ^ 2 : ℝ) / (n : ℂ)) • nonTrivSectorProj k =
      ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj h + ((2 * (n : ℂ))⁻¹) • nonTrivSectorProj j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.add_sum_erase (Finset.univ.erase h) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩),
      Finset.sum_eq_zero, add_zero, hnorm_h, hnorm_j]
    · congr 1 <;> push_cast <;> ring_nf
    · intro k hk
      have hkh : k ≠ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [α, hkh, hkj]
  rw [hsum1, hsum2]; abel

private theorem paradoxPsi3_eq_sector_sum {n : ℕ} [NeZero n] {a b c : ZMod n}
    (hab : 2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0) (θ : ℝ) :
    let l : Fin (3 - 1) → Multiplicative (ZMod n) :=
      ![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)]
    let p : Fin (3 - 1) → Multiplicative (ZMod n) :=
      ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]
    let g : (Fin (3 - 1) → Multiplicative (ZMod n)) → Multiplicative (ZMod n) :=
      fun k ↦ if k = l then Multiplicative.ofAdd (-a)
        else if k = p then Multiplicative.ofAdd a else 1
    let α : (Fin (3 - 1) → Multiplicative (ZMod n)) → ℂ :=
      fun k ↦ if k = l then (Real.sqrt 2 : ℂ)⁻¹
        else if k = p then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) else 0
    paradoxPsi3 n a b c θ =
      ∑ k : Fin (3 - 1) → Multiplicative (ZMod n),
        α k • configKet (configOfRel (N := 3) (g k) k) := by
  intro l p g α
  have hne : l ≠ p := (paradoxRel3_ne_iff n a b c).mpr hab
  have hc1 : configOfRel (N := 3) (g l) l =
      ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b, Multiplicative.ofAdd c] := by
    rw [show g l = Multiplicative.ofAdd (-a) by simp [g], configOfRel_fin3]
    refine funext fun i ↦ ?_
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [add_neg_cancel_comm]
  have hc2 : configOfRel (N := 3) (g p) p =
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b), Multiplicative.ofAdd c] := by
    rw [show g p = Multiplicative.ofAdd a by simp [g, hne.symm], configOfRel_fin3]
    refine funext fun i ↦ ?_
    rcases fin3_cases i with rfl | rfl | rfl <;> simp
  have hsum : ∑ k : Fin (3 - 1) → Multiplicative (ZMod n),
      α k • configKet (configOfRel (N := 3) (g k) k) =
      α l • configKet (configOfRel (N := 3) (g l) l) +
        α p • configKet (configOfRel (N := 3) (g p) p) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase (Finset.univ.erase l) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p⟩),
      Finset.sum_eq_zero, add_zero]
    intro k hk
    have hkl : k ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
    simp [α, hkl, hkp]
  rw [hsum, show α l = (Real.sqrt 2 : ℂ)⁻¹ by simp [α],
    show α p = (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) by simp [α, hne.symm],
    hc1, hc2, paradoxPsi3_def, smul_add, smul_smul]

private theorem paradoxPsi3Aligned_eq_sector_sum {n : ℕ} [NeZero n] {a b c : ZMod n}
    (hab : 2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0) (θ : ℝ) :
    let l : Fin (3 - 1) → Multiplicative (ZMod n) :=
      ![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)]
    let p : Fin (3 - 1) → Multiplicative (ZMod n) :=
      ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]
    let α : (Fin (3 - 1) → Multiplicative (ZMod n)) → ℂ :=
      fun k ↦ if k = l then (Real.sqrt 2 : ℂ)⁻¹
        else if k = p then (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) else 0
    paradoxPsi3Aligned n a b c θ =
      ∑ k : Fin (3 - 1) → Multiplicative (ZMod n),
        α k • configKet (configOfRel (N := 3) 1 k) := by
  intro l p α
  have hne : l ≠ p := (paradoxRel3_ne_iff n a b c).mpr hab
  have hc1 : configOfRel (N := 3) (1 : Multiplicative (ZMod n)) l =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)] := by
    rw [show (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin3]
    simp
  have hc2 : configOfRel (N := 3) (1 : Multiplicative (ZMod n)) p =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b)),
        Multiplicative.ofAdd (-a + c)] := by
    rw [show (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd 0 from rfl, configOfRel_fin3]
    simp
  have hsum : ∑ k : Fin (3 - 1) → Multiplicative (ZMod n),
      α k • configKet (configOfRel (N := 3) 1 k) =
      α l • configKet (configOfRel (N := 3) 1 l) + α p • configKet (configOfRel (N := 3) 1 p) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase (Finset.univ.erase l) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p⟩),
      Finset.sum_eq_zero, add_zero]
    intro k hk
    have hkl : k ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
    simp [α, hkl, hkp]
  rw [hsum, show α l = (Real.sqrt 2 : ℂ)⁻¹ by simp [α],
    show α p = (Real.sqrt 2 : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) by simp [α, hne.symm],
    hc1, hc2, paradoxPsi3Aligned_def, smul_add, smul_smul]

/-- When $2(a + b) \neq 0$ or $2a \neq 0$ in $\mathbb{Z}_n$, `paradoxPsi3` is alignable. -/
theorem isAlignable_paradoxPsi3 {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0) (c : ZMod n) (θ : ℝ) :
    IsAlignable (paradoxPsi3 n a b c θ) :=
  isAlignable_iff_exists_sector_sum.mpr ⟨_, _, paradoxPsi3_eq_sector_sum hab θ⟩

/-- When $2(a + b) \neq 0$ or $2a \neq 0$ in $\mathbb{Z}_n$, `paradoxPsi3` is symmetry-equivalent
to `paradoxPsi3Aligned` (`eqThreeParticleState`, `qrf.tex:893`). -/
theorem pureSymEquiv_paradoxPsi3_paradoxPsi3Aligned {n : ℕ} [NeZero n] {a b : ZMod n}
    (hab : 2 * (a + b) ≠ 0 ∨ 2 * a ≠ 0) (c : ZMod n) (θ : ℝ) :
    PureSymEquiv (paradoxPsi3 n a b c θ) (paradoxPsi3Aligned n a b c θ) ∧
    paradoxPsi3Aligned n a b c θ ∈ alignSubspace (Multiplicative (ZMod n)) 3 0 := by
  refine ⟨(pureSymEquiv_iff_exists_phase_of_sector_sum
      (paradoxPsi3_eq_sector_sum hab θ) (paradoxPsi3Aligned_eq_sector_sum hab θ)).mpr
      ⟨0, fun k ↦ by simp⟩, ?_⟩
  rw [mem_alignSubspace_iff]
  refine ⟨((Real.sqrt 2 : ℂ)⁻¹) •
    (configKet ![Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)] +
      Complex.exp ((θ : ℂ) * Complex.I) •
        configKet ![Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]), ?_⟩
  have hins (u v : ZMod n) :
      insertConfig (0 : Fin 3) (1 : Multiplicative (ZMod n))
        ![Multiplicative.ofAdd u, Multiplicative.ofAdd v] =
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd u, Multiplicative.ofAdd v] := by
    refine funext fun i ↦ ?_; rcases fin3_cases i with rfl | rfl | rfl <;> simp [insertConfig_apply]
  rw [alignKet_smul, alignKet_add, alignKet_smul, alignKet_configKet, alignKet_configKet,
    hins (a + b) (a + c), hins (-(a + b)) (-a + c), paradoxPsi3Aligned_def]

/-! ### Standard partial-trace discrepancy (`qrf.tex:896-898`) -/

/-- Tracing out particle $3$ from `paradoxPsi3` always recovers `paradoxPsi2`, retaining the
phase $\theta$. -/
theorem partialTraceLast_ketBra_paradoxPsi3 (n : ℕ) [NeZero n] (a b c : ZMod n) (θ : ℝ) :
    partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ)) =
      ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ) := by
  let e := Complex.exp ((θ : ℂ) * Complex.I)
  let s := (Real.sqrt 2 : ℂ)⁻¹
  let u3 := configKet ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b, Multiplicative.ofAdd c]
  let v3 := configKet ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b), Multiplicative.ofAdd c]
  let u2 := configKet ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b]
  let v2 := configKet ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)]
  have hl : ketBra (paradoxPsi3 n a b c θ) (paradoxPsi3 n a b c θ) =
      (s * star s) • (ketBra u3 u3 + star e • ketBra u3 v3 +
        e • ketBra v3 u3 + (e * star e) • ketBra v3 v3) := by
    rw [paradoxPsi3_def]
    exact ketBra_unit_pair s e u3 v3
  have hr : ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ) =
      (s * star s) • (ketBra u2 u2 + star e • ketBra u2 v2 +
        e • ketBra v2 u2 + (e * star e) • ketBra v2 v2) := by
    rw [paradoxPsi2_def]
    exact ketBra_unit_pair s e u2 v2
  rw [hl, hr, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    partialTraceLast_ketBra_configKet_fin3, partialTraceLast_ketBra_configKet_fin3,
    partialTraceLast_ketBra_configKet_fin3, partialTraceLast_ketBra_configKet_fin3]
  simp [u2, v2]

/-- Tracing out particle $3$ from `paradoxPsi3Aligned` when $2a \neq 0$ produces an incoherent
mixture independent of $\theta$ (`qrf.tex:896`). -/
theorem partialTraceLast_ketBra_paradoxPsi3Aligned {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : 2 * a ≠ 0) (b c : ZMod n) (θ : ℝ) :
    partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ)) =
      ((2 : ℂ)⁻¹) •
        (ketBra (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)])
            (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)]) +
          ketBra (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))])
            (configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))])) := by
  have hne : Multiplicative.ofAdd (a + c) ≠ Multiplicative.ofAdd (-a + c) := fun hc ↦ by
    have h0 : a + c = -a + c := Multiplicative.ofAdd.injective hc
    exact ha ((neg_eq_self_iff_two_mul a).mp (add_right_cancel h0).symm)
  let e := Complex.exp ((θ : ℂ) * Complex.I)
  let s := (Real.sqrt 2 : ℂ)⁻¹
  let u3 := configKet
    ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b), Multiplicative.ofAdd (a + c)]
  let v3 := configKet
    ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b)), Multiplicative.ofAdd (-a + c)]
  let u2 := configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)]
  let v2 := configKet ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))]
  have hl : ketBra (paradoxPsi3Aligned n a b c θ) (paradoxPsi3Aligned n a b c θ) =
      (s * star s) • (ketBra u3 u3 + star e • ketBra u3 v3 +
        e • ketBra v3 u3 + (e * star e) • ketBra v3 v3) := by
    rw [paradoxPsi3Aligned_def]
    exact ketBra_unit_pair s e u3 v3
  have hphase : e * star e = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    have hz : ((θ : ℂ) * Complex.I + (θ : ℂ) * -Complex.I) = 0 := by ring
    rw [hz, Complex.exp_zero]
  rw [hl, map_smul, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    partialTraceLast_ketBra_configKet_fin3, partialTraceLast_ketBra_configKet_fin3,
    partialTraceLast_ketBra_configKet_fin3, partialTraceLast_ketBra_configKet_fin3]
  simp only [↓reduceIte, hne, hne.symm, smul_zero, add_zero, hphase, one_smul]
  rw [show s * star s = (2 : ℂ)⁻¹ from inv_sqrt2_norm_sq]

/-- Consequence of the paradox (`qrf.tex:896-898`): when $2a \neq 0$,
$\mathrm{Tr}_3(|\Psi\rangle\langle\Psi|)$ distinguishes $\theta = 0$ from $\theta = \pi$ while
$\mathrm{Tr}_3(|\Psi'\rangle\langle\Psi'|)$ does not. -/
theorem partialTraceLast_ketBra_paradoxPsi3_ne_aligned {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : 2 * a ≠ 0) (b c : ZMod n) :
    partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3 n a b c 0) (paradoxPsi3 n a b c 0)) ≠
      partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3 n a b c Real.pi) (paradoxPsi3 n a b c Real.pi)) ∧
    partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3Aligned n a b c 0) (paradoxPsi3Aligned n a b c 0)) =
      partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3Aligned n a b c Real.pi) (paradoxPsi3Aligned n a b c Real.pi)) ∧
    partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3 n a b c 0) (paradoxPsi3 n a b c 0)) ≠
      partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3Aligned n a b c 0) (paradoxPsi3Aligned n a b c 0)) := by
  have hne : (![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] :
      Fin 2 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)] :=
    (paradoxPair2_ne_iff n a b).mpr (Or.inl ha)
  have hent_psi (θ : ℝ) :
      ketBra (paradoxPsi2 n a b θ) (paradoxPsi2 n a b θ)
        ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b]
        ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)] =
        (2 : ℂ)⁻¹ * star (Complex.exp ((θ : ℂ) * Complex.I)) := by
    simp only [ketBra_apply, paradoxPsi2_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      configKet_apply_self, configKet_apply_of_ne hne, configKet_apply_of_ne hne.symm, mul_zero,
      add_zero, zero_add, mul_one, star_mul']
    calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
            star (Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = (2 : ℂ)⁻¹ * star (Complex.exp ((θ : ℂ) * Complex.I)) := by rw [inv_sqrt2_norm_sq]
  have hdiff : partialTraceLast (Multiplicative (ZMod n)) 2 1
      (ketBra (paradoxPsi3 n a b c 0) (paradoxPsi3 n a b c 0)) ≠
      partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3 n a b c Real.pi) (paradoxPsi3 n a b c Real.pi)) := by
    rw [partialTraceLast_ketBra_paradoxPsi3, partialTraceLast_ketBra_paradoxPsi3]
    intro heq
    have hc := congrArg (fun M : SystemMat (Multiplicative (ZMod n)) 2 ↦
      M ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b]
        ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)]) heq
    rw [hent_psi 0, hent_psi Real.pi] at hc
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I,
      star_one, star_neg] at hc
    norm_num at hc
  have heqA : partialTraceLast (Multiplicative (ZMod n)) 2 1
      (ketBra (paradoxPsi3Aligned n a b c 0) (paradoxPsi3Aligned n a b c 0)) =
      partialTraceLast (Multiplicative (ZMod n)) 2 1
        (ketBra (paradoxPsi3Aligned n a b c Real.pi) (paradoxPsi3Aligned n a b c Real.pi)) := by
    rw [partialTraceLast_ketBra_paradoxPsi3Aligned ha,
      partialTraceLast_ketBra_paradoxPsi3Aligned ha]
  refine ⟨hdiff, heqA, fun hc ↦ ?_⟩
  rw [partialTraceLast_ketBra_paradoxPsi3, partialTraceLast_ketBra_paradoxPsi3Aligned ha] at hc
  have hent := congrArg (fun M : SystemMat (Multiplicative (ZMod n)) 2 ↦
    M ![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b]
      ![Multiplicative.ofAdd a, Multiplicative.ofAdd (-b)]) hc
  rw [hent_psi 0] at hent
  have ha0 : -a ≠ 0 := neg_ne_zero.mpr fun h0 ↦ ha (by simp [h0])
  have hne1 : (![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] :
      Fin 2 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (a + b)] := fun hf ↦
    ha0 (Multiplicative.ofAdd.injective (congrFun hf 0))
  have hne2 : (![Multiplicative.ofAdd (-a), Multiplicative.ofAdd b] :
      Fin 2 → Multiplicative (ZMod n)) ≠
      ![Multiplicative.ofAdd 0, Multiplicative.ofAdd (-(a + b))] := fun hf ↦
    ha0 (Multiplicative.ofAdd.injective (congrFun hf 0))
  simp only [Matrix.smul_apply, Matrix.add_apply, ketBra_apply, configKet_apply_of_ne hne1,
    configKet_apply_of_ne hne2, zero_mul, add_zero, smul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, star_one, mul_one] at hent
  norm_num at hent

end Papers.arxiv_2011_01951
